//! Custom attributes as C# (ECMA-335 II.23.3): `global::Ns.Name(args,
//! Named = value)`, decoding each argument by the constructor's parameter
//! types, and the named ones by the type their blob gives.
//!
//! Attributes the compiler writes for C# syntax (`this`, `params`, `in`,
//! `readonly`, state machines, nullability, tuple names) are left out: the
//! syntax says them, and C# forbids writing several of them by hand.

use crate::decl::constant_literal;
use crate::names::{TypeNamer, ident, split_arity, string_literal};
use fathom_cil::sig::{self, Primitive, TypeKind, TypeSig};
use fathom_cil::tables::*;
use fathom_cil::universe::{ModuleId, TypeDefId};
use fathom_cil::{Token, Universe};

/// Attributes that C# syntax or the compiler stands for.
const IMPLIED: &[(&str, &str)] = &[
    ("System", "ParamArrayAttribute"),
    ("System", "FlagsAttribute"),
    ("System.Reflection", "DefaultMemberAttribute"),
    ("System.Diagnostics", "DebuggerHiddenAttribute"),
    ("System.Diagnostics", "DebuggerStepThroughAttribute"),
    ("System.Diagnostics", "DebuggerBrowsableAttribute"),
    (
        "System.Runtime.CompilerServices",
        "CompilerGeneratedAttribute",
    ),
    ("System.Runtime.CompilerServices", "ExtensionAttribute"),
    ("System.Runtime.CompilerServices", "IsReadOnlyAttribute"),
    ("System.Runtime.CompilerServices", "IsByRefLikeAttribute"),
    ("System.Runtime.CompilerServices", "IsUnmanagedAttribute"),
    ("System.Runtime.CompilerServices", "NullableAttribute"),
    (
        "System.Runtime.CompilerServices",
        "NullableContextAttribute",
    ),
    (
        "System.Runtime.CompilerServices",
        "NullablePublicOnlyAttribute",
    ),
    (
        "System.Runtime.CompilerServices",
        "TupleElementNamesAttribute",
    ),
    ("System.Runtime.CompilerServices", "DynamicAttribute"),
    ("System.Runtime.CompilerServices", "NativeIntegerAttribute"),
    (
        "System.Runtime.CompilerServices",
        "AsyncStateMachineAttribute",
    ),
    (
        "System.Runtime.CompilerServices",
        "IteratorStateMachineAttribute",
    ),
    (
        "System.Runtime.CompilerServices",
        "AsyncIteratorStateMachineAttribute",
    ),
    (
        "System.Runtime.CompilerServices",
        "DecimalConstantAttribute",
    ),
    ("System.Runtime.CompilerServices", "FixedBufferAttribute"),
    (
        "System.Runtime.CompilerServices",
        "UnsafeValueTypeAttribute",
    ),
    (
        "System.Runtime.CompilerServices",
        "RequiresLocationAttribute",
    ),
    ("System.Runtime.CompilerServices", "IsConstAttribute"),
    (
        "System.Runtime.CompilerServices",
        "ExtensionMarkerAttribute",
    ),
    ("System.Runtime.CompilerServices", "RefSafetyRulesAttribute"),
    ("System.Runtime.CompilerServices", "ScopedRefAttribute"),
    ("System.Runtime.CompilerServices", "RequiredMemberAttribute"),
    (
        "System.Runtime.CompilerServices",
        "CompilerFeatureRequiredAttribute",
    ),
    ("System.Runtime.CompilerServices", "EmbeddedAttribute"),
    (
        "System.Runtime.CompilerServices",
        "ParamCollectionAttribute",
    ),
    (
        "System.Runtime.CompilerServices",
        "PreserveBaseOverridesAttribute",
    ),
    ("Microsoft.CodeAnalysis", "EmbeddedAttribute"),
];

/// The symbols of `[Conditional]` methods the module defines or refers to.
pub fn conditional_symbols(
    universe: &Universe,
    module: ModuleId,
) -> std::collections::BTreeSet<String> {
    use fathom_cil::universe::{MemberDef, MemberTarget};
    let mut methods: Vec<(ModuleId, u32)> = Vec::new();
    let tables = &universe.module(module).metadata().tables;
    for rid in 1..=tables.row_count(TableId::MethodDef) {
        methods.push((module, rid));
    }
    for rid in 1..=tables.row_count(TableId::MemberRef) {
        if let Ok(MemberTarget::Member(MemberDef::Method(m))) =
            universe.resolve_member_ref(module, rid)
        {
            methods.push((m.module, m.rid));
        }
    }
    let mut symbols = std::collections::BTreeSet::new();
    for (owner_module, rid) in methods {
        let m = universe.module(owner_module);
        let Some(rows) = m
            .relations
            .custom_attributes
            .get(&Token::new(TableId::MethodDef, rid))
        else {
            continue;
        };
        for &row in rows {
            let Ok(attribute) = CustomAttributeRow::read(&m.metadata().tables, row) else {
                continue;
            };
            let owner = match attribute.constructor.table_id() {
                Some(TableId::MemberRef) => {
                    MemberRefRow::read(&m.metadata().tables, attribute.constructor.rid())
                        .ok()
                        .map(|r| r.class)
                }
                Some(TableId::MethodDef) => m
                    .relations
                    .method_owner
                    .get(&attribute.constructor.rid())
                    .map(|&o| Token::new(TableId::TypeDef, o)),
                _ => None,
            };
            let conditional = owner
                .and_then(|o| universe.full_name(owner_module, o))
                .is_some_and(|(ns, names)| {
                    ns == b"System.Diagnostics"
                        && names.last() == Some(&b"ConditionalAttribute".as_slice())
                });
            if !conditional {
                continue;
            }
            let Ok(blob) = m.metadata().blobs.get(attribute.value.0) else {
                continue;
            };
            let mut r = Reader { blob, at: 0 };
            if r.bytes(2) == Some(&[1, 0])
                && let Some(Some(symbol)) = r.ser_string()
                && !symbol.is_empty()
                && symbol.chars().all(|c| c.is_alphanumeric() || c == '_')
            {
                symbols.insert(symbol);
            }
        }
    }
    symbols
}

/// How one value is stored.
#[derive(Clone, Debug)]
enum Elem {
    Prim(Primitive),
    Type,
    Boxed,
    /// An enum: its C# name and underlying type.
    Enum(String, Primitive),
    Array(Box<Elem>),
}

struct Reader<'b> {
    blob: &'b [u8],
    at: usize,
}

impl<'b> Reader<'b> {
    fn bytes(&mut self, n: usize) -> Option<&'b [u8]> {
        let out = self.blob.get(self.at..self.at.checked_add(n)?)?;
        self.at += n;
        Some(out)
    }

    fn byte(&mut self) -> Option<u8> {
        Some(self.bytes(1)?[0])
    }

    fn u32(&mut self) -> Option<u32> {
        Some(u32::from_le_bytes(self.bytes(4)?.try_into().ok()?))
    }

    fn packed(&mut self) -> Option<u32> {
        let mut cursor = fathom_cil::Cursor::new(&self.blob[self.at..]);
        let value = cursor.compressed_u32().ok()?;
        self.at += cursor.pos();
        Some(value)
    }

    /// A SerString: None for the null string.
    fn ser_string(&mut self) -> Option<Option<String>> {
        if self.blob.get(self.at) == Some(&0xff) {
            self.at += 1;
            return Some(None);
        }
        let length = self.packed()? as usize;
        Some(Some(
            String::from_utf8_lossy(self.bytes(length)?).into_owned(),
        ))
    }
}

fn primitive_of(kind: u8) -> Option<Primitive> {
    Some(match kind {
        0x02 => Primitive::Bool,
        0x03 => Primitive::Char,
        0x04 => Primitive::I1,
        0x05 => Primitive::U1,
        0x06 => Primitive::I2,
        0x07 => Primitive::U2,
        0x08 => Primitive::I4,
        0x09 => Primitive::U4,
        0x0a => Primitive::I8,
        0x0b => Primitive::U8,
        0x0c => Primitive::R4,
        0x0d => Primitive::R8,
        0x0e => Primitive::String,
        _ => return None,
    })
}

fn kind_of(p: Primitive) -> u8 {
    match p {
        Primitive::Bool => 0x02,
        Primitive::Char => 0x03,
        Primitive::I1 => 0x04,
        Primitive::U1 => 0x05,
        Primitive::I2 => 0x06,
        Primitive::U2 => 0x07,
        Primitive::I4 => 0x08,
        Primitive::U4 => 0x09,
        Primitive::I8 => 0x0a,
        Primitive::U8 => 0x0b,
        Primitive::R4 => 0x0c,
        Primitive::R8 => 0x0d,
        _ => 0x0e,
    }
}

fn width(p: Primitive) -> usize {
    match p {
        Primitive::Bool | Primitive::I1 | Primitive::U1 => 1,
        Primitive::Char | Primitive::I2 | Primitive::U2 => 2,
        Primitive::I4 | Primitive::U4 | Primitive::R4 => 4,
        _ => 8,
    }
}

/// Writes the attributes of one module.
pub struct Attributes<'n, 'u, 'a> {
    pub namer: &'n TypeNamer<'u, 'a>,
}

impl Attributes<'_, '_, '_> {
    fn universe(&self) -> &Universe<'_> {
        self.namer.universe
    }

    fn module(&self) -> ModuleId {
        self.namer.module
    }

    /// The C# text of every attribute on `parent` that the syntax does not
    /// already say, without brackets.
    pub fn of(&self, parent: Token) -> Vec<String> {
        let module = self.universe().module(self.module());
        let Some(rows) = module.relations.custom_attributes.get(&parent) else {
            return Vec::new();
        };
        rows.iter().filter_map(|&rid| self.attribute(rid)).collect()
    }

    fn attribute(&self, rid: u32) -> Option<String> {
        let module = self.universe().module(self.module());
        let metadata = module.metadata();
        let row = CustomAttributeRow::read(&metadata.tables, rid).ok()?;
        let (owner, signature) = match row.constructor.table_id()? {
            TableId::MethodDef => {
                let method = MethodDefRow::read(&metadata.tables, row.constructor.rid()).ok()?;
                let owner = *module.relations.method_owner.get(&row.constructor.rid())?;
                (Token::new(TableId::TypeDef, owner), method.signature)
            }
            TableId::MemberRef => {
                let member = MemberRefRow::read(&metadata.tables, row.constructor.rid()).ok()?;
                (member.class, member.signature)
            }
            _ => return None,
        };
        let (namespace, names) = self.universe().full_name(self.module(), owner)?;
        let namespace = String::from_utf8_lossy(namespace).into_owned();
        let last = String::from_utf8_lossy(names.last()?).into_owned();
        if IMPLIED.iter().any(|(ns, n)| *ns == namespace && *n == last) {
            return None;
        }
        // An attribute class another assembly keeps internal (one a
        // post-compiler added, say) cannot be named here.
        let definition = self
            .universe()
            .resolve_type_token(self.module(), owner)
            .ok();
        if let Some(id) = definition
            && id.module != self.module()
        {
            let defining = self.universe().module(id.module).metadata();
            let flags = TypeDefRow::read(&defining.tables, id.rid).ok()?.flags;
            if !matches!(flags & 7, 1 | 2) {
                return None;
            }
        }
        let ctor = sig::method(metadata.blobs.get(signature.0).ok()?).ok()?;
        let mut name = self.namer.named(owner, &[])?;
        // `[Ns.Header]` for `Ns.HeaderAttribute`, unless that names a type too.
        if let Some(short) = name.strip_suffix("Attribute")
            && !short.ends_with('.')
            && !short.ends_with(':')
        {
            let mut chain: Vec<String> = names
                .iter()
                .map(|n| String::from_utf8_lossy(n).into_owned())
                .collect();
            let shortened = chain
                .last()
                .unwrap()
                .trim_end_matches("Attribute")
                .to_string();
            *chain.last_mut().unwrap() = shortened;
            let chain: Vec<&str> = chain.iter().map(String::as_str).collect();
            let defining = definition.map(|id| self.universe().module(id.module).name.clone());
            if self
                .universe()
                .find_type(defining.as_deref(), &namespace, &chain)
                .is_none()
            {
                name = short.to_string();
            }
        }
        let blob = metadata.blobs.get(row.value.0).ok()?;
        let mut r = Reader { blob, at: 0 };
        if blob.is_empty() {
            return Some(name);
        }
        if r.bytes(2)? != [1, 0] {
            return None;
        }
        let mut args = Vec::new();
        for param in &ctor.params {
            let elem = self.elem_of(param)?;
            args.push(self.value(&mut r, &elem)?);
        }
        let named = u16::from_le_bytes(r.bytes(2)?.try_into().ok()?);
        // Named arguments whose field or property setter the referenced
        // assembly lacks (a linker stripped it) cannot be written; they are
        // kept as a comment.
        let mut stripped = Vec::new();
        for _ in 0..named {
            let field_or_property = r.byte()?;
            let elem = self.field_or_prop_type(&mut r)?;
            let member = r.ser_string()??;
            let value = self.value(&mut r, &elem)?;
            let text = format!("{} = {value}", ident(&member));
            if definition.is_none_or(|id| self.settable(id, field_or_property == 0x53, &member)) {
                args.push(text);
            } else {
                stripped.push(text);
            }
        }
        if !stripped.is_empty() {
            let note = format!("/* {} */", stripped.join(", ").replace("*/", "* /"));
            match args.last_mut() {
                Some(last) => *last = format!("{last} {note}"),
                None => args.push(note),
            }
        }
        // The compiler marks what older compilers must not use (ref structs,
        // required members) obsolete with an error.
        if namespace == "System"
            && last == "ObsoleteAttribute"
            && args
                .first()
                .is_some_and(|a| a.contains("not supported in this version of your compiler"))
        {
            return None;
        }
        Some(if args.is_empty() {
            name
        } else {
            format!("{name}({})", args.join(", "))
        })
    }

    /// Whether attribute class `id` (or a base) has a writable field (or a
    /// property with a getter and a setter) named `name`.
    fn settable(&self, id: TypeDefId, field: bool, name: &str) -> bool {
        let mut current = Some(id);
        for _ in 0..32 {
            let Some(c) = current else { return false };
            let module = self.universe().module(c.module);
            let metadata = module.metadata();
            let named = |index: StringIndex| metadata.strings.get(index.0).is_ok_and(|n| n == name);
            let found = if field {
                metadata
                    .type_fields(c.rid)
                    .unwrap_or_default()
                    .into_iter()
                    .filter_map(|f| FieldRow::read(&metadata.tables, f).ok())
                    // Not static, init-only or literal.
                    .any(|row| named(row.name) && row.flags & 0x70 == 0)
            } else {
                let properties: Vec<u32> = metadata
                    .type_properties(c.rid)
                    .unwrap_or_default()
                    .into_iter()
                    .filter(|&p| {
                        PropertyRow::read(&metadata.tables, p).is_ok_and(|r| named(r.name))
                    })
                    .collect();
                // C# wants a property it can read and write.
                let accessors = |bit: u16| {
                    metadata
                        .type_methods(c.rid)
                        .unwrap_or_default()
                        .into_iter()
                        .any(|m| {
                            module
                                .relations
                                .method_semantics
                                .get(&m)
                                .is_some_and(|rows| {
                                    rows.iter().any(|(association, semantics)| {
                                        association.table_id() == Some(TableId::Property)
                                            && properties.contains(&association.rid())
                                            && MethodSemanticsRow::read(
                                                &metadata.tables,
                                                *semantics,
                                            )
                                            .is_ok_and(|s| s.semantics & bit != 0)
                                    })
                                })
                        })
                };
                !properties.is_empty() && accessors(0x1) && accessors(0x2)
            };
            if found {
                return true;
            }
            current = self.universe().base_type(c).ok().flatten();
        }
        false
    }

    /// How a constructor parameter of type `sig` is stored.
    fn elem_of(&self, sig: &TypeSig) -> Option<Elem> {
        Some(match sig {
            TypeSig::Primitive(Primitive::Object) => Elem::Boxed,
            TypeSig::Primitive(p) => Elem::Prim(*p),
            TypeSig::SzArray(inner) => Elem::Array(Box::new(self.elem_of(inner)?)),
            TypeSig::Modified { ty, .. } => self.elem_of(ty)?,
            TypeSig::Type(kind, token) => {
                let (namespace, names) = self.universe().full_name(self.module(), *token)?;
                if namespace == b"System" && names == [b"Type".as_slice()] {
                    Elem::Type
                } else {
                    let _ = kind == &TypeKind::ValueType;
                    let id = self
                        .universe()
                        .resolve_type_token(self.module(), *token)
                        .ok()?;
                    let underlying = self.underlying(id)?;
                    Elem::Enum(self.namer.named(*token, &[])?, underlying)
                }
            }
            _ => return None,
        })
    }

    fn underlying(&self, id: TypeDefId) -> Option<Primitive> {
        match self.universe().enum_underlying(id).ok()?? {
            TypeSig::Primitive(p) => Some(p),
            _ => None,
        }
    }

    /// A FieldOrPropType: the type of a named or boxed value.
    fn field_or_prop_type(&self, r: &mut Reader) -> Option<Elem> {
        let tag = r.byte()?;
        Some(match tag {
            0x50 => Elem::Type,
            0x51 => Elem::Boxed,
            0x1d => Elem::Array(Box::new(self.field_or_prop_type(r)?)),
            0x55 => {
                let name = r.ser_string()??;
                let (text, id) = self.reflection_type(&name);
                let underlying = id
                    .and_then(|id| self.underlying(id))
                    .unwrap_or(Primitive::I4);
                Elem::Enum(text, underlying)
            }
            other => Elem::Prim(primitive_of(other)?),
        })
    }

    fn value(&self, r: &mut Reader, elem: &Elem) -> Option<String> {
        Some(match elem {
            Elem::Prim(Primitive::String) => match r.ser_string()? {
                None => "null".into(),
                Some(text) => string_literal(&text.encode_utf16().collect::<Vec<_>>()),
            },
            Elem::Prim(p) => {
                let bytes = r.bytes(width(*p))?;
                let text = constant_literal(kind_of(*p), bytes)?;
                // Plain literals for the common int and bool cases.
                text.strip_prefix('(')
                    .and_then(|t| t.strip_suffix(')'))
                    .filter(|t| t.parse::<i64>().is_ok())
                    .map_or(text.clone(), str::to_string)
            }
            Elem::Type => match r.ser_string()? {
                None => "null".into(),
                Some(name) => format!("typeof({})", self.reflection_type(&name).0),
            },
            Elem::Boxed => {
                let elem = self.field_or_prop_type(r)?;
                let value = self.value(r, &elem)?;
                match elem {
                    Elem::Prim(Primitive::String) | Elem::Type | Elem::Array(_) => value,
                    _ => format!("(object){value}"),
                }
            }
            Elem::Enum(name, underlying) => {
                let bytes = r.bytes(width(*underlying))?;
                let text = constant_literal(kind_of(*underlying), bytes)?;
                format!("({name}){text}")
            }
            Elem::Array(inner) => {
                let count = r.u32()?;
                if count == u32::MAX {
                    return Some("null".into());
                }
                let element_type = match &**inner {
                    Elem::Prim(p) => TypeNamer::primitive(*p).to_string(),
                    Elem::Type => "global::System.Type".into(),
                    Elem::Boxed => "object".into(),
                    Elem::Enum(name, _) => name.clone(),
                    Elem::Array(_) => return None,
                };
                let items = (0..count)
                    .map(|_| self.value(r, inner))
                    .collect::<Option<Vec<_>>>()?;
                if items.is_empty() {
                    format!("new {element_type}[0]")
                } else {
                    format!("new {element_type}[] {{ {} }}", items.join(", "))
                }
            }
        })
    }

    /// A reflection type name (`Ns.Outer+Inner`1[[Arg, Asm]], Asm`) as C#,
    /// with the definition it names when one is loaded.
    fn reflection_type(&self, name: &str) -> (String, Option<TypeDefId>) {
        let (base, args, suffix, assembly) = split_reflection_name(name);
        let args: Vec<String> = args.iter().map(|a| self.reflection_type(a).0).collect();
        let (namespace, path) = match base.split_once('+') {
            Some((first, rest)) => {
                let (ns, n) = first.rsplit_once('.').unwrap_or(("", first));
                let mut names = vec![n];
                names.extend(rest.split('+'));
                (ns, names)
            }
            None => {
                let (ns, n) = base.rsplit_once('.').unwrap_or(("", base));
                (ns, vec![n])
            }
        };
        let id = self.universe().find_type(assembly, namespace, &path);
        let mut out = String::from("global::");
        for part in namespace.split('.').filter(|p| !p.is_empty()) {
            out.push_str(&ident(part));
            out.push('.');
        }
        let mut remaining = args.as_slice();
        for (i, n) in path.iter().enumerate() {
            if i > 0 {
                out.push('.');
            }
            let (n, arity) = split_arity(n);
            out.push_str(&ident(n));
            if arity > 0 {
                if remaining.len() >= arity {
                    out.push('<');
                    out.push_str(&remaining[..arity].join(", "));
                    out.push('>');
                    remaining = &remaining[arity..];
                } else {
                    out.push('<');
                    out.push_str(&",".repeat(arity - 1));
                    out.push('>');
                }
            }
        }
        out.push_str(&suffix);
        (out, id)
    }
}

/// (`Ns.Name`1`, the type arguments, the array suffix, the assembly).
fn split_reflection_name(name: &str) -> (&str, Vec<&str>, String, Option<&str>) {
    let name = name.trim();
    // The assembly: after the first comma outside brackets.
    let mut depth = 0i32;
    let mut end = name.len();
    for (i, c) in name.char_indices() {
        match c {
            '[' => depth += 1,
            ']' => depth -= 1,
            ',' if depth == 0 => {
                end = i;
                break;
            }
            _ => {}
        }
    }
    let assembly = (end < name.len())
        .then(|| name[end + 1..].trim())
        .map(|a| a.split(',').next().unwrap_or(a).trim());
    let mut ty = &name[..end];
    // Array, pointer and by-reference suffixes.
    let mut suffix = String::new();
    loop {
        if let Some(rest) = ty.strip_suffix('*') {
            suffix.insert(0, '*');
            ty = rest;
        } else if let Some(rest) = ty.strip_suffix('&') {
            ty = rest;
        } else if ty.ends_with(']') && !ty.ends_with("]]") {
            let open = ty.rfind('[').unwrap_or(0);
            let inside = &ty[open + 1..ty.len() - 1];
            if inside.chars().all(|c| c == ',' || c == '*') {
                suffix.insert_str(0, &format!("[{}]", ",".repeat(inside.matches(',').count())));
                ty = &ty[..open];
            } else {
                break;
            }
        } else {
            break;
        }
    }
    // Generic arguments: `Name`1[[A, Asm],[B, Asm]]` or `Name`1[A,B]`.
    let mut args = Vec::new();
    if let Some(open) = ty.find('[') {
        let inner = &ty[open + 1..ty.len().saturating_sub(1)];
        let mut depth = 0i32;
        let mut start = 0;
        for (i, c) in inner.char_indices() {
            match c {
                '[' => depth += 1,
                ']' => depth -= 1,
                ',' if depth == 0 => {
                    args.push(strip_brackets(&inner[start..i]));
                    start = i + 1;
                }
                _ => {}
            }
        }
        if start < inner.len() {
            args.push(strip_brackets(&inner[start..]));
        }
        ty = &ty[..open];
    }
    (ty, args, suffix, assembly)
}

fn strip_brackets(text: &str) -> &str {
    let text = text.trim();
    text.strip_prefix('[')
        .and_then(|t| t.strip_suffix(']'))
        .unwrap_or(text)
}

#[cfg(test)]
mod tests {
    use super::split_reflection_name;

    #[test]
    fn reflection_names_split() {
        let (base, args, suffix, assembly) = split_reflection_name(
            "System.Collections.Generic.Dictionary`2[[System.String, mscorlib],[A+B, Game]][], Lib",
        );
        assert_eq!(base, "System.Collections.Generic.Dictionary`2");
        assert_eq!(args, ["System.String, mscorlib", "A+B, Game"]);
        assert_eq!(suffix, "[]");
        assert_eq!(assembly, Some("Lib"));
        let (base, args, suffix, assembly) = split_reflection_name("Game.Kind");
        assert_eq!(
            (base, args.len(), suffix.as_str(), assembly),
            ("Game.Kind", 0, "", None)
        );
    }
}
