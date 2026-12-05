//! C# spelling of identifiers and types.
//!
//! Every type is written fully qualified with `global::`, so no `using`
//! directive or enclosing scope can change what a name binds to. Metadata names
//! that are not C# identifiers (compiler-generated `<>c`, `<Run>b__0_0`) are
//! mangled the same way wherever they appear, so definitions and references in
//! one output still match.

use fathom_cil::Token;
use fathom_cil::sig::{MethodSig, Primitive, TypeSig, header};
use fathom_cil::universe::ModuleId;
use fathom_cil::{TableId, Universe};

const KEYWORDS: &[&str] = &[
    "abstract",
    "as",
    "base",
    "bool",
    "break",
    "byte",
    "case",
    "catch",
    "char",
    "checked",
    "class",
    "const",
    "continue",
    "decimal",
    "default",
    "delegate",
    "do",
    "double",
    "else",
    "enum",
    "event",
    "explicit",
    "extern",
    "false",
    "finally",
    "fixed",
    "float",
    "for",
    "foreach",
    "goto",
    "if",
    "implicit",
    "in",
    "int",
    "interface",
    "internal",
    "is",
    "lock",
    "long",
    "namespace",
    "new",
    "null",
    "object",
    "operator",
    "out",
    "override",
    "params",
    "private",
    "protected",
    "public",
    "readonly",
    "ref",
    "return",
    "sbyte",
    "sealed",
    "short",
    "sizeof",
    "stackalloc",
    "static",
    "string",
    "struct",
    "switch",
    "this",
    "throw",
    "true",
    "try",
    "typeof",
    "uint",
    "ulong",
    "unchecked",
    "unsafe",
    "ushort",
    "using",
    "virtual",
    "void",
    "volatile",
    "while",
];

/// A metadata name as a C# identifier. Valid identifiers stay as they are,
/// keywords get `@`, and anything else has each invalid character replaced
/// by `_` behind a `__` prefix, which C# compilers never emit themselves.
pub fn ident(raw: &str) -> String {
    let valid = !raw.is_empty()
        && raw
            .chars()
            .enumerate()
            .all(|(index, c)| c == '_' || c.is_alphabetic() || (index > 0 && c.is_numeric()));
    if valid {
        return if KEYWORDS.contains(&raw) {
            format!("@{raw}")
        } else {
            raw.to_string()
        };
    }
    let mut out = String::from("__");
    for c in raw.chars() {
        out.push(if c == '_' || c.is_alphanumeric() {
            c
        } else {
            '_'
        });
    }
    out
}

/// A type name without its generic arity suffix, and that arity.
pub fn split_arity(raw: &str) -> (&str, usize) {
    match raw.rsplit_once('`') {
        Some((name, arity)) if !arity.is_empty() && arity.bytes().all(|b| b.is_ascii_digit()) => {
            (name, arity.parse().unwrap_or(0))
        }
        _ => (raw, 0),
    }
}

/// The C# names of generic parameters in scope: the type's, then the method's.
#[derive(Clone, Debug, Default)]
pub struct Generics {
    pub type_params: Vec<String>,
    pub method_params: Vec<String>,
}

/// Writes types of one module as C#.
pub struct TypeNamer<'u, 'a> {
    pub universe: &'u Universe<'a>,
    pub module: ModuleId,
}

/// The primitive a System type name stands for, if any.
pub fn primitive_named(universe: &Universe, module: ModuleId, token: Token) -> Option<Primitive> {
    let (namespace, names) = universe.full_name(module, token)?;
    if namespace != b"System" || names.len() != 1 {
        return None;
    }
    Some(match names[0] {
        b"Boolean" => Primitive::Bool,
        b"Char" => Primitive::Char,
        b"SByte" => Primitive::I1,
        b"Byte" => Primitive::U1,
        b"Int16" => Primitive::I2,
        b"UInt16" => Primitive::U2,
        b"Int32" => Primitive::I4,
        b"UInt32" => Primitive::U4,
        b"Int64" => Primitive::I8,
        b"UInt64" => Primitive::U8,
        b"Single" => Primitive::R4,
        b"Double" => Primitive::R8,
        b"String" => Primitive::String,
        b"Object" => Primitive::Object,
        b"IntPtr" => Primitive::IntPtr,
        b"UIntPtr" => Primitive::UIntPtr,
        b"TypedReference" => Primitive::TypedReference,
        b"Void" => Primitive::Void,
        _ => return None,
    })
}

impl TypeNamer<'_, '_> {
    /// `global::Ns.Outer<A>.Inner<B>` for a TypeDef or TypeRef token, with
    /// `args` distributed over the nesting levels by each level's arity.
    pub fn named(&self, token: Token, args: &[String]) -> Option<String> {
        let (namespace, names) = self.universe.full_name(self.module, token)?;
        let mut out = String::from("global::");
        let namespace = String::from_utf8_lossy(namespace);
        for part in namespace.split('.').filter(|part| !part.is_empty()) {
            out.push_str(&ident(part));
            out.push('.');
        }
        let mut remaining = args;
        for (index, name) in names.iter().enumerate() {
            if index > 0 {
                out.push('.');
            }
            let raw = String::from_utf8_lossy(name);
            let (name, arity) = split_arity(&raw);
            out.push_str(&ident(name));
            if arity > 0 && remaining.len() >= arity {
                out.push('<');
                out.push_str(&remaining[..arity].join(", "));
                out.push('>');
                remaining = &remaining[arity..];
            }
        }
        Some(out)
    }

    /// `global::System.Collections.Generic.Dictionary<,>` for a generic type
    /// definition, as `typeof` writes it; `None` when the type is not generic.
    pub fn open_generic(&self, token: Token) -> Option<String> {
        let (_, names) = self.universe.full_name(self.module, token)?;
        let total: usize = names
            .iter()
            .map(|n| split_arity(&String::from_utf8_lossy(n)).1)
            .sum();
        if total == 0 {
            return None;
        }
        let blanks = vec![String::new(); total];
        self.named(token, &blanks)
            .map(|text| text.replace("<, ", "<,").replace(", ", ","))
    }

    pub fn primitive(primitive: Primitive) -> &'static str {
        match primitive {
            Primitive::Void => "void",
            Primitive::Bool => "bool",
            Primitive::Char => "char",
            Primitive::I1 => "sbyte",
            Primitive::U1 => "byte",
            Primitive::I2 => "short",
            Primitive::U2 => "ushort",
            Primitive::I4 => "int",
            Primitive::U4 => "uint",
            Primitive::I8 => "long",
            Primitive::U8 => "ulong",
            Primitive::R4 => "float",
            Primitive::R8 => "double",
            Primitive::String => "string",
            Primitive::Object => "object",
            Primitive::IntPtr => "nint",
            Primitive::UIntPtr => "nuint",
            Primitive::TypedReference => "global::System.TypedReference",
        }
    }

    /// The C# spelling of `sig`. Managed pointers become `ref T`, which is only
    /// valid where C# allows a ref type; custom modifiers are dropped.
    pub fn ty(&self, sig: &TypeSig, generics: &Generics) -> Result<String, String> {
        Ok(match sig {
            TypeSig::Primitive(primitive) => Self::primitive(*primitive).to_string(),
            TypeSig::Type(_, token) => match primitive_named(self.universe, self.module, *token) {
                Some(primitive) => Self::primitive(primitive).to_string(),
                None => self.token_type(*token, &[], generics)?,
            },
            TypeSig::GenericInst(generic, args) => {
                let args = args
                    .iter()
                    .map(|a| self.ty(a, generics))
                    .collect::<Result<Vec<_>, _>>()?;
                match &**generic {
                    TypeSig::Type(_, token) => self.token_type(*token, &args, generics)?,
                    other => return Err(format!("generic instance of {other}")),
                }
            }
            TypeSig::Var(n) => generics
                .type_params
                .get(*n as usize)
                .cloned()
                .ok_or_else(|| format!("type parameter !{n} is not in scope"))?,
            TypeSig::MVar(n) => generics
                .method_params
                .get(*n as usize)
                .cloned()
                .ok_or_else(|| format!("method type parameter !!{n} is not in scope"))?,
            TypeSig::Ptr(inner) => format!("{}*", self.ty(inner, generics)?),
            TypeSig::ByRef(inner) => format!("ref {}", self.ty(inner, generics)?),
            TypeSig::Modified { ty, .. } | TypeSig::Pinned(ty) => self.ty(ty, generics)?,
            TypeSig::SzArray(_) | TypeSig::Array(..) => {
                // C# writes rank specifiers outermost first after the innermost
                // element type: an array of int[,] is int[][,].
                let mut ranks = String::new();
                let mut element = sig;
                loop {
                    match element {
                        TypeSig::SzArray(inner) => {
                            ranks.push_str("[]");
                            element = inner;
                        }
                        TypeSig::Array(inner, shape) => {
                            if shape.lower_bounds.iter().any(|&b| b != 0) {
                                return Err("array with non-zero lower bounds".into());
                            }
                            ranks.push('[');
                            ranks.push_str(&",".repeat(shape.rank.saturating_sub(1) as usize));
                            ranks.push(']');
                            element = inner;
                        }
                        _ => break,
                    }
                }
                format!("{}{ranks}", self.ty(element, generics)?)
            }
            TypeSig::FnPtr(method) => self.function_pointer(method, generics)?,
        })
    }

    fn token_type(
        &self,
        token: Token,
        args: &[String],
        generics: &Generics,
    ) -> Result<String, String> {
        if token.table_id() == Some(TableId::TypeSpec) {
            let module = self.universe.module(self.module);
            let row = fathom_cil::tables::TypeSpecRow::read(&module.metadata().tables, token.rid())
                .map_err(|e| e.to_string())?;
            let blob = module
                .metadata()
                .blobs
                .get(row.signature.0)
                .map_err(|e| e.to_string())?;
            let spec = fathom_cil::sig::type_spec(blob).map_err(|e| e.to_string())?;
            return self.ty(&spec, generics);
        }
        self.named(token, args)
            .ok_or_else(|| format!("type {:#010x} has no name", token.0))
    }

    fn function_pointer(&self, method: &MethodSig, generics: &Generics) -> Result<String, String> {
        let convention = match method.header & header::KIND_MASK {
            0 => "",
            0x01 => " unmanaged[Cdecl]",
            0x02 => " unmanaged[Stdcall]",
            0x03 => " unmanaged[Thiscall]",
            0x04 => " unmanaged[Fastcall]",
            0x09 => " unmanaged",
            other => return Err(format!("function pointer calling convention {other:#x}")),
        };
        let mut parts = Vec::new();
        for param in &method.params {
            parts.push(self.ty(param, generics)?);
        }
        parts.push(self.ty(&method.ret, generics)?);
        Ok(format!("delegate*{convention}<{}>", parts.join(", ")))
    }
}

/// A C# character literal for a printable ASCII character or one with a
/// simple escape (`'{'`, `'\n'`); `None` for any other code unit.
pub fn char_literal(unit: u16) -> Option<String> {
    Some(match unit {
        0x27 => "'\\''".into(),
        0x5c => "'\\\\'".into(),
        0x0a => "'\\n'".into(),
        0x0d => "'\\r'".into(),
        0x09 => "'\\t'".into(),
        0x00 => "'\\0'".into(),
        0x20..=0x7e => format!("'{}'", unit as u8 as char),
        _ => return None,
    })
}

/// A C# string literal for UTF-16 code units. Printable characters are
/// written as they are; quotes, backslashes, the usual control characters
/// and anything invisible or ambiguous (other controls, format characters,
/// spaces other than the space, line separators, private use, unpaired
/// surrogates) as escapes.
pub fn string_literal(units: &[u16]) -> String {
    let mut out = String::from("\"");
    for decoded in char::decode_utf16(units.iter().copied()) {
        match decoded {
            Ok('"') => out.push_str("\\\""),
            Ok('\\') => out.push_str("\\\\"),
            Ok('\n') => out.push_str("\\n"),
            Ok('\r') => out.push_str("\\r"),
            Ok('\t') => out.push_str("\\t"),
            Ok('\0') => out.push_str("\\0"),
            Ok(c) if printable(c) => out.push(c),
            Ok(c) => {
                let mut buffer = [0u16; 2];
                for unit in c.encode_utf16(&mut buffer) {
                    out.push_str(&format!("\\u{:04x}", unit));
                }
            }
            Err(error) => out.push_str(&format!("\\u{:04x}", error.unpaired_surrogate())),
        }
    }
    out.push('"');
    out
}

/// Whether a character shows as itself in source: not a control, format
/// character (zero-width and direction marks among them), space other than
/// U+0020, line or paragraph separator, private use or noncharacter, and in
/// the planes with assigned characters.
fn printable(c: char) -> bool {
    let code = c as u32;
    if c == ' ' {
        return true;
    }
    if c.is_control() || c.is_whitespace() {
        return false;
    }
    let format = matches!(
        code,
        0x00ad
            | 0x0600..=0x0605
            | 0x061c
            | 0x06dd
            | 0x070f
            | 0x0890..=0x0891
            | 0x08e2
            | 0x115f..=0x1160
            | 0x17b4..=0x17b5
            | 0x180b..=0x180f
            | 0x200b..=0x200f
            | 0x202a..=0x202e
            | 0x2060..=0x206f
            | 0x3164
            | 0xfe00..=0xfe0f
            | 0xfeff
            | 0xffa0
            | 0xfff0..=0xfffb
            | 0x110bd
            | 0x110cd
            | 0x13430..=0x1343f
            | 0x1bca0..=0x1bca3
            | 0x1d173..=0x1d17a
    );
    let private_or_none = matches!(code, 0xe000..=0xf8ff | 0xfdd0..=0xfdef)
        || code & 0xfffe == 0xfffe
        || code >= 0xe0000;
    !format && !private_or_none
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn identifiers() {
        assert_eq!(ident("Run"), "Run");
        assert_eq!(ident("class"), "@class");
        assert_eq!(ident("<>c__DisplayClass0_0"), "____c__DisplayClass0_0");
        assert_eq!(ident("<Run>b__0_0"), "___Run_b__0_0");
        assert_eq!(ident("9lives"), "__9lives");
        assert_eq!(split_arity("Dictionary`2"), ("Dictionary", 2));
        assert_eq!(split_arity("Plain"), ("Plain", 0));
    }

    #[test]
    fn char_literals() {
        assert_eq!(char_literal(b'{' as u16).as_deref(), Some("'{'"));
        assert_eq!(char_literal(b'\'' as u16).as_deref(), Some("'\\''"));
        assert_eq!(char_literal(b'\\' as u16).as_deref(), Some("'\\\\'"));
        assert_eq!(char_literal(10).as_deref(), Some("'\\n'"));
        assert_eq!(char_literal(0xe9), None);
    }

    #[test]
    fn string_literals() {
        let units: Vec<u16> = "a\"b\\\n\u{e9}\u{2014}A\u{e7}\u{131}ld\u{131}! \u{1f600}"
            .encode_utf16()
            .collect();
        assert_eq!(
            string_literal(&units),
            "\"a\\\"b\\\\\\n\u{e9}\u{2014}A\u{e7}\u{131}ld\u{131}! \u{1f600}\""
        );
        // Invisible and line-breaking characters, and broken surrogates.
        let units: Vec<u16> = vec![0x200b, 0x2028, 0xa0, 0x85, 0xd800, 0x41];
        assert_eq!(
            string_literal(&units),
            "\"\\u200b\\u2028\\u00a0\\u0085\\ud800A\""
        );
    }
}
