//! Type and member declarations of one module.

use crate::body::{BodyWriter, MethodContext};
use crate::names::{Generics, TypeNamer, ident, split_arity};
use fathom_cil::Token;
use fathom_cil::det::{HashMap, HashSet};
use fathom_cil::sig::{self, MethodSig, Primitive, TypeKind, TypeSig};
use fathom_cil::tables::*;
use fathom_cil::universe::{MemberDef, MemberTarget, MethodDefId, ModuleId, TypeDefId};
use fathom_cil::{Importer, TableId, Universe};
use std::collections::BTreeMap;

/// Counts for one translated module.
#[derive(Clone, Debug, Default)]
pub struct Stats {
    pub types: usize,
    pub methods: usize,
    /// Methods whose body could not be written, by reason.
    pub unsupported: BTreeMap<String, usize>,
    pub unsupported_methods: Vec<String>,
    /// Method bodies with at least one region left in the goto form.
    pub goto_methods: usize,
}

impl Stats {
    pub fn unsupported_count(&self) -> usize {
        self.unsupported.values().sum()
    }
}

fn unmodified(sig: &TypeSig) -> &TypeSig {
    match sig {
        TypeSig::Modified { ty, .. } | TypeSig::Pinned(ty) => unmodified(ty),
        other => other,
    }
}

fn string(universe: &Universe, module: ModuleId, index: StringIndex) -> String {
    universe
        .module(module)
        .metadata()
        .strings
        .get(index.0)
        .unwrap_or_default()
}

/// Names of a type's events and properties, which a field or method may not reuse.
fn member_names(universe: &Universe, module: ModuleId, type_rid: u32) -> HashSet<String> {
    let metadata = universe.module(module).metadata();
    let mut names = HashSet::default();
    for event in metadata.type_events(type_rid).unwrap_or_default() {
        if let Ok(row) = EventRow::read(&metadata.tables, event) {
            names.insert(string(universe, module, row.name));
        }
    }
    for property in metadata.type_properties(type_rid).unwrap_or_default() {
        if let Ok(row) = PropertyRow::read(&metadata.tables, property) {
            names.insert(string(universe, module, row.name));
        }
    }
    names
}

fn type_simple_name(universe: &Universe, module: ModuleId, type_rid: u32) -> String {
    TypeDefRow::read(&universe.module(module).metadata().tables, type_rid)
        .map(|row| {
            split_arity(&string(universe, module, row.name))
                .0
                .to_string()
        })
        .unwrap_or_default()
}

/// The C# name of a field, renamed when it collides with an event or
/// property of its type (a field-like event's backing field) or with the type.
pub fn field_name(universe: &Universe, module: ModuleId, rid: u32) -> String {
    let metadata = universe.module(module).metadata();
    let Ok(row) = FieldRow::read(&metadata.tables, rid) else {
        return format!("field{rid}");
    };
    let raw = string(universe, module, row.name);
    let owner = universe
        .module(module)
        .relations
        .field_owner
        .get(&rid)
        .copied()
        .unwrap_or(0);
    let name = ident(&raw);
    if member_names(universe, module, owner).contains(&raw)
        || type_simple_name(universe, module, owner) == raw
    {
        format!("{name}__field")
    } else {
        name
    }
}

/// The C# name of a method (`.ctor` and `.cctor` stay as they are).
pub fn method_name(universe: &Universe, module: ModuleId, rid: u32) -> String {
    let metadata = universe.module(module).metadata();
    let Ok(row) = MethodDefRow::read(&metadata.tables, rid) else {
        return format!("method{rid}");
    };
    let raw = string(universe, module, row.name);
    if raw == ".ctor" || raw == ".cctor" {
        return raw;
    }
    let owner = universe
        .module(module)
        .relations
        .method_owner
        .get(&rid)
        .copied()
        .unwrap_or(0);
    let name = ident(&raw);
    if type_simple_name(universe, module, owner) == raw {
        format!("{name}__method")
    } else {
        name
    }
}

/// `ref`, `out`, `in` or empty for each parameter of method `id`.
/// A constant of element type `kind` stored as `blob`, as a C# literal.
pub fn constant_literal(kind: u8, blob: &[u8]) -> Option<String> {
    let le = |n: usize| -> Option<u64> {
        let bytes = blob.get(..n)?;
        let mut value = 0u64;
        for (i, b) in bytes.iter().enumerate() {
            value |= u64::from(*b) << (8 * i);
        }
        Some(value)
    };
    Some(match kind {
        0x02 => {
            if le(1)? != 0 {
                "true".into()
            } else {
                "false".into()
            }
        }
        0x03 => {
            let unit = le(2)? as u16;
            crate::names::char_literal(unit).unwrap_or_else(|| format!("'\\u{unit:04x}'"))
        }
        0x04 => format!("(sbyte)({})", le(1)? as u8 as i8),
        0x05 => format!("(byte){}", le(1)?),
        0x06 => format!("(short)({})", le(2)? as u16 as i16),
        0x07 => format!("(ushort){}", le(2)?),
        0x08 => {
            let v = le(4)? as u32 as i32;
            if v == i32::MIN {
                "(-2147483647 - 1)".into()
            } else {
                format!("({v})")
            }
        }
        0x09 => format!("{}u", le(4)?),
        0x0a => {
            let v = le(8)? as i64;
            if v == i64::MIN {
                "(-9223372036854775807L - 1L)".into()
            } else {
                format!("({v}L)")
            }
        }
        0x0b => format!("{}ul", le(8)?),
        0x0c => {
            let v = f32::from_bits(le(4)? as u32);
            if v.is_nan() {
                "float.NaN".into()
            } else if v.is_infinite() {
                if v > 0.0 {
                    "float.PositiveInfinity".into()
                } else {
                    "float.NegativeInfinity".into()
                }
            } else {
                format!("({v:?}f)")
            }
        }
        0x0d => {
            let v = f64::from_bits(le(8)?);
            if v.is_nan() {
                "double.NaN".into()
            } else if v.is_infinite() {
                if v > 0.0 {
                    "double.PositiveInfinity".into()
                } else {
                    "double.NegativeInfinity".into()
                }
            } else {
                format!("({v:?}d)")
            }
        }
        0x0e => {
            let units: Vec<u16> = blob
                .chunks_exact(2)
                .map(|p| u16::from_le_bytes([p[0], p[1]]))
                .collect();
            crate::names::string_literal(&units)
        }
        0x12 => "null".into(),
        _ => return None,
    })
}

/// An integer constant of element type `kind` stored as `blob`.
pub fn constant_integer(kind: u8, blob: &[u8]) -> Option<i128> {
    let le = |n: usize| -> Option<u64> {
        let bytes = blob.get(..n)?;
        let mut value = 0u64;
        for (i, b) in bytes.iter().enumerate() {
            value |= u64::from(*b) << (8 * i);
        }
        Some(value)
    };
    Some(match kind {
        0x02 | 0x05 => le(1)?.into(),
        0x03 | 0x07 => le(2)?.into(),
        0x04 => (le(1)? as u8 as i8).into(),
        0x06 => (le(2)? as u16 as i16).into(),
        0x08 => (le(4)? as u32 as i32).into(),
        0x09 => le(4)?.into(),
        0x0a => (le(8)? as i64).into(),
        0x0b => le(8)?.into(),
        _ => return None,
    })
}

/// The members of enum `id` that make up `value`: the first member of
/// that value, or for a `[Flags]` enum, members with disjoint bits that
/// together are the value (ascending). `None` when no such members exist.
pub fn enum_members(universe: &Universe, id: TypeDefId, value: i128) -> Option<Vec<String>> {
    let module = universe.module(id.module);
    let metadata = module.metadata();
    let mut members: Vec<(i128, String)> = Vec::new();
    for field in metadata.type_fields(id.rid).ok()? {
        let Ok(row) = FieldRow::read(&metadata.tables, field) else {
            continue;
        };
        // Static literal fields: the members.
        if row.flags & 0x50 != 0x50 {
            continue;
        }
        if is_obsolete_error(universe, id.module, Token::new(TableId::Field, field)) {
            continue;
        }
        let Some(&constant) = module
            .relations
            .constant
            .get(&Token::new(TableId::Field, field))
        else {
            continue;
        };
        let Ok(constant) = ConstantRow::read(&metadata.tables, constant) else {
            continue;
        };
        let blob = metadata.blobs.get(constant.value.0).unwrap_or_default();
        if let Some(member) = constant_integer(constant.kind, blob) {
            members.push((member, field_name(universe, id.module, field)));
        }
    }
    if let Some((_, name)) = members.iter().find(|(member, _)| *member == value) {
        return Some(vec![name.clone()]);
    }
    let flags = has_attribute_in(
        universe,
        id.module,
        Token::new(TableId::TypeDef, id.rid),
        "System",
        "FlagsAttribute",
    );
    if !flags || value <= 0 {
        return None;
    }
    let mut sorted: Vec<&(i128, String)> = members.iter().filter(|(m, _)| *m > 0).collect();
    sorted.sort_by(|a, b| b.0.cmp(&a.0));
    let mut rest = value;
    let mut parts = Vec::new();
    for (member, name) in sorted {
        if rest & member == *member {
            parts.push((*member, name.clone()));
            rest &= !member;
        }
    }
    if rest != 0 || parts.len() < 2 {
        return None;
    }
    parts.sort();
    Some(parts.into_iter().map(|(_, name)| name).collect())
}

/// Whether `parent` carries a custom attribute of type `namespace.name`.
/// Whether `parent` carries `[System.ObsoleteAttribute(..., true)]`, whose
/// use is a compile error (`CS0619`) rather than a warning.
fn is_obsolete_error(universe: &Universe, module: ModuleId, parent: Token) -> bool {
    let m = universe.module(module);
    let metadata = m.metadata();
    let tables = &metadata.tables;
    m.relations
        .custom_attributes
        .get(&parent)
        .into_iter()
        .flatten()
        .any(|&rid| {
            let Ok(row) = CustomAttributeRow::read(tables, rid) else {
                return false;
            };
            let (owner, sig_blob) = match row.constructor.table_id() {
                Some(TableId::MemberRef) => {
                    let Ok(mr) = MemberRefRow::read(tables, row.constructor.rid()) else {
                        return false;
                    };
                    (
                        mr.class,
                        metadata.blobs.get(mr.signature.0).unwrap_or_default(),
                    )
                }
                Some(TableId::MethodDef) => {
                    let Ok(md) = MethodDefRow::read(tables, row.constructor.rid()) else {
                        return false;
                    };
                    let Some(&o) = m.relations.method_owner.get(&row.constructor.rid()) else {
                        return false;
                    };
                    (
                        Token::new(TableId::TypeDef, o),
                        metadata.blobs.get(md.signature.0).unwrap_or_default(),
                    )
                }
                _ => return false,
            };
            let is_obsolete = universe
                .full_name(module, owner)
                .is_some_and(|(ns, names)| {
                    ns == b"System" && names.last() == Some(&b"ObsoleteAttribute".as_slice())
                });
            if !is_obsolete {
                return false;
            }
            let Ok(sig) = sig::method(sig_blob) else {
                return false;
            };
            if sig.params.len() != 2
                || !matches!(
                    unmodified(&sig.params[0]),
                    TypeSig::Primitive(Primitive::String)
                )
                || !matches!(
                    unmodified(&sig.params[1]),
                    TypeSig::Primitive(Primitive::Bool)
                )
            {
                return false;
            }
            let blob = metadata.blobs.get(row.value.0).unwrap_or_default();
            if blob.get(..2) != Some(&[0x01, 0x00]) {
                return false;
            }
            let mut pos = 2usize;
            let Some(&first) = blob.get(pos) else {
                return false;
            };
            if first == 0xff {
                pos += 1;
            } else {
                let (len, used) = if first & 0x80 == 0 {
                    (usize::from(first), 1)
                } else if first & 0xc0 == 0x80 {
                    let Some(&b1) = blob.get(pos + 1) else {
                        return false;
                    };
                    (((usize::from(first & 0x3f)) << 8) | usize::from(b1), 2)
                } else if first & 0xe0 == 0xc0 {
                    let Some(bs) = blob.get(pos + 1..pos + 4) else {
                        return false;
                    };
                    (
                        ((usize::from(first & 0x1f)) << 24)
                            | (usize::from(bs[0]) << 16)
                            | (usize::from(bs[1]) << 8)
                            | usize::from(bs[2]),
                        4,
                    )
                } else {
                    return false;
                };
                pos = match pos.checked_add(used).and_then(|p| p.checked_add(len)) {
                    Some(p) => p,
                    None => return false,
                };
            }
            blob.get(pos) == Some(&1)
        })
}

pub fn has_attribute_in(
    universe: &Universe,
    module: ModuleId,
    parent: Token,
    namespace: &str,
    name: &str,
) -> bool {
    let m = universe.module(module);
    let tables = &m.metadata().tables;
    m.relations
        .custom_attributes
        .get(&parent)
        .into_iter()
        .flatten()
        .any(|&rid| {
            let Ok(row) = CustomAttributeRow::read(tables, rid) else {
                return false;
            };
            let owner = match row.constructor.table_id() {
                Some(TableId::MemberRef) => MemberRefRow::read(tables, row.constructor.rid())
                    .ok()
                    .map(|r| r.class),
                Some(TableId::MethodDef) => m
                    .relations
                    .method_owner
                    .get(&row.constructor.rid())
                    .map(|&o| Token::new(TableId::TypeDef, o)),
                _ => None,
            };
            owner
                .and_then(|owner| universe.full_name(module, owner))
                .is_some_and(|(ns, names)| {
                    ns == namespace.as_bytes() && names.last() == Some(&name.as_bytes())
                })
        })
}

pub fn param_modes(
    universe: &Universe,
    id: MethodDefId,
    signature: &MethodSig,
) -> Vec<&'static str> {
    let module = universe.module(id.module);
    let metadata = module.metadata();
    let params: HashMap<u16, (u16, u32)> = metadata
        .method_params(id.rid)
        .unwrap_or_default()
        .into_iter()
        .filter_map(|rid| Some((ParamRow::read(&metadata.tables, rid).ok()?, rid)))
        .map(|(row, rid)| (row.sequence, (row.flags, rid)))
        .collect();
    signature
        .params
        .iter()
        .enumerate()
        .map(|(index, param)| {
            let (flags, rid) = params.get(&(index as u16 + 1)).copied().unwrap_or((0, 0));
            // A non-virtual `in` parameter is `[In, IsReadOnly] ref`, a
            // `ref readonly` one `[RequiresLocation] ref`; both take `in`.
            let attribute = |name: &str| {
                rid != 0
                    && has_attribute_in(
                        universe,
                        id.module,
                        Token::new(TableId::Param, rid),
                        "System.Runtime.CompilerServices",
                        name,
                    )
            };
            let read_only = || attribute("IsReadOnlyAttribute");
            let requires_location = || attribute("RequiresLocationAttribute");
            match param {
                TypeSig::Modified {
                    required: true,
                    modifier,
                    ty,
                } if matches!(**ty, TypeSig::ByRef(_)) => {
                    let name = match **modifier {
                        TypeSig::Type(_, token) => universe.full_name(id.module, token),
                        _ => None,
                    };
                    if name
                        .is_some_and(|(_, names)| names.last() == Some(&b"InAttribute".as_slice()))
                    {
                        "in"
                    } else {
                        "ref"
                    }
                }
                TypeSig::ByRef(_) if flags & 0x2 != 0 && flags & 0x1 == 0 => "out",
                TypeSig::ByRef(_) if flags & 0x1 != 0 && read_only() => "in",
                TypeSig::ByRef(_) if requires_location() => "in",
                TypeSig::ByRef(_) => "ref",
                _ => "",
            }
        })
        .collect()
}

/// The initial data of field `rid` (a FieldRVA row), sized by its type.
pub fn rva_data<'a>(
    universe: &Universe<'a>,
    module: ModuleId,
    rid: u32,
) -> Result<&'a [u8], String> {
    let loaded = universe.module(module);
    let tables = &loaded.metadata().tables;
    let rva_row = loaded
        .relations
        .field_rva
        .get(&rid)
        .ok_or("field without data")?;
    let rva = FieldRvaRow::read(tables, *rva_row)
        .map_err(|e| e.to_string())?
        .rva;
    let field = FieldRow::read(tables, rid).map_err(|e| e.to_string())?;
    let blob = loaded
        .metadata()
        .blobs
        .get(field.signature.0)
        .map_err(|e| e.to_string())?;
    let size = match sig::field(blob).map_err(|e| e.to_string())? {
        TypeSig::Type(_, size_type) => {
            let id = universe
                .resolve_type_token(module, size_type)
                .map_err(|e| e.to_string())?;
            let layout = universe
                .module(id.module)
                .relations
                .class_layout
                .get(&id.rid)
                .ok_or("data field type without size")?;
            ClassLayoutRow::read(&universe.module(id.module).metadata().tables, *layout)
                .map_err(|e| e.to_string())?
                .class_size
        }
        TypeSig::Primitive(p) => match p {
            Primitive::I8 | Primitive::U8 | Primitive::R8 => 8,
            Primitive::I4 | Primitive::U4 | Primitive::R4 => 4,
            Primitive::I2 | Primitive::U2 | Primitive::Char => 2,
            _ => 1,
        },
        _ => return Err("field data of unexpected type".into()),
    };
    loaded
        .assembly
        .pe
        .slice(rva, size)
        .map_err(|e| e.to_string())
}

/// Whether a lambda can capture `receiver` (in the body `text`) in place of
/// the value the delegate was bound to: `this`, a static or field path, a
/// temporary (declared where assigned), or a local declared where it is
/// assigned and never assigned again.
fn captures_safely(text: &str, receiver: &str) -> bool {
    // `<>c.<>9`, the one instance of the class holding lambdas that
    // capture nothing, possibly cast to its own type.
    if receiver.is_empty()
        || receiver == "this"
        || receiver.trim_end_matches(')').ends_with(".____9")
    {
        return true;
    }
    if receiver.contains('.') {
        return receiver.split('.').all(|part| {
            part.chars()
                .all(|c| c.is_alphanumeric() || c == '_' || c == ':')
        });
    }
    let digits = |s: &str| !s.is_empty() && s.chars().all(|c| c.is_ascii_digit());
    if let Some(rest) = receiver.strip_prefix('v')
        && digits(rest)
    {
        return true;
    }
    if receiver.strip_prefix('l').is_some_and(digits) {
        let assignment = format!("{receiver} = ");
        let mut declared = false;
        for line in text.lines() {
            let line = line.trim_start();
            if line.starts_with(&assignment) {
                return false;
            }
            if let Some(at) = line.find(&format!(" {assignment}"))
                && !line[..at].contains('=')
                && !line[..at].contains('(')
            {
                if declared {
                    return false;
                }
                declared = true;
            }
        }
        return declared;
    }
    false
}

pub struct ModuleWriter<'u, 'a> {
    universe: &'u Universe<'a>,
    module: ModuleId,
    namer: TypeNamer<'u, 'a>,
    out: Vec<String>,
    indent: usize,
    pub stats: Stats,
    accessors: HashSet<u32>,
    nested: HashMap<u32, Vec<u32>>,
    /// Whether a field's data needed the pinning helper.
    uses_runtime: bool,
    /// Whether a method pins an object, which `PinTarget` (and `Unsafe`) serves.
    uses_pin_target: bool,
    /// The lines of the operator C# needs next to the one just written.
    missing_operator: Option<Vec<String>>,
    /// Constructor bodies of the type being written, translated before its
    /// fields so their field initializers can go on the declarations.
    ctor_bodies: HashMap<u32, (String, Option<String>)>,
    /// Field initializers of the type being written, by field name.
    field_initializers: HashMap<String, String>,
    /// Auto-property candidates of the type being written.
    auto_properties: Vec<AutoProperty>,
    /// (backing field, property) of every collapsed auto-property, for
    /// code elsewhere that names the field.
    collapsed: Vec<(String, String)>,
    /// IL accesses to each `<Name>k__BackingField` field row in this module.
    backing_uses: HashMap<u32, Vec<BackingFieldUse>>,
    /// Number of `<Name>k__BackingField` fields in this module with each C# identifier.
    backing_name_counts: HashMap<String, usize>,
    /// For each `(caller_method, backing_cs_name)`, the distinct backing field rows
    /// accessed by that method (`Some(rid)` in this module, `None` in another module).
    method_backing_fields: HashMap<(u32, String), Vec<Option<u32>>>,
    /// The type being written has async methods, which cannot be in an
    /// unsafe context: its other members are marked unsafe one by one.
    safe_type: bool,
    /// Whether the last body written was an async method's, so its
    /// declaration says `async`.
    last_async: bool,
    /// The primary constructor of the type being written: its method, its
    /// parameter list and its base constructor arguments (`(a, b)`).
    primary: Option<(u32, String, String)>,
    /// Fields of closure classes the method being written and its lambdas
    /// use.
    closure_fields: crate::closures::Fields,
    /// Compiler-generated types and methods, left out when nothing else
    /// refers to them once their lambdas are written in place.
    generated: Vec<Generated>,
    /// When set, the method rows whose code was not recovered: their bodies
    /// and the bodies this writer cannot translate go between fallback
    /// marker lines.
    fallbacks: Option<HashSet<u32>>,
    /// The type (row) whose body the next line is in, 0 outside any type
    /// and namespace, or `NAMESPACE_SCOPE` and an index into
    /// `namespace_scopes` in a namespace's block. A type's attributes and
    /// declaration line are in the scope around it, as C# resolves them.
    scope: u32,
    namespace_scopes: Vec<String>,
    /// The scope of each line of `out`.
    scopes: Vec<u32>,
    /// The lines `start..end` of `out` that write a member, with the
    /// methods (rows) it stands for: a method, or a property's or event's
    /// accessors.
    member_spans: Vec<(Vec<u32>, usize, usize)>,
    /// The methods written inside others so far (a lambda, a local
    /// function, a state machine's methods), in order: what a member's
    /// span adds to it is written inside that member. An attempt that is
    /// given up takes its entries back out.
    inlined: Vec<u32>,
    /// For each of `member_spans`, the methods written inside it.
    member_inlined: Vec<Vec<u32>>,
    /// For each method whose body was written, the methods written inside
    /// that body (a constructor's is written before its member is).
    body_inlined: HashMap<u32, Vec<u32>>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum BackingAccessKind {
    Read,
    Write,
    Address,
}

struct BackingFieldUse {
    caller_method: u32,
    caller_owner: u32,
    kind: BackingAccessKind,
}

/// A property whose accessors the compiler generated around a backing
/// field, written in lines `start..end`, which may be written as
/// `{ get; set; }` instead.
struct AutoProperty {
    start: usize,
    /// The line of the declaration, after any attribute lines.
    head_at: usize,
    end: usize,
    /// The backing field's name as written (`___Name_k__BackingField`).
    backing: String,
    field_rid: Option<u32>,
    owner_rid: u32,
    getter: Option<u32>,
    setter: Option<u32>,
    is_init: bool,
    name: String,
    /// The declaration up to the accessors (`public int Name`).
    head: String,
    /// `get; set;`, `get; private set;`, `get; init;` or `get;`.
    accessors: String,
    has_setter: bool,
}

/// Where [`ModuleWriter::write_all`] wrote what, in lines of its output.
#[derive(Default)]
struct ModuleLayout {
    /// The lines before the first namespace: the file's header.
    header: usize,
    /// Each namespace block's opening lines and closing line (none for
    /// the global namespace).
    blocks: Vec<(std::ops::Range<usize>, Option<usize>)>,
    /// Each top-level type, its block and its lines.
    types: Vec<(u32, Option<usize>, std::ops::Range<usize>)>,
    /// The field data helpers' lines, when written.
    runtime: Option<std::ops::Range<usize>>,
}

/// One file of [`ModuleWriter::write_types`]: a top-level type.
#[derive(Clone, Debug)]
pub struct TypeText {
    /// The type's TypeDef row; 0 for the field data helpers.
    pub rid: u32,
    /// Its namespace and name, as the metadata has them.
    pub namespace: String,
    pub name: String,
    /// The file's lines.
    pub lines: Vec<String>,
    /// The members written in it, in order.
    pub members: Vec<Member>,
}

/// A member of a [`TypeText`]: the methods (rows) it stands for (a method,
/// or a property's or event's accessors), the methods written inside it
/// (lambdas, local functions, and the state machine of an async method or
/// an iterator), and its lines, from its first attribute or, without one,
/// its declaration.
#[derive(Clone, Debug)]
pub struct Member {
    pub methods: Vec<u32>,
    pub inside: Vec<u32>,
    pub lines: std::ops::Range<usize>,
}

/// Stands for a line removed after it was written (line numbers recorded
/// for other members must stay valid); dropped when the output is joined.
const REMOVED_LINE: &str = "\u{0}";

/// Lines `start..end` of the output declare a compiler-generated member
/// that `name` refers to; a type's references also start with `qualified`
/// (its outermost generic type, when one encloses it).
struct Generated {
    start: usize,
    end: usize,
    name: String,
    qualified: Option<String>,
    /// For a lambda or local function written as a method, its row; for a
    /// state machine, its `MoveNext`. When no method's text holds that
    /// method (see `ModuleWriter::inlined`), because the method that makes
    /// it has a pseudocode body, say, this is where its code is, and it
    /// stays.
    code: Option<u32>,
}

/// Whether a type name is one compilers give closure classes and the
/// holders of lambdas that capture nothing.
fn is_generated_type(raw: &str) -> bool {
    raw == "<>c"
        || raw.starts_with("<>c__")
        || is_state_machine_name(raw)
        || raw.starts_with("<PrivateImplementationDetails>")
        || (raw.starts_with('<') && raw.contains(">c__AnonStorey"))
}

/// Whether a type name is one compilers give async and iterator state
/// machines: `<Run>d__3`, or `<<Run>b__0_0>d` for a lambda's and
/// `<<Run>g__Local|0_0>d` for a local function's.
fn is_state_machine_name(raw: &str) -> bool {
    raw.starts_with('<') && (raw.contains(">d__") || raw.ends_with(">d"))
}

fn is_lambda_name(raw: &str) -> bool {
    raw.starts_with('<') && (raw.contains(">b__") || raw.contains(">g__"))
}

/// Which output lines declare generated members nothing refers to. A
/// member with a body marked for the caller to fill in (see
/// `crate::decompile_module_marked`) stays: an async method's state
/// machine whose `MoveNext` did not lift, say, holds the method's code.
/// So does a lambda, local function or state machine that is not written
/// inside another method (`inlined`), with the type around it.
fn unused_lines(out: &[String], generated: &[Generated], inlined: &[u32]) -> Vec<bool> {
    let is_word = |c: char| c.is_alphanumeric() || c == '_' || c == '@';
    // A lambda, local function or state machine no other method's text
    // holds: its code is here only. So is the code of the generated type
    // around it.
    let inlined: HashSet<u32> = inlined.iter().copied().collect();
    let only_here: Vec<(usize, usize)> = generated
        .iter()
        .filter(|g| g.code.is_some_and(|rid| !inlined.contains(&rid)))
        .map(|g| (g.start, g.end))
        .collect();
    let marked = |member: &Generated| {
        out[member.start..member.end]
            .iter()
            .any(|line| line.trim_start().starts_with(crate::FALLBACK_MARK))
            || only_here
                .iter()
                .any(|&(start, end)| member.start <= start && end <= member.end)
    };
    let wanted: HashSet<&str> = generated.iter().map(|g| g.name.as_str()).collect();
    let mut mentions: HashMap<&str, Vec<usize>> = HashMap::default();
    for (index, line) in out.iter().enumerate() {
        for word in line.split(|c: char| !is_word(c)) {
            if wanted.contains(word) {
                let lines = mentions.entry(word).or_default();
                if lines.last() != Some(&index) {
                    lines.push(index);
                }
            }
        }
    }
    let refers = |line: &str, member: &Generated| match &member.qualified {
        None => true,
        Some(qualified) => line.match_indices(qualified.as_str()).any(|(at, _)| {
            !line[at + qualified.len()..]
                .chars()
                .next()
                .is_some_and(is_word)
        }),
    };
    let mut removed = vec![false; out.len()];
    let mut gone = vec![false; generated.len()];
    loop {
        let mut changed = false;
        for (index, member) in generated.iter().enumerate() {
            if gone[index] {
                continue;
            }
            let used = mentions.get(member.name.as_str()).is_some_and(|lines| {
                lines.iter().any(|&line| {
                    (line < member.start || line >= member.end)
                        && !removed[line]
                        && refers(&out[line], member)
                })
            });
            if !used && !marked(member) {
                gone[index] = true;
                removed[member.start..member.end].fill(true);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    removed
}

/// A body's text, its constructor initializer, its field initializers and
/// whether those read the constructor's parameters.
type BodyResult = (String, Option<String>, Vec<(String, String)>, bool);

impl<'u, 'a> ModuleWriter<'u, 'a> {
    pub fn new(universe: &'u Universe<'a>, module: ModuleId) -> Self {
        let loaded = universe.module(module);
        let accessors = loaded.relations.method_semantics.keys().copied().collect();
        let mut nested: HashMap<u32, Vec<u32>> = HashMap::default();
        for (&inner, &outer) in &loaded.relations.enclosing_type {
            nested.entry(outer).or_default().push(inner);
        }
        for list in nested.values_mut() {
            list.sort_unstable();
        }
        let (backing_uses, backing_name_counts, method_backing_fields) =
            Self::scan_backing_fields(universe, module);
        Self {
            universe,
            module,
            namer: TypeNamer { universe, module },
            out: Vec::new(),
            indent: 0,
            stats: Stats::default(),
            accessors,
            nested,
            uses_runtime: false,
            uses_pin_target: false,
            missing_operator: None,
            ctor_bodies: HashMap::default(),
            primary: None,
            last_async: false,
            safe_type: false,
            auto_properties: Vec::new(),
            collapsed: Vec::new(),
            backing_uses,
            backing_name_counts,
            method_backing_fields,
            field_initializers: HashMap::default(),
            closure_fields: Default::default(),
            generated: Vec::new(),
            fallbacks: None,
            scope: 0,
            scopes: Vec::new(),
            namespace_scopes: Vec::new(),
            member_spans: Vec::new(),
            inlined: Vec::new(),
            member_inlined: Vec::new(),
            body_inlined: HashMap::default(),
        }
    }

    fn tables(&self) -> &Tables<'a> {
        &self.universe.module(self.module).metadata().tables
    }

    #[allow(clippy::type_complexity)]
    fn scan_backing_fields(
        universe: &Universe<'a>,
        module: ModuleId,
    ) -> (
        HashMap<u32, Vec<BackingFieldUse>>,
        HashMap<String, usize>,
        HashMap<(u32, String), Vec<Option<u32>>>,
    ) {
        let loaded = universe.module(module);
        let metadata = loaded.metadata();
        let tables = &metadata.tables;
        let mut backing_fields: HashMap<u32, String> = HashMap::default();
        let mut backing_name_counts: HashMap<String, usize> = HashMap::default();
        for rid in 1..=tables.row_count(TableId::Field) {
            let Ok(row) = FieldRow::read(tables, rid) else {
                continue;
            };
            if string(universe, module, row.name).ends_with("k__BackingField") {
                let cs_name = field_name(universe, module, rid);
                *backing_name_counts.entry(cs_name.clone()).or_insert(0) += 1;
                backing_fields.insert(rid, cs_name);
            }
        }
        let mut uses: HashMap<u32, Vec<BackingFieldUse>> = HashMap::default();
        let mut method_backing_fields: HashMap<(u32, String), Vec<Option<u32>>> =
            HashMap::default();
        if backing_fields.is_empty() {
            return (uses, backing_name_counts, method_backing_fields);
        }
        let mut external_names: HashSet<String> = HashSet::default();
        for method_rid in 1..=tables.row_count(TableId::MethodDef) {
            let Ok(row) = MethodDefRow::read(tables, method_rid) else {
                continue;
            };
            if row.rva == 0 {
                continue;
            }
            let Ok(body) = loaded.assembly.method_body(row.rva) else {
                continue;
            };
            let Ok(ops) = fathom_cil::opcodes::decode(body.code) else {
                continue;
            };
            let caller_owner = loaded
                .relations
                .method_owner
                .get(&method_rid)
                .copied()
                .unwrap_or(0);
            for (idx, inst) in ops.iter().enumerate() {
                let kind = match inst.opcode.value {
                    0x7b | 0x7e => BackingAccessKind::Read,
                    0x7d | 0x80 => BackingAccessKind::Write,
                    0x7c | 0x7f => match ops.get(idx + 1).map(|n| n.opcode.value) {
                        Some(0xfe15) => BackingAccessKind::Write,
                        Some(0x7b | 0x71) => BackingAccessKind::Read,
                        _ => BackingAccessKind::Address,
                    },
                    _ => continue,
                };
                let fathom_cil::opcodes::Operand::Token(token) = inst.operand else {
                    continue;
                };
                let resolved = match token.table_id() {
                    Some(TableId::Field) => backing_fields
                        .get(&token.rid())
                        .map(|name| (Some(token.rid()), name.clone())),
                    Some(TableId::MemberRef) => {
                        match universe.resolve_member_ref(module, token.rid()) {
                            Ok(MemberTarget::Member(MemberDef::Field(f))) if f.module == module => {
                                backing_fields
                                    .get(&f.rid)
                                    .map(|name| (Some(f.rid), name.clone()))
                            }
                            Ok(MemberTarget::Member(MemberDef::Field(f))) => {
                                let ext_tables = &universe.module(f.module).metadata().tables;
                                FieldRow::read(ext_tables, f.rid)
                                    .ok()
                                    .filter(|r| {
                                        string(universe, f.module, r.name)
                                            .ends_with("k__BackingField")
                                    })
                                    .map(|_| (None, field_name(universe, f.module, f.rid)))
                            }
                            _ => MemberRefRow::read(tables, token.rid())
                                .ok()
                                .map(|r| string(universe, module, r.name))
                                .filter(|raw| raw.ends_with("k__BackingField"))
                                .map(|raw| (None, ident(&raw))),
                        }
                    }
                    _ => None,
                };
                if let Some((field_rid, cs_name)) = resolved {
                    if let Some(rid) = field_rid {
                        uses.entry(rid).or_default().push(BackingFieldUse {
                            caller_method: method_rid,
                            caller_owner,
                            kind,
                        });
                    } else if external_names.insert(cs_name.clone()) {
                        *backing_name_counts.entry(cs_name.clone()).or_insert(0) += 1;
                    }
                    let entry = method_backing_fields
                        .entry((method_rid, cs_name))
                        .or_default();
                    if !entry.contains(&field_rid) {
                        entry.push(field_rid);
                    }
                }
            }
        }
        (uses, backing_name_counts, method_backing_fields)
    }

    fn is_nested_in(&self, mut inner: u32, outer: u32) -> bool {
        let enclosing = &self.universe.module(self.module).relations.enclosing_type;
        for _ in 0..32 {
            let Some(&parent) = enclosing.get(&inner) else {
                return false;
            };
            if parent == outer {
                return true;
            }
            inner = parent;
        }
        false
    }

    fn derives_from_in_module(&self, mut sub: u32, base: u32) -> bool {
        for _ in 0..64 {
            let Ok(row) = TypeDefRow::read(self.tables(), sub) else {
                return false;
            };
            if row.extends.is_null() {
                return false;
            }
            let next = match row.extends.table_id() {
                Some(TableId::TypeDef) => Some(row.extends.rid()),
                Some(TableId::TypeSpec) => TypeSpecRow::read(self.tables(), row.extends.rid())
                    .ok()
                    .and_then(|spec| sig::type_spec(self.blob(spec.signature)).ok())
                    .and_then(|s| match unmodified(&s) {
                        TypeSig::GenericInst(g, _) => match unmodified(g) {
                            TypeSig::Type(_, t) if t.table_id() == Some(TableId::TypeDef) => {
                                Some(t.rid())
                            }
                            _ => None,
                        },
                        TypeSig::Type(_, t) if t.table_id() == Some(TableId::TypeDef) => {
                            Some(t.rid())
                        }
                        _ => None,
                    }),
                _ => None,
            };
            let Some(parent) = next else {
                return false;
            };
            if parent == base {
                return true;
            }
            sub = parent;
        }
        false
    }

    fn accessor_accessible(&self, accessor: u32, owner_rid: u32, caller_owner: u32) -> bool {
        if caller_owner == owner_rid || self.is_nested_in(caller_owner, owner_rid) {
            return true;
        }
        let Ok(row) = MethodDefRow::read(self.tables(), accessor) else {
            return false;
        };
        match row.flags & 7 {
            3 | 5 | 6 => true,
            4 => self.derives_from_in_module(caller_owner, owner_rid),
            _ => false,
        }
    }

    fn is_matching_ctor(&self, method_rid: u32, is_static: bool) -> bool {
        MethodDefRow::read(self.tables(), method_rid).is_ok_and(|row| {
            let name = self.string(row.name);
            if is_static {
                name == ".cctor"
            } else {
                name == ".ctor"
            }
        })
    }

    fn string(&self, index: StringIndex) -> String {
        string(self.universe, self.module, index)
    }

    fn blob(&self, index: BlobIndex) -> &'a [u8] {
        self.universe
            .module(self.module)
            .metadata()
            .blobs
            .get(index.0)
            .unwrap_or_default()
    }

    /// `[target: Attribute(...)]` lines for the attributes on `parent`.
    fn attribute_lines(&mut self, parent: Token, target: &str) {
        let list = crate::attributes::Attributes { namer: &self.namer }.of(parent);
        for attribute in list {
            self.line(format!("[{target}{attribute}]"));
        }
    }

    /// The attributes on `parent` as one inline `[A, B] ` prefix.
    fn attribute_prefix(&self, parent: Token) -> String {
        let list = crate::attributes::Attributes { namer: &self.namer }.of(parent);
        if list.is_empty() {
            String::new()
        } else {
            format!("[{}] ", list.join(", "))
        }
    }

    fn line(&mut self, text: impl AsRef<str>) {
        let text = text.as_ref();
        self.scopes.push(self.scope);
        if text.is_empty() {
            self.out.push(String::new());
        } else {
            self.out
                .push(format!("{}{text}", "    ".repeat(self.indent)));
        }
    }

    /// The whole module as one C# file.
    /// Marks the bodies of `not_recovered` (method rows) and of the methods
    /// this writer cannot translate (see `crate::decompile_module_marked`).
    pub fn mark_fallbacks(&mut self, not_recovered: HashSet<u32>) {
        self.fallbacks = Some(not_recovered);
    }

    /// Whether method `rid`'s code was not recovered (see
    /// `mark_fallbacks`): its body is a stub to be replaced, so it is not
    /// written into another (as a lambda, a local function or a state
    /// machine's method), where no marker could stand for it.
    fn not_recovered(&self, rid: u32) -> bool {
        self.fallbacks.as_ref().is_some_and(|f| f.contains(&rid))
    }

    /// Records lines `start..` (to the end of the output) as the member
    /// that stands for `methods`, with the methods written inside it since
    /// `inlined` held `from` of them.
    fn push_member(&mut self, methods: Vec<u32>, start: usize, from: usize) {
        let mut inside = self.inlined[from..].to_vec();
        for method in &methods {
            for &m in self.body_inlined.get(method).into_iter().flatten() {
                if !inside.contains(&m) {
                    inside.push(m);
                }
            }
        }
        self.member_spans.push((methods, start, self.out.len()));
        self.member_inlined.push(inside);
    }

    /// `text`, a body, between fallback marker lines.
    fn marked(rid: u32, reason: &str, text: &str) -> String {
        format!(
            "{}{:08x} {}\n{text}\n{}",
            crate::FALLBACK_MARK,
            0x0600_0000 | rid,
            reason.replace('\n', " "),
            crate::FALLBACK_END
        )
    }

    /// The whole module as one C# file.
    pub fn write(mut self) -> (String, Stats) {
        self.write_all();
        let stats = self.stats.clone();
        let out = std::mem::take(&mut self.out);
        let unused = unused_lines(&out, &self.generated, &self.inlined);
        let (out, scopes): (Vec<String>, Vec<u32>) = out
            .into_iter()
            .zip(std::mem::take(&mut self.scopes))
            .zip(unused)
            .filter(|((line, _), unused)| !unused && line != REMOVED_LINE)
            .map(|(kept, _)| kept)
            .unzip();
        let out = crate::usings::shorten(
            self.universe,
            self.module,
            out,
            &scopes,
            &self.namespace_scopes,
        );
        (out.join("\n") + "\n", stats)
    }

    /// The module as one C# file per top-level type (with its nested
    /// types), in the order [`Self::write`] writes them: each file has the
    /// module's `#define` lines, the `using` directives its own code needs
    /// and the type in its namespace. Compiled together, the files are the
    /// module [`Self::write`] writes. Field data helpers, when the module
    /// needs them, are a file of their own (`rid` 0). Only the types
    /// `keep` accepts (by row) get a file, the helpers with any.
    pub fn write_types(mut self, keep: &dyn Fn(u32) -> bool) -> (Vec<TypeText>, Stats) {
        let layout = self.write_all();
        let stats = self.stats.clone();
        let unused = unused_lines(&self.out, &self.generated, &self.inlined);
        let kept: Vec<bool> = self
            .out
            .iter()
            .zip(&unused)
            .map(|(line, &unused)| !unused && line != REMOVED_LINE)
            .collect();
        let blank = |i: usize| self.out[i].trim().is_empty();
        let mut names = crate::usings::Names::new(self.universe);
        let mut files = Vec::new();
        let mut units: Vec<(u32, Option<usize>, std::ops::Range<usize>)> = layout
            .types
            .iter()
            .filter(|(rid, _, _)| keep(*rid))
            .cloned()
            .collect();
        if let Some(range) = &layout.runtime
            && !units.is_empty()
        {
            units.push((0, None, range.clone()));
        }
        for (rid, block, range) in units {
            let runtime = rid == 0;
            // The type's lines, without the blank lines around them.
            let mut body: Vec<usize> = range.clone().filter(|&i| kept[i]).collect();
            while body.first().is_some_and(|&i| blank(i)) {
                body.remove(0);
            }
            while body.last().is_some_and(|&i| blank(i)) {
                body.pop();
            }
            if body.is_empty() {
                continue;
            }
            let (open, close) = match block.and_then(|b| layout.blocks.get(b)) {
                Some(b) if !runtime => (b.0.clone(), b.1),
                _ => (0..0, None),
            };
            let mut indices: Vec<usize> = (0..layout.header).collect();
            indices.push(usize::MAX);
            indices.extend(open);
            let body_from = indices.len();
            indices.extend(&body);
            indices.extend(close);
            let lines: Vec<String> = indices
                .iter()
                .map(|&i| self.out.get(i).cloned().unwrap_or_default())
                .collect();
            let scopes: Vec<u32> = indices
                .iter()
                .map(|&i| self.scopes.get(i).copied().unwrap_or(0))
                .collect();
            // Blank lines the namespace's opening already has are not
            // doubled.
            let (lines, scopes, indices): (Vec<String>, Vec<u32>, Vec<usize>) = {
                let mut out = (Vec::new(), Vec::new(), Vec::new());
                for (k, ((line, scope), index)) in
                    lines.into_iter().zip(scopes).zip(indices).enumerate()
                {
                    if line.is_empty()
                        && out.0.last().is_some_and(|l: &String| l.is_empty())
                        && k < body_from
                    {
                        continue;
                    }
                    out.0.push(line);
                    out.1.push(scope);
                    out.2.push(index);
                }
                out
            };
            let before = lines.len();
            let text = crate::usings::shorten_with(
                &mut names,
                self.module,
                lines,
                &scopes,
                &self.namespace_scopes,
            );
            // The `using` lines go in after the header: the type's lines
            // move down by as many.
            let shift = text.len() - before;
            // An entry may hold several lines (an auto-property with its
            // field's attributes): one per line, and where each entry went.
            let mut starts = Vec::with_capacity(text.len() + 1);
            let mut physical = Vec::with_capacity(text.len());
            for entry in text {
                starts.push(physical.len());
                physical.extend(entry.split('\n').map(str::to_string));
            }
            starts.push(physical.len());
            let text = physical;
            let at = |global: usize| {
                starts[indices.partition_point(|&i| i == usize::MAX || i < global) + shift]
            };
            let members = self
                .member_spans
                .iter()
                .zip(&self.member_inlined)
                .filter(|((_, start, end), _)| {
                    range.start <= *start && *end <= range.end && start < end
                })
                .map(|((methods, start, end), inside)| {
                    // From its first line (its first attribute, or its
                    // declaration), not the blank line written before it.
                    let first = (*start..*end)
                        .find(|&i| kept[i] && !blank(i))
                        .unwrap_or(*end);
                    Member {
                        methods: methods.clone(),
                        inside: inside.clone(),
                        lines: at(first)..at(*end),
                    }
                })
                .filter(|member| !member.lines.is_empty())
                .collect();
            let (namespace, name) = if runtime {
                (String::new(), "__FathomRuntime".to_string())
            } else {
                TypeDefRow::read(self.tables(), rid).map_or_else(
                    |_| (String::new(), String::new()),
                    |row| (self.string(row.namespace), self.string(row.name)),
                )
            };
            files.push(TypeText {
                rid: if runtime { 0 } else { rid },
                namespace,
                name,
                lines: text,
                members,
            });
        }
        (files, stats)
    }

    /// Writes every type into `self.out`, and says where each went.
    fn write_all(&mut self) -> ModuleLayout {
        let mut layout = ModuleLayout::default();
        let tables = self.tables().clone();
        let relations = &self.universe.module(self.module).relations;
        let mut by_namespace: BTreeMap<String, Vec<u32>> = BTreeMap::new();
        for rid in 2..=tables.row_count(TableId::TypeDef) {
            if relations.enclosing_type.contains_key(&rid) {
                continue;
            }
            let Ok(row) = TypeDefRow::read(&tables, rid) else {
                continue;
            };
            by_namespace
                .entry(self.string(row.namespace))
                .or_default()
                .push(rid);
        }
        self.line("// Decompiled by Fathom.");
        // Calls to `[Conditional]` methods were compiled in, so their
        // symbols were defined.
        for symbol in crate::attributes::conditional_symbols(self.universe, self.module) {
            self.line(format!("#define {symbol}"));
        }
        self.line("#pragma warning disable");
        layout.header = self.out.len();
        for (namespace, types) in by_namespace {
            let open = self.out.len();
            self.line("");
            let scoped = !namespace.is_empty();
            if scoped {
                let name = namespace
                    .split('.')
                    .map(ident)
                    .collect::<Vec<_>>()
                    .join(".");
                self.line(format!("namespace {name}"));
                self.line("{");
                self.indent += 1;
                self.scope = crate::usings::NAMESPACE_SCOPE | self.namespace_scopes.len() as u32;
                self.namespace_scopes.push(namespace.clone());
            }
            let block = layout.blocks.len();
            layout.blocks.push((open..self.out.len(), None));
            for rid in types {
                let start = self.out.len();
                self.write_type(rid);
                layout.types.push((rid, Some(block), start..self.out.len()));
            }
            if scoped {
                self.scope = 0;
                self.indent -= 1;
                layout.blocks[block].1 = Some(self.out.len());
                self.line("}");
            }
        }
        if self.uses_runtime {
            let start = self.out.len();
            self.line("");
            self.line("internal static class __FathomRuntime");
            self.line("{");
            self.line("    // Keeps field data where a pointer to it stays valid, as data in the image does.");
            self.line("    internal static byte[] Pin(byte[] data)");
            self.line("    {");
            self.line("        global::System.Runtime.InteropServices.GCHandle.Alloc(data, global::System.Runtime.InteropServices.GCHandleType.Pinned);");
            self.line("        return data;");
            self.line("    }");
            if self.uses_pin_target {
                self.line("");
                self.line("    internal sealed class RawData");
                self.line("    {");
                self.line("        public byte Data;");
                self.line("    }");
                self.line("");
                self.line("    // The first byte of an object's data: a fixed statement over it pins the object, as a pinned local holding the object does.");
                self.line("    internal static ref byte PinTarget(object value)");
                self.line("    {");
                self.line("        if (value is null)");
                self.line("        {");
                self.line("            return ref global::System.Runtime.CompilerServices.Unsafe.NullRef<byte>();");
                self.line("        }");
                self.line("        return ref global::System.Runtime.CompilerServices.Unsafe.As<RawData>(value).Data;");
                self.line("    }");
            }
            self.line("}");
            // Field data the output no longer reads needs no helper.
            self.generated.push(Generated {
                start,
                end: self.out.len(),
                name: "__FathomRuntime".into(),
                qualified: Some("global::__FathomRuntime".into()),
                code: None,
            });
            layout.runtime = Some(start..self.out.len());
        }
        // Code in other types (an inlined getter, say) may still name a
        // collapsed property's backing field: it reads the property.
        if !self.collapsed.is_empty() {
            let is_word = |c: char| c.is_alphanumeric() || c == '_' || c == '@';
            let mut renames: HashMap<String, String> = self.collapsed.iter().cloned().collect();
            // A field of that name some other type still declares keeps the
            // accesses (they may be to it).
            for line in &self.out {
                let trimmed = line.trim_end();
                // Only field declarations: `... Name;` with no call in it.
                if !trimmed.contains("_k__BackingField")
                    || !trimmed.ends_with(';')
                    || trimmed.contains('(')
                {
                    continue;
                }
                renames.retain(|access, _| {
                    let name = &access[1..];
                    let declared = trimmed.split([' ', ';']).any(|w| w == name)
                        && !trimmed.contains(access.as_str());
                    !declared
                });
            }
            for line in self.out.iter_mut() {
                if !line.contains("_k__BackingField") {
                    continue;
                }
                for (access, renamed) in &renames {
                    if !line.contains(access.as_str()) {
                        continue;
                    }
                    let text = std::mem::take(line);
                    let mut out = String::with_capacity(text.len());
                    let mut last = 0;
                    for (at, _) in text.match_indices(access.as_str()) {
                        let after_at = at + access.len();
                        if text[after_at..].starts_with(is_word) {
                            continue;
                        }
                        out.push_str(&text[last..at]);
                        out.push_str(renamed);
                        last = after_at;
                    }
                    out.push_str(&text[last..]);
                    *line = out;
                }
            }
        }
        layout
    }

    fn generic_names(&self, owner: Token) -> Vec<String> {
        let relations = &self.universe.module(self.module).relations;
        let mut names = Vec::new();
        for (index, &rid) in relations
            .generic_params
            .get(&owner)
            .map_or(&[][..], Vec::as_slice)
            .iter()
            .enumerate()
        {
            let row = GenericParamRow::read(self.tables(), rid);
            let raw = row.map(|r| self.string(r.name)).unwrap_or_default();
            let mut name = ident(&raw);
            if raw.is_empty() || names.contains(&name) {
                name = format!("T{index}");
            }
            names.push(name);
        }
        names
    }

    fn base_is(&self, rid: u32, namespace: &str, name: &str) -> bool {
        let Ok(row) = TypeDefRow::read(self.tables(), rid) else {
            return false;
        };
        !row.extends.is_null()
            && self
                .universe
                .full_name(self.module, row.extends)
                .is_some_and(|(ns, names)| {
                    ns == namespace.as_bytes() && names.len() == 1 && names[0] == name.as_bytes()
                })
    }

    fn type_sig(&self, rid: u32) -> TypeSig {
        let token = Token::new(TableId::TypeDef, rid);
        let value = self
            .universe
            .is_value_type(TypeDefId {
                module: self.module,
                rid,
            })
            .unwrap_or(false);
        let base = TypeSig::Type(
            if value {
                TypeKind::ValueType
            } else {
                TypeKind::Class
            },
            token,
        );
        let count = self
            .universe
            .module(self.module)
            .relations
            .generic_params
            .get(&token)
            .map_or(0, Vec::len);
        if count > 0 {
            TypeSig::GenericInst(
                Box::new(base),
                (0..count as u32).map(TypeSig::Var).collect(),
            )
        } else {
            base
        }
    }

    fn visibility(flags: u32) -> &'static str {
        match flags & 7 {
            1 | 2 => "public",
            3 => "private",
            4 => "protected",
            5 | 0 => "internal",
            6 => "private protected",
            _ => "protected internal",
        }
    }

    fn member_visibility(flags: u16) -> &'static str {
        match flags & 7 {
            1 => "private",
            2 => "private protected",
            3 => "internal",
            4 => "protected",
            5 => "protected internal",
            6 => "public",
            _ => "private",
        }
    }

    /// Whether a struct is written `readonly`: marked so, with every
    /// instance field still read-only (code outside a constructor may
    /// write one; its declaration then drops the flag).
    fn readonly_struct(&self, token: Token) -> bool {
        if !self.has_attribute(
            token,
            "System.Runtime.CompilerServices",
            "IsReadOnlyAttribute",
        ) {
            return false;
        }
        let metadata = self.universe.module(self.module).metadata();
        metadata
            .type_fields(token.rid())
            .unwrap_or_default()
            .into_iter()
            .all(|f| {
                FieldRow::read(self.tables(), f)
                    .is_ok_and(|r| r.flags & 0x10 != 0 || r.flags & 0x20 != 0)
            })
    }

    fn has_attribute(&self, parent: Token, namespace: &str, name: &str) -> bool {
        has_attribute_in(self.universe, self.module, parent, namespace, name)
    }

    fn constraints(&self, owner: Token, generics: &Generics, own_from: usize) -> Vec<String> {
        let relations = &self.universe.module(self.module).relations;
        let mut clauses = Vec::new();
        let names = if owner.table_id() == Some(TableId::MethodDef) {
            &generics.method_params
        } else {
            &generics.type_params
        };
        for (index, &rid) in relations
            .generic_params
            .get(&owner)
            .map_or(&[][..], Vec::as_slice)
            .iter()
            .enumerate()
            .skip(own_from)
        {
            let Ok(row) = GenericParamRow::read(self.tables(), rid) else {
                continue;
            };
            let mut parts = Vec::new();
            let gp_token = Token::new(TableId::GenericParam, rid);
            let unmanaged = self.has_attribute(
                gp_token,
                "System.Runtime.CompilerServices",
                "IsUnmanagedAttribute",
            );
            if unmanaged {
                parts.push("unmanaged".to_string());
            } else if row.flags & 0x8 != 0 {
                parts.push("struct".into());
            } else if row.flags & 0x4 != 0 {
                parts.push("class".into());
            }
            for &constraint in relations
                .generic_param_constraints
                .get(&rid)
                .map_or(&[][..], Vec::as_slice)
            {
                let Ok(constraint) = GenericParamConstraintRow::read(self.tables(), constraint)
                else {
                    continue;
                };
                let Ok(sig) = self.token_type_sig(constraint.constraint) else {
                    continue;
                };
                if let TypeSig::Type(_, token) = unmodified(&sig)
                    && self
                        .universe
                        .full_name(self.module, *token)
                        .is_some_and(|(ns, names)| {
                            ns == b"System" && names == [b"ValueType".as_slice()]
                        })
                {
                    continue;
                }
                if let Ok(text) = self.namer.ty(&sig, generics) {
                    parts.push(text);
                }
            }
            if row.flags & 0x10 != 0 && row.flags & 0x8 == 0 {
                parts.push("new()".into());
            }
            if !parts.is_empty() {
                clauses.push(format!(
                    "where {} : {}",
                    names.get(index).cloned().unwrap_or_default(),
                    parts.join(", ")
                ));
            }
        }
        clauses
    }

    fn token_type_sig(&self, token: Token) -> Result<TypeSig, String> {
        match token.table_id() {
            Some(TableId::TypeSpec) => {
                let row =
                    TypeSpecRow::read(self.tables(), token.rid()).map_err(|e| e.to_string())?;
                sig::type_spec(self.blob(row.signature)).map_err(|e| e.to_string())
            }
            _ => Ok(
                match crate::names::primitive_named(self.universe, self.module, token) {
                    Some(primitive) => TypeSig::Primitive(primitive),
                    None => TypeSig::Type(TypeKind::Unspecified, token),
                },
            ),
        }
    }

    fn write_type(&mut self, rid: u32) {
        let start = self.out.len();
        self.write_type_lines(rid);
        let Ok(row) = TypeDefRow::read(self.tables(), rid) else {
            return;
        };
        let raw = self.string(row.name);
        let generics = Generics {
            type_params: self.generic_names(Token::new(TableId::TypeDef, rid)),
            method_params: Vec::new(),
        };
        if is_generated_type(&raw)
            && let Ok(text) = self.namer.ty(&self.type_sig(rid), &generics)
        {
            // `global::A.B<T>.<>c<U>`: references start with `global::A.B`
            // and mention `<>c`.
            let qualified = text.split('<').next().unwrap_or(&text).to_string();
            let name = ident(split_arity(&raw).0);
            // A state machine's code is its `MoveNext`.
            let code = if is_state_machine_name(&raw) {
                self.universe
                    .module(self.module)
                    .metadata()
                    .type_methods(rid)
                    .unwrap_or_default()
                    .into_iter()
                    .find(|&m| {
                        MethodDefRow::read(self.tables(), m)
                            .is_ok_and(|r| self.string(r.name) == "MoveNext")
                    })
            } else {
                None
            };
            self.generated.push(Generated {
                start,
                end: self.out.len(),
                name,
                qualified: Some(qualified),
                code,
            });
        }
    }

    fn write_type_lines(&mut self, rid: u32) {
        let parent_scope = self.scope;
        self.stats.types += 1;
        let Ok(row) = TypeDefRow::read(self.tables(), rid) else {
            return;
        };
        let token = Token::new(TableId::TypeDef, rid);
        let raw_name = self.string(row.name);
        let (base_name, arity) = split_arity(&raw_name);
        let name = ident(base_name);
        let all_params = self.generic_names(token);
        let own_from = all_params.len().saturating_sub(arity);
        let generics = Generics {
            type_params: all_params.clone(),
            method_params: Vec::new(),
        };
        let interface = row.flags & 0x20 != 0;
        let is_enum = self.base_is(rid, "System", "Enum");
        let is_delegate = self.base_is(rid, "System", "MulticastDelegate");
        let value_type = self
            .universe
            .is_value_type(TypeDefId {
                module: self.module,
                rid,
            })
            .unwrap_or(false);
        let visibility = Self::visibility(row.flags);
        let own_params_text = |variance: bool| -> String {
            if arity == 0 {
                return String::new();
            }
            let relations = &self.universe.module(self.module).relations;
            let rows = relations
                .generic_params
                .get(&token)
                .cloned()
                .unwrap_or_default();
            let list: Vec<String> = all_params
                .iter()
                .enumerate()
                .skip(own_from)
                .map(|(index, name)| {
                    let attr = rows
                        .get(index)
                        .map(|&r| self.attribute_prefix(Token::new(TableId::GenericParam, r)))
                        .unwrap_or_default();
                    let flags = rows
                        .get(index)
                        .and_then(|&r| GenericParamRow::read(self.tables(), r).ok())
                        .map_or(0, |r| r.flags);
                    let prefix = if !variance {
                        ""
                    } else if flags & 3 == 1 {
                        "out "
                    } else if flags & 3 == 2 {
                        "in "
                    } else {
                        ""
                    };
                    format!("{attr}{prefix}{name}")
                })
                .collect();
            format!("<{}>", list.join(", "))
        };
        let (plain_params, variant_params) = (own_params_text(false), own_params_text(true));
        let own_params = |variance: bool| {
            if variance {
                variant_params.clone()
            } else {
                plain_params.clone()
            }
        };
        self.line("");
        self.attribute_lines(token, "");

        if is_enum {
            let underlying = self
                .universe
                .enum_underlying(TypeDefId {
                    module: self.module,
                    rid,
                })
                .ok()
                .flatten();
            let underlying_text = underlying
                .as_ref()
                .map(|u| self.namer.ty(u, &generics).unwrap_or_else(|_| "int".into()))
                .unwrap_or_else(|| "int".into());
            if self.has_attribute(token, "System", "FlagsAttribute") {
                self.line("[global::System.Flags]");
            }
            self.line(format!("{visibility} enum {name} : {underlying_text}"));
            self.line("{");
            self.indent += 1;
            self.scope = rid;
            for field in self
                .universe
                .module(self.module)
                .metadata()
                .type_fields(rid)
                .unwrap_or_default()
            {
                let Ok(field_row) = FieldRow::read(self.tables(), field) else {
                    continue;
                };
                if field_row.flags & 0x40 == 0 {
                    continue;
                }
                let value = self
                    .constant_of(Token::new(TableId::Field, field))
                    .unwrap_or_else(|| "0".into());
                let field_name = field_name(self.universe, self.module, field);
                self.line(format!(
                    "{field_name} = {},",
                    constant_as(&underlying_text, &value)
                ));
            }
            self.scope = parent_scope;
            self.indent -= 1;
            self.line("}");
            return;
        }

        if is_delegate {
            let invoke = self
                .universe
                .module(self.module)
                .metadata()
                .type_methods(rid)
                .unwrap_or_default()
                .into_iter()
                .find(|&m| {
                    MethodDefRow::read(self.tables(), m)
                        .is_ok_and(|r| self.string(r.name) == "Invoke")
                });
            let Some(invoke) = invoke else {
                self.line(format!("// fathom: delegate {name} without Invoke"));
                return;
            };
            match self.signature(invoke, &generics, false) {
                Ok((ret, params, _)) => {
                    let return_param = self
                        .universe
                        .module(self.module)
                        .metadata()
                        .method_params(invoke)
                        .unwrap_or_default()
                        .into_iter()
                        .find(|&p| ParamRow::read(self.tables(), p).is_ok_and(|r| r.sequence == 0));
                    if let Some(p) = return_param {
                        self.attribute_lines(Token::new(TableId::Param, p), "return: ");
                    }
                    let constraints = self.constraints(token, &generics, own_from).join(" ");
                    self.line(
                        format!(
                            "{visibility} unsafe delegate {ret} {name}{}({params}) {constraints};",
                            own_params(true)
                        )
                        .trim_end()
                        .replace(" ;", ";"),
                    );
                }
                Err(reason) => self.line(format!("// fathom: delegate {name}: {reason}")),
            }
            return;
        }

        // Layout.
        let layout = row.flags & 0x18;
        let class_layout = self
            .universe
            .module(self.module)
            .relations
            .class_layout
            .get(&rid)
            .and_then(|&l| ClassLayoutRow::read(self.tables(), l).ok());
        let explicit = layout == 0x10;
        if !interface
            && (explicit
                || (layout == 0x8 && !value_type)
                || class_layout.is_some_and(|l| l.packing_size != 0 || l.class_size != 0))
        {
            let kind = match layout {
                0x10 => "Explicit",
                0x8 => "Sequential",
                _ => "Auto",
            };
            let mut attribute = format!(
                "[global::System.Runtime.InteropServices.StructLayout(global::System.Runtime.InteropServices.LayoutKind.{kind}"
            );
            if let Some(l) = class_layout {
                if l.packing_size != 0 {
                    attribute.push_str(&format!(", Pack = {}", l.packing_size));
                }
                if l.class_size != 0 {
                    attribute.push_str(&format!(", Size = {}", l.class_size));
                }
            }
            attribute.push_str(")]");
            self.line(attribute);
        }

        let mut modifiers = vec![visibility.to_string()];
        let kind = if interface {
            "interface"
        } else if value_type {
            if self.readonly_struct(token) {
                modifiers.push("readonly".into());
            }
            if self.has_attribute(
                token,
                "System.Runtime.CompilerServices",
                "IsByRefLikeAttribute",
            ) {
                modifiers.push("ref".into());
            }
            "struct"
        } else {
            match (row.flags & 0x80 != 0, row.flags & 0x100 != 0) {
                (true, true) => modifiers.push("static".into()),
                (true, false) => modifiers.push("abstract".into()),
                (false, true) => modifiers.push("sealed".into()),
                _ => {}
            }
            "class"
        };
        // Await cannot be in an unsafe context: a type with async methods
        // marks its other members unsafe instead, as does a type around it.
        let has_async = self.has_async(rid);
        let saved_safe = std::mem::replace(&mut self.safe_type, has_async);
        if !has_async {
            modifiers.insert(1, "unsafe".into());
        }
        let mut bases = Vec::new();
        let mut has_base_class = false;
        let mut base_class_len = 0;
        if !row.extends.is_null()
            && !interface
            && !value_type
            && let Ok(sig) = self.token_type_sig(row.extends)
        {
            let is_object = matches!(&sig, TypeSig::Primitive(Primitive::Object));
            if !is_object && let Ok(text) = self.namer.ty(&sig, &generics) {
                has_base_class = true;
                base_class_len = text.len();
                bases.push(text);
            }
        }
        for &impl_rid in self
            .universe
            .module(self.module)
            .relations
            .interface_impls
            .get(&rid)
            .cloned()
            .unwrap_or_default()
            .iter()
        {
            if let Ok(implementation) = InterfaceImplRow::read(self.tables(), impl_rid)
                && let Ok(sig) = self.token_type_sig(implementation.interface)
                && let Ok(text) = self.namer.ty(&sig, &generics)
            {
                bases.push(text);
            }
        }
        let bases = if bases.is_empty() {
            String::new()
        } else {
            format!(" : {}", bases.join(", "))
        };
        let saved_bodies = std::mem::take(&mut self.ctor_bodies);
        let saved_initializers = std::mem::take(&mut self.field_initializers);
        let saved_primary = self.primary.take();
        if !interface && !value_type {
            self.translate_constructors(rid, &generics);
        }
        // A primary constructor's parameters go after the name and its
        // base constructor arguments after the base type.
        let (primary_params, bases) = match &self.primary {
            Some((_, params, base_args)) => {
                let bases = match (bases.strip_prefix(" : "), base_args.as_str()) {
                    (Some(list), args) if !args.is_empty() && has_base_class => {
                        let (base, rest) = list.split_at(base_class_len);
                        format!(" : {base}{args}{rest}")
                    }
                    _ => bases,
                };
                (format!("({params})"), bases)
            }
            None => (String::new(), bases),
        };
        let constraints = self.constraints(token, &generics, own_from);
        self.line(format!(
            "{} {kind} {name}{}{primary_params}{bases}",
            modifiers.join(" "),
            own_params(interface)
        ));
        for clause in constraints {
            self.line(format!("    {clause}"));
        }
        self.line("{");
        self.indent += 1;
        self.scope = rid;

        let metadata = self.universe.module(self.module).metadata();
        let readonly_struct = value_type && modifiers.iter().any(|m| m == "readonly");
        let members_start = self.out.len();
        let saved_autos = std::mem::take(&mut self.auto_properties);
        let mut field_lines: HashMap<String, usize> = HashMap::default();
        for field in metadata.type_fields(rid).unwrap_or_default() {
            self.write_field(field, &generics, explicit, readonly_struct);
            if let Some(last) = self.out.len().checked_sub(1) {
                field_lines.insert(field_name(self.universe, self.module, field), last);
            }
        }
        let properties = metadata.type_properties(rid).unwrap_or_default();
        let events = metadata.type_events(rid).unwrap_or_default();
        let mut ctor_spans: Vec<(usize, usize, bool)> = Vec::new();
        for method in metadata.type_methods(rid).unwrap_or_default() {
            if self.accessors.contains(&method)
                || self.primary.as_ref().is_some_and(|(m, _, _)| *m == method)
            {
                continue;
            }
            let start = self.out.len();
            let from = self.inlined.len();
            self.write_method(method, &generics, &name, interface, value_type);
            for line in self.missing_operator.take().unwrap_or_default() {
                self.line(line);
            }
            self.push_member(vec![method], start, from);
            let raw = MethodDefRow::read(self.tables(), method)
                .map(|row| self.string(row.name))
                .unwrap_or_default();
            if raw == ".ctor" || raw == ".cctor" {
                ctor_spans.push((start, self.out.len(), raw == ".cctor"));
            }
            if is_lambda_name(&raw) {
                self.generated.push(Generated {
                    start,
                    end: self.out.len(),
                    name: method_name(self.universe, self.module, method),
                    qualified: None,
                    code: Some(method),
                });
            }
        }
        for property in properties {
            let start = self.out.len();
            let from = self.inlined.len();
            self.write_property(property, &generics, interface, value_type);
            let methods = self.accessors_of(Token::new(TableId::Property, property));
            self.push_member(methods, start, from);
        }
        let mut field_like: Vec<(String, String)> = Vec::new();
        for event in events {
            let start = self.out.len();
            let from = self.inlined.len();
            let methods = self.accessors_of(Token::new(TableId::Event, event));
            let written = self.write_event(event, &generics, interface, value_type);
            self.push_member(methods, start, from);
            if let Some((backing, declaration)) = written
                && let Some(&field_line) = field_lines.get(&backing)
                && !self.out[field_line].contains(" = ")
                && field_line > members_start
                && !self.out[field_line - 1].trim_start().starts_with('[')
            {
                // A field-like event: its declaration stands for the
                // accessors and the field both.
                let head = (start..self.out.len())
                    .find(|&l| self.out[l].contains(" event "))
                    .unwrap_or(start);
                let indent = self.out[head]
                    [..self.out[head].len() - self.out[head].trim_start().len()]
                    .to_string();
                self.out[head] = format!("{indent}{declaration};");
                for line in head + 1..self.out.len() {
                    self.out[line] = REMOVED_LINE.into();
                }
                self.out[field_line] = REMOVED_LINE.into();
                let name = declaration
                    .rsplit(' ')
                    .next()
                    .unwrap_or_default()
                    .to_string();
                field_like.push((backing, name));
            }
        }
        self.ctor_bodies = saved_bodies;
        self.field_initializers = saved_initializers;
        self.primary = saved_primary;
        let nested_safe = self.safe_type;
        let autos = std::mem::replace(&mut self.auto_properties, saved_autos);
        let mut nested_spans: Vec<(usize, usize)> = Vec::new();
        for nested in self.nested.get(&rid).cloned().unwrap_or_default() {
            let start = self.out.len();
            self.write_type(nested);
            nested_spans.push((start, self.out.len()));
            self.safe_type = nested_safe;
        }
        self.safe_type = saved_safe;
        self.collapse_auto_properties(
            members_start,
            autos,
            &field_lines,
            &ctor_spans,
            &nested_spans,
        );
        // Inside its type, a field-like event names its field.
        for (backing, name) in field_like {
            for line in self.out[members_start..].iter_mut() {
                if line.contains(backing.as_str()) {
                    *line = replace_word(line, &backing, &name);
                }
            }
        }
        self.scope = parent_scope;
        self.indent -= 1;
        self.line("}");
    }

    /// Writes the auto-properties of the type whose members start at line
    /// `start` as `{ get; set; }`, without their backing fields, where
    /// nothing needs the field itself: no reference to it is passed by
    /// `ref`, and a property without a setter is only set in constructors.
    fn collapse_auto_properties(
        &mut self,
        start: usize,
        autos: Vec<AutoProperty>,
        field_lines: &HashMap<String, usize>,
        ctor_spans: &[(usize, usize, bool)],
        nested_spans: &[(usize, usize)],
    ) {
        let end = self.out.len();
        let own = |line: usize| !nested_spans.iter().any(|(s, e)| (*s..*e).contains(&line));
        let in_ctor = |line: usize, is_static: bool| {
            ctor_spans
                .iter()
                .any(|&(s, e, stat)| stat == is_static && (s..e).contains(&line))
        };
        let is_word = |c: char| c.is_alphanumeric() || c == '_' || c == '@';
        let is_this_receiver = |before: &str| {
            let Some(prefix) = before.strip_suffix("this") else {
                return false;
            };
            !prefix
                .chars()
                .next_back()
                .is_some_and(|c| c.is_alphanumeric() || c == '_' || c == '@' || c == '.')
        };
        // Collect this type's own member spans (`start..end`, outside nested types)
        // along with the IL methods (direct + inlined) that produced each span.
        let own_member_methods: Vec<(usize, usize, Vec<u32>)> = self
            .member_spans
            .iter()
            .zip(&self.member_inlined)
            .filter(|&((_, s, e), _)| *s >= start && *e <= end && own(*s))
            .map(|((methods, s, e), inside)| {
                let mut all = methods.clone();
                all.extend(inside.iter().copied());
                (*s, *e, all)
            })
            .collect();
        for auto in autos {
            let Some(&field_line) = field_lines.get(&auto.backing) else {
                continue;
            };
            let is_static = auto.head.contains(" static ");
            let access = format!(".{}", auto.backing);
            let mut safe = true;
            let mut has_external_use = false;
            // A lambda of this type may be written inside another one.
            let mut has_use = false;
            if let Some(field_rid) = auto.field_rid
                && let Some(il_uses) = self.backing_uses.get(&field_rid)
            {
                for u in il_uses {
                    if Some(u.caller_method) == auto.getter || Some(u.caller_method) == auto.setter
                    {
                        continue;
                    }
                    has_use = true;
                    if u.caller_owner != auto.owner_rid {
                        has_external_use = true;
                    }
                    match u.kind {
                        BackingAccessKind::Address => safe = false,
                        BackingAccessKind::Write => {
                            if !auto.has_setter || auto.is_init {
                                if u.caller_owner != auto.owner_rid
                                    || !self.is_matching_ctor(u.caller_method, is_static)
                                {
                                    safe = false;
                                }
                            } else if let Some(set_rid) = auto.setter {
                                if !self.accessor_accessible(
                                    set_rid,
                                    auto.owner_rid,
                                    u.caller_owner,
                                ) {
                                    safe = false;
                                }
                            } else {
                                safe = false;
                            }
                        }
                        BackingAccessKind::Read => {
                            if let Some(get_rid) = auto.getter {
                                if !self.accessor_accessible(
                                    get_rid,
                                    auto.owner_rid,
                                    u.caller_owner,
                                ) {
                                    safe = false;
                                }
                            } else {
                                safe = false;
                            }
                        }
                    }
                }
            }
            let shared_name = self
                .backing_name_counts
                .get(&auto.backing)
                .copied()
                .unwrap_or(0)
                > 1;
            if has_external_use && shared_name {
                safe = false;
            }
            if !safe {
                continue;
            }
            // Constructors of this type (plus any methods inlined into them),
            // used to attribute field-declaration initializer lines.
            let mut owner_ctors: Vec<u32> = Vec::new();
            for m in self
                .universe
                .module(self.module)
                .metadata()
                .type_methods(auto.owner_rid)
                .unwrap_or_default()
            {
                if MethodDefRow::read(self.tables(), m).is_ok_and(|r| {
                    let n = self.string(r.name);
                    n == ".ctor" || n == ".cctor"
                }) {
                    owner_ctors.push(m);
                    if let Some(inlined) = self.body_inlined.get(&m) {
                        owner_ctors.extend(inlined.iter().copied());
                    }
                }
            }
            let mut rewrites: Vec<(usize, Vec<usize>)> = Vec::new();
            for line in (start..end).filter(|&l| own(l) && l != field_line) {
                if (auto.start..auto.end).contains(&line) {
                    continue;
                }
                let text = &self.out[line];
                if !text.contains(&access) {
                    continue;
                }
                // Determine from IL whether the member producing this line actually
                // accesses THIS type's backing field, another type's same-named
                // backing field, or both.
                let line_methods: &[u32] = own_member_methods
                    .iter()
                    .find(|(s, e, _)| (*s..*e).contains(&line))
                    .map(|(_, _, ms)| ms.as_slice())
                    .unwrap_or(&owner_ctors);
                let (uses_own, uses_other) = if let Some(field_rid) = auto.field_rid {
                    let mut own_hit = false;
                    let mut other_hit = false;
                    for &m in line_methods {
                        if let Some(fids) =
                            self.method_backing_fields.get(&(m, auto.backing.clone()))
                        {
                            for &fid in fids {
                                if fid == Some(field_rid) {
                                    own_hit = true;
                                } else {
                                    other_hit = true;
                                }
                            }
                        }
                    }
                    (own_hit, other_hit)
                } else {
                    (true, true)
                };
                if !uses_own {
                    // Every `.{backing}` on this line belongs to another type's
                    // backing field (e.g. a struct field on a local), not ours.
                    continue;
                }
                let mut line_positions = Vec::new();
                for (at, _) in text.match_indices(&access) {
                    let after_at = at + access.len();
                    if text[after_at..].starts_with(is_word) {
                        continue;
                    }
                    let before = text[..at].trim_end();
                    let after = text[after_at..].trim_start();
                    let is_this = is_this_receiver(before);
                    if uses_other && (is_static || !is_this) {
                        // This method touches both our backing field and another
                        // type's same-named backing field, and this receiver is not
                        // unambiguously `this`: refuse to collapse rather than risk
                        // rewriting the other type's backing field.
                        safe = false;
                        continue;
                    }
                    // What comes before the whole access (`ref this.X`).
                    let receiver = before
                        .trim_end_matches(|c: char| c.is_alphanumeric() || "_@.:".contains(c));
                    let rtrim = receiver.trim_end();
                    // `in` passes by reference as an argument (`(in x`,
                    // `, in x`), not as a foreach's collection.
                    let in_argument = |text: &str| {
                        text.strip_suffix("in")
                            .map(str::trim_end)
                            .is_some_and(|rest| rest.ends_with('(') || rest.ends_with(','))
                    };
                    let by_reference = [" ref", "(ref", " out", "(out"]
                        .iter()
                        .any(|k| rtrim.ends_with(k))
                        || in_argument(rtrim)
                        || (rtrim.ends_with('&') && !rtrim.ends_with("&&"))
                        || before.ends_with(" ref")
                        || before.ends_with("(ref")
                        || before.ends_with(" out")
                        || before.ends_with("(out")
                        || in_argument(before)
                        || (before.ends_with('&') && !before.ends_with("&&"));
                    let writes = (after.starts_with('=') && !after.starts_with("=="))
                        || [
                            "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>=", "??=",
                            "++", "--",
                        ]
                        .iter()
                        .any(|op| after.starts_with(op))
                        || before.ends_with("++")
                        || before.ends_with("--");
                    // A get-only or init-only property is set only in a matching
                    // constructor, through `this` (or its type, when static).
                    let receiver_ok = is_this || is_static;
                    if by_reference
                        || writes
                            && (!auto.has_setter || auto.is_init)
                            && (!in_ctor(line, is_static) || !receiver_ok)
                    {
                        safe = false;
                    }
                    line_positions.push(at);
                }
                if !line_positions.is_empty() {
                    rewrites.push((line, line_positions));
                }
            }
            if !safe {
                continue;
            }
            // The field's initializer goes on the property.
            let field = self.out[field_line].clone();
            let initializer = field
                .trim_end()
                .strip_suffix(';')
                .and_then(|f| f.split_once(" = ").map(|(_, v)| v.to_string()));
            let indent = &self.out[auto.head_at]
                [..self.out[auto.head_at].len() - self.out[auto.head_at].trim_start().len()]
                .to_string();
            // The field's attributes go on the property as `[field: …]`.
            let mut field_attributes = Vec::new();
            let mut above = field_line;
            while above > start
                && self.out[above - 1].trim_start().starts_with('[')
                && !self.out[above - 1].contains("InteropServices.FieldOffset(")
            {
                above -= 1;
                let text = self.out[above].trim();
                field_attributes.insert(0, format!("{indent}[field: {}", &text[1..]));
                self.out[above] = REMOVED_LINE.into();
            }
            let mut declaration = match initializer {
                Some(value) => format!("{indent}{} {{ {} }} = {value};", auto.head, auto.accessors),
                None => format!("{indent}{} {{ {} }}", auto.head, auto.accessors),
            };
            if !field_attributes.is_empty() {
                declaration = format!("{}\n{declaration}", field_attributes.join("\n"));
            }
            self.out[field_line] = REMOVED_LINE.into();
            self.out[auto.head_at] = declaration;
            for line in auto.head_at + 1..auto.end {
                self.out[line] = REMOVED_LINE.into();
            }
            let renamed = format!(".{}", auto.name);
            if has_use && !shared_name {
                self.collapsed.push((access.clone(), renamed.clone()));
            }
            for (line, positions) in rewrites {
                let text = std::mem::take(&mut self.out[line]);
                let mut out = String::with_capacity(text.len());
                let mut last = 0;
                for at in positions {
                    out.push_str(&text[last..at]);
                    out.push_str(&renamed);
                    last = at + access.len();
                }
                out.push_str(&text[last..]);
                self.out[line] = out;
            }
        }
    }

    /// Translates the instance constructors of class `rid` and settles its
    /// field initializers: the fields every constructor calling a base
    /// constructor sets first, in the same order and to the same values, as
    /// C# runs field initializers. Constructors that disagree cannot be
    /// written and are left unsupported.
    fn translate_constructors(&mut self, rid: u32, generics: &Generics) {
        let metadata = self.universe.module(self.module).metadata();
        let mut results: Vec<(u32, BodyResult)> = Vec::new();
        for method in metadata.type_methods(rid).unwrap_or_default() {
            let Ok(row) = MethodDefRow::read(self.tables(), method) else {
                continue;
            };
            if self.string(row.name) != ".ctor" || row.rva == 0 || row.flags & 0x10 != 0 {
                continue;
            }
            let Ok((_, _, context)) = self.signature(method, generics, false) else {
                continue;
            };
            let result = self.body(method, &context);
            results.push((method, result));
        }
        let field_order: Vec<String> = metadata
            .type_fields(rid)
            .unwrap_or_default()
            .into_iter()
            .map(|f| field_name(self.universe, self.module, f))
            .collect();
        let calls_base = |r: &BodyResult| r.1.as_deref().is_some_and(|i| i.starts_with("base("));
        // Fields set from the parameters before the base call: a primary
        // constructor, when it is the one constructor calling the base, its
        // body is empty, and every other one calls another of this type.
        let reading: Vec<usize> = (0..results.len()).filter(|&i| results[i].1.3).collect();
        if !reading.is_empty() {
            let empty = |text: &str| {
                text.lines()
                    .all(|l| l.trim().is_empty() || l.trim() == "return;")
            };
            let primary = match reading.as_slice() {
                [only] => {
                    let (method, result) = &results[*only];
                    let others_chain = results.iter().all(|(m, r)| {
                        m == method || r.1.as_deref().is_some_and(|i| i.starts_with("this("))
                    });
                    (calls_base(result) && empty(&result.0) && others_chain).then_some(*method)
                }
                _ => None,
            };
            if let Some(method) = primary
                && let Ok((_, params, _)) = self.signature(method, generics, false)
            {
                let (_, (_, initializer, fields, _)) =
                    results.iter().find(|(m, _)| *m == method).expect("found");
                let base_args = initializer
                    .as_deref()
                    .and_then(|i| i.strip_prefix("base"))
                    .filter(|a| *a != "()")
                    .unwrap_or("")
                    .to_string();
                self.field_initializers = fields.iter().cloned().collect();
                self.primary = Some((method, params, base_args));
                for (m, (text, initializer, _, _)) in results {
                    if m != method {
                        self.ctor_bodies.insert(m, (text, initializer));
                    }
                }
                return;
            }
            for &index in &reading {
                let method = results[index].0;
                results[index].1 = {
                    let (text, initializer) = self.unsupported_body(
                        method,
                        "fields set from the parameters before the base constructor call, which no primary constructor can write",
                    );
                    (text, initializer, Vec::new(), false)
                };
            }
        }
        let lists: Vec<&Vec<(String, String)>> = results
            .iter()
            .filter(|(_, r)| calls_base(r))
            .map(|(_, r)| &r.2)
            .collect();
        let normalized: Option<Vec<Vec<(String, String)>>> = lists
            .iter()
            .map(|l| crate::ctor::normalize_field_inits(l, &field_order))
            .collect();
        let agreed_fields: Option<Vec<(String, String)>> = match &normalized {
            Some(norm) => match norm.first() {
                None => Some(Vec::new()),
                Some(first) if norm.iter().all(|l| l == first) => Some(first.clone()),
                Some(_) => None,
            },
            None => None,
        };
        let agreed = agreed_fields.is_some();
        if let Some(fields) = agreed_fields {
            self.field_initializers = fields.into_iter().collect();
        }
        // Known root base constructors (`System.Object`, `MonoBehaviour`,
        // `ScriptableObject`) cannot observe derived fields or call virtual
        // overrides, so pre-`base()` field assignments can move cleanly to the
        // start of the constructor body when constructors disagree or cannot be
        // placed in declaration order.
        let noop_base = TypeDefRow::read(self.tables(), rid)
            .ok()
            .and_then(|row| {
                if row.extends.is_null() {
                    return Some(false);
                }
                let sig = self.token_type_sig(row.extends).ok()?;
                match &sig {
                    TypeSig::Primitive(Primitive::Object) => Some(true),
                    _ => {
                        let name = self.namer.ty(&sig, generics).ok()?;
                        Some(matches!(
                            name.as_str(),
                            "global::System.Object"
                                | "object"
                                | "global::UnityEngine.MonoBehaviour"
                                | "global::UnityEngine.ScriptableObject"
                        ))
                    }
                }
            })
            .unwrap_or(false);
        for (method, (text, initializer, fields, _)) in results {
            let body = if !agreed && !fields.is_empty() {
                if noop_base && initializer.as_deref().is_none_or(|i| i == "base()") {
                    let prefix = fields
                        .iter()
                        .map(|(name, value)| format!("    this.{name} = {value};"))
                        .collect::<Vec<_>>()
                        .join("\n");
                    let merged = if text.is_empty() {
                        prefix
                    } else {
                        format!("{prefix}\n{text}")
                    };
                    (merged, initializer)
                } else {
                    self.unsupported_body(
                        method,
                        "constructors that set fields differently before the base constructor call",
                    )
                }
            } else {
                (text, initializer)
            };
            self.ctor_bodies.insert(method, body);
        }
    }

    fn constant_of(&self, parent: Token) -> Option<String> {
        let relations = &self.universe.module(self.module).relations;
        let row = ConstantRow::read(self.tables(), *relations.constant.get(&parent)?).ok()?;
        let blob = self.blob(row.value);
        constant_literal(row.kind, blob)
    }

    fn write_field(
        &mut self,
        rid: u32,
        generics: &Generics,
        explicit: bool,
        readonly_struct: bool,
    ) {
        let Ok(row) = FieldRow::read(self.tables(), rid) else {
            return;
        };
        // A field with initial data cannot be declared in C#. Its bytes go in
        // a pinned array beside it, which address loads and CreateSpan use.
        if self
            .universe
            .module(self.module)
            .relations
            .field_rva
            .contains_key(&rid)
        {
            let name = field_name(self.universe, self.module, rid);
            match rva_data(self.universe, self.module, rid) {
                Ok(bytes) => {
                    let list = bytes
                        .iter()
                        .map(u8::to_string)
                        .collect::<Vec<_>>()
                        .join(", ");
                    self.line(format!(
                        "internal static readonly byte[] {name}__data = global::__FathomRuntime.Pin(new byte[] {{ {list} }});"
                    ));
                    self.uses_runtime = true;
                }
                Err(reason) => self.line(format!("// fathom: data of field {name}: {reason}")),
            }
            return;
        }
        let token = Token::new(TableId::Field, rid);
        let Ok(field_sig) = sig::field(self.blob(row.signature)) else {
            self.line(format!(
                "// fathom: field {rid} has an unreadable signature"
            ));
            return;
        };
        let volatile = matches!(&field_sig, TypeSig::Modified { required: true, modifier, .. }
            if matches!(**modifier, TypeSig::Type(_, t) if self.universe.full_name(self.module, t).is_some_and(|(_, n)| n.last() == Some(&b"IsVolatile".as_slice()))));
        let ty = match self.namer.ty(unmodified(&field_sig), generics) {
            Ok(ty) => ty,
            Err(reason) => {
                self.line(format!(
                    "// fathom: field {}: {reason}",
                    self.string(row.name)
                ));
                return;
            }
        };
        let name = field_name(self.universe, self.module, rid);
        let mut modifiers = vec![Self::member_visibility(row.flags).to_string()];
        if self.safe_type && row.flags & 0x40 == 0 {
            modifiers.push("unsafe".into());
        }
        if explicit
            && let Some(&layout) = self
                .universe
                .module(self.module)
                .relations
                .field_layout
                .get(&rid)
            && let Ok(layout) = FieldLayoutRow::read(self.tables(), layout)
        {
            self.line(format!(
                "[global::System.Runtime.InteropServices.FieldOffset({})]",
                layout.offset
            ));
        }
        self.attribute_lines(token, "");
        if row.flags & 0x40 != 0 {
            let value = self.constant_of(token).unwrap_or_else(|| "default".into());
            let value = if value == "null"
                || value == "default"
                || value.starts_with('"')
                || value == "true"
                || value == "false"
            {
                value
            } else {
                constant_as(&ty, &value)
            };
            self.line(format!(
                "{} const {ty} {name} = {value};",
                modifiers.join(" ")
            ));
            return;
        }
        if row.flags & 0x10 != 0 {
            modifiers.push("static".into());
        }
        // `readonly` is left out of a struct-typed field: C# would copy the
        // struct where the IL calls a method on the field in place, and every
        // copy C# would make is already explicit here. A readonly struct needs
        // it on its instance fields. A class's initonly field of a reference
        // type gets it: there it only says the field is set in constructors
        // (IL2CPP lifts clear the flag on fields written elsewhere).
        let owner_is_class = self
            .universe
            .module(self.module)
            .relations
            .field_owner
            .get(&rid)
            .is_some_and(|&owner| {
                !self
                    .universe
                    .is_value_type(TypeDefId {
                        module: self.module,
                        rid: owner,
                    })
                    .unwrap_or(true)
            });
        let reference_typed = match unmodified(&field_sig) {
            TypeSig::Primitive(Primitive::String | Primitive::Object) => true,
            TypeSig::SzArray(_) | TypeSig::Array(..) | TypeSig::Type(TypeKind::Class, _) => true,
            TypeSig::GenericInst(generic, _) => {
                matches!(**generic, TypeSig::Type(TypeKind::Class, _))
            }
            _ => false,
        };
        if (readonly_struct && row.flags & 0x10 == 0)
            || (row.flags & 0x20 != 0 && owner_is_class && reference_typed && !volatile)
        {
            modifiers.push("readonly".into());
        }
        if volatile {
            modifiers.push("volatile".into());
        }
        match self.field_initializers.get(&name) {
            Some(value) => self.line(format!("{} {ty} {name} = {value};", modifiers.join(" "))),
            None => self.line(format!("{} {ty} {name};", modifiers.join(" "))),
        }
    }

    /// Return type text, parameter list text and the method context.
    fn signature(
        &self,
        rid: u32,
        type_generics: &Generics,
        setter: bool,
    ) -> Result<(String, String, MethodContext), String> {
        let (ret, params, context) = self.signature_parts(rid, type_generics, setter)?;
        Ok((ret, params.join(", "), context))
    }

    /// Like `signature`, with each parameter's text separately.
    fn signature_parts(
        &self,
        rid: u32,
        type_generics: &Generics,
        setter: bool,
    ) -> Result<(String, Vec<String>, MethodContext), String> {
        let row = MethodDefRow::read(self.tables(), rid).map_err(|e| e.to_string())?;
        let signature = sig::method(self.blob(row.signature)).map_err(|e| e.to_string())?;
        let token = Token::new(TableId::MethodDef, rid);
        let generics = Generics {
            type_params: type_generics.type_params.clone(),
            method_params: self.generic_names(token),
        };
        let id = MethodDefId {
            module: self.module,
            rid,
        };
        let modes = param_modes(self.universe, id, &signature);
        let metadata = self.universe.module(self.module).metadata();
        let mut names: HashMap<u16, (String, u16)> = HashMap::default();
        let mut param_rids: HashMap<u16, u32> = HashMap::default();
        for param in metadata.method_params(rid).unwrap_or_default() {
            if let Ok(param_row) = ParamRow::read(&metadata.tables, param) {
                names.insert(
                    param_row.sequence,
                    (self.string(param_row.name), param_row.flags),
                );
                param_rids.insert(param_row.sequence, param);
            }
        }
        let has_this = row.flags & 0x10 == 0;
        let owner = self
            .universe
            .module(self.module)
            .relations
            .method_owner
            .get(&rid)
            .copied()
            .unwrap_or(0);
        let owner_value = self
            .universe
            .is_value_type(TypeDefId {
                module: self.module,
                rid: owner,
            })
            .unwrap_or(false);
        let mut arg_names = Vec::new();
        let mut arg_sigs = Vec::new();
        let mut arg_modes = Vec::new();
        if has_this {
            arg_names.push("this".to_string());
            let this = self.type_sig(owner);
            arg_sigs.push(if owner_value {
                TypeSig::ByRef(Box::new(this))
            } else {
                this
            });
            arg_modes.push("");
        }
        let mut params = Vec::new();
        let mut used = HashSet::default();
        // From here on every parameter has a default (or is a params
        // array), so the defaults can be written as `= value`.
        let extension = self.has_attribute(
            Token::new(TableId::MethodDef, rid),
            "System.Runtime.CompilerServices",
            "ExtensionAttribute",
        );
        let mut defaults_from = signature.params.len();
        while defaults_from > 0 {
            let index = defaults_from - 1;
            let sequence = index as u16 + 1;
            let flags = names.get(&sequence).map_or(0, |n| n.1);
            let by_ref = matches!(unmodified(&signature.params[index]), TypeSig::ByRef(_));
            let params_array = index + 1 == signature.params.len()
                && param_rids.get(&sequence).is_some_and(|&rid| {
                    self.has_attribute(
                        Token::new(TableId::Param, rid),
                        "System",
                        "ParamArrayAttribute",
                    )
                });
            let defaulted = flags & 0x1000 != 0
                && param_rids.get(&sequence).is_some_and(|&rid| {
                    self.constant_of(Token::new(TableId::Param, rid)).is_some()
                });
            if setter || by_ref || !(defaulted || params_array) {
                break;
            }
            defaults_from = index;
        }
        for (index, param) in signature.params.iter().enumerate() {
            let (raw, _flags) = names.get(&(index as u16 + 1)).cloned().unwrap_or_default();
            let last = index + 1 == signature.params.len();
            let mut name = if setter && last {
                "value".to_string()
            } else if raw.is_empty() {
                format!("p{index}")
            } else {
                ident(&raw)
            };
            let generated = name.len() > 1
                && matches!(name.as_bytes()[0], b'l' | b'v' | b's' | b't' | b'f' | b'e')
                && name[1..].chars().next().is_some_and(|c| c.is_ascii_digit());
            // `_` would turn the body's discards (`_ = x;`) into
            // assignments to the parameter.
            if generated || !used.insert(name.clone()) || name == "this" || name == "_" {
                name = format!("{name}_{index}");
                used.insert(name.clone());
            }
            let mode = modes[index];
            let mut text = match unmodified(param) {
                TypeSig::ByRef(inner) => format!(
                    "{} {} {name}",
                    if mode.is_empty() { "ref" } else { mode },
                    self.namer.ty(inner, &generics)?
                ),
                other => format!("{} {name}", self.namer.ty(other, &generics)?),
            };
            if index == 0 && extension {
                text = format!("this {text}");
            }
            if let Some(&param_rid) = param_rids.get(&(index as u16 + 1)) {
                let prefix = self.attribute_prefix(Token::new(TableId::Param, param_rid));
                text = format!("{prefix}{text}");
            }
            // Callers rely on params arrays and optional values.
            let flags = names.get(&(index as u16 + 1)).map_or(0, |n| n.1);
            if let Some(&param_rid) = param_rids.get(&(index as u16 + 1)) {
                let param_token = Token::new(TableId::Param, param_rid);
                if last
                    && self.has_attribute(param_token, "System", "ParamArrayAttribute")
                    && !setter
                {
                    text = format!("params {text}");
                } else if flags & 0x10 != 0 || flags & 0x1000 != 0 {
                    let mut attributes =
                        vec!["global::System.Runtime.InteropServices.Optional".to_string()];
                    if flags & 0x1000 != 0
                        && let Some(value) = self.constant_of(param_token)
                    {
                        let is_value_type = !matches!(
                            unmodified(param),
                            TypeSig::Primitive(Primitive::String | Primitive::Object)
                        ) && self
                            .universe
                            .module(self.module)
                            .metadata()
                            .blobs
                            .get(0)
                            .is_ok();
                        let typed = if value == "null"
                            || value.starts_with('"')
                            || value == "true"
                            || value == "false"
                        {
                            value
                        } else {
                            format!(
                                "({})({value})",
                                self.namer
                                    .ty(unmodified(param), &generics)
                                    .unwrap_or_else(|_| "object".into())
                            )
                        };
                        // `null` cannot be given for a value type, a
                        // nullable one included; `Optional` alone means
                        // its default.
                        let value_generic = matches!(
                            unmodified(param),
                            TypeSig::GenericInst(base, _)
                                if matches!(**base, TypeSig::Type(TypeKind::ValueType, _))
                        );
                        let null_for_value = typed == "null"
                            && (value_generic
                                || is_value_type
                                    && !matches!(
                                        unmodified(param),
                                        TypeSig::SzArray(_)
                                            | TypeSig::Array(..)
                                            | TypeSig::Type(TypeKind::Class, _)
                                            | TypeSig::GenericInst(..)
                                    ));
                        if index >= defaults_from {
                            let nullable = matches!(
                                unmodified(param),
                                TypeSig::GenericInst(base, _)
                                    if matches!(&**base, TypeSig::Type(TypeKind::ValueType, token)
                                        if self.universe.full_name(self.module, *token).is_some_and(|(ns, n)| ns == b"System" && n == [b"Nullable`1".as_slice()]))
                            );
                            let value = if null_for_value && !nullable {
                                "default".to_string()
                            } else {
                                typed
                            };
                            params.push(format!("{text} = {value}"));
                            arg_names.push(name);
                            arg_sigs.push(unmodified(param).clone());
                            arg_modes.push(mode);
                            continue;
                        }
                        if !null_for_value {
                            attributes.push(format!("global::System.Runtime.InteropServices.DefaultParameterValue({typed})"));
                        }
                    }
                    text = format!("[{}] {text}", attributes.join(", "));
                }
            }
            params.push(text);
            arg_names.push(name);
            arg_sigs.push(unmodified(param).clone());
            arg_modes.push(mode);
        }
        if signature.header & sig::header::KIND_MASK == sig::header::VARARG {
            params.push("__arglist".into());
        }
        let ret = match unmodified(&signature.ret) {
            TypeSig::ByRef(inner) => format!("ref {}", self.namer.ty(inner, &generics)?),
            other => self.namer.ty(other, &generics)?,
        };
        let name = self.string(row.name);
        let context = MethodContext {
            universe_module: self.module,
            method: id,
            declaring: TypeDefId {
                module: self.module,
                rid: owner,
            },
            arg_names,
            arg_sigs,
            arg_modes,
            ret: unmodified(&signature.ret).clone(),
            generics,
            is_instance_ctor: name == ".ctor",
            is_value_type: owner_value,
            yield_type: None,
            async_result: None,
        };
        Ok((ret, params, context))
    }

    /// A method's body: an async method's or iterator's state machine in
    /// its place when it is one (`last_async` tells which), else its own.
    fn translate(
        &mut self,
        context: &MethodContext,
        function: &fathom_cil::ir::Function,
    ) -> Result<crate::body::Translated, String> {
        self.last_async = false;
        if let Some((body, cx, machine)) = self.async_method(context, function)
            && let Ok(translated) = BodyWriter::translate(self.universe, &cx, &body)
        {
            self.last_async = true;
            self.inline_machine(machine);
            return Ok(translated);
        }
        if let Some((body, cx, machine)) = self.iterator(context, function)
            && let Ok(mut translated) = BodyWriter::translate(self.universe, &cx, &body)
        {
            self.inline_machine(machine);
            // Falling off the end ends the iteration.
            if translated.text.contains("yield return ") {
                let mut lines: Vec<&str> = translated.text.lines().collect();
                if let Some(at) = final_yield_break(&lines) {
                    lines.remove(at);
                    translated.text = lines.join("\n");
                }
            }
            return Ok(translated);
        }
        BodyWriter::translate(self.universe, context, function)
    }

    /// Records that the methods of state machine `machine` are written
    /// inside the method being written, as its body.
    fn inline_machine(&mut self, machine: u32) {
        let methods = self
            .universe
            .module(self.module)
            .metadata()
            .type_methods(machine)
            .unwrap_or_default();
        self.inlined.extend(methods);
    }

    /// The body text, or `throw null;` with the reason when unsupported.
    fn body(&mut self, rid: u32, context: &MethodContext) -> BodyResult {
        let from = self.inlined.len();
        let result = self.body_text(rid, context);
        // A body the caller replaces holds nothing written inside it.
        if self.not_recovered(rid) || result.0.contains(crate::FALLBACK_MARK) {
            self.inlined.truncate(from);
        } else if self.inlined.len() > from {
            let inside = self.inlined[from..].to_vec();
            self.body_inlined.entry(rid).or_default().extend(inside);
        }
        result
    }

    /// The text of `body`, which records what it writes inside.
    fn body_text(&mut self, rid: u32, context: &MethodContext) -> BodyResult {
        let importer = Importer::in_universe(self.universe, self.module);
        let result = importer
            .import(rid)
            .map_err(|e| format!("import: {e}"))
            .and_then(|function| self.translate(context, &function));
        self.stats.methods += 1;
        match result {
            Ok(mut translated) => {
                self.closure_fields = std::mem::take(&mut translated.closure_fields);
                let params: Vec<String> = context
                    .arg_names
                    .iter()
                    .filter(|n| *n != "this")
                    .cloned()
                    .collect();
                let in_struct = self
                    .universe
                    .module(self.module)
                    .relations
                    .method_owner
                    .get(&rid)
                    .is_some_and(|&owner| {
                        self.universe
                            .is_value_type(TypeDefId {
                                module: self.module,
                                rid: owner,
                            })
                            .unwrap_or(false)
                    });
                let reserved: HashSet<String> = params.iter().cloned().collect();
                translated.text = self.expand_lambdas(&translated.text, 0, &reserved, in_struct);
                if translated.text.contains("_g__") {
                    translated.text = self.local_functions(rid, context, translated.text);
                }
                if translated.text.contains("FromHandle(") {
                    translated.text = crate::tidy::handles(&translated.text);
                }
                translated.text = crate::closures::merge_declarations(&crate::closures::inline(
                    &translated.text,
                    &self.closure_fields,
                    &params,
                    &HashSet::default(),
                    in_struct,
                ));
                translated.initializer = translated
                    .initializer
                    .map(|i| self.expand_lambdas(&i, 0, &reserved, in_struct));
                // Names for the variables, the same in the body and in the
                // initializer that may declare some (`out var`).
                let mut reserved_names = reserved.clone();
                reserved_names.insert("this".into());
                let mut texts = vec![translated.text.as_str()];
                if let Some(initializer) = &translated.initializer {
                    texts.push(initializer.as_str());
                }
                let mut named = crate::naming::name_variables(&texts, &reserved_names).into_iter();
                translated.text = named.next().unwrap_or_default();
                if translated.initializer.is_some() {
                    translated.initializer = named.next();
                }
                for (_, value) in translated.field_initializers.iter_mut() {
                    *value = self.expand_lambdas(value, 0, &reserved, in_struct);
                }
                self.closure_fields.clear();
                if translated.text.contains("global::__FathomRuntime.") {
                    self.uses_runtime = true;
                }
                if translated
                    .text
                    .contains("global::__FathomRuntime.PinTarget(")
                {
                    self.uses_pin_target = true;
                }
                if translated.goto_regions > 0 {
                    self.stats.goto_methods += 1;
                }
                if self.fallbacks.as_ref().is_some_and(|f| f.contains(&rid)) {
                    translated.text = Self::marked(rid, "", &translated.text);
                }
                (
                    translated.text,
                    translated.initializer,
                    translated.field_initializers,
                    translated.fields_read_parameters,
                )
            }
            Err(reason) => {
                let (text, initializer) = self.unsupported_body(rid, &reason);
                (text, initializer, Vec::new(), false)
            }
        }
    }

    /// The row of a field token of this module.
    fn field_row(&self, token: Token) -> Option<u32> {
        match token.table_id() {
            Some(TableId::Field) => Some(token.rid()),
            Some(TableId::MemberRef) => {
                match self.universe.resolve_member_ref(self.module, token.rid()) {
                    Ok(MemberTarget::Member(MemberDef::Field(field)))
                        if field.module == self.module =>
                    {
                        Some(field.rid)
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// The type that declares a method token of this module.
    fn method_owner_of(&self, token: Token) -> Option<u32> {
        let rid = match token.table_id() {
            Some(TableId::MethodDef) => token.rid(),
            Some(TableId::MemberRef) => {
                match self.universe.resolve_member_ref(self.module, token.rid()) {
                    Ok(MemberTarget::Member(MemberDef::Method(method)))
                        if method.module == self.module =>
                    {
                        method.rid
                    }
                    _ => return None,
                }
            }
            _ => return None,
        };
        self.universe
            .module(self.module)
            .relations
            .method_owner
            .get(&rid)
            .copied()
    }

    /// Whether a method of this module is an async method's kickoff.
    /// Whether type `rid`, or a type in it, has async methods.
    fn has_async(&self, rid: u32) -> bool {
        self.universe
            .module(self.module)
            .metadata()
            .type_methods(rid)
            .unwrap_or_default()
            .into_iter()
            .any(|m| self.is_async(m))
            || self
                .nested
                .get(&rid)
                .is_some_and(|types| types.iter().any(|&t| self.has_async(t)))
    }

    fn is_async(&self, rid: u32) -> bool {
        self.has_attribute(
            Token::new(TableId::MethodDef, rid),
            "System.Runtime.CompilerServices",
            "AsyncStateMachineAttribute",
        )
    }

    /// The name of a method token, and whether it returns a value.
    /// Whether a method token of this module is an instance method.
    fn method_has_this(&self, token: Token) -> Option<bool> {
        let signature = match token.table_id()? {
            TableId::MethodDef => {
                MethodDefRow::read(self.tables(), token.rid())
                    .ok()?
                    .signature
            }
            TableId::MemberRef => {
                MemberRefRow::read(self.tables(), token.rid())
                    .ok()?
                    .signature
            }
            TableId::MethodSpec => {
                let row = MethodSpecRow::read(self.tables(), token.rid()).ok()?;
                return self.method_has_this(row.method);
            }
            _ => return None,
        };
        Some(sig::method(self.blob(signature)).ok()?.header & 0x20 != 0)
    }

    fn method_token_info(&self, token: Token) -> Option<(String, bool)> {
        let (name, signature) = match token.table_id() {
            Some(TableId::MethodDef) => {
                let row = MethodDefRow::read(self.tables(), token.rid()).ok()?;
                (self.string(row.name), row.signature)
            }
            Some(TableId::MemberRef) => {
                let row = MemberRefRow::read(self.tables(), token.rid()).ok()?;
                (self.string(row.name), row.signature)
            }
            Some(TableId::MethodSpec) => {
                let row = MethodSpecRow::read(self.tables(), token.rid()).ok()?;
                return self.method_token_info(row.method);
            }
            _ => return None,
        };
        let signature = sig::method(self.blob(signature)).ok()?;
        let value = !matches!(
            unmodified(&signature.ret),
            TypeSig::Primitive(Primitive::Void)
        );
        Some((name, value))
    }

    /// Debugging: prints a state machine's MoveNext when
    /// FATHOM_CS_ASYNC_DUMP names it.
    fn dump_machine(&self, name: &str, function: &fathom_cil::ir::Function) {
        use fathom_cil::ir::Op;
        if !std::env::var("FATHOM_CS_ASYNC_DUMP").is_ok_and(|n| name.contains(n.as_str())) {
            return;
        }
        for (bi, b) in function.blocks.iter().enumerate() {
            eprintln!(
                "b{bi} region={:?} params={:?} il={}",
                b.region, b.params, b.il_start
            );
            for i in &b.insts {
                let callee = match i.op {
                    Op::Call { method, .. } => self
                        .method_token_info(method)
                        .map(|x| x.0)
                        .unwrap_or_default(),
                    _ => String::new(),
                };
                eprintln!("  {:?} = {:?} {:?} {callee}", i.result, i.op, i.args);
            }
            eprintln!("  -> {:?}", b.terminator);
        }
    }

    /// Whether C# takes `ret` as an async method's return type: void, the
    /// tasks, or a type whose definition names its builder with
    /// `[AsyncMethodBuilder]` (as UniTask's do, where the referenced
    /// assembly keeps the attribute).
    fn task_like(&self, ret: &TypeSig) -> bool {
        let token = match ret {
            TypeSig::Primitive(Primitive::Void) => return true,
            TypeSig::Type(_, token) => *token,
            TypeSig::GenericInst(generic, _) => match generic.as_ref() {
                TypeSig::Type(_, token) => *token,
                _ => return false,
            },
            _ => return false,
        };
        if let Some((namespace, names)) = self.universe.full_name(self.module, token)
            && namespace == b"System.Threading.Tasks"
            && matches!(
                names.as_slice(),
                [b"Task"] | [b"Task`1"] | [b"ValueTask"] | [b"ValueTask`1"]
            )
        {
            return true;
        }
        let Ok(def) = self.universe.resolve_type_token(self.module, token) else {
            return false;
        };
        has_attribute_in(
            self.universe,
            def.module,
            Token::new(TableId::TypeDef, def.rid),
            "System.Runtime.CompilerServices",
            "AsyncMethodBuilderAttribute",
        )
    }

    /// The method a method token of `module` stands for.
    fn method_def_in(&self, module: ModuleId, token: Token) -> Option<MethodDefId> {
        match token.table_id()? {
            TableId::MethodDef => Some(MethodDefId {
                module,
                rid: token.rid(),
            }),
            TableId::MemberRef => match self.universe.resolve_member_ref(module, token.rid()) {
                Ok(MemberTarget::Member(MemberDef::Method(method))) => Some(method),
                _ => None,
            },
            _ => None,
        }
    }

    /// The field a field token of `module` stands for, as (module, row).
    fn field_def_in(&self, module: ModuleId, token: Token) -> Option<(ModuleId, u32)> {
        match token.table_id()? {
            TableId::Field => Some((module, token.rid())),
            TableId::MemberRef => match self.universe.resolve_member_ref(module, token.rid()) {
                Ok(MemberTarget::Member(MemberDef::Field(field))) => {
                    Some((field.module, field.rid))
                }
                _ => None,
            },
            _ => None,
        }
    }

    /// The IL of a method, and the type declaring it.
    fn il_of(&self, method: MethodDefId) -> Option<(&'a [u8], u32)> {
        let module = self.universe.module(method.module);
        let row = MethodDefRow::read(&module.metadata().tables, method.rid).ok()?;
        if row.rva == 0 {
            return None;
        }
        let body = module.assembly.method_body(row.rva).ok()?;
        let owner = *module.relations.method_owner.get(&method.rid)?;
        Some((body.code, owner))
    }

    /// The method of type `owner` (in `module`) called `name`.
    fn method_named(&self, module: ModuleId, owner: u32, name: &str) -> Option<MethodDefId> {
        let m = self.universe.module(module);
        let metadata = m.metadata();
        let mut found = metadata
            .type_methods(owner)
            .ok()?
            .into_iter()
            .filter(|&rid| {
                MethodDefRow::read(&metadata.tables, rid)
                    .ok()
                    .and_then(|r| metadata.strings.get(r.name.0).ok())
                    .as_deref()
                    == Some(name)
            });
        let (rid, None) = (found.next()?, found.next()) else {
            return None;
        };
        Some(MethodDefId { module, rid })
    }

    /// Whether `t.GetAwaiter()` is `new Awaiter(in t)` for the UniTask
    /// awaiter constructor `ctor` (a method token of this module): the
    /// awaitable's own `GetAwaiter` is exactly `ldarg.0; newobj ctor; ret`.
    /// (The IL2CPP lifter writes that body where the build's code proves
    /// it; a compiled UniTask has it too.)
    fn get_awaiter_is_ctor(&self, ctor: Token) -> bool {
        let check = || -> Option<bool> {
            let ctor = self.method_def_in(self.module, ctor)?;
            let module = self.universe.module(ctor.module);
            let awaiter = *module.relations.method_owner.get(&ctor.rid)?;
            let task = *module.relations.enclosing_type.get(&awaiter)?;
            let get = self.method_named(ctor.module, task, "GetAwaiter")?;
            let (code, _) = self.il_of(get)?;
            let [Simple::LdArg(0), Simple::NewObj(made), Simple::Ret] = simple_il(code)?[..] else {
                return Some(false);
            };
            Some(self.method_def_in(ctor.module, made) == Some(ctor))
        };
        check().unwrap_or(false)
    }

    /// Whether `awaiter.IsCompleted` is `awaiter.task.Status != 0` for the
    /// UniTask `get_Status` token `status` of this module: the awaiter's
    /// `get_IsCompleted` is exactly `ldarg.0; ldflda task; call get_Status;
    /// ldc.i4.0; cgt.un; ret`, `task` being the awaiter's own field.
    fn is_completed_is_status(&self, status: Token) -> bool {
        let check = || -> Option<bool> {
            let status = self.method_def_in(self.module, status)?;
            let module = self.universe.module(status.module);
            let task = *module.relations.method_owner.get(&status.rid)?;
            let awaiter = module
                .relations
                .enclosing_type
                .iter()
                .filter(|&(_, &outer)| outer == task)
                .map(|(&inner, _)| inner)
                .find(|&inner| {
                    TypeDefRow::read(&module.metadata().tables, inner)
                        .ok()
                        .and_then(|r| module.metadata().strings.get(r.name.0).ok())
                        .as_deref()
                        == Some("Awaiter")
                })?;
            let get = self.method_named(status.module, awaiter, "get_IsCompleted")?;
            let (code, _) = self.il_of(get)?;
            let [
                Simple::LdArg(0),
                Simple::LdFldA(field),
                Simple::Call(called),
                Simple::LdcI4(0),
                Simple::CgtUn,
                Simple::Ret,
            ] = simple_il(code)?[..]
            else {
                return Some(false);
            };
            let field = self.field_def_in(status.module, field)?;
            let called = self.method_def_in(status.module, called);
            let own_field = field.0 == status.module
                && module.relations.field_owner.get(&field.1) == Some(&awaiter);
            Some(own_field && called == Some(status))
        };
        check().unwrap_or(false)
    }

    /// The type declaring a method token: its full name (`Namespace.Outer.Inner`,
    /// generic arity marks kept) and the generic arguments it is
    /// instantiated with.
    fn method_owner(&self, token: Token) -> Option<(String, Vec<TypeSig>)> {
        let parent = match token.table_id()? {
            TableId::MethodDef => Token::new(
                TableId::TypeDef,
                *self
                    .universe
                    .module(self.module)
                    .relations
                    .method_owner
                    .get(&token.rid())?,
            ),
            TableId::MemberRef => MemberRefRow::read(self.tables(), token.rid()).ok()?.class,
            TableId::MethodSpec => {
                let row = MethodSpecRow::read(self.tables(), token.rid()).ok()?;
                return self.method_owner(row.method);
            }
            _ => return None,
        };
        let (ty, args) = match parent.table_id()? {
            TableId::TypeDef | TableId::TypeRef => (parent, Vec::new()),
            TableId::TypeSpec => {
                let row = TypeSpecRow::read(self.tables(), parent.rid()).ok()?;
                match sig::type_spec(self.blob(row.signature)).ok()? {
                    TypeSig::GenericInst(generic, args) => match *generic {
                        TypeSig::Type(_, ty) => (ty, args),
                        _ => return None,
                    },
                    _ => return None,
                }
            }
            _ => return None,
        };
        let (namespace, parts) = self.universe.full_name(self.module, ty)?;
        let mut name = String::from_utf8_lossy(namespace).to_string();
        for part in parts {
            if !name.is_empty() {
                name.push('.');
            }
            name.push_str(&String::from_utf8_lossy(part));
        }
        Some((name, args))
    }

    /// For a method that only starts an async state machine: its MoveNext
    /// rewritten as the method's body, with the context to write it in.
    fn async_method(
        &self,
        context: &MethodContext,
        kickoff: &fathom_cil::ir::Function,
    ) -> Option<(fathom_cil::ir::Function, MethodContext, u32)> {
        use fathom_cil::ir::{Op, StackKind, Ty};
        // `<>t__builder` of a state machine nested in this type: set
        // (`Create()`), or only used (IL2CPP code leaves the zeroed
        // builder of `default(SM)` and calls `Start`/`Task` on it).
        let machine = kickoff
            .blocks
            .iter()
            .flat_map(|b| &b.insts)
            .find_map(|inst| {
                let (Op::StFld(token) | Op::LdFldA(token) | Op::LdFld(token)) = inst.op else {
                    return None;
                };
                let field = self.field_row(token)?;
                let row = FieldRow::read(self.tables(), field).ok()?;
                if self.string(row.name) != "<>t__builder" {
                    return None;
                }
                self.universe
                    .module(self.module)
                    .relations
                    .field_owner
                    .get(&field)
                    .copied()
            })?;
        let row = TypeDefRow::read(self.tables(), machine).ok()?;
        let name = self.string(row.name);
        if !is_state_machine_name(&name)
            || self
                .universe
                .module(self.module)
                .relations
                .enclosing_type
                .get(&machine)
                != Some(&context.declaring.rid)
        {
            return None;
        }
        let metadata = self.universe.module(self.module).metadata();
        let fields: Vec<crate::iterators::Field> = metadata
            .type_fields(machine)
            .unwrap_or_default()
            .into_iter()
            .filter_map(|rid| {
                let row = FieldRow::read(self.tables(), rid).ok()?;
                let ty = sig::field(self.blob(row.signature)).ok()?;
                Some(crate::iterators::Field {
                    rid,
                    name: self.string(row.name),
                    ty: Ty::exact(StackKind::Unknown, unmodified(&ty).clone()),
                })
            })
            .collect();
        let mut argument_fields = HashMap::default();
        for inst in kickoff.blocks.iter().flat_map(|b| &b.insts) {
            let Op::StFld(token) = inst.op else { continue };
            let Some(argument) = kickoff_argument(kickoff, inst.args[1]) else {
                continue;
            };
            let Some(field) = self.field_row(token) else {
                continue;
            };
            let Some(f) = fields.iter().find(|f| f.rid == field) else {
                continue;
            };
            if f.name != "<>4__this" {
                argument_fields.insert(field, argument);
            }
        }
        let structs = self.copied_structs(kickoff, &fields);
        argument_fields.extend(&structs);
        // Every other field the kickoff sets carries a value into MoveNext
        // that the rewrite would lose: it becomes a local of the method,
        // read before it is set. Only rewrite when each is accounted for.
        if !kickoff_sets_only(
            kickoff,
            &|token| self.field_row(token),
            &fields,
            &argument_fields,
            &structs,
        ) {
            return None;
        }
        // It starts the machine: the builder's `Start`, or (inlined) the
        // machine's own `MoveNext`.
        let starts = kickoff.blocks.iter().flat_map(|b| &b.insts).any(|inst| {
            matches!(inst.op, Op::Call { method, .. }
                if self.method_token_info(method).is_some_and(|(n, _)| n == "Start" || n == "MoveNext"))
        });
        if !starts {
            return None;
        }
        let move_next = metadata
            .type_methods(machine)
            .unwrap_or_default()
            .into_iter()
            .find(|&m| {
                MethodDefRow::read(self.tables(), m)
                    .is_ok_and(|r| self.string(r.name) == "MoveNext")
            })?;
        if self.not_recovered(move_next) {
            return None;
        }
        let function = Importer::in_universe(self.universe, self.module)
            .import(move_next)
            .ok()?;
        let method_name = |t: Token| self.method_token_info(t).map(|(n, _)| n);
        let returns_value = |t: Token| self.method_token_info(t).map(|(_, v)| v);
        let method_owner = |t: Token| self.method_owner(t);
        let get_awaiter_is_ctor = |t: Token| self.get_awaiter_is_ctor(t);
        let is_completed_is_status = |t: Token| self.is_completed_is_status(t);
        let has_this = |t: Token| self.method_has_this(t);
        let setup = crate::asyncs::Setup {
            fields: &fields,
            argument_fields,
            args: kickoff.args.clone(),
            instance: context.arg_names.first().is_some_and(|n| n == "this"),
            method_name: &method_name,
            returns_value: &returns_value,
            method_owner: &method_owner,
            get_awaiter_is_ctor: &get_awaiter_is_ctor,
            is_completed_is_status: &is_completed_is_status,
            has_this: &has_this,
        };
        self.dump_machine(&name, &function);
        let mut rewritten = match crate::asyncs::rewrite(&function, &setup, &|t| self.field_row(t))
        {
            Ok(f) => f,
            Err(reason) => {
                if std::env::var_os("FATHOM_CS_ASYNC_DEBUG").is_some() {
                    eprintln!("async {name}: {reason}");
                }
                return None;
            }
        };
        if !self.task_like(unmodified(&context.ret)) {
            if std::env::var_os("FATHOM_CS_ASYNC_DEBUG").is_some() {
                eprintln!("async {name}: return type not task-like here");
            }
            return None;
        }
        let mut cx = self.machine_generics(machine, context, &mut rewritten)?;
        // `Task<T>` and the like return a `T`; `Task`, `void` nothing.
        cx.async_result = Some(match unmodified(&cx.ret) {
            TypeSig::GenericInst(_, args) if args.len() == 1 => Some(args[0].clone()),
            _ => None,
        });
        Some((rewritten, cx, machine))
    }

    /// For a method that only makes an iterator's state machine: its
    /// MoveNext rewritten as the method's body, with the context to write
    /// it in.
    fn iterator(
        &self,
        context: &MethodContext,
        kickoff: &fathom_cil::ir::Function,
    ) -> Option<(fathom_cil::ir::Function, MethodContext, u32)> {
        use fathom_cil::ir::{CallKind, Op, StackKind, Ty};
        let names = |sig: &TypeSig| -> Option<String> {
            let TypeSig::Type(_, token) = sig else {
                return None;
            };
            let (namespace, parts) = self.universe.full_name(self.module, *token)?;
            let mut name = String::from_utf8_lossy(namespace).to_string();
            for part in parts {
                if !name.is_empty() {
                    name.push('.');
                }
                name.push_str(&String::from_utf8_lossy(part));
            }
            Some(name)
        };
        let element = crate::iterators::element_type(unmodified(&context.ret), &names)?;
        // `new <M>d__N(state)`, a type nested in this one.
        let (created, machine) = kickoff
            .blocks
            .iter()
            .flat_map(|b| &b.insts)
            .find_map(|inst| {
                let Op::Call {
                    kind: CallKind::NewObj,
                    method,
                } = inst.op
                else {
                    return None;
                };
                let owner = self.method_owner_of(method)?;
                let row = TypeDefRow::read(self.tables(), owner).ok()?;
                let name = self.string(row.name);
                is_state_machine_name(&name).then_some((inst.result?, owner))
            })?;
        if self
            .universe
            .module(self.module)
            .relations
            .enclosing_type
            .get(&machine)
            != Some(&context.declaring.rid)
        {
            return None;
        }
        let metadata = self.universe.module(self.module).metadata();
        let fields: Vec<crate::iterators::Field> = metadata
            .type_fields(machine)
            .unwrap_or_default()
            .into_iter()
            .filter_map(|rid| {
                let row = FieldRow::read(self.tables(), rid).ok()?;
                let ty = sig::field(self.blob(row.signature)).ok()?;
                Some(crate::iterators::Field {
                    rid,
                    name: self.string(row.name),
                    ty: Ty::exact(StackKind::Unknown, unmodified(&ty).clone()),
                })
            })
            .collect();
        // The state machine, also through a local it is kept in.
        let mut machine_values = HashSet::from_iter([created]);
        let insts: Vec<&fathom_cil::ir::Inst> =
            kickoff.blocks.iter().flat_map(|b| &b.insts).collect();
        let kept: Vec<u16> = insts
            .iter()
            .filter_map(|i| match i.op {
                Op::StLoc(n) if i.args[0] == created => Some(n),
                _ => None,
            })
            .collect();
        for inst in &insts {
            if let Op::LdLoc(n) = inst.op
                && kept.contains(&n)
                && let Some(result) = inst.result
            {
                machine_values.insert(result);
            }
        }
        // The arguments the method copies into the state machine.
        let mut argument_fields = HashMap::default();
        for inst in kickoff.blocks.iter().flat_map(|b| &b.insts) {
            let Op::StFld(token) = inst.op else { continue };
            if !machine_values.contains(&inst.args[0]) {
                continue;
            }
            let Some(argument) = kickoff_argument(kickoff, inst.args[1]) else {
                continue;
            };
            let field = self.field_row(token)?;
            let name = fields.iter().find(|f| f.rid == field)?.name.clone();
            if name == "<>4__this" {
                continue;
            }
            let target = name.strip_prefix("<>3__").unwrap_or(&name);
            let Some(field) = fields.iter().find(|f| f.name == target) else {
                continue;
            };
            argument_fields.insert(field.rid, argument);
        }
        let structs = self.copied_structs(kickoff, &fields);
        for (rid, argument) in &structs {
            let name = &fields.iter().find(|f| f.rid == *rid)?.name;
            let target = name.strip_prefix("<>3__").unwrap_or(name);
            if let Some(field) = fields.iter().find(|f| f.name == target) {
                argument_fields.insert(field.rid, *argument);
            }
        }
        // `<>3__x` holds what `GetEnumerator` copies into `x`; every other
        // field the method sets must be accounted for (see `async_method`).
        let mut stored: HashMap<u32, u16> = argument_fields.clone();
        for inst in &insts {
            let Op::StFld(token) = inst.op else { continue };
            if let (Some(rid), Some(argument)) = (
                self.field_row(token),
                kickoff_argument(kickoff, inst.args[1]),
            ) {
                stored.insert(rid, argument);
            }
        }
        if !kickoff_sets_only(
            kickoff,
            &|token| self.field_row(token),
            &fields,
            &stored,
            &structs,
        ) {
            return None;
        }
        let move_next = metadata
            .type_methods(machine)
            .unwrap_or_default()
            .into_iter()
            .find(|&m| {
                MethodDefRow::read(self.tables(), m)
                    .is_ok_and(|r| self.string(r.name) == "MoveNext")
            })?;
        if self.not_recovered(move_next) {
            return None;
        }
        let function = Importer::in_universe(self.universe, self.module)
            .import(move_next)
            .ok()?;
        let mut finally_methods = Vec::new();
        for m in metadata.type_methods(machine).unwrap_or_default() {
            let Ok(row) = MethodDefRow::read(self.tables(), m) else {
                continue;
            };
            let name = self.string(row.name);
            if let Some(n) = name
                .strip_prefix("<>m__Finally")
                .and_then(|n| n.parse::<u32>().ok())
            {
                if self.not_recovered(m) {
                    return None;
                }
                let body = Importer::in_universe(self.universe, self.module)
                    .import(m)
                    .ok()?;
                finally_methods.push((n, body));
            }
        }
        let method_name = |t: Token| self.method_token_info(t).map(|(n, _)| n);
        let setup = crate::iterators::Setup {
            fields: &fields,
            argument_fields,
            args: kickoff.args.clone(),
            instance: context.arg_names.first().is_some_and(|n| n == "this"),
            method_name: &method_name,
            finally_methods,
            struct_fields: &|sig| self.struct_field_count(sig),
        };
        let machine_name = self.string(TypeDefRow::read(self.tables(), machine).ok()?.name);
        self.dump_machine(&machine_name, &function);
        let rewritten = match crate::iterators::rewrite(&function, &setup, &|t| self.field_row(t)) {
            Ok(f) => f,
            Err(reason) => {
                if std::env::var_os("FATHOM_CS_ASYNC_DEBUG").is_some() {
                    eprintln!("iterator {machine_name}: {reason}");
                }
                return None;
            }
        };
        let mut rewritten = rewritten;
        let mut cx = self.machine_generics(machine, context, &mut rewritten)?;
        cx.yield_type = Some(crate::body::subst(
            &element,
            &[],
            &self.method_as_machine(context, machine),
        ));
        Some((rewritten, cx, machine))
    }

    /// The field of any loaded assembly a token names.
    fn field_id(&self, token: Token) -> Option<(ModuleId, u32)> {
        match token.table_id()? {
            TableId::Field => Some((self.module, token.rid())),
            TableId::MemberRef => {
                match self.universe.resolve_member_ref(self.module, token.rid()) {
                    Ok(MemberTarget::Member(MemberDef::Field(f))) => Some((f.module, f.rid)),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// The fields of a state machine a kickoff method copies a whole struct
    /// argument into member by member, as native code does, with that
    /// argument.
    fn copied_structs(
        &self,
        kickoff: &fathom_cil::ir::Function,
        fields: &[crate::iterators::Field],
    ) -> HashMap<u32, u16> {
        use fathom_cil::ir::{Op, ValueDef, ValueId};
        type Path = Vec<(ModuleId, u32)>;
        let def = |v: ValueId| match kickoff.value(v).def {
            ValueDef::Inst { block, index } => {
                Some(&kickoff.blocks[block.0 as usize].insts[index as usize])
            }
            ValueDef::Param { .. } => None,
        };
        // The argument and the path of members a value is read from.
        let origin = |mut v: ValueId| -> Option<(u16, Path)> {
            let mut path = Path::new();
            for _ in 0..8 {
                if let Some(a) = kickoff_argument_read(kickoff, v, true) {
                    path.reverse();
                    return Some((a, path));
                }
                let inst = def(v)?;
                v = match inst.op {
                    Op::LdFld(t) | Op::LdFldA(t) => {
                        path.push(self.field_id(t)?);
                        inst.args[0]
                    }
                    Op::LdLoc(_) => kickoff_local(kickoff, v)?,
                    _ => return None,
                };
            }
            None
        };
        let mut copied: HashMap<u32, (Option<u16>, HashSet<Path>)> = HashMap::default();
        for inst in kickoff.blocks.iter().flat_map(|b| &b.insts) {
            let Op::StFld(token) = inst.op else { continue };
            // The state machine's field the member is stored in.
            let Some(member) = self.field_id(token) else {
                continue;
            };
            let mut path = vec![member];
            let mut at = inst.args[0];
            let field = loop {
                let Some(address) = def(at) else { break None };
                let Op::LdFldA(t) = address.op else {
                    break None;
                };
                if let Some(rid) = self.field_row(t)
                    && fields.iter().any(|f| f.rid == rid)
                {
                    break Some(rid);
                }
                let Some(id) = self.field_id(t) else {
                    break None;
                };
                path.push(id);
                at = address.args[0];
            };
            let Some(field) = field else { continue };
            path.reverse();
            let from = origin(inst.args[1]).filter(|(_, p)| *p == path);
            let entry = copied
                .entry(field)
                .or_insert_with(|| (from.as_ref().map(|f| f.0), HashSet::default()));
            if from.is_none() || entry.0 != from.map(|f| f.0) {
                entry.0 = None;
            }
            entry.1.insert(path);
        }
        // Addresses of the fields only used to store members.
        for inst in kickoff.blocks.iter().flat_map(|b| &b.insts) {
            for (i, arg) in inst.args.iter().enumerate() {
                let mut at = *arg;
                let store = i == 0 && matches!(inst.op, Op::StFld(_) | Op::LdFldA(_));
                while let Some(address) = def(at)
                    && let Op::LdFldA(t) = address.op
                {
                    if !store && let Some(rid) = self.field_row(t) {
                        copied.remove(&rid);
                    }
                    at = address.args[0];
                }
            }
        }
        copied
            .into_iter()
            .filter_map(|(field, (argument, paths))| {
                let argument = argument?;
                let sig = fields.iter().find(|f| f.rid == field)?.ty.sig.as_ref()?;
                self.whole_struct(self.module, sig, &mut Vec::new(), &paths)
                    .then_some((field, argument))
            })
            .collect()
    }

    /// Whether `paths` name every member of struct `sig`, below `path`.
    fn whole_struct(
        &self,
        module: ModuleId,
        sig: &TypeSig,
        path: &mut Vec<(ModuleId, u32)>,
        paths: &HashSet<Vec<(ModuleId, u32)>>,
    ) -> bool {
        let sig = match unmodified(sig) {
            TypeSig::GenericInst(base, _) => unmodified(base),
            sig => sig,
        };
        let TypeSig::Type(_, token) = sig else {
            return false;
        };
        let Ok(id) = self.universe.resolve_type_token(module, *token) else {
            return false;
        };
        if !self.universe.is_value_type(id).unwrap_or(false) || path.len() > 4 {
            return false;
        }
        let source = self.universe.module(id.module).metadata();
        let members = source.type_fields(id.rid).unwrap_or_default();
        let mut any = false;
        for rid in members {
            let Ok(row) = FieldRow::read(&source.tables, rid) else {
                return false;
            };
            if row.flags & 0x10 != 0 {
                continue;
            }
            any = true;
            path.push((id.module, rid));
            let whole = paths.contains(path)
                || source
                    .blobs
                    .get(row.signature.0)
                    .ok()
                    .and_then(|blob| sig::field(blob).ok())
                    .is_some_and(|sig| self.whole_struct(id.module, &sig, path, paths));
            path.pop();
            if !whole {
                return false;
            }
        }
        any
    }

    /// How many instance fields a struct has, unless its layout is explicit
    /// and they may overlap.
    fn struct_field_count(&self, sig: &TypeSig) -> Option<usize> {
        let token = match unmodified(sig) {
            TypeSig::Type(_, token) => *token,
            TypeSig::GenericInst(base, _) => match unmodified(base) {
                TypeSig::Type(_, token) => *token,
                _ => return None,
            },
            _ => return None,
        };
        let id = self.universe.resolve_type_token(self.module, token).ok()?;
        if !self.universe.is_value_type(id).ok()? {
            return None;
        }
        let metadata = self.universe.module(id.module).metadata();
        let tables = &metadata.tables;
        if TypeDefRow::read(tables, id.rid).ok()?.flags & 0x18 == 0x10 {
            return None;
        }
        let mut count = 0;
        for field in metadata.type_fields(id.rid).ok()? {
            count += usize::from(FieldRow::read(tables, field).ok()?.flags & 0x10 == 0);
        }
        Some(count)
    }

    /// The method's own type parameters as the state machine names them:
    /// after the enclosing type's.
    fn method_as_machine(&self, context: &MethodContext, machine: u32) -> Vec<TypeSig> {
        let machine_params = self
            .generic_names(Token::new(TableId::TypeDef, machine))
            .len();
        let outer = context.generics.type_params.len();
        (outer..machine_params.max(outer))
            .map(|i| TypeSig::Var(i as u32))
            .collect()
    }

    /// A generic state machine's body names the method's type parameters
    /// as its own, after the enclosing type's: the method's arguments and
    /// return type read the same way, so the two sides agree, and those
    /// type parameters print with the method's names.
    fn machine_generics(
        &self,
        machine: u32,
        context: &MethodContext,
        rewritten: &mut fathom_cil::ir::Function,
    ) -> Option<MethodContext> {
        let mut cx = context.clone();
        let method = self.method_as_machine(context, machine);
        if method.is_empty() {
            return Some(cx);
        }
        if method.len() > cx.generics.method_params.len() {
            return None;
        }
        let names = cx.generics.method_params[..method.len()].to_vec();
        cx.generics.type_params.extend(names);
        let retype = |sig: &TypeSig| crate::body::subst(sig, &[], &method);
        cx.ret = retype(&cx.ret);
        cx.arg_sigs = cx.arg_sigs.iter().map(retype).collect();
        for ty in &mut rewritten.args {
            if let Some(sig) = &ty.sig {
                ty.sig = Some(retype(sig));
            }
        }
        Some(cx)
    }

    /// `base(default, ...)` for a constructor whose body is unsupported,
    /// when the base class has no parameterless constructor: the arguments
    /// go to the visible base constructor with the fewest parameters, typed
    /// when another one has as many.
    fn fallback_initializer(&self, method: u32) -> Option<String> {
        let relations = &self.universe.module(self.module).relations;
        let owner = *relations.method_owner.get(&method)?;
        let row = TypeDefRow::read(self.tables(), owner).ok()?;
        if row.extends.is_null() {
            return None;
        }
        let base = self
            .universe
            .resolve_type_token(self.module, row.extends)
            .ok()?;
        let base_module = self.universe.module(base.module);
        let tables = &base_module.metadata().tables;
        let blob = |index: BlobIndex| {
            base_module
                .metadata()
                .blobs
                .get(index.0)
                .unwrap_or_default()
        };
        let mut ctors: Vec<(MethodSig, u32)> = Vec::new();
        for ctor in base_module
            .metadata()
            .type_methods(base.rid)
            .unwrap_or_default()
        {
            let Ok(ctor_row) = MethodDefRow::read(tables, ctor) else {
                continue;
            };
            let name = string(self.universe, base.module, ctor_row.name);
            let access = ctor_row.flags & 7;
            let visible = match access {
                1 => base.module == self.module && self.is_nested_in(owner, base.rid),
                2 | 3 => base.module == self.module,
                _ => true,
            };
            if name != ".ctor" || ctor_row.flags & 0x10 != 0 || !visible {
                continue;
            }
            let Ok(signature) = sig::method(blob(ctor_row.signature)) else {
                continue;
            };
            ctors.push((signature, ctor));
        }
        if ctors.iter().any(|(c, _)| c.params.is_empty()) {
            return None;
        }
        let (fewest, ctor) = ctors.iter().min_by_key(|(c, _)| c.params.len())?;
        let id = MethodDefId {
            module: base.module,
            rid: *ctor,
        };
        let modes = param_modes(self.universe, id, fewest);
        let count = fewest.params.len();
        let same_arity = ctors
            .iter()
            .filter(|(c, _)| c.params.len() == count)
            .count()
            > 1;
        let ambiguous = ctors.len() > 1;
        let namer = TypeNamer {
            universe: self.universe,
            module: base.module,
        };
        let mut args = Vec::new();
        for (param, mode) in fewest.params.iter().zip(modes) {
            let generic = format!("{param:?}").contains("Var(");
            let param = match param {
                // A value may stand for an `in` parameter.
                TypeSig::ByRef(inner) if mode == "in" => inner,
                TypeSig::ByRef(_) => return None,
                other => other,
            };
            if same_arity && generic {
                return None;
            }
            args.push(if ambiguous && !generic {
                format!("default({})", namer.ty(param, &Generics::default()).ok()?)
            } else {
                "default".to_string()
            });
        }
        Some(format!("base({})", args.join(", ")))
    }

    /// `text` with each lambda marker replaced by the lambda, or by the
    /// method group when the lambda's body cannot be written.
    /// `reserved` holds names of enclosing scopes.
    fn expand_lambdas(
        &mut self,
        text: &str,
        depth: usize,
        reserved: &HashSet<String>,
        in_struct: bool,
    ) -> String {
        let markers = crate::lambda::find(text);
        if markers.is_empty() {
            return text.to_string();
        }
        let mut inner_reserved = reserved.clone();
        inner_reserved.extend(crate::closures::names(text));
        let mut out = String::with_capacity(text.len());
        let mut last = 0;
        for marker in markers {
            out.push_str(&text[last..marker.start]);
            // A lambda captures variables, the delegate its receiver's value:
            // the receiver must be a variable that keeps that value.
            let keeps_value = captures_safely(text, &marker.receiver);
            match keeps_value
                .then(|| {
                    self.lambda_text(
                        marker.method,
                        &marker.receiver,
                        &marker.fallback,
                        depth,
                        &inner_reserved,
                        in_struct,
                    )
                })
                .flatten()
            {
                Some(lambda) => {
                    // The lambda's block lines up with the statement it is in.
                    let line_start = text[..marker.start].rfind('\n').map_or(0, |i| i + 1);
                    let line = &text[line_start..marker.start];
                    let indent = &line[..line.len() - line.trim_start().len()];
                    let lambda = lambda.replace('\n', &format!("\n{indent}"));
                    let after = &text[marker.end..];
                    let statement = line.trim_start();
                    // Where the target is the delegate type itself the
                    // lambda converts to it as the creation makes it: a
                    // slot the body writer marked (an argument one method
                    // takes, a field, an element, a return), a local
                    // declared with that type, or an event or delegate
                    // added to or removed from.
                    // (In the slot's parentheses, maybe parenthesized.)
                    let opened = out.len() - out.trim_end_matches('(').len();
                    if opened >= 1
                        && out[..out.len() - opened].ends_with(crate::usings::GROUP_SLOT)
                        && after.bytes().take(opened).all(|b| b == b')')
                        && after.len() >= opened
                    {
                        out.truncate(out.len() - opened - crate::usings::GROUP_SLOT.len());
                        out.push_str(&lambda);
                        last = marker.end + opened;
                        continue;
                    }
                    let declared = statement
                        .strip_suffix(" = ")
                        .and_then(|left| left.rsplit_once(' '))
                        .is_some_and(|(ty, name)| {
                            ty == marker.delegate
                                && !name.is_empty()
                                && name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
                        });
                    // `x = ` of a local the body declares with that type.
                    let assigned = statement.strip_suffix(" = ").is_some_and(|name| {
                        !name.is_empty()
                            && name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
                            && text.lines().any(|l| {
                                let l = l.trim_start();
                                l.starts_with(&format!("{} {name} = ", marker.delegate))
                                    || l == format!("{} {name};", marker.delegate)
                            })
                    });
                    let declared = declared || assigned;
                    let added = statement.ends_with(" += ") || statement.ends_with(" -= ");
                    if (declared || added) && after.starts_with(';') {
                        out.push_str(&lambda);
                    } else {
                        out.push_str(&format!("new {}({lambda})", marker.delegate));
                    }
                }
                None => out.push_str(&marker.fallback),
            }
            last = marker.end;
        }
        out.push_str(&text[last..]);
        out
    }

    /// The text of method `rid` with the local functions it refers to
    /// declared at its end and called by name.
    fn local_functions(&mut self, rid: u32, context: &MethodContext, text: String) -> String {
        use crate::local_functions::sites;
        let Ok(row) = MethodDefRow::read(self.tables(), rid) else {
            return text;
        };
        let prefix = format!("<{}>g__", self.string(row.name));
        let relations = &self.universe.module(self.module).relations;
        let Some(&owner) = relations.method_owner.get(&rid) else {
            return text;
        };
        let mut types = vec![owner];
        for (&nested, &enclosing) in &relations.enclosing_type {
            if enclosing == owner
                && TypeDefRow::read(self.tables(), nested)
                    .is_ok_and(|r| self.string(r.name).contains("c__DisplayClass"))
            {
                types.push(nested);
            }
        }
        types[1..].sort_unstable();
        let metadata = self.universe.module(self.module).metadata();
        // (method, its type, written name, local name)
        let mut candidates: Vec<(u32, u32, String, String)> = Vec::new();
        for &ty in &types {
            for m in metadata.type_methods(ty).unwrap_or_default() {
                let Ok(row) = MethodDefRow::read(self.tables(), m) else {
                    continue;
                };
                let raw = self.string(row.name);
                if let Some(rest) = raw.strip_prefix(&prefix) {
                    let local = ident(rest.split('|').next().unwrap_or(rest));
                    candidates.push((m, ty, method_name(self.universe, self.module, m), local));
                }
            }
        }
        let mut text = text;
        let mut done: HashSet<u32> = HashSet::default();
        let mut taken: HashSet<String> = crate::closures::names(&text);
        loop {
            let mut progress = false;
            for (method, ty, written, local) in &candidates {
                if done.contains(method) || sites(&text, written).is_empty() {
                    continue;
                }
                done.insert(*method);
                let mut name = local.clone();
                let mut n = 1;
                while taken.contains(&name) {
                    n += 1;
                    name = format!("{local}{n}");
                }
                if let Some(rewritten) =
                    self.local_function(*method, *ty, owner, written, &name, context, &text)
                {
                    text = rewritten;
                    taken.insert(name);
                    progress = true;
                }
            }
            if !progress {
                break;
            }
        }
        text
    }

    /// `text` with local function `method` (of type `ty`, written as
    /// `written`) declared at its end as `name` and its mentions calling it,
    /// or None when that cannot be done.
    #[allow(clippy::too_many_arguments)]
    fn local_function(
        &mut self,
        method: u32,
        ty: u32,
        owner: u32,
        written: &str,
        name: &str,
        context: &MethodContext,
        text: &str,
    ) -> Option<String> {
        let from = self.inlined.len();
        let text = self.local_function_text(method, ty, owner, written, name, context, text);
        if text.is_some() {
            self.inlined.push(method);
        } else {
            self.inlined.truncate(from);
        }
        text
    }

    /// The text of `local_function`, which records what it writes inside.
    #[allow(clippy::too_many_arguments)]
    fn local_function_text(
        &mut self,
        method: u32,
        ty: u32,
        owner: u32,
        written: &str,
        name: &str,
        context: &MethodContext,
        text: &str,
    ) -> Option<String> {
        use crate::local_functions::{replace_identifier, sites, split_args};
        let generics = Generics {
            type_params: self.generic_names(Token::new(TableId::TypeDef, ty)),
            method_params: Vec::new(),
        };
        let (ret, params, cx) = self.signature_parts(method, &generics, false).ok()?;
        // Its type parameters must be the enclosing method's.
        if ty == owner {
            if cx.generics.method_params != context.generics.method_params {
                return None;
            }
        } else if !cx.generics.method_params.is_empty()
            || generics.type_params.len()
                != self
                    .generic_names(Token::new(TableId::TypeDef, owner))
                    .len()
                    + context.generics.method_params.len()
        {
            return None;
        }
        // The closures it takes by reference come last.
        let closures = params
            .iter()
            .rev()
            .take_while(|p| {
                p.strip_prefix("ref ").is_some_and(|rest| {
                    crate::closures::is_closure_class(rest.rsplit_once(' ').map_or(rest, |r| r.0))
                })
            })
            .count();
        let own = params.len() - closures;
        let closure_names: Vec<String> = params[own..]
            .iter()
            .map(|p| p.rsplit(' ').next().unwrap_or(p).to_string())
            .collect();
        // What each mention passes for the closures and calls it on.
        let mut variables: Option<Vec<String>> = None;
        let mut receiver: Option<String> = None;
        let check = |text: &str,
                     variables: &mut Option<Vec<String>>,
                     receiver: &mut Option<String>|
         -> Option<()> {
            for site in sites(text, written) {
                if ty == owner {
                    if site.receiver != "this" && !site.receiver.starts_with("global::") {
                        return None;
                    }
                } else {
                    if site.receiver == "this" || site.receiver.contains(':') {
                        return None;
                    }
                    match receiver {
                        Some(r) if *r != site.receiver => return None,
                        Some(_) => {}
                        None => *receiver = Some(site.receiver.clone()),
                    }
                }
                match &site.call {
                    Some((args, _)) => {
                        let args = split_args(args);
                        if args.len() != params.len() {
                            return None;
                        }
                        let passed: Vec<String> = args[own..]
                            .iter()
                            .map(|a| a.strip_prefix("ref ").map(str::to_string))
                            .collect::<Option<_>>()?;
                        if passed
                            .iter()
                            .any(|v| !v.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_'))
                        {
                            return None;
                        }
                        match variables {
                            Some(known) if *known != passed => return None,
                            Some(_) => {}
                            None => *variables = Some(passed),
                        }
                    }
                    None if closures > 0 => return None,
                    None => {}
                }
            }
            Some(())
        };
        check(text, &mut variables, &mut receiver)?;
        let variables = variables.unwrap_or_default();
        if variables.len() != closures {
            return None;
        }
        // Its body, as the method's own would be written.
        if self.not_recovered(method) {
            return None;
        }
        let function = Importer::in_universe(self.universe, self.module)
            .import(method)
            .ok()?;
        let outer_async = self.last_async;
        let translated = self.translate(&cx, &function);
        let is_async = std::mem::replace(&mut self.last_async, outer_async);
        let translated = translated.ok()?;
        if translated.initializer.is_some() || translated.text.contains("global::__FathomRuntime.")
        {
            return None;
        }
        // A method on a nested display class may name a private nested type of
        // that display class, which the enclosing class cannot access.
        if ty != owner {
            let relations = &self.universe.module(self.module).relations;
            let uses_private_nested = relations.enclosing_type.iter().any(|(&nested, &enc)| {
                enc == ty
                    && TypeDefRow::read(self.tables(), nested).is_ok_and(|r| {
                        r.flags & 7 == 3 && translated.text.contains(&ident(&self.string(r.name)))
                    })
            });
            if uses_private_nested {
                return None;
            }
        }
        crate::closures::merge(&mut self.closure_fields, translated.closure_fields);
        let own_params: Vec<String> = cx
            .arg_names
            .iter()
            .filter(|n| *n != "this")
            .cloned()
            .collect();
        let reserved: HashSet<String> = own_params.iter().cloned().collect();
        let local_in_struct = self
            .universe
            .module(self.module)
            .relations
            .method_owner
            .get(&method)
            .is_some_and(|&owner| {
                self.universe
                    .is_value_type(TypeDefId {
                        module: self.module,
                        rid: owner,
                    })
                    .unwrap_or(false)
            });
        let body = self.expand_lambdas(&translated.text, 1, &reserved, local_in_struct);
        // Its own compiler-named variables apart from the method's.
        let renamed = format!("f{}_", 100 + method);
        let mut body = crate::lambda::rename(&body, &renamed);
        for (param, variable) in closure_names.iter().zip(&variables) {
            let param = crate::lambda::rename(param, &renamed);
            body = replace_identifier(&body, &param, variable);
        }
        if let Some(variable) = &receiver {
            body = replace_identifier(&body, "this", variable);
        }
        let mut lines: Vec<&str> = body.lines().collect();
        if ret == "void" && lines.last().is_some_and(|l| l.trim() == "return;") {
            lines.pop();
        }
        let modifier = if is_async { "async " } else { "" };
        // It goes at the end of the block its closures are made in, where
        // their variables are in scope, or else at the end of the method.
        let text_lines: Vec<&str> = text.lines().collect();
        let indent_of = |l: &str| l.len() - l.trim_start().len();
        let made = variables
            .iter()
            .chain(receiver.iter())
            .filter_map(|variable| {
                // Its declaration, whatever it starts as (a copy of another
                // closure variable among them).
                text_lines.iter().position(|l| {
                    l.trim()
                        .split_once(" = ")
                        .is_some_and(|(left, _)| left.ends_with(&format!(" {variable}")))
                })
            })
            .max_by_key(|&at| indent_of(text_lines[at]));
        let (at, indent) = match made {
            Some(d) if indent_of(text_lines[d]) > 4 => {
                let depth = indent_of(text_lines[d]);
                let end = (d + 1..text_lines.len())
                    .find(|&i| indent_of(text_lines[i]) < depth && text_lines[i].trim() == "}")?;
                (end, " ".repeat(depth))
            }
            _ => (text_lines.len(), "    ".to_string()),
        };
        let mut declaration = vec![
            format!(
                "{indent}{modifier}{ret} {name}({})",
                params[..own].join(", ")
            ),
            format!("{indent}{{"),
        ];
        for line in lines {
            declaration.push(format!("{indent}{line}"));
        }
        declaration.push(format!("{indent}}}"));
        let mut all: Vec<String> = text_lines.iter().map(|l| l.to_string()).collect();
        all.splice(at..at, declaration);
        let mut out = all.join("\n");
        // The mentions, its own recursive calls among them, call it by name.
        let mut variables_again = Some(variables.clone());
        let mut receiver_again = receiver.clone();
        check(&out, &mut variables_again, &mut receiver_again)?;
        let mut found = sites(&out, written);
        found.sort_by_key(|s| std::cmp::Reverse(s.start));
        for site in found {
            match site.call {
                Some((args, end)) => {
                    let args = split_args(&args);
                    let call = format!("{name}({})", args[..own].join(", "));
                    out.replace_range(site.start..end, &call);
                }
                None => out.replace_range(site.start..site.name_end, name),
            }
        }
        Some(out)
    }

    /// The lambda for compiler-generated method `rid` called on `receiver`.
    fn lambda_text(
        &mut self,
        rid: u32,
        receiver: &str,
        fallback: &str,
        depth: usize,
        reserved: &HashSet<String>,
        in_struct: bool,
    ) -> Option<String> {
        let from = self.inlined.len();
        let text = self.lambda_text_of(rid, receiver, fallback, depth, reserved, in_struct);
        if text.is_some() {
            self.inlined.push(rid);
        } else {
            self.inlined.truncate(from);
        }
        text
    }

    /// The text of `lambda_text`, which records what it writes inside.
    fn lambda_text_of(
        &mut self,
        rid: u32,
        receiver: &str,
        fallback: &str,
        depth: usize,
        reserved: &HashSet<String>,
        in_struct: bool,
    ) -> Option<String> {
        if depth > 16 {
            return None;
        }
        let owner = *self
            .universe
            .module(self.module)
            .relations
            .method_owner
            .get(&rid)?;
        let generics = Generics {
            type_params: self.generic_names(Token::new(TableId::TypeDef, owner)),
            method_params: Vec::new(),
        };
        // A generic closure class must be used with its own type parameters
        // (as compilers do), for the lambda's body to read the same.
        if !generics.type_params.is_empty() {
            let own = self.namer.ty(&self.type_sig(owner), &generics).ok()?;
            let used = fallback.match_indices(&own).any(|(at, _)| {
                !fallback[at + own.len()..]
                    .chars()
                    .next()
                    .is_some_and(|c| c.is_alphanumeric() || c == '_' || c == '<')
            });
            if !used {
                return None;
            }
        }
        let (_, params, context) = self.signature_parts(rid, &generics, false).ok()?;
        if !context.generics.method_params.is_empty() || self.not_recovered(rid) {
            return None;
        }
        let function = Importer::in_universe(self.universe, self.module)
            .import(rid)
            .ok()?;
        let outer_async = self.last_async;
        let translated = self.translate(&context, &function);
        let is_async = std::mem::replace(&mut self.last_async, outer_async);
        let translated = translated.ok()?;
        if translated.initializer.is_some() || translated.text.contains("yield return ") {
            return None;
        }
        // A lambda method on a nested display class may name a private nested
        // type of that display class (such as an un-folded async state machine),
        // which the enclosing class cannot access.
        if receiver != "this" {
            let relations = &self.universe.module(self.module).relations;
            let uses_private_nested = relations.enclosing_type.iter().any(|(&nested, &enc)| {
                enc == owner
                    && TypeDefRow::read(self.tables(), nested).is_ok_and(|r| {
                        r.flags & 7 == 3 && translated.text.contains(&ident(&self.string(r.name)))
                    })
            });
            if uses_private_nested {
                return None;
            }
        }
        let modifier = if is_async { "async " } else { "" };
        crate::closures::merge(&mut self.closure_fields, translated.closure_fields);
        let prefix = format!("f{}_", depth + 1);
        let params = crate::lambda::rename(&params.join(", "), &prefix);
        let param_names: Vec<String> = params
            .split(", ")
            .filter_map(|p| p.rsplit(' ').next())
            .filter(|p| !p.is_empty())
            .map(str::to_string)
            .collect();
        let mut reserved = reserved.clone();
        reserved.extend(param_names.iter().cloned());
        let body = self.expand_lambdas(&translated.text, depth + 1, &reserved, in_struct);
        let mut body = crate::lambda::rename(&body, &prefix);
        if context.arg_names.first().is_some_and(|n| n == "this") {
            // `base.M()` calls M of the receiver's base class without a
            // virtual call; on another object C# has no such call.
            if receiver != "this" && crate::lambda::mentions(&body, "base") {
                return None;
            }
            body = crate::lambda::substitute_this(&body, receiver);
        }
        let body = crate::closures::merge_declarations(&crate::closures::inline(
            &body,
            &self.closure_fields,
            &param_names,
            &reserved,
            in_struct,
        ));
        // C# forbids anonymous functions inside structs from accessing `this` (CS1673).
        if in_struct && crate::lambda::mentions(&body, "this") {
            return None;
        }
        let mut lines: Vec<&str> = body.lines().filter(|l| !l.trim().is_empty()).collect();
        // Falling off the end returns.
        if lines.last().is_some_and(|l| l.trim() == "return;") {
            lines.pop();
        }
        if lines.is_empty() {
            return Some(format!("{modifier}({params}) =>\n{{\n}}"));
        }
        let body = lines.join("\n");
        if let [only] = lines.as_slice()
            && let Some(value) = only
                .trim()
                .strip_prefix("return ")
                .and_then(|l| l.strip_suffix(';'))
        {
            return Some(format!("{modifier}({params}) => {value}"));
        }
        Some(format!("{modifier}({params}) =>\n{{\n{body}\n}}"))
    }

    /// Records why a body is unsupported; its text and initializer.
    fn unsupported_body(&mut self, rid: u32, reason: &str) -> (String, Option<String>) {
        let key = reason
            .chars()
            .map(|c| if c.is_ascii_digit() { 'N' } else { c })
            .collect::<String>();
        *self.stats.unsupported.entry(key).or_default() += 1;
        let name = self.string(
            MethodDefRow::read(self.tables(), rid)
                .map(|r| r.name)
                .unwrap_or_default(),
        );
        self.stats
            .unsupported_methods
            .push(format!("{:#010x} {name}: {reason}", 0x0600_0000 | rid));
        let text = format!(
            "    throw null; // fathom: unsupported: {}",
            reason.replace('\n', " ")
        );
        if self.fallbacks.is_some() {
            return (Self::marked(rid, reason, &text), None);
        }
        (text, None)
    }

    fn method_modifiers(&self, rid: u32, interface: bool) -> (Vec<&'static str>, bool) {
        let Ok(row) = MethodDefRow::read(self.tables(), rid) else {
            return (Vec::new(), false);
        };
        let flags = row.flags;
        let name = self.string(row.name);
        if !name.starts_with('.') && self.implements_explicitly(rid) {
            return (Vec::new(), true);
        }
        let mut modifiers = Vec::new();
        let is_static = flags & 0x10 != 0;
        let is_virtual = flags & 0x40 != 0;
        let is_final = flags & 0x20 != 0;
        let is_abstract = flags & 0x400 != 0;
        let newslot = flags & 0x100 != 0;
        if interface {
            if is_static {
                modifiers.push("static");
                if is_abstract {
                    modifiers.push("abstract");
                } else if is_virtual {
                    modifiers.push("virtual");
                }
            }
            return (modifiers, false);
        }
        // Methods the compiler generated (local functions, lambdas) on a
        // user type are only called from it and its nested types, and may
        // take its private closure structs, which a more visible method
        // could not. On a generated type they are called from outside it.
        let owner_generated = self
            .universe
            .module(self.module)
            .relations
            .method_owner
            .get(&rid)
            .and_then(|&owner| TypeDefRow::read(self.tables(), owner).ok())
            .is_some_and(|row| self.string(row.name).starts_with('<'));
        if name.starts_with('<') && !owner_generated && flags & 0x40 == 0 {
            modifiers.push("private");
        } else {
            modifiers.push(Self::member_visibility(flags));
        }
        if self.safe_type && !self.is_async(rid) {
            modifiers.push("unsafe");
        }
        if is_static {
            modifiers.push("static");
        }
        if is_virtual {
            let overrides = !newslot && self.base_has_virtual(rid);
            if overrides {
                if is_final {
                    modifiers.push("sealed");
                }
                modifiers.push(if is_abstract {
                    "abstract override"
                } else {
                    "override"
                });
            } else if is_abstract {
                modifiers.push("abstract");
            } else if !is_final {
                modifiers.push("virtual");
            }
        }
        if flags & 0x2000 != 0 || row.impl_flags & 0x1000 != 0 {
            modifiers.push("extern");
        }
        (modifiers, false)
    }

    /// Whether a MethodImpl row names `rid` as the body of an interface method
    /// it does not implement implicitly: it is private, or its name differs.
    fn implements_explicitly(&self, rid: u32) -> bool {
        let Ok(row) = MethodDefRow::read(self.tables(), rid) else {
            return false;
        };
        if row.flags & 7 == 6 {
            return false;
        }
        let relations = &self.universe.module(self.module).relations;
        let Some(owner) = relations.method_owner.get(&rid) else {
            return false;
        };
        relations.method_impls.get(owner).is_some_and(|rows| {
            rows.iter().any(|&impl_rid| {
                MethodImplRow::read(self.tables(), impl_rid)
                    .is_ok_and(|r| r.body == Token::new(TableId::MethodDef, rid))
            })
        })
    }

    /// The name of the interface member an explicit implementation implements.
    fn implemented_name(&self, rid: u32) -> Option<String> {
        let relations = &self.universe.module(self.module).relations;
        let owner = relations.method_owner.get(&rid)?;
        for &impl_rid in relations.method_impls.get(owner)? {
            let row = MethodImplRow::read(self.tables(), impl_rid).ok()?;
            if row.body != Token::new(TableId::MethodDef, rid) {
                continue;
            }
            return match row.declaration.table_id()? {
                TableId::MemberRef => Some(
                    self.string(
                        MemberRefRow::read(self.tables(), row.declaration.rid())
                            .ok()?
                            .name,
                    ),
                ),
                TableId::MethodDef => Some(
                    self.string(
                        MethodDefRow::read(self.tables(), row.declaration.rid())
                            .ok()?
                            .name,
                    ),
                ),
                _ => None,
            };
        }
        None
    }

    /// Whether a base class declares a virtual method of the same name and
    /// parameter count.
    fn base_has_virtual(&self, rid: u32) -> bool {
        let Ok(row) = MethodDefRow::read(self.tables(), rid) else {
            return false;
        };
        let name = self.string(row.name);
        let count = sig::method(self.blob(row.signature)).map_or(0, |s| s.params.len());
        let owner = self
            .universe
            .module(self.module)
            .relations
            .method_owner
            .get(&rid)
            .copied()
            .unwrap_or(0);
        let mut current = self
            .universe
            .base_type(TypeDefId {
                module: self.module,
                rid: owner,
            })
            .ok()
            .flatten();
        for _ in 0..64 {
            let Some(base) = current else { return false };
            let module = self.universe.module(base.module);
            for method in module.metadata().type_methods(base.rid).unwrap_or_default() {
                let Ok(candidate) = MethodDefRow::read(&module.metadata().tables, method) else {
                    continue;
                };
                if candidate.flags & 0x40 == 0
                    || module
                        .metadata()
                        .strings
                        .get(candidate.name.0)
                        .ok()
                        .as_deref()
                        != Some(name.as_str())
                {
                    continue;
                }
                let candidate_count = module
                    .metadata()
                    .blobs
                    .get(candidate.signature.0)
                    .ok()
                    .and_then(|b| sig::method(b).ok())
                    .map_or(0, |s| s.params.len());
                if candidate_count == count {
                    return true;
                }
            }
            current = self.universe.base_type(base).ok().flatten();
        }
        false
    }

    /// The interface type of an explicit implementation, from MethodImpl.
    fn explicit_interface(&self, rid: u32, generics: &Generics) -> Option<String> {
        let relations = &self.universe.module(self.module).relations;
        let owner = relations.method_owner.get(&rid)?;
        for &impl_rid in relations.method_impls.get(owner)? {
            let row = MethodImplRow::read(self.tables(), impl_rid).ok()?;
            if row.body != Token::new(TableId::MethodDef, rid) {
                continue;
            }
            let parent = match row.declaration.table_id()? {
                TableId::MemberRef => {
                    MemberRefRow::read(self.tables(), row.declaration.rid())
                        .ok()?
                        .class
                }
                TableId::MethodDef => Token::new(
                    TableId::TypeDef,
                    *relations.method_owner.get(&row.declaration.rid())?,
                ),
                _ => return None,
            };
            let sig = self.token_type_sig(parent).ok()?;
            return self.namer.ty(&sig, generics).ok();
        }
        None
    }

    /// C# has `==` and `!=`, `<` and `>`, `<=` and `>=` in pairs only: the
    /// one the build's stripping left out, written with the other.
    fn missing_operator(
        &self,
        rid: u32,
        symbol: &str,
        modifiers: &str,
        params: &str,
        names: &[String],
    ) -> Option<Vec<String>> {
        let (partner, name) = match symbol {
            "==" => ("!=", "op_Inequality"),
            "!=" => ("==", "op_Equality"),
            "<" => (">", "op_GreaterThan"),
            ">" => ("<", "op_LessThan"),
            "<=" => (">=", "op_GreaterThanOrEqual"),
            ">=" => ("<=", "op_LessThanOrEqual"),
            _ => return None,
        };
        let signature = |rid: u32| {
            let row = MethodDefRow::read(self.tables(), rid).ok()?;
            let blobs = &self.universe.module(self.module).metadata().blobs;
            Some((self.string(row.name), blobs.get(row.signature.0).ok()?))
        };
        let (_, own) = signature(rid)?;
        let relations = &self.universe.module(self.module).relations;
        let owner = *relations.method_owner.get(&rid)?;
        let metadata = self.universe.module(self.module).metadata();
        for other in metadata.type_methods(owner).unwrap_or_default() {
            if signature(other).is_some_and(|(n, sig)| n == name && sig == own) {
                return None;
            }
        }
        let [a, b] = names else { return None };
        let value = if matches!(symbol, "==" | "!=") {
            format!("!({a} {symbol} {b})")
        } else {
            // `a > b` is `b < a`, where both are of one type.
            let ty = params.split_once(&format!(" {a}, "))?.0;
            if params != format!("{ty} {a}, {ty} {b}") {
                return None;
            }
            format!("{b} {symbol} {a}")
        };
        Some(vec![
            String::new(),
            "// fathom: not in the build (stripped); C# needs the pair".to_string(),
            format!("{modifiers} bool operator {partner}({params})"),
            "{".to_string(),
            format!("    return {value};"),
            "}".to_string(),
        ])
    }

    fn write_method(
        &mut self,
        rid: u32,
        generics: &Generics,
        type_name: &str,
        interface: bool,
        value_type: bool,
    ) {
        let Ok(row) = MethodDefRow::read(self.tables(), rid) else {
            return;
        };
        let raw = self.string(row.name);
        let (ret, params, context) = match self.signature(rid, generics, false) {
            Ok(parts) => parts,
            Err(reason) => {
                self.line(format!("// fathom: method {raw}: {reason}"));
                return;
            }
        };
        let token = Token::new(TableId::MethodDef, rid);
        let method_generics = &context.generics;
        let type_params = if method_generics.method_params.is_empty() {
            String::new()
        } else {
            let gp_rows = self
                .universe
                .module(self.module)
                .relations
                .generic_params
                .get(&token)
                .map_or(&[][..], Vec::as_slice);
            let list: Vec<String> = method_generics
                .method_params
                .iter()
                .enumerate()
                .map(|(index, name)| {
                    let attr = gp_rows
                        .get(index)
                        .map(|&r| self.attribute_prefix(Token::new(TableId::GenericParam, r)))
                        .unwrap_or_default();
                    format!("{attr}{name}")
                })
                .collect();
            format!("<{}>", list.join(", "))
        };
        let mut constraints = self.constraints(token, method_generics, 0);
        let (modifiers, explicit) = self.method_modifiers(rid, interface);
        // An override or explicit implementation inherits its constraints;
        // only `class` and `struct` may be repeated.
        if explicit || modifiers.iter().any(|m| m.contains("override")) {
            constraints = constraints
                .into_iter()
                .filter_map(|clause| {
                    let (head, list) = clause.split_once(" : ")?;
                    let kept: Vec<&str> = list
                        .split(", ")
                        .filter(|c| matches!(*c, "class" | "struct"))
                        .collect();
                    (!kept.is_empty()).then(|| format!("{head} : {}", kept.join(", ")))
                })
                .collect();
        }
        let abstract_body = row.flags & 0x400 != 0 || row.rva == 0 && row.flags & 0x2000 == 0;
        let pinvoke = row.flags & 0x2000 != 0;
        self.line("");
        if pinvoke {
            if let Some(attribute) = self.dll_import(rid) {
                self.line(attribute);
            }
        } else if row.impl_flags & 0x1000 != 0 {
            self.line("[global::System.Runtime.CompilerServices.MethodImpl(global::System.Runtime.CompilerServices.MethodImplOptions.InternalCall)]");
        }
        self.attribute_lines(token, "");
        let return_param = self
            .universe
            .module(self.module)
            .metadata()
            .method_params(rid)
            .unwrap_or_default()
            .into_iter()
            .find(|&p| ParamRow::read(self.tables(), p).is_ok_and(|r| r.sequence == 0));
        if let Some(p) = return_param {
            self.attribute_lines(Token::new(TableId::Param, p), "return: ");
        }
        let header = if raw == ".cctor" {
            format!(
                "{}static {type_name}()",
                if self.safe_type { "unsafe " } else { "" }
            )
        } else if raw == ".ctor" {
            format!("{} {type_name}({params})", modifiers.join(" "))
        } else if raw == "Finalize"
            && params.is_empty()
            && ret == "void"
            && !value_type
            && !interface
            && row.flags & 0x40 != 0
            && row.flags & 0x100 == 0
            && row.rva != 0
        {
            // C# writes a finalizer as a destructor, which adds the
            // try/finally calling the base finalizer itself.
            let (body, _, _, _) = self.body(rid, &context);
            match destructor_body(&body) {
                Some(body) => {
                    self.line(format!(
                        "{}~{type_name}()",
                        if self.safe_type { "unsafe " } else { "" }
                    ));
                    self.line("{");
                    for line in body.lines() {
                        self.line(line);
                    }
                    self.line("}");
                }
                None => {
                    self.line(format!(
                        "// fathom: finalizer of {type_name} left out: it does not end by calling the base finalizer"
                    ));
                    *self
                        .stats
                        .unsupported
                        .entry("finalizer".into())
                        .or_default() += 1;
                }
            }
            return;
        } else if row.flags & 0x800 != 0
            && row.flags & 0x10 != 0
            && operator_declaration(&raw).is_some()
        {
            let symbol = operator_declaration(&raw).expect("checked");
            self.missing_operator = self.missing_operator(
                rid,
                symbol,
                &modifiers.join(" "),
                &params,
                &context.arg_names,
            );
            match symbol {
                "implicit" | "explicit" => {
                    format!("{} {symbol} operator {ret}({params})", modifiers.join(" "))
                }
                _ => format!("{} {ret} operator {symbol}({params})", modifiers.join(" ")),
            }
        } else if explicit {
            let Some(interface_type) = self.explicit_interface(rid, generics) else {
                self.line(format!(
                    "// fathom: explicit implementation {raw} without MethodImpl"
                ));
                return;
            };
            let implemented = self.implemented_name(rid).unwrap_or_else(|| raw.clone());
            let short =
                ident(split_arity(implemented.rsplit('.').next().unwrap_or(&implemented)).0);
            format!(
                "{}{ret} {interface_type}.{short}{type_params}({params})",
                if self.safe_type && !self.is_async(rid) {
                    "unsafe "
                } else {
                    ""
                }
            )
        } else {
            let name = method_name(self.universe, self.module, rid);
            format!(
                "{} {ret} {name}{type_params}({params})",
                modifiers.join(" ")
            )
            .trim_start()
            .to_string()
        };
        let clauses = if constraints.is_empty() {
            String::new()
        } else {
            format!(" {}", constraints.join(" "))
        };
        if pinvoke
            || row.impl_flags & 0x1000 != 0
            || row.impl_flags & 3 == 3
            || abstract_body && (interface || row.flags & 0x400 != 0)
        {
            self.line(format!("{header}{clauses};"));
            return;
        }
        if row.rva == 0 {
            self.line(format!(
                "{header}{clauses} {{ throw null; }} // fathom: no body"
            ));
            return;
        }
        let (body, initializer) = match self.ctor_bodies.remove(&rid) {
            Some(translated) => translated,
            None => {
                let (body, initializer, _, _) = self.body(rid, &context);
                (body, initializer)
            }
        };
        // C# cannot await in an unsafe context, which an async local
        // function or lambda inside would be.
        let header = if body.contains("await ") && header.contains("unsafe ") {
            header.replacen("unsafe ", "", 1)
        } else {
            header
        };
        // An async body's declaration says so, before the return type.
        let header = if std::mem::take(&mut self.last_async) {
            let marker = format!("{ret} ");
            match header.find(&marker) {
                Some(at) => format!("{}async {}", &header[..at], &header[at..]),
                None => header,
            }
        } else {
            header
        };
        // An unsupported constructor still has to name a base constructor
        // when the base has no parameterless one.
        let initializer = match initializer {
            None if raw == ".ctor" && !value_type && row.flags & 0x10 == 0 => {
                self.fallback_initializer(rid)
            }
            other => other,
        };
        let initializer = initializer.map(|i| format!(" : {i}")).unwrap_or_default();
        self.line(format!("{header}{initializer}{clauses}"));
        self.line("{");
        for line in body.lines() {
            self.line(line);
        }
        self.line("}");
    }

    fn dll_import(&self, rid: u32) -> Option<String> {
        let relations = &self.universe.module(self.module).relations;
        let map = ImplMapRow::read(
            self.tables(),
            *relations
                .impl_map
                .get(&Token::new(TableId::MethodDef, rid))?,
        )
        .ok()?;
        let library = ModuleRefRow::read(self.tables(), map.import_scope)
            .ok()
            .map(|m| self.string(m.name))
            .unwrap_or_default();
        let entry = self.string(map.import_name);
        let units: Vec<u16> = library.encode_utf16().collect();
        let mut attribute = format!(
            "[global::System.Runtime.InteropServices.DllImport({}",
            crate::names::string_literal(&units)
        );
        let entry_units: Vec<u16> = entry.encode_utf16().collect();
        attribute.push_str(&format!(
            ", EntryPoint = {}",
            crate::names::string_literal(&entry_units)
        ));
        let charset = match map.flags & 0x6 {
            0x2 => Some("Ansi"),
            0x4 => Some("Unicode"),
            0x6 => Some("Auto"),
            _ => None,
        };
        if let Some(charset) = charset {
            attribute.push_str(&format!(
                ", CharSet = global::System.Runtime.InteropServices.CharSet.{charset}"
            ));
        }
        if map.flags & 0x1 != 0 {
            attribute.push_str(", ExactSpelling = true");
        }
        if map.flags & 0x40 != 0 {
            attribute.push_str(", SetLastError = true");
        }
        let convention = match map.flags & 0x700 {
            0x200 => Some("Cdecl"),
            0x300 => Some("StdCall"),
            0x400 => Some("ThisCall"),
            0x500 => Some("FastCall"),
            _ => None,
        };
        if let Some(convention) = convention {
            attribute.push_str(&format!(", CallingConvention = global::System.Runtime.InteropServices.CallingConvention.{convention}"));
        }
        attribute.push_str(")]");
        Some(attribute)
    }

    /// Every accessor (method row) of a property or event.
    fn accessors_of(&self, association: Token) -> Vec<u32> {
        let relations = &self.universe.module(self.module).relations;
        relations
            .semantics
            .get(&association)
            .map_or(&[][..], Vec::as_slice)
            .iter()
            .filter_map(|&rid| Some(MethodSemanticsRow::read(self.tables(), rid).ok()?.method))
            .collect()
    }

    fn accessor(&self, association: Token, semantics_mask: u16) -> Option<u32> {
        let relations = &self.universe.module(self.module).relations;
        relations
            .semantics
            .get(&association)?
            .iter()
            .find_map(|&rid| {
                let row = MethodSemanticsRow::read(self.tables(), rid).ok()?;
                (row.semantics & semantics_mask != 0).then_some(row.method)
            })
    }

    fn write_property(&mut self, rid: u32, generics: &Generics, interface: bool, value_type: bool) {
        let Ok(row) = PropertyRow::read(self.tables(), rid) else {
            return;
        };
        let token = Token::new(TableId::Property, rid);
        let raw = self.string(row.name);
        let getter = self.accessor(token, 0x2);
        let setter = self.accessor(token, 0x1);
        let Some(primary) = getter.or(setter) else {
            return;
        };
        let Ok(signature) = sig::property(self.blob(row.signature)) else {
            return;
        };
        let property_type = match unmodified(&signature.ret) {
            TypeSig::ByRef(inner) => self.namer.ty(inner, generics).map(|t| format!("ref {t}")),
            other => self.namer.ty(other, generics),
        };
        let Ok(property_type) = property_type else {
            self.line(format!("// fathom: property {raw} has an unwritable type"));
            return;
        };
        // The property is as visible as its most visible accessor.
        let visibility_of =
            |tables: &Tables, m: u32| MethodDefRow::read(tables, m).map_or(0, |r| r.flags & 7);
        let widest = match (getter, setter) {
            (Some(g), Some(s))
                if visibility_of(self.tables(), s) > visibility_of(self.tables(), g) =>
            {
                s
            }
            _ => primary,
        };
        let (mut modifiers, explicit) = self.method_modifiers(widest, interface);
        // `protected` and `internal` accessors have no wider one between
        // them: the property is `protected internal`, which C# lets only
        // one accessor narrow, so the `internal` one widens to it.
        let split = match (getter, setter) {
            (Some(g), Some(s)) => {
                let pair = (
                    visibility_of(self.tables(), g),
                    visibility_of(self.tables(), s),
                );
                matches!(pair, (3, 4) | (4, 3))
            }
            _ => false,
        };
        if split && !interface && !explicit {
            for modifier in modifiers.iter_mut() {
                if matches!(*modifier, "protected" | "internal") {
                    *modifier = "protected internal";
                }
            }
        }
        let indexer = !signature.params.is_empty();
        let accessor_generics = Generics {
            type_params: generics.type_params.clone(),
            method_params: Vec::new(),
        };
        let (_, params, _) = match self.signature_parts(primary, &accessor_generics, false) {
            Ok(parts) => parts,
            Err(reason) => {
                self.line(format!("// fathom: property {raw}: {reason}"));
                return;
            }
        };
        let index_params = if indexer {
            let count = signature.params.len();
            params[..count.min(params.len())].join(", ")
        } else {
            String::new()
        };
        let name = if explicit {
            let Some(interface_type) = self.explicit_interface(primary, generics) else {
                self.line(format!(
                    "// fathom: explicit property {raw} without MethodImpl"
                ));
                return;
            };
            let implemented = self
                .implemented_name(primary)
                .map(|n| {
                    n.trim_start_matches("get_")
                        .trim_start_matches("set_")
                        .to_string()
                })
                .unwrap_or_else(|| raw.clone());
            if indexer {
                format!("{interface_type}.this[{index_params}]")
            } else {
                format!(
                    "{interface_type}.{}",
                    ident(implemented.rsplit('.').next().unwrap_or(&implemented))
                )
            }
        } else if indexer {
            if raw != "Item" {
                self.line(format!(
                    "[global::System.Runtime.CompilerServices.IndexerName({})]",
                    crate::names::string_literal(&raw.encode_utf16().collect::<Vec<_>>())
                ));
            }
            format!("this[{index_params}]")
        } else {
            ident(&raw)
        };
        let start = self.out.len();
        self.line("");
        self.attribute_lines(token, "");
        let head_at = self.out.len();
        let head = format!("{} {property_type} {name}", modifiers.join(" "))
            .trim_start()
            .to_string();
        self.line(&head);
        self.line("{");
        self.indent += 1;
        let primary_visibility = if split {
            3
        } else {
            visibility_of(self.tables(), widest)
        };
        // Accessors the compiler made around `<Name>k__BackingField`.
        let generated = |m: Option<u32>| {
            m.is_none_or(|m| {
                self.has_attribute(
                    Token::new(TableId::MethodDef, m),
                    "System.Runtime.CompilerServices",
                    "CompilerGeneratedAttribute",
                )
            })
        };
        let accessor_has_return_attrs = |m: Option<u32>| {
            m.is_some_and(|m| {
                self.universe
                    .module(self.module)
                    .metadata()
                    .method_params(m)
                    .unwrap_or_default()
                    .into_iter()
                    .find(|&p| ParamRow::read(self.tables(), p).is_ok_and(|r| r.sequence == 0))
                    .is_some_and(|p| {
                        !crate::attributes::Attributes { namer: &self.namer }
                            .of(Token::new(TableId::Param, p))
                            .is_empty()
                    })
            })
        };
        let auto = getter.is_some()
            && generated(getter)
            && generated(setter)
            && !accessor_has_return_attrs(getter)
            && !accessor_has_return_attrs(setter)
            && !indexer
            && !explicit
            && !interface;
        let mut auto_accessors = Vec::new();
        let mut is_init = false;
        for (accessor, keyword, setter_flag) in [(getter, "get", false), (setter, "set", true)] {
            let Some(accessor) = accessor else { continue };
            let Ok(accessor_row) = MethodDefRow::read(self.tables(), accessor) else {
                continue;
            };
            let visibility =
                if accessor_row.flags & 7 != primary_visibility && !interface && !explicit {
                    format!("{} ", Self::member_visibility(accessor_row.flags))
                } else {
                    String::new()
                };
            let has_body = accessor_row.rva != 0 && accessor_row.flags & 0x400 == 0;
            // An init accessor returns void modified by IsExternalInit. It
            // is written as such only where it must be (readonly structs):
            // object initializers that would call it are written as plain
            // assignments, which only a set accessor allows.
            let readonly_owner = value_type
                && self
                    .universe
                    .module(self.module)
                    .relations
                    .method_owner
                    .get(&accessor)
                    .is_some_and(|&owner| {
                        self.readonly_struct(Token::new(TableId::TypeDef, owner))
                    });
            let keyword = if setter_flag
                && readonly_owner
                && sig::method(self.blob(accessor_row.signature)).is_ok_and(|m| {
                    matches!(&m.ret, TypeSig::Modified { required: true, modifier, .. }
                    if matches!(**modifier, TypeSig::Type(_, t)
                        if self.universe.full_name(self.module, t).is_some_and(|(_, n)| {
                            n.last().is_some_and(|l| *l == b"IsExternalInit")
                        })))
                }) {
                is_init = true;
                "init"
            } else {
                keyword
            };
            auto_accessors.push(format!("{visibility}{keyword};"));
            let return_param = self
                .universe
                .module(self.module)
                .metadata()
                .method_params(accessor)
                .unwrap_or_default()
                .into_iter()
                .find(|&p| ParamRow::read(self.tables(), p).is_ok_and(|r| r.sequence == 0));
            if let Some(p) = return_param {
                self.attribute_lines(Token::new(TableId::Param, p), "return: ");
            }
            if !has_body {
                self.line(format!("{visibility}{keyword};"));
                continue;
            }
            match self.signature(accessor, &accessor_generics, setter_flag) {
                Ok((_, _, context)) => {
                    let (body, _, _, _) = self.body(accessor, &context);
                    self.line(format!("{visibility}{keyword}"));
                    self.line("{");
                    for line in body.lines() {
                        self.line(line);
                    }
                    self.line("}");
                }
                Err(reason) => self.line(format!(
                    "{visibility}{keyword} {{ throw null; }} // fathom: {reason}"
                )),
            }
        }
        self.indent -= 1;
        self.line("}");
        let _ = value_type;
        if auto {
            let owner_rid = self
                .universe
                .module(self.module)
                .relations
                .method_owner
                .get(&primary)
                .copied()
                .unwrap_or(0);
            let backing_raw = format!("<{raw}>k__BackingField");
            let field_rid = self
                .universe
                .module(self.module)
                .metadata()
                .type_fields(owner_rid)
                .unwrap_or_default()
                .into_iter()
                .find(|&f| {
                    FieldRow::read(self.tables(), f)
                        .is_ok_and(|fr| self.string(fr.name) == backing_raw)
                });
            self.auto_properties.push(AutoProperty {
                start,
                head_at,
                end: self.out.len(),
                backing: ident(&backing_raw),
                field_rid,
                owner_rid,
                getter,
                setter,
                is_init,
                name: name.clone(),
                head,
                accessors: auto_accessors.join(" "),
                has_setter: setter.is_some(),
            });
        }
    }

    /// Writes an event with its accessors. For one whose accessors are
    /// those C# gives a field-like event (see `field_like_accessor`), also
    /// gives its backing field's name and the declaration (`public event
    /// T Name`) that stands for both.
    fn write_event(
        &mut self,
        rid: u32,
        generics: &Generics,
        interface: bool,
        value_type: bool,
    ) -> Option<(String, String)> {
        let Ok(row) = EventRow::read(self.tables(), rid) else {
            return None;
        };
        let token = Token::new(TableId::Event, rid);
        let raw = self.string(row.name);
        let adder = self.accessor(token, 0x8);
        let remover = self.accessor(token, 0x10);
        let (Some(adder), Some(remover)) = (adder, remover) else {
            return None;
        };
        let Ok(event_type) = self
            .token_type_sig(row.event_type)
            .and_then(|s| self.namer.ty(&s, generics))
        else {
            self.line(format!("// fathom: event {raw} has an unwritable type"));
            return None;
        };
        let (modifiers, explicit) = self.method_modifiers(adder, interface);
        let abstract_event = MethodDefRow::read(self.tables(), adder)
            .is_ok_and(|r| r.flags & 0x400 != 0 || r.rva == 0);
        let name = if explicit {
            let Some(interface_type) = self.explicit_interface(adder, generics) else {
                return None;
            };
            let implemented = self
                .implemented_name(adder)
                .map(|n| n.trim_start_matches("add_").to_string())
                .unwrap_or_else(|| raw.clone());
            format!(
                "{interface_type}.{}",
                ident(implemented.rsplit('.').next().unwrap_or(&implemented))
            )
        } else {
            ident(&raw)
        };
        self.line("");
        self.attribute_lines(token, "");
        if abstract_event {
            self.line(format!("{} event {event_type} {name};", modifiers.join(" ")).trim_start());
            return None;
        }
        self.line(format!("{} event {event_type} {name}", modifiers.join(" ")).trim_start());
        self.line("{");
        self.indent += 1;
        let accessor_generics = Generics {
            type_params: generics.type_params.clone(),
            method_params: Vec::new(),
        };
        // The field of the event's name a field-like event keeps its
        // handlers in, as written (`Name__field`, renamed beside the event).
        let owner = self
            .universe
            .module(self.module)
            .relations
            .method_owner
            .get(&adder)
            .copied();
        let backing = owner.and_then(|owner| {
            self.universe
                .module(self.module)
                .metadata()
                .type_fields(owner)
                .unwrap_or_default()
                .into_iter()
                // Private, so only the type and its nested types (whose
                // text is renamed) can name it.
                .find(|&f| {
                    FieldRow::read(self.tables(), f)
                        .is_ok_and(|r| self.string(r.name) == raw && r.flags & 7 == 1)
                })
                .map(|f| field_name(self.universe, self.module, f))
        });
        let owner_text = owner
            .and_then(|o| self.namer.ty(&self.type_sig(o), generics).ok())
            .unwrap_or_default();
        let mut field_like = !explicit && !interface && backing.is_some();
        for (accessor, keyword) in [(adder, "add"), (remover, "remove")] {
            match self.signature(accessor, &accessor_generics, true) {
                Ok((_, _, context)) => {
                    let (body, _, _, _) = self.body(accessor, &context);
                    let combine = if keyword == "add" {
                        "Combine"
                    } else {
                        "Remove"
                    };
                    field_like &= backing.as_deref().is_some_and(|backing| {
                        field_like_accessor(&body, backing, &owner_text, combine)
                    });
                    self.line(keyword);
                    self.line("{");
                    for line in body.lines() {
                        self.line(line);
                    }
                    self.line("}");
                }
                Err(reason) => {
                    field_like = false;
                    self.line(format!("{keyword} {{ throw null; }} // fathom: {reason}"))
                }
            }
        }
        self.indent -= 1;
        self.line("}");
        let _ = value_type;
        field_like.then(|| {
            (
                backing.unwrap_or_default(),
                format!("{} event {event_type} {name}", modifiers.join(" "))
                    .trim_start()
                    .to_string(),
            )
        })
    }
}

/// Whether an event accessor's body is the one C# writes for a field-like
/// event (any loop shape): it reads and writes nothing but locals,
/// `value` and the event's `backing` field (`this.F`, or `owner.F` when
/// static), and calls nothing but `Delegate.<combine>(copy, value)`
/// (`Combine` to add, `Remove` to remove) and `Interlocked.CompareExchange`.
fn field_like_accessor(body: &str, backing: &str, owner: &str, combine: &str) -> bool {
    const DELEGATE: &str = "global::System.Delegate.";
    const INTERLOCKED: &str = "global::System.Threading.Interlocked.CompareExchange<";
    if !body.contains(INTERLOCKED) || body.contains('"') || body.contains("throw") {
        return false;
    }
    // The handler is the second argument.
    let call = format!("{DELEGATE}{combine}(");
    let Some(at) = body.find(&call) else {
        return false;
    };
    let args_start = at + call.len();
    let mut depth = 1usize;
    let mut end = args_start;
    for (i, b) in body[args_start..].bytes().enumerate() {
        match b {
            b'(' => depth += 1,
            b')' => {
                depth -= 1;
                if depth == 0 {
                    end = args_start + i;
                    break;
                }
            }
            _ => {}
        }
    }
    let args = &body[args_start..end];
    let Some(comma) = crate::ctor::top_level_comma(args) else {
        return false;
    };
    // Each argument, without a cast (`(global::System.Delegate)(x)`).
    let uncast = |arg: &str| {
        let arg = arg.trim();
        arg.strip_prefix('(')
            .and_then(|a| a.split_once(")("))
            .map_or(arg, |(_, inner)| inner)
            .trim_end_matches(')')
            .to_string()
    };
    if uncast(&args[comma + 1..]) != "value" || uncast(&args[..comma]) == "value" {
        return false;
    }
    // Nothing else is called or accessed.
    let mut rest = body
        .replace(&format!("{DELEGATE}{combine}("), "(")
        .replace("global::System.Delegate", "Delegate")
        .replace(INTERLOCKED, "<");
    rest = rest.replace(&format!("this.{backing}"), backing);
    if !owner.is_empty() {
        rest = rest.replace(&format!("{owner}.{backing}"), backing);
    }
    // Type names: a qualified name followed by `)` (a cast), `>` or `,`
    // (type arguments) or a declared name.
    let mut types = String::with_capacity(rest.len());
    let mut remaining = rest.as_str();
    while let Some(at) = remaining.find("global::") {
        types.push_str(&remaining[..at]);
        let mut name_end = remaining[at..]
            .find(|c: char| !(c.is_alphanumeric() || c == '_' || c == '.' || c == ':'))
            .map_or(remaining.len(), |e| at + e);
        // Type arguments belong to the name.
        if remaining[name_end..].starts_with('<') {
            let mut depth = 0usize;
            for (i, b) in remaining[name_end..].bytes().enumerate() {
                match b {
                    b'<' => depth += 1,
                    b'>' => {
                        depth -= 1;
                        if depth == 0 {
                            name_end += i + 1;
                            break;
                        }
                    }
                    b';' | b'(' | b'=' => break,
                    _ => {}
                }
            }
        }
        let after = &remaining[name_end..];
        let declares = after.strip_prefix(' ').is_some_and(|a| {
            a.starts_with(|c: char| c.is_alphabetic() || c == '_') && !a.starts_with("is ")
        });
        if after.starts_with([')', '>', ',']) || declares {
            types.push('T');
        } else {
            types.push_str(&remaining[at..name_end]);
        }
        remaining = &remaining[name_end..];
    }
    types.push_str(remaining);
    let rest = types;
    if rest.contains('.') {
        return false;
    }
    // Calls: an identifier right before `(`.
    let bytes = rest.as_bytes();
    for (i, &b) in bytes.iter().enumerate() {
        if b == b'(' && i > 0 && (bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_') {
            let word_start = rest[..i]
                .rfind(|c: char| !(c.is_alphanumeric() || c == '_'))
                .map_or(0, |p| p + 1);
            if !matches!(&rest[word_start..i], "while" | "if") {
                return false;
            }
        }
    }
    rest.contains(backing) && rest.contains("value")
}

/// `text` with every `word` that stands alone (not part of a longer name)
/// replaced by `with`.
fn replace_word(text: &str, word: &str, with: &str) -> String {
    let is_word = |c: char| c.is_alphanumeric() || c == '_' || c == '@';
    let mut out = String::with_capacity(text.len());
    let mut last = 0;
    for (at, _) in text.match_indices(word) {
        let before = text[..at].chars().next_back();
        let after = text[at + word.len()..].chars().next();
        if before.is_some_and(is_word) || after.is_some_and(is_word) {
            continue;
        }
        out.push_str(&text[last..at]);
        out.push_str(with);
        last = at + word.len();
    }
    out.push_str(&text[last..]);
    out
}

/// The C# operator a special method name declares.
/// A finalizer's body without the base finalizer call a destructor adds:
/// the `try { ... } finally { base.Finalize(); }` C# compilers write, or a
/// last statement calling it (Visual Basic), which a destructor then makes
/// run also when the body throws.
fn destructor_body(body: &str) -> Option<String> {
    let mut lines: Vec<&str> = body.lines().filter(|l| !l.trim().is_empty()).collect();
    // The end of the body, and labels there that jumps out of the try
    // target, stay after it.
    let mut trailer = Vec::new();
    while let Some(last) = lines.last() {
        let t = last.trim();
        if t == "return;" || t.ends_with(": ;") {
            trailer.insert(0, *last);
            lines.pop();
        } else {
            break;
        }
    }
    let is_base_call = |t: &str| {
        t == "base.Finalize();" || t.starts_with("((") && t.ends_with(")(this)).Finalize();")
    };
    let indent_of = |l: &str| l.len() - l.trim_start().len();
    let top = indent_of(lines.first()?);
    let tail = ["}", "finally", "{", "base.Finalize();", "}"];
    let mut out: Vec<String> = Vec::new();
    let end = lines.len().checked_sub(tail.len());
    let start = lines
        .iter()
        .position(|l| l.trim() == "try" && indent_of(l) == top);
    let wrapped = match (start, end) {
        (Some(start), Some(end)) if start + 2 <= end => {
            let deeper = top + 4;
            lines[end..].iter().zip(tail).all(|(line, expected)| {
                let t = line.trim();
                if expected == "base.Finalize();" {
                    indent_of(line) == top + 4 && is_base_call(t)
                } else {
                    indent_of(line) == top && t == expected
                }
            }) && lines[start + 1].trim() == "{"
                && indent_of(lines[start + 1]) == top
                && lines[start + 2..end].iter().all(|l| indent_of(l) >= deeper)
        }
        _ => false,
    };
    if wrapped {
        let (start, end) = (start?, end?);
        out.extend(lines[..start].iter().map(|l| l.to_string()));
        for line in &lines[start + 2..end] {
            out.push(line.strip_prefix("    ").unwrap_or(line).to_string());
        }
    } else {
        let (last, rest) = lines.split_last()?;
        if indent_of(last) != top || !is_base_call(last.trim()) {
            return None;
        }
        out.extend(rest.iter().map(|l| l.to_string()));
    }
    // A trailing `return;` alone adds nothing.
    if trailer.len() > 1 || trailer.first().is_some_and(|l| l.trim() != "return;") {
        out.extend(trailer.iter().map(|l| l.to_string()));
    }
    Some(out.join("\n"))
}

/// A constant written for a declaration of type `ty`: the literal alone
/// when it is an integer the type holds, a cast otherwise.
fn constant_as(ty: &str, value: &str) -> String {
    let literal = value.trim_start_matches('(').trim_end_matches(')');
    let digits = literal.trim_end_matches(['u', 'U', 'l', 'L']);
    let range: Option<(i128, i128)> = match ty {
        "sbyte" => Some((i8::MIN.into(), i8::MAX.into())),
        "byte" => Some((0, u8::MAX.into())),
        "short" => Some((i16::MIN.into(), i16::MAX.into())),
        "ushort" => Some((0, u16::MAX.into())),
        "int" => Some((i32::MIN.into(), i32::MAX.into())),
        "uint" => Some((0, u32::MAX.into())),
        "long" => Some((i64::MIN.into(), i64::MAX.into())),
        "ulong" => Some((0, u64::MAX.into())),
        _ => None,
    };
    if let Some((low, high)) = range
        && let Ok(number) = digits.parse::<i128>()
        && (low..=high).contains(&number)
    {
        // A suffix the type needs (`ulong` above long's range) stays.
        let suffix = match ty {
            "uint" if number > i32::MAX.into() => "u",
            "long" if number > i32::MAX.into() || number < i32::MIN.into() => "L",
            "ulong" if number > i64::MAX.into() => "UL",
            "ulong" if number > u32::MAX.into() => "L",
            _ => "",
        };
        return format!("{number}{suffix}");
    }
    format!("unchecked(({ty})({value}))")
}

fn operator_declaration(name: &str) -> Option<&'static str> {
    Some(match name {
        "op_Addition" => "+",
        "op_Subtraction" => "-",
        "op_Multiply" => "*",
        "op_Division" => "/",
        "op_Modulus" => "%",
        "op_BitwiseAnd" => "&",
        "op_BitwiseOr" => "|",
        "op_ExclusiveOr" => "^",
        "op_LeftShift" => "<<",
        "op_RightShift" => ">>",
        "op_Equality" => "==",
        "op_Inequality" => "!=",
        "op_LessThan" => "<",
        "op_GreaterThan" => ">",
        "op_LessThanOrEqual" => "<=",
        "op_GreaterThanOrEqual" => ">=",
        "op_UnaryNegation" => "-",
        "op_UnaryPlus" => "+",
        "op_LogicalNot" => "!",
        "op_OnesComplement" => "~",
        "op_Increment" => "++",
        "op_Decrement" => "--",
        "op_True" => "true",
        "op_False" => "false",
        "op_Implicit" => "implicit",
        "op_Explicit" => "explicit",
        _ => return None,
    })
}

/// For a method that implements an interface method explicitly (a MethodImpl
/// names it, and it is not public), the interface type and member name.
pub fn explicit_target(universe: &Universe, id: MethodDefId) -> Option<(TypeSig, String)> {
    let module = universe.module(id.module);
    let tables = &module.metadata().tables;
    let row = MethodDefRow::read(tables, id.rid).ok()?;
    if row.flags & 7 == 6 {
        return None;
    }
    let owner = module.relations.method_owner.get(&id.rid)?;
    for &impl_rid in module.relations.method_impls.get(owner)? {
        let implementation = MethodImplRow::read(tables, impl_rid).ok()?;
        if implementation.body != Token::new(TableId::MethodDef, id.rid) {
            continue;
        }
        let (parent, name) = match implementation.declaration.table_id()? {
            TableId::MemberRef => {
                let member = MemberRefRow::read(tables, implementation.declaration.rid()).ok()?;
                (
                    member.class,
                    module.metadata().strings.get(member.name.0).ok()?,
                )
            }
            TableId::MethodDef => {
                let method = MethodDefRow::read(tables, implementation.declaration.rid()).ok()?;
                let owner = module
                    .relations
                    .method_owner
                    .get(&implementation.declaration.rid())?;
                (
                    Token::new(TableId::TypeDef, *owner),
                    module.metadata().strings.get(method.name.0).ok()?,
                )
            }
            _ => return None,
        };
        let interface = match parent.table_id()? {
            TableId::TypeSpec => {
                let spec = TypeSpecRow::read(tables, parent.rid()).ok()?;
                sig::type_spec(module.metadata().blobs.get(spec.signature.0).ok()?).ok()?
            }
            _ => TypeSig::Type(TypeKind::Class, parent),
        };
        return Some((interface, name));
    }
    None
}

/// The line of a `yield break;` that only ends the iteration where falling
/// off the end would: the last statement, or the last one of a block that
/// ends it (a try block with its finally, a using, an if).
fn final_yield_break(lines: &[&str]) -> Option<usize> {
    let indent = |l: &str| l.len() - l.trim_start().len();
    let mut at = lines.len().checked_sub(1)?;
    for _ in 0..16 {
        let line = lines[at].trim();
        if line == "yield break;" {
            return Some(at);
        }
        if line != "}" {
            return None;
        }
        // The block this brace closes, and its header.
        let depth = indent(lines[at]);
        let open = (0..at)
            .rev()
            .find(|&i| indent(lines[i]) == depth && lines[i].trim() == "{")?;
        let header = lines[open.checked_sub(1)?].trim();
        if header == "finally" {
            // The try block's closing brace comes before the finally.
            at = open.checked_sub(2)?;
            if lines[at].trim() != "}" || indent(lines[at]) != depth {
                return None;
            }
        }
        let opens_block = |h: &str| {
            h == "try"
                || h == "else"
                || h.starts_with("using (")
                || h.starts_with("lock (")
                || h.starts_with("if (")
                || h.starts_with("else if (")
                || h.starts_with("catch")
        };
        let header = lines[(0..at)
            .rev()
            .find(|&i| indent(lines[i]) == depth && lines[i].trim() == "{")?
            .checked_sub(1)?]
        .trim();
        if !opens_block(header) {
            return None;
        }
        at = at.checked_sub(1)?;
    }
    None
}

/// The argument a kickoff method copies into its state machine as `value`:
/// `ldarg a` itself, or a local it sets once from one and never takes the
/// address of (IL2CPP lifts copy arguments through locals). The kickoff
/// must run straight through so that the one store precedes the read.
fn kickoff_argument(
    kickoff: &fathom_cil::ir::Function,
    value: fathom_cil::ir::ValueId,
) -> Option<u16> {
    kickoff_argument_read(kickoff, value, false)
}

/// The argument `value` is, or with `members` also the address of one that
/// is only taken to read its members.
fn kickoff_argument_read(
    kickoff: &fathom_cil::ir::Function,
    value: fathom_cil::ir::ValueId,
    members: bool,
) -> Option<u16> {
    use fathom_cil::ir::{Op, ValueDef};
    let insts = || kickoff.blocks.iter().flat_map(|b| &b.insts);
    let mut value = value;
    for _ in 0..4 {
        let ValueDef::Inst { block, index } = kickoff.value(value).def else {
            return None;
        };
        match kickoff.blocks[block.0 as usize].insts[index as usize].op {
            Op::LdArg(a) | Op::LdArgA(a) => {
                let address = matches!(
                    kickoff.blocks[block.0 as usize].insts[index as usize].op,
                    Op::LdArgA(_)
                );
                let written = insts().any(|i| match i.op {
                    Op::StArg(b) => a == b,
                    Op::LdArgA(b) => a == b && !i.result.is_some_and(|r| members_read(kickoff, r)),
                    _ => false,
                });
                return (!written && (members || !address)).then_some(a);
            }
            Op::LdLoc(_) => value = kickoff_local(kickoff, value)?,
            _ => return None,
        }
    }
    None
}

/// Whether an address is only used to read members of the struct there.
fn members_read(kickoff: &fathom_cil::ir::Function, address: fathom_cil::ir::ValueId) -> bool {
    use fathom_cil::ir::Op;
    kickoff.blocks.iter().all(|block| {
        !block.terminator.operands().contains(&address)
            && block
                .insts
                .iter()
                .filter(|i| i.args.contains(&address))
                .all(|i| match i.op {
                    Op::LdFld(_) => true,
                    Op::LdFldA(_) => i.result.is_some_and(|r| members_read(kickoff, r)),
                    _ => false,
                })
    })
}

/// What a local read as `value` was set to: the kickoff runs straight
/// through, sets it once before and never takes its address.
fn kickoff_local(
    kickoff: &fathom_cil::ir::Function,
    value: fathom_cil::ir::ValueId,
) -> Option<fathom_cil::ir::ValueId> {
    use fathom_cil::ir::{Op, Terminator, ValueDef};
    let straight = kickoff
        .blocks
        .iter()
        .enumerate()
        .all(|(i, b)| match &b.terminator {
            Terminator::Jump(edge) => edge.target.0 as usize > i,
            Terminator::Return(_) => true,
            _ => false,
        });
    let ValueDef::Inst { block, index } = kickoff.value(value).def else {
        return None;
    };
    let Op::LdLoc(n) = kickoff.blocks[block.0 as usize].insts[index as usize].op else {
        return None;
    };
    let insts = || kickoff.blocks.iter().flat_map(|b| &b.insts);
    if !straight || insts().any(|i| matches!(i.op, Op::LdLocA(m) if m == n)) {
        return None;
    }
    let mut stores = kickoff.blocks.iter().enumerate().flat_map(|(bi, b)| {
        b.insts
            .iter()
            .enumerate()
            .filter(move |(_, i)| matches!(i.op, Op::StLoc(m) if m == n))
            .map(move |(ii, i)| ((bi as u32, ii as u32), i.args[0]))
    });
    let (at, stored) = stores.next()?;
    (stores.next().is_none() && at < (block.0, index)).then_some(stored)
}

/// Whether every field of the state machine `fields` that `kickoff` sets
/// is its state, builder or `this`, one of `arguments` or of `structs` (copied
/// member by member), and no other field's address is taken (which could
/// set it).
fn kickoff_sets_only(
    kickoff: &fathom_cil::ir::Function,
    field_row: &dyn Fn(Token) -> Option<u32>,
    fields: &[crate::iterators::Field],
    arguments: &HashMap<u32, u16>,
    structs: &HashMap<u32, u16>,
) -> bool {
    use fathom_cil::ir::Op;
    kickoff.blocks.iter().flat_map(|b| &b.insts).all(|inst| {
        let token = match inst.op {
            Op::StFld(t) | Op::LdFldA(t) => t,
            _ => return true,
        };
        let Some(rid) = field_row(token) else {
            return true;
        };
        let Some(field) = fields.iter().find(|f| f.rid == rid) else {
            return true;
        };
        matches!(
            field.name.as_str(),
            "<>1__state" | "<>t__builder" | "<>4__this" | "<>2__current" | "<>l__initialThreadId"
        ) || (matches!(inst.op, Op::StFld(_)) && arguments.contains_key(&rid))
            || (matches!(inst.op, Op::LdFldA(_)) && structs.contains_key(&rid))
    })
}

/// The few IL instructions [`ModuleWriter`]'s proven-body checks read.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Simple {
    LdArg(u16),
    LdcI4(i32),
    NewObj(Token),
    LdFldA(Token),
    Call(Token),
    CgtUn,
    Ret,
}

/// `code` as [`Simple`] instructions, short and long forms alike; `None`
/// at any other instruction.
fn simple_il(code: &[u8]) -> Option<Vec<Simple>> {
    let mut out = Vec::new();
    let mut at = 0;
    let u16_at = |k: usize| Some(u16::from_le_bytes(code.get(k..k + 2)?.try_into().ok()?));
    let u32_at = |k: usize| Some(u32::from_le_bytes(code.get(k..k + 4)?.try_into().ok()?));
    while at < code.len() {
        let (inst, len) = match code[at] {
            op @ 0x02..=0x05 => (Simple::LdArg(u16::from(op - 0x02)), 1),
            0x0e => (Simple::LdArg(u16::from(*code.get(at + 1)?)), 2),
            op @ 0x15..=0x1e => (Simple::LdcI4(i32::from(op) - 0x16), 1),
            0x1f => (Simple::LdcI4(i32::from(*code.get(at + 1)? as i8)), 2),
            0x20 => (Simple::LdcI4(u32_at(at + 1)? as i32), 5),
            0x28 => (Simple::Call(Token(u32_at(at + 1)?)), 5),
            0x73 => (Simple::NewObj(Token(u32_at(at + 1)?)), 5),
            0x7c => (Simple::LdFldA(Token(u32_at(at + 1)?)), 5),
            0x2a => (Simple::Ret, 1),
            0xfe => match *code.get(at + 1)? {
                0x03 => (Simple::CgtUn, 2),
                0x09 => (Simple::LdArg(u16_at(at + 2)?), 4),
                _ => return None,
            },
            _ => return None,
        };
        out.push(inst);
        at += len;
    }
    Some(out)
}

#[cfg(test)]
mod simple_il_tests {
    use super::*;

    #[test]
    fn field_like_event_accessors() {
        let add = "bool flag = default;
global::System.Action changed__field = this.Changed__field;
do
{
    global::System.Delegate delegateValue = global::System.Delegate.Combine((global::System.Delegate)(changed__field), (global::System.Delegate)(value));
    if ((object)(delegateValue) != null)
    {
        _ = (global::System.Action)(delegateValue);
    }
    ref global::System.Action action = ref this.Changed__field;
    global::System.Action action2 = global::System.Threading.Interlocked.CompareExchange<global::System.Action>(ref action, (global::System.Action)(delegateValue), changed__field);
    flag = (object)(action2) == (object)(changed__field);
    changed__field = action2;
}
while (!(flag));";
        assert!(field_like_accessor(
            add,
            "Changed__field",
            "global::Ns.C",
            "Combine"
        ));
        assert!(!field_like_accessor(
            add,
            "Changed__field",
            "global::Ns.C",
            "Remove"
        ));
        let reversed = add.replace(
            "(global::System.Delegate)(changed__field), (global::System.Delegate)(value)",
            "(global::System.Delegate)(value), (global::System.Delegate)(changed__field)",
        );
        assert!(!field_like_accessor(
            &reversed,
            "Changed__field",
            "global::Ns.C",
            "Combine"
        ));
        let extra = add.replace(
            "bool flag = default;",
            "bool flag = default;\nthis.Other = 1;",
        );
        assert!(!field_like_accessor(
            &extra,
            "Changed__field",
            "global::Ns.C",
            "Combine"
        ));
        let call = add.replace(
            "bool flag = default;",
            "bool flag = default;\nglobal::Ns.Log.Write(1);",
        );
        assert!(!field_like_accessor(
            &call,
            "Changed__field",
            "global::Ns.C",
            "Combine"
        ));
    }

    #[test]
    fn short_and_long_forms_decode_alike() {
        // ldarg 0; newobj 0x0600023c; ret
        let long = [0xfe, 0x09, 0x00, 0x00, 0x73, 0x3c, 0x02, 0x00, 0x06, 0x2a];
        // ldarg.0; newobj 0x0600023c; ret
        let short = [0x02, 0x73, 0x3c, 0x02, 0x00, 0x06, 0x2a];
        let want = vec![
            Simple::LdArg(0),
            Simple::NewObj(Token(0x0600_023c)),
            Simple::Ret,
        ];
        assert_eq!(simple_il(&long), Some(want.clone()));
        assert_eq!(simple_il(&short), Some(want));
        // ldc.i4.0 / ldc.i4.s 0 / ldc.i4 0; cgt.un
        for zero in [&[0x16][..], &[0x1f, 0x00], &[0x20, 0, 0, 0, 0]] {
            let mut code = zero.to_vec();
            code.extend([0xfe, 0x03]);
            assert_eq!(
                simple_il(&code),
                Some(vec![Simple::LdcI4(0), Simple::CgtUn])
            );
        }
        // Anything else (here `nop`) is not read.
        assert_eq!(simple_il(&[0x00]), None);
    }

    #[test]
    fn auto_property_collapse_respects_cross_type_backing_uses() {
        use fathom_cil::write::{Body, Builder};

        let mut b = Builder::new();
        let mod_name = b.string("Test.dll");
        let guid = b.guid([1; 16]);
        b.add(TableId::Module, &[0, mod_name, guid, 0, 0]);
        let asm_name = b.string("Test");
        let empty = b.string("");
        b.add(
            TableId::Assembly,
            &[0x8004, 1, 0, 0, 0, 0, 0, asm_name, empty],
        );
        let corlib = b.string("mscorlib");
        let asm_ref = b.add(TableId::AssemblyRef, &[4, 0, 0, 0, 0, 0, corlib, empty, 0]);
        let sys_ns = b.string("System");
        let obj_name = b.string("Object");
        let obj_ref = b.add(TableId::TypeRef, &[asm_ref.0, obj_name, sys_ns]);
        let cg_ns = b.string("System.Runtime.CompilerServices");
        let cg_name = b.string("CompilerGeneratedAttribute");
        let cg_ref = b.add(TableId::TypeRef, &[asm_ref.0, cg_name, cg_ns]);
        let void_sig = b.blob(&[0x20, 0x00, 0x01]); // instance void()
        let cg_ctor_name = b.string(".ctor");
        let cg_ctor = b.add(TableId::MemberRef, &[cg_ref.0, cg_ctor_name, void_sig]);
        let empty_attr = b.blob(&[0x01, 0x00, 0x00, 0x00]);

        let module_name = b.string("<Module>");
        b.add(TableId::TypeDef, &[0, module_name, empty, 0, 1, 1]);

        let i4_field = b.blob(&[0x06, 0x08]); // FIELD I4
        let get_i4_sig = b.blob(&[0x20, 0x00, 0x08]); // instance int()
        let set_i4_sig = b.blob(&[0x20, 0x01, 0x01, 0x08]); // instance void(int)
        let prop_i4_sig = b.blob(&[0x28, 0x00, 0x08]); // HASTHIS PROPERTY int()

        // Type A: get-only auto-property `ReadOnly` (field 1), address-taken `Addr` (field 2),
        // and clean `Clean` (field 3).
        let ns = b.string("Demo");
        let a_name = b.string("A");
        let type_a = b.add(
            TableId::TypeDef,
            &[0x0010_0001, a_name, ns, obj_ref.0, 1, 1],
        );
        let f_ro_name = b.string("<ReadOnly>k__BackingField");
        let f_ro = b.add(TableId::Field, &[0x0003, f_ro_name, i4_field]); // internal
        let f_addr_name = b.string("<Addr>k__BackingField");
        let f_addr = b.add(TableId::Field, &[0x0003, f_addr_name, i4_field]);
        let f_clean_name = b.string("<Clean>k__BackingField");
        let f_clean = b.add(TableId::Field, &[0x0001, f_clean_name, i4_field]);

        let getter_body = |field: Token| -> Body {
            let mut code = vec![0x02, 0x7b]; // ldarg.0; ldfld
            code.extend_from_slice(&field.0.to_le_bytes());
            code.push(0x2a); // ret
            Body {
                code,
                max_stack: 2,
                locals: 0,
                init_locals: false,
                clauses: Vec::new(),
            }
        };
        let setter_body = |field: Token| -> Body {
            let mut code = vec![0x02, 0x03, 0x7d]; // ldarg.0; ldarg.1; stfld
            code.extend_from_slice(&field.0.to_le_bytes());
            code.push(0x2a); // ret
            Body {
                code,
                max_stack: 2,
                locals: 0,
                init_locals: false,
                clauses: Vec::new(),
            }
        };

        let rva_get_ro = b.body(&getter_body(f_ro));
        let m_get_ro_name = b.string("get_ReadOnly");
        let m_get_ro = b.add(
            TableId::MethodDef,
            &[rva_get_ro, 0, 0x0806, m_get_ro_name, get_i4_sig, 1],
        );
        let rva_get_addr = b.body(&getter_body(f_addr));
        let m_get_addr_name = b.string("get_Addr");
        let m_get_addr = b.add(
            TableId::MethodDef,
            &[rva_get_addr, 0, 0x0806, m_get_addr_name, get_i4_sig, 1],
        );
        let rva_set_addr = b.body(&setter_body(f_addr));
        let m_set_addr_name = b.string("set_Addr");
        let m_set_addr = b.add(
            TableId::MethodDef,
            &[rva_set_addr, 0, 0x0806, m_set_addr_name, set_i4_sig, 1],
        );
        let rva_get_clean = b.body(&getter_body(f_clean));
        let m_get_clean_name = b.string("get_Clean");
        let m_get_clean = b.add(
            TableId::MethodDef,
            &[rva_get_clean, 0, 0x0806, m_get_clean_name, get_i4_sig, 1],
        );
        let rva_set_clean = b.body(&setter_body(f_clean));
        let m_set_clean_name = b.string("set_Clean");
        let m_set_clean = b.add(
            TableId::MethodDef,
            &[rva_set_clean, 0, 0x0806, m_set_clean_name, set_i4_sig, 1],
        );
        for m in [m_get_ro, m_get_addr, m_set_addr, m_get_clean, m_set_clean] {
            b.add(TableId::CustomAttribute, &[m.0, cg_ctor.0, empty_attr]);
        }

        b.add(TableId::PropertyMap, &[type_a.rid(), 1]);
        let p_ro_name = b.string("ReadOnly");
        let p_ro = b.add(TableId::Property, &[0, p_ro_name, prop_i4_sig]);
        b.add(TableId::MethodSemantics, &[0x2, m_get_ro.rid(), p_ro.0]);
        let p_addr_name = b.string("Addr");
        let p_addr = b.add(TableId::Property, &[0, p_addr_name, prop_i4_sig]);
        b.add(TableId::MethodSemantics, &[0x2, m_get_addr.rid(), p_addr.0]);
        b.add(TableId::MethodSemantics, &[0x1, m_set_addr.rid(), p_addr.0]);
        let p_clean_name = b.string("Clean");
        let p_clean = b.add(TableId::Property, &[0, p_clean_name, prop_i4_sig]);
        b.add(
            TableId::MethodSemantics,
            &[0x2, m_get_clean.rid(), p_clean.0],
        );
        b.add(
            TableId::MethodSemantics,
            &[0x1, m_set_clean.rid(), p_clean.0],
        );

        // Type B: writes A.<ReadOnly>k__BackingField and takes address of A.<Addr>k__BackingField.
        let b_name = b.string("B");
        b.add(
            TableId::TypeDef,
            &[0x0010_0001, b_name, ns, obj_ref.0, 4, 6],
        );
        let mut use_code = vec![
            0x02, // ldarg.0 (A)
            0x17, // ldc.i4.1
            0x7d, // stfld A.<ReadOnly>k__BackingField
        ];
        use_code.extend_from_slice(&f_ro.0.to_le_bytes());
        use_code.extend_from_slice(&[
            0x02, // ldarg.0 (A)
            0x7c, // ldflda A.<Addr>k__BackingField
        ]);
        use_code.extend_from_slice(&f_addr.0.to_le_bytes());
        use_code.extend_from_slice(&[0x26, 0x2a]); // pop; ret
        let rva_use = b.body(&Body {
            code: use_code,
            max_stack: 3,
            locals: 0,
            init_locals: false,
            clauses: Vec::new(),
        });
        let mut sig_use = vec![0x00, 0x01, 0x01, 0x12]; // static void(class A)
        fathom_cil::write::compressed_u32(type_a.rid() << 2, &mut sig_use);
        let sig_use_blob = b.blob(&sig_use);
        let m_use_name = b.string("Use");
        b.add(
            TableId::MethodDef,
            &[rva_use, 0, 0x0016, m_use_name, sig_use_blob, 1],
        );

        let bytes = b.finish(Token(0));
        let files = vec![fathom_cil::LoadedFile {
            path: std::path::PathBuf::from("Test.dll"),
            bytes,
        }];
        let universe = Universe::new(&files);
        let (code, _) = ModuleWriter::new(&universe, ModuleId(0)).write();
        assert!(
            code.contains("___ReadOnly_k__BackingField"),
            "external write to get-only auto-property must keep backing field:\n{code}"
        );
        assert!(
            code.contains("___Addr_k__BackingField"),
            "external address-take of auto-property must keep backing field:\n{code}"
        );
        assert!(
            code.contains("public int Clean { get; set; }"),
            "clean auto-property should still collapse:\n{code}"
        );
    }

    #[test]
    fn auto_property_collapse_does_not_rewrite_other_type_same_name_backing_field() {
        use fathom_cil::write::{Body, Builder};

        let mut b = Builder::new();
        let mod_name = b.string("Test.dll");
        let guid = b.guid([3; 16]);
        b.add(TableId::Module, &[0, mod_name, guid, 0, 0]);
        let asm_name = b.string("Test");
        let empty = b.string("");
        b.add(
            TableId::Assembly,
            &[0x8004, 1, 0, 0, 0, 0, 0, asm_name, empty],
        );
        let corlib = b.string("mscorlib");
        let asm_ref = b.add(TableId::AssemblyRef, &[4, 0, 0, 0, 0, 0, corlib, empty, 0]);
        let sys_ns = b.string("System");
        let obj_name = b.string("Object");
        let obj_ref = b.add(TableId::TypeRef, &[asm_ref.0, obj_name, sys_ns]);
        let cg_ns = b.string("System.Runtime.CompilerServices");
        let cg_name = b.string("CompilerGeneratedAttribute");
        let cg_ref = b.add(TableId::TypeRef, &[asm_ref.0, cg_name, cg_ns]);
        let void_sig = b.blob(&[0x20, 0x00, 0x01]);
        let cg_ctor_name = b.string(".ctor");
        let cg_ctor = b.add(TableId::MemberRef, &[cg_ref.0, cg_ctor_name, void_sig]);
        let empty_attr = b.blob(&[0x01, 0x00, 0x00, 0x00]);

        let module_name = b.string("<Module>");
        b.add(TableId::TypeDef, &[0, module_name, empty, 0, 1, 1]);

        let i4_field = b.blob(&[0x06, 0x08]);
        let get_i4_sig = b.blob(&[0x20, 0x00, 0x08]);
        let set_i4_sig = b.blob(&[0x20, 0x01, 0x01, 0x08]);
        let prop_i4_sig = b.blob(&[0x28, 0x00, 0x08]);
        let ns = b.string("Demo");
        let backing_name = b.string("<Mastery>k__BackingField");
        let get_name = b.string("get_Mastery");
        let set_name = b.string("set_Mastery");
        let prop_name = b.string("Mastery");

        let getter_body = |field: Token| -> Body {
            let mut code = vec![0x02, 0x7b]; // ldarg.0; ldfld
            code.extend_from_slice(&field.0.to_le_bytes());
            code.push(0x2a);
            Body {
                code,
                max_stack: 2,
                locals: 0,
                init_locals: false,
                clauses: Vec::new(),
            }
        };
        let setter_body = |field: Token| -> Body {
            let mut code = vec![0x02, 0x03, 0x7d]; // ldarg.0; ldarg.1; stfld
            code.extend_from_slice(&field.0.to_le_bytes());
            code.push(0x2a);
            Body {
                code,
                max_stack: 2,
                locals: 0,
                init_locals: false,
                clauses: Vec::new(),
            }
        };

        // Holder: get-only auto-property Mastery (field 1, method 1).
        let holder_name = b.string("Holder");
        let type_holder = b.add(
            TableId::TypeDef,
            &[0x0010_0001, holder_name, ns, obj_ref.0, 1, 1],
        );
        let f_holder = b.add(TableId::Field, &[0x0003, backing_name, i4_field]); // internal
        let rva_h_get = b.body(&getter_body(f_holder));
        let m_h_get = b.add(
            TableId::MethodDef,
            &[rva_h_get, 0, 0x0806, get_name, get_i4_sig, 1],
        );
        b.add(
            TableId::CustomAttribute,
            &[m_h_get.0, cg_ctor.0, empty_attr],
        );
        b.add(TableId::PropertyMap, &[type_holder.rid(), 1]);
        let p_holder = b.add(TableId::Property, &[0, prop_name, prop_i4_sig]);
        b.add(TableId::MethodSemantics, &[0x2, m_h_get.rid(), p_holder.0]);

        let mut sig_write_holder = vec![0x20, 0x01, 0x01, 0x12]; // instance void(class Holder)
        fathom_cil::write::compressed_u32(type_holder.rid() << 2, &mut sig_write_holder);
        let sig_write_holder_blob = b.blob(&sig_write_holder);

        // ConsumerOnlyOther: has its own Mastery { get; private set; } (field 2, methods 2..=4),
        // and a method WriteOther(Holder h) that ONLY writes h.<Mastery>k__BackingField = 1.
        let c1_name = b.string("ConsumerOnlyOther");
        let type_c1 = b.add(
            TableId::TypeDef,
            &[0x0010_0001, c1_name, ns, obj_ref.0, 2, 2],
        );
        let f_c1 = b.add(TableId::Field, &[0x0001, backing_name, i4_field]);
        let rva_c1_get = b.body(&getter_body(f_c1));
        let m_c1_get = b.add(
            TableId::MethodDef,
            &[rva_c1_get, 0, 0x0806, get_name, get_i4_sig, 1],
        );
        let rva_c1_set = b.body(&setter_body(f_c1));
        let m_c1_set = b.add(
            TableId::MethodDef,
            &[rva_c1_set, 0, 0x0801, set_name, set_i4_sig, 1],
        );
        let mut c1_code = vec![0x03, 0x17, 0x7d]; // ldarg.1 (Holder); ldc.i4.1; stfld Holder.<Mastery>k__BackingField
        c1_code.extend_from_slice(&f_holder.0.to_le_bytes());
        c1_code.push(0x2a);
        let rva_c1_use = b.body(&Body {
            code: c1_code,
            max_stack: 3,
            locals: 0,
            init_locals: false,
            clauses: Vec::new(),
        });
        let m_write_other_name = b.string("WriteOther");
        b.add(
            TableId::MethodDef,
            &[
                rva_c1_use,
                0,
                0x0006,
                m_write_other_name,
                sig_write_holder_blob,
                1,
            ],
        );
        for m in [m_c1_get, m_c1_set] {
            b.add(TableId::CustomAttribute, &[m.0, cg_ctor.0, empty_attr]);
        }
        b.add(TableId::PropertyMap, &[type_c1.rid(), 2]);
        let p_c1 = b.add(TableId::Property, &[0, prop_name, prop_i4_sig]);
        b.add(TableId::MethodSemantics, &[0x2, m_c1_get.rid(), p_c1.0]);
        b.add(TableId::MethodSemantics, &[0x1, m_c1_set.rid(), p_c1.0]);

        // ConsumerBoth: has its own Mastery { get; private set; } (field 3, methods 5..=7),
        // and a method CopyOwnToHolder(Holder h) that reads this.<Mastery>k__BackingField
        // AND writes h.<Mastery>k__BackingField in the SAME method.
        let c2_name = b.string("ConsumerBoth");
        let type_c2 = b.add(
            TableId::TypeDef,
            &[0x0010_0001, c2_name, ns, obj_ref.0, 3, 5],
        );
        let f_c2 = b.add(TableId::Field, &[0x0001, backing_name, i4_field]);
        let rva_c2_get = b.body(&getter_body(f_c2));
        let m_c2_get = b.add(
            TableId::MethodDef,
            &[rva_c2_get, 0, 0x0806, get_name, get_i4_sig, 1],
        );
        let rva_c2_set = b.body(&setter_body(f_c2));
        let m_c2_set = b.add(
            TableId::MethodDef,
            &[rva_c2_set, 0, 0x0801, set_name, set_i4_sig, 1],
        );
        let mut c2_code = vec![0x03, 0x02, 0x7b]; // ldarg.1 (Holder); ldarg.0 (this); ldfld ConsumerBoth.<Mastery>k__BackingField
        c2_code.extend_from_slice(&f_c2.0.to_le_bytes());
        c2_code.push(0x7d); // stfld Holder.<Mastery>k__BackingField
        c2_code.extend_from_slice(&f_holder.0.to_le_bytes());
        c2_code.push(0x2a);
        let rva_c2_use = b.body(&Body {
            code: c2_code,
            max_stack: 3,
            locals: 0,
            init_locals: false,
            clauses: Vec::new(),
        });
        let m_copy_name = b.string("CopyOwnToHolder");
        b.add(
            TableId::MethodDef,
            &[rva_c2_use, 0, 0x0006, m_copy_name, sig_write_holder_blob, 1],
        );
        for m in [m_c2_get, m_c2_set] {
            b.add(TableId::CustomAttribute, &[m.0, cg_ctor.0, empty_attr]);
        }
        b.add(TableId::PropertyMap, &[type_c2.rid(), 3]);
        let p_c2 = b.add(TableId::Property, &[0, prop_name, prop_i4_sig]);
        b.add(TableId::MethodSemantics, &[0x2, m_c2_get.rid(), p_c2.0]);
        b.add(TableId::MethodSemantics, &[0x1, m_c2_set.rid(), p_c2.0]);

        let bytes = b.finish(Token(0));
        let files = vec![fathom_cil::LoadedFile {
            path: std::path::PathBuf::from("Test.dll"),
            bytes,
        }];
        let universe = Universe::new(&files);
        let (code, _) = ModuleWriter::new(&universe, ModuleId(0)).write();
        assert!(
            !code.contains(".Mastery ="),
            "must never rewrite Holder's get-only backing field write to .Mastery =:\n{code}"
        );
        assert!(
            code.contains("public int Mastery { get; private set; }"),
            "ConsumerOnlyOther.Mastery should still collapse when its own methods don't mix receivers:\n{code}"
        );
        assert!(
            code.contains(".___Mastery_k__BackingField = 1;"),
            "ConsumerOnlyOther.WriteOther must preserve Holder's backing field write:\n{code}"
        );
        assert!(
            code.contains(".___Mastery_k__BackingField = ___Mastery_k__BackingField;")
                || code.contains(".___Mastery_k__BackingField = this.___Mastery_k__BackingField;"),
            "ConsumerBoth.CopyOwnToHolder must preserve Holder's backing field write:\n{code}"
        );
    }

    #[test]
    fn fallback_initializer_handles_nested_private_and_overloaded_base_ctors() {
        use fathom_cil::write::Builder;

        let mut b = Builder::new();
        let mod_name = b.string("Test.dll");
        let guid = b.guid([2; 16]);
        b.add(TableId::Module, &[0, mod_name, guid, 0, 0]);
        let asm_name = b.string("Test");
        let empty = b.string("");
        b.add(
            TableId::Assembly,
            &[0x8004, 1, 0, 0, 0, 0, 0, asm_name, empty],
        );
        let corlib = b.string("mscorlib");
        let asm_ref = b.add(TableId::AssemblyRef, &[4, 0, 0, 0, 0, 0, corlib, empty, 0]);
        let sys_ns = b.string("System");
        let obj_name = b.string("Object");
        let obj_ref = b.add(TableId::TypeRef, &[asm_ref.0, obj_name, sys_ns]);
        let module_name = b.string("<Module>");
        b.add(TableId::TypeDef, &[0, module_name, empty, 0, 1, 1]);

        let ns = b.string("Demo");
        let ctor_name = b.string(".ctor");
        let sig_str = b.blob(&[0x20, 0x01, 0x01, 0x0e]); // instance void(string)
        let sig_int_str = b.blob(&[0x20, 0x02, 0x01, 0x08, 0x0e]); // instance void(int, string)

        // Base with 2 ctors of different arities: (string) and (int, string).
        let base_name = b.string("Base");
        let base_td = b.add(
            TableId::TypeDef,
            &[0x0010_0001, base_name, ns, obj_ref.0, 1, 1],
        );
        b.add(TableId::MethodDef, &[0, 0, 0x1886, ctor_name, sig_str, 1]);
        b.add(
            TableId::MethodDef,
            &[0, 0, 0x1886, ctor_name, sig_int_str, 1],
        );

        // Derived extends Base, with an unlifted ctor.
        let der_name = b.string("Derived");
        b.add(
            TableId::TypeDef,
            &[0x0010_0001, der_name, ns, base_td.0, 1, 3],
        );
        let der_ctor = b.add(TableId::MethodDef, &[0, 0, 0x1886, ctor_name, sig_str, 1]);

        // Outer with a single private ctor(int, string), and nested Inner : Outer.
        let outer_name = b.string("Outer");
        let outer_td = b.add(
            TableId::TypeDef,
            &[0x0010_0001, outer_name, ns, obj_ref.0, 1, 4],
        );
        b.add(
            TableId::MethodDef,
            &[0, 0, 0x1881, ctor_name, sig_int_str, 1],
        );
        let inner_name = b.string("Inner");
        let inner_td = b.add(
            TableId::TypeDef,
            &[0x0010_0002, inner_name, empty, outer_td.0, 1, 5],
        );
        let inner_ctor = b.add(TableId::MethodDef, &[0, 0, 0x1886, ctor_name, sig_str, 1]);
        b.add(TableId::NestedClass, &[inner_td.rid(), outer_td.rid()]);

        let bytes = b.finish(Token(0));
        let files = vec![fathom_cil::LoadedFile {
            path: std::path::PathBuf::from("Test.dll"),
            bytes,
        }];
        let universe = Universe::new(&files);
        let writer = ModuleWriter::new(&universe, ModuleId(0));
        assert_eq!(
            writer.fallback_initializer(der_ctor.rid()).as_deref(),
            Some("base(default(string))")
        );
        assert_eq!(
            writer.fallback_initializer(inner_ctor.rid()).as_deref(),
            Some("base(default, default)")
        );
    }

    #[test]
    fn reference_against_integer_zero_is_against_null() {
        use fathom_cil::write::{Body, Builder};

        let mut b = Builder::new();
        let mod_name = b.string("Test.dll");
        let guid = b.guid([4; 16]);
        b.add(TableId::Module, &[0, mod_name, guid, 0, 0]);
        let asm_name = b.string("Test");
        let empty = b.string("");
        b.add(
            TableId::Assembly,
            &[0x8004, 1, 0, 0, 0, 0, 0, asm_name, empty],
        );
        let corlib = b.string("mscorlib");
        let asm_ref = b.add(TableId::AssemblyRef, &[4, 0, 0, 0, 0, 0, corlib, empty, 0]);
        let sys_ns = b.string("System");
        let obj_name = b.string("Object");
        let obj_ref = b.add(TableId::TypeRef, &[asm_ref.0, obj_name, sys_ns]);
        let module_name = b.string("<Module>");
        b.add(TableId::TypeDef, &[0, module_name, empty, 0, 1, 1]);
        let ns = b.string("Demo");
        let name = b.string("C");
        b.add(TableId::TypeDef, &[0x0010_0001, name, ns, obj_ref.0, 1, 1]);
        let rva = b.body(&Body {
            // ldarg.0; ldc.i8 0; ceq; ret
            code: vec![0x02, 0x21, 0, 0, 0, 0, 0, 0, 0, 0, 0xfe, 0x01, 0x2a],
            max_stack: 2,
            locals: 0,
            init_locals: false,
            clauses: Vec::new(),
        });
        let sig = b.blob(&[0x00, 0x01, 0x02, 0x0e]); // static bool(string)
        let last = b.string("IsLast");
        b.add(TableId::MethodDef, &[rva, 0, 0x0016, last, sig, 1]);

        let bytes = b.finish(Token(0));
        let files = vec![fathom_cil::LoadedFile {
            path: std::path::PathBuf::from("Test.dll"),
            bytes,
        }];
        let universe = Universe::new(&files);
        let (code, _) = ModuleWriter::new(&universe, ModuleId(0)).write();
        assert!(code.contains("== null"), "{code}");
        assert!(!code.contains("0L"), "{code}");
    }

    #[test]
    fn enum_members_skips_obsolete_error_members() {
        use fathom_cil::write::Builder;

        let mut b = Builder::new();
        let mod_name = b.string("Test.dll");
        let guid = b.guid([3; 16]);
        b.add(TableId::Module, &[0, mod_name, guid, 0, 0]);
        let asm_name = b.string("Test");
        let empty = b.string("");
        b.add(
            TableId::Assembly,
            &[0x8004, 1, 0, 0, 0, 0, 0, asm_name, empty],
        );
        let corlib = b.string("mscorlib");
        let asm_ref = b.add(TableId::AssemblyRef, &[4, 0, 0, 0, 0, 0, corlib, empty, 0]);
        let sys_ns = b.string("System");
        let enum_name = b.string("Enum");
        let enum_ref = b.add(TableId::TypeRef, &[asm_ref.0, enum_name, sys_ns]);
        let obs_name = b.string("ObsoleteAttribute");
        let obs_ref = b.add(TableId::TypeRef, &[asm_ref.0, obs_name, sys_ns]);
        let ctor_name = b.string(".ctor");
        let obs_sig = b.blob(&[0x20, 0x02, 0x01, 0x0e, 0x02]); // instance void(string, bool)
        let obs_ctor = b.add(TableId::MemberRef, &[obs_ref.0, ctor_name, obs_sig]);
        let module_name = b.string("<Module>");
        b.add(TableId::TypeDef, &[0, module_name, empty, 0, 1, 1]);

        let ns = b.string("Demo");
        let my_enum_name = b.string("Plat");
        let my_enum = b.add(
            TableId::TypeDef,
            &[0x0010_0101, my_enum_name, ns, enum_ref.0, 1, 1],
        );
        let i4_field = b.blob(&[0x06, 0x08]);
        let val_name = b.string("value__");
        b.add(TableId::Field, &[0x0606, val_name, i4_field]);
        let old_name = b.string("Old");
        let old_f = b.add(TableId::Field, &[0x8056, old_name, i4_field]);
        let warn_name = b.string("Warn");
        let warn_f = b.add(TableId::Field, &[0x8056, warn_name, i4_field]);
        let ok_name = b.string("Ok");
        let ok_f = b.add(TableId::Field, &[0x8056, ok_name, i4_field]);

        let c1 = b.blob(&1i32.to_le_bytes());
        let c2 = b.blob(&2i32.to_le_bytes());
        let c3 = b.blob(&3i32.to_le_bytes());
        b.add(TableId::Constant, &[0x08, old_f.0, c1]);
        b.add(TableId::Constant, &[0x08, warn_f.0, c2]);
        b.add(TableId::Constant, &[0x08, ok_f.0, c3]);

        // [Obsolete("no", true)] on Old; [Obsolete("warn", false)] on Warn.
        let err_blob = b.blob(&[0x01, 0x00, 0x02, b'n', b'o', 0x01, 0x00, 0x00]);
        let warn_blob = b.blob(&[0x01, 0x00, 0x04, b'w', b'a', b'r', b'n', 0x00, 0x00, 0x00]);
        b.add(TableId::CustomAttribute, &[old_f.0, obs_ctor.0, err_blob]);
        b.add(TableId::CustomAttribute, &[warn_f.0, obs_ctor.0, warn_blob]);

        let bytes = b.finish(Token(0));
        let files = vec![fathom_cil::LoadedFile {
            path: std::path::PathBuf::from("Test.dll"),
            bytes,
        }];
        let universe = Universe::new(&files);
        let id = TypeDefId {
            module: ModuleId(0),
            rid: my_enum.rid(),
        };
        assert_eq!(enum_members(&universe, id, 1), None);
        assert_eq!(enum_members(&universe, id, 2), Some(vec!["Warn".into()]));
        assert_eq!(enum_members(&universe, id, 3), Some(vec!["Ok".into()]));
    }
}
