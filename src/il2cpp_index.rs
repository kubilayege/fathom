//! Method, type and field index of an IL2CPP build, read from `global-metadata.dat`
//! and the registration tables inside `libil2cpp.so`. No external dumper is involved.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::ops::Range;

use crate::il2cpp_image::Image;
use crate::il2cpp_meta::{self as meta, Constant, Metadata, NONE};
use crate::inspect::Result;

const MAX_METHOD_BYTES: u64 = 512 * 1024;
const MAX_NAME_DEPTH: usize = 12;

// IL2CPP_TYPE_* element kinds.
const T_VOID: u8 = 0x01;
const T_BOOLEAN: u8 = 0x02;
const T_CHAR: u8 = 0x03;
const T_I1: u8 = 0x04;
const T_U1: u8 = 0x05;
const T_I2: u8 = 0x06;
const T_U2: u8 = 0x07;
const T_I4: u8 = 0x08;
const T_U4: u8 = 0x09;
const T_I8: u8 = 0x0a;
const T_U8: u8 = 0x0b;
const T_R4: u8 = 0x0c;
const T_R8: u8 = 0x0d;
const T_STRING: u8 = 0x0e;
const T_PTR: u8 = 0x0f;
const T_VALUETYPE: u8 = 0x11;
const T_CLASS: u8 = 0x12;
const T_VAR: u8 = 0x13;
const T_ARRAY: u8 = 0x14;
const T_GENERICINST: u8 = 0x15;
const T_TYPEDBYREF: u8 = 0x16;
const T_I: u8 = 0x18;
const T_U: u8 = 0x19;
const T_FNPTR: u8 = 0x1b;
const T_OBJECT: u8 = 0x1c;
const T_SZARRAY: u8 = 0x1d;
const T_MVAR: u8 = 0x1e;

const PARAM_IN: u16 = 0x1;
const PARAM_OUT: u16 = 0x2;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Kind {
    Class,
    Struct,
    Enum,
    Interface,
}

impl MethodInfo {
    pub(crate) fn returns_void(&self) -> bool {
        self.return_kind == T_VOID && !self.return_by_ref
    }

    pub(crate) fn returns_single(&self) -> bool {
        self.return_kind == T_R4 && !self.return_by_ref
    }

    pub(crate) fn returns_value_type(&self) -> bool {
        self.return_kind == T_VALUETYPE && !self.return_by_ref
    }
}

impl Kind {
    pub(crate) fn label(self) -> &'static str {
        match self {
            Self::Class => "class",
            Self::Struct => "struct",
            Self::Enum => "enum",
            Self::Interface => "interface",
        }
    }
}

/// How a value occupies a register or an object slot.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Shape {
    /// An integer of this many bytes.
    Integer(u8),
    Single,
    Double,
    /// A managed reference or native pointer.
    Pointer,
    /// An enum, by type definition index.
    Enum(u32),
    /// A struct, generic parameter or anything else without a fixed scalar layout.
    Other,
}

pub(crate) struct Assembly {
    pub(crate) name: String,
    pub(crate) types: Range<usize>,
}

pub(crate) struct TypeInfo {
    pub(crate) full_name: String,
    pub(crate) name: String,
    pub(crate) namespace: String,
    pub(crate) assembly: usize,
    pub(crate) kind: Kind,
    /// The base class when it is a plain, non-generic type definition.
    pub(crate) parent: Option<u32>,
    pub(crate) generic: bool,
    pub(crate) nested: bool,
    pub(crate) fields: Vec<FieldInfo>,
    pub(crate) methods: Range<usize>,
    /// Enum members in declaration order.
    pub(crate) enum_values: Vec<(String, i64)>,
    pub(crate) enum_width: u8,
}

pub(crate) struct FieldInfo {
    pub(crate) name: String,
    pub(crate) type_name: String,
    pub(crate) is_static: bool,
    pub(crate) is_const: bool,
    pub(crate) offset: Option<u32>,
    pub(crate) shape: Shape,
}

pub(crate) struct Parameter {
    pub(crate) name: String,
    pub(crate) shape: Shape,
    /// The parameter's type definition when it is a plain class, struct, enum or interface.
    pub(crate) type_def: Option<u32>,
}

pub(crate) struct MethodInfo {
    pub(crate) owner: u32,
    pub(crate) name: String,
    pub(crate) signature: String,
    pub(crate) token: u32,
    pub(crate) is_static: bool,
    pub(crate) parameters: Vec<Parameter>,
    pub(crate) return_kind: u8,
    pub(crate) return_by_ref: bool,
    pub(crate) return_type_def: Option<u32>,
    /// The one native body of a non-generic method.
    pub(crate) address: Option<u64>,
    /// Native bodies of a generic method or of a method on a generic type.
    pub(crate) instances: Vec<Instance>,
    /// A return type that is a generic parameter: whether the method declares it,
    /// and its position in that parameter list.
    return_parameter: Option<(bool, u16)>,
}

/// One compiled instantiation of generic code.
pub(crate) struct Instance {
    pub(crate) address: u64,
    /// The type arguments it was compiled for.
    pub(crate) arguments: String,
    /// Other type argument lists that IL2CPP compiled to the exact same native body address.
    pub(crate) shared_arguments: Vec<String>,
    /// The struct it returns, when the declared return type is a type argument.
    pub(crate) return_type_def: Option<u32>,
}

pub(crate) struct Index {
    /// The `global-metadata.dat` version it was built from.
    pub(crate) metadata_version: u32,
    pointer_size: u64,
    pub(crate) assemblies: Vec<Assembly>,
    pub(crate) types: Vec<TypeInfo>,
    pub(crate) methods: Vec<MethodInfo>,
    /// Every native function start the registration tables name, in address order.
    starts: Vec<u64>,
    /// 32-bit ARM function starts whose original code pointer had Thumb bit 0 set.
    thumb_entries: HashSet<u64>,
    code_end: Option<u64>,
    by_full_name: HashMap<String, Vec<u32>>,
    /// Loaded segments as (address, file offset, size).
    segments: Vec<(u64, u64, u64)>,
    /// Whether the code is encrypted (an App Store copy), so no method has a body.
    pub(crate) encrypted: bool,
}

struct Signature {
    kind: u8,
    data: u64,
    attrs: u16,
    by_ref: bool,
}

struct Builder<'a> {
    image: &'a Image<'a>,
    metadata: &'a Metadata<'a>,
    types_table: u64,
    types_count: u64,
    is_v27_2_plus: bool,
    names: HashMap<(u64, bool, bool), String>,
}

impl<'a> Builder<'a> {
    fn type_pointer(&self, index: u32) -> Option<u64> {
        if u64::from(index) >= self.types_count {
            return None;
        }
        let p = self.image.pointer_size();
        self.image.pointer(self.types_table + p * u64::from(index))
    }

    fn signature(&self, pointer: u64) -> Option<Signature> {
        let p = self.image.pointer_size();
        let bits = self.image.u32_at(pointer.checked_add(p)?)?;
        let kind = (bits >> 16) as u8;
        let data = match kind {
            T_PTR | T_SZARRAY | T_ARRAY | T_GENERICINST | T_FNPTR => self.image.pointer(pointer)?,
            _ => self.image.word_at(pointer)?,
        };
        let by_ref = if self.is_v27_2_plus {
            bits >> 29 & 1 != 0
        } else {
            bits >> 30 & 1 != 0
        };
        Some(Signature {
            kind,
            data,
            attrs: bits as u16,
            by_ref,
        })
    }

    /// The generic type definition and argument list of a generic instance.
    fn generic_class(&self, class: u64) -> Option<(u32, Vec<u64>)> {
        let p = self.image.pointer_size();
        let def = if self.metadata.version() < 27 {
            self.image.u32_at(class)?
        } else {
            let definition = self.signature(self.image.pointer(class)?)?;
            if !matches!(definition.kind, T_CLASS | T_VALUETYPE) {
                return None;
            }
            u32::try_from(definition.data).ok()?
        };
        let arguments = self.generic_arguments(self.image.pointer(class + p)?)?;
        Some((def, arguments))
    }

    fn generic_arguments(&self, instance: u64) -> Option<Vec<u64>> {
        if instance == 0 {
            return Some(Vec::new());
        }
        let p = self.image.pointer_size();
        let count = u64::from(self.image.u32_at(instance)?);
        if count > 64 {
            return None;
        }
        let list = self.image.pointer(instance + p)?;
        (0..count)
            .map(|index| self.image.pointer(list + p * index))
            .collect()
    }

    /// Cpp2IL's spelling: C# keywords at the top level, CLR names inside arrays,
    /// pointers and type arguments, and the arity suffix kept on nested generics.
    fn type_name(&mut self, pointer: u64, top: bool, depth: usize) -> String {
        self.spelled(pointer, top, top, depth)
    }

    /// `keywords` spells primitives as C# keywords; `bare` drops a generic's arity suffix.
    fn spelled(&mut self, pointer: u64, keywords: bool, bare: bool, depth: usize) -> String {
        if let Some(name) = self.names.get(&(pointer, keywords, bare)) {
            return name.clone();
        }
        let name = self.build_type_name(pointer, keywords, bare, depth);
        self.names.insert((pointer, keywords, bare), name.clone());
        name
    }

    fn build_type_name(&mut self, pointer: u64, top: bool, bare: bool, depth: usize) -> String {
        let unknown = || "?".to_owned();
        if depth > MAX_NAME_DEPTH {
            return unknown();
        }
        let Some(signature) = self.signature(pointer) else {
            return unknown();
        };
        let primitive = |keyword: &str, clr: &str| if top { keyword } else { clr }.to_owned();
        match signature.kind {
            T_VOID => primitive("void", "Void"),
            T_BOOLEAN => primitive("bool", "Boolean"),
            T_CHAR => primitive("char", "Char"),
            T_I1 => primitive("sbyte", "SByte"),
            T_U1 => primitive("byte", "Byte"),
            T_I2 => primitive("short", "Int16"),
            T_U2 => primitive("ushort", "UInt16"),
            T_I4 => primitive("int", "Int32"),
            T_U4 => primitive("uint", "UInt32"),
            T_I8 => primitive("long", "Int64"),
            T_U8 => primitive("ulong", "UInt64"),
            T_R4 => primitive("float", "Single"),
            T_R8 => primitive("double", "Double"),
            T_STRING => primitive("string", "String"),
            T_OBJECT => primitive("object", "Object"),
            T_I => "IntPtr".to_owned(),
            T_U => "UIntPtr".to_owned(),
            T_TYPEDBYREF => "TypedReference".to_owned(),
            T_VALUETYPE | T_CLASS => {
                self.metadata
                    .type_row(signature.data as usize)
                    .map_or_else(unknown, |row| {
                        if top && row.namespace == "System" && row.name == "Decimal" {
                            "decimal".to_owned()
                        } else {
                            row.name.to_owned()
                        }
                    })
            }
            T_VAR | T_MVAR => self
                .metadata
                .generic_parameter_name(signature.data as u32)
                .map_or_else(unknown, str::to_owned),
            T_PTR => format!("{}*", self.spelled(signature.data, false, bare, depth + 1)),
            T_SZARRAY => format!("{}[]", self.spelled(signature.data, false, bare, depth + 1)),
            T_ARRAY => {
                let element = self.image.pointer(signature.data).unwrap_or(0);
                let rank = self
                    .image
                    .bytes(signature.data + self.image.pointer_size(), 1)
                    .map_or(1, |bytes| usize::from(bytes[0]).max(1));
                format!(
                    "{}[{}]",
                    self.spelled(element, false, bare, depth + 1),
                    ",".repeat(rank - 1)
                )
            }
            T_GENERICINST => {
                let Some((definition, arguments)) = self.generic_class(signature.data) else {
                    return unknown();
                };
                let base = self
                    .metadata
                    .type_row(definition as usize)
                    .map_or("?", |row| row.name);
                let base = if bare {
                    base.split('`').next().unwrap_or(base)
                } else {
                    base
                };
                let arguments: Vec<_> = arguments
                    .into_iter()
                    .map(|argument| self.spelled(argument, false, false, depth + 1))
                    .collect();
                format!("{base}<{}>", arguments.join(", "))
            }
            _ => unknown(),
        }
    }

    fn shape(&self, signature: &Signature) -> (Shape, Option<u32>) {
        match signature.kind {
            T_BOOLEAN | T_I1 | T_U1 => (Shape::Integer(1), None),
            T_CHAR | T_I2 | T_U2 => (Shape::Integer(2), None),
            T_I4 | T_U4 => (Shape::Integer(4), None),
            T_I8 | T_U8 => (Shape::Integer(8), None),
            T_R4 => (Shape::Single, None),
            T_R8 => (Shape::Double, None),
            T_STRING | T_OBJECT | T_I | T_U | T_PTR | T_SZARRAY | T_ARRAY | T_FNPTR => {
                (Shape::Pointer, None)
            }
            T_CLASS => (Shape::Pointer, u32::try_from(signature.data).ok()),
            T_VALUETYPE => {
                let definition = u32::try_from(signature.data).ok();
                let is_enum = definition
                    .and_then(|index| self.metadata.type_row(index as usize))
                    .is_some_and(|row| row.is_enum);
                match definition {
                    Some(index) if is_enum => (Shape::Enum(index), definition),
                    _ => (Shape::Other, definition),
                }
            }
            T_GENERICINST => {
                let reference = self
                    .generic_class(signature.data)
                    .and_then(|(definition, _)| self.metadata.type_row(definition as usize))
                    .is_some_and(|row| !row.is_value_type);
                (
                    if reference {
                        Shape::Pointer
                    } else {
                        Shape::Other
                    },
                    None,
                )
            }
            _ => (Shape::Other, None),
        }
    }

    fn constant_text(&self, type_index: u32, offset: u32) -> Option<String> {
        let kind = self
            .type_pointer(type_index)
            .and_then(|pointer| self.signature(pointer))
            .map_or(0, |signature| signature.kind);
        Some(match self.metadata.constant(kind, offset)? {
            Constant::Null => "null".to_owned(),
            Constant::Bool(value) => value.to_string(),
            Constant::Char(value) => format!("'{}'", escaped(&[value], '\'')),
            Constant::Integer(value) => value.to_string(),
            Constant::Unsigned(value) => value.to_string(),
            Constant::Single(value) => value.to_string(),
            Constant::Double(value) => value.to_string(),
            Constant::Text(value) => {
                let units: Vec<u16> = value.encode_utf16().collect();
                format!("\"{}\"", escaped(&units, '"'))
            }
        })
    }
}

/// UTF-16 text as it stands between `quote`s in C#: on one line, with
/// nothing in it a terminal or an editor would not show.
fn escaped(units: &[u16], quote: char) -> String {
    let mut text = String::new();
    for unit in char::decode_utf16(units.iter().copied()) {
        match unit {
            Ok('\0') => text.push_str("\\0"),
            Ok('\n') => text.push_str("\\n"),
            Ok('\r') => text.push_str("\\r"),
            Ok('\t') => text.push_str("\\t"),
            Ok(c) if c == quote || c == '\\' => text.extend(['\\', c]),
            Ok(c) if c.is_control() || matches!(c, '\u{2028}' | '\u{2029}') => {
                text.push_str(&format!("\\u{:04x}", c as u32));
            }
            Ok(c) => text.push(c),
            Err(lone) => text.push_str(&format!("\\u{:04x}", lone.unpaired_surrogate())),
        }
    }
    text
}

struct Registration {
    modules: HashMap<String, (u64, u64)>,
    method_pointers: Option<(u64, u64)>,
    generic_pointers: (u64, u64),
    types: (u64, u64),
    field_offsets: u64,
    generic_table: (u64, u64),
    generic_table_stride: u64,
    is_v27_2_plus: bool,
    method_specs: (u64, u64),
    generic_instances: (u64, u64),
}

fn is_code_ptr_table(image: &Image<'_>, ptr: u64, count: u64) -> bool {
    let p = image.pointer_size();
    if count >= (1 << 24) {
        return false;
    }
    if count == 0 {
        return ptr == 0 || (ptr >= 0x40 && ptr.is_multiple_of(p) && image.bytes(ptr, p).is_some());
    }
    if ptr == 0 || !ptr.is_multiple_of(p) {
        return false;
    }
    (0..count.min(8)).all(|i| {
        image
            .pointer(ptr + p * i)
            .is_some_and(|addr| addr == 0 || image.is_code(addr))
    }) && image
        .pointer(ptr + p * (count - 1))
        .is_some_and(|addr| addr == 0 || image.is_code(addr))
}

fn module_rgctx_plausible(image: &Image<'_>, module: u64, has_adjustor_thunks: bool) -> bool {
    let p = image.pointer_size();
    let base = if has_adjustor_thunks { 8 * p } else { 6 * p };
    let (Some(range_count), Some(ranges), Some(count), Some(entries)) = (
        image.word_at(module + base),
        image.pointer(module + base + p),
        image.word_at(module + base + 2 * p),
        image.pointer(module + base + 3 * p),
    ) else {
        return false;
    };
    if range_count >= (1 << 24) || count >= (1 << 24) {
        return false;
    }
    let ranges_ok = if range_count == 0 {
        ranges == 0 || (ranges >= 0x40 && image.bytes(ranges, 1).is_some())
    } else {
        ranges >= 0x40 && image.bytes(ranges, 12 * range_count).is_some()
    };
    let entries_ok = if count == 0 {
        entries == 0 || (entries >= 0x40 && image.bytes(entries, 1).is_some())
    } else {
        entries >= 0x40 && image.bytes(entries, 8 * count).is_some()
    };
    ranges_ok && entries_ok
}

fn find_registration(image: &Image<'_>, metadata: &Metadata<'_>) -> Result<Registration> {
    let p = image.pointer_size();
    let mut modules = HashMap::new();
    let mut module_addrs = Vec::new();
    let mut method_pointers = None;
    let mut code_modules_slot = None;
    let mut flat_generic_pointers = None;

    // An App Store copy encrypts the code and the image names the code registration is recognised
    // by. Without them no method has a body; the types are still all there.
    let encrypted = image.is_encrypted();
    if encrypted {
        // Nothing to find.
    } else if metadata.has_code_gen_modules() {
        let image_names: HashSet<&str> = (0..metadata.image_count())
            .filter_map(|index| Some(metadata.image(index)?.name))
            .collect();
        // Il2CppCodeRegistration ends with the module count and the module array.
        let mut code = None;
        for slot in image.words_equal(metadata.image_count() as u64) {
            let Some(array) = image.pointer(slot + p) else {
                continue;
            };
            let found_modules: Option<Vec<(String, (u64, u64), u64)>> = (0..metadata.image_count()
                as u64)
                .map(|index| {
                    let module = image.pointer(array + p * index)?;
                    let name = image.c_string(image.pointer(module)?)?;
                    if !image_names.contains(name) {
                        return None;
                    }
                    let count = image.word_at(module + p)?;
                    let pointers = image.pointer(module + 2 * p)?;
                    Some((name.to_owned(), (pointers, count), module))
                })
                .collect();
            let Some(found_modules) =
                found_modules.filter(|entries| entries.len() == image_names.len())
            else {
                continue;
            };
            let map: HashMap<String, (u64, u64)> = found_modules
                .iter()
                .map(|(n, ptrs, _)| (n.clone(), *ptrs))
                .collect();
            if map.len() != image_names.len() {
                continue;
            }
            let addrs: Vec<u64> = found_modules.iter().map(|(_, _, m)| *m).collect();
            if code.replace((map, addrs, slot)).is_some() {
                return Err("The library has more than one IL2CPP code registration".into());
            }
        }
        let (map, addrs, slot) =
            code.ok_or("Could not find the IL2CPP code registration for this metadata")?;
        modules = map;
        module_addrs = addrs;
        code_modules_slot = Some(slot);
    } else {
        // v24.0 / v24.1: flat methodPointers at +0/+p, genericMethodPointers at +4p/+5p.
        let max_method_idx = (0..metadata.method_count())
            .filter_map(|i| metadata.method(i))
            .filter(|m| m.method_index != NONE)
            .map(|m| m.method_index)
            .max();
        let expected_count = max_method_idx.map_or(0, |m| u64::from(m) + 1);
        let mut code = None;
        for slot in image.words_equal(expected_count) {
            let Some(ptrs) = image.pointer(slot + p) else {
                continue;
            };
            if !is_code_ptr_table(image, ptrs, expected_count) {
                continue;
            }
            let (Some(rev_count), Some(rev_ptrs)) =
                (image.word_at(slot + 2 * p), image.pointer(slot + 3 * p))
            else {
                continue;
            };
            if !is_code_ptr_table(image, rev_ptrs, rev_count) {
                continue;
            }
            let (Some(gen_count), Some(gen_ptrs)) =
                (image.word_at(slot + 4 * p), image.pointer(slot + 5 * p))
            else {
                continue;
            };
            if !is_code_ptr_table(image, gen_ptrs, gen_count) {
                continue;
            }
            let (Some(inv_count), Some(inv_ptrs)) =
                (image.word_at(slot + 6 * p), image.pointer(slot + 7 * p))
            else {
                continue;
            };
            if !is_code_ptr_table(image, inv_ptrs, inv_count) {
                continue;
            }
            if code
                .replace(((ptrs, expected_count), (gen_ptrs, gen_count)))
                .is_some()
            {
                return Err("The library has more than one IL2CPP code registration".into());
            }
        }
        let (m_ptrs, g_ptrs) =
            code.ok_or("Could not find the IL2CPP code registration for this metadata")?;
        method_pointers = Some(m_ptrs);
        flat_generic_pointers = Some(g_ptrs);
    }

    // Il2CppMetadataRegistration holds the type count twice in a row: once for the
    // field offset table and once for the type size table.
    let type_count = metadata.type_count() as u64;
    let mut registration = None;
    for slot in image.words_equal(type_count) {
        let (Some(base), Some(sizes_count)) =
            (slot.checked_sub(10 * p), image.word_at(slot + 2 * p))
        else {
            continue;
        };
        if sizes_count != type_count {
            continue;
        }
        let read = |field_words: u64| {
            Some((
                image.pointer(base + (field_words + 1) * p)?,
                image.word_at(base + field_words * p)?,
            ))
        };
        let (Some(generic_instances), Some(generic_table), Some(types), Some(method_specs)) =
            (read(2), read(4), read(6), read(8))
        else {
            continue;
        };
        let (Some(field_offsets), Some(type_sizes)) =
            (image.pointer(slot + p), image.pointer(slot + 3 * p))
        else {
            continue;
        };
        // The type table, field offset table, and type size table must be readable pointers.
        let valid_type_ptr = |at: u64| {
            image.pointer(at).is_some_and(|addr| {
                addr >= 0x40
                    && image
                        .u32_at(addr + p)
                        .is_some_and(|bits| ((bits >> 16) as u8) != 0)
            })
        };
        if types.1 == 0
            || types.1 >= (1 << 24)
            || types.0 < 0x40
            || !types.0.is_multiple_of(p)
            || !valid_type_ptr(types.0)
            || !valid_type_ptr(types.0 + p * (types.1 - 1))
            || field_offsets < 0x40
            || !field_offsets.is_multiple_of(p)
            || type_sizes < 0x40
            || !type_sizes.is_multiple_of(p)
            // What these two tables point at is encrypted along with the code.
            || (type_count > 0
                && !encrypted
                && (!image.pointer(field_offsets).is_some_and(|addr| {
                    addr == 0 || (addr >= 0x40 && image.u32_at(addr).is_some())
                }) || !image.pointer(type_sizes).is_some_and(|addr| {
                    addr == 0 || (addr >= 0x40 && image.bytes(addr, 16).is_some())
                })))
        {
            continue;
        }
        if registration
            .replace((
                generic_instances,
                generic_table,
                types,
                method_specs,
                field_offsets,
            ))
            .is_some()
        {
            return Err("The library has more than one IL2CPP metadata registration".into());
        }
    }
    let (generic_instances, generic_table, types, method_specs, field_offsets) =
        registration.ok_or("Could not find the IL2CPP metadata registration for this metadata")?;
    let validate_generic_table = |stride: u64, gen_count: u64| -> bool {
        for index in 0..generic_table.1 {
            let Some(spec) = image.u32_at(generic_table.0 + stride * index) else {
                return false;
            };
            let Some(pointer) = image.u32_at(generic_table.0 + stride * index + 4) else {
                return false;
            };
            if u64::from(spec) >= method_specs.1
                || (pointer != NONE && u64::from(pointer) >= gen_count)
            {
                return false;
            }
        }
        true
    };
    let (generic_table_stride, generic_pointers) = if encrypted {
        (16u64, (0, 0))
    } else if let Some(pair) = flat_generic_pointers {
        if !validate_generic_table(12, pair.1) {
            return Err("Could not find the IL2CPP generic method pointers".into());
        }
        (12u64, pair)
    } else {
        let slot = code_modules_slot
            .ok_or("Could not find the IL2CPP code registration for this metadata")?;
        // Offsets in pointer-sized words back from `codeGenModulesCount`.
        // Unity 2021.3 LTS backported metadata v31 while keeping the 13-word
        // CodeRegistration layout (without the two unresolved instance/static
        // call pointer fields added in Unity 2022.3 / v29.1+).
        let layouts: &[(u64, bool)] = match metadata.version() {
            ..=24 => &[(15, true), (14, false), (12, false)],
            27 => &[(13, true), (12, false)],
            29 => &[(15, true), (13, true)],
            _ => &[(15, true), (13, true)],
        };
        let mut best: Option<(u64, (u64, u64))> = None;
        for &(back_words, thunks) in layouts {
            let Some(base) = slot.checked_sub(back_words * p) else {
                continue;
            };
            let (Some(rev_count), Some(rev_ptrs)) = (image.word_at(base), image.pointer(base + p))
            else {
                continue;
            };
            if !is_code_ptr_table(image, rev_ptrs, rev_count) {
                continue;
            }
            let (Some(gen_count), Some(gen_ptrs)) =
                (image.word_at(base + 2 * p), image.pointer(base + 3 * p))
            else {
                continue;
            };
            if !is_code_ptr_table(image, gen_ptrs, gen_count) {
                continue;
            }
            if thunks {
                let Some(thunk_ptrs) = image.pointer(base + 4 * p) else {
                    continue;
                };
                if thunk_ptrs != 0
                    && (thunk_ptrs < 0x40
                        || !thunk_ptrs.is_multiple_of(p)
                        || !image
                            .pointer(thunk_ptrs)
                            .is_some_and(|addr| addr == 0 || image.is_code(addr)))
                {
                    continue;
                }
            }
            let inv_off = if thunks { 5 * p } else { 4 * p };
            let (Some(inv_count), Some(inv_ptrs)) = (
                image.word_at(base + inv_off),
                image.pointer(base + inv_off + p),
            ) else {
                continue;
            };
            if !is_code_ptr_table(image, inv_ptrs, inv_count) {
                continue;
            }
            let stride = if thunks { 16 } else { 12 };
            if !validate_generic_table(stride, gen_count) {
                continue;
            }
            if !module_addrs
                .iter()
                .all(|&module| module_rgctx_plausible(image, module, thunks))
            {
                continue;
            }
            if best.is_none_or(|(_, (_, best_count))| gen_count > best_count) {
                best = Some((stride, (gen_ptrs, gen_count)));
            }
        }
        best.ok_or("Could not find the IL2CPP generic method pointers")?
    };

    let is_v27_2_plus = if metadata.version() >= 29 {
        true
    } else if metadata.version() < 27 || generic_table_stride == 12 {
        false
    } else {
        let mut saw_rgctx = false;
        let mut all_v27_2 = true;
        if !image.is_32bit() || image.has_relocations() {
            for &module in &module_addrs {
                let (Some(count), Some(entries)) = (
                    image.word_at(module + 10 * p),
                    image.pointer(module + 11 * p),
                ) else {
                    continue;
                };
                if count == 0 {
                    continue;
                }
                saw_rgctx = true;
                let looks_v27_2 = if image.is_32bit() {
                    // On 32-bit, Il2CppRGCTXDefinition is 8B on both v27.1 and v27.2+:
                    // v27.2+ stores a relocated pointer to Il2CppRGCTXDefinitionData at +4,
                    // while v27.1 stores an inline int32 index.
                    image.bytes(entries, 8 * count).is_some()
                        && (0..count.min(16)).all(|i| {
                            let e = entries + 8 * i;
                            image.u32_at(e).is_some_and(|k| k <= 16)
                                && image.is_relocated(e + 4)
                                && image
                                    .pointer(e + 4)
                                    .is_some_and(|d| d >= 0x40 && image.u32_at(d).is_some())
                        })
                } else {
                    image.bytes(entries, 16 * count).is_some()
                        && (0..count.min(16)).all(|i| {
                            let e = entries + 16 * i;
                            image.u32_at(e).is_some_and(|k| k <= 16)
                                && image.u32_at(e + 4) == Some(0)
                                && image
                                    .pointer(e + 8)
                                    .is_some_and(|d| d >= 0x40 && image.u32_at(d).is_some())
                        })
                };
                if !looks_v27_2 {
                    all_v27_2 = false;
                    break;
                }
            }
        }
        if saw_rgctx {
            all_v27_2
        } else {
            let mut valuetypes = 0usize;
            let mut bit31 = 0usize;
            for i in 0..types.1.min(2048) {
                if let Some(bits) = image
                    .pointer(types.0 + p * i)
                    .and_then(|addr| image.u32_at(addr + p))
                    && ((bits >> 16) as u8) == T_VALUETYPE
                {
                    valuetypes += 1;
                    if (bits >> 31) != 0 {
                        bit31 += 1;
                    }
                }
            }
            valuetypes > 0 && bit31 * 2 > valuetypes
        }
    };

    Ok(Registration {
        modules,
        method_pointers,
        generic_pointers,
        types,
        field_offsets,
        generic_table,
        generic_table_stride,
        is_v27_2_plus,
        method_specs,
        generic_instances,
    })
}

impl Index {
    pub(crate) fn build(library: &[u8], metadata: &[u8]) -> Result<Self> {
        let image = Image::parse(library)?;
        let metadata = Metadata::parse(metadata)?;
        let registration = find_registration(&image, &metadata)?;
        let mut builder = Builder {
            image: &image,
            metadata: &metadata,
            types_table: registration.types.0,
            types_count: registration.types.1,
            is_v27_2_plus: registration.is_v27_2_plus,
            names: HashMap::new(),
        };

        // Nested types are listed on their declaring type.
        let mut declaring = vec![NONE; metadata.type_count()];
        for index in 0..metadata.type_count() {
            let row = metadata.type_row(index).ok_or("Truncated type table")?;
            for nested in 0..u32::from(row.nested_count) {
                if let Some(child) = metadata.nested_type((row.nested_start + nested) as usize)
                    && let Some(slot) = declaring.get_mut(child as usize)
                {
                    *slot = index as u32;
                }
            }
        }
        // A base class is usable when its Il2CppType is the plain definition of a class.
        let mut definition_of_type: HashMap<u32, u32> = HashMap::new();
        for index in 0..metadata.type_count() {
            let row = metadata.type_row(index).ok_or("Truncated type table")?;
            definition_of_type.insert(row.byval_type, index as u32);
        }

        let p = image.pointer_size();
        let is_32bit = image.is_32bit();
        let mut starts: Vec<u64> = Vec::new();
        let mut thumb_entries: HashSet<u64> = HashSet::new();
        let mut normalize_code = |raw: u64| -> u64 {
            if is_32bit {
                let addr = raw & !1;
                if raw & 1 != 0 {
                    thumb_entries.insert(addr);
                }
                addr
            } else {
                raw
            }
        };
        let mut assemblies = Vec::with_capacity(metadata.image_count());
        let mut types: Vec<TypeInfo> = Vec::with_capacity(metadata.type_count());
        let mut methods: Vec<Option<MethodInfo>> = Vec::new();
        methods.resize_with(metadata.method_count(), || None);
        let mut assembly_of_type = vec![0usize; metadata.type_count()];
        for image_index in 0..metadata.image_count() {
            let row = metadata.image(image_index).ok_or("Truncated image table")?;
            let range = row.type_start as usize..(row.type_start + row.type_count) as usize;
            for index in range.clone() {
                if let Some(slot) = assembly_of_type.get_mut(index) {
                    *slot = image_index;
                }
            }
            assemblies.push(Assembly {
                name: row.name.strip_suffix(".dll").unwrap_or(row.name).to_owned(),
                types: range,
            });
        }

        for index in 0..metadata.type_count() {
            let row = metadata.type_row(index).ok_or("Truncated type table")?;
            let assembly = assembly_of_type[index];
            let image_name = metadata.image(assembly).map_or("", |image| image.name);
            let (pointers, pointer_count) = registration
                .modules
                .get(image_name)
                .copied()
                .unwrap_or((0, 0));
            let kind = if row.flags & meta::TYPE_INTERFACE != 0 {
                Kind::Interface
            } else if row.is_enum {
                Kind::Enum
            } else if row.is_value_type {
                Kind::Struct
            } else {
                Kind::Class
            };

            let offsets = image.pointer(registration.field_offsets + p * index as u64);
            let mut fields = Vec::with_capacity(usize::from(row.field_count));
            let mut enum_values = Vec::new();
            for position in 0..u32::from(row.field_count) {
                let field_index = row.field_start + position;
                let field = metadata
                    .field(field_index as usize)
                    .ok_or("Truncated field table")?;
                let pointer = builder.type_pointer(field.type_index);
                let signature = pointer.and_then(|pointer| builder.signature(pointer));
                let attrs = signature.as_ref().map_or(0, |signature| signature.attrs);
                let is_static = attrs & meta::FIELD_STATIC != 0;
                let is_const = attrs & meta::FIELD_LITERAL != 0;
                let offset = offsets
                    .filter(|&table| table != 0)
                    .and_then(|table| image.u32_at(table + 4 * u64::from(position)))
                    .filter(|&offset| offset as i32 >= 0);
                if kind == Kind::Enum
                    && is_const
                    && let Some((type_index, data)) = metadata.field_default(field_index)
                    && let Some(constant) = builder
                        .type_pointer(type_index)
                        .and_then(|pointer| builder.signature(pointer))
                        .and_then(|signature| metadata.constant(signature.kind, data))
                {
                    let value = match constant {
                        Constant::Integer(value) => Some(value),
                        Constant::Unsigned(value) => Some(value as i64),
                        Constant::Char(value) => Some(i64::from(value)),
                        Constant::Bool(value) => Some(i64::from(value)),
                        _ => None,
                    };
                    if let Some(value) = value {
                        enum_values.push((field.name.to_owned(), value));
                    }
                }
                fields.push(FieldInfo {
                    name: field.name.to_owned(),
                    type_name: pointer.map_or_else(
                        || "?".to_owned(),
                        |pointer| builder.type_name(pointer, true, 0),
                    ),
                    is_static,
                    is_const,
                    offset,
                    shape: signature
                        .as_ref()
                        .map_or(Shape::Other, |signature| builder.shape(signature).0),
                });
            }
            let enum_width = builder
                .type_pointer(row.element_type)
                .and_then(|pointer| builder.signature(pointer))
                .map_or(4, |signature| match builder.shape(&signature).0 {
                    Shape::Integer(width) => width,
                    _ => 4,
                });

            // A type without methods stores no start row.
            let method_range = if row.method_count == 0 {
                0..0
            } else {
                row.method_start as usize..row.method_start as usize + usize::from(row.method_count)
            };
            for method_index in method_range.clone() {
                let method = metadata
                    .method(method_index)
                    .ok_or("Truncated method table")?;
                let address = if let Some((flat_ptrs, flat_count)) = registration.method_pointers {
                    (method.method_index != NONE && u64::from(method.method_index) < flat_count)
                        .then(|| image.pointer(flat_ptrs + p * u64::from(method.method_index)))
                        .flatten()
                        .filter(|&address| image.is_code(address))
                        .map(&mut normalize_code)
                } else {
                    let rid = u64::from(method.token & 0x00ff_ffff);
                    (rid != 0 && rid <= pointer_count)
                        .then(|| image.pointer(pointers + p * (rid - 1)))
                        .flatten()
                        .filter(|&address| image.is_code(address))
                        .map(&mut normalize_code)
                };
                if let Some(address) = address {
                    starts.push(address);
                }
                let info = builder.method(&method, index as u32, row.name, kind, address);
                methods[method_index] = Some(info);
            }

            let parent = builder
                .type_pointer(row.parent_type)
                .and_then(|pointer| builder.signature(pointer))
                .filter(|signature| signature.kind == T_CLASS)
                .and_then(|_| definition_of_type.get(&row.parent_type).copied());
            types.push(TypeInfo {
                full_name: String::new(),
                name: row.name.to_owned(),
                namespace: row.namespace.to_owned(),
                assembly,
                kind,
                parent,
                generic: row.generic_container != NONE,
                nested: declaring[index] != NONE,
                fields,
                methods: method_range,
                enum_values,
                enum_width,
            });
        }

        // Full names join a nested type to its declaring type with a dot.
        for index in 0..types.len() {
            let mut parts = vec![types[index].name.clone()];
            let mut cursor = index;
            let mut hops = 0;
            while declaring[cursor] != NONE && hops < 32 {
                cursor = declaring[cursor] as usize;
                parts.push(types[cursor].name.clone());
                hops += 1;
            }
            if !types[cursor].namespace.is_empty() {
                parts.push(types[cursor].namespace.clone());
            }
            parts.reverse();
            types[index].full_name = parts.join(".");
            // A nested type lives in its outermost declaring type's namespace.
            types[index].namespace = types[cursor].namespace.clone();
            // Every type nested in a generic type shares its parameters.
            if hops > 0 {
                let mut cursor = index;
                while declaring[cursor] != NONE {
                    cursor = declaring[cursor] as usize;
                    if types[cursor].generic {
                        types[index].generic = true;
                        break;
                    }
                }
            }
        }

        let mut methods: Vec<MethodInfo> = methods
            .into_iter()
            .map(|method| method.ok_or("A method has no declaring type"))
            .collect::<std::result::Result<_, _>>()?;

        // Compiled bodies of generic methods and of methods on generic types.
        let (generic_pointers, generic_count) = registration.generic_pointers;
        for index in 0..generic_count {
            if let Some(address) = image
                .pointer(generic_pointers + p * index)
                .filter(|&address| image.is_code(address))
                .map(&mut normalize_code)
            {
                starts.push(address);
            }
        }
        let (table, table_count) = registration.generic_table;
        let (specs, spec_count) = registration.method_specs;
        let (instances, instance_count) = registration.generic_instances;
        let mut seen: HashMap<(u32, u64), usize> = HashMap::new();
        let stride = registration.generic_table_stride;
        for row in 0..table_count {
            let (Some(spec), Some(pointer_index)) = (
                image.u32_at(table + stride * row),
                image.u32_at(table + stride * row + 4),
            ) else {
                continue;
            };
            if u64::from(spec) >= spec_count || u64::from(pointer_index) >= generic_count {
                continue;
            }
            let spec_row = specs + 12 * u64::from(spec);
            let (Some(definition), Some(class_instance), Some(method_instance)) = (
                image.u32_at(spec_row),
                image.u32_at(spec_row + 4),
                image.u32_at(spec_row + 8),
            ) else {
                continue;
            };
            let Some(address) = image
                .pointer(generic_pointers + p * u64::from(pointer_index))
                .filter(|&address| image.is_code(address))
                .map(&mut normalize_code)
            else {
                continue;
            };
            let Some(method) = methods.get_mut(definition as usize) else {
                continue;
            };
            if method.address.is_some() {
                continue;
            }
            let [class_arguments, method_arguments] =
                [class_instance, method_instance].map(|instance| {
                    if instance == NONE || u64::from(instance) >= instance_count {
                        return Vec::new();
                    }
                    image
                        .pointer(instances + p * u64::from(instance))
                        .and_then(|pointer| builder.generic_arguments(pointer))
                        .unwrap_or_default()
                });
            let arguments: Vec<_> = class_arguments
                .iter()
                .chain(&method_arguments)
                .map(|&argument| builder.type_name(argument, false, 0))
                .collect();
            let arguments_text = arguments.join(", ");
            if let Some(&existing_idx) = seen.get(&(definition, address)) {
                let existing = &mut method.instances[existing_idx];
                if existing.arguments != arguments_text
                    && !existing
                        .shared_arguments
                        .iter()
                        .any(|a| a == &arguments_text)
                {
                    existing.shared_arguments.push(arguments_text);
                }
                continue;
            }
            let return_type_def = method.return_parameter.and_then(|(of_method, position)| {
                let list = if of_method {
                    &method_arguments
                } else {
                    &class_arguments
                };
                let signature = builder.signature(*list.get(usize::from(position))?)?;
                (signature.kind == T_VALUETYPE && !signature.by_ref)
                    .then(|| u32::try_from(signature.data).ok())
                    .flatten()
            });
            let idx = method.instances.len();
            seen.insert((definition, address), idx);
            method.instances.push(Instance {
                address,
                arguments: arguments_text,
                shared_arguments: Vec::new(),
                return_type_def,
            });
        }
        for method in &mut methods {
            method.instances.sort_by_key(|instance| instance.address);
            for instance in &mut method.instances {
                instance.shared_arguments.sort();
                instance.shared_arguments.dedup();
            }
        }

        starts.sort_unstable();
        starts.dedup();
        let code_end = starts.last().and_then(|&last| image.code_end(last));
        let mut by_full_name: HashMap<String, Vec<u32>> = HashMap::new();
        for (index, info) in types.iter().enumerate() {
            by_full_name
                .entry(info.full_name.clone())
                .or_default()
                .push(index as u32);
        }
        Ok(Self {
            metadata_version: metadata.version(),
            pointer_size: p,
            assemblies,
            types,
            methods,
            starts,
            thumb_entries,
            code_end,
            by_full_name,
            segments: image.segments(),
            encrypted: image.is_encrypted(),
        })
    }

    /// An index over hand-built types and methods, for tests of what consumes it.
    #[cfg(test)]
    pub(crate) fn for_tests(types: Vec<TypeInfo>, methods: Vec<MethodInfo>) -> Self {
        let mut by_full_name: HashMap<String, Vec<u32>> = HashMap::new();
        for (index, info) in types.iter().enumerate() {
            by_full_name
                .entry(info.full_name.clone())
                .or_default()
                .push(index as u32);
        }
        let mut starts: Vec<u64> = methods.iter().filter_map(|method| method.address).collect();
        starts.sort_unstable();
        Self {
            encrypted: false,
            metadata_version: 31,
            pointer_size: 8,
            assemblies: vec![Assembly {
                name: "Assembly-CSharp".to_owned(),
                types: 0..types.len(),
            }],
            types,
            methods,
            code_end: starts.last().map(|last| last + 64),
            starts,
            thumb_entries: HashSet::new(),
            by_full_name,
            segments: vec![(0x1000, 0x800, 0x10_0000)],
        }
    }

    pub(crate) fn pointer_size(&self) -> u64 {
        self.pointer_size
    }

    pub(crate) fn is_32bit(&self) -> bool {
        self.pointer_size == 4
    }

    pub(crate) fn is_thumb(&self, address: u64) -> bool {
        self.is_32bit() && self.thumb_entries.contains(&(address & !1))
    }

    pub(crate) fn starts(&self) -> &[u64] {
        &self.starts
    }

    pub(crate) fn file_offset(&self, address: u64) -> Option<u64> {
        let address = if self.is_32bit() {
            address & !1
        } else {
            address
        };
        self.segments.iter().find_map(|&(start, offset, size)| {
            let delta = address.checked_sub(start)?;
            (delta < size).then(|| offset + delta)
        })
    }

    /// Bytes up to the next native function the registration tables name, or 0 when unknown.
    pub(crate) fn length(&self, address: u64) -> u64 {
        let address = if self.is_32bit() {
            address & !1
        } else {
            address
        };
        let align = if self.is_32bit() { 2 } else { 4 };
        let next = self.starts.partition_point(|&start| start <= address);
        let end = self.starts.get(next).copied().or(self.code_end);
        end.and_then(|end| end.checked_sub(address))
            .filter(|&length| {
                (align..=MAX_METHOD_BYTES).contains(&length) && length.is_multiple_of(align)
            })
            .unwrap_or(0)
    }

    /// The only type with this full name, if the name is unambiguous.
    pub(crate) fn type_named(&self, full_name: &str) -> Option<u32> {
        match self.by_full_name.get(full_name)?.as_slice() {
            [index] => Some(*index),
            _ => None,
        }
    }

    /// Instance fields by object offset, base classes included. An offset two fields
    /// claim is left out.
    pub(crate) fn instance_fields(&self, owner: u32) -> BTreeMap<u64, &FieldInfo> {
        let mut chain = Vec::new();
        let mut cursor = Some(owner);
        while let Some(index) = cursor {
            let Some(info) = self.types.get(index as usize) else {
                break;
            };
            // A generic base lays its fields out per instantiation.
            if info.kind != Kind::Class || info.generic || chain.len() == 32 {
                break;
            }
            chain.push(info);
            cursor = info.parent;
        }
        let mut fields = BTreeMap::new();
        for info in chain.into_iter().rev() {
            let mut own: BTreeMap<u64, Vec<&FieldInfo>> = BTreeMap::new();
            for field in info.fields.iter().filter(|field| !field.is_static) {
                if let Some(offset) = field.offset {
                    own.entry(u64::from(offset)).or_default().push(field);
                }
            }
            for (offset, group) in own {
                match group.as_slice() {
                    [field] => fields.insert(offset, *field),
                    _ => fields.remove(&offset),
                };
            }
        }
        fields
    }
}

impl Builder<'_> {
    fn method(
        &mut self,
        method: &meta::MethodRow<'_>,
        owner: u32,
        owner_name: &str,
        owner_kind: Kind,
        address: Option<u64>,
    ) -> MethodInfo {
        let flags = method.flags;
        let is_static = flags & meta::METHOD_STATIC != 0;
        let return_pointer = self.type_pointer(method.return_type);
        let return_signature = return_pointer.and_then(|pointer| self.signature(pointer));
        let return_type_name = return_pointer.map_or_else(
            || "?".to_owned(),
            |pointer| self.type_name(pointer, true, 0),
        );

        let mut parameters = Vec::with_capacity(usize::from(method.parameter_count));
        let mut printed = Vec::with_capacity(usize::from(method.parameter_count));
        for position in 0..u32::from(method.parameter_count) {
            let parameter_index = method.parameter_start + position;
            let Some(parameter) = self.metadata.parameter(parameter_index as usize) else {
                break;
            };
            let pointer = self.type_pointer(parameter.type_index);
            let signature = pointer.and_then(|pointer| self.signature(pointer));
            let type_name = pointer.map_or_else(
                || "?".to_owned(),
                |pointer| self.type_name(pointer, true, 0),
            );
            let (by_ref, attrs) = signature
                .as_ref()
                .map_or((false, 0), |signature| (signature.by_ref, signature.attrs));
            let prefix = match (by_ref, attrs & PARAM_OUT != 0, attrs & PARAM_IN != 0) {
                (false, ..) => "",
                (true, true, _) => "out ",
                (true, false, true) => "in ",
                (true, false, false) => "ref ",
            };
            let default = self
                .metadata
                .parameter_default(parameter_index)
                .and_then(|(type_index, data)| self.constant_text(type_index, data))
                .map_or_else(String::new, |value| format!(" = {value}"));
            let name = if parameter.name.is_empty() {
                format!("unnamed_param_{position}")
            } else {
                parameter.name.to_owned()
            };
            printed.push(format!("{prefix}{type_name} {name}{default}"));
            let (shape, type_def) = match &signature {
                Some(_) if by_ref => (Shape::Pointer, None),
                Some(signature) => self.shape(signature),
                None => (Shape::Other, None),
            };
            parameters.push(Parameter {
                name,
                shape,
                type_def,
            });
        }

        let access = match flags & 7 {
            1 => "private ",
            3 => "internal ",
            4 => "protected ",
            5 => "protected private ",
            6 => "public ",
            _ => "",
        };
        // Cpp2IL prints a new virtual slot as `override` and a reused one as `virtual`.
        let slot = if owner_kind == Kind::Interface {
            ""
        } else if flags & meta::METHOD_ABSTRACT != 0 {
            "abstract "
        } else if flags & meta::METHOD_VIRTUAL != 0 && flags & meta::METHOD_NEW_SLOT != 0 {
            "override "
        } else if flags & meta::METHOD_VIRTUAL != 0 {
            "virtual "
        } else {
            ""
        };
        let constructor = matches!(method.name, ".ctor" | ".cctor");
        let name = if constructor { owner_name } else { method.name };
        let returns = if constructor {
            String::new()
        } else if return_signature
            .as_ref()
            .is_some_and(|signature| signature.by_ref)
        {
            format!("ref {return_type_name} ")
        } else {
            format!("{return_type_name} ")
        };
        let signature = format!(
            "{access}{}{slot}{returns}{name}({})",
            if is_static { "static " } else { "" },
            printed.join(", ")
        );
        let (_, return_type_def) = return_signature
            .as_ref()
            .map_or((Shape::Other, None), |signature| self.shape(signature));
        MethodInfo {
            owner,
            name: name.to_owned(),
            signature,
            token: method.token,
            is_static,
            parameters,
            return_kind: return_signature
                .as_ref()
                .map_or(0, |signature| signature.kind),
            return_by_ref: return_signature
                .as_ref()
                .is_some_and(|signature| signature.by_ref),
            return_type_def,
            address,
            instances: Vec::new(),
            return_parameter: return_signature
                .as_ref()
                .filter(|signature| matches!(signature.kind, T_VAR | T_MVAR) && !signature.by_ref)
                .and_then(|signature| {
                    let position = self
                        .metadata
                        .generic_parameter_position(u32::try_from(signature.data).ok()?)?;
                    Some((signature.kind == T_MVAR, position))
                }),
        }
    }
}

#[cfg(test)]
pub(crate) mod fixtures {
    use super::*;

    pub(crate) fn type_info(full_name: &str, kind: Kind, methods: Range<usize>) -> TypeInfo {
        let (namespace, name) = full_name.rsplit_once('.').unwrap_or(("", full_name));
        TypeInfo {
            full_name: full_name.to_owned(),
            name: name.to_owned(),
            namespace: namespace.to_owned(),
            assembly: 0,
            kind,
            parent: None,
            generic: false,
            nested: false,
            fields: Vec::new(),
            methods,
            enum_values: Vec::new(),
            enum_width: 4,
        }
    }

    pub(crate) fn field(name: &str, type_name: &str, offset: u32, shape: Shape) -> FieldInfo {
        FieldInfo {
            name: name.to_owned(),
            type_name: type_name.to_owned(),
            is_static: false,
            is_const: false,
            offset: Some(offset),
            shape,
        }
    }

    pub(crate) fn parameter(name: &str, shape: Shape, type_def: Option<u32>) -> Parameter {
        Parameter {
            name: name.to_owned(),
            shape,
            type_def,
        }
    }

    /// A `void` method; `return_kind` takes an `IL2CPP_TYPE_*` value to change that.
    pub(crate) fn method(
        owner: u32,
        name: &str,
        is_static: bool,
        parameters: Vec<Parameter>,
    ) -> MethodInfo {
        MethodInfo {
            owner,
            name: name.to_owned(),
            signature: format!("public void {name}()"),
            token: 0x0600_0001,
            is_static,
            parameters,
            return_kind: T_VOID,
            return_by_ref: false,
            return_type_def: None,
            address: None,
            instances: Vec::new(),
            return_parameter: None,
        }
    }

    pub(crate) const RETURNS_SINGLE: u8 = T_R4;
}

#[cfg(test)]
mod tests {
    use super::fixtures::*;
    use super::*;

    #[test]
    fn literals_stay_on_one_line() {
        assert_eq!(escaped(&[0], '\''), "\\0");
        assert_eq!(escaped(&[u16::from(b'\'')], '\''), "\\'");
        assert_eq!(escaped(&[0xd800], '\''), "\\ud800");
        let text: Vec<u16> = "a\"b\\c'\r\n\u{1b}é".encode_utf16().collect();
        assert_eq!(escaped(&text, '"'), r#"a\"b\\c'\r\n\u001bé"#);
    }

    #[test]
    fn length_runs_to_the_next_named_start_and_rejects_implausible_extents() {
        let mut methods: Vec<_> = [0x1000u64, 0x1040, 0x1044, 0x20_0000]
            .into_iter()
            .map(|address| {
                let mut method = method(0, "M", true, Vec::new());
                method.address = Some(address);
                method
            })
            .collect();
        methods[2].address = Some(0x1046);
        let index = Index::for_tests(vec![type_info("T", Kind::Class, 0..4)], methods);
        assert_eq!(index.length(0x1000), 0x40);
        // The gap to an unaligned start is not a whole number of instructions.
        assert_eq!(index.length(0x1040), 0);
        // Larger than any method the engine accepts.
        assert_eq!(index.length(0x1046), 0);
        // The last start runs to the end of its code segment.
        assert_eq!(index.length(0x20_0000), 64);
        assert_eq!(index.file_offset(0x1040), Some(0x840));
    }

    #[test]
    fn instance_fields_inherit_from_plain_bases_and_drop_contested_offsets() {
        let mut base = type_info("Game.Base", Kind::Class, 0..0);
        base.fields = vec![
            field("_id", "int", 0x10, Shape::Integer(4)),
            field("_shadowed", "int", 0x18, Shape::Integer(4)),
        ];
        let mut derived = type_info("Game.Derived", Kind::Class, 0..0);
        derived.parent = Some(0);
        derived.fields = vec![
            field("_a", "int", 0x18, Shape::Integer(4)),
            field("_b", "float", 0x18, Shape::Single),
            field("_speed", "float", 0x20, Shape::Single),
        ];
        let mut constant = field("Limit", "int", 0, Shape::Integer(4));
        constant.is_static = true;
        derived.fields.push(constant);
        let mut generic = type_info("Game.Pool`1", Kind::Class, 0..0);
        generic.generic = true;
        generic.fields = vec![field("_items", "T[]", 0x10, Shape::Pointer)];
        let index = Index::for_tests(vec![base, derived, generic], Vec::new());

        let fields = index.instance_fields(1);
        let names: Vec<_> = fields
            .iter()
            .map(|(offset, field)| (*offset, field.name.as_str()))
            .collect();
        assert_eq!(names, [(0x10, "_id"), (0x20, "_speed")]);
        assert!(index.instance_fields(2).is_empty());
        assert_eq!(index.type_named("Game.Derived"), Some(1));
        assert_eq!(index.type_named("Game.Missing"), None);
    }

    const META_MAGIC: u32 = 0xfab1_1baf;
    const TEXT_VA: u64 = 0x10000;
    const TEXT_OFF: u64 = 0x1000;
    const DATA_VA: u64 = 0x20000;
    const DATA_OFF: u64 = 0x2000;

    fn push16(buf: &mut Vec<u8>, v: u16) {
        buf.extend_from_slice(&v.to_le_bytes());
    }

    fn push32(buf: &mut Vec<u8>, v: u32) {
        buf.extend_from_slice(&v.to_le_bytes());
    }

    #[derive(Clone, Copy)]
    enum MetaKind {
        V24_0,
        V24_1,
        V24_2,
        V27,
        V29,
    }

    #[derive(Clone, Copy)]
    struct IndexProfile {
        name: &'static str,
        version: u32,
        meta_kind: MetaKind,
        has_asm_hash_value: bool,
        code_reg_back: Option<u64>,
        has_adjustor_thunks: bool,
        is_v27_2_plus: bool,
    }

    const INDEX_PROFILES: [IndexProfile; 9] = [
        IndexProfile {
            name: "v24.0",
            version: 24,
            meta_kind: MetaKind::V24_0,
            has_asm_hash_value: true,
            code_reg_back: None,
            has_adjustor_thunks: false,
            is_v27_2_plus: false,
        },
        IndexProfile {
            name: "v24.1",
            version: 24,
            meta_kind: MetaKind::V24_1,
            has_asm_hash_value: true,
            code_reg_back: None,
            has_adjustor_thunks: false,
            is_v27_2_plus: false,
        },
        IndexProfile {
            name: "v24.2",
            version: 24,
            meta_kind: MetaKind::V24_2,
            has_asm_hash_value: true,
            code_reg_back: Some(96),
            has_adjustor_thunks: false,
            is_v27_2_plus: false,
        },
        IndexProfile {
            name: "v24.5",
            version: 24,
            meta_kind: MetaKind::V24_2,
            has_asm_hash_value: false,
            code_reg_back: Some(120),
            has_adjustor_thunks: true,
            is_v27_2_plus: false,
        },
        IndexProfile {
            name: "v27.0",
            version: 27,
            meta_kind: MetaKind::V27,
            has_asm_hash_value: false,
            code_reg_back: Some(96),
            has_adjustor_thunks: false,
            is_v27_2_plus: false,
        },
        IndexProfile {
            name: "v27.1",
            version: 27,
            meta_kind: MetaKind::V27,
            has_asm_hash_value: false,
            code_reg_back: Some(104),
            has_adjustor_thunks: true,
            is_v27_2_plus: false,
        },
        IndexProfile {
            name: "v27.2",
            version: 27,
            meta_kind: MetaKind::V27,
            has_asm_hash_value: false,
            code_reg_back: Some(104),
            has_adjustor_thunks: true,
            is_v27_2_plus: true,
        },
        IndexProfile {
            name: "v29.0",
            version: 29,
            meta_kind: MetaKind::V29,
            has_asm_hash_value: false,
            code_reg_back: Some(104),
            has_adjustor_thunks: true,
            is_v27_2_plus: true,
        },
        IndexProfile {
            name: "v29.1",
            version: 29,
            meta_kind: MetaKind::V29,
            has_asm_hash_value: false,
            code_reg_back: Some(120),
            has_adjustor_thunks: true,
            is_v27_2_plus: true,
        },
    ];

    struct ElfBuilder {
        text: Vec<u8>,
        data: Vec<u8>,
        relocs: Vec<(u64, u64)>,
        map_va_zero: bool,
    }

    impl ElfBuilder {
        fn new() -> Self {
            let mut text = Vec::with_capacity(0x200);
            for _ in 0..128 {
                text.extend_from_slice(&0xd65f_03c0u32.to_le_bytes());
            }
            Self {
                text,
                data: Vec::new(),
                relocs: Vec::new(),
                map_va_zero: false,
            }
        }

        fn align(&mut self, align: usize) {
            let rem = self.data.len() % align;
            if rem != 0 {
                self.data.resize(self.data.len() + (align - rem), 0);
            }
        }

        fn alloc_bytes(&mut self, bytes: &[u8], align: usize) -> u64 {
            self.align(align);
            let va = DATA_VA + self.data.len() as u64;
            self.data.extend_from_slice(bytes);
            va
        }

        fn alloc_cstr(&mut self, s: &str) -> u64 {
            let mut bytes = s.as_bytes().to_vec();
            bytes.push(0);
            self.alloc_bytes(&bytes, 1)
        }

        fn alloc_u32(&mut self, v: u32) -> u64 {
            self.alloc_bytes(&v.to_le_bytes(), 4)
        }

        fn alloc_u32s(&mut self, vals: &[u32]) -> u64 {
            self.align(4);
            let va = DATA_VA + self.data.len() as u64;
            for &v in vals {
                self.data.extend_from_slice(&v.to_le_bytes());
            }
            va
        }

        fn alloc_u64s(&mut self, vals: &[u64]) -> u64 {
            self.align(8);
            let va = DATA_VA + self.data.len() as u64;
            for &v in vals {
                self.data.extend_from_slice(&v.to_le_bytes());
            }
            va
        }

        fn alloc_ptrs(&mut self, vals: &[u64], relocate: bool) -> u64 {
            self.align(8);
            let va = DATA_VA + self.data.len() as u64;
            for (i, &v) in vals.iter().enumerate() {
                if relocate && v != 0 {
                    self.relocs.push((va + 8 * i as u64, v));
                    self.data.extend_from_slice(&0u64.to_le_bytes());
                } else {
                    self.data.extend_from_slice(&v.to_le_bytes());
                }
            }
            va
        }

        fn finish(mut self) -> Vec<u8> {
            let mut dynamic_va_sz = None;
            if !self.relocs.is_empty() {
                self.align(8);
                let rela_va = DATA_VA + self.data.len() as u64;
                let rela_sz = (self.relocs.len() * 24) as u64;
                for &(slot, addend) in &self.relocs {
                    self.data.extend_from_slice(&slot.to_le_bytes());
                    self.data.extend_from_slice(&1027u64.to_le_bytes()); // R_AARCH64_RELATIVE
                    self.data.extend_from_slice(&addend.to_le_bytes());
                }
                self.align(8);
                let dyn_va = DATA_VA + self.data.len() as u64;
                for (tag, val) in [(7u64, rela_va), (8, rela_sz), (9, 24), (0, 0)] {
                    self.data.extend_from_slice(&tag.to_le_bytes());
                    self.data.extend_from_slice(&val.to_le_bytes());
                }
                dynamic_va_sz = Some((dyn_va, 64u64));
            }

            let total_size = DATA_OFF as usize + self.data.len().max(0x100);
            let mut out = vec![0u8; total_size];

            let mut phdrs: Vec<(u32, u32, u64, u64, u64)> = Vec::new();
            if self.map_va_zero {
                phdrs.push((1, 4, 0, 0, TEXT_OFF));
            }
            phdrs.push((1, 5, TEXT_OFF, TEXT_VA, self.text.len() as u64));
            phdrs.push((1, 6, DATA_OFF, DATA_VA, self.data.len() as u64));
            if let Some((dyn_va, dyn_sz)) = dynamic_va_sz {
                phdrs.push((2, 6, DATA_OFF + (dyn_va - DATA_VA), dyn_va, dyn_sz));
            }

            out[0..7].copy_from_slice(&[0x7f, b'E', b'L', b'F', 2, 1, 1]);
            out[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
            out[18..20].copy_from_slice(&183u16.to_le_bytes()); // EM_AARCH64
            out[20..24].copy_from_slice(&1u32.to_le_bytes());
            out[0x20..0x28].copy_from_slice(&0x40u64.to_le_bytes());
            out[0x34..0x36].copy_from_slice(&64u16.to_le_bytes());
            out[0x36..0x38].copy_from_slice(&56u16.to_le_bytes());
            out[0x38..0x3a].copy_from_slice(&(phdrs.len() as u16).to_le_bytes());

            for (i, &(p_type, p_flags, p_off, p_vaddr, p_sz)) in phdrs.iter().enumerate() {
                let at = 0x40 + i * 56;
                out[at..at + 4].copy_from_slice(&p_type.to_le_bytes());
                out[at + 4..at + 8].copy_from_slice(&p_flags.to_le_bytes());
                out[at + 8..at + 16].copy_from_slice(&p_off.to_le_bytes());
                out[at + 16..at + 24].copy_from_slice(&p_vaddr.to_le_bytes());
                out[at + 24..at + 32].copy_from_slice(&p_vaddr.to_le_bytes());
                out[at + 32..at + 40].copy_from_slice(&p_sz.to_le_bytes());
                out[at + 40..at + 48].copy_from_slice(&p_sz.to_le_bytes());
                out[at + 48..at + 56].copy_from_slice(&0x1000u64.to_le_bytes());
            }

            out[TEXT_OFF as usize..TEXT_OFF as usize + self.text.len()].copy_from_slice(&self.text);
            out[DATA_OFF as usize..DATA_OFF as usize + self.data.len()].copy_from_slice(&self.data);
            out
        }
    }

    struct IndexFixtureOpts {
        generic_rows: usize,
        emit_module_rgctx: bool,
        rev_pinvoke_count: usize,
        invoker_count: usize,
        map_va_zero: bool,
        use_relocations: bool,
    }

    impl Default for IndexFixtureOpts {
        fn default() -> Self {
            Self {
                generic_rows: 2,
                emit_module_rgctx: true,
                rev_pinvoke_count: 0,
                invoker_count: 1,
                map_va_zero: false,
                use_relocations: false,
            }
        }
    }

    fn build_index_metadata(profile: IndexProfile) -> Vec<u8> {
        let sections = match profile.meta_kind {
            MetaKind::V24_0 | MetaKind::V24_1 => 33,
            MetaKind::V24_2 => 32,
            MetaKind::V27 | MetaKind::V29 => 31,
        };
        let header_size = 8 + sections * 8;
        let is_v24_0 = matches!(profile.meta_kind, MetaKind::V24_0);
        let has_rgctx = matches!(profile.meta_kind, MetaKind::V24_0 | MetaKind::V24_1);
        let images_sec = if has_rgctx { 21 } else { 20 };
        let assemblies_sec = if has_rgctx { 22 } else { 21 };

        let strings = b"\0Game\0Player\0Box`1\0Jump\0Eval\0Get\0val\0other\0hp\0box\0item\0T\0U\0Assembly-CSharp.dll\0Assembly-CSharp\0en-US\0";
        let off = |needle: &[u8]| -> u32 {
            let mut pat = Vec::with_capacity(needle.len() + 2);
            pat.push(0);
            pat.extend_from_slice(needle);
            pat.push(0);
            strings
                .windows(pat.len())
                .position(|w| w == pat.as_slice())
                .unwrap() as u32
                + 1
        };

        let mut secs: Vec<Vec<u8>> = vec![Vec::new(); sections];
        secs[2] = strings.to_vec();

        // Parameter default (sec 6) + default value data (sec 8): param 1 (`other`) = 42
        push32(&mut secs[6], 1); // parameter_index = 1
        push32(&mut secs[6], 3); // type_index = 3 (I4)
        push32(&mut secs[6], 0); // data_offset = 0
        if profile.version < 29 {
            secs[8].extend_from_slice(&42i32.to_le_bytes());
        } else {
            // compressed_i32(42): 42 << 1 = 84 = 0x54
            secs[8].push(0x54);
        }

        // Methods (sec 5)
        let emit_method = |m: &mut Vec<u8>,
                           name: &[u8],
                           declaring: u32,
                           ret: u32,
                           param_start: u32,
                           param_count: u16,
                           gen_container: u32,
                           method_idx: u32,
                           token: u32| {
            push32(m, off(name));
            push32(m, declaring);
            push32(m, ret);
            push32(m, param_start);
            if is_v24_0 {
                push32(m, 0);
            }
            push32(m, gen_container);
            if has_rgctx {
                push32(m, method_idx);
                push32(m, 0);
                push32(m, NONE);
                push32(m, NONE);
                push32(m, 0);
            }
            push32(m, token);
            push16(m, 0x0006); // public
            push16(m, 0);
            push16(m, 0xffff);
            push16(m, param_count);
        };
        emit_method(&mut secs[5], b"Jump", 0, 3, 0, 2, NONE, 0, 0x0600_0001);
        emit_method(&mut secs[5], b"Eval", 0, 5, 2, 0, 1, NONE, 0x0600_0002);
        emit_method(&mut secs[5], b"Get", 1, 6, 2, 0, NONE, NONE, 0x0600_0003);

        // Parameters (sec 10)
        for &(name, tok, ty) in &[
            (&b"val"[..], 0x0800_0001u32, 2u32),
            (&b"other"[..], 0x0800_0002u32, 3u32),
        ] {
            push32(&mut secs[10], off(name));
            push32(&mut secs[10], tok);
            if is_v24_0 {
                push32(&mut secs[10], 0);
            }
            push32(&mut secs[10], ty);
        }

        // Fields (sec 11)
        for &(name, ty, tok) in &[
            (&b"hp"[..], 3u32, 0x0400_0001u32),
            (&b"box"[..], 4u32, 0x0400_0002u32),
            (&b"item"[..], 6u32, 0x0400_0003u32),
        ] {
            push32(&mut secs[11], off(name));
            push32(&mut secs[11], ty);
            if is_v24_0 {
                push32(&mut secs[11], 0);
            }
            push32(&mut secs[11], tok);
        }

        // GenericParameters (sec 12)
        for &(container, name) in &[(0u32, &b"T"[..]), (1u32, &b"U"[..])] {
            push32(&mut secs[12], container);
            push32(&mut secs[12], off(name));
            push16(&mut secs[12], 0);
            push16(&mut secs[12], 0);
            push16(&mut secs[12], 0);
            push16(&mut secs[12], 0);
        }

        // GenericContainers (sec 14)
        for &(owner, count, is_method, pstart) in &[(1u32, 1u32, 0u32, 0u32), (1, 1, 1, 1)] {
            push32(&mut secs[14], owner);
            push32(&mut secs[14], count);
            push32(&mut secs[14], is_method);
            push32(&mut secs[14], pstart);
        }

        // TypeDefs (sec 19)
        let emit_type = |t: &mut Vec<u8>,
                         name: &[u8],
                         byval: u32,
                         gen_container: u32,
                         field_start: u32,
                         field_count: u16,
                         method_start: u32,
                         method_count: u16,
                         bits: u32,
                         token: u32| {
            push32(t, off(name));
            push32(t, off(b"Game"));
            if is_v24_0 {
                push32(t, 0);
            }
            push32(t, byval);
            if profile.version == 24 {
                push32(t, byval);
            }
            push32(t, NONE);
            push32(t, NONE);
            push32(t, byval);
            if has_rgctx {
                push32(t, NONE);
                push32(t, 0);
            }
            push32(t, gen_container);
            push32(t, 0x0010_0001);
            push32(t, field_start);
            push32(t, method_start);
            for _ in 0..6 {
                push32(t, 0);
            }
            push16(t, method_count);
            push16(t, 0);
            push16(t, field_count);
            push16(t, 0);
            push16(t, 0);
            push16(t, 0);
            push16(t, 0);
            push16(t, 0);
            push32(t, bits);
            push32(t, token);
        };
        emit_type(
            &mut secs[19],
            b"Player",
            0,
            NONE,
            0,
            2,
            0,
            2,
            0,
            0x0200_0002,
        );
        emit_type(&mut secs[19], b"Box`1", 1, 0, 2, 1, 2, 1, 1, 0x0200_0003);

        // ImageDef
        {
            let img = &mut secs[images_sec];
            push32(img, off(b"Assembly-CSharp.dll"));
            push32(img, 0);
            push32(img, 0);
            push32(img, 2);
            push32(img, 0);
            push32(img, 0);
            push32(img, NONE);
            push32(img, 1);
            if !is_v24_0 {
                push32(img, 0);
                push32(img, 0);
            }
        }

        // AssemblyDef
        {
            let asm = &mut secs[assemblies_sec];
            push32(asm, 0);
            push32(asm, if is_v24_0 { 0 } else { 0x2000_0001 });
            push32(asm, 0);
            push32(asm, 0);
            push32(asm, off(b"Assembly-CSharp"));
            push32(asm, off(b"en-US"));
            if profile.has_asm_hash_value {
                push32(asm, 0);
            }
            push32(asm, 0);
            push32(asm, 0x8004);
            push32(asm, 0);
            push32(asm, 0);
            for v in [1u32, 0, 0, 0] {
                push32(asm, v);
            }
            asm.extend_from_slice(&[0u8; 8]);
        }

        let mut out = vec![0u8; header_size];
        out[0..4].copy_from_slice(&META_MAGIC.to_le_bytes());
        out[4..8].copy_from_slice(&profile.version.to_le_bytes());
        for (i, sec) in secs.iter().enumerate() {
            let offset = out.len() as u32;
            let len = sec.len() as u32;
            out[8 + i * 8..12 + i * 8].copy_from_slice(&offset.to_le_bytes());
            out[12 + i * 8..16 + i * 8].copy_from_slice(&len.to_le_bytes());
            out.extend_from_slice(sec);
        }
        out
    }

    fn build_index_elf(profile: IndexProfile, opts: &IndexFixtureOpts) -> (Vec<u8>, u64, u64, u64) {
        let mut elf = ElfBuilder::new();
        elf.map_va_zero = opts.map_va_zero;
        let rel = opts.use_relocations;

        let method_jump_va = TEXT_VA + 0x10;
        let generic_eval_va = TEXT_VA + 0x40;
        let generic_get_va = TEXT_VA + 0x80;
        let invoker_va = TEXT_VA + 0xc0;
        let rev_pinvoke_va = TEXT_VA + 0xe0;
        let adjustor_va = TEXT_VA + 0x100;

        let alloc_ty = |elf: &mut ElfBuilder, data: u64, data_is_ptr: bool, bits: u32| -> u64 {
            let va = elf.alloc_ptrs(&[data], rel && data_is_ptr);
            elf.alloc_u32s(&[bits, 0]);
            va
        };

        let make_bits = |attrs: u16, k: u8, byref: bool, other_bit: bool, vt_flag: bool| -> u32 {
            let mut b = u32::from(attrs) | (u32::from(k) << 16);
            if profile.is_v27_2_plus {
                if byref {
                    b |= 1 << 29;
                }
                if other_bit {
                    b |= 1 << 30;
                }
                if vt_flag {
                    b |= 1 << 31;
                }
            } else {
                if byref {
                    b |= 1 << 30;
                }
                if other_bit {
                    b |= 1 << 29;
                }
            }
            b
        };

        let ty0 = alloc_ty(
            &mut elf,
            0,
            false,
            make_bits(0, T_CLASS, false, false, false),
        );
        let ty1 = alloc_ty(
            &mut elf,
            1,
            false,
            make_bits(0, T_VALUETYPE, false, false, true),
        );
        // ty2: `ref int` (byref=true, attrs=0 -> "ref int")
        let ty2 = alloc_ty(&mut elf, 0, false, make_bits(0, T_I4, true, false, false));
        // ty3: `int` (byref=false, opposite bit set to prove exact bit 30 vs 29)
        let ty3 = alloc_ty(&mut elf, 0, false, make_bits(0, T_I4, false, true, false));

        // GenericInst #0: [Int32]
        let inst0_argv = elf.alloc_ptrs(&[ty3], rel);
        let inst0 = elf.alloc_u64s(&[1]);
        elf.alloc_ptrs(&[inst0_argv], rel);

        let gc0 = if profile.version < 27 {
            let va = elf.alloc_u64s(&[1]);
            elf.alloc_ptrs(&[inst0, 0, 0], rel);
            va
        } else {
            elf.alloc_ptrs(&[ty1, inst0, 0, 0], rel)
        };
        let ty4 = alloc_ty(
            &mut elf,
            gc0,
            true,
            make_bits(0, T_GENERICINST, false, false, false),
        );
        let ty5 = alloc_ty(
            &mut elf,
            1,
            false,
            make_bits(0, T_MVAR, false, false, false),
        );
        let ty6 = alloc_ty(&mut elf, 0, false, make_bits(0, T_VAR, false, false, false));

        let types_arr = elf.alloc_ptrs(&[ty0, ty1, ty2, ty3, ty4, ty5, ty6], rel);
        let generic_classes_arr = elf.alloc_ptrs(&[gc0], rel);
        let generic_insts_arr = elf.alloc_ptrs(&[inst0], rel);
        let method_specs_arr = elf.alloc_u32s(&[1, NONE, 0, 2, 0, NONE]);

        let mut gmt_words = Vec::new();
        for row in 0..opts.generic_rows {
            gmt_words.push(row as u32);
            gmt_words.push(row as u32);
            gmt_words.push(0);
            if profile.has_adjustor_thunks {
                gmt_words.push(if row == 0 { NONE } else { 0 });
            }
        }
        let gmt_arr = elf.alloc_u32s(&gmt_words);

        let fo_type0 = elf.alloc_u32s(&[0x10, 0x18]);
        let fo_type1 = elf.alloc_u32s(&[0x10]);
        let field_offsets_arr = elf.alloc_ptrs(&[fo_type0, fo_type1], rel);

        let ts_type0 = elf.alloc_u32s(&[32, (-1i32) as u32, 4, 0]);
        let ts_type1 = elf.alloc_u32s(&[24, 8, 0, 0]);
        let type_sizes_arr = elf.alloc_ptrs(&[ts_type0, ts_type1], rel);

        // Il2CppMetadataRegistration
        {
            elf.alloc_u64s(&[1]); // +0
            elf.alloc_ptrs(&[generic_classes_arr], rel); // +8
            elf.alloc_u64s(&[1]); // +16
            elf.alloc_ptrs(&[generic_insts_arr], rel); // +24
            elf.alloc_u64s(&[opts.generic_rows as u64]); // +32
            elf.alloc_ptrs(&[gmt_arr], rel); // +40
            elf.alloc_u64s(&[7]); // +48
            elf.alloc_ptrs(&[types_arr], rel); // +56
            elf.alloc_u64s(&[2]); // +64
            elf.alloc_ptrs(&[method_specs_arr], rel); // +72
            elf.alloc_u64s(&[2]); // +80
            elf.alloc_ptrs(&[field_offsets_arr], rel); // +88
            elf.alloc_u64s(&[2]); // +96
            elf.alloc_ptrs(&[type_sizes_arr], rel); // +104
            elf.alloc_u64s(&[0, 0]); // +112, +120
        }

        let gen_ptrs_vec = vec![generic_eval_va, generic_get_va];
        let gen_ptrs_arr = elf.alloc_ptrs(&gen_ptrs_vec, rel);
        let inv_ptrs_arr = if opts.invoker_count > 0 {
            elf.alloc_ptrs(&vec![invoker_va; opts.invoker_count], rel)
        } else {
            0
        };
        let rev_ptrs_arr = if opts.rev_pinvoke_count > 0 {
            elf.alloc_ptrs(&vec![rev_pinvoke_va; opts.rev_pinvoke_count], rel)
        } else {
            0
        };
        let adjustor_thunks_arr = elf.alloc_ptrs(&[adjustor_va], rel);

        if let Some(back) = profile.code_reg_back {
            let mod_name = elf.alloc_cstr("Assembly-CSharp.dll");
            let mod_methods = elf.alloc_ptrs(&[method_jump_va, 0, 0], rel);
            let mod_invokers = elf.alloc_u32s(&[0, 0, 0]);

            let (rgctx_range_count, rgctx_ranges, rgctx_count, rgctxs) = if opts.emit_module_rgctx {
                let ranges = elf.alloc_u32s(&[0x0600_0002, 0, 1]);
                let entries = if profile.is_v27_2_plus {
                    let d0 = elf.alloc_u32(4);
                    elf.align(8);
                    let va = elf.alloc_u32s(&[2, 0]);
                    elf.alloc_ptrs(&[d0], rel);
                    va
                } else {
                    elf.alloc_u32s(&[2, 4])
                };
                (1u64, ranges, 1u64, entries)
            } else {
                (0u64, 0u64, 0u64, 0u64)
            };

            let module = if profile.has_adjustor_thunks {
                let va = elf.alloc_ptrs(&[mod_name], rel);
                elf.alloc_u64s(&[3]);
                elf.alloc_ptrs(&[mod_methods], rel);
                elf.alloc_u64s(&[0]);
                elf.alloc_ptrs(&[0, mod_invokers], rel);
                elf.alloc_u64s(&[0]);
                elf.alloc_ptrs(&[0], rel);
                elf.alloc_u64s(&[rgctx_range_count]);
                elf.alloc_ptrs(&[rgctx_ranges], rel);
                elf.alloc_u64s(&[rgctx_count]);
                elf.alloc_ptrs(&[rgctxs, 0], rel);
                va
            } else {
                let va = elf.alloc_ptrs(&[mod_name], rel);
                elf.alloc_u64s(&[3]);
                elf.alloc_ptrs(&[mod_methods, mod_invokers], rel);
                elf.alloc_u64s(&[0]);
                elf.alloc_ptrs(&[0], rel);
                elf.alloc_u64s(&[rgctx_range_count]);
                elf.alloc_ptrs(&[rgctx_ranges], rel);
                elf.alloc_u64s(&[rgctx_count]);
                elf.alloc_ptrs(&[rgctxs, 0], rel);
                va
            };
            let modules_arr = elf.alloc_ptrs(&[module], rel);

            elf.alloc_u64s(&[0xdead_beef_cafe_babe; 4]);
            let code_reg_start = elf.alloc_u64s(&[opts.rev_pinvoke_count as u64]);
            elf.alloc_ptrs(&[rev_ptrs_arr], rel);
            elf.alloc_u64s(&[gen_ptrs_vec.len() as u64]);
            elf.alloc_ptrs(&[gen_ptrs_arr], rel);
            if profile.has_adjustor_thunks {
                elf.alloc_ptrs(&[adjustor_thunks_arr], rel);
                elf.alloc_u64s(&[opts.invoker_count as u64]);
                elf.alloc_ptrs(&[inv_ptrs_arr], rel);
            } else {
                elf.alloc_u64s(&[opts.invoker_count as u64]);
                elf.alloc_ptrs(&[inv_ptrs_arr], rel);
            }
            let written = (DATA_VA + elf.data.len() as u64) - code_reg_start;
            let pad_words = ((back - written) / 8) as usize;
            elf.alloc_u64s(&vec![0u64; pad_words]);
            elf.alloc_u64s(&[1]);
            elf.alloc_ptrs(&[modules_arr], rel);
        } else {
            let flat_methods = elf.alloc_ptrs(&[method_jump_va], rel);
            elf.alloc_u64s(&[1]);
            elf.alloc_ptrs(&[flat_methods], rel);
            elf.alloc_u64s(&[opts.rev_pinvoke_count as u64]);
            elf.alloc_ptrs(&[rev_ptrs_arr], rel);
            elf.alloc_u64s(&[gen_ptrs_vec.len() as u64]);
            elf.alloc_ptrs(&[gen_ptrs_arr], rel);
            elf.alloc_u64s(&[opts.invoker_count as u64]);
            elf.alloc_ptrs(&[inv_ptrs_arr], rel);
        }

        (
            elf.finish(),
            method_jump_va,
            generic_eval_va,
            generic_get_va,
        )
    }

    fn verify_index(profile: IndexProfile, opts: &IndexFixtureOpts) {
        let meta = build_index_metadata(profile);
        let (elf, method_jump_va, generic_eval_va, generic_get_va) = build_index_elf(profile, opts);
        let index = Index::build(&elf, &meta)
            .unwrap_or_else(|e| panic!("{}: Index::build failed: {e}", profile.name));

        assert_eq!(index.metadata_version, profile.version, "{}", profile.name);
        assert_eq!(index.assemblies.len(), 1, "{}", profile.name);
        assert_eq!(
            index.assemblies[0].name, "Assembly-CSharp",
            "{}",
            profile.name
        );

        // Types & fields (including pre-v27 vs v27+ Il2CppGenericClass)
        let player_idx = index.type_named("Game.Player").expect("Game.Player");
        let player = &index.types[player_idx as usize];
        assert_eq!(player.kind, Kind::Class, "{}", profile.name);
        assert_eq!(player.fields.len(), 2, "{}", profile.name);
        assert_eq!(player.fields[0].name, "hp");
        assert_eq!(player.fields[0].type_name, "int");
        assert_eq!(player.fields[0].offset, Some(0x10));
        assert_eq!(player.fields[0].shape, Shape::Integer(4));
        assert_eq!(player.fields[1].name, "box");
        assert_eq!(
            player.fields[1].type_name, "Box<Int32>",
            "{}: generic class field type",
            profile.name
        );
        assert_eq!(player.fields[1].offset, Some(0x18));
        assert_eq!(player.fields[1].shape, Shape::Other);

        let box_idx = index.type_named("Game.Box`1").expect("Game.Box`1");
        let box_ty = &index.types[box_idx as usize];
        assert_eq!(box_ty.kind, Kind::Struct, "{}", profile.name);
        assert!(box_ty.generic, "{}", profile.name);
        assert_eq!(box_ty.fields[0].type_name, "T");

        // Non-generic method: Jump(ref int val, int other = 42)
        let jump = &index.methods[0];
        assert_eq!(jump.name, "Jump", "{}", profile.name);
        assert_eq!(jump.address, Some(method_jump_va), "{}", profile.name);
        assert_eq!(
            jump.signature, "public int Jump(ref int val, int other = 42)",
            "{}: byref bit & default value",
            profile.name
        );
        assert!(!jump.return_by_ref, "{}", profile.name);
        assert_eq!(jump.parameters[0].shape, Shape::Pointer, "{}", profile.name);
        assert_eq!(
            jump.parameters[1].shape,
            Shape::Integer(4),
            "{}",
            profile.name
        );

        // Generic method: Eval<U> -> [Int32]
        let eval = &index.methods[1];
        assert_eq!(eval.name, "Eval", "{}", profile.name);
        assert_eq!(eval.address, None, "{}", profile.name);
        assert_eq!(eval.instances.len(), 1, "{}", profile.name);
        assert_eq!(
            eval.instances[0].address, generic_eval_va,
            "{}",
            profile.name
        );
        assert_eq!(eval.instances[0].arguments, "Int32", "{}", profile.name);

        // Method on generic type: Box<T>.Get -> [Int32]
        let get = &index.methods[2];
        assert_eq!(get.name, "Get", "{}", profile.name);
        assert_eq!(get.address, None, "{}", profile.name);
        if opts.generic_rows >= 2 {
            assert_eq!(get.instances.len(), 1, "{}", profile.name);
            assert_eq!(get.instances[0].address, generic_get_va, "{}", profile.name);
            assert_eq!(get.instances[0].arguments, "Int32", "{}", profile.name);
        }

        // Segment & length mapping
        assert_eq!(index.file_offset(method_jump_va), Some(TEXT_OFF + 0x10));
        assert_eq!(
            index.length(method_jump_va),
            generic_eval_va - method_jump_va
        );
    }

    #[test]
    fn builds_index_from_synthetic_elf_across_v24_v27_v29() {
        let opts = IndexFixtureOpts::default();
        for profile in INDEX_PROFILES {
            verify_index(profile, &opts);
        }
    }

    #[test]
    fn builds_index_with_disambiguation_edge_cases_and_relocations() {
        // v24.2 and v27.0 with 1 generic row (12B stride)
        for name in ["v24.2", "v27.0"] {
            let profile = INDEX_PROFILES.into_iter().find(|p| p.name == name).unwrap();
            verify_index(
                profile,
                &IndexFixtureOpts {
                    generic_rows: 1,
                    ..IndexFixtureOpts::default()
                },
            );
        }
        // v27.1 and v27.2 with VA-0 PT_LOAD and without module RGCTX
        for name in ["v27.1", "v27.2"] {
            let profile = INDEX_PROFILES.into_iter().find(|p| p.name == name).unwrap();
            verify_index(
                profile,
                &IndexFixtureOpts {
                    map_va_zero: true,
                    ..IndexFixtureOpts::default()
                },
            );
            verify_index(
                profile,
                &IndexFixtureOpts {
                    emit_module_rgctx: false,
                    ..IndexFixtureOpts::default()
                },
            );
        }
        // v29.0 and v29.1 with adjacent non-zero tables and DT_RELA relocations
        for name in ["v29.0", "v29.1"] {
            let profile = INDEX_PROFILES.into_iter().find(|p| p.name == name).unwrap();
            verify_index(
                profile,
                &IndexFixtureOpts {
                    generic_rows: 1,
                    rev_pinvoke_count: 1,
                    invoker_count: 1,
                    use_relocations: true,
                    ..IndexFixtureOpts::default()
                },
            );
        }
    }

    struct Elf32Builder {
        text: Vec<u8>,
        data: Vec<u8>,
        relocs: Vec<u32>,
    }

    impl Elf32Builder {
        fn new() -> Self {
            let mut text = Vec::with_capacity(0x200);
            for _ in 0..128 {
                text.extend_from_slice(&0xe12f_ff1eu32.to_le_bytes()); // bx lr
            }
            Self {
                text,
                data: Vec::new(),
                relocs: Vec::new(),
            }
        }

        fn align(&mut self, align: usize) {
            let rem = self.data.len() % align;
            if rem != 0 {
                self.data.resize(self.data.len() + (align - rem), 0);
            }
        }

        fn alloc_bytes(&mut self, bytes: &[u8], align: usize) -> u32 {
            self.align(align);
            let va = DATA_VA as u32 + self.data.len() as u32;
            self.data.extend_from_slice(bytes);
            va
        }

        fn alloc_cstr(&mut self, s: &str) -> u32 {
            let mut bytes = s.as_bytes().to_vec();
            bytes.push(0);
            self.alloc_bytes(&bytes, 1)
        }

        fn alloc_u32s(&mut self, vals: &[u32]) -> u32 {
            self.align(4);
            let va = DATA_VA as u32 + self.data.len() as u32;
            for &v in vals {
                self.data.extend_from_slice(&v.to_le_bytes());
            }
            va
        }

        fn alloc_ptrs(&mut self, vals: &[u32], relocate: bool) -> u32 {
            self.align(4);
            let va = DATA_VA as u32 + self.data.len() as u32;
            for (i, &v) in vals.iter().enumerate() {
                if relocate && v != 0 {
                    self.relocs.push(va + 4 * i as u32);
                }
                self.data.extend_from_slice(&v.to_le_bytes());
            }
            va
        }

        fn finish(mut self) -> Vec<u8> {
            let mut dynamic_va_sz = None;
            if !self.relocs.is_empty() {
                self.align(4);
                let rel_va = DATA_VA as u32 + self.data.len() as u32;
                let rel_sz = (self.relocs.len() * 8) as u32;
                for &slot in &self.relocs {
                    self.data.extend_from_slice(&slot.to_le_bytes());
                    self.data.extend_from_slice(&23u32.to_le_bytes()); // R_ARM_RELATIVE
                }
                self.align(4);
                let dyn_va = DATA_VA as u32 + self.data.len() as u32;
                for (tag, val) in [(17u32, rel_va), (18, rel_sz), (19, 8), (0, 0)] {
                    self.data.extend_from_slice(&tag.to_le_bytes());
                    self.data.extend_from_slice(&val.to_le_bytes());
                }
                dynamic_va_sz = Some((dyn_va, 32u32));
            }

            let total_size = DATA_OFF as usize + self.data.len().max(0x100);
            let mut out = vec![0u8; total_size];

            let mut phdrs: Vec<(u32, u32, u32, u32, u32)> = vec![
                (
                    1,
                    TEXT_OFF as u32,
                    TEXT_VA as u32,
                    self.text.len() as u32,
                    5,
                ),
                (
                    1,
                    DATA_OFF as u32,
                    DATA_VA as u32,
                    self.data.len() as u32,
                    6,
                ),
            ];
            if let Some((dyn_va, dyn_sz)) = dynamic_va_sz {
                phdrs.push((
                    2,
                    DATA_OFF as u32 + (dyn_va - DATA_VA as u32),
                    dyn_va,
                    dyn_sz,
                    6,
                ));
            }

            out[0..7].copy_from_slice(&[0x7f, b'E', b'L', b'F', 1, 1, 1]);
            out[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
            out[18..20].copy_from_slice(&40u16.to_le_bytes()); // EM_ARM
            out[20..24].copy_from_slice(&1u32.to_le_bytes());
            out[0x1c..0x20].copy_from_slice(&0x34u32.to_le_bytes()); // e_phoff
            out[0x28..0x2a].copy_from_slice(&52u16.to_le_bytes()); // e_ehsize
            out[0x2a..0x2c].copy_from_slice(&32u16.to_le_bytes()); // e_phentsize
            out[0x2c..0x2e].copy_from_slice(&(phdrs.len() as u16).to_le_bytes());

            for (i, &(p_type, p_off, p_vaddr, p_sz, p_flags)) in phdrs.iter().enumerate() {
                let at = 0x34 + i * 32;
                out[at..at + 4].copy_from_slice(&p_type.to_le_bytes());
                out[at + 4..at + 8].copy_from_slice(&p_off.to_le_bytes());
                out[at + 8..at + 12].copy_from_slice(&p_vaddr.to_le_bytes());
                out[at + 12..at + 16].copy_from_slice(&p_vaddr.to_le_bytes());
                out[at + 16..at + 20].copy_from_slice(&p_sz.to_le_bytes());
                out[at + 20..at + 24].copy_from_slice(&p_sz.to_le_bytes());
                out[at + 24..at + 28].copy_from_slice(&p_flags.to_le_bytes());
                out[at + 28..at + 32].copy_from_slice(&0x1000u32.to_le_bytes());
            }

            out[TEXT_OFF as usize..TEXT_OFF as usize + self.text.len()].copy_from_slice(&self.text);
            out[DATA_OFF as usize..DATA_OFF as usize + self.data.len()].copy_from_slice(&self.data);
            out
        }
    }

    fn build_index_elf32(profile: IndexProfile, use_relocations: bool) -> (Vec<u8>, u64, u64, u64) {
        let mut elf = Elf32Builder::new();
        let rel = use_relocations;

        // Mix Thumb (bit 0 set) and ARM (even) function pointers.
        let method_jump_va = (TEXT_VA + 0x10) as u32;
        let generic_eval_va = (TEXT_VA + 0x36) as u32; // 2-byte aligned Thumb function!
        let generic_get_va = (TEXT_VA + 0x80) as u32;
        let invoker_va = (TEXT_VA + 0xc0) as u32;
        let adjustor_va = (TEXT_VA + 0x100) as u32;

        let alloc_ty = |elf: &mut Elf32Builder, data: u32, data_is_ptr: bool, bits: u32| -> u32 {
            let va = elf.alloc_ptrs(&[data], rel && data_is_ptr);
            elf.alloc_u32s(&[bits]);
            va
        };

        let make_bits = |attrs: u16, k: u8, byref: bool, other_bit: bool, vt_flag: bool| -> u32 {
            let mut b = u32::from(attrs) | (u32::from(k) << 16);
            if profile.is_v27_2_plus {
                if byref {
                    b |= 1 << 29;
                }
                if other_bit {
                    b |= 1 << 30;
                }
                if vt_flag {
                    b |= 1 << 31;
                }
            } else {
                if byref {
                    b |= 1 << 30;
                }
                if other_bit {
                    b |= 1 << 29;
                }
            }
            b
        };

        let ty0 = alloc_ty(
            &mut elf,
            0,
            false,
            make_bits(0, T_CLASS, false, false, false),
        );
        let ty1 = alloc_ty(
            &mut elf,
            1,
            false,
            make_bits(0, T_VALUETYPE, false, false, true),
        );
        let ty2 = alloc_ty(&mut elf, 0, false, make_bits(0, T_I4, true, false, false));
        let ty3 = alloc_ty(&mut elf, 0, false, make_bits(0, T_I4, false, true, false));

        // GenericInst #0: [Int32]
        let inst0_argv = elf.alloc_ptrs(&[ty3], rel);
        let inst0 = elf.alloc_u32s(&[1]);
        elf.alloc_ptrs(&[inst0_argv], rel);

        let gc0 = if profile.version < 27 {
            let va = elf.alloc_u32s(&[1]);
            elf.alloc_ptrs(&[inst0, 0, 0], rel);
            va
        } else {
            elf.alloc_ptrs(&[ty1, inst0, 0, 0], rel)
        };
        let ty4 = alloc_ty(
            &mut elf,
            gc0,
            true,
            make_bits(0, T_GENERICINST, false, false, false),
        );
        let ty5 = alloc_ty(
            &mut elf,
            1,
            false,
            make_bits(0, T_MVAR, false, false, false),
        );
        let ty6 = alloc_ty(&mut elf, 0, false, make_bits(0, T_VAR, false, false, false));

        let types_arr = elf.alloc_ptrs(&[ty0, ty1, ty2, ty3, ty4, ty5, ty6], rel);
        let generic_classes_arr = elf.alloc_ptrs(&[gc0], rel);
        let generic_insts_arr = elf.alloc_ptrs(&[inst0], rel);
        let method_specs_arr = elf.alloc_u32s(&[1, NONE, 0, 2, 0, NONE]);

        let mut gmt_words = Vec::new();
        for row in 0..2u32 {
            gmt_words.push(row);
            gmt_words.push(row);
            gmt_words.push(0);
            if profile.has_adjustor_thunks {
                gmt_words.push(if row == 0 { NONE } else { 0 });
            }
        }
        let gmt_arr = elf.alloc_u32s(&gmt_words);

        // 32-bit object header is 8 bytes (`klass` + `monitor`)
        let fo_type0 = elf.alloc_u32s(&[0x08, 0x0c]);
        let fo_type1 = elf.alloc_u32s(&[0x08]);
        let field_offsets_arr = elf.alloc_ptrs(&[fo_type0, fo_type1], rel);

        let ts_type0 = elf.alloc_u32s(&[16, (-1i32) as u32, 4, 0]);
        let ts_type1 = elf.alloc_u32s(&[12, 4, 0, 0]);
        let type_sizes_arr = elf.alloc_ptrs(&[ts_type0, ts_type1], rel);

        // Il2CppMetadataRegistration (32-bit: 4B per field)
        {
            elf.alloc_u32s(&[1]); // +0
            elf.alloc_ptrs(&[generic_classes_arr], rel); // +4
            elf.alloc_u32s(&[1]); // +8
            elf.alloc_ptrs(&[generic_insts_arr], rel); // +12
            elf.alloc_u32s(&[2]); // +16
            elf.alloc_ptrs(&[gmt_arr], rel); // +20
            elf.alloc_u32s(&[7]); // +24
            elf.alloc_ptrs(&[types_arr], rel); // +28
            elf.alloc_u32s(&[2]); // +32
            elf.alloc_ptrs(&[method_specs_arr], rel); // +36
            elf.alloc_u32s(&[2]); // +40 fieldOffsetsCount
            elf.alloc_ptrs(&[field_offsets_arr], rel); // +44
            elf.alloc_u32s(&[2]); // +48 typeDefinitionsSizesCount
            elf.alloc_ptrs(&[type_sizes_arr], rel); // +52
            elf.alloc_u32s(&[0, 0]); // +56, +60
        }

        // Thumb bit 0 set on method_jump_va and generic_eval_va!
        let gen_ptrs_arr = elf.alloc_ptrs(&[generic_eval_va | 1, generic_get_va], rel);
        let inv_ptrs_arr = elf.alloc_ptrs(&[invoker_va], rel);
        let adjustor_thunks_arr = elf.alloc_ptrs(&[adjustor_va], rel);

        if let Some(back_64) = profile.code_reg_back {
            let back = (back_64 / 2) as u32;
            let mod_name = elf.alloc_cstr("Assembly-CSharp.dll");
            let mod_methods = elf.alloc_ptrs(&[method_jump_va | 1, 0, 0], rel);
            let mod_invokers = elf.alloc_u32s(&[0, 0, 0]);
            let ranges = elf.alloc_u32s(&[0x0600_0002, 0, 1]);
            let entries = if profile.is_v27_2_plus {
                let d0 = elf.alloc_u32s(&[4]);
                let va = elf.alloc_u32s(&[2]);
                elf.alloc_ptrs(&[d0], rel);
                va
            } else {
                elf.alloc_u32s(&[2, 4])
            };

            let module = if profile.has_adjustor_thunks {
                let va = elf.alloc_ptrs(&[mod_name], rel);
                elf.alloc_u32s(&[3]);
                elf.alloc_ptrs(&[mod_methods], rel);
                elf.alloc_u32s(&[0]);
                elf.alloc_ptrs(&[0, mod_invokers], rel);
                elf.alloc_u32s(&[0]);
                elf.alloc_ptrs(&[0], rel);
                elf.alloc_u32s(&[1]);
                elf.alloc_ptrs(&[ranges], rel);
                elf.alloc_u32s(&[1]);
                elf.alloc_ptrs(&[entries, 0], rel);
                va
            } else {
                let va = elf.alloc_ptrs(&[mod_name], rel);
                elf.alloc_u32s(&[3]);
                elf.alloc_ptrs(&[mod_methods, mod_invokers], rel);
                elf.alloc_u32s(&[0]);
                elf.alloc_ptrs(&[0], rel);
                elf.alloc_u32s(&[1]);
                elf.alloc_ptrs(&[ranges], rel);
                elf.alloc_u32s(&[1]);
                elf.alloc_ptrs(&[entries, 0], rel);
                va
            };
            let modules_arr = elf.alloc_ptrs(&[module], rel);

            elf.alloc_u32s(&[0xdead_beef; 4]);
            let code_reg_start = elf.alloc_u32s(&[0]);
            elf.alloc_ptrs(&[0], rel);
            elf.alloc_u32s(&[2]);
            elf.alloc_ptrs(&[gen_ptrs_arr], rel);
            if profile.has_adjustor_thunks {
                elf.alloc_ptrs(&[adjustor_thunks_arr], rel);
                elf.alloc_u32s(&[1]);
                elf.alloc_ptrs(&[inv_ptrs_arr], rel);
            } else {
                elf.alloc_u32s(&[1]);
                elf.alloc_ptrs(&[inv_ptrs_arr], rel);
            }
            let written = (DATA_VA as u32 + elf.data.len() as u32) - code_reg_start;
            let pad_words = ((back - written) / 4) as usize;
            elf.alloc_u32s(&vec![0u32; pad_words]);
            elf.alloc_u32s(&[1]);
            elf.alloc_ptrs(&[modules_arr], rel);
        } else {
            let flat_methods = elf.alloc_ptrs(&[method_jump_va | 1], rel);
            elf.alloc_u32s(&[1]);
            elf.alloc_ptrs(&[flat_methods], rel);
            elf.alloc_u32s(&[0]);
            elf.alloc_ptrs(&[0], rel);
            elf.alloc_u32s(&[2]);
            elf.alloc_ptrs(&[gen_ptrs_arr], rel);
            elf.alloc_u32s(&[1]);
            elf.alloc_ptrs(&[inv_ptrs_arr], rel);
        }

        (
            elf.finish(),
            u64::from(method_jump_va),
            u64::from(generic_eval_va),
            u64::from(generic_get_va),
        )
    }

    #[test]
    fn builds_index_from_synthetic_elf32_arm_across_v24_v27_v29_with_thumb_and_rel() {
        for use_relocations in [false, true] {
            for profile in INDEX_PROFILES {
                let meta = build_index_metadata(profile);
                let (elf, method_jump_va, generic_eval_va, generic_get_va) =
                    build_index_elf32(profile, use_relocations);
                let index = Index::build(&elf, &meta).unwrap_or_else(|e| {
                    panic!(
                        "{} (32-bit, rel={use_relocations}): Index::build failed: {e}",
                        profile.name
                    )
                });
                assert!(index.is_32bit());
                assert_eq!(index.pointer_size(), 4);
                assert_eq!(index.metadata_version, profile.version);

                let player_idx = index.type_named("Game.Player").expect("Game.Player");
                let player = &index.types[player_idx as usize];
                assert_eq!(player.fields[0].offset, Some(0x08));
                assert_eq!(player.fields[1].type_name, "Box<Int32>");
                assert_eq!(player.fields[1].offset, Some(0x0c));

                let jump = &index.methods[0];
                assert_eq!(jump.address, Some(method_jump_va));
                assert!(index.is_thumb(method_jump_va));
                assert_eq!(
                    jump.signature,
                    "public int Jump(ref int val, int other = 42)"
                );

                let eval = &index.methods[1];
                assert_eq!(eval.instances.len(), 1);
                assert_eq!(eval.instances[0].address, generic_eval_va);
                assert!(index.is_thumb(generic_eval_va));
                assert_eq!(eval.instances[0].arguments, "Int32");

                let get = &index.methods[2];
                assert_eq!(get.instances.len(), 1);
                assert_eq!(get.instances[0].address, generic_get_va);
                assert!(!index.is_thumb(generic_get_va));

                // Thumb bit stripped for file_offset and 2-byte aligned length
                assert_eq!(index.file_offset(method_jump_va), Some(TEXT_OFF + 0x10));
                assert_eq!(index.file_offset(method_jump_va | 1), Some(TEXT_OFF + 0x10));
                assert_eq!(
                    index.length(method_jump_va),
                    generic_eval_va - method_jump_va
                );
                assert_eq!(
                    index.length(generic_eval_va),
                    generic_get_va - generic_eval_va
                );
            }
        }
    }
}
