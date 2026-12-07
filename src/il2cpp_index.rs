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
    /// The struct it returns, when the declared return type is a type argument.
    pub(crate) return_type_def: Option<u32>,
}

pub(crate) struct Index {
    /// The `global-metadata.dat` version it was built from.
    pub(crate) metadata_version: u32,
    pub(crate) assemblies: Vec<Assembly>,
    pub(crate) types: Vec<TypeInfo>,
    pub(crate) methods: Vec<MethodInfo>,
    /// Every native function start the registration tables name, in address order.
    starts: Vec<u64>,
    code_end: Option<u64>,
    by_full_name: HashMap<String, Vec<u32>>,
    /// Loaded segments as (address, file offset, size).
    segments: Vec<(u64, u64, u64)>,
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
        self.image.pointer(self.types_table + 8 * u64::from(index))
    }

    fn signature(&self, pointer: u64) -> Option<Signature> {
        let bits = self.image.u32_at(pointer.checked_add(8)?)?;
        let kind = (bits >> 16) as u8;
        let data = match kind {
            T_PTR | T_SZARRAY | T_ARRAY | T_GENERICINST | T_FNPTR => self.image.pointer(pointer)?,
            _ => self.image.u64_at(pointer)?,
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
        let def = if self.metadata.version() < 27 {
            self.image.u32_at(class)?
        } else {
            let definition = self.signature(self.image.pointer(class)?)?;
            if !matches!(definition.kind, T_CLASS | T_VALUETYPE) {
                return None;
            }
            u32::try_from(definition.data).ok()?
        };
        let arguments = self.generic_arguments(self.image.pointer(class + 8)?)?;
        Some((def, arguments))
    }

    fn generic_arguments(&self, instance: u64) -> Option<Vec<u64>> {
        if instance == 0 {
            return Some(Vec::new());
        }
        let count = u64::from(self.image.u32_at(instance)?);
        if count > 64 {
            return None;
        }
        let list = self.image.pointer(instance + 8)?;
        (0..count)
            .map(|index| self.image.pointer(list + 8 * index))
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
                    .bytes(signature.data + 8, 1)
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
            Constant::Char(value) => format!("'{}'", char::from_u32(u32::from(value))?),
            Constant::Integer(value) => value.to_string(),
            Constant::Unsigned(value) => value.to_string(),
            Constant::Single(value) => value.to_string(),
            Constant::Double(value) => value.to_string(),
            Constant::Text(value) => format!("\"{value}\""),
        })
    }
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

fn find_registration(image: &Image<'_>, metadata: &Metadata<'_>) -> Result<Registration> {
    let mut modules = HashMap::new();
    let mut module_addrs = Vec::new();
    let mut method_pointers = None;
    let generic_candidates: Vec<(u64, u64)>;

    if metadata.has_code_gen_modules() {
        let image_names: HashSet<&str> = (0..metadata.image_count())
            .filter_map(|index| Some(metadata.image(index)?.name))
            .collect();
        // Il2CppCodeRegistration ends with the module count and the module array.
        let mut code = None;
        for slot in image.words_equal(metadata.image_count() as u64) {
            let Some(array) = image.pointer(slot + 8) else {
                continue;
            };
            let found_modules: Option<Vec<(String, (u64, u64), u64)>> = (0..metadata.image_count()
                as u64)
                .map(|index| {
                    let module = image.pointer(array + 8 * index)?;
                    let name = image.c_string(image.pointer(module)?)?;
                    if !image_names.contains(name) {
                        return None;
                    }
                    let count = image.u64_at(module + 8)?;
                    let pointers = image.pointer(module + 16)?;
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
                .map(|(n, p, _)| (n.clone(), *p))
                .collect();
            if map.len() != image_names.len() {
                continue;
            }
            let addrs: Vec<u64> = found_modules.iter().map(|(_, _, m)| *m).collect();
            let generic: Vec<(u64, u64)> = [120u64, 112, 104, 96]
                .iter()
                .filter_map(|&back| {
                    let base = slot.checked_sub(back)?;
                    Some((image.pointer(base + 24)?, image.u64_at(base + 16)?))
                })
                .collect();
            if code.replace((map, addrs, generic)).is_some() {
                return Err("The library has more than one IL2CPP code registration".into());
            }
        }
        let (map, addrs, cands) =
            code.ok_or("Could not find the IL2CPP code registration for this metadata")?;
        modules = map;
        module_addrs = addrs;
        generic_candidates = cands;
    } else {
        // v24.0 / v24.1: flat methodPointers at +0/+8, genericMethodPointers at +32/+40.
        let max_method_idx = (0..metadata.method_count())
            .filter_map(|i| metadata.method(i))
            .filter(|m| m.method_index != NONE)
            .map(|m| m.method_index)
            .max();
        let expected_count = max_method_idx.map_or(0, |m| u64::from(m) + 1);
        let mut code = None;
        for slot in image.words_equal(expected_count) {
            let Some(ptrs) = image.pointer(slot + 8) else {
                continue;
            };
            let (Some(gen_count), Some(gen_ptrs)) =
                (image.u64_at(slot + 32), image.pointer(slot + 40))
            else {
                continue;
            };
            let sample_ok = (0..expected_count.min(8))
                .all(|i| image.u64_at(ptrs + 8 * i).is_some())
                && (expected_count == 0 || image.u64_at(ptrs + 8 * (expected_count - 1)).is_some());
            if !sample_ok || gen_count >= (1 << 24) {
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
        generic_candidates = vec![g_ptrs];
    }

    // Il2CppMetadataRegistration holds the type count twice in a row: once for the
    // field offset table and once for the type size table.
    let type_count = metadata.type_count() as u64;
    let mut registration = None;
    for slot in image.words_equal(type_count) {
        let (Some(base), Some(sizes_count)) = (slot.checked_sub(80), image.u64_at(slot + 16))
        else {
            continue;
        };
        if sizes_count != type_count {
            continue;
        }
        let read = |field: u64| {
            Some((
                image.pointer(base + field + 8)?,
                image.u64_at(base + field)?,
            ))
        };
        let (Some(generic_instances), Some(generic_table), Some(types), Some(method_specs)) =
            (read(16), read(32), read(48), read(64))
        else {
            continue;
        };
        let Some(field_offsets) = image.pointer(slot + 8) else {
            continue;
        };
        // The first type must be a readable Il2CppType.
        if types.1 == 0
            || image
                .pointer(types.0)
                .and_then(|first| image.u32_at(first + 8))
                .is_none()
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
    let stride_candidates: &[u64] = if metadata.version() >= 29 {
        &[16]
    } else if !metadata.has_code_gen_modules() {
        &[12]
    } else {
        &[16, 12]
    };
    let mut chosen = None;
    for &stride in stride_candidates {
        let mut valid = true;
        let mut needed = 0u64;
        for index in 0..generic_table.1 {
            let Some(spec) = image.u32_at(generic_table.0 + stride * index) else {
                valid = false;
                break;
            };
            let Some(pointer) = image.u32_at(generic_table.0 + stride * index + 4) else {
                valid = false;
                break;
            };
            if u64::from(spec) >= method_specs.1 {
                valid = false;
                break;
            }
            needed = needed.max(u64::from(pointer) + 1);
        }
        if !valid {
            continue;
        }
        if let Some(pair) = generic_candidates
            .iter()
            .copied()
            .filter(|&(_, count)| count >= needed && count < 1 << 24)
            .min_by_key(|&(_, count)| count)
        {
            chosen = Some((stride, pair));
            break;
        }
    }
    let (generic_table_stride, generic_pointers) =
        chosen.ok_or("Could not find the IL2CPP generic method pointers")?;

    let is_v27_2_plus = if metadata.version() >= 29 {
        true
    } else if metadata.version() < 27 || generic_table_stride == 12 {
        false
    } else {
        let mut detected = None;
        for &module in &module_addrs {
            let (Some(count), Some(entries)) =
                (image.u64_at(module + 80), image.pointer(module + 88))
            else {
                continue;
            };
            if count == 0 {
                continue;
            }
            detected = Some(
                image
                    .pointer(entries + 8)
                    .and_then(|d| image.u32_at(d))
                    .is_some(),
            );
            break;
        }
        detected.unwrap_or_else(|| {
            (0..types.1.min(2048)).any(|i| {
                image
                    .pointer(types.0 + 8 * i)
                    .and_then(|p| image.u32_at(p + 8))
                    .is_some_and(|bits| ((bits >> 16) as u8) == T_VALUETYPE && (bits >> 31) != 0)
            })
        })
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

        let mut starts: Vec<u64> = Vec::new();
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

            let offsets = image.pointer(registration.field_offsets + 8 * index as u64);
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
                        .then(|| image.pointer(flat_ptrs + 8 * u64::from(method.method_index)))
                        .flatten()
                        .filter(|&address| image.is_code(address))
                } else {
                    let rid = u64::from(method.token & 0x00ff_ffff);
                    (rid != 0 && rid <= pointer_count)
                        .then(|| image.pointer(pointers + 8 * (rid - 1)))
                        .flatten()
                        .filter(|&address| image.is_code(address))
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
                .pointer(generic_pointers + 8 * index)
                .filter(|&address| image.is_code(address))
            {
                starts.push(address);
            }
        }
        let (table, table_count) = registration.generic_table;
        let (specs, spec_count) = registration.method_specs;
        let (instances, instance_count) = registration.generic_instances;
        let mut seen: HashSet<(u32, u64)> = HashSet::new();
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
                .pointer(generic_pointers + 8 * u64::from(pointer_index))
                .filter(|&address| image.is_code(address))
            else {
                continue;
            };
            let Some(method) = methods.get_mut(definition as usize) else {
                continue;
            };
            if method.address.is_some() || !seen.insert((definition, address)) {
                continue;
            }
            let [class_arguments, method_arguments] =
                [class_instance, method_instance].map(|instance| {
                    if instance == NONE || u64::from(instance) >= instance_count {
                        return Vec::new();
                    }
                    image
                        .pointer(instances + 8 * u64::from(instance))
                        .and_then(|pointer| builder.generic_arguments(pointer))
                        .unwrap_or_default()
                });
            let arguments: Vec<_> = class_arguments
                .iter()
                .chain(&method_arguments)
                .map(|&argument| builder.type_name(argument, false, 0))
                .collect();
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
            method.instances.push(Instance {
                address,
                arguments: arguments.join(", "),
                return_type_def,
            });
        }
        for method in &mut methods {
            method.instances.sort_by_key(|instance| instance.address);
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
            assemblies,
            types,
            methods,
            starts,
            code_end,
            by_full_name,
            segments: image.segments(),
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
            metadata_version: 31,
            assemblies: vec![Assembly {
                name: "Assembly-CSharp".to_owned(),
                types: 0..types.len(),
            }],
            types,
            methods,
            code_end: starts.last().map(|last| last + 64),
            starts,
            by_full_name,
            segments: vec![(0x1000, 0x800, 0x10_0000)],
        }
    }

    pub(crate) fn file_offset(&self, address: u64) -> Option<u64> {
        self.segments.iter().find_map(|&(start, offset, size)| {
            let delta = address.checked_sub(start)?;
            (delta < size).then(|| offset + delta)
        })
    }

    /// Bytes up to the next native function the registration tables name, or 0 when unknown.
    pub(crate) fn length(&self, address: u64) -> u64 {
        let next = self.starts.partition_point(|&start| start <= address);
        let end = self.starts.get(next).copied().or(self.code_end);
        end.and_then(|end| end.checked_sub(address))
            .filter(|&length| (4..=MAX_METHOD_BYTES).contains(&length) && length.is_multiple_of(4))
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
}
