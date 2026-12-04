//! The registration tables inside `libil2cpp.so`: the `Il2CppType` table,
//! generic instances, method specs, field offsets and the native code of
//! every method.

use crate::Result;
use crate::image::Image;
use crate::metadata::{Metadata, NONE};
use fathom_cil::det::{HashMap, HashSet};

/// IL2CPP_TYPE_* element kinds, which are ECMA-335 element types.
pub mod kind {
    pub const VOID: u8 = 0x01;
    pub const BOOLEAN: u8 = 0x02;
    pub const CHAR: u8 = 0x03;
    pub const I1: u8 = 0x04;
    pub const U1: u8 = 0x05;
    pub const I2: u8 = 0x06;
    pub const U2: u8 = 0x07;
    pub const I4: u8 = 0x08;
    pub const U4: u8 = 0x09;
    pub const I8: u8 = 0x0a;
    pub const U8: u8 = 0x0b;
    pub const R4: u8 = 0x0c;
    pub const R8: u8 = 0x0d;
    pub const STRING: u8 = 0x0e;
    pub const PTR: u8 = 0x0f;
    pub const VALUETYPE: u8 = 0x11;
    pub const CLASS: u8 = 0x12;
    pub const VAR: u8 = 0x13;
    pub const ARRAY: u8 = 0x14;
    pub const GENERICINST: u8 = 0x15;
    pub const TYPEDBYREF: u8 = 0x16;
    pub const I: u8 = 0x18;
    pub const U: u8 = 0x19;
    pub const FNPTR: u8 = 0x1b;
    pub const OBJECT: u8 = 0x1c;
    pub const SZARRAY: u8 = 0x1d;
    pub const MVAR: u8 = 0x1e;
}

/// A decoded `Il2CppType`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Ty {
    /// A primitive, by element kind (`kind::BOOLEAN` and so on, `OBJECT`,
    /// `STRING`, `I`, `U`, `VOID`, `TYPEDBYREF`).
    Primitive(u8),
    /// A type definition used as a class or a value type.
    Def {
        def: u32,
        value_type: bool,
    },
    /// A generic type definition with arguments.
    GenericInst {
        def: u32,
        value_type: bool,
        args: Vec<Ty>,
    },
    /// A type's generic parameter, by its number.
    Var(u16),
    /// A method's generic parameter, by its number.
    MVar(u16),
    Ptr(Box<Ty>),
    SzArray(Box<Ty>),
    Array(Box<Ty>, u8),
    /// A function pointer, which the metadata does not describe.
    FnPtr,
    Unknown,
}

/// An `Il2CppType` with the flags it carries.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TypeUse {
    pub ty: Ty,
    pub by_ref: bool,
    /// Field or parameter attributes.
    pub attrs: u16,
}

/// A method spec: a method definition with class and method type arguments.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MethodSpec {
    pub method: u32,
    pub class_args: Vec<Ty>,
    pub method_args: Vec<Ty>,
}

pub struct Registration<'a> {
    pub image: &'a Image<'a>,
    metadata: &'a Metadata<'a>,
    /// Image name to (method pointer array, count, Il2CppCodeGenModule).
    modules: HashMap<String, (u64, u64, u64)>,
    pub generic_method_pointers: (u64, u64),
    types: (u64, u64),
    field_offsets: (u64, u64),
    type_sizes: (u64, u64),
    method_specs: (u64, u64),
    generic_instances: (u64, u64),
    generic_method_table: (u64, u64),
    /// Type definition of each Il2CppType address, for generic class definitions.
    definitions: HashMap<u64, (u32, bool)>,
}

impl<'a> Registration<'a> {
    pub fn find(image: &'a Image<'a>, metadata: &'a Metadata<'a>) -> Result<Self> {
        let image_names: HashSet<&str> = (0..metadata.image_count())
            .filter_map(|i| Some(metadata.image(i)?.name))
            .collect();
        // Il2CppCodeRegistration ends with the module count and the module array.
        let mut code = None;
        for slot in image.words_equal(u64::from(metadata.image_count())) {
            let Some(array) = image.pointer(slot + 8) else {
                continue;
            };
            let modules: Option<HashMap<String, (u64, u64, u64)>> =
                (0..u64::from(metadata.image_count()))
                    .map(|i| {
                        let module = image.pointer(array + 8 * i)?;
                        let name = image.c_string(image.pointer(module)?)?;
                        if !image_names.contains(name) {
                            return None;
                        }
                        let count = image.u64_at(module + 8)?;
                        let pointers = image.pointer(module + 16)?;
                        Some((name.to_owned(), (pointers, count, module)))
                    })
                    .collect();
            let Some(modules) = modules.filter(|m| m.len() == image_names.len()) else {
                continue;
            };
            // The fields between the generic method pointers and the
            // module count differ between versions (later ones have two
            // more tables of unresolved call stubs): both are candidates
            // until the metadata registration says how many generic method
            // pointers there are.
            let generic: Vec<(u64, u64)> = [120u64, 104]
                .iter()
                .filter_map(|&back| {
                    let base = slot.checked_sub(back)?;
                    Some((image.pointer(base + 24)?, image.u64_at(base + 16)?))
                })
                .collect();
            if code.replace((modules, generic)).is_some() {
                return Err("The library has more than one IL2CPP code registration".into());
            }
        }
        let (modules, generic_candidates) =
            code.ok_or("Could not find the IL2CPP code registration for this metadata")?;

        // Il2CppMetadataRegistration holds the type definition count twice in
        // a row: for the field offset table and for the type size table.
        let type_count = u64::from(metadata.type_count());
        let mut found = None;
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
            let (
                Some(generic_instances),
                Some(generic_method_table),
                Some(types),
                Some(method_specs),
            ) = (read(16), read(32), read(48), read(64))
            else {
                continue;
            };
            let (Some(field_offsets), Some(type_sizes)) = (read(80), read(96)) else {
                continue;
            };
            if types.1 == 0
                || image
                    .pointer(types.0)
                    .and_then(|first| image.u32_at(first + 8))
                    .is_none()
            {
                continue;
            }
            if found
                .replace((
                    generic_instances,
                    generic_method_table,
                    types,
                    method_specs,
                    field_offsets,
                    type_sizes,
                ))
                .is_some()
            {
                return Err("The library has more than one IL2CPP metadata registration".into());
            }
        }
        let (
            generic_instances,
            generic_method_table,
            types,
            method_specs,
            field_offsets,
            type_sizes,
        ) = found.ok_or("Could not find the IL2CPP metadata registration for this metadata")?;
        // The generic method table indexes the pointers: the candidate
        // that has all of them.
        let needed = (0..generic_method_table.1)
            .filter_map(|i| image.u32_at(generic_method_table.0 + 16 * i + 4))
            .map(|p| u64::from(p) + 1)
            .max()
            .unwrap_or(0);
        let generic_method_pointers = generic_candidates
            .into_iter()
            .filter(|&(_, count)| count >= needed && count < 1 << 24)
            .min_by_key(|&(_, count)| count)
            .ok_or("Could not find the IL2CPP generic method pointers")?;
        let mut registration = Self {
            image,
            metadata,
            modules,
            generic_method_pointers,
            types,
            field_offsets,
            type_sizes,
            method_specs,
            generic_instances,
            generic_method_table,
            definitions: HashMap::default(),
        };
        let mut definitions = HashMap::default();
        for index in 0..types.1.min(u64::from(u32::MAX)) as u32 {
            if let Some(pointer) = registration.type_pointer(index)
                && let Some((kind, data, _, _)) = registration.raw(pointer)
                && matches!(kind, kind::CLASS | kind::VALUETYPE)
            {
                definitions.insert(pointer, (data as u32, kind == kind::VALUETYPE));
            }
        }
        registration.definitions = definitions;
        Ok(registration)
    }

    pub fn type_count(&self) -> u32 {
        self.types.1 as u32
    }

    fn type_pointer(&self, index: u32) -> Option<u64> {
        if u64::from(index) >= self.types.1 {
            return None;
        }
        self.image.pointer(self.types.0 + 8 * u64::from(index))
    }

    /// (kind, data, attrs, by_ref) of the Il2CppType at `pointer`.
    fn raw(&self, pointer: u64) -> Option<(u8, u64, u16, bool)> {
        let bits = self.image.u32_at(pointer.checked_add(8)?)?;
        let kind = (bits >> 16) as u8;
        let data = match kind {
            kind::PTR | kind::SZARRAY | kind::ARRAY | kind::GENERICINST | kind::FNPTR => {
                self.image.pointer(pointer)?
            }
            _ => self.image.u64_at(pointer)?,
        };
        Some((kind, data, bits as u16, bits >> 29 & 1 != 0))
    }

    /// The Il2CppType with index `index`.
    pub fn type_use(&self, index: u32) -> TypeUse {
        match self
            .type_pointer(index)
            .and_then(|p| self.raw(p).map(|r| (p, r)))
        {
            Some((pointer, (_, _, attrs, by_ref))) => TypeUse {
                ty: self.ty_at(pointer, 0),
                by_ref,
                attrs,
            },
            None => TypeUse {
                ty: Ty::Unknown,
                by_ref: false,
                attrs: 0,
            },
        }
    }

    pub fn ty(&self, index: u32) -> Ty {
        self.type_use(index).ty
    }

    fn ty_at(&self, pointer: u64, depth: u32) -> Ty {
        if depth > 32 {
            return Ty::Unknown;
        }
        let Some((k, data, _, _)) = self.raw(pointer) else {
            return Ty::Unknown;
        };
        match k {
            kind::VOID..=kind::STRING | kind::TYPEDBYREF | kind::I | kind::U | kind::OBJECT => {
                Ty::Primitive(k)
            }
            kind::CLASS | kind::VALUETYPE => Ty::Def {
                def: data as u32,
                value_type: k == kind::VALUETYPE,
            },
            kind::VAR | kind::MVAR => {
                let number = self
                    .metadata
                    .generic_parameter(data as u32)
                    .map_or(0, |p| p.number);
                if k == kind::VAR {
                    Ty::Var(number)
                } else {
                    Ty::MVar(number)
                }
            }
            kind::PTR => Ty::Ptr(Box::new(self.ty_at(data, depth + 1))),
            kind::SZARRAY => Ty::SzArray(Box::new(self.ty_at(data, depth + 1))),
            kind::ARRAY => {
                let element = self
                    .image
                    .pointer(data)
                    .map_or(Ty::Unknown, |e| self.ty_at(e, depth + 1));
                let rank = self.image.bytes(data + 8, 1).map_or(1, |b| b[0].max(1));
                Ty::Array(Box::new(element), rank)
            }
            kind::GENERICINST => self.generic_class(data, depth).unwrap_or(Ty::Unknown),
            kind::FNPTR => Ty::FnPtr,
            _ => Ty::Unknown,
        }
    }

    /// An `Il2CppGenericClass`: its definition and the class instance.
    fn generic_class(&self, class: u64, depth: u32) -> Option<Ty> {
        let definition = self.image.pointer(class)?;
        let (def, value_type) = match self.definitions.get(&definition) {
            Some(&found) => found,
            None => {
                let (k, data, _, _) = self.raw(definition)?;
                if !matches!(k, kind::CLASS | kind::VALUETYPE) {
                    return None;
                }
                (data as u32, k == kind::VALUETYPE)
            }
        };
        let args = self.generic_inst(self.image.pointer(class + 8)?, depth)?;
        Some(Ty::GenericInst {
            def,
            value_type,
            args,
        })
    }

    /// The arguments of an `Il2CppGenericInst`.
    fn generic_inst(&self, instance: u64, depth: u32) -> Option<Vec<Ty>> {
        if instance == 0 {
            return Some(Vec::new());
        }
        let count = u64::from(self.image.u32_at(instance)?);
        if count > 64 {
            return None;
        }
        let list = self.image.pointer(instance + 8)?;
        (0..count)
            .map(|i| Some(self.ty_at(self.image.pointer(list + 8 * i)?, depth + 1)))
            .collect()
    }

    pub fn generic_instance(&self, index: u32) -> Option<Vec<Ty>> {
        if u64::from(index) >= self.generic_instances.1 {
            return None;
        }
        self.generic_inst(
            self.image
                .pointer(self.generic_instances.0 + 8 * u64::from(index))?,
            0,
        )
    }

    pub fn method_spec_count(&self) -> u32 {
        self.method_specs.1 as u32
    }

    pub fn method_spec(&self, index: u32) -> Option<MethodSpec> {
        if u64::from(index) >= self.method_specs.1 {
            return None;
        }
        let at = self.method_specs.0 + 12 * u64::from(index);
        let method = self.image.u32_at(at)?;
        let class = self.image.u32_at(at + 4)?;
        let method_inst = self.image.u32_at(at + 8)?;
        let args = |i: u32| {
            if i == NONE {
                Some(Vec::new())
            } else {
                self.generic_instance(i)
            }
        };
        Some(MethodSpec {
            method,
            class_args: args(class)?,
            method_args: args(method_inst)?,
        })
    }

    /// The offsets of a type's fields, in field order: from the start of the
    /// object for classes, and of the boxed value for value types.
    pub fn field_offset(&self, type_index: u32, field: u32) -> Option<i32> {
        if u64::from(type_index) >= self.field_offsets.1 {
            return None;
        }
        let list = self
            .image
            .pointer(self.field_offsets.0 + 8 * u64::from(type_index))?;
        if list == 0 {
            return None;
        }
        Some(self.image.u32_at(list + 4 * u64::from(field))? as i32)
    }

    /// (instance size, native size, static fields size, thread static size)
    /// of a type definition.
    pub fn type_size(&self, type_index: u32) -> Option<(u32, i32, u32, u32)> {
        if u64::from(type_index) >= self.type_sizes.1 {
            return None;
        }
        let at = self
            .image
            .pointer(self.type_sizes.0 + 8 * u64::from(type_index))?;
        Some((
            self.image.u32_at(at)?,
            self.image.u32_at(at + 4)? as i32,
            self.image.u32_at(at + 8)?,
            self.image.u32_at(at + 12)?,
        ))
    }

    /// The native code of a method definition, by its image and token.
    pub fn method_pointer(&self, image_name: &str, token: u32) -> Option<u64> {
        let &(pointers, count, _) = self.modules.get(image_name)?;
        let rid = u64::from(token & 0x00ff_ffff);
        if rid == 0 || rid > count {
            return None;
        }
        self.image
            .pointer(pointers + 8 * (rid - 1))
            .filter(|&p| p != 0)
    }

    /// The runtime generic context a method's shared code reads from its
    /// MethodInfo (or its class): the code generator's `Il2CppRGCTXDefinition`
    /// entries for the method token, as (kind, index). Kinds: 1 a type, 2
    /// a class (both by Il2CppType index), 3 a method (by method spec
    /// index), 4 an array class, 5 a constrained call.
    pub fn rgctx(&self, image_name: &str, token: u32) -> Vec<(i32, u32)> {
        let Some(&(_, _, module)) = self.modules.get(image_name) else {
            return Vec::new();
        };
        let (Some(range_count), Some(ranges), Some(count), Some(entries)) = (
            self.image.u64_at(module + 64),
            self.image.pointer(module + 72),
            self.image.u64_at(module + 80),
            self.image.pointer(module + 88),
        ) else {
            return Vec::new();
        };
        let mut out = Vec::new();
        for r in 0..range_count.min(1 << 20) {
            let at = ranges + 12 * r;
            if self.image.u32_at(at) != Some(token) {
                continue;
            }
            let (Some(start), Some(length)) =
                (self.image.u32_at(at + 4), self.image.u32_at(at + 8))
            else {
                break;
            };
            for i in u64::from(start)..u64::from(start) + u64::from(length) {
                if i >= count {
                    break;
                }
                let entry = entries + 16 * i;
                let kind = self.image.u32_at(entry).map_or(0, |k| k as i32);
                let data = self
                    .image
                    .pointer(entry + 8)
                    .and_then(|d| self.image.u32_at(d))
                    .unwrap_or(u32::MAX);
                out.push((kind, data));
            }
            break;
        }
        out
    }

    /// (method spec index, native code) of every compiled generic method
    /// instance.
    pub fn generic_method_bodies(&self) -> Vec<(u32, u64)> {
        let mut out = Vec::new();
        for i in 0..self.generic_method_table.1 {
            let at = self.generic_method_table.0 + 16 * i;
            let (Some(spec), Some(pointer_index)) =
                (self.image.u32_at(at), self.image.u32_at(at + 4))
            else {
                continue;
            };
            if u64::from(pointer_index) >= self.generic_method_pointers.1 {
                continue;
            }
            if let Some(pointer) = self
                .image
                .pointer(self.generic_method_pointers.0 + 8 * u64::from(pointer_index))
                .filter(|&p| p != 0)
            {
                out.push((spec, pointer));
            }
        }
        out
    }
}
