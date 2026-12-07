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
    /// Image name to (method pointer array, count, Il2CppCodeGenModule) for v24.2+.
    modules: HashMap<String, (u64, u64, u64)>,
    /// Flat `methodPointers` array for v24.0/v24.1 (`!has_code_gen_modules`).
    method_pointers: Option<(u64, u64)>,
    /// `(image_name, method_token) -> method_index` for v24.0/v24.1.
    v24_method_indices: HashMap<(String, u32), u32>,
    /// `(image_name, token) -> (rgctx_start, rgctx_count)` for v24.0/v24.1.
    v24_rgctx: HashMap<(String, u32), (u32, u32)>,
    /// Whether `Il2CppGenericMethodIndices` and `Il2CppCodeGenModule` include
    /// adjustor thunks (`v24.5`, `v27.1+`).
    has_adjustor_thunks: bool,
    /// Whether `Il2CppType` uses the v27.2+ bitfield (`byref` at bit 29) and
    /// `Il2CppRGCTXDefinition` uses 16-byte pointer-indirect entries.
    is_v27_2_plus: bool,
    /// Pre-v27 `metadataUsages[dest]` virtual address -> `encoded_source_index`.
    usage_by_addr: HashMap<u64, u32>,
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
        let mut modules = HashMap::default();
        let mut method_pointers = None;
        let mut v24_method_indices = HashMap::default();
        let mut v24_rgctx = HashMap::default();
        let generic_candidates: Vec<(u64, u64)>;

        if metadata.has_code_gen_modules() {
            let image_names: HashSet<&str> = (0..metadata.image_count())
                .filter_map(|i| Some(metadata.image(i)?.name))
                .collect();
            // Il2CppCodeRegistration ends with the module count and the module array.
            let mut code = None;
            for slot in image.words_equal(u64::from(metadata.image_count())) {
                let Some(array) = image.pointer(slot + 8) else {
                    continue;
                };
                let found_modules: Option<HashMap<String, (u64, u64, u64)>> =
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
                let Some(found_modules) = found_modules.filter(|m| m.len() == image_names.len())
                else {
                    continue;
                };
                // Offset from `codeGenModulesCount` (`slot`) back to
                // `genericMethodPointersCount` (`base + 16`):
                //   v24.2: 80 (back=96)
                //   v24.3/24.4: 96 (back=112)
                //   v24.5: 104 (back=120)
                //   v27.0: 80 (back=96)
                //   v27.1/27.2/29.0: 88 (back=104)
                //   v29.1/31/39: 104 (back=120)
                let generic: Vec<(u64, u64)> = [120u64, 112, 104, 96]
                    .iter()
                    .filter_map(|&back| {
                        let base = slot.checked_sub(back)?;
                        Some((image.pointer(base + 24)?, image.u64_at(base + 16)?))
                    })
                    .collect();
                if code.replace((found_modules, generic)).is_some() {
                    return Err("The library has more than one IL2CPP code registration".into());
                }
            }
            let (found_modules, cands) =
                code.ok_or("Could not find the IL2CPP code registration for this metadata")?;
            modules = found_modules;
            generic_candidates = cands;
        } else {
            // v24.0 / v24.1: Il2CppCodeRegistration starts with
            // `(methodPointersCount, methodPointers)` and has
            // `(genericMethodPointersCount, genericMethodPointers)` at +32/+40.
            let mut max_method_idx: Option<u32> = None;
            for img_i in 0..metadata.image_count() {
                let Some(img) = metadata.image(img_i) else {
                    continue;
                };
                for t in img.type_start..img.type_start + img.type_count {
                    let Some(td) = metadata.type_def(t) else {
                        continue;
                    };
                    if td.rgctx_count > 0 && td.rgctx_start != NONE {
                        v24_rgctx.insert(
                            (img.name.to_owned(), td.token),
                            (td.rgctx_start, td.rgctx_count),
                        );
                    }
                    for m in td.method_start..td.method_start + u32::from(td.method_count) {
                        let Some(md) = metadata.method(m) else {
                            continue;
                        };
                        if md.method_index != NONE {
                            max_method_idx = Some(
                                max_method_idx
                                    .map_or(md.method_index, |cur| cur.max(md.method_index)),
                            );
                            v24_method_indices
                                .insert((img.name.to_owned(), md.token), md.method_index);
                        }
                        if md.rgctx_count > 0 && md.rgctx_start != NONE {
                            v24_rgctx.insert(
                                (img.name.to_owned(), md.token),
                                (md.rgctx_start, md.rgctx_count),
                            );
                        }
                    }
                }
            }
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
                // Sanity-check that the method pointer table is readable across its extent.
                let sample_ok = (0..expected_count.min(8))
                    .all(|i| image.u64_at(ptrs + 8 * i).is_some())
                    && (expected_count == 0
                        || image.u64_at(ptrs + 8 * (expected_count - 1)).is_some());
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
            let metadata_usages = if metadata.version < 27 {
                read(112)
            } else {
                None
            };
            if found
                .replace((
                    generic_instances,
                    generic_method_table,
                    types,
                    method_specs,
                    field_offsets,
                    type_sizes,
                    metadata_usages,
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
            metadata_usages,
        ) = found.ok_or("Could not find the IL2CPP metadata registration for this metadata")?;

        // Detect `Il2CppGenericMethodFunctionsDefinitions` row stride (16B with
        // `adjustorThunk` in v24.5 and v27.1+, 12B in v24.0–24.4 and v27.0) and
        // select the matching `genericMethodPointers` candidate.
        let stride_candidates: &[u64] = if metadata.version >= 29 {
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
            for i in 0..generic_method_table.1 {
                let Some(spec) = image.u32_at(generic_method_table.0 + stride * i) else {
                    valid = false;
                    break;
                };
                let Some(ptr_idx) = image.u32_at(generic_method_table.0 + stride * i + 4) else {
                    valid = false;
                    break;
                };
                if u64::from(spec) >= method_specs.1 {
                    valid = false;
                    break;
                }
                needed = needed.max(u64::from(ptr_idx) + 1);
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
                chosen = Some((stride == 16, pair));
                break;
            }
        }
        let (has_adjustor_thunks, generic_method_pointers) =
            chosen.ok_or("Could not find the IL2CPP generic method pointers")?;

        // Detect v27.2+ (`Il2CppType.byref` at bit 29 and 16-byte pointer-indirect
        // `Il2CppRGCTXDefinition`).
        let is_v27_2_plus = if metadata.version >= 29 {
            true
        } else if metadata.version < 27 || !has_adjustor_thunks {
            false
        } else {
            // v27.1 vs v27.2: inspect the first non-empty module RGCTX table.
            let mut detected = None;
            for &(_, _, module) in modules.values() {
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
                // Fallback when no module carries RGCTX entries: v27.2 uses bit 31
                // for `valuetype` on `VALUETYPE` Il2CppTypes.
                (0..types.1.min(2048)).any(|i| {
                    image
                        .pointer(types.0 + 8 * i)
                        .and_then(|p| image.u32_at(p + 8))
                        .is_some_and(|bits| {
                            ((bits >> 16) as u8) == kind::VALUETYPE && (bits >> 31) != 0
                        })
                })
            })
        };

        // Pre-v27 metadata usage variable addresses -> encoded source index.
        let mut usage_by_addr = HashMap::default();
        if metadata.version < 27
            && let Some((usages_ptr, usages_count)) = metadata_usages
        {
            for (dest, encoded_src) in metadata.metadata_usage_pairs() {
                if u64::from(dest) < usages_count
                    && let Some(addr) = image.pointer(usages_ptr + 8 * u64::from(dest))
                    && addr != 0
                {
                    usage_by_addr.insert(addr, encoded_src);
                }
            }
        }

        let mut registration = Self {
            image,
            metadata,
            modules,
            method_pointers,
            v24_method_indices,
            v24_rgctx,
            has_adjustor_thunks,
            is_v27_2_plus,
            usage_by_addr,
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

    /// For pre-v27 builds, decodes the metadata usage bound to `address`
    /// (from `Il2CppMetadataRegistration.metadataUsages`), returning `(kind, index)`.
    pub fn usage_at(&self, address: u64) -> Option<(u8, u32)> {
        let encoded = *self.usage_by_addr.get(&address)?;
        Some(self.metadata.decode_encoded_index(encoded))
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
        let by_ref = if self.is_v27_2_plus {
            bits >> 29 & 1 != 0
        } else {
            bits >> 30 & 1 != 0
        };
        Some((kind, data, bits as u16, by_ref))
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
        let (def, value_type) = if self.metadata.version < 27 {
            let def = self.image.u32_at(class)?;
            let value_type = self.metadata.type_def(def)?.is_value_type();
            (def, value_type)
        } else {
            let definition = self.image.pointer(class)?;
            match self.definitions.get(&definition) {
                Some(&found) => found,
                None => {
                    let (k, data, _, _) = self.raw(definition)?;
                    if !matches!(k, kind::CLASS | kind::VALUETYPE) {
                        return None;
                    }
                    (data as u32, k == kind::VALUETYPE)
                }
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
        if let Some((pointers, count)) = self.method_pointers {
            let idx = *self
                .v24_method_indices
                .get(&(image_name.to_owned(), token))?;
            if u64::from(idx) >= count {
                return None;
            }
            return self
                .image
                .pointer(pointers + 8 * u64::from(idx))
                .filter(|&p| p != 0);
        }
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
        if self.method_pointers.is_some() {
            let Some(&(start, count)) = self.v24_rgctx.get(&(image_name.to_owned(), token)) else {
                return Vec::new();
            };
            return (0..count)
                .filter_map(|i| self.metadata.rgctx_entry(start + i))
                .collect();
        }
        let Some(&(_, _, module)) = self.modules.get(image_name) else {
            return Vec::new();
        };
        let base = if self.has_adjustor_thunks { 64 } else { 48 };
        let (Some(range_count), Some(ranges), Some(count), Some(entries)) = (
            self.image.u64_at(module + base),
            self.image.pointer(module + base + 8),
            self.image.u64_at(module + base + 16),
            self.image.pointer(module + base + 24),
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
                if self.is_v27_2_plus {
                    let entry = entries + 16 * i;
                    let kind = self.image.u32_at(entry).map_or(0, |k| k as i32);
                    let data = self
                        .image
                        .pointer(entry + 8)
                        .and_then(|d| self.image.u32_at(d))
                        .unwrap_or(u32::MAX);
                    out.push((kind, data));
                } else {
                    let entry = entries + 8 * i;
                    let kind = self.image.u32_at(entry).map_or(0, |k| k as i32);
                    let data = self.image.u32_at(entry + 4).unwrap_or(u32::MAX);
                    out.push((kind, data));
                }
            }
            break;
        }
        out
    }

    /// (method spec index, native code) of every compiled generic method
    /// instance.
    pub fn generic_method_bodies(&self) -> Vec<(u32, u64)> {
        let stride = if self.has_adjustor_thunks { 16 } else { 12 };
        let mut out = Vec::new();
        for i in 0..self.generic_method_table.1 {
            let at = self.generic_method_table.0 + stride * i;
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
