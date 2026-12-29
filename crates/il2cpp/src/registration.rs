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
    /// Pre-v27 global `(customAttributeGenerators, customAttributeCount)` from
    /// `Il2CppCodeRegistration`.
    custom_attribute_generators: Option<(u64, u64)>,
    /// v27 per-module `image.attribute_count` keyed by image name, bounding
    /// `Il2CppCodeGenModule.customAttributeCacheGenerator`.
    v27_module_attr_counts: HashMap<String, u32>,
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

impl<'a> Registration<'a> {
    pub fn find(image: &'a Image<'a>, metadata: &'a Metadata<'a>) -> Result<Self> {
        let p = image.pointer_size();
        let mut modules = HashMap::default();
        let mut method_pointers = None;
        let mut v24_method_indices = HashMap::default();
        let mut v24_rgctx = HashMap::default();
        let mut code_modules_slot = None;
        let mut flat_generic_pointers = None;
        let mut flat_custom_attr_generators = None;

        // An App Store copy encrypts the code and the image names the code registration is
        // recognised by. Without them no method has a body; the types are still all there.
        let encrypted = image.is_encrypted();
        if encrypted {
            // Nothing to find.
        } else if metadata.has_code_gen_modules() {
            let image_names: HashSet<&str> = (0..metadata.image_count())
                .filter_map(|i| Some(metadata.image(i)?.name))
                .collect();
            // Il2CppCodeRegistration ends with the module count and the module array.
            let mut code = None;
            for slot in image.words_equal(u64::from(metadata.image_count())) {
                let Some(array) = image.pointer(slot + p) else {
                    continue;
                };
                let found_modules: Option<HashMap<String, (u64, u64, u64)>> =
                    (0..u64::from(metadata.image_count()))
                        .map(|i| {
                            let module = image.pointer(array + p * i)?;
                            let name = image.c_string(image.pointer(module)?)?;
                            if !image_names.contains(name) {
                                return None;
                            }
                            let count = image.word_at(module + p)?;
                            let pointers = image.pointer(module + 2 * p)?;
                            Some((name.to_owned(), (pointers, count, module)))
                        })
                        .collect();
                let Some(found_modules) = found_modules.filter(|m| m.len() == image_names.len())
                else {
                    continue;
                };
                if code.replace((found_modules, slot)).is_some() {
                    return Err("The library has more than one IL2CPP code registration".into());
                }
            }
            let (found_modules, slot) =
                code.ok_or("Could not find the IL2CPP code registration for this metadata")?;
            modules = found_modules;
            code_modules_slot = Some(slot);
        } else {
            // v24.0 / v24.1: Il2CppCodeRegistration starts with
            // `(methodPointersCount, methodPointers)` and has
            // `(genericMethodPointersCount, genericMethodPointers)` at +4p/+5p.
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
                let custom_attrs = match (image.word_at(slot + 8 * p), image.pointer(slot + 9 * p))
                {
                    (Some(cnt), Some(ptrs)) if is_code_ptr_table(image, ptrs, cnt) => {
                        Some((ptrs, cnt))
                    }
                    _ => None,
                };
                if code
                    .replace(((ptrs, expected_count), (gen_ptrs, gen_count), custom_attrs))
                    .is_some()
                {
                    return Err("The library has more than one IL2CPP code registration".into());
                }
            }
            let (m_ptrs, g_ptrs, ca_ptrs) =
                code.ok_or("Could not find the IL2CPP code registration for this metadata")?;
            method_pointers = Some(m_ptrs);
            flat_generic_pointers = Some(g_ptrs);
            flat_custom_attr_generators = ca_ptrs;
        }

        // Il2CppMetadataRegistration holds the type definition count twice in
        // a row: for the field offset table and for the type size table.
        let type_count = u64::from(metadata.type_count());
        let mut found = None;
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
            let (
                Some(generic_instances),
                Some(generic_method_table),
                Some(types),
                Some(method_specs),
            ) = (read(2), read(4), read(6), read(8))
            else {
                continue;
            };
            let (Some(field_offsets), Some(type_sizes)) = (read(10), read(12)) else {
                continue;
            };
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
                || field_offsets.0 < 0x40
                || !field_offsets.0.is_multiple_of(p)
                || type_sizes.0 < 0x40
                || !type_sizes.0.is_multiple_of(p)
                // What these two tables point at is encrypted along with the code.
                || (type_count > 0
                    && !encrypted
                    && (!image.pointer(field_offsets.0).is_some_and(|addr| {
                        addr == 0 || (addr >= 0x40 && image.u32_at(addr).is_some())
                    }) || !image.pointer(type_sizes.0).is_some_and(|addr| {
                        addr == 0 || (addr >= 0x40 && image.bytes(addr, 16).is_some())
                    })))
            {
                continue;
            }
            let metadata_usages = if metadata.version < 27 {
                read(14)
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

        // Validate `Il2CppGenericMethodFunctionsDefinitions` row stride (16B with
        // `adjustorThunk` in v24.5 and v27.1+, 12B in v24.0–24.4 and v27.0) and
        // select the matching `genericMethodPointers` table.
        let validate_generic_table = |stride: u64, gen_count: u64| -> bool {
            for i in 0..generic_method_table.1 {
                let Some(spec) = image.u32_at(generic_method_table.0 + stride * i) else {
                    return false;
                };
                let Some(ptr_idx) = image.u32_at(generic_method_table.0 + stride * i + 4) else {
                    return false;
                };
                if u64::from(spec) >= method_specs.1
                    || (ptr_idx != NONE && u64::from(ptr_idx) >= gen_count)
                {
                    return false;
                }
            }
            true
        };
        let (has_adjustor_thunks, generic_method_pointers, custom_attribute_generators) =
            if encrypted {
                (metadata.version >= 27, (0, 0), None)
            } else if let Some(pair) = flat_generic_pointers {
                if !validate_generic_table(12, pair.1) {
                    return Err("Could not find the IL2CPP generic method pointers".into());
                }
                (false, pair, flat_custom_attr_generators)
            } else {
                let slot = code_modules_slot
                    .ok_or("Could not find the IL2CPP code registration for this metadata")?;
                // Valid `(back_words, has_adjustor_thunks)` layouts in pointer-sized
                // words back from `codeGenModulesCount` (`slot`) to `Il2CppCodeRegistration`
                // start:
                //   v24.2:           back=12 words, no adjustor thunks
                //   v24.3/24.4:      back=14 words, no adjustor thunks
                //   v24.5:           back=15 words, adjustor thunks
                //   v27.0:           back=12 words, no adjustor thunks
                //   v27.1/27.2/29.0: back=13 words, adjustor thunks
                //   v29.1/31/39:     back=15 words (or back=13 on Unity 2021.3 LTS backported v31), adjustor thunks
                let layouts: &[(u64, bool)] = match metadata.version {
                    ..=24 => &[(15, true), (14, false), (12, false)],
                    27 => &[(13, true), (12, false)],
                    29 => &[(15, true), (13, true)],
                    _ => &[(15, true), (13, true)],
                };
                struct CodeRegCandidate {
                    thunks: bool,
                    generic_ptrs: (u64, u64),
                    custom_attrs: Option<(u64, u64)>,
                    ca_matches: bool,
                }
                let mut best: Option<CodeRegCandidate> = None;
                let expected_ca_count = u64::from(metadata.attribute_type_range_count());
                for &(back_words, thunks) in layouts {
                    let Some(base) = slot.checked_sub(back_words * p) else {
                        continue;
                    };
                    let (Some(rev_count), Some(rev_ptrs)) =
                        (image.word_at(base), image.pointer(base + p))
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
                    let custom_attrs = if metadata.version < 27 {
                        match (
                            image.word_at(base + inv_off + 2 * p),
                            image.pointer(base + inv_off + 3 * p),
                        ) {
                            (Some(cnt), Some(ptrs)) if is_code_ptr_table(image, ptrs, cnt) => {
                                Some((ptrs, cnt))
                            }
                            _ => None,
                        }
                    } else {
                        None
                    };
                    let stride = if thunks { 16 } else { 12 };
                    if !validate_generic_table(stride, gen_count) {
                        continue;
                    }
                    if !modules
                        .values()
                        .all(|&(_, _, module)| module_rgctx_plausible(image, module, thunks))
                    {
                        continue;
                    }
                    let ca_matches = metadata.version < 27
                        && expected_ca_count > 0
                        && custom_attrs.is_some_and(|(_, cnt)| cnt == expected_ca_count);
                    if best
                        .as_ref()
                        .is_none_or(|b| (ca_matches, gen_count) > (b.ca_matches, b.generic_ptrs.1))
                    {
                        best = Some(CodeRegCandidate {
                            thunks,
                            generic_ptrs: (gen_ptrs, gen_count),
                            custom_attrs,
                            ca_matches,
                        });
                    }
                }
                let best = best.ok_or("Could not find the IL2CPP generic method pointers")?;
                (best.thunks, best.generic_ptrs, best.custom_attrs)
            };

        // Detect v27.2+ (`Il2CppType.byref` at bit 29 and pointer-indirect
        // `Il2CppRGCTXDefinition`).
        let is_v27_2_plus = if metadata.version >= 29 {
            true
        } else if metadata.version < 27 || !has_adjustor_thunks {
            false
        } else {
            // v27.1 vs v27.2: inspect non-empty module RGCTX tables.
            // On 64-bit: v27.2 uses 16-byte `{ u32 kind; u32 pad=0; const void* data; }`,
            // while v27.1 uses 8-byte `{ u32 kind; u32 data_index; }`.
            // On 32-bit: both are 8-byte; v27.2 stores a relocated pointer to
            // `Il2CppRGCTXDefinitionData` at +4, while v27.1 stores an inline int32 index.
            let mut saw_rgctx = false;
            let mut all_v27_2 = true;
            if !image.is_32bit() || image.has_relocations() {
                for &(_, _, module) in modules.values() {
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
                // Fallback when no module carries RGCTX entries: v27.2 sets bit 31
                // (`valuetype`) on every `VALUETYPE` Il2CppType, whereas pre-v27.2
                // only sets bit 31 on rare `pinned` types.
                let mut valuetypes = 0usize;
                let mut bit31 = 0usize;
                for i in 0..types.1.min(2048) {
                    if let Some(bits) = image
                        .pointer(types.0 + p * i)
                        .and_then(|addr| image.u32_at(addr + p))
                        && ((bits >> 16) as u8) == kind::VALUETYPE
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

        // Pre-v27 metadata usage variable addresses -> encoded source index.
        let mut usage_by_addr = HashMap::default();
        if metadata.version < 27
            && let Some((usages_ptr, usages_count)) = metadata_usages
        {
            for (dest, encoded_src) in metadata.metadata_usage_pairs() {
                if u64::from(dest) < usages_count
                    && let Some(addr) = image.pointer(usages_ptr + p * u64::from(dest))
                    && addr != 0
                {
                    usage_by_addr.insert(addr, encoded_src);
                }
            }
        }

        let mut v27_module_attr_counts = HashMap::default();
        if metadata.version == 27 {
            for img_i in 0..metadata.image_count() {
                if let Some(img) = metadata.image(img_i) {
                    v27_module_attr_counts.insert(img.name.to_owned(), img.attribute_count);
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
            custom_attribute_generators,
            v27_module_attr_counts,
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

    fn normalize_code_ptr(&self, ptr: u64) -> u64 {
        if self.image.is_32bit() { ptr & !1 } else { ptr }
    }

    /// Returns the native `CustomAttributesCacheGenerator` function pointer
    /// (`void (*)(CustomAttributesCache*)`) for a pre-v29 build.
    ///
    /// - `v24.0–24.5`: `generator_index` indexes
    ///   `Il2CppCodeRegistration.customAttributeGenerators`.
    /// - `v27.0–27.2`: `generator_index` is the module-relative index into
    ///   `Il2CppCodeGenModule.customAttributeCacheGenerator` for `image_name`.
    pub fn custom_attribute_generator(
        &self,
        image_name: &str,
        generator_index: u32,
    ) -> Option<u64> {
        if self.metadata.version >= 29 {
            return None;
        }
        let p = self.image.pointer_size();
        if self.metadata.version < 27 {
            let (ptrs, count) = self.custom_attribute_generators?;
            if u64::from(generator_index) >= count || ptrs == 0 {
                return None;
            }
            return self
                .image
                .pointer(ptrs + p * u64::from(generator_index))
                .filter(|&ptr| ptr != 0 && self.image.is_code(ptr))
                .map(|ptr| self.normalize_code_ptr(ptr));
        }
        let &(_, _, module) = self.modules.get(image_name)?;
        let count = *self.v27_module_attr_counts.get(image_name)?;
        if generator_index >= count {
            return None;
        }
        let field_off = if self.has_adjustor_thunks {
            13 * p
        } else {
            11 * p
        };
        let array = self
            .image
            .pointer(module + field_off)
            .filter(|&ptr| ptr != 0)?;
        self.image
            .pointer(array + p * u64::from(generator_index))
            .filter(|&ptr| ptr != 0 && self.image.is_code(ptr))
            .map(|ptr| self.normalize_code_ptr(ptr))
    }

    pub fn type_count(&self) -> u32 {
        self.types.1 as u32
    }

    fn type_pointer(&self, index: u32) -> Option<u64> {
        if u64::from(index) >= self.types.1 {
            return None;
        }
        let p = self.image.pointer_size();
        self.image.pointer(self.types.0 + p * u64::from(index))
    }

    /// (kind, data, attrs, by_ref) of the Il2CppType at `pointer`.
    fn raw(&self, pointer: u64) -> Option<(u8, u64, u16, bool)> {
        let p = self.image.pointer_size();
        let bits = self.image.u32_at(pointer.checked_add(p)?)?;
        let kind = (bits >> 16) as u8;
        let data = match kind {
            kind::PTR | kind::SZARRAY | kind::ARRAY | kind::GENERICINST | kind::FNPTR => {
                self.image.pointer(pointer)?
            }
            _ => self.image.word_at(pointer)?,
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
                let rank = self
                    .image
                    .bytes(data + self.image.pointer_size(), 1)
                    .map_or(1, |b| b[0].max(1));
                Ty::Array(Box::new(element), rank)
            }
            kind::GENERICINST => self.generic_class(data, depth).unwrap_or(Ty::Unknown),
            kind::FNPTR => Ty::FnPtr,
            _ => Ty::Unknown,
        }
    }

    /// An `Il2CppGenericClass`: its definition and the class instance.
    fn generic_class(&self, class: u64, depth: u32) -> Option<Ty> {
        let p = self.image.pointer_size();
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
        let args = self.generic_inst(self.image.pointer(class + p)?, depth)?;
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
        let p = self.image.pointer_size();
        let count = u64::from(self.image.u32_at(instance)?);
        if count > 64 {
            return None;
        }
        let list = self.image.pointer(instance + p)?;
        (0..count)
            .map(|i| Some(self.ty_at(self.image.pointer(list + p * i)?, depth + 1)))
            .collect()
    }

    pub fn generic_instance(&self, index: u32) -> Option<Vec<Ty>> {
        if u64::from(index) >= self.generic_instances.1 {
            return None;
        }
        let p = self.image.pointer_size();
        self.generic_inst(
            self.image
                .pointer(self.generic_instances.0 + p * u64::from(index))?,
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
        let p = self.image.pointer_size();
        let list = self
            .image
            .pointer(self.field_offsets.0 + p * u64::from(type_index))?;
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
        let p = self.image.pointer_size();
        let at = self
            .image
            .pointer(self.type_sizes.0 + p * u64::from(type_index))?;
        if at == 0 {
            return None;
        }
        Some((
            self.image.u32_at(at)?,
            self.image.u32_at(at + 4)? as i32,
            self.image.u32_at(at + 8)?,
            self.image.u32_at(at + 12)?,
        ))
    }

    /// The raw native code pointer of a method definition, preserving the
    /// ARM32 Thumb interworking bit (bit 0) when present.
    pub fn method_pointer_raw(&self, image_name: &str, token: u32) -> Option<u64> {
        let p = self.image.pointer_size();
        if let Some((pointers, count)) = self.method_pointers {
            let idx = *self
                .v24_method_indices
                .get(&(image_name.to_owned(), token))?;
            if u64::from(idx) >= count {
                return None;
            }
            return self
                .image
                .pointer(pointers + p * u64::from(idx))
                .filter(|&ptr| ptr != 0);
        }
        let &(pointers, count, _) = self.modules.get(image_name)?;
        let rid = u64::from(token & 0x00ff_ffff);
        if rid == 0 || rid > count {
            return None;
        }
        self.image
            .pointer(pointers + p * (rid - 1))
            .filter(|&ptr| ptr != 0)
    }

    /// The native code of a method definition, by its image and token (with
    /// any ARM32 Thumb interworking bit cleared).
    pub fn method_pointer(&self, image_name: &str, token: u32) -> Option<u64> {
        self.method_pointer_raw(image_name, token)
            .map(|ptr| self.normalize_code_ptr(ptr))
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
        let p = self.image.pointer_size();
        let base = if self.has_adjustor_thunks {
            8 * p
        } else {
            6 * p
        };
        let (Some(range_count), Some(ranges), Some(count), Some(entries)) = (
            self.image.word_at(module + base),
            self.image.pointer(module + base + p),
            self.image.word_at(module + base + 2 * p),
            self.image.pointer(module + base + 3 * p),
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
                    let entry = entries + (2 * p) * i;
                    let kind = self.image.u32_at(entry).map_or(0, |k| k as i32);
                    let data = self
                        .image
                        .pointer(entry + p)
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

    /// Whether the underlying IL2CPP library is 32-bit (e.g. `armeabi-v7a`).
    pub fn is_32bit(&self) -> bool {
        self.image.is_32bit()
    }

    /// (method spec index, raw native code pointer) of every compiled generic
    /// method instance, preserving the ARM32 Thumb interworking bit (bit 0).
    pub fn generic_method_bodies_raw(&self) -> Vec<(u32, u64)> {
        let p = self.image.pointer_size();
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
                .pointer(self.generic_method_pointers.0 + p * u64::from(pointer_index))
                .filter(|&ptr| ptr != 0)
            {
                out.push((spec, pointer));
            }
        }
        out
    }

    /// (method spec index, native code) of every compiled generic method
    /// instance (with any ARM32 Thumb interworking bit cleared).
    pub fn generic_method_bodies(&self) -> Vec<(u32, u64)> {
        self.generic_method_bodies_raw()
            .into_iter()
            .map(|(spec, ptr)| (spec, self.normalize_code_ptr(ptr)))
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::metadata::Layout;

    const MAGIC: u32 = 0xfab1_1baf;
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

    /// Minimal ELF64 AArch64 ET_DYN builder with separate executable `.text` and
    /// writable `.data` `PT_LOAD` segments whose virtual addresses differ from
    /// their file offsets, plus optional VA-0 mapping and `R_AARCH64_RELATIVE`
    /// `DT_RELA` relocations.
    struct ElfBuilder {
        text: Vec<u8>,
        data: Vec<u8>,
        relocs: Vec<(u64, u64)>,
        map_va_zero: bool,
    }

    impl ElfBuilder {
        fn new() -> Self {
            // Populate .text with valid AArch64 RET instructions.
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

        /// Writes `vals` as 64-bit slots; when `relocate` is true, non-zero
        /// entries are zeroed in the raw file bytes and supplied exclusively
        /// via `R_AARCH64_RELATIVE` `DT_RELA` relocations.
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
                for (tag, val) in [
                    (7u64, rela_va), // DT_RELA
                    (8u64, rela_sz), // DT_RELASZ
                    (9u64, 24u64),   // DT_RELAENT
                    (0u64, 0u64),    // DT_NULL
                ] {
                    self.data.extend_from_slice(&tag.to_le_bytes());
                    self.data.extend_from_slice(&val.to_le_bytes());
                }
                dynamic_va_sz = Some((dyn_va, 64u64));
            }

            let total_size = DATA_OFF as usize + self.data.len().max(0x100);
            let mut out = vec![0u8; total_size];

            let mut phdrs: Vec<(u32, u32, u64, u64, u64)> = Vec::new();
            if self.map_va_zero {
                // Standard ELF64 RO segment mapping the header starting at VA 0.
                phdrs.push((1, 4, 0, 0, TEXT_OFF));
            }
            phdrs.push((1, 5, TEXT_OFF, TEXT_VA, self.text.len() as u64));
            phdrs.push((1, 6, DATA_OFF, DATA_VA, self.data.len() as u64));
            if let Some((dyn_va, dyn_sz)) = dynamic_va_sz {
                phdrs.push((2, 6, DATA_OFF + (dyn_va - DATA_VA), dyn_va, dyn_sz));
            }

            // ELF64 header
            out[0..7].copy_from_slice(&[0x7f, b'E', b'L', b'F', 2, 1, 1]);
            out[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
            out[18..20].copy_from_slice(&183u16.to_le_bytes()); // EM_AARCH64
            out[20..24].copy_from_slice(&1u32.to_le_bytes());
            out[0x20..0x28].copy_from_slice(&0x40u64.to_le_bytes()); // e_phoff
            out[0x34..0x36].copy_from_slice(&64u16.to_le_bytes()); // e_ehsize
            out[0x36..0x38].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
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

    #[derive(Clone, Copy, Debug)]
    struct Profile {
        name: &'static str,
        version: u32,
        layout: Layout,
        has_asm_hash_value: bool,
        /// `None` for v24.0/v24.1 flat `methodPointers`; `Some(back)` for `CodeGenModules`.
        code_reg_back: Option<u64>,
        has_adjustor_thunks: bool,
        is_v27_2_plus: bool,
    }

    const PROFILES: [Profile; 9] = [
        Profile {
            name: "v24.0",
            version: 24,
            layout: Layout::V24_0,
            has_asm_hash_value: true,
            code_reg_back: None,
            has_adjustor_thunks: false,
            is_v27_2_plus: false,
        },
        Profile {
            name: "v24.1",
            version: 24,
            layout: Layout::V24_1,
            has_asm_hash_value: true,
            code_reg_back: None,
            has_adjustor_thunks: false,
            is_v27_2_plus: false,
        },
        Profile {
            name: "v24.2",
            version: 24,
            layout: Layout::V24_2,
            has_asm_hash_value: true,
            code_reg_back: Some(96),
            has_adjustor_thunks: false,
            is_v27_2_plus: false,
        },
        Profile {
            name: "v24.5",
            version: 24,
            layout: Layout::V24_2,
            has_asm_hash_value: false,
            code_reg_back: Some(120),
            has_adjustor_thunks: true,
            is_v27_2_plus: false,
        },
        Profile {
            name: "v27.0",
            version: 27,
            layout: Layout::V27,
            has_asm_hash_value: false,
            code_reg_back: Some(96),
            has_adjustor_thunks: false,
            is_v27_2_plus: false,
        },
        Profile {
            name: "v27.1",
            version: 27,
            layout: Layout::V27,
            has_asm_hash_value: false,
            code_reg_back: Some(104),
            has_adjustor_thunks: true,
            is_v27_2_plus: false,
        },
        Profile {
            name: "v27.2",
            version: 27,
            layout: Layout::V27,
            has_asm_hash_value: false,
            code_reg_back: Some(104),
            has_adjustor_thunks: true,
            is_v27_2_plus: true,
        },
        Profile {
            name: "v29.0",
            version: 29,
            layout: Layout::V29,
            has_asm_hash_value: false,
            code_reg_back: Some(104),
            has_adjustor_thunks: true,
            is_v27_2_plus: true,
        },
        Profile {
            name: "v29.1",
            version: 29,
            layout: Layout::V29,
            has_asm_hash_value: false,
            code_reg_back: Some(120),
            has_adjustor_thunks: true,
            is_v27_2_plus: true,
        },
    ];

    struct FixtureOpts {
        /// Number of generic method table rows to emit (1 or 2).
        generic_rows: usize,
        /// Whether to populate module RGCTX tables (for v24.2+).
        emit_module_rgctx: bool,
        /// Non-zero reversePInvokeWrapper count to test `back=120` vs `back=104` disambiguation.
        rev_pinvoke_count: usize,
        /// Non-zero invokerPointers count to test `back=96` vs `back=120` disambiguation.
        invoker_count: usize,
        /// Whether to map a RO `PT_LOAD` segment starting at VA 0.
        map_va_zero: bool,
        /// Whether to encode pointers via `DT_RELA` `R_AARCH64_RELATIVE` relocations.
        use_relocations: bool,
    }

    impl Default for FixtureOpts {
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

    struct BuiltFixture {
        elf: Vec<u8>,
        meta: Vec<u8>,
        method_jump_va: u64,
        generic_eval_va: u64,
        generic_get_va: u64,
        custom_attr_gen_va: u64,
        usage_slot_0: u64,
        usage_slot_1: u64,
    }

    fn build_metadata(profile: Profile) -> Vec<u8> {
        let sections = match profile.layout {
            Layout::V24_0 | Layout::V24_1 => 33,
            Layout::V24_2 => 32,
            _ => 31,
        };
        let header_size = 8 + sections * 8;
        let has_rgctx = matches!(profile.layout, Layout::V24_0 | Layout::V24_1);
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

        // Methods (sec 5):
        //   0: Jump (Player, non-generic, methodIndex=0, token=0x0600_0001)
        //   1: Eval (Player, generic<U>, methodIndex=NONE, rgctx=[0..2], token=0x0600_0002)
        //   2: Get  (Box<T>, methodIndex=NONE, token=0x0600_0003)
        let emit_method = |m: &mut Vec<u8>,
                           name: &[u8],
                           declaring: u32,
                           ret: u32,
                           param_start: u32,
                           param_count: u16,
                           gen_container: u32,
                           method_idx: u32,
                           rgctx_start: u32,
                           rgctx_count: u32,
                           token: u32| {
            push32(m, off(name));
            push32(m, declaring);
            push32(m, ret);
            push32(m, param_start);
            if profile.layout == Layout::V24_0 {
                push32(m, 0); // customAttributeIndex
            }
            push32(m, gen_container);
            if has_rgctx {
                push32(m, method_idx);
                push32(m, 0); // invokerIndex
                push32(m, NONE); // delegateWrapperIndex
                push32(m, rgctx_start);
                push32(m, rgctx_count);
            }
            push32(m, token);
            push16(m, 0x0006); // public
            push16(m, 0);
            push16(m, 0xffff);
            push16(m, param_count);
        };
        emit_method(
            &mut secs[5],
            b"Jump",
            0,
            3,
            0,
            2,
            NONE,
            0,
            NONE,
            0,
            0x0600_0001,
        );
        emit_method(
            &mut secs[5],
            b"Eval",
            0,
            5,
            2,
            0,
            1,
            NONE,
            0,
            2,
            0x0600_0002,
        );
        emit_method(
            &mut secs[5],
            b"Get",
            1,
            6,
            2,
            0,
            NONE,
            NONE,
            NONE,
            0,
            0x0600_0003,
        );

        // Parameters (sec 10)
        for &(name, tok, ty) in &[
            (&b"val"[..], 0x0800_0001u32, 2u32),
            (&b"other"[..], 0x0800_0002u32, 3u32),
        ] {
            push32(&mut secs[10], off(name));
            push32(&mut secs[10], tok);
            if profile.layout == Layout::V24_0 {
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
            if profile.layout == Layout::V24_0 {
                push32(&mut secs[11], 0);
            }
            push32(&mut secs[11], tok);
        }

        // GenericParameters (sec 12): T (container 0, num 0), U (container 1, num 0)
        for &(container, name) in &[(0u32, &b"T"[..]), (1u32, &b"U"[..])] {
            push32(&mut secs[12], container);
            push32(&mut secs[12], off(name));
            push16(&mut secs[12], 0);
            push16(&mut secs[12], 0);
            push16(&mut secs[12], 0); // number
            push16(&mut secs[12], 0);
        }

        // GenericContainers (sec 14)
        for &(owner, count, is_method, pstart) in &[(1u32, 1u32, 0u32, 0u32), (1, 1, 1, 1)] {
            push32(&mut secs[14], owner);
            push32(&mut secs[14], count);
            push32(&mut secs[14], is_method);
            push32(&mut secs[14], pstart);
        }

        // TypeDefs (sec 19): Type 0 = Game.Player (class), Type 1 = Game.Box`1 (struct)
        let emit_type = |t: &mut Vec<u8>,
                         name: &[u8],
                         byval: u32,
                         rgctx_start: u32,
                         rgctx_count: u32,
                         gen_container: u32,
                         field_start: u32,
                         field_count: u16,
                         method_start: u32,
                         method_count: u16,
                         bits: u32,
                         token: u32| {
            push32(t, off(name));
            push32(t, off(b"Game"));
            if profile.layout == Layout::V24_0 {
                push32(t, 0);
            }
            push32(t, byval);
            if profile.version == 24 {
                push32(t, byval); // byrefTypeIndex
            }
            push32(t, NONE); // declaring
            push32(t, NONE); // parent
            push32(t, byval); // element
            if has_rgctx {
                push32(t, rgctx_start);
                push32(t, rgctx_count);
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
            NONE,
            0,
            2,
            0,
            2,
            0,
            0x0200_0002,
        );
        emit_type(
            &mut secs[19],
            b"Box`1",
            1,
            2,
            1,
            0,
            2,
            1,
            2,
            1,
            1,
            0x0200_0003,
        );

        // v24.0 / v24.1 RGCTX entries in metadata (sec 20)
        if has_rgctx {
            for &(k, data) in &[(2u32, 4u32), (3, 0), (1, 1)] {
                push32(&mut secs[20], k);
                push32(&mut secs[20], data);
            }
        }

        // ImageDef
        {
            let img = &mut secs[images_sec];
            push32(img, off(b"Assembly-CSharp.dll"));
            push32(img, 0);
            push32(img, 0); // type_start
            push32(img, 2); // type_count
            push32(img, 0);
            push32(img, 0);
            push32(img, NONE);
            push32(img, 1); // token
            if profile.layout != Layout::V24_0 {
                push32(img, 0);
                push32(img, if profile.version < 29 { 1 } else { 0 });
            }
        }

        // AssemblyDef
        {
            let asm = &mut secs[assemblies_sec];
            push32(asm, 0);
            push32(
                asm,
                if profile.layout == Layout::V24_0 {
                    0
                } else {
                    0x2000_0001
                },
            );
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

        // Pre-v27 metadataUsageLists & metadataUsagePairs
        if profile.version < 27 {
            let lists_sec = if has_rgctx { 23 } else { 22 };
            let pairs_sec = if has_rgctx { 24 } else { 23 };
            push32(&mut secs[lists_sec], 0);
            push32(&mut secs[lists_sec], 2);
            push32(&mut secs[pairs_sec], 0); // dest 0
            push32(&mut secs[pairs_sec], (1 << 29) | 0); // TypeInfo #0
            push32(&mut secs[pairs_sec], 1); // dest 1
            push32(&mut secs[pairs_sec], (5 << 29) | 7); // StringLiteral #7
        }

        let mut out = vec![0u8; header_size];
        out[0..4].copy_from_slice(&MAGIC.to_le_bytes());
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

    fn build_fixture(profile: Profile, opts: &FixtureOpts) -> BuiltFixture {
        let meta = build_metadata(profile);
        let mut elf = ElfBuilder::new();
        elf.map_va_zero = opts.map_va_zero;
        let rel = opts.use_relocations;

        let method_jump_va = TEXT_VA + 0x10;
        let generic_eval_va = TEXT_VA + 0x40;
        let generic_get_va = TEXT_VA + 0x80;
        let invoker_va = TEXT_VA + 0xc0;
        let rev_pinvoke_va = TEXT_VA + 0xe0;
        let adjustor_va = TEXT_VA + 0x100;
        let custom_attr_gen_va = TEXT_VA + 0x120;

        // Allocate an Il2CppType { u64 data; u32 bits; u32 pad; }
        let alloc_il2cpp_type =
            |elf: &mut ElfBuilder, data: u64, data_is_ptr: bool, bits: u32| -> u64 {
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
                    b |= 1 << 30; // pinned (NOT byref in v27.2+)
                }
                if vt_flag {
                    b |= 1 << 31; // valuetype flag in v27.2+
                }
            } else {
                if byref {
                    b |= 1 << 30;
                }
                if other_bit {
                    b |= 1 << 29; // part of num_mods (NOT byref in < v27.2)
                }
            }
            b
        };

        // Il2CppType entries:
        // 0: CLASS(0) Game.Player
        let ty0 = alloc_il2cpp_type(
            &mut elf,
            0,
            false,
            make_bits(0x0001, kind::CLASS, false, false, false),
        );
        // 1: VALUETYPE(1) Game.Box`1
        let ty1 = alloc_il2cpp_type(
            &mut elf,
            1,
            false,
            make_bits(0x0001, kind::VALUETYPE, false, false, true),
        );
        // 2: ref I4 (byref = true, attrs = 0x0002)
        let ty2 = alloc_il2cpp_type(
            &mut elf,
            0,
            false,
            make_bits(0x0002, kind::I4, true, false, false),
        );
        // 3: I4 (byref = false, opposite bit set to verify exact bit position)
        let ty3 = alloc_il2cpp_type(
            &mut elf,
            0,
            false,
            make_bits(0x0001, kind::I4, false, true, false),
        );

        // Il2CppGenericInst #0: [I4 (ty3)]
        let inst0_argv = elf.alloc_ptrs(&[ty3], rel);
        let inst0 = elf.alloc_u64s(&[1]); // type_argc = 1 (padded to 8)
        elf.alloc_ptrs(&[inst0_argv], rel);

        // Il2CppGenericClass for Box<int> (type def 1, class_inst = inst0)
        let gc0 = if profile.version < 27 {
            let va = elf.alloc_u64s(&[1]); // typeDefinitionIndex = 1
            elf.alloc_ptrs(&[inst0, 0, 0], rel);
            va
        } else {
            elf.alloc_ptrs(&[ty1, inst0, 0, 0], rel)
        };
        // 4: GENERICINST Box<int>
        let ty4 = alloc_il2cpp_type(
            &mut elf,
            gc0,
            true,
            make_bits(0x0001, kind::GENERICINST, false, false, false),
        );
        // 5: MVAR(1) U
        let ty5 = alloc_il2cpp_type(
            &mut elf,
            1,
            false,
            make_bits(0x0000, kind::MVAR, false, false, false),
        );
        // 6: VAR(0) T
        let ty6 = alloc_il2cpp_type(
            &mut elf,
            0,
            false,
            make_bits(0x0000, kind::VAR, false, false, false),
        );

        let types_arr = elf.alloc_ptrs(&[ty0, ty1, ty2, ty3, ty4, ty5, ty6], rel);
        let generic_classes_arr = elf.alloc_ptrs(&[gc0], rel);
        let generic_insts_arr = elf.alloc_ptrs(&[inst0], rel);

        // Il2CppMethodSpec (12B each):
        //   0: Eval<int>     (method=1, class_inst=NONE, method_inst=0)
        //   1: Box<int>.Get  (method=2, class_inst=0,    method_inst=NONE)
        let method_specs_arr = elf.alloc_u32s(&[1, NONE, 0, 2, 0, NONE]);

        // Il2CppGenericMethodFunctionsDefinitions (12B or 16B stride)
        let mut gmt_words = Vec::new();
        for row in 0..opts.generic_rows {
            gmt_words.push(row as u32); // genericMethodIndex
            gmt_words.push(row as u32); // methodIndex
            gmt_words.push(0); // invokerIndex
            if profile.has_adjustor_thunks {
                gmt_words.push(if row == 0 { NONE } else { 0 }); // adjustorThunkIndex
            }
        }
        let gmt_arr = elf.alloc_u32s(&gmt_words);

        // Field offsets per type
        let fo_type0 = elf.alloc_u32s(&[0x10, 0x18]);
        let fo_type1 = elf.alloc_u32s(&[0x10]);
        let field_offsets_arr = elf.alloc_ptrs(&[fo_type0, fo_type1], rel);

        // Type sizes per type
        let ts_type0 = elf.alloc_u32s(&[32, (-1i32) as u32, 4, 0]);
        let ts_type1 = elf.alloc_u32s(&[24, 8, 0, 0]);
        let type_sizes_arr = elf.alloc_ptrs(&[ts_type0, ts_type1], rel);

        // Pre-v27 metadataUsages slots
        let usage_slot_0 = elf.alloc_u64s(&[0]);
        let usage_slot_1 = elf.alloc_u64s(&[0]);
        let metadata_usages_arr = elf.alloc_ptrs(&[usage_slot_0, usage_slot_1], rel);

        // Il2CppMetadataRegistration (16 pointers/counts = 128 bytes)
        let _meta_reg = {
            let va = elf.alloc_u64s(&[1]); // +0 genericClassesCount
            elf.alloc_ptrs(&[generic_classes_arr], rel); // +8
            elf.alloc_u64s(&[1]); // +16 genericInstsCount
            elf.alloc_ptrs(&[generic_insts_arr], rel); // +24
            elf.alloc_u64s(&[opts.generic_rows as u64]); // +32 genericMethodTableCount
            elf.alloc_ptrs(&[gmt_arr], rel); // +40
            elf.alloc_u64s(&[7]); // +48 typesCount
            elf.alloc_ptrs(&[types_arr], rel); // +56
            elf.alloc_u64s(&[2]); // +64 methodSpecsCount
            elf.alloc_ptrs(&[method_specs_arr], rel); // +72
            elf.alloc_u64s(&[2]); // +80 fieldOffsetsCount (== type_count)
            elf.alloc_ptrs(&[field_offsets_arr], rel); // +88
            elf.alloc_u64s(&[2]); // +96 typeDefinitionsSizesCount (== type_count)
            elf.alloc_ptrs(&[type_sizes_arr], rel); // +104
            elf.alloc_u64s(&[2]); // +112 metadataUsagesCount
            elf.alloc_ptrs(&[metadata_usages_arr], rel); // +120
            va
        };

        // Shared code pointer arrays
        let gen_ptrs_vec = vec![generic_eval_va, generic_get_va];
        let gen_ptrs_arr = elf.alloc_ptrs(&gen_ptrs_vec, rel);
        let inv_ptrs_vec = vec![invoker_va; opts.invoker_count];
        let inv_ptrs_arr = if opts.invoker_count > 0 {
            elf.alloc_ptrs(&inv_ptrs_vec, rel)
        } else {
            0
        };
        let rev_ptrs_vec = vec![rev_pinvoke_va; opts.rev_pinvoke_count];
        let rev_ptrs_arr = if opts.rev_pinvoke_count > 0 {
            elf.alloc_ptrs(&rev_ptrs_vec, rel)
        } else {
            0
        };
        let adjustor_thunks_arr = elf.alloc_ptrs(&[adjustor_va], rel);
        let custom_attr_gens_arr = elf.alloc_ptrs(&[custom_attr_gen_va], rel);

        // Il2CppCodeRegistration
        if let Some(back) = profile.code_reg_back {
            let mod_name = elf.alloc_cstr("Assembly-CSharp.dll");
            let mod_methods = elf.alloc_ptrs(&[method_jump_va, 0, 0], rel);
            let mod_invokers = elf.alloc_u32s(&[0, 0, 0]);

            // Module RGCTX tables
            let (rgctx_range_count, rgctx_ranges, rgctx_count, rgctxs) = if opts.emit_module_rgctx {
                let ranges = elf.alloc_u32s(&[
                    0x0600_0002,
                    0,
                    2, // Eval: entries [0..2]
                    0x0200_0003,
                    2,
                    1, // Box`1: entries [2..3]
                ]);
                let entries = if profile.is_v27_2_plus {
                    // 16-byte pointer-indirect entries: { u32 kind; u32 pad=0; const void* data; }
                    let d0 = elf.alloc_u32(4);
                    let d1 = elf.alloc_u32(0);
                    let d2 = elf.alloc_u32(1);
                    elf.align(8);
                    let va = elf.alloc_u32s(&[2, 0]);
                    elf.alloc_ptrs(&[d0], rel);
                    elf.alloc_u32s(&[3, 0]);
                    elf.alloc_ptrs(&[d1], rel);
                    elf.alloc_u32s(&[1, 0]);
                    elf.alloc_ptrs(&[d2], rel);
                    va
                } else {
                    // 8-byte inline entries: { u32 kind; u32 data; }
                    elf.alloc_u32s(&[2, 4, 3, 0, 1, 1])
                };
                (2u64, ranges, 3u64, entries)
            } else {
                (0u64, 0u64, 0u64, 0u64)
            };

            let v27_ca_ptr = if profile.version == 27 {
                custom_attr_gens_arr
            } else {
                0
            };
            let module = if profile.has_adjustor_thunks {
                let va = elf.alloc_ptrs(&[mod_name], rel); // +0 moduleName
                elf.alloc_u64s(&[3]); // +8 methodPointerCount
                elf.alloc_ptrs(&[mod_methods], rel); // +16 methodPointers
                elf.alloc_u64s(&[0]); // +24 adjustorThunkCount
                elf.alloc_ptrs(&[0, mod_invokers], rel); // +32 adjustorThunks, +40 invokerIndices
                elf.alloc_u64s(&[0]); // +48 reversePInvokeWrapperCount
                elf.alloc_ptrs(&[0], rel); // +56 reversePInvokeWrapperIndices
                elf.alloc_u64s(&[rgctx_range_count]); // +64 rgctxRangesCount
                elf.alloc_ptrs(&[rgctx_ranges], rel); // +72 rgctxRanges
                elf.alloc_u64s(&[rgctx_count]); // +80 rgctxsCount
                elf.alloc_ptrs(&[rgctxs, 0, v27_ca_ptr], rel); // +88 rgctxs, +96 debuggerMetadata, +104 customAttributeCacheGenerator
                va
            } else {
                let va = elf.alloc_ptrs(&[mod_name], rel); // +0 moduleName
                elf.alloc_u64s(&[3]); // +8 methodPointerCount
                elf.alloc_ptrs(&[mod_methods, mod_invokers], rel); // +16 methodPointers, +24 invokerIndices
                elf.alloc_u64s(&[0]); // +32 reversePInvokeWrapperCount
                elf.alloc_ptrs(&[0], rel); // +40 reversePInvokeWrapperIndices
                elf.alloc_u64s(&[rgctx_range_count]); // +48 rgctxRangesCount
                elf.alloc_ptrs(&[rgctx_ranges], rel); // +56 rgctxRanges
                elf.alloc_u64s(&[rgctx_count]); // +64 rgctxsCount
                elf.alloc_ptrs(&[rgctxs, 0, v27_ca_ptr], rel); // +72 rgctxs, +80 debuggerMetadata, +88 customAttributeCacheGenerator
                va
            };
            let modules_arr = elf.alloc_ptrs(&[module], rel);

            // Pad slightly before CodeRegistration so checked_sub(120) always lands inside .data.
            elf.alloc_u64s(&[0xdead_beef_cafe_babe; 4]);

            let code_reg_start = elf.alloc_u64s(&[opts.rev_pinvoke_count as u64]); // +0
            elf.alloc_ptrs(&[rev_ptrs_arr], rel); // +8
            elf.alloc_u64s(&[gen_ptrs_vec.len() as u64]); // +16
            elf.alloc_ptrs(&[gen_ptrs_arr], rel); // +24
            if profile.has_adjustor_thunks {
                elf.alloc_ptrs(&[adjustor_thunks_arr], rel); // +32 genericAdjustorThunks
                elf.alloc_u64s(&[opts.invoker_count as u64]); // +40 invokerPointersCount
                elf.alloc_ptrs(&[inv_ptrs_arr], rel); // +48 invokerPointers
            } else {
                elf.alloc_u64s(&[opts.invoker_count as u64]); // +32 invokerPointersCount
                elf.alloc_ptrs(&[inv_ptrs_arr], rel); // +40 invokerPointers
            }
            if profile.version < 27 {
                elf.alloc_u64s(&[1]); // customAttributeCount
                elf.alloc_ptrs(&[custom_attr_gens_arr], rel); // customAttributeGenerators
            }
            let written = (DATA_VA + elf.data.len() as u64) - code_reg_start;
            assert!(written <= back);
            let pad_words = ((back - written) / 8) as usize;
            elf.alloc_u64s(&vec![0u64; pad_words]);
            assert_eq!((DATA_VA + elf.data.len() as u64) - code_reg_start, back);
            elf.alloc_u64s(&[1]); // codeGenModulesCount at +back
            elf.alloc_ptrs(&[modules_arr], rel); // codeGenModules at +back+8
        } else {
            // v24.0 / v24.1: flat methodPointers at +0/+8, genericMethodPointers at +32/+40
            let flat_methods = elf.alloc_ptrs(&[method_jump_va], rel);
            elf.alloc_u64s(&[1]); // +0 methodPointersCount
            elf.alloc_ptrs(&[flat_methods], rel); // +8 methodPointers
            elf.alloc_u64s(&[opts.rev_pinvoke_count as u64]); // +16 reversePInvokeWrapperCount
            elf.alloc_ptrs(&[rev_ptrs_arr], rel); // +24 reversePInvokeWrappers
            elf.alloc_u64s(&[gen_ptrs_vec.len() as u64]); // +32 genericMethodPointersCount
            elf.alloc_ptrs(&[gen_ptrs_arr], rel); // +40 genericMethodPointers
            elf.alloc_u64s(&[opts.invoker_count as u64]); // +48 invokerPointersCount
            elf.alloc_ptrs(&[inv_ptrs_arr], rel); // +56 invokerPointers
            elf.alloc_u64s(&[1]); // +64 customAttributeCount
            elf.alloc_ptrs(&[custom_attr_gens_arr], rel); // +72 customAttributeGenerators
        }

        BuiltFixture {
            elf: elf.finish(),
            meta,
            method_jump_va,
            generic_eval_va,
            generic_get_va,
            custom_attr_gen_va,
            usage_slot_0,
            usage_slot_1,
        }
    }

    fn verify_registration(profile: Profile, opts: &FixtureOpts) {
        let f = build_fixture(profile, opts);
        let image = Image::parse(&f.elf).expect("ELF64 AArch64 parses");
        let meta = Metadata::parse(&f.meta).expect("metadata parses");
        assert_eq!(meta.version, profile.version, "{}", profile.name);
        assert_eq!(meta.layout, profile.layout, "{}", profile.name);

        let reg = Registration::find(&image, &meta)
            .unwrap_or_else(|e| panic!("{}: Registration::find failed: {e}", profile.name));

        assert_eq!(
            reg.has_adjustor_thunks, profile.has_adjustor_thunks,
            "{}: has_adjustor_thunks",
            profile.name
        );
        assert_eq!(
            reg.is_v27_2_plus, profile.is_v27_2_plus,
            "{}: is_v27_2_plus",
            profile.name
        );

        // Non-generic method pointer
        assert_eq!(
            reg.method_pointer("Assembly-CSharp.dll", 0x0600_0001),
            Some(f.method_jump_va),
            "{}: Jump method_pointer",
            profile.name
        );
        assert_eq!(
            reg.method_pointer("Assembly-CSharp.dll", 0x0600_0002),
            None,
            "{}: generic Eval has no direct method_pointer",
            profile.name
        );

        // Generic method bodies (12B vs 16B stride)
        let mut expected_bodies = vec![(0, f.generic_eval_va)];
        if opts.generic_rows >= 2 {
            expected_bodies.push((1, f.generic_get_va));
        }
        assert_eq!(
            reg.generic_method_bodies(),
            expected_bodies,
            "{}: generic_method_bodies",
            profile.name
        );

        // MethodSpec decoding
        assert_eq!(
            reg.method_spec(0),
            Some(MethodSpec {
                method: 1,
                class_args: vec![],
                method_args: vec![Ty::Primitive(kind::I4)],
            }),
            "{}: method_spec(0)",
            profile.name
        );
        assert_eq!(
            reg.method_spec(1),
            Some(MethodSpec {
                method: 2,
                class_args: vec![Ty::Primitive(kind::I4)],
                method_args: vec![],
            }),
            "{}: method_spec(1)",
            profile.name
        );

        // Il2CppType byref bit 30 vs bit 29 + opposite bit rejection
        let byref_ty = reg.type_use(2);
        assert_eq!(
            byref_ty,
            TypeUse {
                ty: Ty::Primitive(kind::I4),
                by_ref: true,
                attrs: 0x0002,
            },
            "{}: type_use(2) byref",
            profile.name
        );
        let non_byref_ty = reg.type_use(3);
        assert_eq!(
            non_byref_ty,
            TypeUse {
                ty: Ty::Primitive(kind::I4),
                by_ref: false,
                attrs: 0x0001,
            },
            "{}: type_use(3) must ignore non-byref bit",
            profile.name
        );

        // Il2CppGenericClass (pre-v27 typeDefinitionIndex vs v27+ Il2CppType*)
        assert_eq!(
            reg.ty(4),
            Ty::GenericInst {
                def: 1,
                value_type: true,
                args: vec![Ty::Primitive(kind::I4)],
            },
            "{}: generic_class Box<int>",
            profile.name
        );
        assert_eq!(reg.ty(5), Ty::MVar(0), "{}: MVar", profile.name);
        assert_eq!(reg.ty(6), Ty::Var(0), "{}: Var", profile.name);

        // Field offsets & type sizes
        assert_eq!(reg.field_offset(0, 0), Some(0x10), "{}", profile.name);
        assert_eq!(reg.field_offset(0, 1), Some(0x18), "{}", profile.name);
        assert_eq!(reg.field_offset(1, 0), Some(0x10), "{}", profile.name);
        assert_eq!(
            reg.type_size(0),
            Some((32, -1, 4, 0)),
            "{}: type_size(0)",
            profile.name
        );
        assert_eq!(
            reg.type_size(1),
            Some((24, 8, 0, 0)),
            "{}: type_size(1)",
            profile.name
        );

        // RGCTX entries (metadata sec 20 vs module +48/+64, 8B inline vs 16B ptr-indirect)
        if profile.code_reg_back.is_none() || opts.emit_module_rgctx {
            assert_eq!(
                reg.rgctx("Assembly-CSharp.dll", 0x0600_0002),
                vec![(2, 4), (3, 0)],
                "{}: method RGCTX",
                profile.name
            );
            assert_eq!(
                reg.rgctx("Assembly-CSharp.dll", 0x0200_0003),
                vec![(1, 1)],
                "{}: type RGCTX",
                profile.name
            );
        } else {
            assert!(reg.rgctx("Assembly-CSharp.dll", 0x0600_0002).is_empty());
        }

        // Pre-v27 metadataUsages
        if profile.version < 27 {
            assert_eq!(
                reg.usage_at(f.usage_slot_0),
                Some((1, 0)),
                "{}: usage_at slot 0",
                profile.name
            );
            assert_eq!(
                reg.usage_at(f.usage_slot_1),
                Some((5, 7)),
                "{}: usage_at slot 1",
                profile.name
            );
        } else {
            assert_eq!(reg.usage_at(f.usage_slot_0), None, "{}", profile.name);
        }

        // Pre-v29 custom attribute generators (v24 CodeRegistration vs v27 CodeGenModule)
        if profile.version < 29 {
            assert_eq!(
                reg.custom_attribute_generator("Assembly-CSharp.dll", 0),
                Some(f.custom_attr_gen_va),
                "{}: custom_attribute_generator(0)",
                profile.name
            );
            assert_eq!(
                reg.custom_attribute_generator("Assembly-CSharp.dll", 1),
                None,
                "{}: custom_attribute_generator(1) out of bounds",
                profile.name
            );
        } else {
            assert_eq!(
                reg.custom_attribute_generator("Assembly-CSharp.dll", 0),
                None,
                "{}: v29+ has no custom attribute generators",
                profile.name
            );
        }
    }

    #[test]
    fn finds_registration_across_all_supported_il2cpp_versions() {
        let opts = FixtureOpts::default();
        for profile in PROFILES {
            verify_registration(profile, &opts);
        }
    }

    #[test]
    fn v24_2_and_v27_0_detect_12b_generic_table_even_with_single_row() {
        let opts = FixtureOpts {
            generic_rows: 1,
            ..FixtureOpts::default()
        };
        for name in ["v24.2", "v27.0"] {
            let profile = PROFILES.into_iter().find(|p| p.name == name).unwrap();
            verify_registration(profile, &opts);
        }
    }

    #[test]
    fn v29_0_and_v29_1_disambiguate_with_nonzero_adjacent_tables() {
        // v29.0 with reversePInvokeWrapperCount >= genericMethodTable rows (back=120 trap)
        let v29_0 = PROFILES.into_iter().find(|p| p.name == "v29.0").unwrap();
        verify_registration(
            v29_0,
            &FixtureOpts {
                generic_rows: 1,
                rev_pinvoke_count: 1,
                invoker_count: 2,
                ..FixtureOpts::default()
            },
        );
        // v29.1 with invokerPointersCount >= genericMethodTable rows (back=96 trap)
        let v29_1 = PROFILES.into_iter().find(|p| p.name == "v29.1").unwrap();
        verify_registration(
            v29_1,
            &FixtureOpts {
                generic_rows: 1,
                rev_pinvoke_count: 1,
                invoker_count: 1,
                ..FixtureOpts::default()
            },
        );
    }

    #[test]
    fn v27_1_and_v27_2_detect_rgctx_and_valuetype_fallback_with_va_zero_segment() {
        let v27_1 = PROFILES.into_iter().find(|p| p.name == "v27.1").unwrap();
        let v27_2 = PROFILES.into_iter().find(|p| p.name == "v27.2").unwrap();
        // With a RO PT_LOAD at VA 0, reading small inline indices as pointers must not
        // misclassify v27.1 as v27.2.
        verify_registration(
            v27_1,
            &FixtureOpts {
                map_va_zero: true,
                ..FixtureOpts::default()
            },
        );
        verify_registration(
            v27_2,
            &FixtureOpts {
                map_va_zero: true,
                ..FixtureOpts::default()
            },
        );
        // Without any module RGCTX entries, fallback uses Il2CppType bit 31 on VALUETYPE.
        verify_registration(
            v27_1,
            &FixtureOpts {
                emit_module_rgctx: false,
                ..FixtureOpts::default()
            },
        );
        verify_registration(
            v27_2,
            &FixtureOpts {
                emit_module_rgctx: false,
                ..FixtureOpts::default()
            },
        );
    }

    #[test]
    fn finds_registration_when_pointers_use_aarch64_relative_relocations() {
        let opts = FixtureOpts {
            use_relocations: true,
            ..FixtureOpts::default()
        };
        for name in ["v24.0", "v24.2", "v27.1", "v27.2", "v29.0", "v29.1"] {
            let profile = PROFILES.into_iter().find(|p| p.name == name).unwrap();
            verify_registration(profile, &opts);
        }
    }

    /// Minimal ELF32 ARM ET_DYN builder with separate executable `.text` and
    /// writable `.data` `PT_LOAD` segments plus optional `R_ARM_RELATIVE` `DT_REL`
    /// relocations and Thumb code pointers (bit 0 set).
    struct Elf32Builder {
        text: Vec<u8>,
        data: Vec<u8>,
        relocs: Vec<u32>,
        map_va_zero: bool,
    }

    impl Elf32Builder {
        fn new() -> Self {
            // Populate .text with valid ARM `bx lr` instructions (`0xe12f_ff1e`).
            let mut text = Vec::with_capacity(0x200);
            for _ in 0..128 {
                text.extend_from_slice(&0xe12f_ff1eu32.to_le_bytes());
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

        /// Writes `vals` as 32-bit pointer slots; when `relocate` is true, records
        /// an `R_ARM_RELATIVE` `DT_REL` entry for each non-zero slot (keeping the
        /// bias-zero addend in the slot, as ELF32 REL requires).
        fn alloc_ptrs(&mut self, vals: &[u64], relocate: bool) -> u64 {
            self.align(4);
            let va = DATA_VA + self.data.len() as u64;
            for (i, &v) in vals.iter().enumerate() {
                if relocate && v != 0 {
                    self.relocs.push((va + 4 * i as u64) as u32);
                }
                self.data.extend_from_slice(&(v as u32).to_le_bytes());
            }
            va
        }

        fn finish(mut self) -> Vec<u8> {
            let mut dynamic_va_sz = None;
            if !self.relocs.is_empty() {
                self.align(4);
                let rel_va = (DATA_VA + self.data.len() as u64) as u32;
                let rel_sz = (self.relocs.len() * 8) as u32;
                for &slot in &self.relocs {
                    self.data.extend_from_slice(&slot.to_le_bytes());
                    self.data.extend_from_slice(&23u32.to_le_bytes()); // R_ARM_RELATIVE
                }
                self.align(4);
                let dyn_va = (DATA_VA + self.data.len() as u64) as u32;
                for (tag, val) in [
                    (17u32, rel_va), // DT_REL
                    (18u32, rel_sz), // DT_RELSZ
                    (19u32, 8u32),   // DT_RELENT
                    (0u32, 0u32),    // DT_NULL
                ] {
                    self.data.extend_from_slice(&tag.to_le_bytes());
                    self.data.extend_from_slice(&val.to_le_bytes());
                }
                dynamic_va_sz = Some((dyn_va, 32u32));
            }

            let total_size = DATA_OFF as usize + self.data.len().max(0x100);
            let mut out = vec![0u8; total_size];

            let mut phdrs: Vec<(u32, u32, u32, u32, u32)> = Vec::new();
            if self.map_va_zero {
                phdrs.push((1, 0, 0, TEXT_OFF as u32, 4));
            }
            phdrs.push((
                1,
                TEXT_OFF as u32,
                TEXT_VA as u32,
                self.text.len() as u32,
                5,
            ));
            phdrs.push((
                1,
                DATA_OFF as u32,
                DATA_VA as u32,
                self.data.len() as u32,
                6,
            ));
            if let Some((dyn_va, dyn_sz)) = dynamic_va_sz {
                phdrs.push((
                    2,
                    (DATA_OFF as u32) + (dyn_va - DATA_VA as u32),
                    dyn_va,
                    dyn_sz,
                    6,
                ));
            }

            // ELF32 header (52 bytes)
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

    fn build_fixture_arm32(profile: Profile, opts: &FixtureOpts) -> BuiltFixture {
        let meta = build_metadata(profile);
        let mut elf = Elf32Builder::new();
        elf.map_va_zero = opts.map_va_zero;
        let rel = opts.use_relocations;

        // Use Thumb code pointers (bit 0 set) on Jump, Eval, and custom_attr_gen
        // and an ARM code pointer (4B aligned) on Get to test both modes.
        let method_jump_raw = (TEXT_VA + 0x10) | 1;
        let generic_eval_raw = (TEXT_VA + 0x42) | 1; // 2-byte aligned Thumb
        let generic_get_raw = TEXT_VA + 0x80; // 4-byte aligned ARM
        let invoker_va = (TEXT_VA + 0xc0) | 1;
        let rev_pinvoke_va = TEXT_VA + 0xe0;
        let adjustor_va = (TEXT_VA + 0x100) | 1;
        let custom_attr_gen_raw = (TEXT_VA + 0x120) | 1;

        // Allocate a 32-bit Il2CppType { u32 data; u32 bits; } (8B total)
        let alloc_il2cpp_type =
            |elf: &mut Elf32Builder, data: u64, data_is_ptr: bool, bits: u32| -> u64 {
                let va = elf.alloc_ptrs(&[data], rel && data_is_ptr);
                elf.alloc_u32(bits);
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

        let ty0 = alloc_il2cpp_type(
            &mut elf,
            0,
            false,
            make_bits(0x0001, kind::CLASS, false, false, false),
        );
        let ty1 = alloc_il2cpp_type(
            &mut elf,
            1,
            false,
            make_bits(0x0001, kind::VALUETYPE, false, false, true),
        );
        let ty2 = alloc_il2cpp_type(
            &mut elf,
            0,
            false,
            make_bits(0x0002, kind::I4, true, false, false),
        );
        let ty3 = alloc_il2cpp_type(
            &mut elf,
            0,
            false,
            make_bits(0x0001, kind::I4, false, true, false),
        );

        // Il2CppGenericInst #0 (8B on 32-bit: { u32 type_argc; Il2CppType** type_argv; })
        let inst0_argv = elf.alloc_ptrs(&[ty3], rel);
        let inst0 = elf.alloc_u32(1);
        elf.alloc_ptrs(&[inst0_argv], rel);

        // Il2CppGenericClass on 32-bit: +0 def/Il2CppType* (4B), +4 class_inst (4B)
        let gc0 = if profile.version < 27 {
            let va = elf.alloc_u32(1);
            elf.alloc_ptrs(&[inst0, 0, 0], rel);
            va
        } else {
            elf.alloc_ptrs(&[ty1, inst0, 0, 0], rel)
        };
        let ty4 = alloc_il2cpp_type(
            &mut elf,
            gc0,
            true,
            make_bits(0x0001, kind::GENERICINST, false, false, false),
        );
        let ty5 = alloc_il2cpp_type(
            &mut elf,
            1,
            false,
            make_bits(0x0000, kind::MVAR, false, false, false),
        );
        let ty6 = alloc_il2cpp_type(
            &mut elf,
            0,
            false,
            make_bits(0x0000, kind::VAR, false, false, false),
        );

        let types_arr = elf.alloc_ptrs(&[ty0, ty1, ty2, ty3, ty4, ty5, ty6], rel);
        let generic_classes_arr = elf.alloc_ptrs(&[gc0], rel);
        let generic_insts_arr = elf.alloc_ptrs(&[inst0], rel);

        // Il2CppMethodSpec (12B each — same on 32-bit and 64-bit)
        let method_specs_arr = elf.alloc_u32s(&[1, NONE, 0, 2, 0, NONE]);

        // Il2CppGenericMethodFunctionsDefinitions (12B or 16B — same on 32-bit and 64-bit)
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

        // 32-bit object field offsets (start at 8 for reference types / boxed structs)
        let fo_type0 = elf.alloc_u32s(&[0x08, 0x0c]);
        let fo_type1 = elf.alloc_u32s(&[0x08]);
        let field_offsets_arr = elf.alloc_ptrs(&[fo_type0, fo_type1], rel);

        // Il2CppTypeDefinitionSizes (16B each — same on 32-bit and 64-bit)
        let ts_type0 = elf.alloc_u32s(&[16, (-1i32) as u32, 4, 0]);
        let ts_type1 = elf.alloc_u32s(&[12, 4, 0, 0]);
        let type_sizes_arr = elf.alloc_ptrs(&[ts_type0, ts_type1], rel);

        // Pre-v27 metadataUsages slots (4B pointers on 32-bit)
        let usage_slot_0 = elf.alloc_u32(0);
        let usage_slot_1 = elf.alloc_u32(0);
        let metadata_usages_arr = elf.alloc_ptrs(&[usage_slot_0, usage_slot_1], rel);

        // Il2CppMetadataRegistration (16 32-bit words = 64 bytes)
        let _meta_reg = {
            let va = elf.alloc_u32(1); // +0 genericClassesCount
            elf.alloc_ptrs(&[generic_classes_arr], rel); // +4
            elf.alloc_u32(1); // +8 genericInstsCount
            elf.alloc_ptrs(&[generic_insts_arr], rel); // +12
            elf.alloc_u32(opts.generic_rows as u32); // +16 genericMethodTableCount
            elf.alloc_ptrs(&[gmt_arr], rel); // +20
            elf.alloc_u32(7); // +24 typesCount
            elf.alloc_ptrs(&[types_arr], rel); // +28
            elf.alloc_u32(2); // +32 methodSpecsCount
            elf.alloc_ptrs(&[method_specs_arr], rel); // +36
            elf.alloc_u32(2); // +40 fieldOffsetsCount (== type_count)
            elf.alloc_ptrs(&[field_offsets_arr], rel); // +44
            elf.alloc_u32(2); // +48 typeDefinitionsSizesCount (== type_count)
            elf.alloc_ptrs(&[type_sizes_arr], rel); // +52
            elf.alloc_u32(2); // +56 metadataUsagesCount
            elf.alloc_ptrs(&[metadata_usages_arr], rel); // +60
            va
        };

        let gen_ptrs_vec = vec![generic_eval_raw, generic_get_raw];
        let gen_ptrs_arr = elf.alloc_ptrs(&gen_ptrs_vec, rel);
        let inv_ptrs_vec = vec![invoker_va; opts.invoker_count];
        let inv_ptrs_arr = if opts.invoker_count > 0 {
            elf.alloc_ptrs(&inv_ptrs_vec, rel)
        } else {
            0
        };
        let rev_ptrs_vec = vec![rev_pinvoke_va; opts.rev_pinvoke_count];
        let rev_ptrs_arr = if opts.rev_pinvoke_count > 0 {
            elf.alloc_ptrs(&rev_ptrs_vec, rel)
        } else {
            0
        };
        let adjustor_thunks_arr = elf.alloc_ptrs(&[adjustor_va], rel);
        let custom_attr_gens_arr = elf.alloc_ptrs(&[custom_attr_gen_raw], rel);

        if let Some(back_64) = profile.code_reg_back {
            let back = back_64 / 2; // 4B words instead of 8B words
            let mod_name = elf.alloc_cstr("Assembly-CSharp.dll");
            let mod_methods = elf.alloc_ptrs(&[method_jump_raw, 0, 0], rel);
            let mod_invokers = elf.alloc_u32s(&[0, 0, 0]);

            let (rgctx_range_count, rgctx_ranges, rgctx_count, rgctxs) = if opts.emit_module_rgctx {
                let ranges = elf.alloc_u32s(&[0x0600_0002, 0, 2, 0x0200_0003, 2, 1]);
                let entries = if profile.is_v27_2_plus {
                    // On 32-bit v27.2+, Il2CppRGCTXDefinition is 8B (no padding!):
                    // `{ u32 kind; const void* data; }`
                    let d0 = elf.alloc_u32(4);
                    let d1 = elf.alloc_u32(0);
                    let d2 = elf.alloc_u32(1);
                    let va = elf.alloc_u32(2);
                    elf.alloc_ptrs(&[d0], rel);
                    elf.alloc_u32(3);
                    elf.alloc_ptrs(&[d1], rel);
                    elf.alloc_u32(1);
                    elf.alloc_ptrs(&[d2], rel);
                    va
                } else {
                    // 8-byte inline entries: `{ u32 kind; u32 data; }`
                    elf.alloc_u32s(&[2, 4, 3, 0, 1, 1])
                };
                (2u32, ranges, 3u32, entries)
            } else {
                (0u32, 0u64, 0u32, 0u64)
            };

            let v27_ca_ptr = if profile.version == 27 {
                custom_attr_gens_arr
            } else {
                0
            };
            let module = if profile.has_adjustor_thunks {
                let va = elf.alloc_ptrs(&[mod_name], rel); // +0
                elf.alloc_u32(3); // +4 methodPointerCount
                elf.alloc_ptrs(&[mod_methods], rel); // +8 methodPointers
                elf.alloc_u32(0); // +12 adjustorThunkCount
                elf.alloc_ptrs(&[0, mod_invokers], rel); // +16, +20
                elf.alloc_u32(0); // +24 reversePInvokeWrapperCount
                elf.alloc_ptrs(&[0], rel); // +28
                elf.alloc_u32(rgctx_range_count); // +32 rgctxRangesCount
                elf.alloc_ptrs(&[rgctx_ranges], rel); // +36 rgctxRanges
                elf.alloc_u32(rgctx_count); // +40 rgctxsCount
                elf.alloc_ptrs(&[rgctxs, 0, v27_ca_ptr], rel); // +44, +48, +52
                va
            } else {
                let va = elf.alloc_ptrs(&[mod_name], rel); // +0
                elf.alloc_u32(3); // +4 methodPointerCount
                elf.alloc_ptrs(&[mod_methods, mod_invokers], rel); // +8, +12
                elf.alloc_u32(0); // +16 reversePInvokeWrapperCount
                elf.alloc_ptrs(&[0], rel); // +20
                elf.alloc_u32(rgctx_range_count); // +24 rgctxRangesCount
                elf.alloc_ptrs(&[rgctx_ranges], rel); // +28 rgctxRanges
                elf.alloc_u32(rgctx_count); // +32 rgctxsCount
                elf.alloc_ptrs(&[rgctxs, 0, v27_ca_ptr], rel); // +36, +40, +44
                va
            };
            let modules_arr = elf.alloc_ptrs(&[module], rel);

            // Pad slightly before CodeRegistration so checked_sub(15*4) stays inside .data.
            elf.alloc_u32s(&[0xdead_beef; 8]);

            let code_reg_start = elf.alloc_u32(opts.rev_pinvoke_count as u32);
            elf.alloc_ptrs(&[rev_ptrs_arr], rel);
            elf.alloc_u32(gen_ptrs_vec.len() as u32);
            elf.alloc_ptrs(&[gen_ptrs_arr], rel);
            if profile.has_adjustor_thunks {
                elf.alloc_ptrs(&[adjustor_thunks_arr], rel);
                elf.alloc_u32(opts.invoker_count as u32);
                elf.alloc_ptrs(&[inv_ptrs_arr], rel);
            } else {
                elf.alloc_u32(opts.invoker_count as u32);
                elf.alloc_ptrs(&[inv_ptrs_arr], rel);
            }
            if profile.version < 27 {
                elf.alloc_u32(1);
                elf.alloc_ptrs(&[custom_attr_gens_arr], rel);
            }
            let written = (DATA_VA + elf.data.len() as u64) - code_reg_start;
            assert!(written <= back);
            let pad_words = ((back - written) / 4) as usize;
            elf.alloc_u32s(&vec![0u32; pad_words]);
            assert_eq!((DATA_VA + elf.data.len() as u64) - code_reg_start, back);
            elf.alloc_u32(1); // codeGenModulesCount at +back
            elf.alloc_ptrs(&[modules_arr], rel); // codeGenModules at +back+4
        } else {
            // v24.0 / v24.1 flat methodPointers
            let flat_methods = elf.alloc_ptrs(&[method_jump_raw], rel);
            elf.alloc_u32(1);
            elf.alloc_ptrs(&[flat_methods], rel);
            elf.alloc_u32(opts.rev_pinvoke_count as u32);
            elf.alloc_ptrs(&[rev_ptrs_arr], rel);
            elf.alloc_u32(gen_ptrs_vec.len() as u32);
            elf.alloc_ptrs(&[gen_ptrs_arr], rel);
            elf.alloc_u32(opts.invoker_count as u32);
            elf.alloc_ptrs(&[inv_ptrs_arr], rel);
            elf.alloc_u32(1);
            elf.alloc_ptrs(&[custom_attr_gens_arr], rel);
        }

        BuiltFixture {
            elf: elf.finish(),
            meta,
            method_jump_va: method_jump_raw & !1,
            generic_eval_va: generic_eval_raw & !1,
            generic_get_va: generic_get_raw & !1,
            custom_attr_gen_va: custom_attr_gen_raw & !1,
            usage_slot_0,
            usage_slot_1,
        }
    }

    fn verify_registration_arm32(profile: Profile, opts: &FixtureOpts) {
        let f = build_fixture_arm32(profile, opts);
        let image = Image::parse(&f.elf).expect("ELF32 ARM parses");
        assert!(image.is_32bit());
        assert_eq!(image.pointer_size(), 4);
        let meta = Metadata::parse(&f.meta).expect("metadata parses");
        let reg = Registration::find(&image, &meta)
            .unwrap_or_else(|e| panic!("ARM32 {}: Registration::find failed: {e}", profile.name));

        assert_eq!(
            reg.has_adjustor_thunks, profile.has_adjustor_thunks,
            "ARM32 {}: has_adjustor_thunks",
            profile.name
        );
        assert_eq!(
            reg.is_v27_2_plus, profile.is_v27_2_plus,
            "ARM32 {}: is_v27_2_plus",
            profile.name
        );

        // Method pointer strips Thumb bit 0 while method_pointer_raw preserves it.
        assert_eq!(
            reg.method_pointer("Assembly-CSharp.dll", 0x0600_0001),
            Some(f.method_jump_va),
            "ARM32 {}: Jump method_pointer",
            profile.name
        );
        assert_eq!(
            reg.method_pointer_raw("Assembly-CSharp.dll", 0x0600_0001),
            Some(f.method_jump_va | 1),
            "ARM32 {}: Jump method_pointer_raw preserves Thumb bit",
            profile.name
        );
        assert_eq!(reg.method_pointer("Assembly-CSharp.dll", 0x0600_0002), None);

        // Generic method bodies strip Thumb bit 0 and handle 12B vs 16B stride.
        let mut expected_bodies = vec![(0, f.generic_eval_va)];
        if opts.generic_rows >= 2 {
            expected_bodies.push((1, f.generic_get_va));
        }
        assert_eq!(
            reg.generic_method_bodies(),
            expected_bodies,
            "ARM32 {}: generic_method_bodies",
            profile.name
        );

        // Types, byref bit, generic class, field offsets (8B object header), type sizes.
        assert_eq!(
            reg.type_use(2),
            TypeUse {
                ty: Ty::Primitive(kind::I4),
                by_ref: true,
                attrs: 0x0002,
            }
        );
        assert_eq!(
            reg.type_use(3),
            TypeUse {
                ty: Ty::Primitive(kind::I4),
                by_ref: false,
                attrs: 0x0001,
            }
        );
        assert_eq!(
            reg.ty(4),
            Ty::GenericInst {
                def: 1,
                value_type: true,
                args: vec![Ty::Primitive(kind::I4)],
            }
        );
        assert_eq!(reg.field_offset(0, 0), Some(0x08));
        assert_eq!(reg.field_offset(0, 1), Some(0x0c));
        assert_eq!(reg.field_offset(1, 0), Some(0x08));
        assert_eq!(reg.type_size(0), Some((16, -1, 4, 0)));
        assert_eq!(reg.type_size(1), Some((12, 4, 0, 0)));

        // RGCTX (8B pointer-indirect on 32-bit v27.2+, 8B inline on pre-v27.2)
        if profile.code_reg_back.is_none() || opts.emit_module_rgctx {
            assert_eq!(
                reg.rgctx("Assembly-CSharp.dll", 0x0600_0002),
                vec![(2, 4), (3, 0)],
                "ARM32 {}: method RGCTX",
                profile.name
            );
            assert_eq!(
                reg.rgctx("Assembly-CSharp.dll", 0x0200_0003),
                vec![(1, 1)],
                "ARM32 {}: type RGCTX",
                profile.name
            );
        }

        // Pre-v27 metadataUsages & pre-v29 customAttributeGenerators (Thumb bit stripped)
        if profile.version < 27 {
            assert_eq!(reg.usage_at(f.usage_slot_0), Some((1, 0)));
            assert_eq!(reg.usage_at(f.usage_slot_1), Some((5, 7)));
        } else {
            assert_eq!(reg.usage_at(f.usage_slot_0), None);
        }
        if profile.version < 29 {
            assert_eq!(
                reg.custom_attribute_generator("Assembly-CSharp.dll", 0),
                Some(f.custom_attr_gen_va)
            );
        } else {
            assert_eq!(
                reg.custom_attribute_generator("Assembly-CSharp.dll", 0),
                None
            );
        }

        // End-to-end assembly rebuild + fathom_cil round-trip parse on 32-bit ARM!
        let written = crate::write_assemblies(&f.elf, &f.meta)
            .unwrap_or_else(|e| panic!("ARM32 {}: write_assemblies failed: {e}", profile.name));
        assert_eq!(written.len(), 1);
        assert_eq!(written[0].name, "Assembly-CSharp.dll");
        let parsed = fathom_cil::Assembly::parse(&written[0].bytes)
            .unwrap_or_else(|e| panic!("ARM32 {}: fathom_cil parse failed: {e}", profile.name));
        assert!(
            parsed
                .metadata
                .tables
                .row_count(fathom_cil::TableId::TypeDef)
                >= 2
        );
    }

    #[test]
    fn finds_arm32_registration_across_all_supported_il2cpp_versions() {
        let opts = FixtureOpts {
            use_relocations: true,
            ..FixtureOpts::default()
        };
        for profile in PROFILES {
            verify_registration_arm32(profile, &opts);
        }
        // Also test unrelocated v27.1 vs v27.2 fallback (VALUETYPE bit 31) and
        // VA-0 RO segment on 32-bit ARM.
        for name in ["v27.1", "v27.2"] {
            let profile = PROFILES.into_iter().find(|p| p.name == name).unwrap();
            verify_registration_arm32(
                profile,
                &FixtureOpts {
                    use_relocations: false,
                    map_va_zero: true,
                    ..FixtureOpts::default()
                },
            );
            verify_registration_arm32(
                profile,
                &FixtureOpts {
                    use_relocations: true,
                    emit_module_rgctx: false,
                    ..FixtureOpts::default()
                },
            );
        }
    }
}
