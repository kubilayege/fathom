//! `global-metadata.dat`: the definitions IL2CPP keeps from the assemblies
//! it compiled. Versions 24 (24.0–24.5, Unity 2018.3–2020.1), 27 (Unity
//! 2020.2–2021.1), 29 (Unity 2021.3–2022.2), 31 (Unity 2022.3–6000.0), 39
//! (Unity 6000.1 and later), and 107 (Unity 6000.5).
//!
//! Indices are positions in the tables below; `NONE` (all bits set) marks a
//! missing index. Type references (`type_index`) point into the
//! `Il2CppType` table that lives in the library, read by
//! [`crate::registration`].
//!
//! Version 39 gives each section a row count besides its offset and size,
//! and writes some indices as narrow as their target table allows: type
//! indices, type definition indices, generic container indices and
//! parameter indices take 1, 2 or 4 bytes (all bits set still meaning
//! none). A type index is as wide as a parameter row has bytes beyond its
//! name and token, since the `Il2CppType` table is in the library; the
//! others follow their table's row count. It drops a type definition's
//! element type and a string literal's length (the next literal's start
//! ends it), and adds a module token to an assembly. The row sizes this
//! gives are checked for every table on reading.
//!
//! Version 107 narrows more indices the same way: where a type's fields,
//! events, properties, nested types, interfaces and interface offsets
//! start, the field of a default value and of a field reference, and a
//! generic container's parameters, whose count and kind also shrink to two
//! bytes and one. It adds a section (inline arrays) before the images.

use crate::Result;

const MAGIC: u32 = 0xfab1_1baf;
/// The metadata versions read.
pub const VERSIONS: [u32; 6] = [24, 27, 29, 31, 39, 107];
pub const NONE: u32 = u32::MAX;

/// The structural metadata layout variant detected from the header and tables.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Layout {
    V24_0,
    V24_1,
    V24_2,
    V27,
    V29,
    V31,
    V39,
    V107,
}

/// The bytes of the indices whose width varies (versions 39 and 107).
#[derive(Clone, Copy, Debug, PartialEq)]
struct Widths {
    ty: usize,
    def: usize,
    container: usize,
    parameter: usize,
    field: usize,
    event: usize,
    property: usize,
    nested: usize,
    interface: usize,
    interface_offset: usize,
    generic_parameter: usize,
}

/// How many bytes index a table of `count` rows, all bits set kept for
/// none.
fn index_width(count: usize) -> usize {
    if count <= 0xff {
        1
    } else if count <= 0xffff {
        2
    } else {
        4
    }
}

/// Reads a row's fields in order.
struct Cursor<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl<'a> Cursor<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, at: 0 }
    }

    fn u32(&mut self) -> u32 {
        let v = u32_at(self.bytes, self.at);
        self.at += 4;
        v
    }

    fn u16(&mut self) -> u16 {
        let v = u16_at(self.bytes, self.at);
        self.at += 2;
        v
    }

    /// An index `width` bytes wide; all bits set is none.
    fn index(&mut self, width: usize) -> u32 {
        let v = match width {
            1 => u32::from(self.bytes[self.at]).wrapping_add(1) as u8 as u32,
            2 => u32::from(u16_at(self.bytes, self.at)).wrapping_add(1) & 0xffff,
            _ => u32_at(self.bytes, self.at).wrapping_add(1),
        };
        self.at += width;
        // Shifted by one so that all bits set (none) is zero.
        v.wrapping_sub(1)
    }
}

#[derive(Clone, Copy)]
struct Table<'a> {
    bytes: &'a [u8],
    row: usize,
}

impl<'a> Table<'a> {
    fn len(&self) -> usize {
        self.bytes.len() / self.row
    }

    fn row(&self, index: u32) -> Option<&'a [u8]> {
        let start = (index as usize).checked_mul(self.row)?;
        self.bytes.get(start..start.checked_add(self.row)?)
    }
}

fn u16_at(bytes: &[u8], at: usize) -> u16 {
    u16::from_le_bytes(bytes[at..at + 2].try_into().expect("row width"))
}

fn u32_at(bytes: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(bytes[at..at + 4].try_into().expect("row width"))
}

pub struct Metadata<'a> {
    data: &'a [u8],
    pub version: u32,
    pub layout: Layout,
    pub(crate) has_assembly_hash_value: bool,
    widths: Widths,
    /// The Il2CppType index of `System.Enum` (version 39 writes an enum's
    /// underlying type where its base type would be).
    enum_type: u32,
    strings: &'a [u8],
    string_literals: Table<'a>,
    string_literal_data: &'a [u8],
    events: Table<'a>,
    properties: Table<'a>,
    methods: Table<'a>,
    parameter_defaults: Table<'a>,
    field_defaults: Table<'a>,
    default_data: &'a [u8],
    parameters: Table<'a>,
    fields: Table<'a>,
    generic_parameters: Table<'a>,
    generic_constraints: Table<'a>,
    generic_containers: Table<'a>,
    nested_types: Table<'a>,
    interfaces: Table<'a>,
    vtable_methods: Table<'a>,
    interface_offsets: Table<'a>,
    types: Table<'a>,
    rgctx_entries: Table<'a>,
    images: Table<'a>,
    assemblies: Table<'a>,
    metadata_usage_pairs: Table<'a>,
    field_refs: Table<'a>,
    referenced_assemblies: Table<'a>,
    attribute_data: &'a [u8],
    attribute_ranges: Table<'a>,
    attribute_type_ranges: Table<'a>,
    attribute_types: Table<'a>,
}

#[derive(Clone, Copy, Debug)]
pub struct TypeDef<'a> {
    pub name: &'a str,
    pub namespace: &'a str,
    pub custom_attribute_index: u32,
    pub byval_type: u32,
    pub declaring_type: u32,
    pub parent: u32,
    pub element_type: u32,
    pub rgctx_start: u32,
    pub rgctx_count: u32,
    pub generic_container: u32,
    pub flags: u32,
    pub field_start: u32,
    pub method_start: u32,
    pub event_start: u32,
    pub property_start: u32,
    pub nested_start: u32,
    pub interfaces_start: u32,
    pub vtable_start: u32,
    pub interface_offsets_start: u32,
    pub method_count: u16,
    pub property_count: u16,
    pub field_count: u16,
    pub event_count: u16,
    pub nested_count: u16,
    pub vtable_count: u16,
    pub interfaces_count: u16,
    pub interface_offsets_count: u16,
    pub bits: u32,
    pub packing: Option<u16>,
    pub token: u32,
}

impl TypeDef<'_> {
    pub fn is_value_type(&self) -> bool {
        self.bits & 1 != 0
    }

    pub fn is_enum(&self) -> bool {
        self.bits & 2 != 0
    }

    /// The packing size given in a `StructLayout`, when one was.
    pub fn packing(&self) -> Option<u16> {
        self.packing
    }
}

#[derive(Clone, Copy, Debug)]
pub struct MethodDef<'a> {
    pub name: &'a str,
    pub declaring_type: u32,
    pub return_type: u32,
    pub return_parameter_token: u32,
    pub parameter_start: u32,
    pub custom_attribute_index: u32,
    pub generic_container: u32,
    pub method_index: u32,
    pub rgctx_start: u32,
    pub rgctx_count: u32,
    pub token: u32,
    pub flags: u16,
    pub impl_flags: u16,
    pub slot: u16,
    pub parameter_count: u16,
}

#[derive(Clone, Copy, Debug)]
pub struct ParameterDef<'a> {
    pub name: &'a str,
    pub token: u32,
    pub custom_attribute_index: u32,
    pub type_index: u32,
}

#[derive(Clone, Copy, Debug)]
pub struct FieldDef<'a> {
    pub name: &'a str,
    pub type_index: u32,
    pub custom_attribute_index: u32,
    pub token: u32,
}

#[derive(Clone, Copy, Debug)]
pub struct PropertyDef<'a> {
    pub name: &'a str,
    /// Getter and setter as offsets from the type's first method.
    pub get: u32,
    pub set: u32,
    pub flags: u32,
    pub custom_attribute_index: u32,
    pub token: u32,
}

#[derive(Clone, Copy, Debug)]
pub struct EventDef<'a> {
    pub name: &'a str,
    pub type_index: u32,
    pub add: u32,
    pub remove: u32,
    pub raise: u32,
    pub custom_attribute_index: u32,
    pub token: u32,
}

#[derive(Clone, Copy, Debug)]
pub struct GenericContainer {
    /// The type or method definition that owns the parameters.
    pub owner: u32,
    pub count: u32,
    pub is_method: bool,
    pub parameter_start: u32,
}

#[derive(Clone, Copy, Debug)]
pub struct GenericParameter<'a> {
    pub container: u32,
    pub name: &'a str,
    pub constraint_start: u16,
    pub constraint_count: u16,
    pub number: u16,
    pub flags: u16,
}

#[derive(Clone, Copy, Debug)]
pub struct Image<'a> {
    pub name: &'a str,
    pub assembly: u32,
    pub type_start: u32,
    pub type_count: u32,
    pub exported_type_start: u32,
    pub exported_type_count: u32,
    pub entry_point: u32,
    pub token: u32,
    pub attribute_start: u32,
    pub attribute_count: u32,
}

#[derive(Clone, Copy, Debug)]
pub struct AssemblyDef<'a> {
    pub image: u32,
    pub token: u32,
    pub custom_attribute_index: u32,
    pub referenced_start: u32,
    pub referenced_count: u32,
    pub name: &'a str,
    pub culture: &'a str,
    pub hash_algorithm: u32,
    pub flags: u32,
    pub version: [u16; 4],
    pub public_key_token: [u8; 8],
    /// The public key; empty when the assembly has none.
    pub public_key: &'a [u8],
}

/// A default value: the Il2CppType of the data and where it starts.
#[derive(Clone, Copy, Debug)]
pub struct DefaultValue {
    pub type_index: u32,
    pub data: u32,
}

impl<'a> Metadata<'a> {
    pub fn parse(data: &'a [u8]) -> Result<Self> {
        let word = |at: usize| -> Result<u32> {
            data.get(at..at + 4)
                .map(|b| u32::from_le_bytes(b.try_into().expect("four bytes")))
                .ok_or_else(|| "The metadata file is truncated".to_string())
        };
        if word(0)? != MAGIC {
            return Err("The metadata file does not start with the IL2CPP signature".into());
        }
        let version = word(4)?;
        if !VERSIONS.contains(&version) {
            return Err(format!(
                "IL2CPP metadata version {version} is not supported yet (versions 24, 27, 29, 31, \
                 39, and 107 are)"
            ));
        }
        // Each section: offset and size; version 39 adds the row count.
        let v39 = version >= 39;
        let entry = if v39 { 12 } else { 8 };
        // Header section count varies in v24:
        //   v24.0 / v24.1: 33 sections (272 bytes, has rgctxEntries at 20)
        //   v24.2 - v24.5: 32 sections (264 bytes, first section at 264)
        //   v27 / v29 / v31: 31 sections (256 bytes)
        //   v39: 31 sections * 12 bytes + 8 = 380 bytes
        //   v107: 32 sections * 12 bytes + 8 = 392 bytes
        let header_sections = if version == 24 {
            // Sections 0..=19 sit at identical header offsets across all v24
            // sub-versions; cross-check the minimum non-zero section offset
            // with methods/types row divisibility so aligned or reordered
            // v24.2+ headers are still recognized.
            let min_offset = (0..20usize)
                .filter_map(|i| {
                    let off = word(8 + i * 8).ok()? as usize;
                    (off > 0).then_some(off)
                })
                .min();
            let methods_len = word(12 + 5 * 8)? as usize;
            let types_len = word(12 + 19 * 8)? as usize;
            let v24_0_rows = methods_len.is_multiple_of(56) && types_len.is_multiple_of(104);
            let v24_1_rows = methods_len.is_multiple_of(52) && types_len.is_multiple_of(100);
            let v24_2_rows = methods_len.is_multiple_of(32) && types_len.is_multiple_of(92);
            if min_offset == Some(264)
                || (v24_2_rows && !v24_0_rows && !v24_1_rows && (methods_len > 0 || types_len > 0))
            {
                32
            } else {
                33
            }
        } else if version >= 107 {
            32
        } else {
            31
        };
        let header = 8 + header_sections * entry;
        let section = |index: usize| -> Result<&'a [u8]> {
            let start = word(8 + index * entry)? as usize;
            let size = word(12 + index * entry)? as usize;
            start
                .checked_add(size)
                .filter(|_| start >= header)
                .and_then(|end| data.get(start..end))
                .ok_or_else(|| format!("Metadata section {index} lies outside the file"))
        };
        let count = |index: usize| -> Result<usize> { Ok(word(16 + index * entry)? as usize) };
        let widths = if v39 {
            // Version 107 narrows these too.
            let narrow = |index: usize| -> Result<usize> {
                Ok(if version >= 107 {
                    index_width(count(index)?)
                } else {
                    4
                })
            };
            let parameters = count(10)?;
            Widths {
                ty: section(10)?
                    .len()
                    .checked_div(parameters)
                    .and_then(|row| row.checked_sub(8))
                    .filter(|w| matches!(w, 1 | 2 | 4))
                    .unwrap_or(4),
                def: index_width(count(19)?),
                container: index_width(count(14)?),
                parameter: index_width(parameters),
                field: narrow(11)?,
                event: narrow(3)?,
                property: narrow(4)?,
                nested: narrow(15)?,
                interface: narrow(16)?,
                interface_offset: narrow(18)?,
                generic_parameter: narrow(12)?,
            }
        } else {
            Widths {
                ty: 4,
                def: 4,
                container: 4,
                parameter: 4,
                field: 4,
                event: 4,
                property: 4,
                nested: 4,
                interface: 4,
                interface_offset: 4,
                generic_parameter: 4,
            }
        };
        let layout = match version {
            24 if header_sections == 32 => Layout::V24_2,
            24 => {
                let images_bytes = section(21)?;
                let methods_bytes = section(5)?;
                let params_bytes = section(10)?;
                let fields_bytes = section(11)?;
                let types_bytes = section(19)?;
                let v24_0_fits = images_bytes.len().is_multiple_of(32)
                    && methods_bytes.len().is_multiple_of(56)
                    && params_bytes.len().is_multiple_of(16)
                    && fields_bytes.len().is_multiple_of(16)
                    && types_bytes.len().is_multiple_of(104)
                    && (images_bytes.is_empty()
                        || images_bytes.chunks_exact(32).all(|r| u32_at(r, 28) == 1));
                let v24_1_fits = images_bytes.len().is_multiple_of(40)
                    && methods_bytes.len().is_multiple_of(52)
                    && params_bytes.len().is_multiple_of(12)
                    && fields_bytes.len().is_multiple_of(12)
                    && types_bytes.len().is_multiple_of(100);
                if v24_0_fits && !v24_1_fits {
                    Layout::V24_0
                } else if v24_1_fits && !v24_0_fits {
                    Layout::V24_1
                } else if v24_0_fits && !images_bytes.is_empty() {
                    Layout::V24_0
                } else {
                    Layout::V24_1
                }
            }
            27 => Layout::V27,
            29 => Layout::V29,
            31 => Layout::V31,
            39 => Layout::V39,
            _ => Layout::V107,
        };
        let w = widths;
        let table = |index: usize, row: usize| -> Result<Table<'a>> {
            let bytes = section(index)?;
            let whole =
                bytes.len().is_multiple_of(row) && (!v39 || bytes.len() / row == count(index)?);
            if !whole {
                return Err(format!(
                    "Metadata section {index} is not a whole number of {row}-byte rows"
                ));
            }
            Ok(Table { bytes, row })
        };
        let empty_table = |row: usize| Table { bytes: &[], row };
        let v24_0 = layout == Layout::V24_0;
        let has_rgctx_in_meta = matches!(layout, Layout::V24_0 | Layout::V24_1);
        // +1 after section 19 when rgctxEntries (v24.0, v24.1) or the inline
        // arrays (v107) are at 20.
        let shift = usize::from(has_rgctx_in_meta || layout == Layout::V107);
        let images_sec = 20 + shift;
        let assemblies_sec = 21 + shift;
        let images_row = if v24_0 { 32 } else { 32 + 2 * w.def };
        let images = table(images_sec, images_row)?;
        let assemblies_bytes = section(assemblies_sec)?;
        let (assemblies_row, has_assembly_hash_value) = if v39 {
            (68, false)
        } else if version == 24 {
            let img_count = images.len();
            if v24_0 {
                (68, true)
            } else if img_count > 0 && assemblies_bytes.len() == img_count * 64 {
                (64, false)
            } else if assemblies_bytes.len().is_multiple_of(68) {
                (68, true)
            } else {
                (64, false)
            }
        } else {
            (64, false)
        };
        let assemblies = table(assemblies_sec, assemblies_row)?;
        let rgctx_entries = if has_rgctx_in_meta {
            table(20, 8)?
        } else {
            empty_table(8)
        };
        let (metadata_usage_pairs, field_refs_sec, ref_asms_sec) = if version < 27 {
            let _ = table(22 + shift, 8)?; // metadataUsageLists
            (table(23 + shift, 8)?, 24 + shift, 25 + shift)
        } else {
            (empty_table(8), 22 + shift, 23 + shift)
        };
        let (attribute_data, attribute_ranges, attribute_type_ranges, attribute_types) =
            if version >= 29 {
                (
                    section(24 + shift)?,
                    table(25 + shift, 8)?,
                    empty_table(12),
                    empty_table(4),
                )
            } else {
                let (info_sec, types_sec) = if version < 27 {
                    (26 + shift, 27 + shift)
                } else {
                    (24, 25)
                };
                let info_row = if v24_0 { 8 } else { 12 };
                (
                    &[][..],
                    empty_table(8),
                    table(info_sec, info_row)?,
                    table(types_sec, 4)?,
                )
            };
        let event_row = if v24_0 { 28 } else { 20 + w.ty };
        let prop_row = if v24_0 { 24 } else { 20 };
        let method_row = match layout {
            Layout::V24_0 => 56,
            Layout::V24_1 => 52,
            Layout::V24_2 | Layout::V27 | Layout::V29 => 32,
            Layout::V31 | Layout::V39 | Layout::V107 => {
                20 + w.def + w.ty + w.parameter + w.container
            }
        };
        let param_row = if v24_0 { 16 } else { 8 + w.ty };
        let field_row = if v24_0 { 16 } else { 8 + w.ty };
        let type_row = match layout {
            Layout::V24_0 => 104,
            Layout::V24_1 => 100,
            Layout::V24_2 => 92,
            Layout::V27 | Layout::V29 | Layout::V31 => 88,
            // Eight starts of four bytes each on version 39.
            Layout::V39 | Layout::V107 => {
                44 + 3 * w.ty
                    + w.container
                    + w.field
                    + w.event
                    + w.property
                    + w.nested
                    + w.interface
                    + w.interface_offset
            }
        };
        let mut metadata = Self {
            data,
            version,
            layout,
            has_assembly_hash_value,
            widths,
            enum_type: NONE,
            string_literals: table(0, if v39 { 4 } else { 8 })?,
            string_literal_data: section(1)?,
            strings: section(2)?,
            events: table(3, event_row)?,
            properties: table(4, prop_row)?,
            methods: table(5, method_row)?,
            parameter_defaults: table(6, 4 + w.parameter + w.ty)?,
            field_defaults: table(7, 4 + w.field + w.ty)?,
            default_data: section(8)?,
            parameters: table(10, param_row)?,
            fields: table(11, field_row)?,
            generic_parameters: table(12, 12 + w.container)?,
            generic_constraints: table(13, w.ty)?,
            generic_containers: table(
                14,
                if version >= 107 {
                    7 + w.generic_parameter
                } else {
                    16
                },
            )?,
            nested_types: table(15, 4)?,
            interfaces: table(16, w.ty)?,
            vtable_methods: table(17, 4)?,
            interface_offsets: table(18, 4 + w.ty)?,
            types: table(19, type_row)?,
            rgctx_entries,
            images,
            assemblies,
            metadata_usage_pairs,
            field_refs: table(field_refs_sec, w.field + w.ty)?,
            referenced_assemblies: table(ref_asms_sec, 4)?,
            attribute_data,
            attribute_ranges,
            attribute_type_ranges,
            attribute_types,
        };
        if v39 {
            metadata.enum_type = (0..metadata.type_count())
                .filter_map(|t| metadata.type_def(t))
                .find(|d| d.namespace == "System" && d.name == "Enum")
                .map_or(NONE, |d| d.byval_type);
        }
        Ok(metadata)
    }

    /// Whether method pointers live per-assembly in `Il2CppCodeGenModule`
    /// (`v24.2+`) rather than a single flat array in `Il2CppCodeRegistration`.
    pub fn has_code_gen_modules(&self) -> bool {
        self.layout >= Layout::V24_2
    }

    /// Decodes an `EncodedMethodIndex` (from `vtable_methods` or pre-v27
    /// `metadataUsagePairs`) into `(kind, index)`.
    pub fn decode_encoded_index(&self, encoded: u32) -> (u8, u32) {
        let kind = (encoded >> 29) as u8;
        let index = if self.version >= 27 {
            (encoded & 0x1fff_fffe) >> 1
        } else {
            encoded & 0x1fff_ffff
        };
        (kind, index)
    }

    /// All `(destination_index, encoded_source_index)` pairs from pre-v27
    /// `metadataUsagePairs`.
    pub fn metadata_usage_pairs(&self) -> Vec<(u32, u32)> {
        (0..self.metadata_usage_pairs.len() as u32)
            .filter_map(|i| {
                let pair = self.metadata_usage_pairs.row(i)?;
                Some((u32_at(pair, 0), u32_at(pair, 4)))
            })
            .collect()
    }

    /// One `Il2CppRGCTXDefinition` from pre-v24.2 metadata (`v24.0`/`v24.1`),
    /// as `(kind, data_index)`.
    pub fn rgctx_entry(&self, index: u32) -> Option<(i32, u32)> {
        let r = self.rgctx_entries.row(index)?;
        Some((u32_at(r, 0) as i32, u32_at(r, 4)))
    }

    pub fn bytes(&self) -> &'a [u8] {
        self.data
    }

    pub fn string(&self, offset: u32) -> &'a str {
        let Some(bytes) = self.strings.get(offset as usize..) else {
            return "";
        };
        let end = bytes.iter().position(|&b| b == 0).unwrap_or(bytes.len());
        std::str::from_utf8(&bytes[..end]).unwrap_or("")
    }

    pub fn type_count(&self) -> u32 {
        self.types.len() as u32
    }

    pub fn method_count(&self) -> u32 {
        self.methods.len() as u32
    }

    pub fn field_count(&self) -> u32 {
        self.fields.len() as u32
    }

    pub fn image_count(&self) -> u32 {
        self.images.len() as u32
    }

    pub fn assembly_count(&self) -> u32 {
        self.assemblies.len() as u32
    }

    pub fn string_literal_count(&self) -> u32 {
        self.string_literals.len() as u32
    }

    pub fn type_def(&self, index: u32) -> Option<TypeDef<'a>> {
        let w = self.widths;
        let mut c = Cursor::new(self.types.row(index)?);
        let name = self.string(c.u32());
        let namespace = self.string(c.u32());
        let custom_attribute_index = if self.layout == Layout::V24_0 {
            c.u32()
        } else {
            NONE
        };
        let byval_type = c.index(w.ty);
        if self.version == 24 {
            let _byref_type = c.u32();
        }
        let declaring_type = c.index(w.ty);
        let parent = c.index(w.ty);
        let element_type = if self.version >= 39 {
            NONE
        } else {
            c.index(w.ty)
        };
        let (rgctx_start, rgctx_count) = if matches!(self.layout, Layout::V24_0 | Layout::V24_1) {
            (c.u32(), c.u32())
        } else {
            (NONE, 0)
        };
        let mut d = TypeDef {
            name,
            namespace,
            custom_attribute_index,
            byval_type,
            declaring_type,
            parent,
            element_type,
            rgctx_start,
            rgctx_count,
            generic_container: c.index(w.container),
            flags: c.u32(),
            field_start: c.index(w.field),
            method_start: c.u32(),
            event_start: c.index(w.event),
            property_start: c.index(w.property),
            nested_start: c.index(w.nested),
            interfaces_start: c.index(w.interface),
            vtable_start: c.u32(),
            interface_offsets_start: c.index(w.interface_offset),
            method_count: c.u16(),
            property_count: c.u16(),
            field_count: c.u16(),
            event_count: c.u16(),
            nested_count: c.u16(),
            vtable_count: c.u16(),
            interfaces_count: c.u16(),
            interface_offsets_count: c.u16(),
            bits: c.u32(),
            packing: None,
            token: c.u32(),
        };
        d.packing = if self.version >= 29 {
            // packing_size (bits 6..9) holds the log2 code; the specified one
            // (bits 12..15) is kept when bit 10 says packing was not default.
            (d.bits >> 10 & 1 == 0).then(|| {
                let code = (d.bits >> 12) & 0xf;
                if code == 0 { 0 } else { 1 << (code - 1) }
            })
        } else {
            // Pre-v29 stores packing_size directly in bits 6..9 (0 = default).
            let code = (d.bits >> 6) & 0xf;
            (code != 0).then(|| 1u16 << (code - 1))
        };
        // Version 39 keeps an enum's underlying type where the base type
        // goes; the base type is System.Enum.
        if self.version >= 39 {
            if d.is_enum() {
                d.element_type = d.parent;
                d.parent = self.enum_type;
            } else {
                d.element_type = d.byval_type;
            }
        }
        Some(d)
    }

    pub fn method(&self, index: u32) -> Option<MethodDef<'a>> {
        let w = self.widths;
        let mut c = Cursor::new(self.methods.row(index)?);
        let name = self.string(c.u32());
        let declaring_type = c.index(w.def);
        let return_type = c.index(w.ty);
        let return_parameter_token = if self.version >= 31 { c.u32() } else { 0 };
        let parameter_start = c.index(w.parameter);
        let custom_attribute_index = if self.layout == Layout::V24_0 {
            c.u32()
        } else {
            NONE
        };
        let generic_container = c.index(w.container);
        let (method_index, rgctx_start, rgctx_count) =
            if matches!(self.layout, Layout::V24_0 | Layout::V24_1) {
                let method_index = c.u32();
                let _invoker_index = c.u32();
                let _delegate_wrapper_index = c.u32();
                let rgctx_start = c.u32();
                let rgctx_count = c.u32();
                (method_index, rgctx_start, rgctx_count)
            } else {
                (NONE, NONE, 0)
            };
        Some(MethodDef {
            name,
            declaring_type,
            return_type,
            return_parameter_token,
            parameter_start,
            custom_attribute_index,
            generic_container,
            method_index,
            rgctx_start,
            rgctx_count,
            token: c.u32(),
            flags: c.u16(),
            impl_flags: c.u16(),
            slot: c.u16(),
            parameter_count: c.u16(),
        })
    }

    pub fn parameter(&self, index: u32) -> Option<ParameterDef<'a>> {
        let mut c = Cursor::new(self.parameters.row(index)?);
        let name = self.string(c.u32());
        let token = c.u32();
        let custom_attribute_index = if self.layout == Layout::V24_0 {
            c.u32()
        } else {
            NONE
        };
        Some(ParameterDef {
            name,
            token,
            custom_attribute_index,
            type_index: c.index(self.widths.ty),
        })
    }

    pub fn field(&self, index: u32) -> Option<FieldDef<'a>> {
        let mut c = Cursor::new(self.fields.row(index)?);
        let name = self.string(c.u32());
        let type_index = c.index(self.widths.ty);
        let custom_attribute_index = if self.layout == Layout::V24_0 {
            c.u32()
        } else {
            NONE
        };
        Some(FieldDef {
            name,
            type_index,
            custom_attribute_index,
            token: c.u32(),
        })
    }

    pub fn property(&self, index: u32) -> Option<PropertyDef<'a>> {
        let mut c = Cursor::new(self.properties.row(index)?);
        let name = self.string(c.u32());
        let get = c.u32();
        let set = c.u32();
        let flags = c.u32();
        let custom_attribute_index = if self.layout == Layout::V24_0 {
            c.u32()
        } else {
            NONE
        };
        Some(PropertyDef {
            name,
            get,
            set,
            flags,
            custom_attribute_index,
            token: c.u32(),
        })
    }

    pub fn event(&self, index: u32) -> Option<EventDef<'a>> {
        let mut c = Cursor::new(self.events.row(index)?);
        let name = self.string(c.u32());
        let type_index = c.index(self.widths.ty);
        let add = c.u32();
        let remove = c.u32();
        let raise = c.u32();
        let custom_attribute_index = if self.layout == Layout::V24_0 {
            c.u32()
        } else {
            NONE
        };
        Some(EventDef {
            name,
            type_index,
            add,
            remove,
            raise,
            custom_attribute_index,
            token: c.u32(),
        })
    }

    pub fn generic_container(&self, index: u32) -> Option<GenericContainer> {
        let r = self.generic_containers.row(index)?;
        if self.version >= 107 {
            return Some(GenericContainer {
                owner: u32_at(r, 0),
                count: u32::from(u16_at(r, 4)),
                is_method: r[6] != 0,
                parameter_start: Cursor::new(&r[7..]).index(self.widths.generic_parameter),
            });
        }
        Some(GenericContainer {
            owner: u32_at(r, 0),
            count: u32_at(r, 4),
            is_method: u32_at(r, 8) != 0,
            parameter_start: u32_at(r, 12),
        })
    }

    pub fn generic_parameter(&self, index: u32) -> Option<GenericParameter<'a>> {
        let mut c = Cursor::new(self.generic_parameters.row(index)?);
        Some(GenericParameter {
            container: c.index(self.widths.container),
            name: self.string(c.u32()),
            constraint_start: c.u16(),
            constraint_count: c.u16(),
            number: c.u16(),
            flags: c.u16(),
        })
    }

    /// The Il2CppType index of a generic parameter constraint.
    pub fn generic_constraint(&self, index: u32) -> Option<u32> {
        Some(Cursor::new(self.generic_constraints.row(index)?).index(self.widths.ty))
    }

    pub fn nested_type(&self, index: u32) -> Option<u32> {
        Some(u32_at(self.nested_types.row(index)?, 0))
    }

    /// The Il2CppType index of an implemented interface.
    pub fn interface(&self, index: u32) -> Option<u32> {
        Some(Cursor::new(self.interfaces.row(index)?).index(self.widths.ty))
    }

    /// An encoded method index: the usage kind in the top three bits.
    pub fn vtable_method(&self, index: u32) -> Option<u32> {
        Some(u32_at(self.vtable_methods.row(index)?, 0))
    }

    /// (Il2CppType index of the interface, first vtable slot).
    pub fn interface_offset(&self, index: u32) -> Option<(u32, u32)> {
        let mut c = Cursor::new(self.interface_offsets.row(index)?);
        Some((c.index(self.widths.ty), c.u32()))
    }

    pub fn image(&self, index: u32) -> Option<Image<'a>> {
        let def = self.widths.def;
        let mut c = Cursor::new(self.images.row(index)?);
        let name = self.string(c.u32());
        let assembly = c.u32();
        let type_start = c.index(def);
        let type_count = c.u32();
        let exported_type_start = c.index(def);
        let exported_type_count = c.u32();
        let entry_point = c.u32();
        let token = c.u32();
        let (attribute_start, attribute_count) = if self.layout == Layout::V24_0 {
            (0, 0)
        } else {
            (c.u32(), c.u32())
        };
        Some(Image {
            name,
            assembly,
            type_start,
            type_count,
            exported_type_start,
            exported_type_count,
            entry_point,
            token,
            attribute_start,
            attribute_count,
        })
    }

    pub fn assembly(&self, index: u32) -> Option<AssemblyDef<'a>> {
        let row = self.assemblies.row(index)?;
        let mut c = Cursor::new(row);
        let image = c.u32();
        let (token, custom_attribute_index) = if self.layout == Layout::V24_0 {
            (0, c.u32())
        } else {
            (c.u32(), NONE)
        };
        if self.version >= 39 {
            let _module_token = c.u32();
        }
        let referenced_start = c.u32();
        let referenced_count = c.u32();
        let name = self.string(c.u32());
        let culture = self.string(c.u32());
        if self.has_assembly_hash_value {
            let _hash_value_index = c.u32();
        }
        let public_key_index = c.u32();
        let hash_algorithm = c.u32();
        let _hash_len = c.u32();
        let flags = c.u32();
        let version = [
            c.u32() as u16,
            c.u32() as u16,
            c.u32() as u16,
            c.u32() as u16,
        ];
        let public_key_token: [u8; 8] = row[c.at..c.at + 8].try_into().expect("eight bytes");
        Some(AssemblyDef {
            image,
            token,
            custom_attribute_index,
            referenced_start,
            referenced_count,
            name,
            culture,
            hash_algorithm,
            flags,
            version,
            public_key_token,
            public_key: {
                // A compressed length, then the key's bytes.
                let at = public_key_index as usize;
                let bytes = self.strings.get(at..).unwrap_or(&[]);
                match bytes.first() {
                    Some(&first) if first < 0x80 => {
                        bytes.get(1..1 + usize::from(first)).unwrap_or(&[])
                    }
                    Some(&first) if first < 0xc0 && bytes.len() >= 2 => {
                        let length = (usize::from(first & 0x3f) << 8) | usize::from(bytes[1]);
                        bytes.get(2..2 + length).unwrap_or(&[])
                    }
                    _ => &[],
                }
            },
        })
    }

    /// The assembly index an assembly references.
    pub fn referenced_assembly(&self, index: u32) -> Option<u32> {
        Some(u32_at(self.referenced_assemblies.row(index)?, 0))
    }

    /// (Il2CppType index of the declaring type, field index within it).
    pub fn field_ref(&self, index: u32) -> Option<(u32, u32)> {
        let mut c = Cursor::new(self.field_refs.row(index)?);
        Some((c.index(self.widths.ty), c.index(self.widths.field)))
    }

    /// The text of a string literal.
    pub fn string_literal(&self, index: u32) -> Option<&'a str> {
        let r = self.string_literals.row(index)?;
        let (length, start) = if self.version >= 39 {
            // Only where it starts; the next one (a last row ends the data)
            // says where it ends.
            let start = u32_at(r, 0) as usize;
            let end = match self.string_literals.row(index + 1) {
                Some(next) => u32_at(next, 0) as usize,
                None => self.string_literal_data.len(),
            };
            (end.checked_sub(start)?, start)
        } else {
            (u32_at(r, 0) as usize, u32_at(r, 4) as usize)
        };
        std::str::from_utf8(
            self.string_literal_data
                .get(start..start.checked_add(length)?)?,
        )
        .ok()
    }

    /// (owner, Il2CppType index, data offset) of a default value row; the
    /// owner is `owner` bytes wide.
    fn default_row(&self, table: &Table<'a>, owner: usize, index: u32) -> Option<(u32, u32, u32)> {
        let mut c = Cursor::new(table.row(index)?);
        Some((c.index(owner), c.index(self.widths.ty), c.u32()))
    }

    fn find_default(&self, table: &Table<'a>, owner: usize, of: u32) -> Option<DefaultValue> {
        let found = |(_, type_index, data): (u32, u32, u32)| DefaultValue { type_index, data };
        // Rows are sorted by owner.
        let (mut low, mut high) = (0usize, table.len());
        while low < high {
            let mid = (low + high) / 2;
            let r = self.default_row(table, owner, mid as u32)?;
            match r.0.cmp(&of) {
                std::cmp::Ordering::Less => low = mid + 1,
                std::cmp::Ordering::Greater => high = mid,
                std::cmp::Ordering::Equal => return Some(found(r)),
            }
        }
        // Not sorted after all: scan.
        (0..table.len() as u32)
            .filter_map(|i| self.default_row(table, owner, i))
            .find(|r| r.0 == of)
            .map(found)
    }

    pub fn field_default(&self, field: u32) -> Option<DefaultValue> {
        self.find_default(&self.field_defaults, self.widths.field, field)
    }

    pub fn parameter_default(&self, parameter: u32) -> Option<DefaultValue> {
        self.find_default(&self.parameter_defaults, self.widths.parameter, parameter)
    }

    /// Default value and field data bytes from `offset` on.
    pub fn default_data(&self, offset: u32) -> Option<&'a [u8]> {
        self.default_data.get(offset as usize..)
    }

    /// The custom attribute blob of the token's owner in an image.
    pub fn attribute_blob(&self, image: &Image<'a>, token: u32) -> Option<&'a [u8]> {
        if self.version < 29 {
            return None;
        }
        let start = image.attribute_start;
        let end = start.checked_add(image.attribute_count)?;
        let (mut low, mut high) = (start, end);
        while low < high {
            let mid = (low + high) / 2;
            let r = self.attribute_ranges.row(mid)?;
            match u32_at(r, 0).cmp(&token) {
                std::cmp::Ordering::Less => low = mid + 1,
                std::cmp::Ordering::Greater => high = mid,
                std::cmp::Ordering::Equal => {
                    let from = u32_at(r, 4) as usize;
                    let to = match self.attribute_ranges.row(mid + 1) {
                        Some(next) => u32_at(next, 4) as usize,
                        None => self.attribute_data.len(),
                    };
                    return self.attribute_data.get(from..to);
                }
            }
        }
        None
    }

    /// Number of `Il2CppCustomAttributeTypeRange` entries in pre-v29 metadata
    /// (0 on v29+).
    pub fn attribute_type_range_count(&self) -> u32 {
        self.attribute_type_ranges.len() as u32
    }

    /// For pre-v29 metadata (`v24.0–v27.2`), returns `(generator_index, type_indices)`
    /// for the custom attributes on the target identified by `(token, v24_0_index)`
    /// in `image`.
    ///
    /// `generator_index` indexes
    /// [`crate::registration::Registration::custom_attribute_generator`] for
    /// `image.name`: global in `Il2CppCodeRegistration.customAttributeGenerators`
    /// on v24, and module-relative in
    /// `Il2CppCodeGenModule.customAttributeCacheGenerator` on v27.
    pub fn attribute_types(
        &self,
        image: &Image<'a>,
        token: u32,
        v24_0_index: u32,
    ) -> Option<(u32, Vec<u32>)> {
        if self.version >= 29 {
            return None;
        }
        let (generator_index, start, count) = if self.layout == Layout::V24_0 {
            if v24_0_index == NONE {
                return None;
            }
            let r = self.attribute_type_ranges.row(v24_0_index)?;
            let start = u32_at(r, 0) as i32;
            let count = u32_at(r, 4) as i32;
            (v24_0_index, start, count)
        } else {
            let total = self.attribute_type_ranges.len() as u32;
            let range_start = image.attribute_start;
            let range_end = range_start.checked_add(image.attribute_count)?.min(total);
            if range_start >= range_end {
                return None;
            }
            let mut found = None;
            let (mut low, mut high) = (range_start, range_end);
            while low < high {
                let mid = low + (high - low) / 2;
                let r = self.attribute_type_ranges.row(mid)?;
                match u32_at(r, 0).cmp(&token) {
                    std::cmp::Ordering::Less => low = mid + 1,
                    std::cmp::Ordering::Greater => high = mid,
                    std::cmp::Ordering::Equal => {
                        found = Some((mid, u32_at(r, 4) as i32, u32_at(r, 8) as i32));
                        break;
                    }
                }
            }
            if found.is_none() {
                for idx in range_start..range_end {
                    let r = self.attribute_type_ranges.row(idx)?;
                    if u32_at(r, 0) == token {
                        found = Some((idx, u32_at(r, 4) as i32, u32_at(r, 8) as i32));
                        break;
                    }
                }
            }
            let (range_index, start, count) = found?;
            let generator_index = if self.version >= 27 {
                range_index.checked_sub(image.attribute_start)?
            } else {
                range_index
            };
            (generator_index, start, count)
        };
        if start < 0 || count <= 0 {
            return None;
        }
        let start = start as u32;
        let count = count as u32;
        let end = start.checked_add(count)?;
        if (end as usize) > self.attribute_types.len() {
            return None;
        }
        let mut types = Vec::with_capacity(count as usize);
        for i in start..end {
            let r = self.attribute_types.row(i)?;
            types.push(u32_at(r, 0));
        }
        Some((generator_index, types))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn push32(buf: &mut Vec<u8>, v: u32) {
        buf.extend_from_slice(&v.to_le_bytes());
    }

    fn push16(buf: &mut Vec<u8>, v: u16) {
        buf.extend_from_slice(&v.to_le_bytes());
    }

    struct FixtureSpec {
        version: u32,
        layout: Layout,
        has_asm_hash_value: bool,
    }

    fn build_fixture(spec: &FixtureSpec) -> Vec<u8> {
        let sections = match spec.layout {
            Layout::V24_0 | Layout::V24_1 => 33,
            Layout::V24_2 => 32,
            _ => 31,
        };
        let header_size = 8 + sections * 8;
        let has_rgctx = matches!(spec.layout, Layout::V24_0 | Layout::V24_1);
        let images_sec = if has_rgctx { 21 } else { 20 };
        let assemblies_sec = if has_rgctx { 22 } else { 21 };

        let strings = b"\0Game\0Player\0Jump\0speed\0hp\0Speed\0OnJump\0Assembly-CSharp.dll\0Assembly-CSharp\0en-US\0";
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

        // MethodDef (sec 5)
        {
            let m = &mut secs[5];
            push32(m, off(b"Jump")); // name
            push32(m, 0); // declaring_type
            push32(m, 7); // return_type
            if spec.version >= 31 {
                push32(m, 0x0800_0001); // return_parameter_token
            }
            push32(m, 0); // parameter_start
            if spec.layout == Layout::V24_0 {
                push32(m, 0); // customAttributeIndex
            }
            push32(m, NONE); // generic_container
            if has_rgctx {
                push32(m, 42); // methodIndex
                push32(m, 1); // invokerIndex
                push32(m, NONE); // delegateWrapperIndex
                push32(m, 0); // rgctxStartIndex
                push32(m, 1); // rgctxCount
            }
            push32(m, 0x0600_0001); // token
            push16(m, 0x0046); // flags (public virtual)
            push16(m, 0x0000); // impl_flags
            push16(m, 3); // slot
            push16(m, 1); // parameter_count
        }

        // ParameterDef (sec 10)
        {
            let p = &mut secs[10];
            push32(p, off(b"speed"));
            push32(p, 0x0800_0002);
            if spec.layout == Layout::V24_0 {
                push32(p, 0); // customAttributeIndex
            }
            push32(p, 11); // type_index
        }

        // FieldDef (sec 11)
        {
            let f = &mut secs[11];
            push32(f, off(b"hp"));
            push32(f, 12); // type_index
            if spec.layout == Layout::V24_0 {
                push32(f, 0); // customAttributeIndex
            }
            push32(f, 0x0400_0001); // token
        }

        // PropertyDef (sec 4)
        {
            let pr = &mut secs[4];
            push32(pr, off(b"Speed"));
            push32(pr, 0); // get
            push32(pr, NONE); // set
            push32(pr, 0); // flags
            if spec.layout == Layout::V24_0 {
                push32(pr, 0); // customAttributeIndex
            }
            push32(pr, 0x1700_0001); // token
        }

        // EventDef (sec 3)
        {
            let ev = &mut secs[3];
            push32(ev, off(b"OnJump"));
            push32(ev, 13); // type_index
            push32(ev, 0); // add
            push32(ev, NONE); // remove
            push32(ev, NONE); // raise
            if spec.layout == Layout::V24_0 {
                push32(ev, 0); // customAttributeIndex
            }
            push32(ev, 0x1400_0001); // token
        }

        // TypeDef (sec 19)
        {
            let t = &mut secs[19];
            push32(t, off(b"Player"));
            push32(t, off(b"Game"));
            if spec.layout == Layout::V24_0 {
                push32(t, 0); // customAttributeIndex
            }
            push32(t, 5); // byval_type
            if spec.version == 24 {
                push32(t, 6); // byref_type
            }
            push32(t, NONE); // declaring_type
            push32(t, 1); // parent_type
            push32(t, 5); // element_type
            if has_rgctx {
                push32(t, 0); // rgctxStartIndex
                push32(t, 1); // rgctxCount
            }
            push32(t, NONE); // generic_container
            push32(t, 0x0010_0001); // flags
            push32(t, 0); // field_start
            push32(t, 0); // method_start
            push32(t, 0); // event_start
            push32(t, 0); // property_start
            push32(t, 0); // nested_start
            push32(t, 0); // interfaces_start
            push32(t, 0); // vtable_start
            push32(t, 0); // interface_offsets_start
            push16(t, 1); // method_count
            push16(t, 1); // property_count
            push16(t, 1); // field_count
            push16(t, 1); // event_count
            push16(t, 0); // nested_count
            push16(t, 0); // vtable_count
            push16(t, 0); // interfaces_count
            push16(t, 0); // interface_offsets_count
            push32(t, 1); // bitfield: valuetype=true
            push32(t, 0x0200_0002); // token
        }

        // v24.0 / v24.1 RGCTX entries (sec 20)
        if has_rgctx {
            let r = &mut secs[20];
            push32(r, 2); // Il2CppRGCTXDataType::Class
            push32(r, 99); // data
        }

        // ImageDef
        {
            let img = &mut secs[images_sec];
            push32(img, off(b"Assembly-CSharp.dll"));
            push32(img, 0); // assembly
            push32(img, 0); // type_start
            push32(img, 1); // type_count
            push32(img, 0); // exported_type_start
            push32(img, 0); // exported_type_count
            push32(img, NONE); // entry_point
            push32(img, 1); // token
            if spec.layout != Layout::V24_0 {
                push32(img, 0); // attribute_start
                push32(img, 1); // attribute_count
            }
        }

        // AssemblyDef
        {
            let asm = &mut secs[assemblies_sec];
            push32(asm, 0); // image
            push32(
                asm,
                if spec.layout == Layout::V24_0 {
                    0
                } else {
                    0x2000_0001
                },
            ); // customAttributeIndex / token
            push32(asm, 0); // referenced_start
            push32(asm, 0); // referenced_count
            push32(asm, off(b"Assembly-CSharp")); // name
            push32(asm, off(b"en-US")); // culture
            if spec.has_asm_hash_value {
                push32(asm, 0); // hashValueIndex
            }
            push32(asm, 0); // publicKeyIndex (points to \0 -> empty key)
            push32(asm, 0x8004); // hash_algorithm
            push32(asm, 0); // hash_len
            push32(asm, 0); // flags
            push32(asm, 1); // major
            push32(asm, 2); // minor
            push32(asm, 3); // build
            push32(asm, 4); // revision
            asm.extend_from_slice(&[1, 2, 3, 4, 5, 6, 7, 8]); // public_key_token
        }

        // v24.x metadataUsageLists & metadataUsagePairs
        if spec.version == 24 {
            let lists_sec = if has_rgctx { 23 } else { 22 };
            let pairs_sec = if has_rgctx { 24 } else { 23 };
            push32(&mut secs[lists_sec], 0); // start
            push32(&mut secs[lists_sec], 1); // count
            push32(&mut secs[pairs_sec], 77); // destinationIndex
            push32(&mut secs[pairs_sec], (1 << 29) | 5); // encodedSourceIndex (TypeInfo #5)
        }

        // v29+ custom attribute data & ranges
        if spec.version >= 29 {
            secs[24] = vec![0xaa, 0xbb, 0xcc];
            push32(&mut secs[25], 0x0200_0002); // token
            push32(&mut secs[25], 0); // start
        }

        // Assemble header + payload
        let mut out = vec![0u8; header_size];
        out[0..4].copy_from_slice(&MAGIC.to_le_bytes());
        out[4..8].copy_from_slice(&spec.version.to_le_bytes());
        for (i, sec) in secs.iter().enumerate() {
            let offset = out.len() as u32;
            let len = sec.len() as u32;
            out[8 + i * 8..12 + i * 8].copy_from_slice(&offset.to_le_bytes());
            out[12 + i * 8..16 + i * 8].copy_from_slice(&len.to_le_bytes());
            out.extend_from_slice(sec);
        }
        out
    }

    #[test]
    fn parses_all_pre_v39_layouts_and_fields() {
        let specs = [
            FixtureSpec {
                version: 24,
                layout: Layout::V24_0,
                has_asm_hash_value: true,
            },
            FixtureSpec {
                version: 24,
                layout: Layout::V24_1,
                has_asm_hash_value: true,
            },
            FixtureSpec {
                version: 24,
                layout: Layout::V24_2,
                has_asm_hash_value: true,
            },
            FixtureSpec {
                version: 24,
                layout: Layout::V24_2,
                has_asm_hash_value: false,
            },
            FixtureSpec {
                version: 27,
                layout: Layout::V27,
                has_asm_hash_value: false,
            },
            FixtureSpec {
                version: 29,
                layout: Layout::V29,
                has_asm_hash_value: false,
            },
            FixtureSpec {
                version: 31,
                layout: Layout::V31,
                has_asm_hash_value: false,
            },
        ];
        for spec in &specs {
            let bytes = build_fixture(spec);
            let meta = Metadata::parse(&bytes).expect("fixture parses");
            assert_eq!(meta.version, spec.version);
            assert_eq!(meta.layout, spec.layout);
            assert_eq!(
                meta.has_code_gen_modules(),
                !matches!(spec.layout, Layout::V24_0 | Layout::V24_1)
            );

            let ty = meta.type_def(0).expect("type 0");
            assert_eq!(ty.name, "Player");
            assert_eq!(ty.namespace, "Game");
            assert_eq!(ty.byval_type, 5);
            assert_eq!(ty.parent, 1);
            assert_eq!(ty.element_type, 5);
            assert!(ty.is_value_type());
            assert_eq!(ty.method_count, 1);
            assert_eq!(ty.field_count, 1);
            assert_eq!(ty.property_count, 1);
            assert_eq!(ty.event_count, 1);
            assert_eq!(ty.token, 0x0200_0002);

            let m = meta.method(0).expect("method 0");
            assert_eq!(m.name, "Jump");
            assert_eq!(m.declaring_type, 0);
            assert_eq!(m.return_type, 7);
            assert_eq!(
                m.return_parameter_token,
                if spec.version >= 31 { 0x0800_0001 } else { 0 }
            );
            assert_eq!(m.token, 0x0600_0001);
            assert_eq!(m.slot, 3);
            assert_eq!(m.parameter_count, 1);
            if matches!(spec.layout, Layout::V24_0 | Layout::V24_1) {
                assert_eq!(m.method_index, 42);
                assert_eq!(m.rgctx_start, 0);
                assert_eq!(m.rgctx_count, 1);
                assert_eq!(meta.rgctx_entry(0), Some((2, 99)));
            } else {
                assert_eq!(m.method_index, NONE);
                assert_eq!(meta.rgctx_entry(0), None);
            }

            let p = meta.parameter(0).expect("param 0");
            assert_eq!(p.name, "speed");
            assert_eq!(p.token, 0x0800_0002);
            assert_eq!(p.type_index, 11);

            let f = meta.field(0).expect("field 0");
            assert_eq!(f.name, "hp");
            assert_eq!(f.type_index, 12);
            assert_eq!(f.token, 0x0400_0001);

            let pr = meta.property(0).expect("prop 0");
            assert_eq!(pr.name, "Speed");
            assert_eq!(pr.get, 0);
            assert_eq!(pr.set, NONE);
            assert_eq!(pr.token, 0x1700_0001);

            let ev = meta.event(0).expect("event 0");
            assert_eq!(ev.name, "OnJump");
            assert_eq!(ev.type_index, 13);
            assert_eq!(ev.token, 0x1400_0001);

            let img = meta.image(0).expect("image 0");
            assert_eq!(img.name, "Assembly-CSharp.dll");
            assert_eq!(img.type_count, 1);
            assert_eq!(img.token, 1);

            let asm = meta.assembly(0).expect("assembly 0");
            assert_eq!(asm.name, "Assembly-CSharp");
            assert_eq!(asm.culture, "en-US");
            assert_eq!(asm.hash_algorithm, 0x8004);
            assert_eq!(asm.version, [1, 2, 3, 4]);
            assert_eq!(asm.public_key_token, [1, 2, 3, 4, 5, 6, 7, 8]);

            // Encoded index decoding differs between < 27 and >= 27
            if spec.version < 27 {
                assert_eq!(meta.decode_encoded_index((3 << 29) | 42), (3, 42));
                assert_eq!(meta.metadata_usage_pairs(), vec![(77, (1 << 29) | 5)]);
            } else {
                assert_eq!(
                    meta.decode_encoded_index((3 << 29) | (42 << 1) | 1),
                    (3, 42)
                );
                assert!(meta.metadata_usage_pairs().is_empty());
            }

            // Custom attributes only available in v29+
            if spec.version >= 29 {
                assert_eq!(
                    meta.attribute_blob(&img, 0x0200_0002),
                    Some(&[0xaa, 0xbb, 0xcc][..])
                );
                assert_eq!(meta.attribute_types(&img, 0x0200_0002, 0), None);
            } else {
                assert_eq!(meta.attribute_blob(&img, 0x0200_0002), None);
            }
        }
    }

    #[test]
    fn parses_pre_v29_attribute_types_across_v24_and_v27() {
        let cases = [
            (24u32, Layout::V24_0),
            (24, Layout::V24_1),
            (24, Layout::V24_2),
            (27, Layout::V27),
        ];
        for (version, layout) in cases {
            let sections = match layout {
                Layout::V24_0 | Layout::V24_1 => 33,
                Layout::V24_2 => 32,
                _ => 31,
            };
            let header_size = 8 + sections * 8;
            let has_rgctx = matches!(layout, Layout::V24_0 | Layout::V24_1);
            let shift = usize::from(has_rgctx);
            let images_sec = 20 + shift;
            let assemblies_sec = 21 + shift;
            let (attr_info_sec, attr_types_sec) = if version < 27 {
                (26 + shift, 27 + shift)
            } else {
                (24, 25)
            };

            let strings = b"\0Game\0Player\0Jump\0speed\0hp\0Speed\0OnJump\0First.dll\0Second.dll\0First\0Second\0";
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

            // TypeDef 0 (in Second.dll): custom_attribute_index = 1 on v24.0
            {
                let t = &mut secs[19];
                push32(t, off(b"Player"));
                push32(t, off(b"Game"));
                if layout == Layout::V24_0 {
                    push32(t, 1); // customAttributeIndex
                }
                push32(t, 5); // byval
                if version == 24 {
                    push32(t, 6); // byref
                }
                push32(t, NONE);
                push32(t, 1);
                push32(t, 5);
                if has_rgctx {
                    push32(t, NONE);
                    push32(t, 0);
                }
                push32(t, NONE);
                push32(t, 0x0010_0001);
                for _ in 0..8 {
                    push32(t, 0);
                }
                push16(t, 1); // method_count
                push16(t, 1); // property_count
                push16(t, 1); // field_count
                push16(t, 1); // event_count
                push16(t, 0);
                push16(t, 0);
                push16(t, 0);
                push16(t, 0);
                push32(t, 0);
                push32(t, 0x0200_0002);
            }

            // MethodDef 0: custom_attribute_index = 2 on v24.0
            {
                let m = &mut secs[5];
                push32(m, off(b"Jump"));
                push32(m, 0);
                push32(m, 7);
                push32(m, 0);
                if layout == Layout::V24_0 {
                    push32(m, 2);
                }
                push32(m, NONE);
                if has_rgctx {
                    push32(m, 0);
                    push32(m, 0);
                    push32(m, NONE);
                    push32(m, NONE);
                    push32(m, 0);
                }
                push32(m, 0x0600_0001);
                push16(m, 0x0006);
                push16(m, 0);
                push16(m, 0xffff);
                push16(m, 1);
            }

            // ParameterDef 0: custom_attribute_index = 3 on v24.0
            {
                let p = &mut secs[10];
                push32(p, off(b"speed"));
                push32(p, 0x0800_0001);
                if layout == Layout::V24_0 {
                    push32(p, 3);
                }
                push32(p, 11);
            }

            // FieldDef 0: custom_attribute_index = 4 on v24.0
            {
                let f = &mut secs[11];
                push32(f, off(b"hp"));
                push32(f, 12);
                if layout == Layout::V24_0 {
                    push32(f, 4);
                }
                push32(f, 0x0400_0001);
            }

            // PropertyDef 0: custom_attribute_index = 5 on v24.0
            {
                let pr = &mut secs[4];
                push32(pr, off(b"Speed"));
                push32(pr, 0);
                push32(pr, NONE);
                push32(pr, 0);
                if layout == Layout::V24_0 {
                    push32(pr, 5);
                }
                push32(pr, 0x1700_0001);
            }

            // EventDef 0: custom_attribute_index = NONE on v24.0
            {
                let ev = &mut secs[3];
                push32(ev, off(b"OnJump"));
                push32(ev, 13);
                push32(ev, 0);
                push32(ev, NONE);
                push32(ev, NONE);
                if layout == Layout::V24_0 {
                    push32(ev, NONE);
                }
                push32(ev, 0x1400_0001);
            }

            // Two images so Second.dll has non-zero attribute_start (1):
            // Image 0: First.dll (attribute_start=0, attribute_count=1)
            // Image 1: Second.dll (attribute_start=1, attribute_count=5)
            for &(name, asm_idx, t_start, t_cnt, a_start, a_cnt) in &[
                (&b"First.dll"[..], 0u32, 0u32, 0u32, 0u32, 1u32),
                (&b"Second.dll"[..], 1, 0, 1, 1, 5),
            ] {
                let img = &mut secs[images_sec];
                push32(img, off(name));
                push32(img, asm_idx);
                push32(img, t_start);
                push32(img, t_cnt);
                push32(img, 0);
                push32(img, 0);
                push32(img, NONE);
                push32(img, 1);
                if layout != Layout::V24_0 {
                    push32(img, a_start);
                    push32(img, a_cnt);
                }
            }

            // Two AssemblyDefs (Assembly 0 has v24.0 customAttributeIndex = 0; Assembly 1 has NONE)
            for &(img_idx, name, ca_idx) in
                &[(0u32, &b"First"[..], 0u32), (1u32, &b"Second"[..], NONE)]
            {
                let asm = &mut secs[assemblies_sec];
                push32(asm, img_idx);
                push32(
                    asm,
                    if layout == Layout::V24_0 {
                        ca_idx
                    } else {
                        0x2000_0001
                    },
                );
                push32(asm, 0);
                push32(asm, 0);
                push32(asm, off(name));
                push32(asm, 0);
                if version == 24 {
                    push32(asm, 0); // hashValueIndex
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

            // attributeTypes: [100, 101, 102, 103, 104, 105, 106]
            for ty in 100u32..=106 {
                push32(&mut secs[attr_types_sec], ty);
            }

            // attributesInfo (6 ranges total: 1 for First.dll, 5 for Second.dll, sorted by token)
            let ranges: &[(u32, u32, u32)] = &[
                (0x2000_0001, 0, 1), // idx 0: First.dll Assembly -> [100]
                (0x0200_0002, 1, 2), // idx 1: Second.dll Player  -> [101, 102]
                (0x0400_0001, 3, 1), // idx 2: Second.dll hp      -> [103]
                (0x0600_0001, 4, 1), // idx 3: Second.dll Jump    -> [104]
                (0x0800_0001, 5, 1), // idx 4: Second.dll speed   -> [105]
                (0x1700_0001, 6, 1), // idx 5: Second.dll Speed   -> [106]
            ];
            for &(tok, start, count) in ranges {
                if layout != Layout::V24_0 {
                    push32(&mut secs[attr_info_sec], tok);
                }
                push32(&mut secs[attr_info_sec], start);
                push32(&mut secs[attr_info_sec], count);
            }

            let mut out = vec![0u8; header_size];
            out[0..4].copy_from_slice(&MAGIC.to_le_bytes());
            out[4..8].copy_from_slice(&version.to_le_bytes());
            for (i, sec) in secs.iter().enumerate() {
                let offset = out.len() as u32;
                let len = sec.len() as u32;
                out[8 + i * 8..12 + i * 8].copy_from_slice(&offset.to_le_bytes());
                out[12 + i * 8..16 + i * 8].copy_from_slice(&len.to_le_bytes());
                out.extend_from_slice(sec);
            }

            let meta = Metadata::parse(&out).expect("parse pre-v29 attributes");
            assert_eq!(meta.layout, layout);
            assert_eq!(meta.attribute_type_range_count(), 6);

            let img0 = meta.image(0).unwrap();
            let img1 = meta.image(1).unwrap();
            let asm0 = meta.assembly(0).unwrap();
            let td = meta.type_def(0).unwrap();
            let md = meta.method(0).unwrap();
            let pd = meta.parameter(0).unwrap();
            let fd = meta.field(0).unwrap();
            let pr = meta.property(0).unwrap();
            let ev = meta.event(0).unwrap();

            if layout == Layout::V24_0 {
                assert_eq!(asm0.custom_attribute_index, 0);
                assert_eq!(td.custom_attribute_index, 1);
                assert_eq!(md.custom_attribute_index, 2);
                assert_eq!(pd.custom_attribute_index, 3);
                assert_eq!(fd.custom_attribute_index, 4);
                assert_eq!(pr.custom_attribute_index, 5);
                assert_eq!(ev.custom_attribute_index, NONE);

                assert_eq!(
                    meta.attribute_types(&img0, asm0.token, asm0.custom_attribute_index),
                    Some((0, vec![100]))
                );
                assert_eq!(
                    meta.attribute_types(&img1, td.token, td.custom_attribute_index),
                    Some((1, vec![101, 102]))
                );
                assert_eq!(
                    meta.attribute_types(&img1, md.token, md.custom_attribute_index),
                    Some((2, vec![103]))
                );
                assert_eq!(
                    meta.attribute_types(&img1, ev.token, ev.custom_attribute_index),
                    None
                );
            } else {
                assert_eq!(asm0.custom_attribute_index, NONE);
                assert_eq!(td.custom_attribute_index, NONE);
                assert_eq!(
                    meta.attribute_types(&img0, asm0.token, NONE),
                    Some((0, vec![100]))
                );
                // On v27, generator_index is module-relative (range_index - img1.attribute_start);
                // on v24.1/v24.2, generator_index is global (range_index).
                let base_gen = if version >= 27 { 0 } else { 1 };
                assert_eq!(
                    meta.attribute_types(&img1, td.token, NONE),
                    Some((base_gen, vec![101, 102]))
                );
                assert_eq!(
                    meta.attribute_types(&img1, fd.token, NONE),
                    Some((base_gen + 1, vec![103]))
                );
                assert_eq!(
                    meta.attribute_types(&img1, md.token, NONE),
                    Some((base_gen + 2, vec![104]))
                );
                assert_eq!(
                    meta.attribute_types(&img1, pd.token, NONE),
                    Some((base_gen + 3, vec![105]))
                );
                assert_eq!(
                    meta.attribute_types(&img1, pr.token, NONE),
                    Some((base_gen + 4, vec![106]))
                );
                assert_eq!(meta.attribute_types(&img1, ev.token, NONE), None);
            }
        }
    }

    /// Version 107: 32 sections with row counts, the inline arrays before
    /// the images, and indices as narrow as their tables allow. The rows
    /// are laid out as Unity 6000.5 writes them.
    #[test]
    fn reads_version_107() {
        let mut sections: Vec<(Vec<u8>, u32)> = vec![(Vec::new(), 0); 32];
        let strings = b"\0Box`1\0Game\0T\0size\0Game.dll\0";
        sections[2] = (strings.to_vec(), 1);
        // Parameters: one row of name, token and a 2-byte type index.
        sections[10] = ([&[1, 0, 0, 0, 1, 0, 0, 8][..], &[7, 0]].concat(), 1);
        // Fields: `size` of type 7.
        sections[11] = ([&[14, 0, 0, 0, 7, 0][..], &[1, 0, 0, 4]].concat(), 1);
        // Field default: field 0 (one byte), type 7, data at 3.
        sections[7] = (vec![0, 7, 0, 3, 0, 0, 0], 1);
        // Generic parameter `T` of container 0 (one byte).
        sections[12] = ([&[0, 12, 0, 0, 0][..], &[0; 8]].concat(), 1);
        // Generic container: owner 0, one parameter, of a type, from 0.
        sections[14] = (vec![0, 0, 0, 0, 1, 0, 0, 0], 1);
        // Field reference: type 9, field 0.
        sections[23] = (vec![9, 0, 0], 1);
        let mut row = Vec::new();
        push32(&mut row, 1); // name
        push32(&mut row, 7); // namespace
        push16(&mut row, 5); // by-value type
        push16(&mut row, 0xffff); // declaring type
        push16(&mut row, 6); // parent
        row.push(0); // generic container
        push32(&mut row, 0x10_0001); // flags
        row.push(0); // field start
        push32(&mut row, 2); // method start
        row.extend([0xff; 4]); // event, property, nested, interface starts
        push32(&mut row, 3); // vtable start
        row.push(0xff); // interface offsets start
        for count in [4u16, 0, 1, 0, 0, 8, 0, 0] {
            push16(&mut row, count);
        }
        push32(&mut row, 0); // bits
        push32(&mut row, 0x0200_0002); // token
        sections[19] = (row, 1);
        let mut image = Vec::new();
        push32(&mut image, 19); // name
        push32(&mut image, 0); // assembly
        image.push(0); // type start
        push32(&mut image, 1);
        image.push(0xff); // exported type start
        for value in [0, NONE, 1, 0, 0] {
            push32(&mut image, value);
        }
        sections[21] = (image, 1);

        let mut out = vec![0; 392];
        out[..4].copy_from_slice(&MAGIC.to_le_bytes());
        out[4..8].copy_from_slice(&107u32.to_le_bytes());
        for (i, (bytes, count)) in sections.iter().enumerate() {
            let at = 8 + 12 * i;
            let start = out.len() as u32;
            out[at..at + 4].copy_from_slice(&start.to_le_bytes());
            out[at + 4..at + 8].copy_from_slice(&(bytes.len() as u32).to_le_bytes());
            out[at + 8..at + 12].copy_from_slice(&count.to_le_bytes());
            out.extend(bytes);
            out.resize(out.len().next_multiple_of(4), 0);
        }
        let meta = Metadata::parse(&out).expect("version 107");
        let ty = meta.type_def(0).unwrap();
        assert_eq!((ty.namespace, ty.name), ("Game", "Box`1"));
        assert_eq!((ty.byval_type, ty.declaring_type, ty.parent), (5, NONE, 6));
        assert_eq!(
            (ty.field_start, ty.method_start, ty.vtable_start),
            (0, 2, 3)
        );
        assert_eq!((ty.event_start, ty.nested_start), (NONE, NONE));
        assert_eq!(ty.interface_offsets_start, NONE);
        assert_eq!(
            (ty.method_count, ty.field_count, ty.vtable_count),
            (4, 1, 8)
        );
        assert_eq!(ty.token, 0x0200_0002);
        let field = meta.field(0).unwrap();
        assert_eq!((field.name, field.type_index), ("size", 7));
        let default = meta.field_default(0).unwrap();
        assert_eq!((default.type_index, default.data), (7, 3));
        let container = meta.generic_container(0).unwrap();
        assert_eq!((container.owner, container.count), (0, 1));
        assert_eq!((container.is_method, container.parameter_start), (false, 0));
        assert_eq!(meta.generic_parameter(0).unwrap().name, "T");
        assert_eq!(meta.field_ref(0), Some((9, 0)));
        let image = meta.image(0).unwrap();
        assert_eq!(
            (image.name, image.type_start, image.type_count),
            ("Game.dll", 0, 1)
        );
    }
}
