//! Typed rows of `global-metadata.dat`, metadata versions 24 (24.0–24.5), 27,
//! 29, 31, 39, and 107.
//!
//! Version 39 gives each section a row count besides its offset and size, and
//! writes some indices as narrowly as the table they index allows. Version 107 narrows more of them (see `fathom_il2cpp::metadata`).

use std::collections::HashMap;

use crate::inspect::Result;

const MAGIC: u32 = 0xfab1_1baf;
pub(crate) const VERSIONS: [u32; 6] = [24, 27, 29, 31, 39, 107];
pub(crate) const NONE: u32 = u32::MAX;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Layout {
    V24_0,
    V24_1,
    V24_2,
    V27,
    V29,
    V31,
    V39,
    V107,
}

pub(crate) const TYPE_INTERFACE: u32 = 0x20;
pub(crate) const FIELD_STATIC: u16 = 0x10;
pub(crate) const FIELD_LITERAL: u16 = 0x40;
pub(crate) const METHOD_STATIC: u16 = 0x10;
pub(crate) const METHOD_VIRTUAL: u16 = 0x40;
pub(crate) const METHOD_NEW_SLOT: u16 = 0x100;
pub(crate) const METHOD_ABSTRACT: u16 = 0x400;

#[derive(Clone, Copy)]
struct Table<'a> {
    bytes: &'a [u8],
    row: usize,
}

impl<'a> Table<'a> {
    fn len(&self) -> usize {
        self.bytes.len() / self.row
    }

    fn get(&self, index: usize) -> Option<&'a [u8]> {
        let start = index.checked_mul(self.row)?;
        self.bytes.get(start..start.checked_add(self.row)?)
    }
}

/// The bytes of the indices whose width varies (versions 39 and 107).
#[derive(Clone, Copy)]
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
}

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

    fn u32(&mut self) -> Option<u32> {
        let value = u32_at(self.bytes, self.at)?;
        self.at += 4;
        Some(value)
    }

    fn u16(&mut self) -> Option<u16> {
        let value = u16_at(self.bytes, self.at)?;
        self.at += 2;
        Some(value)
    }

    /// An index `width` bytes wide; all bits set is none.
    fn index(&mut self, width: usize) -> Option<u32> {
        let value = match width {
            1 => {
                let byte = *self.bytes.get(self.at)?;
                if byte == u8::MAX {
                    NONE
                } else {
                    u32::from(byte)
                }
            }
            2 => {
                let half = u16_at(self.bytes, self.at)?;
                if half == u16::MAX {
                    NONE
                } else {
                    u32::from(half)
                }
            }
            _ => u32_at(self.bytes, self.at)?,
        };
        self.at += width;
        Some(value)
    }

    fn skip(&mut self, bytes: usize) {
        self.at += bytes;
    }
}

pub(crate) struct Metadata<'a> {
    version: u32,
    layout: Layout,
    widths: Widths,
    /// The Il2CppType index of `System.Enum` (version 39 writes an enum's
    /// underlying type where the base type goes).
    enum_type: u32,
    strings: &'a [u8],
    default_data: &'a [u8],
    methods: Table<'a>,
    parameters: Table<'a>,
    fields: Table<'a>,
    types: Table<'a>,
    images: Table<'a>,
    nested: Table<'a>,
    generic_parameters: Table<'a>,
    field_defaults: HashMap<u32, (u32, u32)>,
    parameter_defaults: HashMap<u32, (u32, u32)>,
}

pub(crate) struct ImageRow<'a> {
    pub(crate) name: &'a str,
    pub(crate) type_start: u32,
    pub(crate) type_count: u32,
}

pub(crate) struct TypeRow<'a> {
    pub(crate) name: &'a str,
    pub(crate) namespace: &'a str,
    pub(crate) byval_type: u32,
    pub(crate) parent_type: u32,
    pub(crate) element_type: u32,
    pub(crate) generic_container: u32,
    pub(crate) flags: u32,
    pub(crate) field_start: u32,
    pub(crate) method_start: u32,
    pub(crate) nested_start: u32,
    pub(crate) method_count: u16,
    pub(crate) field_count: u16,
    pub(crate) nested_count: u16,
    pub(crate) is_value_type: bool,
    pub(crate) is_enum: bool,
}

pub(crate) struct MethodRow<'a> {
    pub(crate) name: &'a str,
    pub(crate) return_type: u32,
    pub(crate) parameter_start: u32,
    pub(crate) method_index: u32,
    pub(crate) token: u32,
    pub(crate) flags: u16,
    pub(crate) parameter_count: u16,
}

pub(crate) struct ParameterRow<'a> {
    pub(crate) name: &'a str,
    pub(crate) type_index: u32,
}

pub(crate) struct FieldRow<'a> {
    pub(crate) name: &'a str,
    pub(crate) type_index: u32,
}

/// A constant from the default-value blob.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Constant {
    Null,
    Bool(bool),
    Char(u16),
    Integer(i64),
    Unsigned(u64),
    Single(f32),
    Double(f64),
    Text(String),
}

impl<'a> Metadata<'a> {
    pub(crate) fn parse(data: &'a [u8]) -> Result<Self> {
        if u32_at(data, 0) != Some(MAGIC) {
            return Err("The metadata file does not start with the IL2CPP signature".into());
        }
        let version = u32_at(data, 4).unwrap_or(0);
        if !VERSIONS.contains(&version) {
            return Err(format!(
                "IL2CPP metadata version {version} is not supported yet (versions 24, 27, 29, 31, 39, and 107 are)"
            )
            .into());
        }
        let v39 = version >= 39;
        // Each section: offset and size; version 39 adds the row count.
        let entry = if v39 { 12 } else { 8 };
        let header_sections = if version == 24 {
            let min_offset = (0..20usize)
                .filter_map(|i| {
                    let off = u32_at(data, 8 + i * 8)? as usize;
                    (off > 0).then_some(off)
                })
                .min();
            let methods_len = u32_at(data, 12 + 5 * 8).ok_or("Truncated metadata header")? as usize;
            let types_len = u32_at(data, 12 + 19 * 8).ok_or("Truncated metadata header")? as usize;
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
            let start =
                u32_at(data, 8 + index * entry).ok_or("Truncated metadata header")? as usize;
            let size =
                u32_at(data, 12 + index * entry).ok_or("Truncated metadata header")? as usize;
            Ok(start
                .checked_add(size)
                .filter(|_| start >= header)
                .and_then(|end| data.get(start..end))
                .ok_or("A metadata table lies outside the file")?)
        };
        let count = |index: usize| -> Result<usize> {
            Ok(u32_at(data, 16 + index * entry).ok_or("Truncated metadata header")? as usize)
        };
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
                    .filter(|width| matches!(width, 1 | 2 | 4))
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
                        || images_bytes
                            .chunks_exact(32)
                            .all(|r| u32_at(r, 28) == Some(1)));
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
            if !bytes.len().is_multiple_of(row) || (v39 && bytes.len() / row != count(index)?) {
                return Err("A metadata table has a partial row".into());
            }
            Ok(Table { bytes, row })
        };
        let v24_0 = layout == Layout::V24_0;
        let has_rgctx = matches!(layout, Layout::V24_0 | Layout::V24_1);
        // Version 107 puts the inline arrays before the images.
        let images_sec = if has_rgctx || layout == Layout::V107 {
            21
        } else {
            20
        };
        let method_row = match layout {
            Layout::V24_0 => 56,
            Layout::V24_1 => 52,
            Layout::V24_2 | Layout::V27 | Layout::V29 => 32,
            Layout::V31 | Layout::V39 | Layout::V107 => {
                20 + w.def + w.ty + w.parameter + w.container
            }
        };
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
            version,
            layout,
            widths,
            enum_type: NONE,
            strings: section(2)?,
            default_data: section(8)?,
            methods: table(5, method_row)?,
            parameters: table(10, if v24_0 { 16 } else { 8 + w.ty })?,
            fields: table(11, if v24_0 { 16 } else { 8 + w.ty })?,
            types: table(19, type_row)?,
            images: table(images_sec, if v24_0 { 32 } else { 32 + 2 * w.def })?,
            nested: table(15, 4)?,
            generic_parameters: table(12, 12 + w.container)?,
            field_defaults: HashMap::new(),
            parameter_defaults: HashMap::new(),
        };
        let defaults = |rows: Table<'a>, owner: usize| -> HashMap<u32, (u32, u32)> {
            (0..rows.len())
                .filter_map(|index| {
                    let mut c = Cursor::new(rows.get(index)?);
                    Some((c.index(owner)?, (c.index(w.ty)?, c.u32()?)))
                })
                .collect()
        };
        metadata.field_defaults = defaults(table(7, 4 + w.field + w.ty)?, w.field);
        metadata.parameter_defaults = defaults(table(6, 4 + w.parameter + w.ty)?, w.parameter);
        if v39 {
            metadata.enum_type = (0..metadata.type_count())
                .filter_map(|index| metadata.type_row(index))
                .find(|row| row.namespace == "System" && row.name == "Enum")
                .map_or(NONE, |row| row.byval_type);
        }
        Ok(metadata)
    }

    pub(crate) fn has_code_gen_modules(&self) -> bool {
        self.layout >= Layout::V24_2
    }

    pub(crate) fn string(&self, offset: u32) -> &'a str {
        let Some(bytes) = self.strings.get(offset as usize..) else {
            return "";
        };
        let end = bytes.iter().position(|&byte| byte == 0).unwrap_or(0);
        std::str::from_utf8(&bytes[..end]).unwrap_or("")
    }

    pub(crate) fn image_count(&self) -> usize {
        self.images.len()
    }

    pub(crate) fn type_count(&self) -> usize {
        self.types.len()
    }

    pub(crate) fn method_count(&self) -> usize {
        self.methods.len()
    }

    pub(crate) fn version(&self) -> u32 {
        self.version
    }

    pub(crate) fn image(&self, index: usize) -> Option<ImageRow<'a>> {
        let mut c = Cursor::new(self.images.get(index)?);
        let name = self.string(c.u32()?);
        c.skip(4);
        Some(ImageRow {
            name,
            type_start: c.index(self.widths.def)?,
            type_count: c.u32()?,
        })
    }

    pub(crate) fn type_row(&self, index: usize) -> Option<TypeRow<'a>> {
        let w = self.widths;
        let mut c = Cursor::new(self.types.get(index)?);
        let name = self.string(c.u32()?);
        let namespace = self.string(c.u32()?);
        if self.layout == Layout::V24_0 {
            c.skip(4); // customAttributeIndex
        }
        let byval_type = c.index(w.ty)?;
        if self.version == 24 {
            c.skip(4); // byrefTypeIndex
        }
        let _declaring_type = c.index(w.ty)?;
        let mut parent_type = c.index(w.ty)?;
        let mut element_type = if self.version >= 39 {
            NONE
        } else {
            c.index(w.ty)?
        };
        if matches!(self.layout, Layout::V24_0 | Layout::V24_1) {
            c.skip(8); // rgctxStartIndex + rgctxCount
        }
        let generic_container = c.index(w.container)?;
        let flags = c.u32()?;
        let field_start = c.index(w.field)?;
        let method_start = c.u32()?;
        c.skip(w.event + w.property);
        let nested_start = c.index(w.nested)?;
        c.skip(w.interface + 4 + w.interface_offset); // and vtableStart
        let method_count = c.u16()?;
        c.skip(2);
        let field_count = c.u16()?;
        c.skip(2);
        let nested_count = c.u16()?;
        c.skip(6);
        let bits = c.u32()?;
        let is_enum = bits & 2 != 0;
        // Version 39 keeps an enum's underlying type where the base type
        // goes; the base type is System.Enum.
        if self.version >= 39 {
            if is_enum {
                element_type = parent_type;
                parent_type = self.enum_type;
            } else {
                element_type = byval_type;
            }
        }
        Some(TypeRow {
            name,
            namespace,
            byval_type,
            parent_type,
            element_type,
            generic_container,
            flags,
            field_start,
            method_start,
            nested_start,
            method_count,
            field_count,
            nested_count,
            is_value_type: bits & 1 != 0,
            is_enum,
        })
    }

    pub(crate) fn method(&self, index: usize) -> Option<MethodRow<'a>> {
        let w = self.widths;
        let mut c = Cursor::new(self.methods.get(index)?);
        let name = self.string(c.u32()?);
        let _declaring_type = c.index(w.def)?;
        let return_type = c.index(w.ty)?;
        if self.version >= 31 {
            c.skip(4); // returnParameterToken
        }
        let parameter_start = c.index(w.parameter)?;
        if self.layout == Layout::V24_0 {
            c.skip(4); // customAttributeIndex
        }
        let _generic_container = c.index(w.container)?;
        let method_index = if matches!(self.layout, Layout::V24_0 | Layout::V24_1) {
            let idx = c.u32()?;
            c.skip(16); // invokerIndex, delegateWrapperIndex, rgctxStartIndex, rgctxCount
            idx
        } else {
            NONE
        };
        let token = c.u32()?;
        let flags = c.u16()?;
        c.skip(4);
        Some(MethodRow {
            name,
            return_type,
            parameter_start,
            method_index,
            token,
            flags,
            parameter_count: c.u16()?,
        })
    }

    pub(crate) fn parameter(&self, index: usize) -> Option<ParameterRow<'a>> {
        let mut c = Cursor::new(self.parameters.get(index)?);
        let name = self.string(c.u32()?);
        c.skip(4); // token
        if self.layout == Layout::V24_0 {
            c.skip(4); // customAttributeIndex
        }
        Some(ParameterRow {
            name,
            type_index: c.index(self.widths.ty)?,
        })
    }

    pub(crate) fn field(&self, index: usize) -> Option<FieldRow<'a>> {
        let mut c = Cursor::new(self.fields.get(index)?);
        Some(FieldRow {
            name: self.string(c.u32()?),
            type_index: c.index(self.widths.ty)?,
        })
    }

    pub(crate) fn nested_type(&self, index: usize) -> Option<u32> {
        u32_at(self.nested.get(index)?, 0)
    }

    pub(crate) fn generic_parameter_name(&self, index: u32) -> Option<&'a str> {
        let row = self.generic_parameters.get(index as usize)?;
        Some(self.string(u32_at(row, self.widths.container)?))
    }

    /// Where a generic parameter sits in its owner's parameter list.
    pub(crate) fn generic_parameter_position(&self, index: u32) -> Option<u16> {
        u16_at(
            self.generic_parameters.get(index as usize)?,
            self.widths.container + 8,
        )
    }

    /// The type index and blob offset of a field's constant.
    pub(crate) fn field_default(&self, field: u32) -> Option<(u32, u32)> {
        self.field_defaults.get(&field).copied()
    }

    pub(crate) fn parameter_default(&self, parameter: u32) -> Option<(u32, u32)> {
        self.parameter_defaults.get(&parameter).copied()
    }

    /// Decode a constant whose element type is `kind` (an `IL2CPP_TYPE_*` value).
    pub(crate) fn constant(&self, kind: u8, offset: u32) -> Option<Constant> {
        if offset == NONE {
            return Some(Constant::Null);
        }
        let data = self.default_data.get(offset as usize..)?;
        let compressed = self.version >= 29;
        Some(match kind {
            0x02 => Constant::Bool(*data.first()? != 0),
            0x03 => Constant::Char(u16_at(data, 0)?),
            0x04 => Constant::Integer(i64::from(*data.first()? as i8)),
            0x05 => Constant::Unsigned(u64::from(*data.first()?)),
            0x06 => Constant::Integer(i64::from(u16_at(data, 0)? as i16)),
            0x07 => Constant::Unsigned(u64::from(u16_at(data, 0)?)),
            0x08 => Constant::Integer(i64::from(if compressed {
                compressed_i32(data)?.0
            } else {
                u32_at(data, 0)? as i32
            })),
            0x09 => Constant::Unsigned(u64::from(if compressed {
                compressed_u32(data)?.0
            } else {
                u32_at(data, 0)?
            })),
            0x0a => Constant::Integer(i64::from_le_bytes(data.get(..8)?.try_into().ok()?)),
            0x0b => Constant::Unsigned(u64::from_le_bytes(data.get(..8)?.try_into().ok()?)),
            0x0c => Constant::Single(f32::from_le_bytes(data.get(..4)?.try_into().ok()?)),
            0x0d => Constant::Double(f64::from_le_bytes(data.get(..8)?.try_into().ok()?)),
            0x0e => {
                let (length, used) = if compressed {
                    compressed_i32(data)?
                } else {
                    (u32_at(data, 0)? as i32, 4)
                };
                let length = usize::try_from(length).ok()?;
                let text = data.get(used..used.checked_add(length)?)?;
                Constant::Text(String::from_utf8_lossy(text).into_owned())
            }
            _ => return None,
        })
    }
}

fn compressed_u32(data: &[u8]) -> Option<(u32, usize)> {
    let first = *data.first()?;
    Some(match first {
        0x00..=0x7f => (u32::from(first), 1),
        0x80..=0xbf => (u32::from(first & 0x3f) << 8 | u32::from(*data.get(1)?), 2),
        0xc0..=0xdf => (
            u32::from(first & 0x1f) << 24
                | u32::from(*data.get(1)?) << 16
                | u32::from(*data.get(2)?) << 8
                | u32::from(*data.get(3)?),
            4,
        ),
        0xf0 => (u32::from_le_bytes(data.get(1..5)?.try_into().ok()?), 5),
        0xfe => (u32::MAX - 1, 1),
        0xff => (u32::MAX, 1),
        _ => return None,
    })
}

fn compressed_i32(data: &[u8]) -> Option<(i32, usize)> {
    let (encoded, used) = compressed_u32(data)?;
    if encoded == u32::MAX {
        return Some((i32::MIN, used));
    }
    let magnitude = (encoded >> 1) as i32;
    Some((
        if encoded & 1 == 1 {
            -(magnitude + 1)
        } else {
            magnitude
        },
        used,
    ))
}

fn u16_at(bytes: &[u8], at: usize) -> Option<u16> {
    Some(u16::from_le_bytes(bytes.get(at..at + 2)?.try_into().ok()?))
}

fn u32_at(bytes: &[u8], at: usize) -> Option<u32> {
    Some(u32::from_le_bytes(bytes.get(at..at + 4)?.try_into().ok()?))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn narrow_indices_read_all_bits_set_as_none() {
        let row = [0x05, 0xff, 0x34, 0x12, 0xff, 0xff, 0x78, 0x56, 0x34, 0x12];
        let mut cursor = Cursor::new(&row);
        assert_eq!(cursor.index(1), Some(5));
        assert_eq!(cursor.index(1), Some(NONE));
        assert_eq!(cursor.index(2), Some(0x1234));
        assert_eq!(cursor.index(2), Some(NONE));
        assert_eq!(cursor.index(4), Some(0x1234_5678));
        assert_eq!(cursor.index(1), None);
        assert_eq!(index_width(0xff), 1);
        assert_eq!(index_width(0x100), 2);
        assert_eq!(index_width(0x1_0000), 4);
    }

    #[test]
    fn compressed_integers_follow_the_il2cpp_encoding() {
        assert_eq!(compressed_u32(&[0x7f]), Some((0x7f, 1)));
        assert_eq!(compressed_u32(&[0x81, 0x02]), Some((0x102, 2)));
        assert_eq!(
            compressed_u32(&[0xc1, 0x02, 0x03, 0x04]),
            Some((0x0102_0304, 4))
        );
        assert_eq!(
            compressed_u32(&[0xf0, 0x78, 0x56, 0x34, 0x12]),
            Some((0x1234_5678, 5))
        );
        assert_eq!(compressed_i32(&[0x00]), Some((0, 1)));
        assert_eq!(compressed_i32(&[0x01]), Some((-1, 1)));
        assert_eq!(compressed_i32(&[0x02]), Some((1, 1)));
        assert_eq!(compressed_i32(&[0x07]), Some((-4, 1)));
        assert_eq!(compressed_i32(&[0xff]), Some((i32::MIN, 1)));
        assert_eq!(compressed_u32(&[0x80]), None);
    }

    fn push32(buf: &mut Vec<u8>, v: u32) {
        buf.extend_from_slice(&v.to_le_bytes());
    }

    fn push16(buf: &mut Vec<u8>, v: u16) {
        buf.extend_from_slice(&v.to_le_bytes());
    }

    fn build_meta(version: u32, layout: Layout) -> Vec<u8> {
        let sections = match layout {
            Layout::V24_0 | Layout::V24_1 => 33,
            Layout::V24_2 => 32,
            _ => 31,
        };
        let header_size = 8 + sections * 8;
        let has_rgctx = matches!(layout, Layout::V24_0 | Layout::V24_1);
        let images_sec = if has_rgctx { 21 } else { 20 };

        let strings = b"\0Game\0Hero\0Run\0dist\0hp\0Assembly-CSharp.dll\0";
        let off = |needle: &[u8]| -> u32 {
            strings
                .windows(needle.len())
                .position(|w| w == needle)
                .unwrap() as u32
        };

        let mut secs: Vec<Vec<u8>> = vec![Vec::new(); sections];
        secs[2] = strings.to_vec();

        // Default data (sec 8): I4(-7), U4(300), STRING("hi")
        if version < 29 {
            secs[8].extend_from_slice(&(-7i32).to_le_bytes()); // offset 0
            secs[8].extend_from_slice(&300u32.to_le_bytes()); // offset 4
            secs[8].extend_from_slice(&2u32.to_le_bytes()); // offset 8
            secs[8].extend_from_slice(b"hi");
        } else {
            secs[8].push(0x0d); // compressed_i32(-7): ((-7 -> 6<<1 | 1) = 13) at offset 0
            secs[8].extend_from_slice(&[0x81, 0x2c]); // compressed_u32(300) at offset 1
            secs[8].push(0x04); // compressed_i32(2) at offset 3
            secs[8].extend_from_slice(b"hi");
        }

        // MethodDef (sec 5)
        {
            let m = &mut secs[5];
            push32(m, off(b"Run"));
            push32(m, 0); // declaring
            push32(m, 3); // return_type
            if version >= 31 {
                push32(m, 0x0800_0001);
            }
            push32(m, 0); // parameter_start
            if layout == Layout::V24_0 {
                push32(m, 0);
            }
            push32(m, NONE); // generic_container
            if has_rgctx {
                push32(m, 17); // methodIndex
                push32(m, 0);
                push32(m, 0);
                push32(m, 0);
                push32(m, 0);
            }
            push32(m, 0x0600_0001);
            push16(m, METHOD_VIRTUAL);
            push16(m, 0);
            push16(m, 0);
            push16(m, 1); // parameter_count
        }

        // ParameterDef (sec 10)
        {
            let p = &mut secs[10];
            push32(p, off(b"dist"));
            push32(p, 0x0800_0002);
            if layout == Layout::V24_0 {
                push32(p, 0);
            }
            push32(p, 9);
        }

        // FieldDef (sec 11)
        {
            let f = &mut secs[11];
            push32(f, off(b"hp"));
            push32(f, 8);
            if layout == Layout::V24_0 {
                push32(f, 0);
            }
            push32(f, 0x0400_0001);
        }

        // TypeDef (sec 19)
        {
            let t = &mut secs[19];
            push32(t, off(b"Hero"));
            push32(t, off(b"Game"));
            if layout == Layout::V24_0 {
                push32(t, 0);
            }
            push32(t, 5); // byval
            if version == 24 {
                push32(t, 6); // byref
            }
            push32(t, NONE); // declaring
            push32(t, 1); // parent
            push32(t, 5); // element
            if has_rgctx {
                push32(t, 0);
                push32(t, 0);
            }
            push32(t, NONE); // generic_container
            push32(t, 0); // flags
            push32(t, 0); // field_start
            push32(t, 0); // method_start
            for _ in 0..6 {
                push32(t, 0);
            }
            push16(t, 1); // method_count
            push16(t, 0); // property_count
            push16(t, 1); // field_count
            push16(t, 0); // event_count
            push16(t, 0); // nested_count
            push16(t, 0);
            push16(t, 0);
            push16(t, 0);
            push32(t, 1); // is_value_type
            push32(t, 0x0200_0002); // token
        }

        // ImageDef
        {
            let img = &mut secs[images_sec];
            push32(img, off(b"Assembly-CSharp.dll"));
            push32(img, 0);
            push32(img, 0);
            push32(img, 1);
            push32(img, 0);
            push32(img, 0);
            push32(img, NONE);
            push32(img, 1);
            if layout != Layout::V24_0 {
                push32(img, 0);
                push32(img, 0);
            }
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
        out
    }

    #[test]
    fn parses_v24_v27_v29_v31_rows_and_constants() {
        for (version, layout) in [
            (24, Layout::V24_0),
            (24, Layout::V24_1),
            (24, Layout::V24_2),
            (27, Layout::V27),
            (29, Layout::V29),
            (31, Layout::V31),
        ] {
            let bytes = build_meta(version, layout);
            let meta = Metadata::parse(&bytes).expect("parses metadata");
            assert_eq!(meta.version(), version);
            assert_eq!(
                meta.has_code_gen_modules(),
                !matches!(layout, Layout::V24_0 | Layout::V24_1)
            );
            let img = meta.image(0).unwrap();
            assert_eq!(img.name, "Assembly-CSharp.dll");
            assert_eq!(img.type_count, 1);

            let ty = meta.type_row(0).unwrap();
            assert_eq!(ty.name, "Hero");
            assert_eq!(ty.namespace, "Game");
            assert_eq!(ty.byval_type, 5);
            assert!(ty.is_value_type);
            assert_eq!(ty.method_count, 1);
            assert_eq!(ty.field_count, 1);

            let m = meta.method(0).unwrap();
            assert_eq!(m.name, "Run");
            assert_eq!(m.return_type, 3);
            assert_eq!(m.token, 0x0600_0001);
            assert_eq!(m.parameter_count, 1);
            if matches!(layout, Layout::V24_0 | Layout::V24_1) {
                assert_eq!(m.method_index, 17);
            } else {
                assert_eq!(m.method_index, NONE);
            }

            let p = meta.parameter(0).unwrap();
            assert_eq!(p.name, "dist");
            assert_eq!(p.type_index, 9);

            let f = meta.field(0).unwrap();
            assert_eq!(f.name, "hp");
            assert_eq!(f.type_index, 8);

            if version < 29 {
                assert_eq!(meta.constant(0x08, 0), Some(Constant::Integer(-7)));
                assert_eq!(meta.constant(0x09, 4), Some(Constant::Unsigned(300)));
                assert_eq!(meta.constant(0x0e, 8), Some(Constant::Text("hi".into())));
            } else {
                assert_eq!(meta.constant(0x08, 0), Some(Constant::Integer(-7)));
                assert_eq!(meta.constant(0x09, 1), Some(Constant::Unsigned(300)));
                assert_eq!(meta.constant(0x0e, 3), Some(Constant::Text("hi".into())));
            }
        }
    }
}
