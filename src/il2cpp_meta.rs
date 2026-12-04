//! Typed rows of `global-metadata.dat`, metadata versions 31 (Unity 2022.3 and
//! 6000.0) and 39 (Unity 6000.1 and later).
//!
//! Version 39 gives each section a row count besides its offset and size, and
//! writes some indices as narrowly as the table they index allows.

use std::collections::HashMap;

use crate::inspect::Result;

const MAGIC: u32 = 0xfab1_1baf;
pub(crate) const VERSIONS: [u32; 2] = [31, 39];
pub(crate) const NONE: u32 = u32::MAX;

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

/// The bytes of the indices whose width varies (version 39).
#[derive(Clone, Copy)]
struct Widths {
    ty: usize,
    def: usize,
    container: usize,
    parameter: usize,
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
                "IL2CPP metadata version {version} is not supported yet (versions 31, Unity 2022.3 to 6000.0, and 39, Unity 6000.1 and later, are)"
            )
            .into());
        }
        let v39 = version >= 39;
        // Each section: offset and size; version 39 adds the row count.
        let entry = if v39 { 12 } else { 8 };
        let header = 8 + 31 * entry;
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
            }
        } else {
            Widths {
                ty: 4,
                def: 4,
                container: 4,
                parameter: 4,
            }
        };
        let w = widths;
        let table = |index: usize, row: usize| -> Result<Table<'a>> {
            let bytes = section(index)?;
            if !bytes.len().is_multiple_of(row) || (v39 && bytes.len() / row != count(index)?) {
                return Err("A metadata table has a partial row".into());
            }
            Ok(Table { bytes, row })
        };
        let mut metadata = Self {
            version,
            widths,
            enum_type: NONE,
            strings: section(2)?,
            default_data: section(8)?,
            methods: table(5, 20 + w.def + w.ty + w.parameter + w.container)?,
            parameters: table(10, 8 + w.ty)?,
            fields: table(11, 8 + w.ty)?,
            types: table(19, if v39 { 68 + 3 * w.ty + w.container } else { 88 })?,
            images: table(20, 32 + 2 * w.def)?,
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
        metadata.field_defaults = defaults(table(7, 8 + w.ty)?, 4);
        metadata.parameter_defaults = defaults(table(6, 4 + w.parameter + w.ty)?, w.parameter);
        if v39 {
            metadata.enum_type = (0..metadata.type_count())
                .filter_map(|index| metadata.type_row(index))
                .find(|row| row.namespace == "System" && row.name == "Enum")
                .map_or(NONE, |row| row.byval_type);
        }
        Ok(metadata)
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
        let byval_type = c.index(w.ty)?;
        let _declaring_type = c.index(w.ty)?;
        let mut parent_type = c.index(w.ty)?;
        let mut element_type = if self.version >= 39 {
            NONE
        } else {
            c.index(w.ty)?
        };
        let generic_container = c.index(w.container)?;
        let flags = c.u32()?;
        let field_start = c.u32()?;
        let method_start = c.u32()?;
        c.skip(8);
        let nested_start = c.u32()?;
        c.skip(12);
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
        c.skip(4);
        let parameter_start = c.index(w.parameter)?;
        let _generic_container = c.index(w.container)?;
        let token = c.u32()?;
        let flags = c.u16()?;
        c.skip(4);
        Some(MethodRow {
            name,
            return_type,
            parameter_start,
            token,
            flags,
            parameter_count: c.u16()?,
        })
    }

    pub(crate) fn parameter(&self, index: usize) -> Option<ParameterRow<'a>> {
        let mut c = Cursor::new(self.parameters.get(index)?);
        let name = self.string(c.u32()?);
        c.skip(4);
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
        Some(match kind {
            0x02 => Constant::Bool(*data.first()? != 0),
            0x03 => Constant::Char(u16_at(data, 0)?),
            0x04 => Constant::Integer(i64::from(*data.first()? as i8)),
            0x05 => Constant::Unsigned(u64::from(*data.first()?)),
            0x06 => Constant::Integer(i64::from(u16_at(data, 0)? as i16)),
            0x07 => Constant::Unsigned(u64::from(u16_at(data, 0)?)),
            0x08 => Constant::Integer(i64::from(compressed_i32(data)?.0)),
            0x09 => Constant::Unsigned(u64::from(compressed_u32(data)?.0)),
            0x0a => Constant::Integer(i64::from_le_bytes(data.get(..8)?.try_into().ok()?)),
            0x0b => Constant::Unsigned(u64::from_le_bytes(data.get(..8)?.try_into().ok()?)),
            0x0c => Constant::Single(f32::from_le_bytes(data.get(..4)?.try_into().ok()?)),
            0x0d => Constant::Double(f64::from_le_bytes(data.get(..8)?.try_into().ok()?)),
            0x0e => {
                let (length, used) = compressed_i32(data)?;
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
}
