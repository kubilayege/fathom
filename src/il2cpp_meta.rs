//! Typed rows of `global-metadata.dat`, metadata version 31 (Unity 2022.3 and 6000).

use std::collections::HashMap;

use crate::inspect::Result;

const MAGIC: u32 = 0xfab1_1baf;
pub(crate) const VERSION: u32 = 31;
const HEADER_SIZE: usize = 256;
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

pub(crate) struct Metadata<'a> {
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
        if version != VERSION {
            return Err(format!(
                "IL2CPP metadata version {version} is not supported yet (this build reads version {VERSION}, Unity 2022.3 and 6000)"
            )
            .into());
        }
        let table = |index: usize, row: usize| -> Result<Table<'a>> {
            let start = u32_at(data, 8 + index * 8).ok_or("Truncated metadata header")? as usize;
            let size = u32_at(data, 12 + index * 8).ok_or("Truncated metadata header")? as usize;
            let bytes = start
                .checked_add(size)
                .filter(|_| start >= HEADER_SIZE)
                .and_then(|end| data.get(start..end))
                .ok_or("A metadata table lies outside the file")?;
            if !size.is_multiple_of(row) {
                return Err("A metadata table has a partial row".into());
            }
            Ok(Table { bytes, row })
        };
        let defaults = |rows: Table<'a>| -> HashMap<u32, (u32, u32)> {
            (0..rows.len())
                .filter_map(|index| {
                    let row = rows.get(index)?;
                    Some((u32_at(row, 0)?, (u32_at(row, 4)?, u32_at(row, 8)?)))
                })
                .collect()
        };
        Ok(Self {
            strings: table(2, 1)?.bytes,
            default_data: table(8, 1)?.bytes,
            methods: table(5, 36)?,
            parameters: table(10, 12)?,
            fields: table(11, 12)?,
            types: table(19, 88)?,
            images: table(20, 40)?,
            nested: table(15, 4)?,
            generic_parameters: table(12, 16)?,
            field_defaults: defaults(table(7, 12)?),
            parameter_defaults: defaults(table(6, 12)?),
        })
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

    pub(crate) fn image(&self, index: usize) -> Option<ImageRow<'a>> {
        let row = self.images.get(index)?;
        Some(ImageRow {
            name: self.string(u32_at(row, 0)?),
            type_start: u32_at(row, 8)?,
            type_count: u32_at(row, 12)?,
        })
    }

    pub(crate) fn type_row(&self, index: usize) -> Option<TypeRow<'a>> {
        let row = self.types.get(index)?;
        let bits = u32_at(row, 80)?;
        Some(TypeRow {
            name: self.string(u32_at(row, 0)?),
            namespace: self.string(u32_at(row, 4)?),
            byval_type: u32_at(row, 8)?,
            parent_type: u32_at(row, 16)?,
            element_type: u32_at(row, 20)?,
            generic_container: u32_at(row, 24)?,
            flags: u32_at(row, 28)?,
            field_start: u32_at(row, 32)?,
            method_start: u32_at(row, 36)?,
            nested_start: u32_at(row, 48)?,
            method_count: u16_at(row, 64)?,
            field_count: u16_at(row, 68)?,
            nested_count: u16_at(row, 72)?,
            is_value_type: bits & 1 != 0,
            is_enum: bits & 2 != 0,
        })
    }

    pub(crate) fn method(&self, index: usize) -> Option<MethodRow<'a>> {
        let row = self.methods.get(index)?;
        Some(MethodRow {
            name: self.string(u32_at(row, 0)?),
            return_type: u32_at(row, 8)?,
            parameter_start: u32_at(row, 16)?,
            token: u32_at(row, 24)?,
            flags: u16_at(row, 28)?,
            parameter_count: u16_at(row, 34)?,
        })
    }

    pub(crate) fn parameter(&self, index: usize) -> Option<ParameterRow<'a>> {
        let row = self.parameters.get(index)?;
        Some(ParameterRow {
            name: self.string(u32_at(row, 0)?),
            type_index: u32_at(row, 8)?,
        })
    }

    pub(crate) fn field(&self, index: usize) -> Option<FieldRow<'a>> {
        let row = self.fields.get(index)?;
        Some(FieldRow {
            name: self.string(u32_at(row, 0)?),
            type_index: u32_at(row, 4)?,
        })
    }

    pub(crate) fn nested_type(&self, index: usize) -> Option<u32> {
        u32_at(self.nested.get(index)?, 0)
    }

    pub(crate) fn generic_parameter_name(&self, index: u32) -> Option<&'a str> {
        let row = self.generic_parameters.get(index as usize)?;
        Some(self.string(u32_at(row, 4)?))
    }

    /// Where a generic parameter sits in its owner's parameter list.
    pub(crate) fn generic_parameter_position(&self, index: u32) -> Option<u16> {
        u16_at(self.generic_parameters.get(index as usize)?, 12)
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
