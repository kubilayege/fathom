use crate::error::{Result, bail};

/// A bounds-checked little-endian cursor over a byte slice.
#[derive(Clone, Debug)]
pub struct Cursor<'a> {
    data: &'a [u8],
    pos: usize,
}

impl<'a> Cursor<'a> {
    pub fn new(data: &'a [u8]) -> Self {
        Self { data, pos: 0 }
    }

    pub fn at(data: &'a [u8], pos: usize) -> Result<Self> {
        if pos > data.len() {
            bail!("offset {pos:#x} is past the end of {} bytes", data.len());
        }
        Ok(Self { data, pos })
    }

    pub fn pos(&self) -> usize {
        self.pos
    }

    pub fn remaining(&self) -> usize {
        self.data.len() - self.pos
    }

    pub fn is_empty(&self) -> bool {
        self.pos == self.data.len()
    }

    pub fn rest(&self) -> &'a [u8] {
        &self.data[self.pos..]
    }

    pub fn skip(&mut self, count: usize) -> Result<()> {
        self.bytes(count).map(|_| ())
    }

    pub fn bytes(&mut self, count: usize) -> Result<&'a [u8]> {
        let Some(end) = self
            .pos
            .checked_add(count)
            .filter(|&end| end <= self.data.len())
        else {
            bail!(
                "reading {count} bytes at {:#x} passes the end of {} bytes",
                self.pos,
                self.data.len()
            );
        };
        let bytes = &self.data[self.pos..end];
        self.pos = end;
        Ok(bytes)
    }

    pub fn array<const N: usize>(&mut self) -> Result<[u8; N]> {
        Ok(self.bytes(N)?.try_into().expect("length checked"))
    }

    pub fn u8(&mut self) -> Result<u8> {
        Ok(self.bytes(1)?[0])
    }

    pub fn peek_u8(&self) -> Result<u8> {
        self.clone().u8()
    }

    pub fn u16(&mut self) -> Result<u16> {
        Ok(u16::from_le_bytes(self.array()?))
    }

    pub fn u32(&mut self) -> Result<u32> {
        Ok(u32::from_le_bytes(self.array()?))
    }

    pub fn u64(&mut self) -> Result<u64> {
        Ok(u64::from_le_bytes(self.array()?))
    }

    /// Reads an unsigned value of `width` bytes, 2 or 4, as used for table columns.
    pub fn uint(&mut self, width: usize) -> Result<u32> {
        match width {
            1 => self.u8().map(u32::from),
            2 => self.u16().map(u32::from),
            4 => self.u32(),
            _ => unreachable!("column width {width}"),
        }
    }

    /// ECMA-335 II.23.2 compressed unsigned integer.
    pub fn compressed_u32(&mut self) -> Result<u32> {
        let first = self.u8()?;
        if first & 0x80 == 0 {
            Ok(first.into())
        } else if first & 0xc0 == 0x80 {
            Ok((u32::from(first & 0x3f) << 8) | u32::from(self.u8()?))
        } else if first & 0xe0 == 0xc0 {
            let rest = self.array::<3>()?;
            Ok((u32::from(first & 0x1f) << 24)
                | (u32::from(rest[0]) << 16)
                | (u32::from(rest[1]) << 8)
                | u32::from(rest[2]))
        } else {
            bail!(
                "invalid compressed integer lead byte {first:#04x} at {:#x}",
                self.pos - 1
            )
        }
    }

    /// ECMA-335 II.23.2 compressed signed integer: the sign is the low bit of the
    /// unsigned encoding, and negative values are offset by the width's range.
    pub fn compressed_i32(&mut self) -> Result<i32> {
        let start = self.pos;
        let value = self.compressed_u32()?;
        let sign_bits = match self.pos - start {
            1 => 6,
            2 => 13,
            _ => 28,
        };
        let magnitude = (value >> 1) as i32;
        Ok(if value & 1 == 0 {
            magnitude
        } else {
            magnitude - (1 << sign_bits)
        })
    }

    /// Advances to the next multiple of four, measured from the start of the slice.
    pub fn align4(&mut self) -> Result<()> {
        let padding = (4 - self.pos % 4) % 4;
        self.skip(padding)
    }
}

pub fn u16_at(data: &[u8], offset: usize) -> Result<u16> {
    Cursor::at(data, offset)?.u16()
}

pub fn u32_at(data: &[u8], offset: usize) -> Result<u32> {
    Cursor::at(data, offset)?.u32()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn compressed_unsigned_matches_the_standard_examples() {
        let cases: &[(&[u8], u32)] = &[
            (&[0x03], 0x03),
            (&[0x7f], 0x7f),
            (&[0x80, 0x80], 0x80),
            (&[0xae, 0x57], 0x2e57),
            (&[0xbf, 0xff], 0x3fff),
            (&[0xc0, 0x00, 0x40, 0x00], 0x4000),
            (&[0xdf, 0xff, 0xff, 0xff], 0x1fff_ffff),
        ];
        for (bytes, expected) in cases {
            assert_eq!(Cursor::new(bytes).compressed_u32().unwrap(), *expected);
        }
        assert!(Cursor::new(&[0xe0]).compressed_u32().is_err());
    }

    #[test]
    fn compressed_signed_matches_the_standard_examples() {
        let cases: &[(&[u8], i32)] = &[
            (&[0x06], 3),
            (&[0x7b], -3),
            (&[0x80, 0x80], 64),
            (&[0x01], -64),
            (&[0xc0, 0x00, 0x40, 0x00], 8192),
            (&[0x80, 0x01], -8192),
            (&[0xdf, 0xff, 0xff, 0xfe], 268_435_455),
            (&[0xc0, 0x00, 0x00, 0x01], -268_435_456),
        ];
        for (bytes, expected) in cases {
            assert_eq!(
                Cursor::new(bytes).compressed_i32().unwrap(),
                *expected,
                "{bytes:02x?}"
            );
        }
    }
}
