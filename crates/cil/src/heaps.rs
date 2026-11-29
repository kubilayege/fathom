//! The four metadata heaps (ECMA-335 II.24.2.3 to II.24.2.5).

use crate::error::{Result, bail};
use crate::reader::Cursor;

/// `#Strings`: NUL-terminated UTF-8 identifiers addressed by byte offset.
#[derive(Clone, Copy, Debug, Default)]
pub struct StringHeap<'a> {
    pub data: &'a [u8],
}

impl<'a> StringHeap<'a> {
    pub fn bytes(&self, offset: u32) -> Result<&'a [u8]> {
        let Some(tail) = self.data.get(offset as usize..) else {
            bail!(
                "#Strings offset {offset:#x} is past the heap end {:#x}",
                self.data.len()
            );
        };
        if offset == 0 && tail.is_empty() {
            return Ok(&[]);
        }
        let Some(end) = tail.iter().position(|&b| b == 0) else {
            bail!("#Strings entry at {offset:#x} has no terminator");
        };
        Ok(&tail[..end])
    }

    /// The string at `offset`, with invalid UTF-8 replaced.
    pub fn get(&self, offset: u32) -> Result<String> {
        Ok(String::from_utf8_lossy(self.bytes(offset)?).into_owned())
    }
}

/// `#Blob`: length-prefixed byte arrays addressed by byte offset.
#[derive(Clone, Copy, Debug, Default)]
pub struct BlobHeap<'a> {
    pub data: &'a [u8],
}

impl<'a> BlobHeap<'a> {
    pub fn get(&self, offset: u32) -> Result<&'a [u8]> {
        if offset == 0 && self.data.is_empty() {
            return Ok(&[]);
        }
        let mut cursor = Cursor::at(self.data, offset as usize)?;
        let length = cursor.compressed_u32()?;
        cursor.bytes(length as usize)
    }
}

/// `#GUID`: 16-byte entries addressed by a one-based index.
#[derive(Clone, Copy, Debug, Default)]
pub struct GuidHeap<'a> {
    pub data: &'a [u8],
}

impl GuidHeap<'_> {
    /// `None` for index zero, the null GUID reference.
    pub fn get(&self, index: u32) -> Result<Option<[u8; 16]>> {
        if index == 0 {
            return Ok(None);
        }
        let start = (index as usize - 1) * 16;
        let Some(bytes) = self.data.get(start..start + 16) else {
            bail!("#GUID index {index} is past the heap end");
        };
        Ok(Some(bytes.try_into().expect("16 bytes")))
    }
}

/// `#US`: length-prefixed UTF-16 string literals for `ldstr`.
#[derive(Clone, Copy, Debug, Default)]
pub struct UserStringHeap<'a> {
    pub data: &'a [u8],
}

impl<'a> UserStringHeap<'a> {
    /// The UTF-16 code units at `offset`, without the trailing flag byte.
    pub fn get(&self, offset: u32) -> Result<Vec<u16>> {
        let mut cursor = Cursor::at(self.data, offset as usize)?;
        let length = cursor.compressed_u32()? as usize;
        let bytes = cursor.bytes(length)?;
        Ok(bytes
            .chunks_exact(2)
            .map(|pair| u16::from_le_bytes([pair[0], pair[1]]))
            .collect())
    }

    /// Offsets of every entry after the one at offset zero, in heap order,
    /// including the zero-length entries that trailing padding reads as.
    pub fn offsets(&self) -> Vec<u32> {
        let mut offsets = Vec::new();
        let mut offset = 0usize;
        while let Ok(mut cursor) = Cursor::at(self.data, offset) {
            let Ok(length) = cursor.compressed_u32() else {
                break;
            };
            let next = cursor.pos() + length as usize;
            if next >= self.data.len() {
                break;
            }
            offsets.push(next as u32);
            offset = next;
        }
        offsets
    }
}
