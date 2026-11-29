//! The metadata root and its streams (ECMA-335 II.24.2.1 and II.24.2.2).

use crate::error::{Result, bail};
use crate::heaps::{BlobHeap, GuidHeap, StringHeap, UserStringHeap};
use crate::reader::Cursor;
use crate::tables::Tables;

/// The `BSJB` metadata root signature.
pub const SIGNATURE: u32 = 0x424a_5342;

#[derive(Clone, Debug)]
pub struct Stream<'a> {
    pub name: String,
    pub offset: u32,
    pub data: &'a [u8],
}

/// A metadata block: its streams, heaps and tables.
#[derive(Clone, Debug)]
pub struct Metadata<'a> {
    pub data: &'a [u8],
    pub major_version: u16,
    pub minor_version: u16,
    /// The runtime version string, such as `v4.0.30319`.
    pub version: String,
    pub flags: u16,
    pub streams: Vec<Stream<'a>>,
    /// Whether the tables came from an uncompressed `#-` stream.
    pub uncompressed: bool,
    /// Whether a `#JTD` stream forces every reference to four bytes.
    pub minimal_delta: bool,
    pub strings: StringHeap<'a>,
    pub user_strings: UserStringHeap<'a>,
    pub blobs: BlobHeap<'a>,
    pub guids: GuidHeap<'a>,
    pub tables: Tables<'a>,
}

impl<'a> Metadata<'a> {
    pub fn parse(data: &'a [u8]) -> Result<Self> {
        let mut cursor = Cursor::new(data);
        let signature = cursor.u32()?;
        if signature != SIGNATURE {
            bail!("metadata signature is {signature:#010x}, not BSJB");
        }
        let major_version = cursor.u16()?;
        let minor_version = cursor.u16()?;
        cursor.skip(4)?;
        let version_length = cursor.u32()? as usize;
        let version_bytes = cursor.bytes(version_length)?;
        let end = version_bytes
            .iter()
            .position(|&b| b == 0)
            .unwrap_or(version_bytes.len());
        let version = String::from_utf8_lossy(&version_bytes[..end]).into_owned();
        let flags = cursor.u16()?;
        let stream_count = cursor.u16()?;
        let mut streams = Vec::with_capacity(stream_count.into());
        for _ in 0..stream_count {
            let offset = cursor.u32()?;
            let size = cursor.u32()?;
            let name_start = cursor.pos();
            let mut name = Vec::new();
            loop {
                let byte = cursor.u8()?;
                if byte == 0 {
                    break;
                }
                name.push(byte);
                if name.len() > 32 {
                    bail!("metadata stream name at {name_start:#x} is longer than 32 bytes");
                }
            }
            cursor.align4()?;
            let Some(stream) = (offset as usize)
                .checked_add(size as usize)
                .and_then(|end| data.get(offset as usize..end))
            else {
                bail!(
                    "metadata stream at {offset:#x} with {size} bytes passes the end of the metadata"
                );
            };
            streams.push(Stream {
                name: String::from_utf8_lossy(&name).into_owned(),
                offset,
                data: stream,
            });
        }

        let find = |name: &str| {
            streams
                .iter()
                .find(|stream| stream.name == name)
                .map(|stream| stream.data)
        };
        let minimal_delta = find("#JTD").is_some();
        let (table_stream, uncompressed) = match (find("#~"), find("#-")) {
            (Some(data), _) => (data, false),
            (None, Some(data)) => (data, true),
            (None, None) => bail!("metadata has no #~ or #- table stream"),
        };
        Ok(Self {
            data,
            major_version,
            minor_version,
            version,
            flags,
            uncompressed,
            minimal_delta,
            strings: StringHeap {
                data: find("#Strings").unwrap_or_default(),
            },
            user_strings: UserStringHeap {
                data: find("#US").unwrap_or_default(),
            },
            blobs: BlobHeap {
                data: find("#Blob").unwrap_or_default(),
            },
            guids: GuidHeap {
                data: find("#GUID").unwrap_or_default(),
            },
            tables: Tables::parse(table_stream, minimal_delta)?,
            streams,
        })
    }

    /// The offset of the table stream within the metadata block.
    pub fn table_stream_offset(&self) -> u32 {
        let name = if self.uncompressed { "#-" } else { "#~" };
        self.streams
            .iter()
            .find(|stream| stream.name == name)
            .map_or(0, |stream| stream.offset)
    }
}
