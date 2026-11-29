//! The PE/COFF container (ECMA-335 II.25) and its CLI header.

use crate::error::{Result, bail};
use crate::reader::{Cursor, u16_at, u32_at};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct DataDirectory {
    pub rva: u32,
    pub size: u32,
}

#[derive(Clone, Debug)]
pub struct Section {
    pub name: [u8; 8],
    pub virtual_size: u32,
    pub virtual_address: u32,
    pub raw_size: u32,
    pub raw_pointer: u32,
    pub characteristics: u32,
}

impl Section {
    pub fn name(&self) -> &str {
        let end = self.name.iter().position(|&b| b == 0).unwrap_or(8);
        std::str::from_utf8(&self.name[..end]).unwrap_or("?")
    }
}

/// A parsed PE image: headers, sections and data directories.
#[derive(Clone, Debug)]
pub struct PeFile<'a> {
    pub data: &'a [u8],
    pub machine: u16,
    pub characteristics: u16,
    pub pe32_plus: bool,
    pub sections: Vec<Section>,
    pub directories: Vec<DataDirectory>,
}

/// Index of the CLI header in the optional header's data directories.
pub const CLI_HEADER_DIRECTORY: usize = 14;

impl<'a> PeFile<'a> {
    pub fn parse(data: &'a [u8]) -> Result<Self> {
        if data.get(..2) != Some(b"MZ") {
            bail!("not a PE file: no MZ signature");
        }
        let pe_offset = u32_at(data, 0x3c)? as usize;
        let mut cursor = Cursor::at(data, pe_offset)?;
        if cursor.bytes(4)? != b"PE\0\0" {
            bail!("not a PE file: no PE signature at {pe_offset:#x}");
        }
        let machine = cursor.u16()?;
        let section_count = cursor.u16()?;
        cursor.skip(12)?; // time stamp, symbol table pointer, symbol count
        let optional_size = cursor.u16()? as usize;
        let characteristics = cursor.u16()?;
        let optional = cursor.pos();
        let magic = u16_at(data, optional)?;
        let (pe32_plus, count_at, directories_at) = match magic {
            0x10b => (false, 92, 96),
            0x20b => (true, 108, 112),
            _ => bail!("unknown optional header magic {magic:#x}"),
        };
        let directory_count = if optional_size >= count_at + 4 {
            u32_at(data, optional + count_at)? as usize
        } else {
            0
        };
        let available = optional_size.saturating_sub(directories_at) / 8;
        let mut directories = Vec::with_capacity(directory_count.min(available));
        let mut cursor = Cursor::at(data, optional + directories_at)?;
        for _ in 0..directory_count.min(available).min(16) {
            directories.push(DataDirectory {
                rva: cursor.u32()?,
                size: cursor.u32()?,
            });
        }
        let mut cursor = Cursor::at(data, optional + optional_size)?;
        let mut sections = Vec::with_capacity(section_count.into());
        for _ in 0..section_count {
            let name = cursor.array::<8>()?;
            let virtual_size = cursor.u32()?;
            let virtual_address = cursor.u32()?;
            let raw_size = cursor.u32()?;
            let raw_pointer = cursor.u32()?;
            cursor.skip(12)?; // relocations, line numbers and their counts
            let characteristics = cursor.u32()?;
            sections.push(Section {
                name,
                virtual_size,
                virtual_address,
                raw_size,
                raw_pointer,
                characteristics,
            });
        }
        Ok(Self {
            data,
            machine,
            characteristics,
            pe32_plus,
            sections,
            directories,
        })
    }

    pub fn directory(&self, index: usize) -> DataDirectory {
        self.directories.get(index).copied().unwrap_or_default()
    }

    /// The file bytes backing `rva`, up to the end of its section's raw data.
    ///
    /// When a truncated file ends inside the section, this returns the bytes
    /// that exist instead of rejecting the section as System.Reflection.Metadata
    /// does, so whatever is still intact (often most method bodies) stays readable.
    pub fn at_rva(&self, rva: u32) -> Result<&'a [u8]> {
        for section in &self.sections {
            let start = section.virtual_address;
            if rva < start || rva - start >= section.virtual_size {
                continue;
            }
            let delta = rva - start;
            let backed = section.virtual_size.min(section.raw_size);
            if delta >= backed {
                bail!(
                    "RVA {rva:#x} is in the zero-filled tail of section {}",
                    section.name()
                );
            }
            let begin = section.raw_pointer as usize + delta as usize;
            let end = section.raw_pointer as usize + backed as usize;
            let Some(bytes) = self.data.get(begin..end.min(self.data.len())) else {
                bail!("RVA {rva:#x} maps outside the file");
            };
            return Ok(bytes);
        }
        bail!("RVA {rva:#x} is not inside any section")
    }

    /// Exactly `size` file bytes at `rva`.
    pub fn slice(&self, rva: u32, size: u32) -> Result<&'a [u8]> {
        let bytes = self.at_rva(rva)?;
        let Some(slice) = bytes.get(..size as usize) else {
            bail!("{size} bytes at RVA {rva:#x} pass the end of their section");
        };
        Ok(slice)
    }

    pub fn cli_header(&self) -> Result<CliHeader> {
        let directory = self.directory(CLI_HEADER_DIRECTORY);
        if directory.rva == 0 {
            bail!("not a .NET assembly: the PE file has no CLI header");
        }
        CliHeader::parse(self.slice(directory.rva, 72)?)
    }
}

/// ECMA-335 II.25.3.3, the CLI header.
#[derive(Clone, Copy, Debug)]
pub struct CliHeader {
    pub size: u32,
    pub major_runtime_version: u16,
    pub minor_runtime_version: u16,
    pub metadata: DataDirectory,
    pub flags: u32,
    pub entry_point: u32,
    pub resources: DataDirectory,
    pub strong_name_signature: DataDirectory,
    pub code_manager_table: DataDirectory,
    pub vtable_fixups: DataDirectory,
    pub export_address_table_jumps: DataDirectory,
    pub managed_native_header: DataDirectory,
}

impl CliHeader {
    fn parse(bytes: &[u8]) -> Result<Self> {
        let mut cursor = Cursor::new(bytes);
        let directory = |cursor: &mut Cursor| -> Result<DataDirectory> {
            Ok(DataDirectory {
                rva: cursor.u32()?,
                size: cursor.u32()?,
            })
        };
        let size = cursor.u32()?;
        let major_runtime_version = cursor.u16()?;
        let minor_runtime_version = cursor.u16()?;
        let metadata = directory(&mut cursor)?;
        let flags = cursor.u32()?;
        let entry_point = cursor.u32()?;
        Ok(Self {
            size,
            major_runtime_version,
            minor_runtime_version,
            metadata,
            flags,
            entry_point,
            resources: directory(&mut cursor)?,
            strong_name_signature: directory(&mut cursor)?,
            code_manager_table: directory(&mut cursor)?,
            vtable_fixups: directory(&mut cursor)?,
            export_address_table_jumps: directory(&mut cursor)?,
            managed_native_header: directory(&mut cursor)?,
        })
    }
}
