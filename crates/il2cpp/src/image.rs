//! Loaded-address view of an AArch64 `libil2cpp.so`: bytes by virtual address and
//! the pointers the dynamic loader would write, without applying a load bias.

use std::collections::HashMap;

use crate::Result;

const ET_DYN: u16 = 3;
const EM_AARCH64: u16 = 183;
const PT_LOAD: u32 = 1;
const PT_DYNAMIC: u32 = 2;
const PF_X: u32 = 1;
const PF_W: u32 = 2;
const DT_NULL: u64 = 0;
const DT_RELA: u64 = 7;
const DT_RELASZ: u64 = 8;
const DT_RELAENT: u64 = 9;
const DT_REL: u64 = 17;
const DT_ANDROID_REL: u64 = 0x6000_000f;
const DT_ANDROID_RELA: u64 = 0x6000_0011;
const R_AARCH64_RELATIVE: u64 = 1027;
const RELA_SIZE: usize = 24;

struct Segment {
    address: u64,
    offset: u64,
    file_size: u64,
    writable: bool,
    executable: bool,
}

pub struct Image<'a> {
    data: &'a [u8],
    segments: Vec<Segment>,
    /// A slot the loader rewrites: `Some` is a local pointer, `None` depends on a symbol.
    relocated: HashMap<u64, Option<u64>>,
}

impl<'a> Image<'a> {
    pub fn parse(data: &'a [u8]) -> Result<Self> {
        let u16_at = |at: usize| Some(u16::from_le_bytes(data.get(at..at + 2)?.try_into().ok()?));
        let u32_at = |at: usize| Some(u32::from_le_bytes(data.get(at..at + 4)?.try_into().ok()?));
        let u64_at = |at: usize| Some(u64::from_le_bytes(data.get(at..at + 8)?.try_into().ok()?));
        // ELF64, little-endian, ET_DYN, EM_AARCH64.
        if data.get(..6) != Some(&[0x7f, b'E', b'L', b'F', 2, 1])
            || u16_at(16) != Some(ET_DYN)
            || u16_at(18) != Some(EM_AARCH64)
        {
            return Err(
                "The IL2CPP library must be a 64-bit little-endian AArch64 shared object".into(),
            );
        }
        let truncated = "The IL2CPP library has truncated program headers";
        let table = usize::try_from(u64_at(0x20).ok_or(truncated)?).map_err(|e| e.to_string())?;
        let entry_size = usize::from(u16_at(0x36).ok_or(truncated)?);
        let count = usize::from(u16_at(0x38).ok_or(truncated)?);
        if entry_size < 56 {
            return Err(truncated.into());
        }
        let mut segments = Vec::new();
        let mut dynamic = None;
        for index in 0..count {
            let at = index
                .checked_mul(entry_size)
                .and_then(|delta| table.checked_add(delta))
                .ok_or(truncated)?;
            let kind = u32_at(at).ok_or(truncated)?;
            let flags = u32_at(at + 4).ok_or(truncated)?;
            let offset = u64_at(at + 8).ok_or(truncated)?;
            let address = u64_at(at + 16).ok_or(truncated)?;
            let file_size = u64_at(at + 32).ok_or(truncated)?;
            match kind {
                PT_LOAD => segments.push(Segment {
                    address,
                    offset,
                    file_size,
                    writable: flags & PF_W != 0,
                    executable: flags & PF_X != 0,
                }),
                PT_DYNAMIC => dynamic = Some((address, file_size)),
                _ => {}
            }
        }
        let mut image = Self {
            data,
            segments,
            relocated: HashMap::new(),
        };
        let mut tags: HashMap<u64, u64> = HashMap::new();
        if let Some((address, size)) = dynamic {
            let rows = image
                .bytes(address, size)
                .ok_or("The IL2CPP library has an unreadable dynamic table")?;
            for row in rows.as_chunks::<16>().0 {
                let tag = u64::from_le_bytes(row[..8].try_into().expect("tag"));
                if tag == DT_NULL {
                    break;
                }
                let value = u64::from_le_bytes(row[8..].try_into().expect("value"));
                tags.entry(tag).or_insert(value);
            }
        }
        if [DT_REL, DT_ANDROID_REL, DT_ANDROID_RELA]
            .iter()
            .any(|tag| tags.contains_key(tag))
        {
            return Err(
                "The IL2CPP library uses REL or Android packed relocations, which are not supported"
                    .into(),
            );
        }
        // RELR entries add the load bias to the word already in the file, so with a
        // zero bias the file bytes are the pointers and need no table here.
        if let (Some(&address), Some(&size)) = (tags.get(&DT_RELA), tags.get(&DT_RELASZ)) {
            if tags.get(&DT_RELAENT) != Some(&(RELA_SIZE as u64)) {
                return Err("The IL2CPP library has an unexpected relocation entry size".into());
            }
            let table = image
                .bytes(address, size)
                .ok_or("The IL2CPP library's relocation table is outside its loaded data")?;
            let (rows, _) = table.as_chunks::<RELA_SIZE>();
            let mut relocated = HashMap::with_capacity(rows.len());
            for row in rows {
                let slot = u64::from_le_bytes(row[0..8].try_into().expect("offset"));
                let info = u64::from_le_bytes(row[8..16].try_into().expect("info"));
                let addend = u64::from_le_bytes(row[16..24].try_into().expect("addend"));
                let local = info == R_AARCH64_RELATIVE;
                relocated
                    .entry(slot)
                    .and_modify(|value| *value = None)
                    .or_insert(local.then_some(addend));
            }
            image.relocated = relocated;
        }
        Ok(image)
    }

    /// Loaded segments as (address, file offset, size).
    pub fn segments(&self) -> Vec<(u64, u64, u64)> {
        self.segments
            .iter()
            .map(|segment| (segment.address, segment.offset, segment.file_size))
            .collect()
    }

    /// Executable loaded segments as (address, file offset, size).
    pub fn executable_segments(&self) -> Vec<(u64, u64, u64)> {
        self.segments
            .iter()
            .filter(|segment| segment.executable)
            .map(|segment| (segment.address, segment.offset, segment.file_size))
            .collect()
    }

    pub fn is_code(&self, address: u64) -> bool {
        address.is_multiple_of(4)
            && self.segments.iter().any(|segment| {
                segment.executable
                    && address
                        .checked_sub(segment.address)
                        .is_some_and(|delta| delta + 4 <= segment.file_size)
            })
    }

    /// The end of the executable segment that holds `address`.
    pub fn code_end(&self, address: u64) -> Option<u64> {
        self.segments.iter().find_map(|segment| {
            let delta = address.checked_sub(segment.address)?;
            (segment.executable && delta < segment.file_size)
                .then(|| segment.address + segment.file_size)
        })
    }

    pub fn bytes(&self, address: u64, length: u64) -> Option<&'a [u8]> {
        let segment = self.segments.iter().find(|segment| {
            address
                .checked_sub(segment.address)
                .is_some_and(|delta| delta < segment.file_size)
        })?;
        let delta = address - segment.address;
        if delta.checked_add(length)? > segment.file_size {
            return None;
        }
        let start = usize::try_from(segment.offset + delta).ok()?;
        self.data
            .get(start..start.checked_add(usize::try_from(length).ok()?)?)
    }

    pub fn u32_at(&self, address: u64) -> Option<u32> {
        Some(u32::from_le_bytes(self.bytes(address, 4)?.try_into().ok()?))
    }

    pub fn u64_at(&self, address: u64) -> Option<u64> {
        Some(u64::from_le_bytes(self.bytes(address, 8)?.try_into().ok()?))
    }

    /// The pointer stored at `address` once the library is loaded at bias zero.
    pub fn pointer(&self, address: u64) -> Option<u64> {
        match self.relocated.get(&address) {
            Some(value) => *value,
            None => self.u64_at(address),
        }
    }

    pub fn c_string(&self, address: u64) -> Option<&'a str> {
        let segment = self.segments.iter().find(|segment| {
            address
                .checked_sub(segment.address)
                .is_some_and(|delta| delta < segment.file_size)
        })?;
        let start = usize::try_from(segment.offset + (address - segment.address)).ok()?;
        let end = usize::try_from(segment.offset + segment.file_size).ok()?;
        let bytes = self.data.get(start..end)?;
        let length = bytes.iter().take(1024).position(|&byte| byte == 0)?;
        std::str::from_utf8(&bytes[..length]).ok()
    }

    /// The defined symbols of the dynamic symbol table: (name, address).
    pub fn dynamic_symbols(&self) -> Vec<(&'a str, u64)> {
        let data = self.data;
        let u16_at = |at: usize| Some(u16::from_le_bytes(data.get(at..at + 2)?.try_into().ok()?));
        let u32_at = |at: usize| Some(u32::from_le_bytes(data.get(at..at + 4)?.try_into().ok()?));
        let u64_at = |at: usize| Some(u64::from_le_bytes(data.get(at..at + 8)?.try_into().ok()?));
        let section = |index: usize| -> Option<(u32, usize, usize, u32)> {
            let table = u64_at(0x28)? as usize;
            let size = usize::from(u16_at(0x3a)?);
            let at = table.checked_add(index.checked_mul(size)?)?;
            Some((
                u32_at(at + 4)?,
                u64_at(at + 24)? as usize,
                u64_at(at + 32)? as usize,
                u32_at(at + 40)?,
            ))
        };
        let count = u16_at(0x3c).map_or(0, usize::from);
        let mut out = Vec::new();
        for index in 0..count {
            let Some((kind, offset, size, link)) = section(index) else {
                continue;
            };
            // SHT_DYNSYM
            if kind != 11 {
                continue;
            }
            let Some((_, strings, strings_size, _)) = section(link as usize) else {
                continue;
            };
            for entry in (offset..offset + size).step_by(24) {
                let (Some(name), Some(shndx), Some(value)) =
                    (u32_at(entry), u16_at(entry + 6), u64_at(entry + 8))
                else {
                    continue;
                };
                if shndx == 0 || value == 0 || name as usize >= strings_size {
                    continue;
                }
                let start = strings + name as usize;
                let Some(bytes) = data.get(start..strings + strings_size) else {
                    continue;
                };
                let end = bytes.iter().position(|&b| b == 0).unwrap_or(bytes.len());
                if let Ok(text) = std::str::from_utf8(&bytes[..end]) {
                    out.push((text, value));
                }
            }
        }
        out
    }

    /// Aligned slots in writable data whose stored word is `value`.
    /// The places a relocation sets to `value`, sorted.
    pub fn pointers_to(&self, value: u64) -> Vec<u64> {
        let mut found: Vec<u64> = self
            .relocated
            .iter()
            .filter(|(_, v)| **v == Some(value))
            .map(|(&at, _)| at)
            .collect();
        found.sort_unstable();
        found
    }

    pub fn words_equal(&self, value: u64) -> Vec<u64> {
        let needle = value.to_le_bytes();
        let mut found = Vec::new();
        for segment in self.segments.iter().filter(|segment| segment.writable) {
            let first = segment.address.next_multiple_of(8);
            let end = segment.address + segment.file_size;
            let mut slot = first;
            while slot + 8 <= end {
                if self.bytes(slot, 8) == Some(&needle[..]) {
                    found.push(slot);
                }
                slot += 8;
            }
        }
        found
    }
}
