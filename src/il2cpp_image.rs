//! Loaded-address view of an AArch64 `libil2cpp.so`: bytes by virtual address and
//! the pointers the dynamic loader would write, without applying a load bias.

use std::collections::HashMap;

use crate::inspect::Result;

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

pub(crate) struct Image<'a> {
    data: &'a [u8],
    segments: Vec<Segment>,
    /// A slot the loader rewrites: `Some` is a local pointer, `None` depends on a symbol.
    relocated: HashMap<u64, Option<u64>>,
}

impl<'a> Image<'a> {
    pub(crate) fn parse(data: &'a [u8]) -> Result<Self> {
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
        let table = usize::try_from(u64_at(0x20).ok_or(truncated)?)?;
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
    pub(crate) fn segments(&self) -> Vec<(u64, u64, u64)> {
        self.segments
            .iter()
            .map(|segment| (segment.address, segment.offset, segment.file_size))
            .collect()
    }

    pub(crate) fn is_code(&self, address: u64) -> bool {
        address.is_multiple_of(4)
            && self.segments.iter().any(|segment| {
                segment.executable
                    && address
                        .checked_sub(segment.address)
                        .is_some_and(|delta| delta + 4 <= segment.file_size)
            })
    }

    /// The end of the executable segment that holds `address`.
    pub(crate) fn code_end(&self, address: u64) -> Option<u64> {
        self.segments.iter().find_map(|segment| {
            let delta = address.checked_sub(segment.address)?;
            (segment.executable && delta < segment.file_size)
                .then(|| segment.address + segment.file_size)
        })
    }

    pub(crate) fn bytes(&self, address: u64, length: u64) -> Option<&'a [u8]> {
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

    pub(crate) fn u32_at(&self, address: u64) -> Option<u32> {
        Some(u32::from_le_bytes(self.bytes(address, 4)?.try_into().ok()?))
    }

    pub(crate) fn u64_at(&self, address: u64) -> Option<u64> {
        Some(u64::from_le_bytes(self.bytes(address, 8)?.try_into().ok()?))
    }

    /// The pointer stored at `address` once the library is loaded at bias zero.
    pub(crate) fn pointer(&self, address: u64) -> Option<u64> {
        match self.relocated.get(&address) {
            Some(value) => *value,
            None => self.u64_at(address),
        }
    }

    pub(crate) fn c_string(&self, address: u64) -> Option<&'a str> {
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

    /// Aligned slots in writable data whose stored word is `value`.
    pub(crate) fn words_equal(&self, value: u64) -> Vec<u64> {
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

#[cfg(test)]
mod tests {
    use super::*;

    const BASE: u64 = 0x1000;

    fn put(bytes: &mut [u8], at: usize, value: &[u8]) {
        bytes[at..at + value.len()].copy_from_slice(value);
    }

    /// One writable segment mapping the whole file at `BASE`, with a dynamic table
    /// at 0x100 and three relocation rows at 0x180.
    fn library(machine: u16, extra_tag: Option<u64>) -> Vec<u8> {
        let mut bytes = vec![0u8; 0x400];
        put(&mut bytes, 0, &[0x7f, b'E', b'L', b'F', 2, 1, 1]);
        put(&mut bytes, 16, &ET_DYN.to_le_bytes());
        put(&mut bytes, 18, &machine.to_le_bytes());
        put(&mut bytes, 0x20, &0x40u64.to_le_bytes());
        put(&mut bytes, 0x36, &56u16.to_le_bytes());
        put(&mut bytes, 0x38, &2u16.to_le_bytes());
        for (index, (kind, flags, offset, size)) in [
            (PT_LOAD, PF_W | 4, 0u64, 0x400u64),
            (PT_DYNAMIC, 4, 0x100, 0x60),
        ]
        .into_iter()
        .enumerate()
        {
            let at = 0x40 + index * 56;
            put(&mut bytes, at, &kind.to_le_bytes());
            put(&mut bytes, at + 4, &flags.to_le_bytes());
            put(&mut bytes, at + 8, &offset.to_le_bytes());
            put(&mut bytes, at + 16, &(BASE + offset).to_le_bytes());
            put(&mut bytes, at + 32, &size.to_le_bytes());
            put(&mut bytes, at + 40, &size.to_le_bytes());
        }
        let mut tags = vec![(DT_RELA, BASE + 0x180), (DT_RELASZ, 72), (DT_RELAENT, 24)];
        tags.extend(extra_tag.map(|tag| (tag, 0)));
        tags.push((DT_NULL, 0));
        for (index, (tag, value)) in tags.into_iter().enumerate() {
            put(&mut bytes, 0x100 + index * 16, &tag.to_le_bytes());
            put(&mut bytes, 0x108 + index * 16, &value.to_le_bytes());
        }
        for (index, (slot, info, addend)) in [
            (BASE + 0x200, R_AARCH64_RELATIVE, BASE + 0x300),
            (BASE + 0x208, 257 | 1 << 32, 0),
            (BASE + 0x218, R_AARCH64_RELATIVE, BASE + 0x310),
        ]
        .into_iter()
        .enumerate()
        {
            let at = 0x180 + index * 24;
            put(&mut bytes, at, &slot.to_le_bytes());
            put(&mut bytes, at + 8, &info.to_le_bytes());
            put(&mut bytes, at + 16, &addend.to_le_bytes());
        }
        put(&mut bytes, 0x210, &0x1234u64.to_le_bytes());
        put(&mut bytes, 0x220, &0x1234u64.to_le_bytes());
        put(&mut bytes, 0x300, b"Assembly-CSharp.dll\0");
        bytes
    }

    #[test]
    fn pointers_come_from_local_relocations_or_the_file() {
        let bytes = library(EM_AARCH64, None);
        let image = Image::parse(&bytes).unwrap();
        // A RELATIVE row replaces whatever the file holds.
        assert_eq!(image.pointer(BASE + 0x200), Some(BASE + 0x300));
        // A slot bound to a symbol has no value before load.
        assert_eq!(image.pointer(BASE + 0x208), None);
        // An unrelocated slot is its file bytes.
        assert_eq!(image.pointer(BASE + 0x210), Some(0x1234));
        assert_eq!(image.c_string(BASE + 0x300), Some("Assembly-CSharp.dll"));
        assert_eq!(image.words_equal(0x1234), [BASE + 0x210, BASE + 0x220]);
        assert_eq!(image.segments(), [(BASE, 0, 0x400)]);
        assert_eq!(image.bytes(BASE + 0x3fc, 8), None);
        assert!(!image.is_code(BASE + 0x200));
    }

    #[test]
    fn other_machines_and_packed_relocations_are_refused() {
        assert!(Image::parse(&library(62, None)).is_err());
        assert!(Image::parse(&library(EM_AARCH64, Some(DT_ANDROID_RELA))).is_err());
        assert!(Image::parse(&library(EM_AARCH64, None)[..0x60]).is_err());
    }
}
