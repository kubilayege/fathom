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
const DT_RELRSZ: u64 = 35;
const DT_RELR: u64 = 36;
const DT_RELRENT: u64 = 37;
const DT_ANDROID_REL: u64 = 0x6000_000f;
const DT_ANDROID_RELSZ: u64 = 0x6000_0010;
const DT_ANDROID_RELA: u64 = 0x6000_0011;
const DT_ANDROID_RELASZ: u64 = 0x6000_0012;
const DT_ANDROID_RELR: u64 = 0x6fff_e000;
const DT_ANDROID_RELRSZ: u64 = 0x6fff_e001;
const DT_ANDROID_RELRENT: u64 = 0x6fff_e003;
const SHT_RELR: u32 = 19;
const SHT_ANDROID_RELR: u32 = 0x6fff_ff00;
const SHF_ALLOC: u64 = 2;
const R_AARCH64_RELATIVE: u64 = 1027;
const RELA_SIZE: usize = 24;
const RELR_SIZE: usize = 8;
const APS2_MAGIC: &[u8; 4] = b"APS2";
const RELOCATION_GROUPED_BY_INFO_FLAG: u64 = 1;
const RELOCATION_GROUPED_BY_OFFSET_DELTA_FLAG: u64 = 2;
const RELOCATION_GROUPED_BY_ADDEND_FLAG: u64 = 4;
const RELOCATION_GROUP_HAS_ADDEND_FLAG: u64 = 8;
const RELOCATION_GROUP_KNOWN_FLAGS: u64 = RELOCATION_GROUPED_BY_INFO_FLAG
    | RELOCATION_GROUPED_BY_OFFSET_DELTA_FLAG
    | RELOCATION_GROUPED_BY_ADDEND_FLAG
    | RELOCATION_GROUP_HAS_ADDEND_FLAG;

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
        if tags.contains_key(&DT_REL) {
            return Err("The IL2CPP library uses REL relocations, which are not supported".into());
        }
        let mut relocated = HashMap::new();
        let max_relocs = (data.len() as u64).max(4096);
        let record = |relocated: &mut HashMap<u64, Option<u64>>, slot: u64, value: Option<u64>| {
            relocated
                .entry(slot)
                .and_modify(|existing| *existing = None)
                .or_insert(value);
        };
        match (tags.get(&DT_RELA), tags.get(&DT_RELASZ)) {
            (Some(&address), Some(&size)) => {
                if tags.get(&DT_RELAENT) != Some(&(RELA_SIZE as u64)) {
                    return Err("The IL2CPP library has an unexpected relocation entry size".into());
                }
                if size > 0 {
                    let table = image.bytes(address, size).ok_or(
                        "The IL2CPP library's relocation table is outside its loaded data",
                    )?;
                    let (rows, tail) = table.as_chunks::<RELA_SIZE>();
                    if !tail.is_empty() {
                        return Err(
                            "The IL2CPP library's relocation table has a truncated entry".into(),
                        );
                    }
                    relocated.reserve(rows.len());
                    for row in rows {
                        let slot = u64::from_le_bytes(row[0..8].try_into().expect("offset"));
                        let info = u64::from_le_bytes(row[8..16].try_into().expect("info"));
                        let addend = u64::from_le_bytes(row[16..24].try_into().expect("addend"));
                        record(
                            &mut relocated,
                            slot,
                            (info == R_AARCH64_RELATIVE).then_some(addend),
                        );
                    }
                }
            }
            (None, None) => {}
            _ => {
                return Err("The IL2CPP library has incomplete RELA relocation tags".into());
            }
        }
        match (tags.get(&DT_ANDROID_RELA), tags.get(&DT_ANDROID_RELASZ)) {
            (Some(&address), Some(&size)) => {
                let table = image.bytes(address, size).ok_or(
                    "The IL2CPP library's Android packed RELA table is outside its loaded data",
                )?;
                for_each_android_packed_reloc(table, true, max_relocs, |slot, info, addend| {
                    record(
                        &mut relocated,
                        slot,
                        (info == R_AARCH64_RELATIVE).then_some(addend as u64),
                    );
                    Some(())
                })
                .ok_or("The IL2CPP library has a malformed Android packed RELA table")?;
            }
            (None, None) => {}
            _ => {
                return Err("The IL2CPP library has incomplete Android packed RELA tags".into());
            }
        }
        match (tags.get(&DT_ANDROID_REL), tags.get(&DT_ANDROID_RELSZ)) {
            (Some(&address), Some(&size)) => {
                let table = image.bytes(address, size).ok_or(
                    "The IL2CPP library's Android packed REL table is outside its loaded data",
                )?;
                for_each_android_packed_reloc(table, false, max_relocs, |slot, info, _addend| {
                    let value = if info == R_AARCH64_RELATIVE {
                        image.u64_at(slot)
                    } else {
                        None
                    };
                    record(&mut relocated, slot, value);
                    Some(())
                })
                .ok_or("The IL2CPP library has a malformed Android packed REL table")?;
            }
            (None, None) => {}
            _ => {
                return Err("The IL2CPP library has incomplete Android packed REL tags".into());
            }
        }
        let has_std_relr = tags.contains_key(&DT_RELR)
            || tags.contains_key(&DT_RELRSZ)
            || tags.contains_key(&DT_RELRENT);
        let has_android_relr = tags.contains_key(&DT_ANDROID_RELR)
            || tags.contains_key(&DT_ANDROID_RELRSZ)
            || tags.contains_key(&DT_ANDROID_RELRENT);
        if has_std_relr && has_android_relr {
            return Err("The IL2CPP library has conflicting RELR dynamic tags".into());
        }
        let relr_tags = if has_std_relr {
            Some((DT_RELR, DT_RELRSZ, DT_RELRENT))
        } else if has_android_relr {
            Some((DT_ANDROID_RELR, DT_ANDROID_RELRSZ, DT_ANDROID_RELRENT))
        } else {
            None
        };
        if let Some((addr_tag, size_tag, ent_tag)) = relr_tags {
            let (Some(&address), Some(&size)) = (tags.get(&addr_tag), tags.get(&size_tag)) else {
                return Err("The IL2CPP library has incomplete RELR relocation tags".into());
            };
            if tags.get(&ent_tag) != Some(&(RELR_SIZE as u64)) {
                return Err("The IL2CPP library has an unexpected RELR entry size".into());
            }
            if size > 0 {
                let table = image.bytes(address, size).ok_or(
                    "The IL2CPP library's RELR relocation table is outside its loaded data",
                )?;
                for_each_relr_slot(table, |slot| {
                    record(&mut relocated, slot, image.u64_at(slot));
                    Some(())
                })
                .ok_or("The IL2CPP library has a malformed RELR relocation table")?;
            }
        } else if let (Some(shoff), Some(shentsize), Some(shnum)) =
            (u64_at(0x28), u16_at(0x3a), u16_at(0x3c))
            && shoff != 0
            && shnum > 0
            && usize::from(shentsize) >= 64
            && let Ok(sh_table) = usize::try_from(shoff)
        {
            let sh_entry = usize::from(shentsize);
            for index in 0..usize::from(shnum) {
                let Some(at) = index
                    .checked_mul(sh_entry)
                    .and_then(|delta| sh_table.checked_add(delta))
                else {
                    break;
                };
                let (Some(sh_type), Some(sh_flags), Some(sh_addr), Some(sh_size), Some(sh_entsize)) = (
                    u32_at(at + 4),
                    u64_at(at + 8),
                    u64_at(at + 16),
                    u64_at(at + 32),
                    u64_at(at + 56),
                ) else {
                    break;
                };
                if !matches!(sh_type, SHT_RELR | SHT_ANDROID_RELR) || sh_flags & SHF_ALLOC == 0 {
                    continue;
                }
                if sh_entsize != RELR_SIZE as u64 {
                    return Err("The IL2CPP library has an unexpected SHT_RELR entry size".into());
                }
                if sh_size > 0 {
                    let table = image.bytes(sh_addr, sh_size).ok_or(
                        "The IL2CPP library's SHT_RELR section is outside its loaded data",
                    )?;
                    for_each_relr_slot(table, |slot| {
                        record(&mut relocated, slot, image.u64_at(slot));
                        Some(())
                    })
                    .ok_or("The IL2CPP library has a malformed SHT_RELR section")?;
                }
            }
        }
        image.relocated = relocated;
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

fn decode_sleb128(bytes: &[u8], pos: &mut usize) -> Option<i64> {
    let mut result = 0u64;
    let mut shift = 0u32;
    for _ in 0..10 {
        let byte = *bytes.get(*pos)?;
        *pos += 1;
        if shift == 63 {
            if byte != 0x00 && byte != 0x7f {
                return None;
            }
            result |= u64::from(byte & 1) << 63;
            return Some(result as i64);
        }
        result |= u64::from(byte & 0x7f) << shift;
        shift += 7;
        if byte & 0x80 == 0 {
            if byte & 0x40 != 0 {
                result |= !0u64 << shift;
            }
            return Some(result as i64);
        }
    }
    None
}

/// Decodes Android's `APS2` packed relocation format (`DT_ANDROID_RELA` / `DT_ANDROID_REL`).
fn for_each_android_packed_reloc(
    table: &[u8],
    is_rela: bool,
    max_relocs: u64,
    mut visit: impl FnMut(u64, u64, i64) -> Option<()>,
) -> Option<()> {
    if table.get(..4) != Some(&APS2_MAGIC[..]) {
        return None;
    }
    let mut pos = 4;
    let total = u64::try_from(decode_sleb128(table, &mut pos)?).ok()?;
    if total > max_relocs {
        return None;
    }
    let mut offset = u64::try_from(decode_sleb128(table, &mut pos)?).ok()?;
    let mut remaining = total;
    let mut r_info = 0u64;
    let mut addend = 0i64;

    while remaining > 0 {
        let group_size = u64::try_from(decode_sleb128(table, &mut pos)?).ok()?;
        if group_size == 0 || group_size > remaining {
            return None;
        }
        let group_flags = u64::try_from(decode_sleb128(table, &mut pos)?).ok()?;
        if group_flags & !RELOCATION_GROUP_KNOWN_FLAGS != 0 {
            return None;
        }
        let grouped_by_info = group_flags & RELOCATION_GROUPED_BY_INFO_FLAG != 0;
        let grouped_by_offset_delta = group_flags & RELOCATION_GROUPED_BY_OFFSET_DELTA_FLAG != 0;
        let grouped_by_addend = group_flags & RELOCATION_GROUPED_BY_ADDEND_FLAG != 0;
        let group_has_addend = group_flags & RELOCATION_GROUP_HAS_ADDEND_FLAG != 0;

        if !is_rela && group_has_addend {
            return None;
        }

        let group_offset_delta = if grouped_by_offset_delta {
            decode_sleb128(table, &mut pos)?
        } else {
            0
        };
        if grouped_by_info {
            r_info = decode_sleb128(table, &mut pos)? as u64;
        }
        if group_has_addend && grouped_by_addend {
            addend = addend.checked_add(decode_sleb128(table, &mut pos)?)?;
        } else if !group_has_addend {
            addend = 0;
        }

        for _ in 0..group_size {
            let offset_delta = if grouped_by_offset_delta {
                group_offset_delta
            } else {
                decode_sleb128(table, &mut pos)?
            };
            offset = offset.checked_add_signed(offset_delta)?;
            if !grouped_by_info {
                r_info = decode_sleb128(table, &mut pos)? as u64;
            }
            if group_has_addend && !grouped_by_addend {
                addend = addend.checked_add(decode_sleb128(table, &mut pos)?)?;
            }
            visit(offset, r_info, addend)?;
        }
        remaining -= group_size;
    }
    Some(())
}

/// Decodes ELF `RELR` relative relocation entries (`DT_RELR` / `DT_ANDROID_RELR` / `SHT_RELR`).
fn for_each_relr_slot(table: &[u8], mut visit: impl FnMut(u64) -> Option<()>) -> Option<()> {
    let (entries, tail) = table.as_chunks::<RELR_SIZE>();
    if !tail.is_empty() {
        return None;
    }
    let mut base: Option<u64> = None;
    for chunk in entries {
        let entry = u64::from_le_bytes(*chunk);
        if entry & 1 == 0 {
            visit(entry)?;
            base = Some(entry.checked_add(8)?);
        } else {
            let start = base?;
            let mut bitmap = entry >> 1;
            while bitmap != 0 {
                let bit = u64::from(bitmap.trailing_zeros());
                let slot = start.checked_add(bit * 8)?;
                visit(slot)?;
                bitmap &= bitmap - 1;
            }
            base = Some(start.checked_add(63 * 8)?);
        }
    }
    Some(())
}

#[cfg(test)]
mod tests {
    use super::*;

    const BASE: u64 = 0x1000;

    fn put(bytes: &mut [u8], at: usize, value: &[u8]) {
        bytes[at..at + value.len()].copy_from_slice(value);
    }

    fn encode_sleb128(mut value: i64, out: &mut Vec<u8>) {
        loop {
            let byte = (value & 0x7f) as u8;
            value >>= 7;
            let done = (value == 0 && (byte & 0x40) == 0) || (value == -1 && (byte & 0x40) != 0);
            if done {
                out.push(byte);
                break;
            }
            out.push(byte | 0x80);
        }
    }

    fn library_with_tags(
        size: usize,
        tags: &[(u64, u64)],
        payload_at: usize,
        payload: &[u8],
    ) -> Vec<u8> {
        let mut bytes = vec![0u8; size];
        put(&mut bytes, 0, &[0x7f, b'E', b'L', b'F', 2, 1, 1]);
        put(&mut bytes, 16, &ET_DYN.to_le_bytes());
        put(&mut bytes, 18, &EM_AARCH64.to_le_bytes());
        put(&mut bytes, 0x20, &0x40u64.to_le_bytes());
        put(&mut bytes, 0x36, &56u16.to_le_bytes());
        put(&mut bytes, 0x38, &2u16.to_le_bytes());
        let dyn_size = ((tags.len() + 1) * 16) as u64;
        for (index, (kind, flags, offset, seg_size)) in [
            (PT_LOAD, PF_W | 4, 0u64, size as u64),
            (PT_DYNAMIC, 4, 0x100, dyn_size),
        ]
        .into_iter()
        .enumerate()
        {
            let at = 0x40 + index * 56;
            put(&mut bytes, at, &kind.to_le_bytes());
            put(&mut bytes, at + 4, &flags.to_le_bytes());
            put(&mut bytes, at + 8, &offset.to_le_bytes());
            put(&mut bytes, at + 16, &(BASE + offset).to_le_bytes());
            put(&mut bytes, at + 32, &seg_size.to_le_bytes());
            put(&mut bytes, at + 40, &seg_size.to_le_bytes());
        }
        for (index, &(tag, value)) in tags.iter().chain(&[(DT_NULL, 0)]).enumerate() {
            put(&mut bytes, 0x100 + index * 16, &tag.to_le_bytes());
            put(&mut bytes, 0x108 + index * 16, &value.to_le_bytes());
        }
        put(&mut bytes, payload_at, payload);
        bytes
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
        // Plain DT_REL and incomplete DT_ANDROID_RELA (without DT_ANDROID_RELASZ) are refused.
        assert!(Image::parse(&library(EM_AARCH64, Some(DT_REL))).is_err());
        assert!(Image::parse(&library(EM_AARCH64, Some(DT_ANDROID_RELA))).is_err());
        assert!(Image::parse(&library(EM_AARCH64, None)[..0x60]).is_err());

        // Malformed / truncated APS2 streams are refused.
        for bad in [&b"APS1\x00\x00"[..], b"APS2", b"APS2\x02\x00\x02\x01"] {
            let elf = library_with_tags(
                0x400,
                &[
                    (DT_ANDROID_RELA, BASE + 0x200),
                    (DT_ANDROID_RELASZ, bad.len() as u64),
                ],
                0x200,
                bad,
            );
            assert!(Image::parse(&elf).is_err());
        }

        // Valid DT_ANDROID_RELA (APS2) and DT_RELR are accepted.
        let mut aps2 = Vec::from(&APS2_MAGIC[..]);
        encode_sleb128(1, &mut aps2);
        encode_sleb128((BASE + 0x280) as i64, &mut aps2);
        encode_sleb128(1, &mut aps2);
        encode_sleb128(
            (RELOCATION_GROUPED_BY_INFO_FLAG
                | RELOCATION_GROUPED_BY_OFFSET_DELTA_FLAG
                | RELOCATION_GROUPED_BY_ADDEND_FLAG
                | RELOCATION_GROUP_HAS_ADDEND_FLAG) as i64,
            &mut aps2,
        );
        encode_sleb128(8, &mut aps2);
        encode_sleb128(R_AARCH64_RELATIVE as i64, &mut aps2);
        encode_sleb128((BASE + 0x300) as i64, &mut aps2);

        let elf_aps2 = library_with_tags(
            0x400,
            &[
                (DT_ANDROID_RELA, BASE + 0x200),
                (DT_ANDROID_RELASZ, aps2.len() as u64),
            ],
            0x200,
            &aps2,
        );
        let img = Image::parse(&elf_aps2).expect("valid APS2");
        assert_eq!(img.pointer(BASE + 0x288), Some(BASE + 0x300));

        let mut elf_relr = library_with_tags(
            0x400,
            &[
                (DT_RELR, BASE + 0x200),
                (DT_RELRSZ, 8),
                (DT_RELRENT, RELR_SIZE as u64),
            ],
            0x200,
            &(BASE + 0x288).to_le_bytes(),
        );
        put(&mut elf_relr, 0x288, &(BASE + 0x320).to_le_bytes());
        let img = Image::parse(&elf_relr).expect("valid DT_RELR");
        assert_eq!(img.pointer(BASE + 0x288), Some(BASE + 0x320));
    }

    #[test]
    fn android_packed_rela_handles_groups_negative_deltas_and_symbol_relocs() {
        const R_AARCH64_ABS64: u64 = 257 | (1 << 32);

        let mut aps2 = Vec::from(&APS2_MAGIC[..]);
        encode_sleb128(7, &mut aps2); // num_relocs
        encode_sleb128((BASE + 0x2f8) as i64, &mut aps2); // initial offset

        // Group 1 (2 entries): grouped by info + offset_delta + addend
        encode_sleb128(2, &mut aps2);
        encode_sleb128(
            (RELOCATION_GROUPED_BY_INFO_FLAG
                | RELOCATION_GROUPED_BY_OFFSET_DELTA_FLAG
                | RELOCATION_GROUPED_BY_ADDEND_FLAG
                | RELOCATION_GROUP_HAS_ADDEND_FLAG) as i64,
            &mut aps2,
        );
        encode_sleb128(8, &mut aps2);
        encode_sleb128(R_AARCH64_RELATIVE as i64, &mut aps2);
        encode_sleb128((BASE + 0x480) as i64, &mut aps2);

        // Group 2 (2 entries): ungrouped offset (with negative delta) + ungrouped addend (with negative delta)
        encode_sleb128(2, &mut aps2);
        encode_sleb128(
            (RELOCATION_GROUPED_BY_INFO_FLAG | RELOCATION_GROUP_HAS_ADDEND_FLAG) as i64,
            &mut aps2,
        );
        encode_sleb128(R_AARCH64_RELATIVE as i64, &mut aps2);
        encode_sleb128(0x20, &mut aps2); // BASE + 0x328
        encode_sleb128(0x10, &mut aps2); // addend = BASE + 0x490
        encode_sleb128(-0x10, &mut aps2); // BASE + 0x318
        encode_sleb128(-0x20, &mut aps2); // addend = BASE + 0x470

        // Group 3 (2 entries): no has_addend (resets addend to 0), mixed ABS64 + RELATIVE
        encode_sleb128(2, &mut aps2);
        encode_sleb128(0, &mut aps2);
        encode_sleb128(0x18, &mut aps2); // BASE + 0x330
        encode_sleb128(R_AARCH64_ABS64 as i64, &mut aps2);
        encode_sleb128(0x08, &mut aps2); // BASE + 0x338
        encode_sleb128(R_AARCH64_RELATIVE as i64, &mut aps2);

        // Group 4 (1 entry): has_addend again -> restarts from 0
        encode_sleb128(1, &mut aps2);
        encode_sleb128(
            (RELOCATION_GROUPED_BY_INFO_FLAG | RELOCATION_GROUP_HAS_ADDEND_FLAG) as i64,
            &mut aps2,
        );
        encode_sleb128(R_AARCH64_RELATIVE as i64, &mut aps2);
        encode_sleb128(0x08, &mut aps2); // BASE + 0x340
        encode_sleb128((BASE + 0x4a0) as i64, &mut aps2);

        let elf = library_with_tags(
            0x600,
            &[
                (DT_ANDROID_RELA, BASE + 0x200),
                (DT_ANDROID_RELASZ, aps2.len() as u64),
            ],
            0x200,
            &aps2,
        );
        let image = Image::parse(&elf).expect("valid APS2");
        assert_eq!(image.pointer(BASE + 0x300), Some(BASE + 0x480));
        assert_eq!(image.pointer(BASE + 0x308), Some(BASE + 0x480));
        assert_eq!(image.pointer(BASE + 0x328), Some(BASE + 0x490));
        assert_eq!(image.pointer(BASE + 0x318), Some(BASE + 0x470));
        assert_eq!(image.pointer(BASE + 0x330), None); // R_AARCH64_ABS64
        assert_eq!(image.pointer(BASE + 0x338), Some(0)); // addend reset to 0
        assert_eq!(image.pointer(BASE + 0x340), Some(BASE + 0x4a0));
    }

    #[test]
    fn relr_standard_and_android_tags_decode_chained_bitmaps_and_detect_collisions() {
        let relr_entries = [
            BASE + 0x300,
            1 | (1u64 << 1) | (1u64 << 3) | (1u64 << 63),
            1 | (1u64 << 1),
        ];
        let mut relr_bytes = Vec::new();
        for entry in relr_entries {
            relr_bytes.extend_from_slice(&entry.to_le_bytes());
        }

        let expected = [
            (0x300usize, BASE + 0x700),
            (0x308, BASE + 0x708),
            (0x318, BASE + 0x710),
            (0x4f8, BASE + 0x718),
            (0x500, BASE + 0x720),
        ];

        for (addr_tag, size_tag, ent_tag) in [
            (DT_RELR, DT_RELRSZ, DT_RELRENT),
            (DT_ANDROID_RELR, DT_ANDROID_RELRSZ, DT_ANDROID_RELRENT),
        ] {
            let mut elf = library_with_tags(
                0x800,
                &[
                    (addr_tag, BASE + 0x200),
                    (size_tag, relr_bytes.len() as u64),
                    (ent_tag, RELR_SIZE as u64),
                ],
                0x200,
                &relr_bytes,
            );
            for &(off, val) in &expected {
                put(&mut elf, off, &val.to_le_bytes());
            }
            let image = Image::parse(&elf).expect("valid RELR");
            for &(off, val) in &expected {
                assert_eq!(image.pointer(BASE + off as u64), Some(val));
            }
        }

        // Duplicate relocation on the same slot (RELR + DT_RELA) yields None.
        let mut combined = library_with_tags(
            0x800,
            &[
                (DT_RELR, BASE + 0x200),
                (DT_RELRSZ, 8),
                (DT_RELRENT, RELR_SIZE as u64),
                (DT_RELA, BASE + 0x220),
                (DT_RELASZ, RELA_SIZE as u64),
                (DT_RELAENT, RELA_SIZE as u64),
            ],
            0x200,
            &(BASE + 0x300).to_le_bytes(),
        );
        put(&mut combined, 0x220, &(BASE + 0x300).to_le_bytes());
        put(&mut combined, 0x228, &R_AARCH64_RELATIVE.to_le_bytes());
        put(&mut combined, 0x230, &(BASE + 0x700).to_le_bytes());
        put(&mut combined, 0x300, &(BASE + 0x700).to_le_bytes());
        let image = Image::parse(&combined).expect("valid combined RELR + RELA");
        assert_eq!(image.pointer(BASE + 0x300), None);
    }
}
