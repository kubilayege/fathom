//! Loaded-address view of an AArch64 `libil2cpp.so`: bytes by virtual address and
//! the pointers the dynamic loader would write, without applying a load bias.

use fathom_cil::det::HashMap;

use crate::Result;

const ET_DYN: u16 = 3;
const EM_AARCH64: u16 = 183;
const PT_LOAD: u32 = 1;
const PT_DYNAMIC: u32 = 2;
const PT_GNU_EH_FRAME: u32 = 0x6474_e550;
const PT_GNU_RELRO: u32 = 0x6474_e552;
const PF_X: u32 = 1;
const PF_W: u32 = 2;
const DT_NULL: u64 = 0;
const DT_NEEDED: u64 = 1;
const DT_STRTAB: u64 = 5;
const DT_RELA: u64 = 7;
const DT_RELASZ: u64 = 8;
const DT_RELAENT: u64 = 9;
const DT_STRSZ: u64 = 10;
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

/// One call-site entry from an ELF function's `.gcc_except_table` LSDA whose
/// landing pad is non-zero.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EhSite {
    pub start: u64,
    pub end: u64,
    pub landing_pad: u64,
    pub action: u64,
    /// Whether the site's action chain has a catch-all clause (a null
    /// type info: `catch (...)`, or clang's terminate landing pad).
    pub catch_all: bool,
}

/// Exception-handling metadata recovered from `PT_GNU_EH_FRAME` for a function.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EhInfo {
    pub pc_begin: u64,
    pub pc_end: u64,
    pub sites: Vec<EhSite>,
    /// Call-site ranges with no landing pad: calls there may throw, and
    /// nothing in the function catches it. (A call in no range does not
    /// throw.)
    pub unwind_only: Vec<(u64, u64)>,
}

pub struct Image<'a> {
    data: &'a [u8],
    segments: Vec<Segment>,
    /// Address range of `.eh_frame_hdr` (`PT_GNU_EH_FRAME`).
    eh_frame_hdr: Option<(u64, u64)>,
    /// Address range marked read-only after relocation (`PT_GNU_RELRO`).
    relro: Option<(u64, u64)>,
    /// A slot the loader rewrites: `Some` is a local pointer, `None` depends on a symbol.
    relocated: HashMap<u64, Option<u64>>,
    has_pairip: bool,
}

impl<'a> Image<'a> {
    /// The library's bytes.
    pub fn data(&self) -> &'a [u8] {
        self.data
    }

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
        let mut eh_frame_hdr = None;
        let mut relro = None;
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
                PT_GNU_EH_FRAME => eh_frame_hdr = Some((address, file_size)),
                PT_GNU_RELRO => relro = Some((address, file_size)),
                _ => {}
            }
        }
        let mut image = Self {
            data,
            segments,
            eh_frame_hdr,
            relro,
            relocated: HashMap::default(),
            has_pairip: false,
        };
        let mut tags: HashMap<u64, u64> = HashMap::default();
        let mut needed = Vec::new();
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
                if tag == DT_NEEDED {
                    needed.push(value);
                } else {
                    tags.entry(tag).or_insert(value);
                }
            }
        }
        if let (Some(&address), Some(&size)) = (tags.get(&DT_STRTAB), tags.get(&DT_STRSZ))
            && let Some(strings) = image.bytes(address, size)
        {
            image.has_pairip = needed.into_iter().any(|offset| {
                usize::try_from(offset)
                    .ok()
                    .and_then(|offset| strings.get(offset..))
                    .is_some_and(|name| name.starts_with(b"libpairipcore.so\0"))
            });
        }
        if tags.contains_key(&DT_REL) {
            return Err("The IL2CPP library uses REL relocations, which are not supported".into());
        }
        let mut relocated = HashMap::default();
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
    pub fn segments(&self) -> Vec<(u64, u64, u64)> {
        self.segments
            .iter()
            .map(|segment| (segment.address, segment.offset, segment.file_size))
            .collect()
    }

    /// Whether `address` has a dynamic relocation entry.
    pub fn is_relocated(&self, address: u64) -> bool {
        self.relocated.contains_key(&address)
    }

    /// Whether a metadata usage read matches the on-disk shape of a PairIP-encrypted slot.
    pub(crate) fn is_pairip_encrypted_usage(&self, address: u64) -> bool {
        self.has_pairip
            && address.is_multiple_of(8)
            && !self.is_relocated(address)
            && self
                .segments
                .iter()
                .any(|s| s.writable && address >= s.address && address - s.address < s.file_size)
            && !self.is_readonly(address, 8)
            && self.u64_at(address).is_some_and(|raw| raw >> 32 != 0)
    }

    /// Whether `[address, address + size)` is backed by the file and immutable
    /// at runtime (non-writable `PT_LOAD` or `PT_GNU_RELRO`).
    pub fn is_readonly(&self, address: u64, size: u64) -> bool {
        let Some(end) = address.checked_add(size) else {
            return false;
        };
        let in_relro = self.relro.is_some_and(|(start, len)| {
            start
                .checked_add(len)
                .is_some_and(|rend| address >= start && end <= rend)
        });
        self.segments.iter().any(|s| {
            let seg_end = s.address.saturating_add(s.file_size);
            address >= s.address && end <= seg_end && (!s.writable || in_relro)
        })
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

    /// Imported symbols reached through AArch64 PLT stubs: (name, plt_address).
    pub fn plt_symbols(&self) -> Vec<(&'a str, u64)> {
        let data = self.data;
        let u16_at = |at: usize| Some(u16::from_le_bytes(data.get(at..at + 2)?.try_into().ok()?));
        let u32_at = |at: usize| Some(u32::from_le_bytes(data.get(at..at + 4)?.try_into().ok()?));
        let u64_at = |at: usize| Some(u64::from_le_bytes(data.get(at..at + 8)?.try_into().ok()?));
        let section = |index: usize| -> Option<(u32, u32, u64, u64, usize, usize, u32)> {
            let table = u64_at(0x28)? as usize;
            let size = usize::from(u16_at(0x3a)?);
            let at = table.checked_add(index.checked_mul(size)?)?;
            Some((
                u32_at(at)?,
                u32_at(at + 4)?,
                u64_at(at + 8)?,
                u64_at(at + 16)?,
                u64_at(at + 24)? as usize,
                u64_at(at + 32)? as usize,
                u32_at(at + 40)?,
            ))
        };
        let read_cstr = |table: usize, table_size: usize, off: usize| -> Option<&'a str> {
            if off >= table_size {
                return None;
            }
            let bytes = data.get(table + off..table + table_size)?;
            let end = bytes.iter().position(|&b| b == 0).unwrap_or(bytes.len());
            std::str::from_utf8(&bytes[..end]).ok()
        };
        let count = u16_at(0x3c).map_or(0, usize::from);
        let shstrndx = u16_at(0x3e).map(usize::from);
        let shstr = shstrndx
            .and_then(section)
            .map(|(_, _, _, _, off, sz, _)| (off, sz));

        // Build GOT slot -> symbol name from SHT_RELA R_AARCH64_JUMP_SLOT entries.
        let mut jump_slots: HashMap<u64, &'a str> = HashMap::default();
        for index in 0..count {
            let Some((_, kind, _, _, offset, size, link)) = section(index) else {
                continue;
            };
            // SHT_RELA
            if kind != 4 {
                continue;
            }
            let Some((_, sym_kind, _, _, sym_off, sym_size, str_link)) = section(link as usize)
            else {
                continue;
            };
            // SHT_DYNSYM
            if sym_kind != 11 {
                continue;
            }
            let Some((_, _, _, _, str_off, str_size, _)) = section(str_link as usize) else {
                continue;
            };
            for entry in (offset..offset + size).step_by(24) {
                let (Some(r_offset), Some(r_info)) = (u64_at(entry), u64_at(entry + 8)) else {
                    continue;
                };
                // R_AARCH64_JUMP_SLOT
                if (r_info & 0xffff_ffff) != 1026 {
                    continue;
                }
                let sym_idx = (r_info >> 32) as usize;
                let Some(sym_at) = sym_off.checked_add(sym_idx.saturating_mul(24)) else {
                    continue;
                };
                if sym_at + 24 > sym_off + sym_size {
                    continue;
                }
                if let Some(name_off) = u32_at(sym_at)
                    && let Some(name) = read_cstr(str_off, str_size, name_off as usize)
                {
                    jump_slots.insert(r_offset, name);
                }
            }
        }
        if jump_slots.is_empty() {
            return Vec::new();
        }

        let mut out = Vec::new();
        for index in 0..count {
            let Some((name_off, kind, flags, addr, _, size, _)) = section(index) else {
                continue;
            };
            // SHT_PROGBITS | SHF_EXECINSTR
            if kind != 1 || flags & 4 == 0 || size < 16 {
                continue;
            }
            let is_plt = match shstr {
                Some((so, ss)) => read_cstr(so, ss, name_off as usize) == Some(".plt"),
                None => size <= 256 * 1024,
            };
            if !is_plt {
                continue;
            }
            let mut delta = 0u64;
            while delta + 16 <= size as u64 {
                let at = addr + delta;
                if let (Some(w0), Some(w1), Some(w2), Some(w3)) = (
                    self.u32_at(at),
                    self.u32_at(at + 4),
                    self.u32_at(at + 8),
                    self.u32_at(at + 12),
                ) && w0 & 0x9f00_001f == 0x9000_0010
                    && w1 & 0xffc0_03ff == 0xf940_0211
                    && w2 & 0xffc0_03ff == 0x9100_0210
                    && w3 == 0xd61f_0220
                {
                    let imm = (((w0 >> 5) & 0x7_ffff) << 2) | ((w0 >> 29) & 3);
                    let imm = ((imm << 11) as i32 >> 11) as i64;
                    let page = (at & !0xfff).wrapping_add((imm << 12) as u64);
                    let got = page.wrapping_add(u64::from((w1 >> 10) & 0xfff) * 8);
                    if let Some(&sym) = jump_slots.get(&got) {
                        let entry = if delta >= 4 && self.u32_at(at - 4) == Some(0xd503_245f) {
                            at - 4
                        } else {
                            at
                        };
                        out.push((sym, entry));
                        delta += 16;
                        continue;
                    }
                }
                delta += 4;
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

    /// Reads an unsigned LEB128 integer at virtual address `va`, returning
    /// `(value, next_va)`.
    fn read_uleb(&self, mut va: u64) -> Option<(u64, u64)> {
        let mut res = 0u64;
        let mut shift = 0u32;
        for _ in 0..10 {
            let b = self.bytes(va, 1)?[0];
            va += 1;
            res |= u64::from(b & 0x7f).checked_shl(shift)?;
            if b & 0x80 == 0 {
                return Some((res, va));
            }
            shift += 7;
        }
        None
    }

    /// Reads a signed LEB128 integer at virtual address `va`, returning
    /// `(value, next_va)`.
    fn read_sleb(&self, mut va: u64) -> Option<(i64, u64)> {
        let mut res = 0i64;
        let mut shift = 0u32;
        for _ in 0..10 {
            let b = self.bytes(va, 1)?[0];
            va += 1;
            res |= i64::from(b & 0x7f).wrapping_shl(shift);
            shift += 7;
            if b & 0x80 == 0 {
                if shift < 64 && (b & 0x40) != 0 {
                    res |= !0i64 << shift;
                }
                return Some((res, va));
            }
        }
        None
    }

    /// Decodes a DWARF `.eh_frame` / LSDA encoded pointer at `va`.
    fn read_eh_ptr(&self, va: u64, enc: u8, datarel_base: u64) -> Option<(Option<u64>, u64)> {
        if enc == 0xff {
            return Some((None, va));
        }
        let (signed, raw_u, raw_s, next) = match enc & 0x0f {
            0x00 | 0x04 => (false, self.u64_at(va)?, 0i64, va + 8),
            0x01 => {
                let (v, n) = self.read_uleb(va)?;
                (false, v, 0, n)
            }
            0x02 => (
                false,
                u64::from(u16::from_le_bytes(self.bytes(va, 2)?.try_into().ok()?)),
                0,
                va + 2,
            ),
            0x03 => (false, u64::from(self.u32_at(va)?), 0, va + 4),
            0x09 => {
                let (v, n) = self.read_sleb(va)?;
                (true, 0, v, n)
            }
            0x0a => (
                true,
                0,
                i64::from(i16::from_le_bytes(self.bytes(va, 2)?.try_into().ok()?)),
                va + 2,
            ),
            0x0b => (true, 0, i64::from(self.u32_at(va)? as i32), va + 4),
            0x0c => (true, 0, self.u64_at(va)? as i64, va + 8),
            _ => return None,
        };
        let is_zero = if signed { raw_s == 0 } else { raw_u == 0 };
        let rel = enc & 0x70;
        if is_zero && rel != 0 {
            return Some((Some(0), next));
        }
        let mut res = match rel {
            0x00 => {
                if signed {
                    raw_s as u64
                } else {
                    raw_u
                }
            }
            0x10 => {
                if signed {
                    va.wrapping_add_signed(raw_s)
                } else {
                    va.wrapping_add(raw_u)
                }
            }
            0x30 => {
                if signed {
                    datarel_base.wrapping_add_signed(raw_s)
                } else {
                    datarel_base.wrapping_add(raw_u)
                }
            }
            _ => return None,
        };
        if enc & 0x80 != 0 {
            res = self.pointer(res).or_else(|| self.u64_at(res))?;
        }
        Some((Some(res), next))
    }

    /// The start of every function `.eh_frame_hdr`'s search table lists.
    pub fn eh_function_starts(&self) -> Vec<u64> {
        let list = || -> Option<Vec<u64>> {
            let (eh_va, _) = self.eh_frame_hdr?;
            let hdr = self.bytes(eh_va, 4)?;
            if hdr[0] != 1 || hdr[3] != 0x3b {
                return None;
            }
            let (_, pos) = self.read_eh_ptr(eh_va + 4, hdr[1], eh_va)?;
            let (Some(count), table) = self.read_eh_ptr(pos, hdr[2], eh_va)? else {
                return None;
            };
            (0..count)
                .map(|k| {
                    let pc_rel = self.u32_at(table + k * 8)? as i32;
                    Some(eh_va.wrapping_add_signed(i64::from(pc_rel)))
                })
                .collect()
        };
        list().unwrap_or_default()
    }

    /// Parses the `.eh_frame_hdr` / `.eh_frame` FDE and `.gcc_except_table`
    /// LSDA for the function containing `address`.
    pub fn eh_info(&self, address: u64) -> Option<EhInfo> {
        let (eh_va, _eh_sz) = self.eh_frame_hdr?;
        let hdr = self.bytes(eh_va, 4)?;
        if hdr[0] != 1 {
            return None;
        }
        let eh_ptr_enc = hdr[1];
        let cnt_enc = hdr[2];
        let tbl_enc = hdr[3];
        let (_, pos) = self.read_eh_ptr(eh_va + 4, eh_ptr_enc, eh_va)?;
        let (Some(fde_cnt), tbl_va) = self.read_eh_ptr(pos, cnt_enc, eh_va)? else {
            return None;
        };
        // Standard 8-byte `(sdata4 pc_rel, sdata4 fde_rel)` datarel binary-search table.
        if tbl_enc != 0x3b || fde_cnt == 0 {
            return None;
        }
        let mut lo = 0u64;
        let mut hi = fde_cnt;
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let pc_rel = self.u32_at(tbl_va + mid * 8)? as i32;
            let fn_va = eh_va.wrapping_add_signed(i64::from(pc_rel));
            if fn_va <= address {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        if lo == 0 {
            return None;
        }
        let idx = lo - 1;
        let fde_rel = self.u32_at(tbl_va + idx * 8 + 4)? as i32;
        let fde_va = eh_va.wrapping_add_signed(i64::from(fde_rel));
        let fde_len = self.u32_at(fde_va)?;
        if fde_len == 0 || fde_len == u32::MAX {
            return None;
        }
        let cie_delta = self.u32_at(fde_va + 4)?;
        if cie_delta == 0 {
            return None;
        }
        let cie_va = (fde_va + 4).checked_sub(u64::from(cie_delta))?;
        if self.u32_at(cie_va + 4)? != 0 {
            return None;
        }
        // CIE: length(4), cie_id(4), version(1), augmentation(NUL-terminated).
        let cie_version = self.bytes(cie_va + 8, 1)?[0];
        let mut p = cie_va + 9;
        let mut aug = Vec::new();
        for _ in 0..16 {
            let b = self.bytes(p, 1)?[0];
            p += 1;
            if b == 0 {
                break;
            }
            aug.push(b);
        }
        if cie_version >= 4 {
            // address_size(1), segment_selector_size(1)
            let _ = self.bytes(p, 2)?;
            p += 2;
        }
        let (_, p) = self.read_uleb(p)?; // code_alignment_factor
        let (_, p) = self.read_sleb(p)?; // data_alignment_factor
        let mut p = if cie_version == 1 {
            let _ = self.bytes(p, 1)?;
            p + 1
        } else {
            self.read_uleb(p)?.1
        }; // return_address_register
        let mut fde_enc = 0x1bu8;
        let mut lsda_enc = 0xffu8;
        if aug.first() == Some(&b'z') {
            let (_, next) = self.read_uleb(p)?;
            p = next;
            for &ch in &aug[1..] {
                match ch {
                    b'R' => {
                        fde_enc = self.bytes(p, 1)?[0];
                        p += 1;
                    }
                    b'L' => {
                        lsda_enc = self.bytes(p, 1)?[0];
                        p += 1;
                    }
                    b'P' => {
                        let penc = self.bytes(p, 1)?[0];
                        let (_, next) = self.read_eh_ptr(p + 1, penc, eh_va)?;
                        p = next;
                    }
                    b'S' | b'B' => {}
                    _ => return None,
                }
            }
        }
        let (Some(pc_begin), fp) = self.read_eh_ptr(fde_va + 8, fde_enc, eh_va)? else {
            return None;
        };
        let (Some(pc_range), mut fp) = self.read_eh_ptr(fp, fde_enc & 0x0f, eh_va)? else {
            return None;
        };
        let pc_end = pc_begin.checked_add(pc_range)?;
        if address < pc_begin || address >= pc_end {
            return None;
        }
        let mut sites = Vec::new();
        let mut unwind_only = Vec::new();
        if lsda_enc != 0xff && aug.first() == Some(&b'z') {
            let (alen, next) = self.read_uleb(fp)?;
            fp = next;
            if alen > 0
                && let (Some(lsda_va), _) = self.read_eh_ptr(fp, lsda_enc, eh_va)?
                && lsda_va != 0
            {
                let lp_start_enc = self.bytes(lsda_va, 1)?[0];
                let (lp_start_opt, lp) = self.read_eh_ptr(lsda_va + 1, lp_start_enc, eh_va)?;
                let lp_start = lp_start_opt.unwrap_or(pc_begin);
                let ttype_enc = self.bytes(lp, 1)?[0];
                let mut lp = lp + 1;
                // The type table ends this far after the offset.
                let mut ttype_base = None;
                if ttype_enc != 0xff {
                    let (offset, next) = self.read_uleb(lp)?;
                    lp = next;
                    ttype_base = next.checked_add(offset);
                }
                let cs_enc = self.bytes(lp, 1)?[0];
                let (cs_len, mut lp) = self.read_uleb(lp + 1)?;
                let cs_end = lp.checked_add(cs_len)?;
                // The action table follows the call-site table; a type
                // filter `k > 0` names the type info `k` entries before the
                // end of the type table, null for a catch-all.
                let catch_all = |action: u64| -> bool {
                    let Some(base) = ttype_base else {
                        return false;
                    };
                    let size = match ttype_enc & 0x0f {
                        0x02 | 0x0a => 2,
                        0x03 | 0x0b => 4,
                        0x00 | 0x04 | 0x0c => 8,
                        _ => return false,
                    };
                    let mut at = cs_end.wrapping_add(action).wrapping_sub(1);
                    for _ in 0..64 {
                        let Some((filter, next)) = self.read_sleb(at) else {
                            return false;
                        };
                        if filter > 0 {
                            let entry = base.wrapping_sub((filter as u64).wrapping_mul(size));
                            // A null type info is encoded as 0 whatever the
                            // encoding.
                            if self
                                .bytes(entry, size)
                                .is_some_and(|b| b.iter().all(|&x| x == 0))
                            {
                                return true;
                            }
                        }
                        let Some((displacement, _)) = self.read_sleb(next) else {
                            return false;
                        };
                        if displacement == 0 {
                            return false;
                        }
                        at = next.wrapping_add_signed(displacement);
                    }
                    false
                };
                while lp < cs_end {
                    let (Some(cs_s), n1) = self.read_eh_ptr(lp, cs_enc, eh_va)? else {
                        break;
                    };
                    let (Some(cs_l), n2) = self.read_eh_ptr(n1, cs_enc, eh_va)? else {
                        break;
                    };
                    let (Some(cs_lp), n3) = self.read_eh_ptr(n2, cs_enc, eh_va)? else {
                        break;
                    };
                    let (cs_act, n4) = self.read_uleb(n3)?;
                    lp = n4;
                    if cs_lp == 0 {
                        let start = pc_begin.wrapping_add(cs_s);
                        unwind_only.push((start, start.wrapping_add(cs_l)));
                    } else {
                        sites.push(EhSite {
                            start: pc_begin.wrapping_add(cs_s),
                            end: pc_begin.wrapping_add(cs_s).wrapping_add(cs_l),
                            landing_pad: lp_start.wrapping_add(cs_lp),
                            action: cs_act,
                            catch_all: cs_act != 0 && catch_all(cs_act),
                        });
                    }
                }
            }
        }
        Some(EhInfo {
            pc_begin,
            pc_end,
            sites,
            unwind_only,
        })
    }

    /// Whether the function at `address` has an ELF `.eh_frame` exception
    /// table with at least one non-zero landing pad.
    pub fn has_eh_handlers(&self, address: u64) -> bool {
        self.eh_info(address).is_some_and(|e| !e.sites.is_empty())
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
///
/// Follows AOSP Bionic's `packed_reloc_iterator`: `RELOCATION_GROUPED_BY_ADDEND_FLAG`
/// applies a single addend delta per group (shared addend across all entries in the group),
/// while `RELOCATION_GROUPED_BY_OFFSET_DELTA_FLAG` applies the delta to each entry's offset.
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

    fn test_image(data: &[u8], eh_frame_hdr: Option<(u64, u64)>) -> Image<'_> {
        Image {
            data,
            segments: vec![Segment {
                address: 0x1000,
                offset: 0,
                file_size: data.len() as u64,
                writable: false,
                executable: true,
            }],
            eh_frame_hdr,
            relro: None,
            relocated: HashMap::default(),
            has_pairip: false,
        }
    }

    #[test]
    fn pairip_usage_requires_a_dependency_and_an_unrelocated_writable_word() {
        let mut data = [0u8; 0x200];
        let put = |buf: &mut [u8], offset: usize, words: &[u64]| {
            for (chunk, word) in buf[offset..].chunks_exact_mut(8).zip(words) {
                chunk.copy_from_slice(&word.to_le_bytes());
            }
        };
        let encrypted = 0x62ce_f4fd_b783_120c;
        let usage = 0x2000_0001;
        data[..6].copy_from_slice(b"\x7fELF\x02\x01");
        put(
            &mut data,
            0x10,
            &[u64::from(ET_DYN) | u64::from(EM_AARCH64) << 16],
        );
        put(&mut data, 0x20, &[0x40]);
        data[0x36..0x3a].copy_from_slice(&[56, 0, 2, 0]);
        put(
            &mut data,
            0x40,
            &[u64::from(PF_W) << 32 | u64::from(PT_LOAD), 0, 0, 0, 0x200],
        );
        put(
            &mut data,
            0x78,
            &[u64::from(PT_DYNAMIC), 0xc0, 0xc0, 0, 0x50],
        );
        put(
            &mut data,
            0xc0,
            &[DT_NEEDED, 0, DT_NEEDED, 8, DT_STRTAB, 0x110, DT_STRSZ, 0x20],
        );
        let strings = b"libc.so\0libpairipcore.so\0";
        data[0x110..0x110 + strings.len()].copy_from_slice(strings);
        put(&mut data, 0x140, &[encrypted, usage, encrypted]);

        let mut image = Image::parse(&data).unwrap();
        image.relocated.insert(0x150, Some(0x140));
        assert!(image.is_pairip_encrypted_usage(0x140));
        assert!(!image.is_pairip_encrypted_usage(0x141));
        assert!(!image.is_pairip_encrypted_usage(0x148));
        assert!(!image.is_pairip_encrypted_usage(0x150));
        assert!(!image.is_pairip_encrypted_usage(0x200));
        image.segments[0].writable = false;
        assert!(!image.is_pairip_encrypted_usage(0x140));

        // The name still occurs in the file, but neither dependency names it.
        put(&mut data, 0xd8, &[0]);
        let image = Image::parse(&data).unwrap();
        assert!(!image.is_pairip_encrypted_usage(0x140));
    }

    #[test]
    fn leb128_and_eh_ptr_decoding() {
        let mut buf = Vec::new();
        buf.extend_from_slice(&[0xe5, 0x8e, 0x26]); // uleb128 = 624485
        buf.extend_from_slice(&[0xc0, 0xbb, 0x78]); // sleb128 = -123456
        buf.extend_from_slice(&(-16i32).to_le_bytes()); // pcrel sdata4
        let img = test_image(&buf, None);
        assert_eq!(img.read_uleb(0x1000), Some((624_485, 0x1003)));
        assert_eq!(img.read_sleb(0x1003), Some((-123_456, 0x1006)));
        // DW_EH_PE_pcrel | DW_EH_PE_sdata4 (0x1b) at 0x1006 with -16 -> 0x0ff6
        assert_eq!(
            img.read_eh_ptr(0x1006, 0x1b, 0x1000),
            Some((Some(0x0ff6), 0x100a))
        );
        // DW_EH_PE_omit (0xff) consumes 0 bytes.
        assert_eq!(img.read_eh_ptr(0x1006, 0xff, 0x1000), Some((None, 0x1006)));
    }

    #[test]
    fn eh_info_finds_catch_all_actions() {
        // Layout inside segment starting at VA 0x1000:
        // 0x1000: .eh_frame_hdr (20 bytes)
        // 0x1020: CIE (version 1, "zPLR")
        // 0x1040: FDE for [0x1200, 0x1280) with LSDA at 0x1080
        // 0x1080: LSDA with 2 call sites (one without LP, one with LP at 0x1260, action 1)
        let mut buf = vec![0u8; 0x100];
        let put_u32 = |b: &mut [u8], off: usize, v: u32| {
            b[off..off + 4].copy_from_slice(&v.to_le_bytes());
        };
        // .eh_frame_hdr at off 0 (VA 0x1000): version=1, eh_ptr=pcrel sdata4, cnt=udata4, tbl=datarel sdata4
        buf[0..4].copy_from_slice(&[1, 0x1b, 0x03, 0x3b]);
        put_u32(&mut buf, 4, 0x1c); // eh_frame_ptr relative to 0x1004 -> 0x1020
        put_u32(&mut buf, 8, 1); // fde_count = 1
        put_u32(&mut buf, 12, 0x200); // func_pc - eh_va = 0x1200 - 0x1000
        put_u32(&mut buf, 16, 0x40); // fde_va - eh_va = 0x1040 - 0x1000

        // CIE at off 0x20 (VA 0x1020)
        put_u32(&mut buf, 0x20, 20); // length
        put_u32(&mut buf, 0x24, 0); // cie_id = 0
        buf[0x28] = 1; // version 1
        buf[0x29..0x2e].copy_from_slice(b"zPLR\0");
        buf[0x2e] = 4; // code_alignment_factor
        buf[0x2f] = 0x78; // data_alignment_factor = -8
        buf[0x30] = 30; // return_address_register (x30)
        buf[0x31] = 7; // augmentation length
        buf[0x32] = 0x1b; // P encoding: pcrel sdata4
        put_u32(&mut buf, 0x33, 0); // personality placeholder
        buf[0x37] = 0x1b; // L encoding: pcrel sdata4
        buf[0x38] = 0x1b; // R encoding: pcrel sdata4

        // FDE at off 0x40 (VA 0x1040)
        put_u32(&mut buf, 0x40, 24); // length
        put_u32(&mut buf, 0x44, 0x24); // cie_delta = 0x1044 - 0x1020 = 0x24
        put_u32(&mut buf, 0x48, 0x1b8); // pc_begin = 0x1048 + 0x1b8 = 0x1200
        put_u32(&mut buf, 0x4c, 0x80); // pc_range = 0x80 -> pc_end = 0x1280
        buf[0x50] = 4; // augmentation length
        put_u32(&mut buf, 0x51, 0x2f); // lsda = 0x1051 + 0x2f = 0x1080

        // LSDA at off 0x80 (VA 0x1080), with a type table ending at 0x1098:
        // filter 1 is a null type info (catch-all), filter 2 a real one.
        buf[0x80] = 0xff; // lp_start omitted -> pc_begin (0x1200)
        buf[0x81] = 0x9b; // ttype: indirect pcrel sdata4
        buf[0x82] = 0x15; // type table end = 0x1083 + 0x15 = 0x1098
        buf[0x83] = 0x01; // call-site encoding = uleb128
        buf[0x84] = 8; // call-site table length
        // Site 1: start=+0x00, len=+0x10, lp=+0x40, action=1 (filter 1)
        buf[0x85..0x89].copy_from_slice(&[0x00, 0x10, 0x40, 0x01]);
        // Site 2: start=+0x10, len=+0x20, lp=+0x60, action=3 (filter 2)
        buf[0x89..0x8d].copy_from_slice(&[0x10, 0x20, 0x60, 0x03]);
        // Action table at 0x108d: (1, no next), (2, no next).
        buf[0x8d..0x91].copy_from_slice(&[0x01, 0x00, 0x02, 0x00]);
        // Type table: filter 2 at 0x1090, filter 1 at 0x1094.
        put_u32(&mut buf, 0x90, 0x10);
        put_u32(&mut buf, 0x94, 0);

        let img = test_image(&buf, Some((0x1000, 20)));
        let info = img.eh_info(0x1200).expect("eh info");
        let flags: Vec<_> = info
            .sites
            .iter()
            .map(|s| (s.landing_pad, s.catch_all))
            .collect();
        assert_eq!(flags, vec![(0x1240, true), (0x1260, false)]);
        assert_eq!(img.eh_function_starts(), vec![0x1200]);
    }

    #[test]
    fn eh_info_decodes_fde_and_lsda_call_sites() {
        // Layout inside segment starting at VA 0x1000:
        // 0x1000: .eh_frame_hdr (20 bytes)
        // 0x1020: CIE (version 1, "zPLR")
        // 0x1040: FDE for [0x1200, 0x1280) with LSDA at 0x1080
        // 0x1080: LSDA with 2 call sites (one without LP, one with LP at 0x1260, action 1)
        let mut buf = vec![0u8; 0x100];
        let put_u32 = |b: &mut [u8], off: usize, v: u32| {
            b[off..off + 4].copy_from_slice(&v.to_le_bytes());
        };
        // .eh_frame_hdr at off 0 (VA 0x1000): version=1, eh_ptr=pcrel sdata4, cnt=udata4, tbl=datarel sdata4
        buf[0..4].copy_from_slice(&[1, 0x1b, 0x03, 0x3b]);
        put_u32(&mut buf, 4, 0x1c); // eh_frame_ptr relative to 0x1004 -> 0x1020
        put_u32(&mut buf, 8, 1); // fde_count = 1
        put_u32(&mut buf, 12, 0x200); // func_pc - eh_va = 0x1200 - 0x1000
        put_u32(&mut buf, 16, 0x40); // fde_va - eh_va = 0x1040 - 0x1000

        // CIE at off 0x20 (VA 0x1020)
        put_u32(&mut buf, 0x20, 20); // length
        put_u32(&mut buf, 0x24, 0); // cie_id = 0
        buf[0x28] = 1; // version 1
        buf[0x29..0x2e].copy_from_slice(b"zPLR\0");
        buf[0x2e] = 4; // code_alignment_factor
        buf[0x2f] = 0x78; // data_alignment_factor = -8
        buf[0x30] = 30; // return_address_register (x30)
        buf[0x31] = 7; // augmentation length
        buf[0x32] = 0x1b; // P encoding: pcrel sdata4
        put_u32(&mut buf, 0x33, 0); // personality placeholder
        buf[0x37] = 0x1b; // L encoding: pcrel sdata4
        buf[0x38] = 0x1b; // R encoding: pcrel sdata4

        // FDE at off 0x40 (VA 0x1040)
        put_u32(&mut buf, 0x40, 24); // length
        put_u32(&mut buf, 0x44, 0x24); // cie_delta = 0x1044 - 0x1020 = 0x24
        put_u32(&mut buf, 0x48, 0x1b8); // pc_begin = 0x1048 + 0x1b8 = 0x1200
        put_u32(&mut buf, 0x4c, 0x80); // pc_range = 0x80 -> pc_end = 0x1280
        buf[0x50] = 4; // augmentation length
        put_u32(&mut buf, 0x51, 0x2f); // lsda = 0x1051 + 0x2f = 0x1080

        // LSDA at off 0x80 (VA 0x1080)
        buf[0x80] = 0xff; // lp_start omitted -> pc_begin (0x1200)
        buf[0x81] = 0xff; // ttype omitted
        buf[0x82] = 0x01; // call-site encoding = uleb128
        buf[0x83] = 8; // call-site table length = 8 bytes
        // Site 1: start=+0x00, len=+0x10, lp=0 (unwind only), action=0
        buf[0x84..0x88].copy_from_slice(&[0x00, 0x10, 0x00, 0x00]);
        // Site 2: start=+0x10, len=+0x20, lp=+0x60, action=1
        buf[0x88..0x8c].copy_from_slice(&[0x10, 0x20, 0x60, 0x01]);

        let img = test_image(&buf, Some((0x1000, 20)));
        assert!(img.has_eh_handlers(0x1200));
        assert_eq!(
            img.eh_info(0x1214),
            Some(EhInfo {
                pc_begin: 0x1200,
                pc_end: 0x1280,
                sites: vec![EhSite {
                    start: 0x1210,
                    end: 0x1230,
                    landing_pad: 0x1260,
                    action: 1,
                    catch_all: false,
                }],
                unwind_only: vec![(0x1200, 0x1210)],
            })
        );
        assert_eq!(img.eh_info(0x1280), None);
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

    fn build_elf(
        base: u64,
        size: usize,
        tags: &[(u64, u64)],
        payload_at: usize,
        payload: &[u8],
    ) -> Vec<u8> {
        let mut data = vec![0u8; size];
        let put = |buf: &mut [u8], at: usize, bytes: &[u8]| {
            buf[at..at + bytes.len()].copy_from_slice(bytes);
        };
        put(&mut data, 0, &[0x7f, b'E', b'L', b'F', 2, 1, 1]);
        put(&mut data, 16, &ET_DYN.to_le_bytes());
        put(&mut data, 18, &EM_AARCH64.to_le_bytes());
        put(&mut data, 0x20, &0x40u64.to_le_bytes());
        put(&mut data, 0x36, &56u16.to_le_bytes());
        put(&mut data, 0x38, &2u16.to_le_bytes());

        let dyn_off = 0x100usize;
        let dyn_size = ((tags.len() + 1) * 16) as u64;
        for (index, (kind, flags, offset, seg_size)) in [
            (PT_LOAD, PF_W | 4, 0u64, size as u64),
            (PT_DYNAMIC, 4, dyn_off as u64, dyn_size),
        ]
        .into_iter()
        .enumerate()
        {
            let at = 0x40 + index * 56;
            put(&mut data, at, &kind.to_le_bytes());
            put(&mut data, at + 4, &flags.to_le_bytes());
            put(&mut data, at + 8, &offset.to_le_bytes());
            put(&mut data, at + 16, &(base + offset).to_le_bytes());
            put(&mut data, at + 32, &seg_size.to_le_bytes());
            put(&mut data, at + 40, &seg_size.to_le_bytes());
        }
        for (index, &(tag, value)) in tags.iter().chain(&[(DT_NULL, 0)]).enumerate() {
            put(&mut data, dyn_off + index * 16, &tag.to_le_bytes());
            put(&mut data, dyn_off + index * 16 + 8, &value.to_le_bytes());
        }
        put(&mut data, payload_at, payload);
        data
    }

    #[test]
    fn android_packed_rela_decodes_all_grouping_modes_and_resets_addend() {
        const BASE: u64 = 0x1000;
        const R_AARCH64_ABS64: u64 = 257 | (1 << 32);

        // Build an APS2 stream with 8 relocations across 4 groups:
        // Group 1 (2 entries): grouped by info + offset_delta + addend (shared addend = BASE + 0x500)
        //   - slot BASE + 0x300, RELATIVE, addend BASE + 0x500
        //   - slot BASE + 0x308, RELATIVE, addend BASE + 0x500
        // Group 2 (2 entries): grouped by info + offset_delta, per-entry addend deltas (+0x20, -0x10)
        //   - slot BASE + 0x310, RELATIVE, addend BASE + 0x520
        //   - slot BASE + 0x318, RELATIVE, addend BASE + 0x510
        // Group 3 (2 entries): NO has_addend (resets addend to 0!), ungrouped info + offset (with negative delta)
        //   - slot BASE + 0x340 (+0x28), ABS64, addend 0
        //   - slot BASE + 0x320 (-0x20), RELATIVE, addend 0
        // Group 4 (2 entries): has_addend again (restarts from 0!), grouped by info, ungrouped offset & addend
        //   - slot BASE + 0x328 (+0x08), RELATIVE, addend BASE + 0x530
        //   - slot BASE + 0x338 (+0x10), RELATIVE, addend BASE + 0x518 (-0x18)
        let mut aps2 = Vec::from(&APS2_MAGIC[..]);
        encode_sleb128(8, &mut aps2); // num_relocs
        encode_sleb128((BASE + 0x2f8) as i64, &mut aps2); // initial offset

        // Group 1
        encode_sleb128(2, &mut aps2);
        encode_sleb128(
            (RELOCATION_GROUPED_BY_INFO_FLAG
                | RELOCATION_GROUPED_BY_OFFSET_DELTA_FLAG
                | RELOCATION_GROUPED_BY_ADDEND_FLAG
                | RELOCATION_GROUP_HAS_ADDEND_FLAG) as i64,
            &mut aps2,
        );
        encode_sleb128(8, &mut aps2); // group_offset_delta
        encode_sleb128(R_AARCH64_RELATIVE as i64, &mut aps2); // group_r_info
        encode_sleb128((BASE + 0x500) as i64, &mut aps2); // group_addend_delta (once per group)

        // Group 2
        encode_sleb128(2, &mut aps2);
        encode_sleb128(
            (RELOCATION_GROUPED_BY_INFO_FLAG
                | RELOCATION_GROUPED_BY_OFFSET_DELTA_FLAG
                | RELOCATION_GROUP_HAS_ADDEND_FLAG) as i64,
            &mut aps2,
        );
        encode_sleb128(8, &mut aps2); // group_offset_delta
        encode_sleb128(R_AARCH64_RELATIVE as i64, &mut aps2);
        encode_sleb128(0x20, &mut aps2); // entry 0 addend delta -> BASE + 0x520
        encode_sleb128(-0x10, &mut aps2); // entry 1 addend delta -> BASE + 0x510

        // Group 3 (no has_addend -> resets addend to 0)
        encode_sleb128(2, &mut aps2);
        encode_sleb128(0, &mut aps2);
        encode_sleb128(0x28, &mut aps2); // offset -> BASE + 0x340
        encode_sleb128(R_AARCH64_ABS64 as i64, &mut aps2);
        encode_sleb128(-0x20, &mut aps2); // negative offset delta -> BASE + 0x320
        encode_sleb128(R_AARCH64_RELATIVE as i64, &mut aps2);

        // Group 4 (has_addend again -> accumulates from 0)
        encode_sleb128(2, &mut aps2);
        encode_sleb128(
            (RELOCATION_GROUPED_BY_INFO_FLAG | RELOCATION_GROUP_HAS_ADDEND_FLAG) as i64,
            &mut aps2,
        );
        encode_sleb128(R_AARCH64_RELATIVE as i64, &mut aps2);
        encode_sleb128(0x08, &mut aps2); // offset -> BASE + 0x328
        encode_sleb128((BASE + 0x530) as i64, &mut aps2); // addend = 0 + BASE + 0x530
        encode_sleb128(0x10, &mut aps2); // offset -> BASE + 0x338
        encode_sleb128(-0x18, &mut aps2); // addend = BASE + 0x518

        // Trailing zero padding (as emitted by LLD layout convergence).
        aps2.extend_from_slice(&[0, 0, 0, 0]);

        let elf = build_elf(
            BASE,
            0x600,
            &[
                (DT_ANDROID_RELA, BASE + 0x200),
                (DT_ANDROID_RELASZ, aps2.len() as u64),
            ],
            0x200,
            &aps2,
        );
        let image = Image::parse(&elf).expect("valid APS2 RELA");
        assert_eq!(image.pointer(BASE + 0x300), Some(BASE + 0x500));
        assert_eq!(image.pointer(BASE + 0x308), Some(BASE + 0x500));
        assert_eq!(
            image.pointers_to(BASE + 0x500),
            vec![BASE + 0x300, BASE + 0x308]
        );
        assert_eq!(image.pointer(BASE + 0x310), Some(BASE + 0x520));
        assert_eq!(image.pointer(BASE + 0x318), Some(BASE + 0x510));
        assert!(image.is_relocated(BASE + 0x340));
        assert_eq!(image.pointer(BASE + 0x340), None);
        assert_eq!(image.pointer(BASE + 0x320), Some(0));
        assert_eq!(image.pointer(BASE + 0x328), Some(BASE + 0x530));
        assert_eq!(image.pointer(BASE + 0x338), Some(BASE + 0x518));
    }

    #[test]
    fn android_packed_rel_uses_file_words_and_rejects_addend_flag() {
        const BASE: u64 = 0x1000;
        const R_AARCH64_ABS64: u64 = 257 | (1 << 32);

        let mut aps2 = Vec::from(&APS2_MAGIC[..]);
        encode_sleb128(2, &mut aps2);
        encode_sleb128((BASE + 0x300) as i64, &mut aps2);
        encode_sleb128(2, &mut aps2);
        encode_sleb128(RELOCATION_GROUPED_BY_OFFSET_DELTA_FLAG as i64, &mut aps2);
        encode_sleb128(8, &mut aps2);
        encode_sleb128(R_AARCH64_RELATIVE as i64, &mut aps2);
        encode_sleb128(R_AARCH64_ABS64 as i64, &mut aps2);

        let mut elf = build_elf(
            BASE,
            0x500,
            &[
                (DT_ANDROID_REL, BASE + 0x200),
                (DT_ANDROID_RELSZ, aps2.len() as u64),
            ],
            0x200,
            &aps2,
        );
        elf[0x308..0x310].copy_from_slice(&(BASE + 0x420).to_le_bytes());
        elf[0x310..0x318].copy_from_slice(&(BASE + 0x430).to_le_bytes());

        let image = Image::parse(&elf).expect("valid APS2 REL");
        assert!(image.is_relocated(BASE + 0x308));
        assert_eq!(image.pointer(BASE + 0x308), Some(BASE + 0x420));
        assert_eq!(image.pointers_to(BASE + 0x420), vec![BASE + 0x308]);
        assert!(image.is_relocated(BASE + 0x310));
        assert_eq!(image.pointer(BASE + 0x310), None);

        // DT_ANDROID_REL with RELOCATION_GROUP_HAS_ADDEND_FLAG must be rejected.
        let mut bad = Vec::from(&APS2_MAGIC[..]);
        encode_sleb128(1, &mut bad);
        encode_sleb128(BASE as i64, &mut bad);
        encode_sleb128(1, &mut bad);
        encode_sleb128(RELOCATION_GROUP_HAS_ADDEND_FLAG as i64, &mut bad);
        encode_sleb128(8, &mut bad);
        encode_sleb128(R_AARCH64_RELATIVE as i64, &mut bad);
        encode_sleb128(0, &mut bad);
        let bad_elf = build_elf(
            BASE,
            0x500,
            &[
                (DT_ANDROID_REL, BASE + 0x200),
                (DT_ANDROID_RELSZ, bad.len() as u64),
            ],
            0x200,
            &bad,
        );
        assert!(Image::parse(&bad_elf).is_err());
    }

    #[test]
    fn malformed_aps2_streams_are_rejected() {
        const BASE: u64 = 0x1000;
        let check_err = |payload: &[u8]| {
            let elf = build_elf(
                BASE,
                0x400,
                &[
                    (DT_ANDROID_RELA, BASE + 0x200),
                    (DT_ANDROID_RELASZ, payload.len() as u64),
                ],
                0x200,
                payload,
            );
            assert!(
                Image::parse(&elf).is_err(),
                "expected error for {payload:x?}"
            );
        };

        // Bad magic / empty / truncated header
        check_err(&[]);
        check_err(b"APS1\x00\x00");
        check_err(b"APS2");
        check_err(b"APS2\x01"); // missing initial offset

        // Truncated SLEB128 mid-stream
        check_err(b"APS2\x80");
        // Overlong (11-byte) SLEB128
        check_err(b"APS2\x80\x80\x80\x80\x80\x80\x80\x80\x80\x80\x00");
        // Non-canonical 10th SLEB128 byte
        check_err(b"APS2\x80\x80\x80\x80\x80\x80\x80\x80\x80\x02");

        // Negative num_relocs (-1)
        check_err(b"APS2\x7f\x00");

        // group_size == 0
        check_err(b"APS2\x01\x00\x00\x00");

        // group_size > remaining
        check_err(b"APS2\x01\x00\x02\x00");

        // Unknown group_flags bit (16)
        check_err(b"APS2\x01\x00\x01\x10");

        // Offset underflow (0 + (-8))
        let mut underflow = Vec::from(&APS2_MAGIC[..]);
        encode_sleb128(1, &mut underflow);
        encode_sleb128(0, &mut underflow);
        encode_sleb128(1, &mut underflow);
        encode_sleb128(RELOCATION_GROUPED_BY_INFO_FLAG as i64, &mut underflow);
        encode_sleb128(R_AARCH64_RELATIVE as i64, &mut underflow);
        encode_sleb128(-8, &mut underflow);
        check_err(&underflow);

        // Excessive relocation count exceeding file-size bound
        let mut huge = Vec::from(&APS2_MAGIC[..]);
        encode_sleb128(1_000_000, &mut huge);
        encode_sleb128(0, &mut huge);
        check_err(&huge);

        // Missing DT_ANDROID_RELASZ
        let missing_sz = build_elf(
            BASE,
            0x400,
            &[(DT_ANDROID_RELA, BASE + 0x200)],
            0x200,
            b"APS2\x00\x00",
        );
        assert!(Image::parse(&missing_sz).is_err());
    }

    #[test]
    fn relr_decodes_standard_android_and_section_tables_with_chained_bitmaps() {
        const BASE: u64 = 0x1000;
        // Relocate:
        // - BASE + 0x300 (even entry)
        // - bitmap 1 (base = BASE + 0x308): bit 0 -> BASE + 0x308, bit 2 -> BASE + 0x318, bit 62 -> BASE + 0x4f8
        // - bitmap 2 (base = BASE + 0x308 + 63*8 = BASE + 0x500): bit 0 -> BASE + 0x500, bit 1 -> BASE + 0x508
        let relr_entries = [
            BASE + 0x300,
            1 | (1u64 << 1) | (1u64 << 3) | (1u64 << 63),
            1 | (1u64 << 1) | (1u64 << 2),
        ];
        let mut relr_bytes = Vec::new();
        for entry in relr_entries {
            relr_bytes.extend_from_slice(&entry.to_le_bytes());
        }

        let targets = [
            (0x300usize, BASE + 0x700),
            (0x308, BASE + 0x708),
            (0x318, BASE + 0x718),
            (0x4f8, BASE + 0x720),
            (0x500, BASE + 0x728),
            (0x508, BASE + 0x730),
        ];

        for (addr_tag, size_tag, ent_tag) in [
            (DT_RELR, DT_RELRSZ, DT_RELRENT),
            (DT_ANDROID_RELR, DT_ANDROID_RELRSZ, DT_ANDROID_RELRENT),
        ] {
            let mut elf = build_elf(
                BASE,
                0x800,
                &[
                    (addr_tag, BASE + 0x200),
                    (size_tag, relr_bytes.len() as u64),
                    (ent_tag, RELR_SIZE as u64),
                ],
                0x200,
                &relr_bytes,
            );
            for &(off, val) in &targets {
                elf[off..off + 8].copy_from_slice(&val.to_le_bytes());
            }
            let image = Image::parse(&elf).expect("valid RELR");
            for &(off, val) in &targets {
                let slot = BASE + off as u64;
                assert!(
                    image.is_relocated(slot),
                    "slot {slot:#x} should be relocated"
                );
                assert_eq!(image.pointer(slot), Some(val));
                assert_eq!(image.pointers_to(val), vec![slot]);
            }
            assert!(!image.is_relocated(BASE + 0x310));
        }

        // Also verify SHT_RELR fallback when no DT_RELR dynamic tags exist.
        let mut elf = build_elf(BASE, 0x900, &[], 0x200, &relr_bytes);
        for &(off, val) in &targets {
            elf[off..off + 8].copy_from_slice(&val.to_le_bytes());
        }
        // Section header table at 0x800 (2 sections: NULL + SHT_RELR).
        elf[0x28..0x30].copy_from_slice(&0x800u64.to_le_bytes());
        elf[0x3a..0x3c].copy_from_slice(&64u16.to_le_bytes());
        elf[0x3c..0x3e].copy_from_slice(&2u16.to_le_bytes());
        let sh = 0x840usize;
        elf[sh + 4..sh + 8].copy_from_slice(&SHT_RELR.to_le_bytes());
        elf[sh + 8..sh + 16].copy_from_slice(&SHF_ALLOC.to_le_bytes());
        elf[sh + 16..sh + 24].copy_from_slice(&(BASE + 0x200).to_le_bytes());
        elf[sh + 24..sh + 32].copy_from_slice(&0x200u64.to_le_bytes());
        elf[sh + 32..sh + 40].copy_from_slice(&(relr_bytes.len() as u64).to_le_bytes());
        elf[sh + 56..sh + 64].copy_from_slice(&(RELR_SIZE as u64).to_le_bytes());

        let image = Image::parse(&elf).expect("valid SHT_RELR");
        for &(off, val) in &targets {
            let slot = BASE + off as u64;
            assert!(image.is_relocated(slot));
            assert_eq!(image.pointer(slot), Some(val));
        }

        // Malformed RELR cases: odd entry before base, wrong DT_RELRENT, conflicting tags.
        let bad_bitmap = build_elf(
            BASE,
            0x400,
            &[
                (DT_RELR, BASE + 0x200),
                (DT_RELRSZ, 8),
                (DT_RELRENT, RELR_SIZE as u64),
            ],
            0x200,
            &3u64.to_le_bytes(),
        );
        assert!(Image::parse(&bad_bitmap).is_err());

        let bad_ent = build_elf(
            BASE,
            0x400,
            &[(DT_RELR, BASE + 0x200), (DT_RELRSZ, 8), (DT_RELRENT, 4)],
            0x200,
            &(BASE + 0x300).to_le_bytes(),
        );
        assert!(Image::parse(&bad_ent).is_err());

        let conflicting = build_elf(
            BASE,
            0x400,
            &[
                (DT_RELR, BASE + 0x200),
                (DT_RELRSZ, 8),
                (DT_RELRENT, 8),
                (DT_ANDROID_RELR, BASE + 0x200),
                (DT_ANDROID_RELRSZ, 8),
                (DT_ANDROID_RELRENT, 8),
            ],
            0x200,
            &(BASE + 0x300).to_le_bytes(),
        );
        assert!(Image::parse(&conflicting).is_err());
    }
}
