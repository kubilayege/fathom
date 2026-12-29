//! Loaded-address view of an AArch64 or ARM32 `libil2cpp.so` (ELF) or iOS
//! `UnityFramework` (Mach-O): bytes by virtual address and the pointers the
//! dynamic loader would write, without applying a load bias.

use std::collections::HashMap;

use crate::inspect::Result;

const ELFCLASS32: u8 = 1;
const ELFCLASS64: u8 = 2;
const ET_DYN: u16 = 3;
const EM_ARM: u16 = 40;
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
const DT_RELSZ: u64 = 18;
const DT_RELENT: u64 = 19;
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
const SHT_STRTAB: u32 = 3;
const SHT_RELR: u32 = 19;
const SHT_ANDROID_RELR: u32 = 0x6fff_ff00;
const SHF_ALLOC: u64 = 2;
const SHF_EXECINSTR: u64 = 4;
const R_AARCH64_RELATIVE: u64 = 1027;
const R_ARM_RELATIVE: u64 = 23;
const RELA_SIZE: usize = 24;
const RELR_SIZE: usize = 8;
const REL32_SIZE: usize = 8;
const RELA32_SIZE: usize = 12;
const RELR32_SIZE: usize = 4;
const APS2_MAGIC: &[u8; 4] = b"APS2";
const RELOCATION_GROUPED_BY_INFO_FLAG: u64 = 1;
const RELOCATION_GROUPED_BY_OFFSET_DELTA_FLAG: u64 = 2;
const RELOCATION_GROUPED_BY_ADDEND_FLAG: u64 = 4;
const RELOCATION_GROUP_HAS_ADDEND_FLAG: u64 = 8;
const RELOCATION_GROUP_KNOWN_FLAGS: u64 = RELOCATION_GROUPED_BY_INFO_FLAG
    | RELOCATION_GROUPED_BY_OFFSET_DELTA_FLAG
    | RELOCATION_GROUPED_BY_ADDEND_FLAG
    | RELOCATION_GROUP_HAS_ADDEND_FLAG;

// Mach-O header and universal binary constants.
const MH_MAGIC_64: u32 = 0xfeed_facf;
const MH_MAGIC_64_BYTES: [u8; 4] = [0xcf, 0xfa, 0xed, 0xfe];
const FAT_MAGIC: [u8; 4] = [0xca, 0xfe, 0xba, 0xbe];
const FAT_CIGAM: [u8; 4] = [0xbe, 0xba, 0xfe, 0xca];
const FAT_MAGIC_64: [u8; 4] = [0xca, 0xfe, 0xba, 0xbf];
const FAT_CIGAM_64: [u8; 4] = [0xbf, 0xba, 0xfe, 0xca];
const CPU_TYPE_ARM64: u32 = 0x0100_000c;
const CPU_SUBTYPE_MASK: u32 = 0x00ff_ffff;
const CPU_SUBTYPE_ARM64_ALL: u32 = 0;

// Mach-O load commands.
const LC_SEGMENT_64: u32 = 0x19;
const LC_DYLD_INFO: u32 = 0x22;
const LC_ENCRYPTION_INFO_64: u32 = 0x2c;
const LC_DYLD_INFO_ONLY: u32 = 0x8000_0022;
const LC_DYLD_CHAINED_FIXUPS: u32 = 0x8000_0034;

// Mach-O segment and section flags.
const VM_PROT_WRITE: u32 = 2;
const VM_PROT_EXECUTE: u32 = 4;
const S_ATTR_PURE_INSTRUCTIONS: u32 = 0x8000_0000;
const S_ATTR_SOME_INSTRUCTIONS: u32 = 0x0000_0400;

// Mach-O chained fixups constants.
const DYLD_CHAINED_PTR_START_NONE: u16 = 0xffff;
const DYLD_CHAINED_PTR_START_MULTI: u16 = 0x8000;
const DYLD_CHAINED_PTR_START_LAST: u16 = 0x8000;
const DYLD_CHAINED_PTR_ARM64E: u16 = 1;
const DYLD_CHAINED_PTR_64: u16 = 2;
const DYLD_CHAINED_PTR_64_OFFSET: u16 = 6;
const DYLD_CHAINED_PTR_ARM64E_USERLAND: u16 = 7;
const DYLD_CHAINED_PTR_ARM64E_USERLAND24: u16 = 12;

// Mach-O LC_DYLD_INFO rebase opcodes.
const REBASE_TYPE_POINTER: u8 = 1;
const REBASE_OPCODE_MASK: u8 = 0xf0;
const REBASE_IMMEDIATE_MASK: u8 = 0x0f;
const REBASE_OPCODE_DONE: u8 = 0x00;
const REBASE_OPCODE_SET_TYPE_IMM: u8 = 0x10;
const REBASE_OPCODE_SET_SEGMENT_AND_OFFSET_ULEB: u8 = 0x20;
const REBASE_OPCODE_ADD_ADDR_ULEB: u8 = 0x30;
const REBASE_OPCODE_ADD_ADDR_IMM_SCALED: u8 = 0x40;
const REBASE_OPCODE_DO_REBASE_IMM_TIMES: u8 = 0x50;
const REBASE_OPCODE_DO_REBASE_ULEB_TIMES: u8 = 0x60;
const REBASE_OPCODE_DO_REBASE_ADD_ADDR_ULEB: u8 = 0x70;
const REBASE_OPCODE_DO_REBASE_ULEB_TIMES_SKIPPING_ULEB: u8 = 0x80;

struct Segment {
    address: u64,
    offset: u64,
    file_size: u64,
    writable: bool,
    executable: bool,
}

struct CodeRange {
    address: u64,
    size: u64,
}

pub(crate) struct Image<'a> {
    data: &'a [u8],
    pointer_size: u64,
    segments: Vec<Segment>,
    code_ranges: Vec<CodeRange>,
    /// A slot the loader rewrites: `Some` is a local pointer, `None` depends on a symbol.
    relocated: HashMap<u64, Option<u64>>,
    /// File range an App Store copy keeps encrypted (`LC_ENCRYPTION_INFO_64` with a non-zero
    /// `cryptid`), as (offset, end). Its bytes mean nothing, so nothing is read from it.
    encrypted: Option<(u64, u64)>,
}

impl<'a> Image<'a> {
    pub(crate) fn parse(data: &'a [u8]) -> Result<Self> {
        let Some(magic) = data.get(..4) else {
            return Err(
                "The IL2CPP library must be a little-endian AArch64/ARM32 ELF or ARM64 Mach-O binary"
                    .into(),
            );
        };
        let magic: [u8; 4] = magic.try_into().expect("4 bytes");
        match magic {
            [0x7f, b'E', b'L', b'F'] => Self::parse_elf(data),
            MH_MAGIC_64_BYTES => Self::parse_macho_thin(data),
            FAT_MAGIC | FAT_CIGAM | FAT_MAGIC_64 | FAT_CIGAM_64 => {
                let slice = extract_macho_arm64_slice(data)?;
                Self::parse_macho_thin(slice)
            }
            _ => Err(
                "The IL2CPP library must be a little-endian AArch64/ARM32 ELF or ARM64 Mach-O binary"
                    .into(),
            ),
        }
    }

    fn parse_elf(data: &'a [u8]) -> Result<Self> {
        if data.get(5) != Some(&1) {
            return Err(
                "The IL2CPP library must be a little-endian AArch64 or ARM32 shared object".into(),
            );
        }
        match data.get(4) {
            Some(&ELFCLASS64) => Self::parse_elf64(data),
            Some(&ELFCLASS32) => Self::parse_elf32(data),
            _ => Err(
                "The IL2CPP library must be a little-endian AArch64 or ARM32 shared object".into(),
            ),
        }
    }

    fn parse_elf64(data: &'a [u8]) -> Result<Self> {
        let u16_at = |at: usize| Some(u16::from_le_bytes(data.get(at..at + 2)?.try_into().ok()?));
        let u32_at = |at: usize| Some(u32::from_le_bytes(data.get(at..at + 4)?.try_into().ok()?));
        let u64_at = |at: usize| Some(u64::from_le_bytes(data.get(at..at + 8)?.try_into().ok()?));
        // ELF64, little-endian, ET_DYN, EM_AARCH64.
        if data.get(..6) != Some(&[0x7f, b'E', b'L', b'F', ELFCLASS64, 1])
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
        let code_ranges = segments
            .iter()
            .filter(|segment| segment.executable)
            .map(|segment| CodeRange {
                address: segment.address,
                size: segment.file_size,
            })
            .collect();
        let mut image = Self {
            data,
            pointer_size: 8,
            segments,
            code_ranges,
            relocated: HashMap::new(),
            encrypted: None,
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

    fn parse_elf32(data: &'a [u8]) -> Result<Self> {
        let u16_at = |at: usize| Some(u16::from_le_bytes(data.get(at..at + 2)?.try_into().ok()?));
        let u32_at = |at: usize| Some(u32::from_le_bytes(data.get(at..at + 4)?.try_into().ok()?));
        // ELF32, little-endian, ET_DYN, EM_ARM.
        if data.get(..6) != Some(&[0x7f, b'E', b'L', b'F', ELFCLASS32, 1])
            || u16_at(16) != Some(ET_DYN)
            || u16_at(18) != Some(EM_ARM)
        {
            return Err(
                "The IL2CPP library must be a 32-bit little-endian ARM shared object".into(),
            );
        }
        let truncated = "The IL2CPP library has truncated program headers";
        let table = usize::try_from(u32_at(0x1c).ok_or(truncated)?)?;
        let entry_size = usize::from(u16_at(0x2a).ok_or(truncated)?);
        let count = usize::from(u16_at(0x2c).ok_or(truncated)?);
        if entry_size < 32 {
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
            let offset = u64::from(u32_at(at + 4).ok_or(truncated)?);
            let address = u64::from(u32_at(at + 8).ok_or(truncated)?);
            let file_size = u64::from(u32_at(at + 16).ok_or(truncated)?);
            let flags = u32_at(at + 24).ok_or(truncated)?;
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

        // Prefer executable sections (il2cpp, .text, other SHF_EXECINSTR) when section
        // headers are intact so is_code/code_end exclude .rodata and .rel.dyn in RX PT_LOAD.
        let mut il2cpp_code_ranges = Vec::new();
        let mut text_code_ranges = Vec::new();
        let mut other_code_ranges = Vec::new();
        let mut relr_sections: Vec<(u64, u64, u64)> = Vec::new();
        if let (Some(shoff), Some(shentsize), Some(shnum), Some(shstrndx)) =
            (u32_at(0x20), u16_at(0x2e), u16_at(0x30), u16_at(0x32))
            && shoff != 0
            && shnum > 0
            && usize::from(shentsize) >= 40
            && let Ok(sh_table) = usize::try_from(shoff)
        {
            let sh_entry = usize::from(shentsize);
            let shstrtab: Option<&[u8]> = if shstrndx < shnum {
                usize::from(shstrndx)
                    .checked_mul(sh_entry)
                    .and_then(|delta| sh_table.checked_add(delta))
                    .and_then(|at| {
                        let sh_type = u32_at(at + 4)?;
                        let sh_offset = usize::try_from(u32_at(at + 16)?).ok()?;
                        let sh_size = usize::try_from(u32_at(at + 20)?).ok()?;
                        (sh_type == SHT_STRTAB)
                            .then(|| data.get(sh_offset..sh_offset.checked_add(sh_size)?))
                            .flatten()
                    })
            } else {
                None
            };
            for index in 0..usize::from(shnum) {
                let Some(at) = index
                    .checked_mul(sh_entry)
                    .and_then(|delta| sh_table.checked_add(delta))
                else {
                    break;
                };
                let (
                    Some(sh_name),
                    Some(sh_type),
                    Some(sh_flags),
                    Some(sh_addr),
                    Some(sh_offset),
                    Some(sh_size),
                    Some(sh_entsize),
                ) = (
                    u32_at(at),
                    u32_at(at + 4),
                    u32_at(at + 8).map(u64::from),
                    u32_at(at + 12).map(u64::from),
                    u32_at(at + 16).map(u64::from),
                    u32_at(at + 20).map(u64::from),
                    u32_at(at + 36).map(u64::from),
                )
                else {
                    break;
                };
                if sh_flags & SHF_ALLOC != 0
                    && sh_flags & SHF_EXECINSTR != 0
                    && sh_size >= 2
                    && sh_offset
                        .checked_add(sh_size)
                        .is_some_and(|end| end <= data.len() as u64)
                {
                    let name = shstrtab
                        .and_then(|tab| tab.get(sh_name as usize..))
                        .map(fixed_cstr)
                        .unwrap_or("");
                    let range = CodeRange {
                        address: sh_addr,
                        size: sh_size,
                    };
                    if name == "il2cpp" {
                        il2cpp_code_ranges.push(range);
                    } else if name == ".text" {
                        text_code_ranges.push(range);
                    } else {
                        other_code_ranges.push(range);
                    }
                }
                if matches!(sh_type, SHT_RELR | SHT_ANDROID_RELR) && sh_flags & SHF_ALLOC != 0 {
                    relr_sections.push((sh_addr, sh_size, sh_entsize));
                }
            }
        }
        let mut code_ranges = Vec::new();
        code_ranges.extend(il2cpp_code_ranges);
        code_ranges.extend(text_code_ranges);
        code_ranges.extend(other_code_ranges);
        if code_ranges.is_empty() {
            code_ranges.extend(segments.iter().filter(|segment| segment.executable).map(
                |segment| CodeRange {
                    address: segment.address,
                    size: segment.file_size,
                },
            ));
        }

        let mut image = Self {
            data,
            pointer_size: 4,
            segments,
            code_ranges,
            relocated: HashMap::new(),
            encrypted: None,
        };
        let mut tags: HashMap<u64, u64> = HashMap::new();
        if let Some((address, size)) = dynamic {
            let rows = image
                .bytes(address, size)
                .ok_or("The IL2CPP library has an unreadable dynamic table")?;
            for row in rows.as_chunks::<8>().0 {
                let tag = u64::from(u32::from_le_bytes(row[..4].try_into().expect("tag")));
                if tag == DT_NULL {
                    break;
                }
                let value = u64::from(u32::from_le_bytes(row[4..].try_into().expect("value")));
                tags.entry(tag).or_insert(value);
            }
        }

        let mut relocated = HashMap::new();
        let max_relocs = (data.len() as u64).max(4096);
        let record = |relocated: &mut HashMap<u64, Option<u64>>, slot: u64, value: Option<u64>| {
            relocated
                .entry(slot)
                .and_modify(|existing| *existing = None)
                .or_insert(value);
        };

        match (tags.get(&DT_REL), tags.get(&DT_RELSZ)) {
            (Some(&address), Some(&size)) => {
                if tags
                    .get(&DT_RELENT)
                    .is_some_and(|&ent| ent != REL32_SIZE as u64)
                {
                    return Err("The IL2CPP library has an unexpected REL entry size".into());
                }
                if size > 0 {
                    let table = image.bytes(address, size).ok_or(
                        "The IL2CPP library's REL relocation table is outside its loaded data",
                    )?;
                    let (rows, tail) = table.as_chunks::<REL32_SIZE>();
                    if !tail.is_empty() {
                        return Err(
                            "The IL2CPP library's REL relocation table has a truncated entry"
                                .into(),
                        );
                    }
                    relocated.reserve(rows.len());
                    for row in rows {
                        let slot =
                            u64::from(u32::from_le_bytes(row[0..4].try_into().expect("offset")));
                        let info =
                            u64::from(u32::from_le_bytes(row[4..8].try_into().expect("info")));
                        let r_type = info & 0xff;
                        let value = if r_type == R_ARM_RELATIVE {
                            image.u32_at(slot).map(u64::from)
                        } else {
                            None
                        };
                        record(&mut relocated, slot, value);
                    }
                }
            }
            (None, None) => {}
            _ => {
                return Err("The IL2CPP library has incomplete REL relocation tags".into());
            }
        }

        match (tags.get(&DT_RELA), tags.get(&DT_RELASZ)) {
            (Some(&address), Some(&size)) => {
                if tags
                    .get(&DT_RELAENT)
                    .is_some_and(|&ent| ent != RELA32_SIZE as u64)
                {
                    return Err("The IL2CPP library has an unexpected RELA entry size".into());
                }
                if size > 0 {
                    let table = image.bytes(address, size).ok_or(
                        "The IL2CPP library's relocation table is outside its loaded data",
                    )?;
                    let (rows, tail) = table.as_chunks::<RELA32_SIZE>();
                    if !tail.is_empty() {
                        return Err(
                            "The IL2CPP library's relocation table has a truncated entry".into(),
                        );
                    }
                    relocated.reserve(rows.len());
                    for row in rows {
                        let slot =
                            u64::from(u32::from_le_bytes(row[0..4].try_into().expect("offset")));
                        let info =
                            u64::from(u32::from_le_bytes(row[4..8].try_into().expect("info")));
                        let addend =
                            u64::from(u32::from_le_bytes(row[8..12].try_into().expect("addend")));
                        let r_type = info & 0xff;
                        record(
                            &mut relocated,
                            slot,
                            (r_type == R_ARM_RELATIVE).then_some(addend),
                        );
                    }
                }
            }
            (None, None) => {}
            _ => {
                return Err("The IL2CPP library has incomplete RELA relocation tags".into());
            }
        }

        match (tags.get(&DT_ANDROID_REL), tags.get(&DT_ANDROID_RELSZ)) {
            (Some(&address), Some(&size)) => {
                let table = image.bytes(address, size).ok_or(
                    "The IL2CPP library's Android packed REL table is outside its loaded data",
                )?;
                for_each_android_packed_reloc(table, false, max_relocs, |slot, info, _addend| {
                    let r_type = info & 0xff;
                    let value = if r_type == R_ARM_RELATIVE {
                        image.u32_at(slot).map(u64::from)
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

        match (tags.get(&DT_ANDROID_RELA), tags.get(&DT_ANDROID_RELASZ)) {
            (Some(&address), Some(&size)) => {
                let table = image.bytes(address, size).ok_or(
                    "The IL2CPP library's Android packed RELA table is outside its loaded data",
                )?;
                for_each_android_packed_reloc(table, true, max_relocs, |slot, info, addend| {
                    let r_type = info & 0xff;
                    record(
                        &mut relocated,
                        slot,
                        (r_type == R_ARM_RELATIVE).then_some(u64::from(addend as u32)),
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
            if tags.get(&ent_tag) != Some(&(RELR32_SIZE as u64)) {
                return Err("The IL2CPP library has an unexpected RELR entry size".into());
            }
            if size > 0 {
                let table = image.bytes(address, size).ok_or(
                    "The IL2CPP library's RELR relocation table is outside its loaded data",
                )?;
                for_each_relr32_slot(table, |slot| {
                    record(&mut relocated, slot, image.u32_at(slot).map(u64::from));
                    Some(())
                })
                .ok_or("The IL2CPP library has a malformed RELR relocation table")?;
            }
        } else {
            for (sh_addr, sh_size, sh_entsize) in relr_sections {
                if sh_entsize != RELR32_SIZE as u64 {
                    return Err("The IL2CPP library has an unexpected SHT_RELR entry size".into());
                }
                if sh_size > 0 {
                    let table = image.bytes(sh_addr, sh_size).ok_or(
                        "The IL2CPP library's SHT_RELR section is outside its loaded data",
                    )?;
                    for_each_relr32_slot(table, |slot| {
                        record(&mut relocated, slot, image.u32_at(slot).map(u64::from));
                        Some(())
                    })
                    .ok_or("The IL2CPP library has a malformed SHT_RELR section")?;
                }
            }
        }

        image.relocated = relocated;
        Ok(image)
    }

    fn parse_macho_thin(data: &'a [u8]) -> Result<Self> {
        let u32_at = |at: usize| Some(u32::from_le_bytes(data.get(at..at + 4)?.try_into().ok()?));
        let u64_at = |at: usize| Some(u64::from_le_bytes(data.get(at..at + 8)?.try_into().ok()?));
        let truncated = "The Mach-O IL2CPP library has truncated headers";

        if u32_at(0) != Some(MH_MAGIC_64) || u32_at(4) != Some(CPU_TYPE_ARM64) {
            return Err("The Mach-O IL2CPP library must be 64-bit little-endian ARM64".into());
        }
        let ncmds = u32_at(16).ok_or(truncated)? as usize;
        let sizeofcmds = u32_at(20).ok_or(truncated)? as usize;
        let cmds_end = 32usize
            .checked_add(sizeofcmds)
            .filter(|&end| end <= data.len())
            .ok_or(truncated)?;

        let mut all_segments: Vec<(u64, u64, u64, u64)> = Vec::new();
        let mut segments = Vec::new();
        let mut il2cpp_code_ranges = Vec::new();
        let mut text_code_ranges = Vec::new();
        let mut other_code_ranges = Vec::new();
        let mut text_vmaddr = None;
        let mut first_file_vmaddr = None;
        let mut chained_fixups = None;
        let mut dyld_rebase = None;
        let mut encrypted = None;

        let mut cursor = 32usize;
        for _ in 0..ncmds {
            if cursor + 8 > cmds_end {
                return Err(truncated.into());
            }
            let cmd = u32_at(cursor).ok_or(truncated)?;
            let cmdsize = u32_at(cursor + 4).ok_or(truncated)? as usize;
            let next_cursor = cursor
                .checked_add(cmdsize)
                .filter(|&end| cmdsize >= 8 && end <= cmds_end)
                .ok_or(truncated)?;

            match cmd {
                LC_SEGMENT_64 => {
                    if cmdsize < 72 {
                        return Err(truncated.into());
                    }
                    let segname = fixed_cstr(data.get(cursor + 8..cursor + 24).ok_or(truncated)?);
                    let vmaddr = u64_at(cursor + 24).ok_or(truncated)?;
                    let vmsize = u64_at(cursor + 32).ok_or(truncated)?;
                    let fileoff = u64_at(cursor + 40).ok_or(truncated)?;
                    let filesize = u64_at(cursor + 48).ok_or(truncated)?;
                    let initprot = u32_at(cursor + 60).ok_or(truncated)?;
                    let nsects = u32_at(cursor + 64).ok_or(truncated)? as usize;

                    all_segments.push((vmaddr, vmsize, fileoff, filesize));

                    if segname == "__TEXT" {
                        text_vmaddr = Some(vmaddr);
                    }
                    if filesize > 0 && fileoff == 0 && first_file_vmaddr.is_none() {
                        first_file_vmaddr = Some(vmaddr);
                    }

                    let is_pagezero = filesize == 0 && initprot == 0;
                    if !is_pagezero && filesize > 0 {
                        let file_end = fileoff
                            .checked_add(filesize)
                            .ok_or("Mach-O segment file range overflow")?;
                        if file_end > data.len() as u64 {
                            return Err("Mach-O segment extends past end of file".into());
                        }
                        let writable = initprot & VM_PROT_WRITE != 0;
                        let executable = initprot & VM_PROT_EXECUTE != 0;
                        segments.push(Segment {
                            address: vmaddr,
                            offset: fileoff,
                            file_size: filesize,
                            writable,
                            executable,
                        });

                        nsects
                            .checked_mul(80)
                            .and_then(|n| 72usize.checked_add(n))
                            .filter(|&need| need <= cmdsize)
                            .ok_or(truncated)?;
                        for s in 0..nsects {
                            let sat = cursor + 72 + s * 80;
                            let sectname = fixed_cstr(data.get(sat..sat + 16).ok_or(truncated)?);
                            let addr = u64_at(sat + 32).ok_or(truncated)?;
                            let size = u64_at(sat + 40).ok_or(truncated)?;
                            let offset = u64::from(u32_at(sat + 48).ok_or(truncated)?);
                            let sect_flags = u32_at(sat + 64).ok_or(truncated)?;

                            if executable
                                && size >= 4
                                && offset
                                    .checked_add(size)
                                    .is_some_and(|end| end <= data.len() as u64)
                            {
                                let range = CodeRange {
                                    address: addr,
                                    size,
                                };
                                if sectname == "il2cpp" {
                                    il2cpp_code_ranges.push(range);
                                } else if sectname == "__text" {
                                    text_code_ranges.push(range);
                                } else if sect_flags
                                    & (S_ATTR_PURE_INSTRUCTIONS | S_ATTR_SOME_INSTRUCTIONS)
                                    != 0
                                {
                                    other_code_ranges.push(range);
                                }
                            }
                        }
                    }
                }
                LC_DYLD_CHAINED_FIXUPS => {
                    if cmdsize < 16 {
                        return Err(truncated.into());
                    }
                    let dataoff = u32_at(cursor + 8).ok_or(truncated)? as usize;
                    let datasize = u32_at(cursor + 12).ok_or(truncated)? as usize;
                    if datasize > 0 {
                        chained_fixups = Some((dataoff, datasize));
                    }
                }
                LC_ENCRYPTION_INFO_64 => {
                    if cmdsize < 24 {
                        return Err(truncated.into());
                    }
                    let offset = u64::from(u32_at(cursor + 8).ok_or(truncated)?);
                    let size = u64::from(u32_at(cursor + 12).ok_or(truncated)?);
                    let cryptid = u32_at(cursor + 16).ok_or(truncated)?;
                    if cryptid != 0 && size > 0 {
                        encrypted = Some((offset, offset + size));
                    }
                }
                LC_DYLD_INFO | LC_DYLD_INFO_ONLY => {
                    if cmdsize < 48 {
                        return Err(truncated.into());
                    }
                    let rebase_off = u32_at(cursor + 8).ok_or(truncated)? as usize;
                    let rebase_size = u32_at(cursor + 12).ok_or(truncated)? as usize;
                    if rebase_size > 0 {
                        dyld_rebase = Some((rebase_off, rebase_size));
                    }
                }
                _ => {}
            }
            cursor = next_cursor;
        }

        let mut code_ranges = Vec::new();
        code_ranges.extend(il2cpp_code_ranges);
        code_ranges.extend(text_code_ranges);
        code_ranges.extend(other_code_ranges);
        if code_ranges.is_empty() {
            code_ranges.extend(segments.iter().filter(|s| s.executable).map(|s| CodeRange {
                address: s.address,
                size: s.file_size,
            }));
        }

        let preferred_load_addr = text_vmaddr
            .or(first_file_vmaddr)
            .or_else(|| segments.first().map(|s| s.address))
            .unwrap_or(0);

        let mut image = Self {
            data,
            pointer_size: 8,
            segments,
            code_ranges,
            relocated: HashMap::new(),
            encrypted,
        };

        let mut relocated = HashMap::new();
        if let Some((off, size)) = chained_fixups {
            let fixup_bytes = data
                .get(
                    off..off
                        .checked_add(size)
                        .ok_or("Mach-O chained fixups range overflow")?,
                )
                .ok_or("Mach-O chained fixups table extends past end of file")?;
            parse_macho_chained_fixups(&image, fixup_bytes, preferred_load_addr, &mut relocated)?;
        }
        if let Some((off, size)) = dyld_rebase {
            let rebase_bytes = data
                .get(
                    off..off
                        .checked_add(size)
                        .ok_or("Mach-O rebase range overflow")?,
                )
                .ok_or("Mach-O rebase table extends past end of file")?;
            let max_relocs = (data.len() as u64).max(4096);
            parse_macho_dyld_rebase(
                &image,
                rebase_bytes,
                &all_segments,
                max_relocs,
                &mut relocated,
            )?;
        }
        image.relocated = relocated;
        Ok(image)
    }

    pub(crate) fn pointer_size(&self) -> u64 {
        self.pointer_size
    }

    pub(crate) fn is_32bit(&self) -> bool {
        self.pointer_size == 4
    }

    pub(crate) fn has_relocations(&self) -> bool {
        !self.relocated.is_empty()
    }

    pub(crate) fn is_relocated(&self, address: u64) -> bool {
        self.relocated.contains_key(&address)
    }

    /// Loaded segments as (address, file offset, size).
    pub(crate) fn segments(&self) -> Vec<(u64, u64, u64)> {
        self.segments
            .iter()
            .map(|segment| (segment.address, segment.offset, segment.file_size))
            .collect()
    }

    pub(crate) fn is_code(&self, address: u64) -> bool {
        if self.is_32bit() {
            let thumb = (address & 1) != 0;
            let addr = address & !1;
            let align = if thumb { 2 } else { 4 };
            addr != 0
                && addr.is_multiple_of(align)
                && self.code_ranges.iter().any(|range| {
                    addr.checked_sub(range.address)
                        .is_some_and(|delta| delta + align <= range.size)
                })
        } else {
            address != 0
                && address.is_multiple_of(4)
                && self.code_ranges.iter().any(|range| {
                    address
                        .checked_sub(range.address)
                        .is_some_and(|delta| delta + 4 <= range.size)
                })
        }
    }

    /// The end of the executable code range that holds `address`.
    pub(crate) fn code_end(&self, address: u64) -> Option<u64> {
        let addr = if self.is_32bit() {
            address & !1
        } else {
            address
        };
        self.code_ranges.iter().find_map(|range| {
            let delta = addr.checked_sub(range.address)?;
            (delta < range.size).then(|| range.address + range.size)
        })
    }

    /// Whether the code is encrypted, as in an iOS app downloaded from the App Store. The type
    /// tables live outside that range and stay readable.
    pub(crate) fn is_encrypted(&self) -> bool {
        self.encrypted.is_some()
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
        let offset = segment.offset + delta;
        if let Some((from, to)) = self.encrypted
            && offset < to
            && offset + length > from
        {
            return None;
        }
        let start = usize::try_from(offset).ok()?;
        self.data
            .get(start..start.checked_add(usize::try_from(length).ok()?)?)
    }

    pub(crate) fn u32_at(&self, address: u64) -> Option<u32> {
        Some(u32::from_le_bytes(self.bytes(address, 4)?.try_into().ok()?))
    }

    pub(crate) fn u64_at(&self, address: u64) -> Option<u64> {
        Some(u64::from_le_bytes(self.bytes(address, 8)?.try_into().ok()?))
    }

    /// Reads a pointer-sized word (4 bytes on 32-bit, 8 bytes on 64-bit).
    pub(crate) fn word_at(&self, address: u64) -> Option<u64> {
        if self.is_32bit() {
            self.u32_at(address).map(u64::from)
        } else {
            self.u64_at(address)
        }
    }

    /// The pointer stored at `address` once the library is loaded at bias zero.
    pub(crate) fn pointer(&self, address: u64) -> Option<u64> {
        match self.relocated.get(&address) {
            Some(value) => *value,
            None => self.word_at(address),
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
        let mut found = Vec::new();
        if self.is_32bit() {
            let Ok(word) = u32::try_from(value) else {
                return found;
            };
            let needle = word.to_le_bytes();
            for segment in self.segments.iter().filter(|segment| segment.writable) {
                let first = segment.address.next_multiple_of(4);
                let end = segment.address + segment.file_size;
                let mut slot = first;
                while slot + 4 <= end {
                    if self.bytes(slot, 4) == Some(&needle[..]) {
                        found.push(slot);
                    }
                    slot += 4;
                }
            }
            return found;
        }
        let needle = value.to_le_bytes();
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

/// Decodes ELF64 `RELR` relative relocation entries (`DT_RELR` / `DT_ANDROID_RELR` / `SHT_RELR`).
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

/// Decodes ELF32 `RELR` relative relocation entries (32-bit words, 31-bit bitmaps, step 4).
fn for_each_relr32_slot(table: &[u8], mut visit: impl FnMut(u64) -> Option<()>) -> Option<()> {
    let (entries, tail) = table.as_chunks::<RELR32_SIZE>();
    if !tail.is_empty() {
        return None;
    }
    let mut base: Option<u64> = None;
    for chunk in entries {
        let entry = u64::from(u32::from_le_bytes(*chunk));
        if entry & 1 == 0 {
            visit(entry)?;
            base = Some(entry.checked_add(4)?);
        } else {
            let start = base?;
            let mut bitmap = (entry as u32) >> 1;
            while bitmap != 0 {
                let bit = u64::from(bitmap.trailing_zeros());
                let slot = start.checked_add(bit * 4)?;
                visit(slot)?;
                bitmap &= bitmap - 1;
            }
            base = Some(start.checked_add(31 * 4)?);
        }
    }
    Some(())
}

fn fixed_cstr(bytes: &[u8]) -> &str {
    let end = bytes.iter().position(|&b| b == 0).unwrap_or(bytes.len());
    std::str::from_utf8(&bytes[..end]).unwrap_or("")
}

fn decode_uleb128(bytes: &[u8], pos: &mut usize) -> Option<u64> {
    let mut result = 0u64;
    let mut shift = 0u32;
    for _ in 0..10 {
        let byte = *bytes.get(*pos)?;
        *pos += 1;
        if shift == 63 && byte > 1 {
            return None;
        }
        result |= u64::from(byte & 0x7f) << shift;
        if byte & 0x80 == 0 {
            return Some(result);
        }
        shift += 7;
    }
    None
}

/// Extracts the 64-bit ARM64 thin Mach-O slice from a universal (fat) Mach-O binary.
pub(crate) fn extract_macho_arm64_slice(data: &[u8]) -> Result<&[u8]> {
    let truncated = "The universal Mach-O library has a truncated fat header";
    let magic: [u8; 4] = data.get(..4).ok_or(truncated)?.try_into().expect("4 bytes");
    let (is_64, big_endian) = match magic {
        FAT_MAGIC => (false, true),
        FAT_CIGAM => (false, false),
        FAT_MAGIC_64 => (true, true),
        FAT_CIGAM_64 => (true, false),
        _ => return Err("Unrecognized universal Mach-O magic".into()),
    };
    let read_u32 = |at: usize| -> Option<u32> {
        let bytes: [u8; 4] = data.get(at..at + 4)?.try_into().ok()?;
        Some(if big_endian {
            u32::from_be_bytes(bytes)
        } else {
            u32::from_le_bytes(bytes)
        })
    };
    let read_u64 = |at: usize| -> Option<u64> {
        let bytes: [u8; 8] = data.get(at..at + 8)?.try_into().ok()?;
        Some(if big_endian {
            u64::from_be_bytes(bytes)
        } else {
            u64::from_le_bytes(bytes)
        })
    };
    let nfat_arch = read_u32(4).ok_or(truncated)? as usize;
    if nfat_arch == 0 || nfat_arch > 64 {
        return Err("The universal Mach-O header has an invalid slice count".into());
    }
    let entry_size = if is_64 { 32 } else { 20 };
    let mut chosen: Option<(u32, &[u8])> = None;
    for index in 0..nfat_arch {
        let at = 8usize
            .checked_add(index.checked_mul(entry_size).ok_or(truncated)?)
            .ok_or(truncated)?;
        let cputype = read_u32(at).ok_or(truncated)?;
        let cpusubtype = read_u32(at + 4).ok_or(truncated)?;
        let (offset, size) = if is_64 {
            (
                read_u64(at + 8).ok_or(truncated)?,
                read_u64(at + 16).ok_or(truncated)?,
            )
        } else {
            (
                u64::from(read_u32(at + 8).ok_or(truncated)?),
                u64::from(read_u32(at + 12).ok_or(truncated)?),
            )
        };
        if cputype != CPU_TYPE_ARM64 {
            continue;
        }
        let start = usize::try_from(offset).map_err(|_| truncated)?;
        let len = usize::try_from(size).map_err(|_| truncated)?;
        let end = start.checked_add(len).ok_or(truncated)?;
        let slice = data
            .get(start..end)
            .ok_or("The universal Mach-O ARM64 slice extends past end of file")?;
        let subtype = cpusubtype & CPU_SUBTYPE_MASK;
        if subtype == CPU_SUBTYPE_ARM64_ALL {
            return Ok(slice);
        }
        if chosen.is_none() {
            chosen = Some((subtype, slice));
        }
    }
    chosen
        .map(|(_, slice)| slice)
        .ok_or_else(|| "The universal Mach-O library does not contain an ARM64 slice".into())
}

fn parse_macho_chained_fixups(
    image: &Image<'_>,
    fixup_bytes: &[u8],
    preferred_load_addr: u64,
    relocated: &mut HashMap<u64, Option<u64>>,
) -> Result<()> {
    let malformed = "The Mach-O library has malformed LC_DYLD_CHAINED_FIXUPS data";
    let u16_at = |buf: &[u8], at: usize| -> Option<u16> {
        Some(u16::from_le_bytes(buf.get(at..at + 2)?.try_into().ok()?))
    };
    let u32_at = |buf: &[u8], at: usize| -> Option<u32> {
        Some(u32::from_le_bytes(buf.get(at..at + 4)?.try_into().ok()?))
    };
    let u64_at = |buf: &[u8], at: usize| -> Option<u64> {
        Some(u64::from_le_bytes(buf.get(at..at + 8)?.try_into().ok()?))
    };

    if fixup_bytes.len() < 28 {
        return Err(malformed.into());
    }
    let fixups_version = u32_at(fixup_bytes, 0).ok_or(malformed)?;
    if fixups_version != 0 {
        return Err(format!("Unsupported Mach-O chained fixups version {fixups_version}").into());
    }
    let starts_offset = u32_at(fixup_bytes, 4).ok_or(malformed)? as usize;
    let starts_in_image = fixup_bytes.get(starts_offset..).ok_or(malformed)?;
    let seg_count = u32_at(starts_in_image, 0).ok_or(malformed)? as usize;
    if seg_count
        .checked_mul(4)
        .and_then(|n| 4usize.checked_add(n))
        .is_none_or(|need| need > starts_in_image.len())
    {
        return Err(malformed.into());
    }

    for seg_idx in 0..seg_count {
        let seg_info_off = u32_at(starts_in_image, 4 + seg_idx * 4).ok_or(malformed)? as usize;
        if seg_info_off == 0 {
            continue;
        }
        let seg_info = starts_in_image.get(seg_info_off..).ok_or(malformed)?;
        if seg_info.len() < 22 {
            return Err(malformed.into());
        }
        let seg_info_size = u32_at(seg_info, 0).ok_or(malformed)? as usize;
        let seg_info_slice = seg_info
            .get(..seg_info_size.min(seg_info.len()))
            .filter(|s| s.len() >= 22)
            .ok_or(malformed)?;
        let page_size = u16_at(seg_info_slice, 4).ok_or(malformed)?;
        let pointer_format = u16_at(seg_info_slice, 6).ok_or(malformed)?;
        let segment_offset = u64_at(seg_info_slice, 8).ok_or(malformed)?;
        let page_count = u16_at(seg_info_slice, 20).ok_or(malformed)? as usize;
        if page_count == 0 {
            continue;
        }
        if page_size == 0
            || page_count
                .checked_mul(2)
                .and_then(|n| 22usize.checked_add(n))
                .is_none_or(|need| need > seg_info_slice.len())
        {
            return Err(malformed.into());
        }
        let seg_base_va = preferred_load_addr
            .checked_add(segment_offset)
            .ok_or(malformed)?;

        for page_idx in 0..page_count {
            let page_start = u16_at(seg_info_slice, 22 + page_idx * 2).ok_or(malformed)?;
            if page_start == DYLD_CHAINED_PTR_START_NONE {
                continue;
            }
            let page_base_va = seg_base_va
                .checked_add(u64::from(page_idx as u32) * u64::from(page_size))
                .ok_or(malformed)?;
            if (page_start & DYLD_CHAINED_PTR_START_MULTI) != 0 {
                let mut overflow_idx = usize::from(page_start & !DYLD_CHAINED_PTR_START_MULTI);
                for _ in 0..=seg_info_slice.len() / 2 {
                    let entry = u16_at(seg_info_slice, 22 + overflow_idx * 2).ok_or(malformed)?;
                    let start_offset = entry & !DYLD_CHAINED_PTR_START_LAST;
                    let start_va = page_base_va
                        .checked_add(u64::from(start_offset))
                        .ok_or(malformed)?;
                    walk_chained_fixups(
                        image,
                        start_va,
                        pointer_format,
                        preferred_load_addr,
                        relocated,
                    )?;
                    if (entry & DYLD_CHAINED_PTR_START_LAST) != 0 {
                        break;
                    }
                    overflow_idx += 1;
                }
            } else {
                let start_va = page_base_va
                    .checked_add(u64::from(page_start))
                    .ok_or(malformed)?;
                walk_chained_fixups(
                    image,
                    start_va,
                    pointer_format,
                    preferred_load_addr,
                    relocated,
                )?;
            }
        }
    }
    Ok(())
}

fn walk_chained_fixups(
    image: &Image<'_>,
    start_va: u64,
    pointer_format: u16,
    preferred_load_addr: u64,
    relocated: &mut HashMap<u64, Option<u64>>,
) -> Result<()> {
    let mut slot_va = start_va;
    loop {
        let Some(raw) = image.u64_at(slot_va) else {
            return Err("Mach-O chained fixup pointer is outside loaded segments".into());
        };
        let (value, next_delta) = match pointer_format {
            DYLD_CHAINED_PTR_64 => {
                let bind = (raw >> 63) != 0;
                let next = ((raw >> 51) & 0xfff) * 4;
                let value = if bind {
                    None
                } else {
                    let target = raw & 0x0000_000f_ffff_ffff;
                    let high8 = (raw >> 36) & 0xff;
                    Some(target | (high8 << 56))
                };
                (value, next)
            }
            DYLD_CHAINED_PTR_64_OFFSET => {
                let bind = (raw >> 63) != 0;
                let next = ((raw >> 51) & 0xfff) * 4;
                let value = if bind {
                    None
                } else {
                    let offset = raw & 0x0000_000f_ffff_ffff;
                    let high8 = (raw >> 36) & 0xff;
                    Some(preferred_load_addr.wrapping_add(offset) | (high8 << 56))
                };
                (value, next)
            }
            DYLD_CHAINED_PTR_ARM64E => {
                let auth = (raw >> 63) != 0;
                let bind = ((raw >> 62) & 1) != 0;
                let next = ((raw >> 51) & 0x7ff) * 8;
                let value = if bind {
                    None
                } else if auth {
                    let offset = raw & 0xffff_ffff;
                    Some(preferred_load_addr.wrapping_add(offset))
                } else {
                    let target = raw & 0x0000_07ff_ffff_ffff;
                    let high8 = (raw >> 43) & 0xff;
                    Some(target | (high8 << 56))
                };
                (value, next)
            }
            DYLD_CHAINED_PTR_ARM64E_USERLAND | DYLD_CHAINED_PTR_ARM64E_USERLAND24 => {
                let auth = (raw >> 63) != 0;
                let bind = ((raw >> 62) & 1) != 0;
                let next = ((raw >> 51) & 0x7ff) * 8;
                let value = if bind {
                    None
                } else if auth {
                    let offset = raw & 0xffff_ffff;
                    Some(preferred_load_addr.wrapping_add(offset))
                } else {
                    let offset = raw & 0x0000_07ff_ffff_ffff;
                    let high8 = (raw >> 43) & 0xff;
                    Some(preferred_load_addr.wrapping_add(offset) | (high8 << 56))
                };
                (value, next)
            }
            _ => {
                return Err(format!(
                    "Unsupported Mach-O chained fixup pointer format {pointer_format}"
                )
                .into());
            }
        };
        relocated
            .entry(slot_va)
            .and_modify(|existing| *existing = None)
            .or_insert(value);
        if next_delta == 0 {
            break;
        }
        slot_va = slot_va
            .checked_add(next_delta)
            .ok_or("Mach-O chained fixup offset overflow")?;
    }
    Ok(())
}

fn parse_macho_dyld_rebase(
    image: &Image<'_>,
    stream: &[u8],
    all_segments: &[(u64, u64, u64, u64)],
    max_relocs: u64,
    relocated: &mut HashMap<u64, Option<u64>>,
) -> Result<()> {
    let malformed = "The Mach-O library has malformed LC_DYLD_INFO rebase bytecode";
    let mut pos = 0usize;
    let mut rebase_type = 0u8;
    let mut seg_index = 0usize;
    let mut seg_offset = 0u64;
    let mut emitted = 0u64;

    let mut emit = |seg_index: usize, seg_offset: u64, rebase_type: u8| -> Result<()> {
        if rebase_type != REBASE_TYPE_POINTER {
            return Ok(());
        }
        emitted += 1;
        if emitted > max_relocs {
            return Err(malformed.into());
        }
        let &(vmaddr, _, _, _) = all_segments.get(seg_index).ok_or(malformed)?;
        let slot_va = vmaddr.checked_add(seg_offset).ok_or(malformed)?;
        let value = image.u64_at(slot_va);
        relocated
            .entry(slot_va)
            .and_modify(|existing| *existing = None)
            .or_insert(value);
        Ok(())
    };

    while pos < stream.len() {
        let byte = stream[pos];
        pos += 1;
        let opcode = byte & REBASE_OPCODE_MASK;
        let imm = byte & REBASE_IMMEDIATE_MASK;
        match opcode {
            REBASE_OPCODE_DONE => break,
            REBASE_OPCODE_SET_TYPE_IMM => rebase_type = imm,
            REBASE_OPCODE_SET_SEGMENT_AND_OFFSET_ULEB => {
                seg_index = usize::from(imm);
                seg_offset = decode_uleb128(stream, &mut pos).ok_or(malformed)?;
            }
            REBASE_OPCODE_ADD_ADDR_ULEB => {
                let delta = decode_uleb128(stream, &mut pos).ok_or(malformed)?;
                seg_offset = seg_offset.wrapping_add(delta);
            }
            REBASE_OPCODE_ADD_ADDR_IMM_SCALED => {
                seg_offset = seg_offset.wrapping_add(u64::from(imm) * 8);
            }
            REBASE_OPCODE_DO_REBASE_IMM_TIMES => {
                for _ in 0..imm {
                    emit(seg_index, seg_offset, rebase_type)?;
                    seg_offset = seg_offset.wrapping_add(8);
                }
            }
            REBASE_OPCODE_DO_REBASE_ULEB_TIMES => {
                let count = decode_uleb128(stream, &mut pos).ok_or(malformed)?;
                if count > max_relocs {
                    return Err(malformed.into());
                }
                for _ in 0..count {
                    emit(seg_index, seg_offset, rebase_type)?;
                    seg_offset = seg_offset.wrapping_add(8);
                }
            }
            REBASE_OPCODE_DO_REBASE_ADD_ADDR_ULEB => {
                emit(seg_index, seg_offset, rebase_type)?;
                let delta = decode_uleb128(stream, &mut pos).ok_or(malformed)?;
                seg_offset = seg_offset.wrapping_add(8).wrapping_add(delta);
            }
            REBASE_OPCODE_DO_REBASE_ULEB_TIMES_SKIPPING_ULEB => {
                let count = decode_uleb128(stream, &mut pos).ok_or(malformed)?;
                let skip = decode_uleb128(stream, &mut pos).ok_or(malformed)?;
                if count > max_relocs {
                    return Err(malformed.into());
                }
                for _ in 0..count {
                    emit(seg_index, seg_offset, rebase_type)?;
                    seg_offset = seg_offset.wrapping_add(8).wrapping_add(skip);
                }
            }
            _ => return Err(malformed.into()),
        }
    }
    Ok(())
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

    fn write_fixed16(buf: &mut [u8], name: &str) {
        let bytes = name.as_bytes();
        let n = bytes.len().min(16);
        buf[..n].copy_from_slice(&bytes[..n]);
    }

    fn encode_uleb128(mut value: u64, out: &mut Vec<u8>) {
        loop {
            let mut byte = (value & 0x7f) as u8;
            value >>= 7;
            if value != 0 {
                byte |= 0x80;
            }
            out.push(byte);
            if value == 0 {
                break;
            }
        }
    }

    fn build_macho_seg_cmd(
        segname: &str,
        vmaddr: u64,
        vmsize: u64,
        fileoff: u64,
        filesize: u64,
        initprot: u32,
        sections: &[(&str, &str, u64, u64, u32, u32)],
    ) -> Vec<u8> {
        let cmdsize = (72 + sections.len() * 80) as u32;
        let mut cmd = vec![0u8; cmdsize as usize];
        cmd[0..4].copy_from_slice(&LC_SEGMENT_64.to_le_bytes());
        cmd[4..8].copy_from_slice(&cmdsize.to_le_bytes());
        write_fixed16(&mut cmd[8..24], segname);
        cmd[24..32].copy_from_slice(&vmaddr.to_le_bytes());
        cmd[32..40].copy_from_slice(&vmsize.to_le_bytes());
        cmd[40..48].copy_from_slice(&fileoff.to_le_bytes());
        cmd[48..56].copy_from_slice(&filesize.to_le_bytes());
        cmd[56..60].copy_from_slice(&initprot.to_le_bytes());
        cmd[60..64].copy_from_slice(&initprot.to_le_bytes());
        cmd[64..68].copy_from_slice(&(sections.len() as u32).to_le_bytes());
        for (i, &(sectname, sseg, addr, size, offset, flags)) in sections.iter().enumerate() {
            let s = &mut cmd[72 + i * 80..72 + (i + 1) * 80];
            write_fixed16(&mut s[0..16], sectname);
            write_fixed16(&mut s[16..32], sseg);
            s[32..40].copy_from_slice(&addr.to_le_bytes());
            s[40..48].copy_from_slice(&size.to_le_bytes());
            s[48..52].copy_from_slice(&offset.to_le_bytes());
            s[64..68].copy_from_slice(&flags.to_le_bytes());
        }
        cmd
    }

    fn build_macho_file(cputype: u32, cmds: &[Vec<u8>], total_size: usize) -> Vec<u8> {
        let mut all_cmds = Vec::new();
        for cmd in cmds {
            all_cmds.extend_from_slice(cmd);
        }
        let mut out = vec![0u8; total_size];
        out[0..4].copy_from_slice(&MH_MAGIC_64.to_le_bytes());
        out[4..8].copy_from_slice(&cputype.to_le_bytes());
        out[12..16].copy_from_slice(&6u32.to_le_bytes());
        out[16..20].copy_from_slice(&(cmds.len() as u32).to_le_bytes());
        out[20..24].copy_from_slice(&(all_cmds.len() as u32).to_le_bytes());
        out[32..32 + all_cmds.len()].copy_from_slice(&all_cmds);
        out
    }

    #[test]
    fn macho_chained_fixups_decodes_offset_abs_and_arm64e_userland() {
        const TEXT_VA: u64 = 0x1_0000_0000;
        const DATA_VA: u64 = TEXT_VA + 0x4000;
        const DATA2_VA: u64 = TEXT_VA + 0x8000;

        let mut fixups = vec![0u8; 28];
        fixups[4..8].copy_from_slice(&28u32.to_le_bytes());
        let starts_pos = fixups.len();
        fixups.extend_from_slice(&3u32.to_le_bytes()); // 3 segments
        fixups.resize(starts_pos + 16, 0);

        // seg 1 (__DATA_CONST): DYLD_CHAINED_PTR_64_OFFSET
        let seg1_rel = (fixups.len() - starts_pos) as u32;
        fixups[starts_pos + 8..starts_pos + 12].copy_from_slice(&seg1_rel.to_le_bytes());
        fixups.extend_from_slice(&24u32.to_le_bytes());
        fixups.extend_from_slice(&0x4000u16.to_le_bytes());
        fixups.extend_from_slice(&DYLD_CHAINED_PTR_64_OFFSET.to_le_bytes());
        fixups.extend_from_slice(&0x4000u64.to_le_bytes());
        fixups.extend_from_slice(&0u32.to_le_bytes());
        fixups.extend_from_slice(&1u16.to_le_bytes());
        fixups.extend_from_slice(&0u16.to_le_bytes());

        // seg 2 (__DATA): DYLD_CHAINED_PTR_ARM64E_USERLAND
        let seg2_rel = (fixups.len() - starts_pos) as u32;
        fixups[starts_pos + 12..starts_pos + 16].copy_from_slice(&seg2_rel.to_le_bytes());
        fixups.extend_from_slice(&24u32.to_le_bytes());
        fixups.extend_from_slice(&0x4000u16.to_le_bytes());
        fixups.extend_from_slice(&DYLD_CHAINED_PTR_ARM64E_USERLAND.to_le_bytes());
        fixups.extend_from_slice(&0x8000u64.to_le_bytes());
        fixups.extend_from_slice(&0u32.to_le_bytes());
        fixups.extend_from_slice(&1u16.to_le_bytes());
        fixups.extend_from_slice(&0u16.to_le_bytes());

        let mut fixups_cmd = vec![0u8; 16];
        fixups_cmd[0..4].copy_from_slice(&LC_DYLD_CHAINED_FIXUPS.to_le_bytes());
        fixups_cmd[4..8].copy_from_slice(&16u32.to_le_bytes());
        fixups_cmd[8..12].copy_from_slice(&0xc000u32.to_le_bytes());
        fixups_cmd[12..16].copy_from_slice(&(fixups.len() as u32).to_le_bytes());

        let cmds = vec![
            build_macho_seg_cmd(
                "__TEXT",
                TEXT_VA,
                0x4000,
                0,
                0x4000,
                1 | VM_PROT_EXECUTE,
                &[
                    (
                        "__text",
                        "__TEXT",
                        TEXT_VA + 0x1000,
                        0x100,
                        0x1000,
                        S_ATTR_PURE_INSTRUCTIONS,
                    ),
                    (
                        "il2cpp",
                        "__TEXT",
                        TEXT_VA + 0x1100,
                        0x100,
                        0x1100,
                        S_ATTR_PURE_INSTRUCTIONS,
                    ),
                    ("__cstring", "__TEXT", TEXT_VA + 0x1200, 0x40, 0x1200, 0),
                ],
            ),
            build_macho_seg_cmd(
                "__DATA_CONST",
                DATA_VA,
                0x4000,
                0x4000,
                0x4000,
                1 | VM_PROT_WRITE,
                &[],
            ),
            build_macho_seg_cmd(
                "__DATA",
                DATA2_VA,
                0x4000,
                0x8000,
                0x4000,
                1 | VM_PROT_WRITE,
                &[],
            ),
            fixups_cmd,
        ];

        let mut bytes = build_macho_file(CPU_TYPE_ARM64, &cmds, 0xc200);
        put(&mut bytes, 0x1200, b"Assembly-CSharp.dll\0");
        put(&mut bytes, 0xc000, &fixups);

        // DYLD_CHAINED_PTR_64_OFFSET: rebase @ 0x4000 -> +0x1200, bind @ 0x4008, count 7 @ 0x4010
        let p0: u64 = 0x1200 | (2u64 << 51);
        let p1: u64 = 1u64 << 63;
        put(&mut bytes, 0x4000, &p0.to_le_bytes());
        put(&mut bytes, 0x4008, &p1.to_le_bytes());
        put(&mut bytes, 0x4010, &7u64.to_le_bytes());

        // DYLD_CHAINED_PTR_ARM64E_USERLAND: auth rebase @ 0x8000 -> +0x1100, non-auth rebase @ 0x8008 -> +0x1200
        let a0: u64 = (1u64 << 63) | (1u64 << 51) | (0xabcd_u64 << 32) | 0x1100;
        let a1: u64 = 0x1200;
        put(&mut bytes, 0x8000, &a0.to_le_bytes());
        put(&mut bytes, 0x8008, &a1.to_le_bytes());

        let image = Image::parse(&bytes).expect("Mach-O parses");
        assert_eq!(image.pointer(DATA_VA), Some(TEXT_VA + 0x1200));
        assert_eq!(
            image.c_string(TEXT_VA + 0x1200),
            Some("Assembly-CSharp.dll")
        );
        assert_eq!(image.pointer(DATA_VA + 8), None);
        assert_eq!(image.pointer(DATA_VA + 0x10), Some(7));
        assert_eq!(image.words_equal(7), vec![DATA_VA + 0x10]);
        assert_eq!(image.pointer(DATA2_VA), Some(TEXT_VA + 0x1100));
        assert_eq!(image.pointer(DATA2_VA + 8), Some(TEXT_VA + 0x1200));
        assert!(image.is_code(TEXT_VA + 0x1100));
        assert!(image.is_code(TEXT_VA + 0x1004));
        assert!(!image.is_code(TEXT_VA + 0x1200));
        assert_eq!(image.code_end(TEXT_VA + 0x1104), Some(TEXT_VA + 0x1200));
    }

    #[test]
    fn macho_dyld_info_and_fat_slices_and_x86_64_rejection() {
        const CPU_TYPE_X86_64: u32 = 0x0100_0007;
        const TEXT_VA: u64 = 0x1_0000_0000;
        const DATA_VA: u64 = TEXT_VA + 0x4000;

        let mut rebase = Vec::new();
        rebase.push(REBASE_OPCODE_SET_TYPE_IMM | REBASE_TYPE_POINTER);
        rebase.push(REBASE_OPCODE_SET_SEGMENT_AND_OFFSET_ULEB | 2); // seg 2 after __PAGEZERO, __TEXT
        encode_uleb128(0x08, &mut rebase);
        rebase.push(REBASE_OPCODE_DO_REBASE_IMM_TIMES | 1);
        rebase.push(REBASE_OPCODE_ADD_ADDR_IMM_SCALED | 1);
        rebase.push(REBASE_OPCODE_DO_REBASE_ULEB_TIMES_SKIPPING_ULEB);
        encode_uleb128(2, &mut rebase);
        encode_uleb128(0x08, &mut rebase);
        rebase.push(REBASE_OPCODE_DONE);

        let mut dyld_info = vec![0u8; 48];
        dyld_info[0..4].copy_from_slice(&LC_DYLD_INFO_ONLY.to_le_bytes());
        dyld_info[4..8].copy_from_slice(&48u32.to_le_bytes());
        dyld_info[8..12].copy_from_slice(&0x8000u32.to_le_bytes());
        dyld_info[12..16].copy_from_slice(&(rebase.len() as u32).to_le_bytes());

        let cmds = vec![
            build_macho_seg_cmd("__PAGEZERO", 0, TEXT_VA, 0, 0, 0, &[]),
            build_macho_seg_cmd(
                "__TEXT",
                TEXT_VA,
                0x4000,
                0,
                0x4000,
                1 | VM_PROT_EXECUTE,
                &[],
            ),
            build_macho_seg_cmd(
                "__DATA",
                DATA_VA,
                0x4000,
                0x4000,
                0x4000,
                1 | VM_PROT_WRITE,
                &[],
            ),
            dyld_info,
        ];
        let mut arm64 = build_macho_file(CPU_TYPE_ARM64, &cmds, 0x8100);
        put(&mut arm64, 0x8000, &rebase);
        put(&mut arm64, 0x4008, &(TEXT_VA + 0x200).to_le_bytes());
        put(&mut arm64, 0x4018, &(TEXT_VA + 0x210).to_le_bytes());
        put(&mut arm64, 0x4028, &(TEXT_VA + 0x220).to_le_bytes());

        let img = Image::parse(&arm64).expect("LC_DYLD_INFO_ONLY parses");
        assert_eq!(img.pointer(DATA_VA + 0x08), Some(TEXT_VA + 0x200));
        assert_eq!(img.pointer(DATA_VA + 0x18), Some(TEXT_VA + 0x210));
        assert_eq!(img.pointer(DATA_VA + 0x28), Some(TEXT_VA + 0x220));

        // Wrap x86_64 + arm64 into a universal FAT_MAGIC binary
        let x86 = build_macho_file(
            CPU_TYPE_X86_64,
            &[build_macho_seg_cmd(
                "__TEXT",
                0,
                0x1000,
                0,
                0x1000,
                1 | VM_PROT_EXECUTE,
                &[],
            )],
            0x1000,
        );
        assert!(Image::parse(&x86).is_err());

        let arm64_off = 0x2000usize;
        let mut fat = vec![0u8; arm64_off + arm64.len()];
        put(&mut fat, 0, &FAT_MAGIC);
        put(&mut fat, 4, &2u32.to_be_bytes());
        put(&mut fat, 8, &CPU_TYPE_X86_64.to_be_bytes());
        put(&mut fat, 16, &0x1000u32.to_be_bytes());
        put(&mut fat, 20, &(x86.len() as u32).to_be_bytes());
        put(&mut fat, 28, &CPU_TYPE_ARM64.to_be_bytes());
        put(&mut fat, 36, &(arm64_off as u32).to_be_bytes());
        put(&mut fat, 40, &(arm64.len() as u32).to_be_bytes());
        put(&mut fat, 0x1000, &x86);
        put(&mut fat, arm64_off, &arm64);

        let fat_img = Image::parse(&fat).expect("fat Mach-O parses arm64 slice");
        assert_eq!(fat_img.pointer(DATA_VA + 0x08), Some(TEXT_VA + 0x200));

        // x86_64-only fat Mach-O must be rejected
        let mut fat_x86_only = vec![0u8; 0x2000];
        put(&mut fat_x86_only, 0, &FAT_MAGIC);
        put(&mut fat_x86_only, 4, &1u32.to_be_bytes());
        put(&mut fat_x86_only, 8, &CPU_TYPE_X86_64.to_be_bytes());
        put(&mut fat_x86_only, 16, &0x1000u32.to_be_bytes());
        put(&mut fat_x86_only, 20, &(x86.len() as u32).to_be_bytes());
        put(&mut fat_x86_only, 0x1000, &x86);
        assert!(Image::parse(&fat_x86_only).is_err());
    }

    fn elf32_with_tags(
        machine: u16,
        size: usize,
        tags: &[(u32, u32)],
        payload_at: usize,
        payload: &[u8],
    ) -> Vec<u8> {
        let mut bytes = vec![0u8; size];
        put(&mut bytes, 0, &[0x7f, b'E', b'L', b'F', ELFCLASS32, 1, 1]);
        put(&mut bytes, 16, &ET_DYN.to_le_bytes());
        put(&mut bytes, 18, &machine.to_le_bytes());
        put(&mut bytes, 0x1c, &0x34u32.to_le_bytes()); // e_phoff
        put(&mut bytes, 0x2a, &32u16.to_le_bytes()); // e_phentsize
        put(&mut bytes, 0x2c, &3u16.to_le_bytes()); // e_phnum
        let dyn_size = ((tags.len() + 1) * 8) as u32;
        for (index, (kind, offset, vaddr, seg_size, flags)) in [
            (PT_LOAD, 0u32, 0x1000u32, 0x100u32, PF_X | 4),
            (
                PT_LOAD,
                0x100u32,
                0x2000u32,
                (size - 0x100) as u32,
                PF_W | 4,
            ),
            (PT_DYNAMIC, 0x100u32, 0x2000u32, dyn_size, 4),
        ]
        .into_iter()
        .enumerate()
        {
            let at = 0x34 + index * 32;
            put(&mut bytes, at, &kind.to_le_bytes());
            put(&mut bytes, at + 4, &offset.to_le_bytes());
            put(&mut bytes, at + 8, &vaddr.to_le_bytes());
            put(&mut bytes, at + 12, &vaddr.to_le_bytes());
            put(&mut bytes, at + 16, &seg_size.to_le_bytes());
            put(&mut bytes, at + 20, &seg_size.to_le_bytes());
            put(&mut bytes, at + 24, &flags.to_le_bytes());
        }
        for (index, &(tag, value)) in tags.iter().chain(&[(0u32, 0u32)]).enumerate() {
            put(&mut bytes, 0x100 + index * 8, &tag.to_le_bytes());
            put(&mut bytes, 0x104 + index * 8, &value.to_le_bytes());
        }
        put(&mut bytes, payload_at, payload);
        bytes
    }

    #[test]
    fn elf32_arm_rel_rela_aps2_relr_and_thumb_code_pointers() {
        const R_ARM_ABS32: u32 = 2;
        const R_ARM_GLOB_DAT: u32 = 21;
        const R_ARM_JUMP_SLOT: u32 = 22;

        // 1. Standard DT_REL (8B entries) + Thumb bit 0 + words_equal
        let mut rel = Vec::new();
        for (slot, info) in [
            (0x2100u32, R_ARM_RELATIVE as u32),
            (0x2104, R_ARM_ABS32 | (1 << 8)),
            (0x2108, R_ARM_GLOB_DAT | (2 << 8)),
            (0x210c, R_ARM_JUMP_SLOT | (3 << 8)),
        ] {
            rel.extend_from_slice(&slot.to_le_bytes());
            rel.extend_from_slice(&info.to_le_bytes());
        }
        let mut elf = elf32_with_tags(
            EM_ARM,
            0x500,
            &[
                (DT_REL as u32, 0x2080),
                (DT_RELSZ as u32, rel.len() as u32),
                (DT_RELENT as u32, REL32_SIZE as u32),
            ],
            0x180,
            &rel,
        );
        // Slot 0x2100 (file off 0x200) holds Thumb code pointer 0x1041 (0x1040 | 1).
        put(&mut elf, 0x200, &0x1041u32.to_le_bytes());
        put(&mut elf, 0x210, &0x1234u32.to_le_bytes());
        put(&mut elf, 0x214, &0x1234u32.to_le_bytes());

        let image = Image::parse(&elf).expect("valid ELF32 ARM DT_REL");
        assert!(image.is_32bit());
        assert_eq!(image.pointer_size(), 4);
        assert_eq!(image.pointer(0x2100), Some(0x1041));
        assert_eq!(image.pointer(0x2104), None);
        assert_eq!(image.pointer(0x2108), None);
        assert_eq!(image.pointer(0x210c), None);
        assert_eq!(image.pointer(0x2110), Some(0x1234));
        assert_eq!(image.words_equal(0x1234), [0x2110, 0x2114]);
        assert!(image.words_equal(1u64 << 33).is_empty());
        // ARM (4B aligned) and Thumb (bit 0 set, 2B aligned after stripping bit 0)
        assert!(image.is_code(0x1040));
        assert!(image.is_code(0x1041));
        assert!(image.is_code(0x1043)); // 0x1042 Thumb
        assert!(!image.is_code(0x1042)); // unaligned for ARM
        assert!(!image.is_code(0));
        assert!(!image.is_code(0x2100));
        assert_eq!(image.code_end(0x1041), Some(0x1100));

        // Non-ARM ELF32 machine (EM_386 = 3) must be refused
        assert!(Image::parse(&elf32_with_tags(3, 0x400, &[], 0x180, &[])).is_err());

        // 2. DT_RELA (12B entries)
        let mut rela = Vec::new();
        rela.extend_from_slice(&0x2100u32.to_le_bytes());
        rela.extend_from_slice(&(R_ARM_RELATIVE as u32).to_le_bytes());
        rela.extend_from_slice(&0x1055u32.to_le_bytes());
        let elf_rela = elf32_with_tags(
            EM_ARM,
            0x400,
            &[
                (DT_RELA as u32, 0x2080),
                (DT_RELASZ as u32, rela.len() as u32),
                (DT_RELAENT as u32, RELA32_SIZE as u32),
            ],
            0x180,
            &rela,
        );
        let img_rela = Image::parse(&elf_rela).expect("valid ELF32 DT_RELA");
        assert_eq!(img_rela.pointer(0x2100), Some(0x1055));

        // 3. DT_ANDROID_REL (APS2 packed 32-bit REL)
        let mut aps2 = Vec::from(&APS2_MAGIC[..]);
        encode_sleb128(2, &mut aps2);
        encode_sleb128(0x20fc, &mut aps2);
        encode_sleb128(2, &mut aps2);
        encode_sleb128(RELOCATION_GROUPED_BY_OFFSET_DELTA_FLAG as i64, &mut aps2);
        encode_sleb128(4, &mut aps2);
        encode_sleb128(R_ARM_RELATIVE as i64, &mut aps2);
        encode_sleb128((R_ARM_ABS32 | (5 << 8)) as i64, &mut aps2);
        let mut elf_aps2 = elf32_with_tags(
            EM_ARM,
            0x400,
            &[
                (DT_ANDROID_REL as u32, 0x2080),
                (DT_ANDROID_RELSZ as u32, aps2.len() as u32),
            ],
            0x180,
            &aps2,
        );
        put(&mut elf_aps2, 0x200, &0x1061u32.to_le_bytes());
        put(&mut elf_aps2, 0x204, &0xdeadbeefu32.to_le_bytes());
        let img_aps2 = Image::parse(&elf_aps2).expect("valid ELF32 DT_ANDROID_REL");
        assert_eq!(img_aps2.pointer(0x2100), Some(0x1061));
        assert_eq!(img_aps2.pointer(0x2104), None);

        // 4. DT_RELR (32-bit words, 31-bit bitmaps, step 4)
        let mut relr = Vec::new();
        for word in [
            0x2100u32,
            1 | (1u32 << 1) | (1u32 << 31), // 0x2104 and 0x2104 + 30*4 = 0x217c
            1 | (1u32 << 1),                // 0x2104 + 31*4 = 0x2180
        ] {
            relr.extend_from_slice(&word.to_le_bytes());
        }
        let mut elf_relr = elf32_with_tags(
            EM_ARM,
            0x400,
            &[
                (DT_RELR as u32, 0x2080),
                (DT_RELRSZ as u32, relr.len() as u32),
                (DT_RELRENT as u32, RELR32_SIZE as u32),
            ],
            0x180,
            &relr,
        );
        put(&mut elf_relr, 0x200, &0x1010u32.to_le_bytes());
        put(&mut elf_relr, 0x204, &0x1020u32.to_le_bytes());
        put(&mut elf_relr, 0x27c, &0x1030u32.to_le_bytes());
        put(&mut elf_relr, 0x280, &0x1040u32.to_le_bytes());
        let img_relr = Image::parse(&elf_relr).expect("valid ELF32 DT_RELR");
        assert_eq!(img_relr.pointer(0x2100), Some(0x1010));
        assert_eq!(img_relr.pointer(0x2104), Some(0x1020));
        assert_eq!(img_relr.pointer(0x217c), Some(0x1030));
        assert_eq!(img_relr.pointer(0x2180), Some(0x1040));
    }
}
