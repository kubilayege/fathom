//! Loaded-address view of an AArch64 or ARM32 `libil2cpp.so` (ELF) or iOS
//! `UnityFramework` (Mach-O): bytes by virtual address and the pointers the
//! dynamic loader would write, without applying a load bias.

use fathom_cil::det::HashMap;

use crate::Result;

const ELFCLASS32: u8 = 1;
const ELFCLASS64: u8 = 2;
const ET_DYN: u16 = 3;
const EM_ARM: u16 = 40;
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
const SHT_PROGBITS: u32 = 1;
const SHT_STRTAB: u32 = 3;
const SHT_RELA: u32 = 4;
const SHT_REL: u32 = 9;
const SHT_DYNSYM: u32 = 11;
const SHT_RELR: u32 = 19;
const SHT_ANDROID_RELR: u32 = 0x6fff_ff00;
const SHF_ALLOC: u64 = 2;
const SHF_EXECINSTR: u64 = 4;
const R_AARCH64_RELATIVE: u64 = 1027;
const R_ARM_JUMP_SLOT: u64 = 22;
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
const LC_SYMTAB: u32 = 0x02;
const LC_DYSYMTAB: u32 = 0x0b;
const LC_SEGMENT_64: u32 = 0x19;
const LC_DYLD_INFO: u32 = 0x22;
const LC_ENCRYPTION_INFO_64: u32 = 0x2c;
const LC_DYLD_INFO_ONLY: u32 = 0x8000_0022;
const LC_DYLD_CHAINED_FIXUPS: u32 = 0x8000_0034;

// Mach-O segment, section, and symbol constants.
const VM_PROT_WRITE: u32 = 2;
const VM_PROT_EXECUTE: u32 = 4;
const SG_READ_ONLY: u32 = 0x10;
const S_SYMBOL_STUBS: u32 = 0x08;
const S_ATTR_PURE_INSTRUCTIONS: u32 = 0x8000_0000;
const S_ATTR_SOME_INSTRUCTIONS: u32 = 0x0000_0400;
const N_STAB: u8 = 0xe0;
const N_TYPE: u8 = 0x0e;
const N_SECT: u8 = 0x0e;
const INDIRECT_SYMBOL_LOCAL: u32 = 0x8000_0000;
const INDIRECT_SYMBOL_ABS: u32 = 0x4000_0000;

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

#[derive(Clone, Copy, PartialEq, Eq)]
enum Format {
    Elf,
    MachO,
}

struct Segment {
    address: u64,
    offset: u64,
    file_size: u64,
    writable: bool,
    executable: bool,
}

struct CodeRange {
    address: u64,
    offset: u64,
    size: u64,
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
    /// The first type its action chain catches, as the type table numbers
    /// it; 0 when there is none.
    pub filter: i64,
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
    format: Format,
    pointer_size: u64,
    segments: Vec<Segment>,
    code_ranges: Vec<CodeRange>,
    /// Address range of `.eh_frame_hdr` (`PT_GNU_EH_FRAME`).
    eh_frame_hdr: Option<(u64, u64)>,
    /// Mach-O `__TEXT,__eh_frame` base VA and sorted `(pc_begin, pc_end, fde_va)` FDE index.
    eh_frame_base: Option<u64>,
    eh_fdes: Vec<(u64, u64, u64)>,
    /// Address ranges marked read-only after relocation (`PT_GNU_RELRO` or Mach-O `__DATA_CONST`).
    readonly_reloc: Vec<(u64, u64)>,
    /// A slot the loader rewrites: `Some` is a local pointer, `None` depends on a symbol.
    relocated: HashMap<u64, Option<u64>>,
    /// File range an App Store copy keeps encrypted (`LC_ENCRYPTION_INFO_64` with a non-zero
    /// `cryptid`), as (offset, end). Its bytes mean nothing, so nothing is read from it.
    encrypted: Option<(u64, u64)>,
    has_pairip: bool,
}

impl<'a> Image<'a> {
    /// The library's bytes (for a universal Mach-O, the extracted ARM64 slice).
    pub fn data(&self) -> &'a [u8] {
        self.data
    }

    pub fn parse(data: &'a [u8]) -> Result<Self> {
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
        let table = usize::try_from(u64_at(0x20).ok_or(truncated)?).map_err(|e| e.to_string())?;
        let entry_size = usize::from(u16_at(0x36).ok_or(truncated)?);
        let count = usize::from(u16_at(0x38).ok_or(truncated)?);
        if entry_size < 56 {
            return Err(truncated.into());
        }
        let mut segments = Vec::new();
        let mut dynamic = None;
        let mut eh_frame_hdr = None;
        let mut readonly_reloc = Vec::new();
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
                PT_GNU_RELRO => readonly_reloc.push((address, file_size)),
                _ => {}
            }
        }
        let code_ranges = segments
            .iter()
            .filter(|segment| segment.executable)
            .map(|segment| CodeRange {
                address: segment.address,
                offset: segment.offset,
                size: segment.file_size,
            })
            .collect();
        let mut image = Self {
            data,
            format: Format::Elf,
            pointer_size: 8,
            segments,
            code_ranges,
            eh_frame_hdr,
            eh_frame_base: None,
            eh_fdes: Vec::new(),
            readonly_reloc,
            relocated: HashMap::default(),
            encrypted: None,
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
        let table = usize::try_from(u32_at(0x1c).ok_or(truncated)?).map_err(|e| e.to_string())?;
        let entry_size = usize::from(u16_at(0x2a).ok_or(truncated)?);
        let count = usize::from(u16_at(0x2c).ok_or(truncated)?);
        if entry_size < 32 {
            return Err(truncated.into());
        }
        let mut segments = Vec::new();
        let mut dynamic = None;
        let mut readonly_reloc = Vec::new();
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
                PT_GNU_RELRO => readonly_reloc.push((address, file_size)),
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
                        offset: sh_offset,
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
                    offset: segment.offset,
                    size: segment.file_size,
                },
            ));
        }

        // ARM32 uses `.ARM.exidx`/`.ARM.extab` rather than DWARF `.eh_frame`,
        // so leave `eh_frame_hdr` empty gracefully.
        let mut image = Self {
            data,
            format: Format::Elf,
            pointer_size: 4,
            segments,
            code_ranges,
            eh_frame_hdr: None,
            eh_frame_base: None,
            eh_fdes: Vec::new(),
            readonly_reloc,
            relocated: HashMap::default(),
            encrypted: None,
            has_pairip: false,
        };
        let mut tags: HashMap<u64, u64> = HashMap::default();
        let mut needed = Vec::new();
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

        let mut relocated = HashMap::default();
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
        let mut readonly_reloc = Vec::new();
        let mut text_vmaddr = None;
        let mut first_file_vmaddr = None;
        let mut eh_frame_section = None;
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
                    let flags = u32_at(cursor + 68).ok_or(truncated)?;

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
                        if (flags & SG_READ_ONLY != 0) || segname == "__DATA_CONST" {
                            readonly_reloc.push((vmaddr, filesize));
                        }

                        let sects_bytes = nsects
                            .checked_mul(80)
                            .and_then(|n| 72usize.checked_add(n))
                            .filter(|&need| need <= cmdsize)
                            .ok_or(truncated)?;
                        let _ = sects_bytes;
                        for s in 0..nsects {
                            let sat = cursor + 72 + s * 80;
                            let sectname = fixed_cstr(data.get(sat..sat + 16).ok_or(truncated)?);
                            let sect_segname =
                                fixed_cstr(data.get(sat + 16..sat + 32).ok_or(truncated)?);
                            let addr = u64_at(sat + 32).ok_or(truncated)?;
                            let size = u64_at(sat + 40).ok_or(truncated)?;
                            let offset = u64::from(u32_at(sat + 48).ok_or(truncated)?);
                            let sect_flags = u32_at(sat + 64).ok_or(truncated)?;

                            if sect_segname == "__TEXT" && sectname == "__eh_frame" && size > 0 {
                                eh_frame_section = Some((addr, size));
                            }
                            if executable
                                && size >= 4
                                && offset
                                    .checked_add(size)
                                    .is_some_and(|end| end <= data.len() as u64)
                            {
                                let range = CodeRange {
                                    address: addr,
                                    offset,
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
                offset: s.offset,
                size: s.file_size,
            }));
        }

        let preferred_load_addr = text_vmaddr
            .or(first_file_vmaddr)
            .or_else(|| segments.first().map(|s| s.address))
            .unwrap_or(0);

        let mut image = Self {
            data,
            format: Format::MachO,
            pointer_size: 8,
            segments,
            code_ranges,
            eh_frame_hdr: None,
            eh_frame_base: None,
            eh_fdes: Vec::new(),
            readonly_reloc,
            relocated: HashMap::default(),
            encrypted,
            has_pairip: false,
        };

        let mut relocated = HashMap::default();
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

        if let Some((eh_va, eh_size)) = eh_frame_section {
            let fdes = image.scan_eh_frame(eh_va, eh_size);
            if !fdes.is_empty() {
                image.eh_frame_base = Some(eh_va);
                image.eh_fdes = fdes;
            }
        }

        Ok(image)
    }

    /// Pointer size in bytes: `4` on 32-bit ARM, `8` on 64-bit AArch64 / ARM64.
    pub fn pointer_size(&self) -> u64 {
        self.pointer_size
    }

    /// Whether this image is a 32-bit binary (`pointer_size() == 4`).
    pub fn is_32bit(&self) -> bool {
        self.pointer_size == 4
    }

    /// Whether any dynamic relocation entries were decoded for this image.
    pub fn has_relocations(&self) -> bool {
        !self.relocated.is_empty()
    }

    /// Whether `address` has the ARM32 Thumb interworking bit (bit 0) set.
    pub fn is_thumb(&self, address: u64) -> bool {
        self.is_32bit() && (address & 1) != 0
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
        if self.is_32bit() {
            return false;
        }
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
    /// at runtime (non-writable segment, ELF `PT_GNU_RELRO`, or Mach-O `__DATA_CONST`).
    pub fn is_readonly(&self, address: u64, size: u64) -> bool {
        let Some(end) = address.checked_add(size) else {
            return false;
        };
        let in_relro = self.readonly_reloc.iter().any(|&(start, len)| {
            start
                .checked_add(len)
                .is_some_and(|rend| address >= start && end <= rend)
        });
        self.segments.iter().any(|s| {
            let seg_end = s.address.saturating_add(s.file_size);
            address >= s.address && end <= seg_end && (!s.writable || in_relro)
        })
    }

    /// Executable loaded code ranges as (address, file offset, size).
    pub fn executable_segments(&self) -> Vec<(u64, u64, u64)> {
        self.code_ranges
            .iter()
            .map(|range| (range.address, range.offset, range.size))
            .collect()
    }

    pub fn is_code(&self, address: u64) -> bool {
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
    pub fn code_end(&self, address: u64) -> Option<u64> {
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
    pub fn is_encrypted(&self) -> bool {
        self.encrypted.is_some()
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

    pub fn u32_at(&self, address: u64) -> Option<u32> {
        Some(u32::from_le_bytes(self.bytes(address, 4)?.try_into().ok()?))
    }

    pub fn u64_at(&self, address: u64) -> Option<u64> {
        Some(u64::from_le_bytes(self.bytes(address, 8)?.try_into().ok()?))
    }

    /// Reads a pointer-sized word (4 bytes on 32-bit, 8 bytes on 64-bit).
    pub fn word_at(&self, address: u64) -> Option<u64> {
        if self.is_32bit() {
            self.u32_at(address).map(u64::from)
        } else {
            self.u64_at(address)
        }
    }

    /// The pointer stored at `address` once the library is loaded at bias zero.
    pub fn pointer(&self, address: u64) -> Option<u64> {
        match self.relocated.get(&address) {
            Some(value) => *value,
            None => self.word_at(address),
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

    /// The defined symbols of the dynamic symbol table (ELF) or `LC_SYMTAB` (Mach-O):
    /// (name, address). On Mach-O, a single leading `_` is stripped so C/IL2CPP symbol
    /// names match ELF conventions.
    pub fn dynamic_symbols(&self) -> Vec<(&'a str, u64)> {
        if self.format == Format::MachO {
            return self.macho_symbols();
        }
        if self.is_32bit() {
            return self.elf32_dynamic_symbols();
        }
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

    fn elf32_dynamic_symbols(&self) -> Vec<(&'a str, u64)> {
        let data = self.data;
        let u16_at = |at: usize| Some(u16::from_le_bytes(data.get(at..at + 2)?.try_into().ok()?));
        let u32_at = |at: usize| Some(u32::from_le_bytes(data.get(at..at + 4)?.try_into().ok()?));
        let section = |index: usize| -> Option<(u32, usize, usize, u32)> {
            let table = u32_at(0x20)? as usize;
            let size = usize::from(u16_at(0x2e)?);
            if table == 0 || size < 40 {
                return None;
            }
            let at = table.checked_add(index.checked_mul(size)?)?;
            Some((
                u32_at(at + 4)?,
                u32_at(at + 16)? as usize,
                u32_at(at + 20)? as usize,
                u32_at(at + 24)?,
            ))
        };
        let count = u16_at(0x30).map_or(0, usize::from);
        let mut out = Vec::new();
        for index in 0..count {
            let Some((kind, offset, size, link)) = section(index) else {
                continue;
            };
            if kind != SHT_DYNSYM {
                continue;
            }
            let Some((_, strings, strings_size, _)) = section(link as usize) else {
                continue;
            };
            let Some(end_off) = offset.checked_add(size) else {
                continue;
            };
            for entry in (offset..end_off).step_by(16) {
                let (Some(name), Some(value), Some(&info), Some(shndx)) = (
                    u32_at(entry),
                    u32_at(entry + 4),
                    data.get(entry + 12),
                    u16_at(entry + 14),
                ) else {
                    continue;
                };
                if shndx == 0 || value == 0 || name as usize >= strings_size {
                    continue;
                }
                let addr = if (info & 0xf) == 2 {
                    u64::from(value & !1)
                } else {
                    u64::from(value)
                };
                if addr == 0 {
                    continue;
                }
                let start = strings + name as usize;
                let Some(bytes) = data.get(start..strings + strings_size) else {
                    continue;
                };
                let end = bytes.iter().position(|&b| b == 0).unwrap_or(bytes.len());
                if let Ok(text) = std::str::from_utf8(&bytes[..end]) {
                    out.push((text, addr));
                }
            }
        }
        out
    }

    fn macho_symtab(&self) -> Option<(usize, usize, usize, usize)> {
        let data = self.data;
        let u32_at = |at: usize| Some(u32::from_le_bytes(data.get(at..at + 4)?.try_into().ok()?));
        let ncmds = u32_at(16)? as usize;
        let sizeofcmds = u32_at(20)? as usize;
        let cmds_end = 32usize.checked_add(sizeofcmds)?.min(data.len());
        let mut cursor = 32usize;
        for _ in 0..ncmds {
            if cursor + 8 > cmds_end {
                break;
            }
            let cmd = u32_at(cursor)?;
            let cmdsize = u32_at(cursor + 4)? as usize;
            let next = cursor.checked_add(cmdsize)?;
            if cmdsize < 8 || next > cmds_end {
                break;
            }
            if cmd == LC_SYMTAB && cmdsize >= 24 {
                let symoff = u32_at(cursor + 8)? as usize;
                let nsyms = u32_at(cursor + 12)? as usize;
                let stroff = u32_at(cursor + 16)? as usize;
                let strsize = u32_at(cursor + 20)? as usize;
                return Some((symoff, nsyms, stroff, strsize));
            }
            cursor = next;
        }
        None
    }

    fn macho_symbols(&self) -> Vec<(&'a str, u64)> {
        let Some((symoff, nsyms, stroff, strsize)) = self.macho_symtab() else {
            return Vec::new();
        };
        let data = self.data;
        let Some(strtab) = stroff
            .checked_add(strsize)
            .and_then(|end| data.get(stroff..end))
        else {
            return Vec::new();
        };
        let u32_at = |at: usize| Some(u32::from_le_bytes(data.get(at..at + 4)?.try_into().ok()?));
        let u64_at = |at: usize| Some(u64::from_le_bytes(data.get(at..at + 8)?.try_into().ok()?));
        let mut out = Vec::new();
        for index in 0..nsyms {
            let Some(entry) = index
                .checked_mul(16)
                .and_then(|delta| symoff.checked_add(delta))
            else {
                break;
            };
            let (Some(n_strx), Some(&n_type), Some(n_value)) =
                (u32_at(entry), data.get(entry + 4), u64_at(entry + 8))
            else {
                break;
            };
            if (n_type & N_STAB) != 0 || (n_type & N_TYPE) != N_SECT || n_value == 0 {
                continue;
            }
            let Some(bytes) = strtab.get(n_strx as usize..) else {
                continue;
            };
            let end = bytes.iter().position(|&b| b == 0).unwrap_or(bytes.len());
            if let Ok(text) = std::str::from_utf8(&bytes[..end]) {
                let name = text.strip_prefix('_').unwrap_or(text);
                if !name.is_empty() {
                    out.push((name, n_value));
                }
            }
        }
        out
    }

    fn macho_stub_symbols(&self) -> Vec<(&'a str, u64)> {
        let Some((symoff, nsyms, stroff, strsize)) = self.macho_symtab() else {
            return Vec::new();
        };
        let data = self.data;
        let Some(strtab) = stroff
            .checked_add(strsize)
            .and_then(|end| data.get(stroff..end))
        else {
            return Vec::new();
        };
        let u32_at = |at: usize| Some(u32::from_le_bytes(data.get(at..at + 4)?.try_into().ok()?));
        let u64_at = |at: usize| Some(u64::from_le_bytes(data.get(at..at + 8)?.try_into().ok()?));
        let (Some(ncmds), Some(sizeofcmds)) = (u32_at(16), u32_at(20)) else {
            return Vec::new();
        };
        let Some(cmds_end) = 32usize
            .checked_add(sizeofcmds as usize)
            .filter(|&end| end <= data.len())
        else {
            return Vec::new();
        };

        let mut indirect_table = None;
        let mut stub_sections: Vec<(u64, u64, u32, u32)> = Vec::new();
        let mut cursor = 32usize;
        for _ in 0..ncmds {
            if cursor + 8 > cmds_end {
                break;
            }
            let (Some(cmd), Some(cmdsize)) = (u32_at(cursor), u32_at(cursor + 4)) else {
                break;
            };
            let cmdsize = cmdsize as usize;
            let Some(next) = cursor
                .checked_add(cmdsize)
                .filter(|&end| cmdsize >= 8 && end <= cmds_end)
            else {
                break;
            };
            match cmd {
                LC_DYSYMTAB if cmdsize >= 80 => {
                    if let (Some(off), Some(count)) = (u32_at(cursor + 56), u32_at(cursor + 60)) {
                        indirect_table = Some((off as usize, count as usize));
                    }
                }
                LC_SEGMENT_64 if cmdsize >= 72 => {
                    if let Some(nsects) = u32_at(cursor + 64).map(|n| n as usize) {
                        for s in 0..nsects {
                            let Some(sat) = s
                                .checked_mul(80)
                                .and_then(|d| cursor.checked_add(72)?.checked_add(d))
                            else {
                                break;
                            };
                            if sat + 80 > next {
                                break;
                            }
                            let (Some(addr), Some(size), Some(flags), Some(res1), Some(res2)) = (
                                u64_at(sat + 32),
                                u64_at(sat + 40),
                                u32_at(sat + 64),
                                u32_at(sat + 68),
                                u32_at(sat + 72),
                            ) else {
                                break;
                            };
                            if (flags & 0xff) == S_SYMBOL_STUBS
                                && res2 > 0
                                && size >= u64::from(res2)
                            {
                                stub_sections.push((addr, size, res1, res2));
                            }
                        }
                    }
                }
                _ => {}
            }
            cursor = next;
        }

        let Some((indirect_off, nindirect)) = indirect_table else {
            return Vec::new();
        };
        let mut out = Vec::new();
        for (addr, size, first_indirect, stub_size) in stub_sections {
            let count = size / u64::from(stub_size);
            for i in 0..count {
                let Some(idx) = (first_indirect as usize).checked_add(i as usize) else {
                    break;
                };
                if idx >= nindirect {
                    break;
                }
                let Some(sym_idx) = idx
                    .checked_mul(4)
                    .and_then(|d| indirect_off.checked_add(d))
                    .and_then(u32_at)
                else {
                    break;
                };
                if (sym_idx & (INDIRECT_SYMBOL_LOCAL | INDIRECT_SYMBOL_ABS)) != 0 {
                    continue;
                }
                if (sym_idx as usize) >= nsyms {
                    continue;
                }
                let Some(n_strx) = (sym_idx as usize)
                    .checked_mul(16)
                    .and_then(|d| symoff.checked_add(d))
                    .and_then(u32_at)
                else {
                    continue;
                };
                let Some(bytes) = strtab.get(n_strx as usize..) else {
                    continue;
                };
                let end = bytes.iter().position(|&b| b == 0).unwrap_or(bytes.len());
                if let Ok(text) = std::str::from_utf8(&bytes[..end]) {
                    let name = text.strip_prefix('_').unwrap_or(text);
                    if !name.is_empty() {
                        out.push((name, addr + i * u64::from(stub_size)));
                    }
                }
            }
        }
        out
    }

    /// Imported symbols reached through AArch64/ARM32 PLT stubs (ELF) or `__stubs` (Mach-O):
    /// (name, stub_address).
    pub fn plt_symbols(&self) -> Vec<(&'a str, u64)> {
        if self.format == Format::MachO {
            return self.macho_stub_symbols();
        }
        if self.is_32bit() {
            return self.elf32_plt_symbols();
        }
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

    fn elf32_plt_symbols(&self) -> Vec<(&'a str, u64)> {
        let data = self.data;
        let u16_at = |at: usize| Some(u16::from_le_bytes(data.get(at..at + 2)?.try_into().ok()?));
        let u32_at = |at: usize| Some(u32::from_le_bytes(data.get(at..at + 4)?.try_into().ok()?));
        let section = |index: usize| -> Option<(u32, u32, u32, u64, usize, usize, u32)> {
            let table = u32_at(0x20)? as usize;
            let size = usize::from(u16_at(0x2e)?);
            if table == 0 || size < 40 {
                return None;
            }
            let at = table.checked_add(index.checked_mul(size)?)?;
            Some((
                u32_at(at)?,
                u32_at(at + 4)?,
                u32_at(at + 8)?,
                u64::from(u32_at(at + 12)?),
                u32_at(at + 16)? as usize,
                u32_at(at + 20)? as usize,
                u32_at(at + 24)?,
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
        let count = u16_at(0x30).map_or(0, usize::from);
        let shstrndx = u16_at(0x32).map(usize::from);
        let shstr = shstrndx
            .and_then(section)
            .map(|(_, _, _, _, off, sz, _)| (off, sz));

        // Build GOT slot -> symbol name from SHT_REL / SHT_RELA R_ARM_JUMP_SLOT entries.
        let mut jump_slots: HashMap<u64, &'a str> = HashMap::default();
        for index in 0..count {
            let Some((_, kind, _, _, offset, size, link)) = section(index) else {
                continue;
            };
            let entry_size = match kind {
                SHT_REL => REL32_SIZE,
                SHT_RELA => RELA32_SIZE,
                _ => continue,
            };
            let Some((_, sym_kind, _, _, sym_off, sym_size, str_link)) = section(link as usize)
            else {
                continue;
            };
            if sym_kind != SHT_DYNSYM {
                continue;
            }
            let Some((_, _, _, _, str_off, str_size, _)) = section(str_link as usize) else {
                continue;
            };
            let Some(end_off) = offset.checked_add(size) else {
                continue;
            };
            for entry in (offset..end_off).step_by(entry_size) {
                let (Some(r_offset), Some(r_info)) = (u32_at(entry), u32_at(entry + 4)) else {
                    continue;
                };
                if u64::from(r_info & 0xff) != R_ARM_JUMP_SLOT {
                    continue;
                }
                let sym_idx = (r_info >> 8) as usize;
                let Some(sym_at) = sym_off.checked_add(sym_idx.saturating_mul(16)) else {
                    continue;
                };
                if sym_at + 16 > sym_off + sym_size {
                    continue;
                }
                if let Some(name_off) = u32_at(sym_at)
                    && let Some(name) = read_cstr(str_off, str_size, name_off as usize)
                {
                    jump_slots.insert(u64::from(r_offset), name);
                }
            }
        }
        if jump_slots.is_empty() {
            return Vec::new();
        }

        let arm_mod_imm =
            |w: u32| -> u64 { u64::from((w & 0xff).rotate_right(((w >> 8) & 0xf) * 2)) };
        let mut out = Vec::new();
        for index in 0..count {
            let Some((name_off, kind, flags, addr, _, size, _)) = section(index) else {
                continue;
            };
            if kind != SHT_PROGBITS || u64::from(flags) & SHF_EXECINSTR == 0 || size < 12 {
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
            while delta + 12 <= size as u64 {
                let at = addr + delta;
                if let (Some(w0), Some(w1), Some(w2)) =
                    (self.u32_at(at), self.u32_at(at + 4), self.u32_at(at + 8))
                {
                    let step0 = match w0 & 0xffff_f000 {
                        0xe28f_c000 => Some(at.wrapping_add(8).wrapping_add(arm_mod_imm(w0))),
                        0xe24f_c000 => Some(at.wrapping_add(8).wrapping_sub(arm_mod_imm(w0))),
                        _ => None,
                    };
                    let step1 = step0.and_then(|v| match w1 & 0xffff_f000 {
                        0xe28c_c000 => Some(v.wrapping_add(arm_mod_imm(w1))),
                        0xe24c_c000 => Some(v.wrapping_sub(arm_mod_imm(w1))),
                        _ => None,
                    });
                    let got = step1.and_then(|v| match w2 & 0xffff_f000 {
                        0xe5bc_f000 => Some(v.wrapping_add(u64::from(w2 & 0xfff)) & 0xffff_ffff),
                        0xe53c_f000 => Some(v.wrapping_sub(u64::from(w2 & 0xfff)) & 0xffff_ffff),
                        _ => None,
                    });
                    if let Some(got) = got
                        && let Some(&sym) = jump_slots.get(&got)
                    {
                        out.push((sym, at));
                        delta += 12;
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

    /// The start of every function listed in `.eh_frame_hdr` (ELF) or `__TEXT,__eh_frame` (Mach-O).
    pub fn eh_function_starts(&self) -> Vec<u64> {
        if let Some((eh_va, _)) = self.eh_frame_hdr {
            let list = || -> Option<Vec<u64>> {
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
            return list().unwrap_or_default();
        }
        self.eh_fdes.iter().map(|&(pc, _, _)| pc).collect()
    }

    /// Scans a Mach-O `__TEXT,__eh_frame` section into a sorted `(pc_begin, pc_end, fde_va)` table.
    fn scan_eh_frame(&self, eh_va: u64, eh_size: u64) -> Vec<(u64, u64, u64)> {
        let Some(end) = eh_va.checked_add(eh_size) else {
            return Vec::new();
        };
        let mut fdes = Vec::new();
        let mut cur = eh_va;
        while cur + 8 <= end {
            let Some(len) = self.u32_at(cur) else {
                break;
            };
            if len == 0 || len == u32::MAX {
                break;
            }
            let Some(next) = cur
                .checked_add(4)
                .and_then(|v| v.checked_add(u64::from(len)))
            else {
                break;
            };
            if next > end {
                break;
            }
            if let Some(cie_id) = self.u32_at(cur + 4)
                && cie_id != 0
                && let Some(info) = self.parse_eh_fde(cur, eh_va, None)
            {
                fdes.push((info.pc_begin, info.pc_end, cur));
            }
            cur = next;
        }
        fdes.sort_unstable_by_key(|&(pc_begin, _, _)| pc_begin);
        fdes
    }

    /// Parses the `.eh_frame_hdr` / `.eh_frame` FDE and `.gcc_except_table`
    /// LSDA for the function containing `address`.
    pub fn eh_info(&self, address: u64) -> Option<EhInfo> {
        if let Some((eh_va, _eh_sz)) = self.eh_frame_hdr {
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
            return self.parse_eh_fde(fde_va, eh_va, Some(address));
        }

        let eh_base = self.eh_frame_base?;
        if self.eh_fdes.is_empty() {
            return None;
        }
        let idx = self
            .eh_fdes
            .partition_point(|&(pc_begin, _, _)| pc_begin <= address);
        if idx == 0 {
            return None;
        }
        let (pc_begin, pc_end, fde_va) = self.eh_fdes[idx - 1];
        if address < pc_begin || address >= pc_end {
            return None;
        }
        self.parse_eh_fde(fde_va, eh_base, Some(address))
    }

    fn parse_eh_fde(&self, fde_va: u64, eh_va: u64, address: Option<u64>) -> Option<EhInfo> {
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
        if let Some(addr) = address
            && (addr < pc_begin || addr >= pc_end)
        {
            return None;
        }
        if address.is_none() {
            return Some(EhInfo {
                pc_begin,
                pc_end,
                sites: Vec::new(),
                unwind_only: Vec::new(),
            });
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
                let first_filter = |action: u64| -> i64 {
                    let mut at = cs_end.wrapping_add(action).wrapping_sub(1);
                    for _ in 0..64 {
                        let Some((filter, next)) = self.read_sleb(at) else {
                            return 0;
                        };
                        if filter > 0 {
                            return filter;
                        }
                        let Some((d, _)) = self.read_sleb(next) else {
                            return 0;
                        };
                        if d == 0 {
                            return 0;
                        }
                        at = next.wrapping_add_signed(d);
                    }
                    0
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
                            filter: if cs_act == 0 { 0 } else { first_filter(cs_act) },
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
fn extract_macho_arm64_slice(data: &[u8]) -> Result<&[u8]> {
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

    fn test_image(data: &[u8], eh_frame_hdr: Option<(u64, u64)>) -> Image<'_> {
        Image {
            data,
            format: Format::Elf,
            pointer_size: 8,
            segments: vec![Segment {
                address: 0x1000,
                offset: 0,
                file_size: data.len() as u64,
                writable: false,
                executable: true,
            }],
            code_ranges: vec![CodeRange {
                address: 0x1000,
                offset: 0,
                size: data.len() as u64,
            }],
            eh_frame_hdr,
            eh_frame_base: None,
            eh_fdes: Vec::new(),
            readonly_reloc: Vec::new(),
            relocated: HashMap::default(),
            encrypted: None,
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
                    filter: 0,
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

    struct MachoSectSpec<'a> {
        sectname: &'a str,
        segname: &'a str,
        addr: u64,
        size: u64,
        offset: u32,
        flags: u32,
        reserved1: u32,
        reserved2: u32,
    }

    struct MachoSegSpec<'a> {
        segname: &'a str,
        vmaddr: u64,
        vmsize: u64,
        fileoff: u64,
        filesize: u64,
        initprot: u32,
        flags: u32,
        sections: Vec<MachoSectSpec<'a>>,
    }

    fn write_fixed16(buf: &mut [u8], name: &str) {
        let bytes = name.as_bytes();
        let n = bytes.len().min(16);
        buf[..n].copy_from_slice(&bytes[..n]);
    }

    fn build_macho_header_and_cmds(
        cputype: u32,
        segments: &[MachoSegSpec<'_>],
        extra_cmds: &[Vec<u8>],
        total_size: usize,
    ) -> Vec<u8> {
        let mut cmds = Vec::new();
        let mut ncmds = 0u32;
        for seg in segments {
            let cmdsize = (72 + seg.sections.len() * 80) as u32;
            let mut cmd = vec![0u8; cmdsize as usize];
            cmd[0..4].copy_from_slice(&LC_SEGMENT_64.to_le_bytes());
            cmd[4..8].copy_from_slice(&cmdsize.to_le_bytes());
            write_fixed16(&mut cmd[8..24], seg.segname);
            cmd[24..32].copy_from_slice(&seg.vmaddr.to_le_bytes());
            cmd[32..40].copy_from_slice(&seg.vmsize.to_le_bytes());
            cmd[40..48].copy_from_slice(&seg.fileoff.to_le_bytes());
            cmd[48..56].copy_from_slice(&seg.filesize.to_le_bytes());
            cmd[56..60].copy_from_slice(&seg.initprot.to_le_bytes());
            cmd[60..64].copy_from_slice(&seg.initprot.to_le_bytes());
            cmd[64..68].copy_from_slice(&(seg.sections.len() as u32).to_le_bytes());
            cmd[68..72].copy_from_slice(&seg.flags.to_le_bytes());
            for (i, sect) in seg.sections.iter().enumerate() {
                let s = &mut cmd[72 + i * 80..72 + (i + 1) * 80];
                write_fixed16(&mut s[0..16], sect.sectname);
                write_fixed16(&mut s[16..32], sect.segname);
                s[32..40].copy_from_slice(&sect.addr.to_le_bytes());
                s[40..48].copy_from_slice(&sect.size.to_le_bytes());
                s[48..52].copy_from_slice(&sect.offset.to_le_bytes());
                s[64..68].copy_from_slice(&sect.flags.to_le_bytes());
                s[68..72].copy_from_slice(&sect.reserved1.to_le_bytes());
                s[72..76].copy_from_slice(&sect.reserved2.to_le_bytes());
            }
            cmds.extend_from_slice(&cmd);
            ncmds += 1;
        }
        for cmd in extra_cmds {
            cmds.extend_from_slice(cmd);
            ncmds += 1;
        }
        let mut out = vec![0u8; total_size];
        out[0..4].copy_from_slice(&MH_MAGIC_64.to_le_bytes());
        out[4..8].copy_from_slice(&cputype.to_le_bytes());
        out[12..16].copy_from_slice(&6u32.to_le_bytes()); // MH_DYLIB
        out[16..20].copy_from_slice(&ncmds.to_le_bytes());
        out[20..24].copy_from_slice(&(cmds.len() as u32).to_le_bytes());
        out[32..32 + cmds.len()].copy_from_slice(&cmds);
        out
    }

    fn build_chained_fixups_blob(
        seg_count: usize,
        seg_entries: &[(usize, u16, u16, u64, Vec<u16>)],
    ) -> Vec<u8> {
        let mut blob = vec![0u8; 28]; // dyld_chained_fixups_header
        blob[4..8].copy_from_slice(&28u32.to_le_bytes()); // starts_offset = 28

        let starts_pos = blob.len();
        blob.extend_from_slice(&(seg_count as u32).to_le_bytes());
        blob.resize(starts_pos + 4 + seg_count * 4, 0);

        for (seg_idx, page_size, pointer_format, segment_offset, page_starts) in seg_entries {
            while blob.len() % 4 != 0 {
                blob.push(0);
            }
            let rel_off = (blob.len() - starts_pos) as u32;
            blob[starts_pos + 4 + seg_idx * 4..starts_pos + 8 + seg_idx * 4]
                .copy_from_slice(&rel_off.to_le_bytes());
            let seg_info_size = (22 + page_starts.len() * 2) as u32;
            blob.extend_from_slice(&seg_info_size.to_le_bytes());
            blob.extend_from_slice(&page_size.to_le_bytes());
            blob.extend_from_slice(&pointer_format.to_le_bytes());
            blob.extend_from_slice(&segment_offset.to_le_bytes());
            blob.extend_from_slice(&0u32.to_le_bytes()); // max_valid_pointer
            blob.extend_from_slice(&(page_starts.len() as u16).to_le_bytes());
            for &ps in page_starts {
                blob.extend_from_slice(&ps.to_le_bytes());
            }
        }
        blob
    }

    fn linkedit_cmd(cmd: u32, off: u32, size: u32) -> Vec<u8> {
        let mut out = vec![0u8; 16];
        out[0..4].copy_from_slice(&cmd.to_le_bytes());
        out[4..8].copy_from_slice(&16u32.to_le_bytes());
        out[8..12].copy_from_slice(&off.to_le_bytes());
        out[12..16].copy_from_slice(&size.to_le_bytes());
        out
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

    #[test]
    fn macho_chained_fixups_decodes_all_pointer_formats_symbols_code_and_eh() {
        const TEXT_VA: u64 = 0x1_0000_0000;
        const DATA_CONST_VA: u64 = TEXT_VA + 0x4000;
        const DATA_VA: u64 = TEXT_VA + 0x8000;
        const LINKEDIT_VA: u64 = TEXT_VA + 0xc000;

        // __TEXT sections: __text (0x1000..0x1100), il2cpp (0x1100..0x1200),
        // __stubs (0x1200..0x1218), __cstring (0x1300..0x1340), __eh_frame (0x1400..0x1500)
        // __DATA_CONST (0x4000..0x8000): DYLD_CHAINED_PTR_64_OFFSET chain
        // __DATA (0x8000..0xc000): DYLD_CHAINED_PTR_ARM64E_USERLAND chain (page 0)
        let fixups_blob = build_chained_fixups_blob(
            5,
            &[
                // seg 2 (__DATA_CONST), page 0 starts at 0x0000, format DYLD_CHAINED_PTR_64_OFFSET
                (2, 0x4000, DYLD_CHAINED_PTR_64_OFFSET, 0x4000, vec![0x0000]),
                // seg 3 (__DATA), page 0 starts at 0x0000, format DYLD_CHAINED_PTR_ARM64E_USERLAND
                (
                    3,
                    0x4000,
                    DYLD_CHAINED_PTR_ARM64E_USERLAND,
                    0x8000,
                    vec![0x0000],
                ),
            ],
        );

        let fixups_off = 0xc000usize;
        let symtab_off = 0xc200usize;
        let strtab_off = 0xc300usize;
        let indirect_off = 0xc400usize;

        let mut symtab_cmd = vec![0u8; 24];
        symtab_cmd[0..4].copy_from_slice(&LC_SYMTAB.to_le_bytes());
        symtab_cmd[4..8].copy_from_slice(&24u32.to_le_bytes());
        symtab_cmd[8..12].copy_from_slice(&(symtab_off as u32).to_le_bytes());
        symtab_cmd[12..16].copy_from_slice(&4u32.to_le_bytes()); // 4 symbols
        symtab_cmd[16..20].copy_from_slice(&(strtab_off as u32).to_le_bytes());
        symtab_cmd[20..24].copy_from_slice(&0x100u32.to_le_bytes());

        let mut dysymtab_cmd = vec![0u8; 80];
        dysymtab_cmd[0..4].copy_from_slice(&LC_DYSYMTAB.to_le_bytes());
        dysymtab_cmd[4..8].copy_from_slice(&80u32.to_le_bytes());
        dysymtab_cmd[56..60].copy_from_slice(&(indirect_off as u32).to_le_bytes());
        dysymtab_cmd[60..64].copy_from_slice(&2u32.to_le_bytes());

        let segments = vec![
            MachoSegSpec {
                segname: "__PAGEZERO",
                vmaddr: 0,
                vmsize: TEXT_VA,
                fileoff: 0,
                filesize: 0,
                initprot: 0,
                flags: 0,
                sections: vec![],
            },
            MachoSegSpec {
                segname: "__TEXT",
                vmaddr: TEXT_VA,
                vmsize: 0x4000,
                fileoff: 0,
                filesize: 0x4000,
                initprot: 1 | VM_PROT_EXECUTE,
                flags: 0,
                sections: vec![
                    MachoSectSpec {
                        sectname: "__text",
                        segname: "__TEXT",
                        addr: TEXT_VA + 0x1000,
                        size: 0x100,
                        offset: 0x1000,
                        flags: S_ATTR_PURE_INSTRUCTIONS,
                        reserved1: 0,
                        reserved2: 0,
                    },
                    MachoSectSpec {
                        sectname: "il2cpp",
                        segname: "__TEXT",
                        addr: TEXT_VA + 0x1100,
                        size: 0x100,
                        offset: 0x1100,
                        flags: S_ATTR_PURE_INSTRUCTIONS,
                        reserved1: 0,
                        reserved2: 0,
                    },
                    MachoSectSpec {
                        sectname: "__stubs",
                        segname: "__TEXT",
                        addr: TEXT_VA + 0x1200,
                        size: 24,
                        offset: 0x1200,
                        flags: S_SYMBOL_STUBS | S_ATTR_PURE_INSTRUCTIONS,
                        reserved1: 0,
                        reserved2: 12,
                    },
                    MachoSectSpec {
                        sectname: "__cstring",
                        segname: "__TEXT",
                        addr: TEXT_VA + 0x1300,
                        size: 0x40,
                        offset: 0x1300,
                        flags: 0,
                        reserved1: 0,
                        reserved2: 0,
                    },
                    MachoSectSpec {
                        sectname: "__eh_frame",
                        segname: "__TEXT",
                        addr: TEXT_VA + 0x1400,
                        size: 0x40,
                        offset: 0x1400,
                        flags: 0,
                        reserved1: 0,
                        reserved2: 0,
                    },
                ],
            },
            MachoSegSpec {
                segname: "__DATA_CONST",
                vmaddr: DATA_CONST_VA,
                vmsize: 0x4000,
                fileoff: 0x4000,
                filesize: 0x4000,
                initprot: 1 | VM_PROT_WRITE,
                flags: SG_READ_ONLY,
                sections: vec![],
            },
            MachoSegSpec {
                segname: "__DATA",
                vmaddr: DATA_VA,
                vmsize: 0x4000,
                fileoff: 0x8000,
                filesize: 0x4000,
                initprot: 1 | VM_PROT_WRITE,
                flags: 0,
                sections: vec![],
            },
            MachoSegSpec {
                segname: "__LINKEDIT",
                vmaddr: LINKEDIT_VA,
                vmsize: 0x4000,
                fileoff: 0xc000,
                filesize: 0x1000,
                initprot: 1,
                flags: 0,
                sections: vec![],
            },
        ];

        let mut bytes = build_macho_header_and_cmds(
            CPU_TYPE_ARM64,
            &segments,
            &[
                linkedit_cmd(
                    LC_DYLD_CHAINED_FIXUPS,
                    fixups_off as u32,
                    fixups_blob.len() as u32,
                ),
                symtab_cmd,
                dysymtab_cmd,
            ],
            0xd000,
        );

        bytes[0x1300..0x1314].copy_from_slice(b"Assembly-CSharp.dll\0");

        // Write __eh_frame at 0x1400 (VA TEXT_VA + 0x1400): CIE + FDE for [TEXT_VA+0x1100, TEXT_VA+0x1140)
        // with LSDA at TEXT_VA + 0x1460 (in __TEXT)
        let put_u32 = |b: &mut [u8], off: usize, v: u32| {
            b[off..off + 4].copy_from_slice(&v.to_le_bytes());
        };
        put_u32(&mut bytes, 0x1400, 20); // CIE length -> ends at 0x1418
        put_u32(&mut bytes, 0x1404, 0); // cie_id = 0
        bytes[0x1408] = 1; // version 1
        bytes[0x1409..0x140e].copy_from_slice(b"zPLR\0");
        bytes[0x140e] = 4; // code_alignment_factor
        bytes[0x140f] = 0x78; // data_alignment_factor = -8
        bytes[0x1410] = 30; // return_address_register
        bytes[0x1411] = 7; // aug len
        bytes[0x1412] = 0x1b; // P encoding: pcrel sdata4
        put_u32(&mut bytes, 0x1413, 0);
        bytes[0x1417] = 0x1b; // L encoding
        bytes[0x1418] = 0x1b; // R encoding -> note: adjust CIE length to 24 so FDE starts at 0x141c
        put_u32(&mut bytes, 0x1400, 24);
        // FDE at 0x141c (VA TEXT_VA + 0x141c)
        put_u32(&mut bytes, 0x141c, 24); // FDE length -> ends at 0x1438
        put_u32(&mut bytes, 0x1420, 0x20); // cie_delta = 0x1420 - 0x1400
        // pc_begin at 0x1424: pcrel to TEXT_VA + 0x1100 -> -0x324
        put_u32(&mut bytes, 0x1424, (-0x324i32) as u32);
        put_u32(&mut bytes, 0x1428, 0x40); // pc_range = 0x40
        bytes[0x142c] = 4; // aug len
        // lsda at 0x142d: pcrel to TEXT_VA + 0x1460 -> +0x33
        put_u32(&mut bytes, 0x142d, 0x33);
        // LSDA at 0x1460: 1 landing pad at +0x20 (TEXT_VA + 0x1120)
        bytes[0x1460] = 0xff;
        bytes[0x1461] = 0xff;
        bytes[0x1462] = 0x01;
        bytes[0x1463] = 4;
        bytes[0x1464..0x1468].copy_from_slice(&[0x00, 0x10, 0x20, 0x01]);

        // __DATA_CONST (0x4000): DYLD_CHAINED_PTR_64_OFFSET chain (stride 4):
        // - slot 0x4000: rebase to offset 0x1300 (TEXT_VA + 0x1300), next = 2 (+8 bytes -> 0x4008)
        // - slot 0x4008: bind (bit 63 = 1), ordinal = 1, next = 4 (+16 bytes -> 0x4018)
        // - slot 0x4010: raw count word = 42 (unrelocated!)
        // - slot 0x4018: rebase to offset 0x1100 (TEXT_VA + 0x1100), next = 0 (end)
        let p0: u64 = 0x1300 | (2u64 << 51);
        let p1: u64 = (1u64 << 63) | (4u64 << 51) | 1;
        let raw_count: u64 = 42;
        let p2: u64 = 0x1100;
        bytes[0x4000..0x4008].copy_from_slice(&p0.to_le_bytes());
        bytes[0x4008..0x4010].copy_from_slice(&p1.to_le_bytes());
        bytes[0x4010..0x4018].copy_from_slice(&raw_count.to_le_bytes());
        bytes[0x4018..0x4020].copy_from_slice(&p2.to_le_bytes());

        // __DATA (0x8000): DYLD_CHAINED_PTR_ARM64E_USERLAND chain (stride 8):
        // - slot 0x8000: auth rebase (auth=1, bind=0), diversity=0x1234, target offset 0x1120, next=1 (+8 -> 0x8008)
        // - slot 0x8008: non-auth rebase (auth=0, bind=0), target offset 0x1300, next=2 (+16 -> 0x8018)
        // - slot 0x8010: raw word = 42 (unrelocated!)
        // - slot 0x8018: auth bind (auth=1, bind=1), next=0 (end)
        let a0: u64 = (1u64 << 63) | (1u64 << 51) | (0x1234u64 << 32) | 0x1120;
        let a1: u64 = (2u64 << 51) | 0x1300;
        let a2: u64 = (1u64 << 63) | (1u64 << 62) | 3;
        bytes[0x8000..0x8008].copy_from_slice(&a0.to_le_bytes());
        bytes[0x8008..0x8010].copy_from_slice(&a1.to_le_bytes());
        bytes[0x8010..0x8018].copy_from_slice(&raw_count.to_le_bytes());
        bytes[0x8018..0x8020].copy_from_slice(&a2.to_le_bytes());

        // Write chained fixups payload
        bytes[fixups_off..fixups_off + fixups_blob.len()].copy_from_slice(&fixups_blob);

        // Write string table and 4 nlist_64 symbols (2 defined, 2 undefined for stubs)
        let strtab = b"\0_il2cpp_object_new\0___cxa_throw\0_sinf\0_abort\0";
        bytes[strtab_off..strtab_off + strtab.len()].copy_from_slice(strtab);
        let syms: [(u32, u8, u64); 4] = [
            (1, N_SECT | 1, TEXT_VA + 0x1010),  // _il2cpp_object_new
            (20, N_SECT | 1, TEXT_VA + 0x1040), // ___cxa_throw
            (33, 1, 0),                         // _sinf (undef)
            (39, 1, 0),                         // _abort (undef)
        ];
        for (i, &(strx, n_type, value)) in syms.iter().enumerate() {
            let at = symtab_off + i * 16;
            bytes[at..at + 4].copy_from_slice(&strx.to_le_bytes());
            bytes[at + 4] = n_type;
            bytes[at + 5] = if (n_type & N_TYPE) == N_SECT { 1 } else { 0 };
            bytes[at + 8..at + 16].copy_from_slice(&value.to_le_bytes());
        }
        // Indirect symbol table for __stubs: indices 2 (_sinf) and 3 (_abort)
        put_u32(&mut bytes, indirect_off, 2);
        put_u32(&mut bytes, indirect_off + 4, 3);

        let image = Image::parse(&bytes).expect("Mach-O parses");

        // Chained fixup pointer decoding: DYLD_CHAINED_PTR_64_OFFSET
        assert!(image.is_relocated(DATA_CONST_VA));
        assert_eq!(image.pointer(DATA_CONST_VA), Some(TEXT_VA + 0x1300));
        assert_eq!(
            image.c_string(image.pointer(DATA_CONST_VA).unwrap()),
            Some("Assembly-CSharp.dll")
        );
        assert!(image.is_relocated(DATA_CONST_VA + 8));
        assert_eq!(image.pointer(DATA_CONST_VA + 8), None); // bind
        assert!(!image.is_relocated(DATA_CONST_VA + 0x10));
        assert_eq!(image.pointer(DATA_CONST_VA + 0x10), Some(42));
        assert_eq!(image.pointer(DATA_CONST_VA + 0x18), Some(TEXT_VA + 0x1100));

        // Chained fixup pointer decoding: DYLD_CHAINED_PTR_ARM64E_USERLAND
        assert_eq!(image.pointer(DATA_VA), Some(TEXT_VA + 0x1120));
        assert_eq!(image.pointer(DATA_VA + 8), Some(TEXT_VA + 0x1300));
        assert_eq!(image.pointer(DATA_VA + 0x10), Some(42));
        assert!(image.is_relocated(DATA_VA + 0x18));
        assert_eq!(image.pointer(DATA_VA + 0x18), None); // auth bind
        assert_eq!(
            image.pointers_to(TEXT_VA + 0x1300),
            vec![DATA_CONST_VA, DATA_VA + 8]
        );

        // words_equal finds raw counts in both __DATA_CONST and __DATA
        assert_eq!(
            image.words_equal(42),
            vec![DATA_CONST_VA + 0x10, DATA_VA + 0x10]
        );

        // Code ranges: il2cpp comes before __text, __cstring is NOT code
        let exec = image.executable_segments();
        assert_eq!(exec[0], (TEXT_VA + 0x1100, 0x1100, 0x100)); // il2cpp preferred first
        assert_eq!(exec[1], (TEXT_VA + 0x1000, 0x1000, 0x100)); // __text
        assert!(image.is_code(TEXT_VA + 0x1100));
        assert!(image.is_code(TEXT_VA + 0x1004));
        assert!(!image.is_code(TEXT_VA + 0x1300)); // __cstring is not code
        assert_eq!(image.code_end(TEXT_VA + 0x1104), Some(TEXT_VA + 0x1200));
        assert_eq!(image.code_end(TEXT_VA + 0x1004), Some(TEXT_VA + 0x1100));

        // Readonly and PairIP checks
        assert!(image.is_readonly(TEXT_VA + 0x1300, 16));
        assert!(image.is_readonly(DATA_CONST_VA, 8));
        assert!(!image.is_readonly(DATA_VA, 8));
        assert!(!image.is_pairip_encrypted_usage(DATA_VA + 0x10));

        // Symbols with leading `_` stripped
        assert_eq!(
            image.dynamic_symbols(),
            vec![
                ("il2cpp_object_new", TEXT_VA + 0x1010),
                ("__cxa_throw", TEXT_VA + 0x1040),
            ]
        );
        assert_eq!(
            image.plt_symbols(),
            vec![("sinf", TEXT_VA + 0x1200), ("abort", TEXT_VA + 0x120c)]
        );

        // Mach-O __TEXT,__eh_frame parsing
        assert_eq!(image.eh_function_starts(), vec![TEXT_VA + 0x1100]);
        assert!(image.has_eh_handlers(TEXT_VA + 0x1100));
        let eh = image.eh_info(TEXT_VA + 0x1104).expect("Mach-O eh_info");
        assert_eq!(eh.pc_begin, TEXT_VA + 0x1100);
        assert_eq!(eh.pc_end, TEXT_VA + 0x1140);
        assert_eq!(eh.sites.len(), 1);
        assert_eq!(eh.sites[0].landing_pad, TEXT_VA + 0x1120);

        // Also test DYLD_CHAINED_PTR_64 (absolute vmaddr target) & DYLD_CHAINED_PTR_ARM64E_USERLAND24
        let fixups_64 = build_chained_fixups_blob(
            3,
            &[
                (1, 0x4000, DYLD_CHAINED_PTR_64, 0x4000, vec![0x0000]),
                (
                    2,
                    0x4000,
                    DYLD_CHAINED_PTR_ARM64E_USERLAND24,
                    0x8000,
                    vec![0x0000],
                ),
            ],
        );
        let segs_64 = vec![
            MachoSegSpec {
                segname: "__TEXT",
                vmaddr: TEXT_VA,
                vmsize: 0x4000,
                fileoff: 0,
                filesize: 0x4000,
                initprot: 1 | VM_PROT_EXECUTE,
                flags: 0,
                sections: vec![],
            },
            MachoSegSpec {
                segname: "__DATA_CONST",
                vmaddr: DATA_CONST_VA,
                vmsize: 0x4000,
                fileoff: 0x4000,
                filesize: 0x4000,
                initprot: 1 | VM_PROT_WRITE,
                flags: SG_READ_ONLY,
                sections: vec![],
            },
            MachoSegSpec {
                segname: "__DATA",
                vmaddr: DATA_VA,
                vmsize: 0x4000,
                fileoff: 0x8000,
                filesize: 0x4000,
                initprot: 1 | VM_PROT_WRITE,
                flags: 0,
                sections: vec![],
            },
        ];
        let mut bytes64 = build_macho_header_and_cmds(
            CPU_TYPE_ARM64,
            &segs_64,
            &[linkedit_cmd(
                LC_DYLD_CHAINED_FIXUPS,
                0xc000,
                fixups_64.len() as u32,
            )],
            0xc400,
        );
        bytes64[0xc000..0xc000 + fixups_64.len()].copy_from_slice(&fixups_64);
        // DYLD_CHAINED_PTR_64 target is already a vmaddr (fits in 36 bits: 0x1_0000_1300)
        let abs_ptr: u64 = (TEXT_VA + 0x1300) | (2u64 << 51);
        let bind_ptr: u64 = 1u64 << 63;
        bytes64[0x4000..0x4008].copy_from_slice(&abs_ptr.to_le_bytes());
        bytes64[0x4008..0x4010].copy_from_slice(&bind_ptr.to_le_bytes());
        // DYLD_CHAINED_PTR_ARM64E_USERLAND24 non-auth rebase to offset 0x1200
        let u24_ptr: u64 = 0x1200;
        bytes64[0x8000..0x8008].copy_from_slice(&u24_ptr.to_le_bytes());

        let img64 = Image::parse(&bytes64).expect("DYLD_CHAINED_PTR_64 parses");
        assert_eq!(img64.pointer(DATA_CONST_VA), Some(TEXT_VA + 0x1300));
        assert_eq!(img64.pointer(DATA_CONST_VA + 8), None);
        assert_eq!(img64.pointer(DATA_VA), Some(TEXT_VA + 0x1200));
    }

    #[test]
    fn macho_universal_fat_extracts_arm64_slice_and_rejects_x86_64_only() {
        const CPU_TYPE_X86_64: u32 = 0x0100_0007;
        let segs = vec![MachoSegSpec {
            segname: "__TEXT",
            vmaddr: 0,
            vmsize: 0x1000,
            fileoff: 0,
            filesize: 0x1000,
            initprot: 1 | VM_PROT_EXECUTE,
            flags: 0,
            sections: vec![],
        }];
        let x86_slice = build_macho_header_and_cmds(CPU_TYPE_X86_64, &segs, &[], 0x1000);
        let mut arm64_slice = build_macho_header_and_cmds(CPU_TYPE_ARM64, &segs, &[], 0x1000);
        arm64_slice[0x400..0x407].copy_from_slice(b"hello!\0");

        // Thin x86_64 must be rejected.
        assert!(Image::parse(&x86_slice).is_err());

        // 32-bit FAT_MAGIC universal binary: [x86_64 @ 0x1000, arm64 @ 0x2000]
        let mut fat32 = vec![0u8; 0x3000];
        fat32[0..4].copy_from_slice(&FAT_MAGIC);
        fat32[4..8].copy_from_slice(&2u32.to_be_bytes());
        // arch 0: x86_64
        fat32[8..12].copy_from_slice(&CPU_TYPE_X86_64.to_be_bytes());
        fat32[16..20].copy_from_slice(&0x1000u32.to_be_bytes());
        fat32[20..24].copy_from_slice(&0x1000u32.to_be_bytes());
        // arch 1: arm64
        fat32[28..32].copy_from_slice(&CPU_TYPE_ARM64.to_be_bytes());
        fat32[36..40].copy_from_slice(&0x2000u32.to_be_bytes());
        fat32[40..44].copy_from_slice(&0x1000u32.to_be_bytes());
        fat32[0x1000..0x2000].copy_from_slice(&x86_slice);
        fat32[0x2000..0x3000].copy_from_slice(&arm64_slice);

        let image = Image::parse(&fat32).expect("FAT_MAGIC extracts arm64 slice");
        assert_eq!(image.data(), arm64_slice.as_slice());
        assert_eq!(image.c_string(0x400), Some("hello!"));

        // 64-bit FAT_MAGIC_64 universal binary
        let mut fat64 = vec![0u8; 0x3000];
        fat64[0..4].copy_from_slice(&FAT_MAGIC_64);
        fat64[4..8].copy_from_slice(&2u32.to_be_bytes());
        fat64[8..12].copy_from_slice(&CPU_TYPE_X86_64.to_be_bytes());
        fat64[16..24].copy_from_slice(&0x1000u64.to_be_bytes());
        fat64[24..32].copy_from_slice(&0x1000u64.to_be_bytes());
        fat64[40..44].copy_from_slice(&CPU_TYPE_ARM64.to_be_bytes());
        fat64[48..56].copy_from_slice(&0x2000u64.to_be_bytes());
        fat64[56..64].copy_from_slice(&0x1000u64.to_be_bytes());
        fat64[0x1000..0x2000].copy_from_slice(&x86_slice);
        fat64[0x2000..0x3000].copy_from_slice(&arm64_slice);

        let image64 = Image::parse(&fat64).expect("FAT_MAGIC_64 extracts arm64 slice");
        assert_eq!(image64.data(), arm64_slice.as_slice());
        assert_eq!(image64.c_string(0x400), Some("hello!"));

        // x86_64-only fat binary must be rejected.
        let mut fat_x86_only = vec![0u8; 0x2000];
        fat_x86_only[0..4].copy_from_slice(&FAT_MAGIC);
        fat_x86_only[4..8].copy_from_slice(&1u32.to_be_bytes());
        fat_x86_only[8..12].copy_from_slice(&CPU_TYPE_X86_64.to_be_bytes());
        fat_x86_only[16..20].copy_from_slice(&0x1000u32.to_be_bytes());
        fat_x86_only[20..24].copy_from_slice(&0x1000u32.to_be_bytes());
        fat_x86_only[0x1000..0x2000].copy_from_slice(&x86_slice);
        assert!(Image::parse(&fat_x86_only).is_err());
    }

    #[test]
    fn macho_dyld_info_only_decodes_rebase_opcodes_with_pagezero() {
        const TEXT_VA: u64 = 0x1_0000_0000;
        const DATA_VA: u64 = TEXT_VA + 0x4000;

        // Build rebase bytecode targeting segment index 2 (__DATA, after __PAGEZERO=0, __TEXT=1):
        // - SET_TYPE_IMM(REBASE_TYPE_POINTER)
        // - SET_SEGMENT_AND_OFFSET_ULEB(seg=2, offset=0x10)
        // - DO_REBASE_IMM_TIMES(2) -> slots 0x10, 0x18 (offset -> 0x20)
        // - ADD_ADDR_IMM_SCALED(1) -> offset += 8 -> 0x28
        // - DO_REBASE_ULEB_TIMES(1) -> slot 0x28 (offset -> 0x30)
        // - ADD_ADDR_ULEB(0x10) -> offset -> 0x40
        // - DO_REBASE_ADD_ADDR_ULEB(0x08) -> slot 0x40 (offset -> 0x50)
        // - DO_REBASE_ULEB_TIMES_SKIPPING_ULEB(count=2, skip=0x08) -> slots 0x50, 0x60
        // - DONE
        let mut rebase = Vec::new();
        rebase.push(REBASE_OPCODE_SET_TYPE_IMM | REBASE_TYPE_POINTER);
        rebase.push(REBASE_OPCODE_SET_SEGMENT_AND_OFFSET_ULEB | 2);
        encode_uleb128(0x10, &mut rebase);
        rebase.push(REBASE_OPCODE_DO_REBASE_IMM_TIMES | 2);
        rebase.push(REBASE_OPCODE_ADD_ADDR_IMM_SCALED | 1);
        rebase.push(REBASE_OPCODE_DO_REBASE_ULEB_TIMES);
        encode_uleb128(1, &mut rebase);
        rebase.push(REBASE_OPCODE_ADD_ADDR_ULEB);
        encode_uleb128(0x10, &mut rebase);
        rebase.push(REBASE_OPCODE_DO_REBASE_ADD_ADDR_ULEB);
        encode_uleb128(0x08, &mut rebase);
        rebase.push(REBASE_OPCODE_DO_REBASE_ULEB_TIMES_SKIPPING_ULEB);
        encode_uleb128(2, &mut rebase);
        encode_uleb128(0x08, &mut rebase);
        rebase.push(REBASE_OPCODE_DONE);

        let rebase_off = 0x8000usize;
        let mut dyld_info = vec![0u8; 48];
        dyld_info[0..4].copy_from_slice(&LC_DYLD_INFO_ONLY.to_le_bytes());
        dyld_info[4..8].copy_from_slice(&48u32.to_le_bytes());
        dyld_info[8..12].copy_from_slice(&(rebase_off as u32).to_le_bytes());
        dyld_info[12..16].copy_from_slice(&(rebase.len() as u32).to_le_bytes());

        let segments = vec![
            MachoSegSpec {
                segname: "__PAGEZERO",
                vmaddr: 0,
                vmsize: TEXT_VA,
                fileoff: 0,
                filesize: 0,
                initprot: 0,
                flags: 0,
                sections: vec![],
            },
            MachoSegSpec {
                segname: "__TEXT",
                vmaddr: TEXT_VA,
                vmsize: 0x4000,
                fileoff: 0,
                filesize: 0x4000,
                initprot: 1 | VM_PROT_EXECUTE,
                flags: 0,
                sections: vec![],
            },
            MachoSegSpec {
                segname: "__DATA",
                vmaddr: DATA_VA,
                vmsize: 0x4000,
                fileoff: 0x4000,
                filesize: 0x4000,
                initprot: 1 | VM_PROT_WRITE,
                flags: 0,
                sections: vec![],
            },
        ];

        let mut bytes =
            build_macho_header_and_cmds(CPU_TYPE_ARM64, &segments, &[dyld_info], 0x8200);
        bytes[rebase_off..rebase_off + rebase.len()].copy_from_slice(&rebase);

        let expected: [(usize, u64); 6] = [
            (0x10, TEXT_VA + 0x100),
            (0x18, TEXT_VA + 0x110),
            (0x28, TEXT_VA + 0x120),
            (0x40, TEXT_VA + 0x130),
            (0x50, TEXT_VA + 0x140),
            (0x60, TEXT_VA + 0x150),
        ];
        for &(off, target) in &expected {
            bytes[0x4000 + off..0x4000 + off + 8].copy_from_slice(&target.to_le_bytes());
        }

        let image = Image::parse(&bytes).expect("LC_DYLD_INFO_ONLY parses");
        for &(off, target) in &expected {
            let slot = DATA_VA + off as u64;
            assert!(image.is_relocated(slot), "slot {slot:#x} should be rebased");
            assert_eq!(image.pointer(slot), Some(target));
        }
        assert!(!image.is_relocated(DATA_VA + 0x20));
        assert!(!image.is_relocated(DATA_VA + 0x58));
    }

    #[test]
    fn macho_unity_framework_chained_fixups_finds_il2cpp_registration() {
        // Build minimal IL2CPP v29.1 global-metadata.dat (1 image, 1 type, 1 method).
        let push32 = |v: &mut Vec<u8>, x: u32| v.extend_from_slice(&x.to_le_bytes());
        let push16 = |v: &mut Vec<u8>, x: u16| v.extend_from_slice(&x.to_le_bytes());
        let none = u32::MAX;

        let strings = b"\0Game\0Hero\0Run\0hp\0Assembly-CSharp.dll\0Assembly-CSharp\0en-US\0";
        let str_off = |needle: &[u8]| -> u32 {
            let mut pat = Vec::with_capacity(needle.len() + 2);
            pat.push(0);
            pat.extend_from_slice(needle);
            pat.push(0);
            strings
                .windows(pat.len())
                .position(|w| w == pat.as_slice())
                .unwrap() as u32
                + 1
        };

        let mut secs: Vec<Vec<u8>> = vec![Vec::new(); 31];
        secs[2] = strings.to_vec();

        // Method 0: Hero.Run (non-generic, token 0x0600_0001)
        push32(&mut secs[5], str_off(b"Run"));
        push32(&mut secs[5], 0); // declaring type 0
        push32(&mut secs[5], 1); // return type idx 1 (I4)
        push32(&mut secs[5], 0); // param start
        push32(&mut secs[5], none); // generic container
        push32(&mut secs[5], 0x0600_0001); // token
        push16(&mut secs[5], 0x0006); // flags
        push16(&mut secs[5], 0); // iflags
        push16(&mut secs[5], 0xffff); // slot
        push16(&mut secs[5], 0); // param count

        // Field 0: hp (I4)
        push32(&mut secs[11], str_off(b"hp"));
        push32(&mut secs[11], 1); // type idx 1
        push32(&mut secs[11], 0x0400_0001);

        // TypeDef 0: Game.Hero
        push32(&mut secs[19], str_off(b"Hero"));
        push32(&mut secs[19], str_off(b"Game"));
        push32(&mut secs[19], 0); // byval type idx 0
        push32(&mut secs[19], none); // declaring
        push32(&mut secs[19], none); // parent
        push32(&mut secs[19], 0); // element
        push32(&mut secs[19], none); // generic container
        push32(&mut secs[19], 0x0010_0001); // flags
        push32(&mut secs[19], 0); // field_start
        push32(&mut secs[19], 0); // method_start
        for _ in 0..6 {
            push32(&mut secs[19], 0);
        }
        push16(&mut secs[19], 1); // method_count
        push16(&mut secs[19], 0);
        push16(&mut secs[19], 1); // field_count
        for _ in 0..5 {
            push16(&mut secs[19], 0);
        }
        push32(&mut secs[19], 0); // bits
        push32(&mut secs[19], 0x0200_0002); // token

        // ImageDef 0: Assembly-CSharp.dll (sec 20)
        push32(&mut secs[20], str_off(b"Assembly-CSharp.dll"));
        push32(&mut secs[20], 0); // assembly idx
        push32(&mut secs[20], 0); // type_start
        push32(&mut secs[20], 1); // type_count
        push32(&mut secs[20], 0);
        push32(&mut secs[20], 0);
        push32(&mut secs[20], none);
        push32(&mut secs[20], 1);
        push32(&mut secs[20], 0);
        push32(&mut secs[20], 0);

        // AssemblyDef 0 (sec 21)
        push32(&mut secs[21], 0);
        push32(&mut secs[21], 0x2000_0001);
        push32(&mut secs[21], 0);
        push32(&mut secs[21], 0);
        push32(&mut secs[21], str_off(b"Assembly-CSharp"));
        push32(&mut secs[21], str_off(b"en-US"));
        push32(&mut secs[21], 0);
        push32(&mut secs[21], 0x8004);
        push32(&mut secs[21], 0);
        push32(&mut secs[21], 0);
        for v in [1u32, 0, 0, 0] {
            push32(&mut secs[21], v);
        }
        secs[21].extend_from_slice(&[0u8; 8]);

        let header_size = 8 + secs.len() * 8;
        let mut meta_bytes = vec![0u8; header_size];
        meta_bytes[0..4].copy_from_slice(&0xfab1_1bafu32.to_le_bytes());
        meta_bytes[4..8].copy_from_slice(&29u32.to_le_bytes());
        for (i, sec) in secs.iter().enumerate() {
            let offset = meta_bytes.len() as u32;
            let len = sec.len() as u32;
            meta_bytes[8 + i * 8..12 + i * 8].copy_from_slice(&offset.to_le_bytes());
            meta_bytes[12 + i * 8..16 + i * 8].copy_from_slice(&len.to_le_bytes());
            meta_bytes.extend_from_slice(sec);
        }

        // Build synthetic UnityFramework thin Mach-O ARM64 (dylib, preferred_load_addr = 0):
        // __TEXT at 0x0..0x4000 (il2cpp @ 0x1000..0x1200, __text @ 0x1200..0x1400, __cstring @ 0x1400..0x1440)
        // __DATA_CONST at 0x4000..0x8000 with DYLD_CHAINED_PTR_64_OFFSET pointers!
        const DATA_VA: u64 = 0x4000;
        let method_run_va: u64 = 0x1010;
        let invoker_va: u64 = 0x1210;
        let mod_name_va: u64 = 0x1400;

        let mut data = Vec::<u8>::new();
        let mut chain_slots: Vec<(usize, u64)> = Vec::new();
        let push_u64 = |d: &mut Vec<u8>, v: u64| -> u64 {
            let va = DATA_VA + d.len() as u64;
            d.extend_from_slice(&v.to_le_bytes());
            va
        };
        let push_u32s = |d: &mut Vec<u8>, vals: &[u32]| -> u64 {
            while d.len() % 8 != 0 {
                d.push(0);
            }
            let va = DATA_VA + d.len() as u64;
            for &v in vals {
                d.extend_from_slice(&v.to_le_bytes());
            }
            while d.len() % 8 != 0 {
                d.push(0);
            }
            va
        };
        let push_ptr = |d: &mut Vec<u8>, slots: &mut Vec<(usize, u64)>, target: u64| -> u64 {
            let off = d.len();
            if target != 0 {
                slots.push((off, target));
            }
            d.extend_from_slice(&0u64.to_le_bytes());
            DATA_VA + off as u64
        };

        // Il2CppType[0] = CLASS def 0, Il2CppType[1] = I4 (0x08)
        let ty0 = push_u64(&mut data, 0);
        push_u32s(&mut data, &[0x12u32 << 16, 0]);
        let ty1 = push_u64(&mut data, 0);
        push_u32s(&mut data, &[0x08u32 << 16, 0]);
        let types_arr = push_ptr(&mut data, &mut chain_slots, ty0);
        push_ptr(&mut data, &mut chain_slots, ty1);

        // Field offsets & type sizes for 1 type
        let fo0 = push_u32s(&mut data, &[0x10]);
        let fo_arr = push_ptr(&mut data, &mut chain_slots, fo0);
        let ts0 = push_u32s(&mut data, &[24, (-1i32) as u32, 4, 0]);
        let ts_arr = push_ptr(&mut data, &mut chain_slots, ts0);

        // Il2CppMetadataRegistration (16 qwords)
        let _meta_reg = push_u64(&mut data, 0); // +0 genericClassesCount
        push_u64(&mut data, 0); // +8 genericClasses
        push_u64(&mut data, 0); // +16 genericInstsCount
        push_u64(&mut data, 0); // +24 genericInsts
        push_u64(&mut data, 0); // +32 genericMethodTableCount
        push_u64(&mut data, 0); // +40 genericMethodTable
        push_u64(&mut data, 2); // +48 typesCount
        push_ptr(&mut data, &mut chain_slots, types_arr); // +56 types
        push_u64(&mut data, 0); // +64 methodSpecsCount
        push_u64(&mut data, 0); // +72 methodSpecs
        push_u64(&mut data, 1); // +80 fieldOffsetsCount (== type_count)
        push_ptr(&mut data, &mut chain_slots, fo_arr); // +88 fieldOffsets
        push_u64(&mut data, 1); // +96 typeDefinitionsSizesCount (== type_count)
        push_ptr(&mut data, &mut chain_slots, ts_arr); // +104 typeDefinitionsSizes
        push_u64(&mut data, 0); // +112 metadataUsagesCount
        push_u64(&mut data, 0); // +120 metadataUsages

        // CodeGenModule for Assembly-CSharp.dll
        let mod_methods = push_ptr(&mut data, &mut chain_slots, method_run_va);
        let mod_invokers = push_u32s(&mut data, &[0]);
        let module = push_ptr(&mut data, &mut chain_slots, mod_name_va); // +0 moduleName
        push_u64(&mut data, 1); // +8 methodPointerCount
        push_ptr(&mut data, &mut chain_slots, mod_methods); // +16 methodPointers
        push_u64(&mut data, 0); // +24 adjustorThunkCount
        push_u64(&mut data, 0); // +32 adjustorThunks
        push_ptr(&mut data, &mut chain_slots, mod_invokers); // +40 invokerIndices
        push_u64(&mut data, 0); // +48 reversePInvokeWrapperCount
        push_u64(&mut data, 0); // +56 reversePInvokeWrapperIndices
        push_u64(&mut data, 0); // +64 rgctxRangesCount
        push_u64(&mut data, 0); // +72 rgctxRanges
        push_u64(&mut data, 0); // +80 rgctxsCount
        push_u64(&mut data, 0); // +88 rgctxs
        push_u64(&mut data, 0); // +96 debuggerMetadata
        push_u64(&mut data, 0); // +104 customAttributeCacheGenerator
        let modules_arr = push_ptr(&mut data, &mut chain_slots, module);

        // Invoker pointer array
        let invokers_arr = push_ptr(&mut data, &mut chain_slots, invoker_va);

        // Pad before Il2CppCodeRegistration so checked_sub(120) stays in __DATA_CONST
        for _ in 0..4 {
            push_u64(&mut data, 0);
        }

        // Il2CppCodeRegistration (v29.1, back = 104 bytes before codeGenModulesCount)
        let code_reg_start = push_u64(&mut data, 0); // +0 reversePInvokeWrapperCount
        push_u64(&mut data, 0); // +8 reversePInvokeWrappers
        push_u64(&mut data, 0); // +16 genericMethodPointersCount
        push_u64(&mut data, 0); // +24 genericMethodPointers
        push_u64(&mut data, 0); // +32 genericAdjustorThunks
        push_u64(&mut data, 1); // +40 invokerPointersCount
        push_ptr(&mut data, &mut chain_slots, invokers_arr); // +48 invokerPointers
        while (DATA_VA + data.len() as u64) - code_reg_start < 104 {
            push_u64(&mut data, 0);
        }
        push_u64(&mut data, 1); // +104 codeGenModulesCount
        push_ptr(&mut data, &mut chain_slots, modules_arr); // +112 codeGenModules

        // Encode all recorded pointer slots as a single DYLD_CHAINED_PTR_64_OFFSET chain!
        chain_slots.sort_by_key(|&(off, _)| off);
        for i in 0..chain_slots.len() {
            let (off, target) = chain_slots[i];
            let next_delta = if i + 1 < chain_slots.len() {
                ((chain_slots[i + 1].0 - off) / 4) as u64
            } else {
                0
            };
            let encoded = (target & 0x0000_000f_ffff_ffff) | (next_delta << 51);
            data[off..off + 8].copy_from_slice(&encoded.to_le_bytes());
        }

        let first_slot = chain_slots[0].0 as u16;
        let fixups_blob = build_chained_fixups_blob(
            3,
            &[(
                1,
                0x4000,
                DYLD_CHAINED_PTR_64_OFFSET,
                DATA_VA,
                vec![first_slot],
            )],
        );

        let segments = vec![
            MachoSegSpec {
                segname: "__TEXT",
                vmaddr: 0,
                vmsize: 0x4000,
                fileoff: 0,
                filesize: 0x4000,
                initprot: 1 | VM_PROT_EXECUTE,
                flags: 0,
                sections: vec![
                    MachoSectSpec {
                        sectname: "__text",
                        segname: "__TEXT",
                        addr: 0x1200,
                        size: 0x200,
                        offset: 0x1200,
                        flags: S_ATTR_PURE_INSTRUCTIONS,
                        reserved1: 0,
                        reserved2: 0,
                    },
                    MachoSectSpec {
                        sectname: "il2cpp",
                        segname: "__TEXT",
                        addr: 0x1000,
                        size: 0x200,
                        offset: 0x1000,
                        flags: S_ATTR_PURE_INSTRUCTIONS,
                        reserved1: 0,
                        reserved2: 0,
                    },
                    MachoSectSpec {
                        sectname: "__cstring",
                        segname: "__TEXT",
                        addr: 0x1400,
                        size: 0x40,
                        offset: 0x1400,
                        flags: 0,
                        reserved1: 0,
                        reserved2: 0,
                    },
                ],
            },
            MachoSegSpec {
                segname: "__DATA_CONST",
                vmaddr: DATA_VA,
                vmsize: 0x4000,
                fileoff: 0x4000,
                filesize: 0x4000,
                initprot: 1 | VM_PROT_WRITE,
                flags: SG_READ_ONLY,
                sections: vec![],
            },
            MachoSegSpec {
                segname: "__LINKEDIT",
                vmaddr: 0x8000,
                vmsize: 0x4000,
                fileoff: 0x8000,
                filesize: 0x1000,
                initprot: 1,
                flags: 0,
                sections: vec![],
            },
        ];

        let mut macho = build_macho_header_and_cmds(
            CPU_TYPE_ARM64,
            &segments,
            &[linkedit_cmd(
                LC_DYLD_CHAINED_FIXUPS,
                0x8000,
                fixups_blob.len() as u32,
            )],
            0x9000,
        );
        macho[0x1010..0x1018].copy_from_slice(&[
            0x40, 0x05, 0x80, 0x52, // mov w0, #42
            0xc0, 0x03, 0x5f, 0xd6, // ret
        ]);
        macho[0x1400..0x1414].copy_from_slice(b"Assembly-CSharp.dll\0");
        macho[0x4000..0x4000 + data.len()].copy_from_slice(&data);
        macho[0x8000..0x8000 + fixups_blob.len()].copy_from_slice(&fixups_blob);

        let image = Image::parse(&macho).expect("UnityFramework Mach-O parses");
        let metadata = crate::metadata::Metadata::parse(&meta_bytes).expect("metadata parses");
        let reg = crate::registration::Registration::find(&image, &metadata)
            .expect("Registration::find succeeds on Mach-O UnityFramework");
        assert_eq!(
            reg.method_pointer("Assembly-CSharp.dll", 0x0600_0001),
            Some(method_run_va)
        );
        assert_eq!(reg.field_offset(0, 0), Some(0x10));
        assert_eq!(reg.type_size(0), Some((24, -1, 4, 0)));
        assert_eq!(
            reg.ty(1),
            crate::registration::Ty::Primitive(crate::registration::kind::I4)
        );

        // The same build as the App Store hands it out: code and image names encrypted, types not.
        let mut encryption = Vec::new();
        for word in [LC_ENCRYPTION_INFO_64, 24, 0x1000, 0x3000, 1, 0] {
            push32(&mut encryption, word);
        }
        let fixups = linkedit_cmd(LC_DYLD_CHAINED_FIXUPS, 0x8000, fixups_blob.len() as u32);
        let header =
            build_macho_header_and_cmds(CPU_TYPE_ARM64, &segments, &[fixups, encryption], 0x1000);
        let mut store = macho.clone();
        store[..0x1000].copy_from_slice(&header);
        for byte in &mut store[0x1000..0x4000] {
            *byte ^= 0xa5;
        }
        let image = Image::parse(&store).expect("an encrypted UnityFramework parses");
        assert!(image.is_encrypted());
        // Nothing is read from the encrypted range, or across its edge.
        assert_eq!(image.bytes(method_run_va, 4), None);
        assert_eq!(image.bytes(0xffc, 8), None);
        assert!(image.bytes(0xff8, 8).is_some() && image.bytes(DATA_VA, 8).is_some());
        let reg = crate::registration::Registration::find(&image, &metadata)
            .expect("the types are found without the code");
        assert_eq!(reg.method_pointer("Assembly-CSharp.dll", 0x0600_0001), None);
        assert_eq!(
            reg.ty(1),
            crate::registration::Ty::Primitive(crate::registration::kind::I4)
        );
        let everything = |_: &str| true;
        let build = crate::csharp::build(
            &store,
            &meta_bytes,
            crate::csharp::Lift::Images(&everything),
        )
        .expect("an encrypted build still gives its declarations");
        assert_eq!(build.lift_error.as_deref(), Some(crate::ENCRYPTED));
        assert_eq!(build.assemblies.len(), 1);
        assert_eq!(
            build.outcomes[&0]
                .as_ref()
                .map(|failure| failure.reason.as_str()),
            Some(crate::ENCRYPTED)
        );
        // A decrypted copy keeps the command with cryptid 0: that one is read as usual.
        let at = store
            .windows(8)
            .position(|w| w == [0x2c, 0, 0, 0, 24, 0, 0, 0])
            .unwrap();
        let mut plain = macho.clone();
        plain[..0x1000].copy_from_slice(&header);
        plain[at + 16] = 0;
        let image = Image::parse(&plain).unwrap();
        assert!(!image.is_encrypted() && image.bytes(method_run_va, 4).is_some());
        let image = Image::parse(&macho).unwrap();

        // Verify ghidra-decompiler loads the thin ARM64 Mach-O bytes cleanly.
        let mut program = ghidra_decompiler::program::Program::from_image(
            "UnityFramework",
            image.data().to_vec(),
            None,
        )
        .expect("ghidra-decompiler loads thin ARM64 Mach-O");
        let decompiled = program
            .decompile(method_run_va)
            .expect("ghidra-decompiler decompiles Mach-O ARM64 method");
        assert!(
            decompiled.contains("0x2a") || decompiled.contains("42"),
            "expected return 42 in decompiled output: {decompiled}"
        );
    }

    fn build_elf32(
        machine: u16,
        size: usize,
        tags: &[(u32, u32)],
        payload_at: usize,
        payload: &[u8],
    ) -> Vec<u8> {
        let mut bytes = vec![0u8; size];
        let put = |buf: &mut [u8], at: usize, src: &[u8]| {
            buf[at..at + src.len()].copy_from_slice(src);
        };
        put(&mut bytes, 0, &[0x7f, b'E', b'L', b'F', ELFCLASS32, 1, 1]);
        put(&mut bytes, 16, &ET_DYN.to_le_bytes());
        put(&mut bytes, 18, &machine.to_le_bytes());
        put(&mut bytes, 0x1c, &0x34u32.to_le_bytes()); // e_phoff
        put(&mut bytes, 0x2a, &32u16.to_le_bytes()); // e_phentsize
        put(&mut bytes, 0x2c, &4u16.to_le_bytes()); // e_phnum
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
            (PT_GNU_RELRO, 0x100u32, 0x2000u32, 0x80u32, 4),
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
    fn elf32_arm_rel_rela_aps2_relr_thumb_and_relro() {
        const R_ARM_ABS32: u32 = 2;
        const R_ARM_GLOB_DAT: u32 = 21;
        const R_ARM_JUMP_SLOT_U32: u32 = 22;

        let put = |buf: &mut [u8], at: usize, src: &[u8]| {
            buf[at..at + src.len()].copy_from_slice(src);
        };

        // 1. Standard DT_REL (8B entries) + Thumb bit 0 + words_equal + RELRO + EH empty
        let mut rel = Vec::new();
        for (slot, info) in [
            (0x2100u32, R_ARM_RELATIVE as u32),
            (0x2104, R_ARM_ABS32 | (1 << 8)),
            (0x2108, R_ARM_GLOB_DAT | (2 << 8)),
            (0x210c, R_ARM_JUMP_SLOT_U32 | (3 << 8)),
        ] {
            rel.extend_from_slice(&slot.to_le_bytes());
            rel.extend_from_slice(&info.to_le_bytes());
        }
        let mut elf = build_elf32(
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
        assert!(image.has_relocations());
        assert_eq!(image.word_at(0x2110), Some(0x1234));
        assert_eq!(image.pointer(0x2100), Some(0x1041));
        assert_eq!(image.pointer(0x2104), None);
        assert_eq!(image.pointer(0x2108), None);
        assert_eq!(image.pointer(0x210c), None);
        assert_eq!(image.pointer(0x2110), Some(0x1234));
        assert_eq!(image.words_equal(0x1234), vec![0x2110, 0x2114]);
        assert!(image.words_equal(1u64 << 33).is_empty());
        assert!(image.is_readonly(0x2000, 0x40));
        assert!(!image.is_readonly(0x2100, 4));
        assert!(!image.is_pairip_encrypted_usage(0x2110));
        // ARM (4B aligned) and Thumb (bit 0 set, 2B aligned after stripping bit 0)
        assert!(image.is_code(0x1040));
        assert!(image.is_code(0x1041));
        assert!(image.is_code(0x1043));
        assert!(!image.is_code(0x1042));
        assert!(!image.is_code(0));
        assert!(!image.is_code(0x2100));
        assert!(image.is_thumb(0x1041));
        assert!(!image.is_thumb(0x1040));
        assert_eq!(image.code_end(0x1041), Some(0x1100));
        assert!(image.eh_function_starts().is_empty());
        assert_eq!(image.eh_info(0x1040), None);
        assert!(!image.has_eh_handlers(0x1040));

        // Non-ARM ELF32 machine (EM_386 = 3) must be refused
        assert!(Image::parse(&build_elf32(3, 0x400, &[], 0x180, &[])).is_err());

        // 2. DT_RELA (12B entries)
        let mut rela = Vec::new();
        rela.extend_from_slice(&0x2100u32.to_le_bytes());
        rela.extend_from_slice(&(R_ARM_RELATIVE as u32).to_le_bytes());
        rela.extend_from_slice(&0x1055u32.to_le_bytes());
        let elf_rela = build_elf32(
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
        let mut elf_aps2 = build_elf32(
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
        put(&mut elf_aps2, 0x204, &0xdead_beefu32.to_le_bytes());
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
        let mut elf_relr = build_elf32(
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

    #[test]
    fn elf32_arm_dynsym_plt_and_section_code_ranges() {
        // Build an ELF32 ARM binary with section headers:
        //   0: null
        //   1: .shstrtab
        //   2: .dynstr
        //   3: .dynsym (16B Elf32_Sym: null, Thumb func il2cpp_init @ 0x1101, imported malloc)
        //   4: .rel.plt (8B Elf32_Rel: R_ARM_JUMP_SLOT for malloc -> GOT 0x2100)
        //   5: .plt (ARM32 3-instr PLT stub at 0x1080 targeting GOT 0x2100)
        //   6: il2cpp (executable code at 0x1100..0x1180)
        //   7: .rodata (non-exec at 0x1180..0x11c0 inside RX PT_LOAD)
        let mut bytes = vec![0u8; 0x800];
        let put = |buf: &mut [u8], at: usize, src: &[u8]| {
            buf[at..at + src.len()].copy_from_slice(src);
        };
        put(&mut bytes, 0, &[0x7f, b'E', b'L', b'F', ELFCLASS32, 1, 1]);
        put(&mut bytes, 16, &ET_DYN.to_le_bytes());
        put(&mut bytes, 18, &EM_ARM.to_le_bytes());
        put(&mut bytes, 0x1c, &0x34u32.to_le_bytes()); // e_phoff
        put(&mut bytes, 0x20, &0x500u32.to_le_bytes()); // e_shoff
        put(&mut bytes, 0x2a, &32u16.to_le_bytes()); // e_phentsize
        put(&mut bytes, 0x2c, &2u16.to_le_bytes()); // e_phnum
        put(&mut bytes, 0x2e, &40u16.to_le_bytes()); // e_shentsize
        put(&mut bytes, 0x30, &8u16.to_le_bytes()); // e_shnum
        put(&mut bytes, 0x32, &1u16.to_le_bytes()); // e_shstrndx = 1

        // PT_LOAD RX: file 0..0x200 -> VA 0x1000..0x1200
        // PT_LOAD RW: file 0x200..0x300 -> VA 0x2000..0x2100
        for (i, (off, va, sz, flags)) in [
            (0u32, 0x1000u32, 0x200u32, PF_X | 4),
            (0x200u32, 0x2000u32, 0x180u32, PF_W | 4),
        ]
        .into_iter()
        .enumerate()
        {
            let at = 0x34 + i * 32;
            put(&mut bytes, at, &PT_LOAD.to_le_bytes());
            put(&mut bytes, at + 4, &off.to_le_bytes());
            put(&mut bytes, at + 8, &va.to_le_bytes());
            put(&mut bytes, at + 12, &va.to_le_bytes());
            put(&mut bytes, at + 16, &sz.to_le_bytes());
            put(&mut bytes, at + 20, &sz.to_le_bytes());
            put(&mut bytes, at + 24, &flags.to_le_bytes());
        }

        // .plt stub at VA 0x1080 (file off 0x80): target GOT = 0x2100.
        // delta from pc (0x1088) = 0x2100 - 0x1088 = 0x1078 = 0x1000 + 0 + 0x78.
        // w0: add ip, pc, #0x1000  (0x01 ROR 20 -> rot=10 -> 0xe28f_ca01)
        // w1: add ip, ip, #0       (0xe28c_c000)
        // w2: ldr pc, [ip, #0x78]! (0xe5bc_f078)
        put(&mut bytes, 0x80, &0xe28f_ca01u32.to_le_bytes());
        put(&mut bytes, 0x84, &0xe28c_c000u32.to_le_bytes());
        put(&mut bytes, 0x88, &0xe5bc_f078u32.to_le_bytes());

        // .shstrtab at file off 0x380
        let shstrtab = b"\0.shstrtab\0.dynstr\0.dynsym\0.rel.plt\0.plt\0il2cpp\0.rodata\0";
        put(&mut bytes, 0x380, shstrtab);
        let sh_name_off = |needle: &[u8]| -> u32 {
            shstrtab
                .windows(needle.len())
                .position(|w| w == needle)
                .unwrap() as u32
        };

        // .dynstr at file off 0x3d0
        let dynstr = b"\0il2cpp_init\0malloc\0";
        put(&mut bytes, 0x3d0, dynstr);

        // .dynsym at file off 0x400 (3 entries * 16B = 48B)
        // Entry 1: il2cpp_init, STT_FUNC (info = 0x12), value = 0x1101 (Thumb), shndx = 6
        put(&mut bytes, 0x410, &1u32.to_le_bytes());
        put(&mut bytes, 0x414, &0x1101u32.to_le_bytes());
        bytes[0x41c] = 0x12; // STB_GLOBAL | STT_FUNC
        put(&mut bytes, 0x41e, &6u16.to_le_bytes());
        // Entry 2: malloc (imported, shndx = 0)
        put(&mut bytes, 0x420, &13u32.to_le_bytes());
        bytes[0x42c] = 0x12;

        // .rel.plt at file off 0x440 (1 entry * 8B): GOT 0x2100 -> sym 2, R_ARM_JUMP_SLOT (22)
        put(&mut bytes, 0x440, &0x2100u32.to_le_bytes());
        put(
            &mut bytes,
            0x444,
            &((2u32 << 8) | R_ARM_JUMP_SLOT as u32).to_le_bytes(),
        );

        // Section headers at file off 0x500
        let write_shdr = |buf: &mut [u8],
                          idx: usize,
                          name: u32,
                          kind: u32,
                          flags: u32,
                          addr: u32,
                          off: u32,
                          sz: u32,
                          link: u32,
                          ent: u32| {
            let at = 0x500 + idx * 40;
            put(buf, at, &name.to_le_bytes());
            put(buf, at + 4, &kind.to_le_bytes());
            put(buf, at + 8, &flags.to_le_bytes());
            put(buf, at + 12, &addr.to_le_bytes());
            put(buf, at + 16, &off.to_le_bytes());
            put(buf, at + 20, &sz.to_le_bytes());
            put(buf, at + 24, &link.to_le_bytes());
            put(buf, at + 36, &ent.to_le_bytes());
        };
        write_shdr(
            &mut bytes,
            1,
            sh_name_off(b".shstrtab\0"),
            SHT_STRTAB,
            0,
            0,
            0x380,
            shstrtab.len() as u32,
            0,
            0,
        );
        write_shdr(
            &mut bytes,
            2,
            sh_name_off(b".dynstr\0"),
            SHT_STRTAB,
            0,
            0,
            0x3d0,
            dynstr.len() as u32,
            0,
            0,
        );
        write_shdr(
            &mut bytes,
            3,
            sh_name_off(b".dynsym\0"),
            SHT_DYNSYM,
            0,
            0,
            0x400,
            48,
            2,
            16,
        );
        write_shdr(
            &mut bytes,
            4,
            sh_name_off(b".rel.plt\0"),
            SHT_REL,
            0,
            0,
            0x440,
            8,
            3,
            8,
        );
        write_shdr(
            &mut bytes,
            5,
            sh_name_off(b".plt\0"),
            SHT_PROGBITS,
            (SHF_ALLOC | SHF_EXECINSTR) as u32,
            0x1080,
            0x80,
            0x20,
            0,
            0,
        );
        write_shdr(
            &mut bytes,
            6,
            sh_name_off(b"il2cpp\0"),
            SHT_PROGBITS,
            (SHF_ALLOC | SHF_EXECINSTR) as u32,
            0x1100,
            0x100,
            0x80,
            0,
            0,
        );
        write_shdr(
            &mut bytes,
            7,
            sh_name_off(b".rodata\0"),
            SHT_PROGBITS,
            SHF_ALLOC as u32,
            0x1180,
            0x180,
            0x40,
            0,
            0,
        );

        let image = Image::parse(&bytes).expect("ELF32 ARM with sections parses");
        // .rodata inside RX PT_LOAD is excluded by SHF_EXECINSTR code ranges
        assert!(image.is_code(0x1100));
        assert!(image.is_code(0x1101));
        assert!(!image.is_code(0x1180));
        assert_eq!(image.code_end(0x1101), Some(0x1180));
        // .dynsym strips Thumb bit 0 from STT_FUNC
        assert_eq!(image.dynamic_symbols(), vec![("il2cpp_init", 0x1100)]);
        // .plt decodes ARM32 3-instruction PLT stub via .rel.plt R_ARM_JUMP_SLOT
        assert_eq!(image.plt_symbols(), vec![("malloc", 0x1080)]);
    }
}
