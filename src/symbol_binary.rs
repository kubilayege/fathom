//! Binary identity, load-layout, unwind-table, and debug-symbol extraction for
//! IL2CPP crash symbolication (Android ARM64/ARM32 ELF and iOS ARM64 Mach-O).

use std::collections::{BTreeMap, HashMap};
use std::fs::File;
use std::io::{Read, Seek, SeekFrom};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use serde::{Deserialize, Serialize};
use zip::ZipArchive;

use crate::inspect::Result;

const ELFCLASS32: u8 = 1;
const ELFCLASS64: u8 = 2;
const ET_EXEC: u16 = 2;
const ET_DYN: u16 = 3;
const EM_ARM: u16 = 40;
const EM_AARCH64: u16 = 183;
const PT_LOAD: u32 = 1;
const PT_DYNAMIC: u32 = 2;
const PT_NOTE: u32 = 4;
const PT_ARM_EXIDX: u32 = 0x7000_0001;
const PF_X: u32 = 1;
const PF_W: u32 = 2;
const DT_NULL: u64 = 0;
const DT_STRTAB: u64 = 5;
const DT_STRSZ: u64 = 10;
const DT_SONAME: u64 = 14;
const SHT_SYMTAB: u32 = 2;
const SHT_STRTAB: u32 = 3;
const SHT_NOTE: u32 = 7;
const SHT_ARM_EXIDX: u32 = 0x7000_0001;
const SHF_ALLOC: u64 = 2;
const SHF_EXECINSTR: u64 = 4;
const NT_GNU_BUILD_ID: u32 = 3;
const STT_FUNC: u8 = 2;
const SHN_UNDEF: u16 = 0;
const SHN_LORESERVE: u16 = 0xff00;

const MH_MAGIC_64: u32 = 0xfeed_facf;
const MH_MAGIC_64_BYTES: [u8; 4] = [0xcf, 0xfa, 0xed, 0xfe];
const FAT_MAGIC: [u8; 4] = [0xca, 0xfe, 0xba, 0xbe];
const FAT_CIGAM: [u8; 4] = [0xbe, 0xba, 0xfe, 0xca];
const FAT_MAGIC_64: [u8; 4] = [0xca, 0xfe, 0xba, 0xbf];
const FAT_CIGAM_64: [u8; 4] = [0xbf, 0xba, 0xfe, 0xca];
const CPU_TYPE_ARM64: u32 = 0x0100_000c;
const CPU_SUBTYPE_MASK: u32 = 0x00ff_ffff;
const CPU_SUBTYPE_ARM64E: u32 = 2;
const LC_SYMTAB: u32 = 0x02;
const LC_ID_DYLIB: u32 = 0x0d;
const LC_SEGMENT_64: u32 = 0x19;
const LC_UUID: u32 = 0x1b;
const LC_FUNCTION_STARTS: u32 = 0x26;
const VM_PROT_WRITE: u32 = 2;
const VM_PROT_EXECUTE: u32 = 4;
const S_ATTR_PURE_INSTRUCTIONS: u32 = 0x8000_0000;
const S_ATTR_SOME_INSTRUCTIONS: u32 = 0x0000_0400;
const N_STAB: u8 = 0xe0;
const N_TYPE: u8 = 0x0e;
const N_SECT: u8 = 0x0e;

const MAX_DEBUG_ZIP_ENTRY_BYTES: u64 = 2 * 1024 * 1024 * 1024;
const MAX_SYMTAB_BYTES: u64 = 512 * 1024 * 1024;

static TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub(crate) enum BuildIdKind {
    GnuBuildId,
    MachoUuid,
    Missing,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct SegmentLayout {
    pub(crate) name: Option<String>,
    pub(crate) vmaddr: u64,
    pub(crate) vmsize: u64,
    pub(crate) file_offset: u64,
    pub(crate) file_size: u64,
    pub(crate) executable: bool,
    pub(crate) writable: bool,
    pub(crate) align: u64,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct CodeSection {
    pub(crate) name: String,
    pub(crate) start: u64,
    pub(crate) end: u64,
    pub(crate) file_offset: u64,
}

#[derive(Clone, Debug)]
pub(crate) struct BinaryMetadata {
    pub(crate) format: String,
    pub(crate) arch: String,
    pub(crate) abi: String,
    pub(crate) pointer_size: u8,
    pub(crate) module: String,
    pub(crate) install_name: Option<String>,
    pub(crate) build_id: Option<String>,
    pub(crate) build_id_kind: BuildIdKind,
    pub(crate) preferred_image_base: u64,
    pub(crate) segments: Vec<SegmentLayout>,
    pub(crate) code_sections: Vec<CodeSection>,
}

/// Binary-internal function boundary hints extracted from a stripped binary itself.
#[derive(Default)]
pub(crate) struct InternalBounds {
    /// Exact `(start, size)` from ELF `.eh_frame` FDE entries.
    pub(crate) elf_eh_frame: HashMap<u64, u64>,
    /// Sorted function starts from Mach-O `LC_FUNCTION_STARTS`.
    pub(crate) macho_function_starts: Vec<u64>,
    /// Sorted entry addresses from ELF32 `.ARM.exidx`.
    pub(crate) arm_exidx_starts: Vec<u64>,
    /// If the input ELF itself is unstripped, its `.symtab` `STT_FUNC` bounds.
    pub(crate) embedded_elf_symtab: Option<HashMap<u64, u64>>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub(crate) enum DebugSymbolKind {
    ElfSymtab,
    MachoDsymSymtab,
}

pub(crate) struct DebugSymbols {
    pub(crate) origin: String,
    pub(crate) kind: DebugSymbolKind,
    pub(crate) build_id: Option<String>,
    pub(crate) build_id_verified: bool,
    /// Exact function sizes (`start -> size`) for ELF `.symtab` `STT_FUNC`.
    pub(crate) exact_sizes: HashMap<u64, u64>,
    /// Sorted defined function start addresses for Mach-O `.dSYM` `LC_SYMTAB`.
    pub(crate) function_starts: Vec<u64>,
}

/// Normalize a GNU Build ID or Mach-O UUID for comparison.
/// Rejects empty strings, non-hex characters, or odd-length hex strings.
pub(crate) fn normalize_build_id(raw: &str) -> Result<String> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Err("build ID must not be empty".into());
    }
    let hex: String = trimmed
        .chars()
        .filter(|&c| c != '-')
        .map(|c| c.to_ascii_lowercase())
        .collect();
    if hex.is_empty() || !hex.len().is_multiple_of(2) || !hex.bytes().all(|b| b.is_ascii_hexdigit())
    {
        return Err(format!("invalid build ID / UUID {raw:?}: expected hex bytes or UUID").into());
    }
    Ok(hex)
}

pub(crate) fn format_uuid(bytes: [u8; 16]) -> String {
    format!(
        "{:02X}{:02X}{:02X}{:02X}-{:02X}{:02X}-{:02X}{:02X}-{:02X}{:02X}-{:02X}{:02X}{:02X}{:02X}{:02X}{:02X}",
        bytes[0],
        bytes[1],
        bytes[2],
        bytes[3],
        bytes[4],
        bytes[5],
        bytes[6],
        bytes[7],
        bytes[8],
        bytes[9],
        bytes[10],
        bytes[11],
        bytes[12],
        bytes[13],
        bytes[14],
        bytes[15]
    )
}

pub(crate) fn format_hex_bytes(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

fn origin_basename(origin: &str) -> String {
    let tail = origin.rsplit('!').next().unwrap_or(origin);
    Path::new(tail)
        .file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| "unknown".to_owned())
}

pub(crate) fn extract_binary_metadata(data: &[u8], origin: &str) -> Result<BinaryMetadata> {
    let Some(magic) = data.get(..4) else {
        return Err("binary is too small to inspect".into());
    };
    let magic: [u8; 4] = magic.try_into().expect("4 bytes");
    match magic {
        [0x7f, b'E', b'L', b'F'] => extract_elf_metadata(data, origin),
        MH_MAGIC_64_BYTES => extract_macho_metadata(data, origin),
        FAT_MAGIC | FAT_CIGAM | FAT_MAGIC_64 | FAT_CIGAM_64 => {
            let slice = crate::il2cpp_image::extract_macho_arm64_slice(data)?;
            extract_macho_metadata(slice, origin)
        }
        _ => Err("unsupported binary format; expected ELF or Mach-O".into()),
    }
}

pub(crate) fn extract_internal_bounds(
    data: &[u8],
    meta: &BinaryMetadata,
) -> Result<InternalBounds> {
    let mut bounds = InternalBounds::default();
    match meta.format.as_str() {
        "elf" => {
            let is_64 = meta.pointer_size == 8;
            bounds.embedded_elf_symtab = parse_elf_symtab_slice(data, is_64)?;
            if is_64 {
                bounds.elf_eh_frame = parse_elf64_eh_frame(data);
            } else {
                bounds.arm_exidx_starts = parse_elf32_arm_exidx(data, &meta.segments);
            }
        }
        "mach-o" => {
            let slice = match data.get(..4).and_then(|m| <[u8; 4]>::try_from(m).ok()) {
                Some(FAT_MAGIC | FAT_CIGAM | FAT_MAGIC_64 | FAT_CIGAM_64) => {
                    crate::il2cpp_image::extract_macho_arm64_slice(data)?
                }
                _ => data,
            };
            bounds.macho_function_starts =
                parse_macho_function_starts(slice, meta.preferred_image_base);
        }
        _ => {}
    }
    Ok(bounds)
}

fn u16_le(data: &[u8], at: usize) -> Option<u16> {
    Some(u16::from_le_bytes(data.get(at..at + 2)?.try_into().ok()?))
}

fn u32_le(data: &[u8], at: usize) -> Option<u32> {
    Some(u32::from_le_bytes(data.get(at..at + 4)?.try_into().ok()?))
}

fn u64_le(data: &[u8], at: usize) -> Option<u64> {
    Some(u64::from_le_bytes(data.get(at..at + 8)?.try_into().ok()?))
}

fn fixed_cstr(bytes: &[u8]) -> &str {
    let end = bytes.iter().position(|&b| b == 0).unwrap_or(bytes.len());
    std::str::from_utf8(&bytes[..end]).unwrap_or("")
}

fn parse_gnu_build_id_from_notes(note_bytes: &[u8], align: usize) -> Option<String> {
    let align = if align == 8 { 8 } else { 4 };
    let align_up = |n: usize, a: usize| -> Option<usize> {
        let rem = n % a;
        if rem == 0 { Some(n) } else { n.checked_add(a - rem) }
    };
    let mut pos = 0usize;
    while pos.checked_add(12).is_some_and(|end| end <= note_bytes.len()) {
        let namesz = u32_le(note_bytes, pos)? as usize;
        let descsz = u32_le(note_bytes, pos + 4)? as usize;
        let ntype = u32_le(note_bytes, pos + 8)?;
        let name_start = pos + 12;
        let name_end = name_start.checked_add(namesz)?;
        let desc_start = align_up(name_end, align)?;
        let desc_end = desc_start.checked_add(descsz)?;
        if desc_end > note_bytes.len() {
            break;
        }
        let name = &note_bytes[name_start..name_end];
        if ntype == NT_GNU_BUILD_ID && (name == b"GNU\0" || name == b"GNU") && descsz > 0 {
            return Some(format_hex_bytes(&note_bytes[desc_start..desc_end]));
        }
        pos = align_up(desc_end, align)?;
    }
    None
}

fn vaddr_to_slice<'a>(
    data: &'a [u8],
    segments: &[SegmentLayout],
    vaddr: u64,
    size: u64,
) -> Option<&'a [u8]> {
    let seg = segments.iter().find(|s| {
        vaddr
            .checked_sub(s.vmaddr)
            .is_some_and(|delta| delta < s.file_size)
    })?;
    let delta = vaddr - seg.vmaddr;
    if delta.checked_add(size)? > seg.file_size {
        return None;
    }
    let start = usize::try_from(seg.file_offset.checked_add(delta)?).ok()?;
    let end = start.checked_add(usize::try_from(size).ok()?)?;
    data.get(start..end)
}

fn extract_elf_metadata(data: &[u8], origin: &str) -> Result<BinaryMetadata> {
    if data.get(5) != Some(&1) {
        return Err("ELF binary must be little-endian".into());
    }
    let class = data.get(4).copied().ok_or("truncated ELF header")?;
    let is_64 = match class {
        ELFCLASS64 => true,
        ELFCLASS32 => false,
        _ => return Err("unsupported ELF class".into()),
    };
    let e_type = u16_le(data, 16).ok_or("truncated ELF header")?;
    let e_machine = u16_le(data, 18).ok_or("truncated ELF header")?;
    if !matches!(e_type, ET_DYN | ET_EXEC) {
        return Err(format!("unsupported ELF type {e_type}").into());
    }
    let (arch, abi, pointer_size) = match (is_64, e_machine) {
        (true, EM_AARCH64) => ("aarch64", "arm64-v8a", 8u8),
        (false, EM_ARM) => ("arm", "armeabi-v7a", 4u8),
        _ => return Err(format!("unsupported ELF machine {e_machine} (class {class})").into()),
    };

    let (phoff, phentsize, phnum, shoff, shentsize, shnum, shstrndx) = if is_64 {
        (
            usize::try_from(u64_le(data, 0x20).ok_or("truncated ELF64 header")?)?,
            usize::from(u16_le(data, 0x36).ok_or("truncated ELF64 header")?),
            usize::from(u16_le(data, 0x38).ok_or("truncated ELF64 header")?),
            u64_le(data, 0x28).ok_or("truncated ELF64 header")?,
            usize::from(u16_le(data, 0x3a).ok_or("truncated ELF64 header")?),
            usize::from(u16_le(data, 0x3c).ok_or("truncated ELF64 header")?),
            usize::from(u16_le(data, 0x3e).ok_or("truncated ELF64 header")?),
        )
    } else {
        (
            usize::try_from(u32_le(data, 0x1c).ok_or("truncated ELF32 header")?)?,
            usize::from(u16_le(data, 0x2a).ok_or("truncated ELF32 header")?),
            usize::from(u16_le(data, 0x2c).ok_or("truncated ELF32 header")?),
            u64::from(u32_le(data, 0x20).ok_or("truncated ELF32 header")?),
            usize::from(u16_le(data, 0x2e).ok_or("truncated ELF32 header")?),
            usize::from(u16_le(data, 0x30).ok_or("truncated ELF32 header")?),
            usize::from(u16_le(data, 0x32).ok_or("truncated ELF32 header")?),
        )
    };

    let min_ph_size = if is_64 { 56 } else { 32 };
    if phnum > 0 && phentsize < min_ph_size {
        return Err("truncated ELF program headers".into());
    }

    let mut segments = Vec::new();
    let mut dynamic: Option<(u64, u64)> = None;
    let mut build_id: Option<String> = None;

    for i in 0..phnum {
        let at = phoff
            .checked_add(i.checked_mul(phentsize).ok_or("overflow")?)
            .ok_or("overflow")?;
        let (kind, flags, offset, vaddr, filesz, memsz, align) = if is_64 {
            (
                u32_le(data, at).ok_or("truncated phdr")?,
                u32_le(data, at + 4).ok_or("truncated phdr")?,
                u64_le(data, at + 8).ok_or("truncated phdr")?,
                u64_le(data, at + 16).ok_or("truncated phdr")?,
                u64_le(data, at + 32).ok_or("truncated phdr")?,
                u64_le(data, at + 40).ok_or("truncated phdr")?,
                u64_le(data, at + 48).ok_or("truncated phdr")?,
            )
        } else {
            (
                u32_le(data, at).ok_or("truncated phdr")?,
                u32_le(data, at + 24).ok_or("truncated phdr")?,
                u64::from(u32_le(data, at + 4).ok_or("truncated phdr")?),
                u64::from(u32_le(data, at + 8).ok_or("truncated phdr")?),
                u64::from(u32_le(data, at + 16).ok_or("truncated phdr")?),
                u64::from(u32_le(data, at + 20).ok_or("truncated phdr")?),
                u64::from(u32_le(data, at + 28).ok_or("truncated phdr")?),
            )
        };
        match kind {
            PT_LOAD => segments.push(SegmentLayout {
                name: None,
                vmaddr: vaddr,
                vmsize: memsz,
                file_offset: offset,
                file_size: filesz,
                executable: flags & PF_X != 0,
                writable: flags & PF_W != 0,
                align,
            }),
            PT_DYNAMIC => dynamic = Some((vaddr, filesz)),
            PT_NOTE if build_id.is_none() => {
                if let (Ok(start), Ok(len)) = (usize::try_from(offset), usize::try_from(filesz))
                    && let Some(end) = start.checked_add(len)
                    && let Some(bytes) = data.get(start..end)
                {
                    build_id = parse_gnu_build_id_from_notes(bytes, align as usize)
                        .or_else(|| parse_gnu_build_id_from_notes(bytes, 4));
                }
            }
            _ => {}
        }
    }

    // Extract DT_SONAME if present.
    let mut soname: Option<String> = None;
    if let Some((dyn_va, dyn_sz)) = dynamic
        && let Some(dyn_bytes) = vaddr_to_slice(data, &segments, dyn_va, dyn_sz)
    {
        let mut strtab = None;
        let mut strsz = None;
        let mut soname_off = None;
        let step = if is_64 { 16 } else { 8 };
        for chunk in dyn_bytes.chunks_exact(step) {
            let (tag, val) = if is_64 {
                (
                    u64::from_le_bytes(chunk[0..8].try_into().expect("8")),
                    u64::from_le_bytes(chunk[8..16].try_into().expect("8")),
                )
            } else {
                (
                    u64::from(u32::from_le_bytes(chunk[0..4].try_into().expect("4"))),
                    u64::from(u32::from_le_bytes(chunk[4..8].try_into().expect("4"))),
                )
            };
            if tag == DT_NULL {
                break;
            }
            match tag {
                DT_STRTAB => strtab = Some(val),
                DT_STRSZ => strsz = Some(val),
                DT_SONAME => soname_off = Some(val),
                _ => {}
            }
        }
        if let (Some(tab), Some(sz), Some(off)) = (strtab, strsz, soname_off)
            && let Some(str_bytes) = vaddr_to_slice(data, &segments, tab, sz)
            && let Ok(off) = usize::try_from(off)
            && let Some(tail) = str_bytes.get(off..)
        {
            let name = fixed_cstr(tail);
            if !name.is_empty() {
                soname = Some(name.to_owned());
            }
        }
    }

    // Parse section headers for executable code sections and fallback SHT_NOTE Build ID.
    let mut code_sections = Vec::new();
    let min_sh_size = if is_64 { 64 } else { 40 };
    if shoff != 0
        && shnum > 0
        && shentsize >= min_sh_size
        && let Ok(sh_table) = usize::try_from(shoff)
    {
        let shstrtab: Option<&[u8]> = if shstrndx < shnum {
            shstrndx
                .checked_mul(shentsize)
                .and_then(|d| sh_table.checked_add(d))
                .and_then(|at| {
                    let sh_type = u32_le(data, at + 4)?;
                    let (sh_off, sh_sz) = if is_64 {
                        (
                            usize::try_from(u64_le(data, at + 24)?).ok()?,
                            usize::try_from(u64_le(data, at + 32)?).ok()?,
                        )
                    } else {
                        (
                            usize::try_from(u32_le(data, at + 16)?).ok()?,
                            usize::try_from(u32_le(data, at + 20)?).ok()?,
                        )
                    };
                    (sh_type == SHT_STRTAB)
                        .then(|| data.get(sh_off..sh_off.checked_add(sh_sz)?))
                        .flatten()
                })
        } else {
            None
        };

        for i in 0..shnum {
            let Some(at) = i
                .checked_mul(shentsize)
                .and_then(|d| sh_table.checked_add(d))
            else {
                break;
            };
            let (sh_name, sh_type, sh_flags, sh_addr, sh_offset, sh_size, sh_align) = if is_64 {
                let (Some(n), Some(t), Some(f), Some(a), Some(o), Some(s), Some(al)) = (
                    u32_le(data, at),
                    u32_le(data, at + 4),
                    u64_le(data, at + 8),
                    u64_le(data, at + 16),
                    u64_le(data, at + 24),
                    u64_le(data, at + 32),
                    u64_le(data, at + 48),
                ) else {
                    break;
                };
                (n, t, f, a, o, s, al)
            } else {
                let (Some(n), Some(t), Some(f), Some(a), Some(o), Some(s), Some(al)) = (
                    u32_le(data, at),
                    u32_le(data, at + 4),
                    u32_le(data, at + 8).map(u64::from),
                    u32_le(data, at + 12).map(u64::from),
                    u32_le(data, at + 16).map(u64::from),
                    u32_le(data, at + 20).map(u64::from),
                    u32_le(data, at + 32).map(u64::from),
                ) else {
                    break;
                };
                (n, t, f, a, o, s, al)
            };

            if sh_type == SHT_NOTE
                && build_id.is_none()
                && let (Ok(o), Ok(s)) = (usize::try_from(sh_offset), usize::try_from(sh_size))
                && let Some(end) = o.checked_add(s)
                && let Some(bytes) = data.get(o..end)
            {
                build_id = parse_gnu_build_id_from_notes(bytes, sh_align as usize)
                    .or_else(|| parse_gnu_build_id_from_notes(bytes, 4));
            }

            if sh_flags & SHF_ALLOC != 0
                && sh_flags & SHF_EXECINSTR != 0
                && sh_size > 0
                && let Some(end) = sh_addr.checked_add(sh_size)
            {
                let name = shstrtab
                    .and_then(|tab| tab.get(sh_name as usize..))
                    .map(fixed_cstr)
                    .filter(|s| !s.is_empty())
                    .unwrap_or("<exec>")
                    .to_owned();
                code_sections.push(CodeSection {
                    name,
                    start: sh_addr,
                    end,
                    file_offset: sh_offset,
                });
            }
        }
    }

    if code_sections.is_empty() {
        for (idx, seg) in segments.iter().enumerate().filter(|(_, s)| s.executable) {
            if let Some(end) = seg.vmaddr.checked_add(seg.file_size)
                && seg.file_size > 0
            {
                code_sections.push(CodeSection {
                    name: format!("PT_LOAD[{idx}]"),
                    start: seg.vmaddr,
                    end,
                    file_offset: seg.file_offset,
                });
            }
        }
    }
    code_sections.sort_by_key(|s| (s.start, s.end));

    // Preferred image base: lowest PT_LOAD vaddr rounded down to page/segment alignment.
    let preferred_image_base = segments
        .iter()
        .map(|s| {
            let page = if s.align.is_power_of_two() && s.align >= 0x1000 {
                s.align
            } else {
                0x1000
            };
            s.vmaddr & !(page - 1)
        })
        .min()
        .unwrap_or(0);

    let build_id_kind = if build_id.is_some() {
        BuildIdKind::GnuBuildId
    } else {
        BuildIdKind::Missing
    };
    let module = soname.unwrap_or_else(|| origin_basename(origin));

    Ok(BinaryMetadata {
        format: "elf".to_owned(),
        arch: arch.to_owned(),
        abi: abi.to_owned(),
        pointer_size,
        module,
        install_name: None,
        build_id,
        build_id_kind,
        preferred_image_base,
        segments,
        code_sections,
    })
}

fn extract_macho_metadata(data: &[u8], origin: &str) -> Result<BinaryMetadata> {
    let truncated = "Mach-O binary has truncated headers";
    if u32_le(data, 0) != Some(MH_MAGIC_64) || u32_le(data, 4) != Some(CPU_TYPE_ARM64) {
        return Err("Mach-O binary must be 64-bit little-endian ARM64".into());
    }
    let cpusubtype = u32_le(data, 8).ok_or(truncated)? & CPU_SUBTYPE_MASK;
    let abi = if cpusubtype == CPU_SUBTYPE_ARM64E {
        "arm64e"
    } else {
        "arm64"
    };
    let ncmds = u32_le(data, 16).ok_or(truncated)? as usize;
    let sizeofcmds = u32_le(data, 20).ok_or(truncated)? as usize;
    let cmds_end = 32usize
        .checked_add(sizeofcmds)
        .filter(|&end| end <= data.len())
        .ok_or(truncated)?;

    let mut segments = Vec::new();
    let mut code_sections = Vec::new();
    let mut build_id: Option<String> = None;
    let mut install_name: Option<String> = None;
    let mut text_vmaddr: Option<u64> = None;
    let mut first_file_vmaddr: Option<u64> = None;

    let mut cursor = 32usize;
    for _ in 0..ncmds {
        if cursor + 8 > cmds_end {
            return Err(truncated.into());
        }
        let cmd = u32_le(data, cursor).ok_or(truncated)?;
        let cmdsize = u32_le(data, cursor + 4).ok_or(truncated)? as usize;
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
                let vmaddr = u64_le(data, cursor + 24).ok_or(truncated)?;
                let vmsize = u64_le(data, cursor + 32).ok_or(truncated)?;
                let fileoff = u64_le(data, cursor + 40).ok_or(truncated)?;
                let filesize = u64_le(data, cursor + 48).ok_or(truncated)?;
                let initprot = u32_le(data, cursor + 60).ok_or(truncated)?;
                let nsects = u32_le(data, cursor + 64).ok_or(truncated)? as usize;

                if segname == "__TEXT" {
                    text_vmaddr = Some(vmaddr);
                }
                if filesize > 0 && fileoff == 0 && first_file_vmaddr.is_none() {
                    first_file_vmaddr = Some(vmaddr);
                }
                let is_pagezero = filesize == 0 && initprot == 0;
                if !is_pagezero && vmsize > 0 {
                    let executable = initprot & VM_PROT_EXECUTE != 0;
                    let writable = initprot & VM_PROT_WRITE != 0;
                    segments.push(SegmentLayout {
                        name: Some(segname.to_owned()),
                        vmaddr,
                        vmsize,
                        file_offset: fileoff,
                        file_size: filesize,
                        executable,
                        writable,
                        align: 0x4000,
                    });
                    nsects
                        .checked_mul(80)
                        .and_then(|n| 72usize.checked_add(n))
                        .filter(|&need| need <= cmdsize)
                        .ok_or(truncated)?;
                    for s in 0..nsects {
                        let sat = cursor + 72 + s * 80;
                        let sectname = fixed_cstr(data.get(sat..sat + 16).ok_or(truncated)?);
                        let addr = u64_le(data, sat + 32).ok_or(truncated)?;
                        let size = u64_le(data, sat + 40).ok_or(truncated)?;
                        let offset = u64::from(u32_le(data, sat + 48).ok_or(truncated)?);
                        let sect_flags = u32_le(data, sat + 64).ok_or(truncated)?;
                        if executable
                            && size > 0
                            && (sectname == "il2cpp"
                                || sectname == "__text"
                                || sect_flags
                                    & (S_ATTR_PURE_INSTRUCTIONS | S_ATTR_SOME_INSTRUCTIONS)
                                    != 0)
                            && let Some(end) = addr.checked_add(size)
                        {
                            code_sections.push(CodeSection {
                                name: format!("{segname},{sectname}"),
                                start: addr,
                                end,
                                file_offset: offset,
                            });
                        }
                    }
                }
            }
            LC_UUID => {
                if cmdsize >= 24 {
                    let bytes: [u8; 16] = data[cursor + 8..cursor + 24].try_into().expect("16");
                    build_id = Some(format_uuid(bytes));
                }
            }
            LC_ID_DYLIB => {
                if cmdsize >= 24 {
                    let name_off = u32_le(data, cursor + 8).ok_or(truncated)? as usize;
                    if name_off < cmdsize {
                        let name = fixed_cstr(&data[cursor + name_off..next_cursor]);
                        if !name.is_empty() {
                            install_name = Some(name.to_owned());
                        }
                    }
                }
            }
            _ => {}
        }
        cursor = next_cursor;
    }

    if code_sections.is_empty() {
        for seg in segments.iter().filter(|s| s.executable && s.file_size > 0) {
            if let Some(end) = seg.vmaddr.checked_add(seg.file_size) {
                code_sections.push(CodeSection {
                    name: seg.name.clone().unwrap_or_else(|| "__TEXT".to_owned()),
                    start: seg.vmaddr,
                    end,
                    file_offset: seg.file_offset,
                });
            }
        }
    }
    code_sections.sort_by_key(|s| (s.start, s.end));

    let preferred_image_base = text_vmaddr
        .or(first_file_vmaddr)
        .or_else(|| segments.first().map(|s| s.vmaddr))
        .unwrap_or(0);
    let module = install_name
        .as_deref()
        .and_then(|name| name.rsplit('/').next())
        .filter(|s| !s.is_empty())
        .map(str::to_owned)
        .unwrap_or_else(|| origin_basename(origin));
    let build_id_kind = if build_id.is_some() {
        BuildIdKind::MachoUuid
    } else {
        BuildIdKind::Missing
    };

    Ok(BinaryMetadata {
        format: "mach-o".to_owned(),
        arch: "aarch64".to_owned(),
        abi: abi.to_owned(),
        pointer_size: 8,
        module,
        install_name,
        build_id,
        build_id_kind,
        preferred_image_base,
        segments,
        code_sections,
    })
}

// ---------------------------------------------------------------------------
// Binary-internal function boundaries (for stripped binaries)
// ---------------------------------------------------------------------------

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

/// Decodes DWARF `.eh_frame` pointer values for ELF64 (AArch64).
fn read_eh_pointer(bytes: &[u8], pos: &mut usize, encoding: u8, field_va: u64) -> Option<u64> {
    const DW_EH_PE_OMIT: u8 = 0xff;
    const DW_EH_PE_ABS_PTR: u8 = 0x00;
    const DW_EH_PE_ULEB128: u8 = 0x01;
    const DW_EH_PE_UDATA2: u8 = 0x02;
    const DW_EH_PE_UDATA4: u8 = 0x03;
    const DW_EH_PE_UDATA8: u8 = 0x04;
    const DW_EH_PE_SLEB128: u8 = 0x09;
    const DW_EH_PE_SDATA2: u8 = 0x0a;
    const DW_EH_PE_SDATA4: u8 = 0x0b;
    const DW_EH_PE_SDATA8: u8 = 0x0c;
    const DW_EH_PE_PCREL: u8 = 0x10;
    const DW_EH_PE_INDIRECT: u8 = 0x80;

    if encoding == DW_EH_PE_OMIT {
        return None;
    }
    let format = encoding & 0x0f;
    let application = encoding & 0x70;
    let signed_val: i128 = match format {
        DW_EH_PE_ABS_PTR | DW_EH_PE_UDATA8 => {
            let v = u64_le(bytes, *pos)?;
            *pos += 8;
            i128::from(v)
        }
        DW_EH_PE_ULEB128 => i128::from(decode_uleb128(bytes, pos)?),
        DW_EH_PE_UDATA2 => {
            let v = u16_le(bytes, *pos)?;
            *pos += 2;
            i128::from(v)
        }
        DW_EH_PE_UDATA4 => {
            let v = u32_le(bytes, *pos)?;
            *pos += 4;
            i128::from(v)
        }
        DW_EH_PE_SLEB128 => i128::from(decode_sleb128(bytes, pos)?),
        DW_EH_PE_SDATA2 => {
            let v = u16_le(bytes, *pos)? as i16;
            *pos += 2;
            i128::from(v)
        }
        DW_EH_PE_SDATA4 => {
            let v = u32_le(bytes, *pos)? as i32;
            *pos += 4;
            i128::from(v)
        }
        DW_EH_PE_SDATA8 => {
            let v = u64_le(bytes, *pos)? as i64;
            *pos += 8;
            i128::from(v)
        }
        _ => return None,
    };

    if encoding & DW_EH_PE_INDIRECT != 0 {
        // Indirect pointers are used for personality routines, not FDE pc_begin.
        return Some(0);
    }

    match application {
        0 => u64::try_from(signed_val).ok(),
        DW_EH_PE_PCREL => u64::try_from(i128::from(field_va) + signed_val).ok(),
        _ => None,
    }
}

fn read_eh_range(bytes: &[u8], pos: &mut usize, encoding: u8) -> Option<u64> {
    const DW_EH_PE_ABS_PTR: u8 = 0x00;
    const DW_EH_PE_ULEB128: u8 = 0x01;
    const DW_EH_PE_UDATA2: u8 = 0x02;
    const DW_EH_PE_UDATA4: u8 = 0x03;
    const DW_EH_PE_UDATA8: u8 = 0x04;
    const DW_EH_PE_SLEB128: u8 = 0x09;
    const DW_EH_PE_SDATA2: u8 = 0x0a;
    const DW_EH_PE_SDATA4: u8 = 0x0b;
    const DW_EH_PE_SDATA8: u8 = 0x0c;

    match encoding & 0x0f {
        DW_EH_PE_ABS_PTR | DW_EH_PE_UDATA8 | DW_EH_PE_SDATA8 => {
            let v = u64_le(bytes, *pos)?;
            *pos += 8;
            Some(v)
        }
        DW_EH_PE_ULEB128 | DW_EH_PE_SLEB128 => decode_uleb128(bytes, pos),
        DW_EH_PE_UDATA2 | DW_EH_PE_SDATA2 => {
            let v = u16_le(bytes, *pos)?;
            *pos += 2;
            Some(u64::from(v))
        }
        DW_EH_PE_UDATA4 | DW_EH_PE_SDATA4 => {
            let v = u32_le(bytes, *pos)?;
            *pos += 4;
            Some(u64::from(v))
        }
        _ => None,
    }
}

fn find_elf64_section<'a>(data: &'a [u8], wanted_name: &str) -> Option<(u64, &'a [u8])> {
    let shoff = usize::try_from(u64_le(data, 0x28)?).ok()?;
    let shentsize = usize::from(u16_le(data, 0x3a)?);
    let shnum = usize::from(u16_le(data, 0x3c)?);
    let shstrndx = usize::from(u16_le(data, 0x3e)?);
    if shoff == 0 || shnum == 0 || shentsize < 64 || shstrndx >= shnum {
        return None;
    }
    let str_at = shoff.checked_add(shstrndx.checked_mul(shentsize)?)?;
    let str_off = usize::try_from(u64_le(data, str_at + 24)?).ok()?;
    let str_sz = usize::try_from(u64_le(data, str_at + 32)?).ok()?;
    let shstrtab = data.get(str_off..str_off.checked_add(str_sz)?)?;

    for i in 0..shnum {
        let at = shoff.checked_add(i.checked_mul(shentsize)?)?;
        let sh_name = u32_le(data, at)? as usize;
        let name = shstrtab.get(sh_name..).map(fixed_cstr)?;
        if name == wanted_name {
            let sh_addr = u64_le(data, at + 16)?;
            let sh_offset = usize::try_from(u64_le(data, at + 24)?).ok()?;
            let sh_size = usize::try_from(u64_le(data, at + 32)?).ok()?;
            let bytes = data.get(sh_offset..sh_offset.checked_add(sh_size)?)?;
            return Some((sh_addr, bytes));
        }
    }
    None
}

/// Parses ELF64 `.eh_frame` FDE records into `pc_begin -> pc_range`.
pub(crate) fn parse_elf64_eh_frame(data: &[u8]) -> HashMap<u64, u64> {
    let mut out = HashMap::new();
    let Some((section_va, eh)) = find_elf64_section(data, ".eh_frame") else {
        return out;
    };
    let mut cie_fde_encoding: HashMap<usize, u8> = HashMap::new();
    let mut pos = 0usize;

    while pos + 4 <= eh.len() {
        let record_start = pos;
        let len32 = match u32_le(eh, pos) {
            Some(0) | None => break,
            Some(v) => v,
        };
        let (body_start, record_end) = if len32 == 0xffff_ffff {
            let Some(len64) = u64_le(eh, pos + 4).and_then(|v| usize::try_from(v).ok()) else {
                break;
            };
            let Some(end) = (pos + 12).checked_add(len64) else {
                break;
            };
            (pos + 12, end)
        } else {
            let Some(end) = (pos + 4).checked_add(len32 as usize) else {
                break;
            };
            (pos + 4, end)
        };
        if record_end > eh.len() || body_start + 4 > record_end {
            break;
        }
        let cie_id = match u32_le(eh, body_start) {
            Some(v) => v,
            None => break,
        };
        if cie_id == 0 {
            // CIE record
            let mut cur = body_start + 4;
            if let Some(&version) = eh.get(cur) {
                cur += 1;
                if let Some(nul) = eh[cur..record_end].iter().position(|&b| b == 0) {
                    let aug = &eh[cur..cur + nul];
                    cur += nul + 1;
                    if version == 4 {
                        cur = cur.saturating_add(2); // address_size + segment_selector_size
                    }
                    let _ = decode_uleb128(eh, &mut cur); // code_alignment_factor
                    let _ = decode_sleb128(eh, &mut cur); // data_alignment_factor
                    if version == 1 {
                        cur = cur.saturating_add(1);
                    } else {
                        let _ = decode_uleb128(eh, &mut cur);
                    }
                    let mut fde_enc = 0x00u8; // DW_EH_PE_absptr default
                    if aug.first() == Some(&b'z')
                        && let Some(aug_len) = decode_uleb128(eh, &mut cur)
                    {
                        let aug_end = cur.saturating_add(aug_len as usize).min(record_end);
                        for &ch in &aug[1..] {
                            if cur >= aug_end {
                                break;
                            }
                            match ch {
                                b'R' => {
                                    fde_enc = eh[cur];
                                    cur += 1;
                                }
                                b'L' => {
                                    cur += 1;
                                }
                                b'P' => {
                                    let p_enc = eh[cur];
                                    cur += 1;
                                    let field_va = section_va.wrapping_add(cur as u64);
                                    if read_eh_pointer(eh, &mut cur, p_enc, field_va).is_none() {
                                        break;
                                    }
                                }
                                b'S' | b'B' => {}
                                _ => break,
                            }
                        }
                    }
                    cie_fde_encoding.insert(record_start, fde_enc);
                }
            }
        } else {
            // FDE record: cie_pointer is offset backwards from body_start
            if let Some(cie_off) = body_start.checked_sub(cie_id as usize)
                && let Some(&fde_enc) = cie_fde_encoding.get(&cie_off)
            {
                let mut cur = body_start + 4;
                let field_va = section_va.wrapping_add(cur as u64);
                if let Some(pc_begin) = read_eh_pointer(eh, &mut cur, fde_enc, field_va)
                    && let Some(pc_range) = read_eh_range(eh, &mut cur, fde_enc)
                    && pc_begin != 0
                    && pc_range > 0
                {
                    out.entry(pc_begin)
                        .and_modify(|existing| *existing = (*existing).max(pc_range))
                        .or_insert(pc_range);
                }
            }
        }
        pos = record_end;
    }
    out
}

/// Parses ELF32 `.ARM.exidx` entries into sorted normalized code addresses.
fn parse_elf32_arm_exidx(data: &[u8], segments: &[SegmentLayout]) -> Vec<u64> {
    let mut table: Option<(u64, &[u8])> = None;

    // Try PT_ARM_EXIDX program header first.
    if let (Some(phoff), Some(phentsize), Some(phnum)) = (
        u32_le(data, 0x1c).map(|v| v as usize),
        u16_le(data, 0x2a).map(usize::from),
        u16_le(data, 0x2c).map(usize::from),
    ) && phentsize >= 32
    {
        for i in 0..phnum {
            let Some(at) = phoff.checked_add(i * phentsize) else {
                break;
            };
            if u32_le(data, at) == Some(PT_ARM_EXIDX)
                && let (Some(vaddr), Some(filesz)) = (u32_le(data, at + 8), u32_le(data, at + 16))
                && let Some(bytes) =
                    vaddr_to_slice(data, segments, u64::from(vaddr), u64::from(filesz))
            {
                table = Some((u64::from(vaddr), bytes));
                break;
            }
        }
    }

    // Fallback to SHT_ARM_EXIDX section header.
    if table.is_none()
        && let (Some(shoff), Some(shentsize), Some(shnum)) = (
            u32_le(data, 0x20).map(|v| v as usize),
            u16_le(data, 0x2e).map(usize::from),
            u16_le(data, 0x30).map(usize::from),
        )
        && shoff != 0
        && shentsize >= 40
    {
        for i in 0..shnum {
            let Some(at) = shoff.checked_add(i * shentsize) else {
                break;
            };
            if u32_le(data, at + 4) == Some(SHT_ARM_EXIDX)
                && let (Some(addr), Some(off), Some(sz)) = (
                    u32_le(data, at + 12),
                    u32_le(data, at + 16).map(|v| v as usize),
                    u32_le(data, at + 20).map(|v| v as usize),
                )
                && let Some(bytes) = off.checked_add(sz).and_then(|end| data.get(off..end))
            {
                table = Some((u64::from(addr), bytes));
                break;
            }
        }
    }

    let Some((base_va, bytes)) = table else {
        return Vec::new();
    };
    let mut starts = Vec::with_capacity(bytes.len() / 8);
    for (idx, chunk) in bytes.chunks_exact(8).enumerate() {
        let word0 = u32::from_le_bytes(chunk[0..4].try_into().expect("4"));
        // Prel31 signed offset from entry address.
        let prel31 = ((word0 << 1) as i32) >> 1;
        let entry_va = base_va + (idx as u64) * 8;
        let addr = entry_va.wrapping_add_signed(i64::from(prel31)) & !1;
        if addr != 0 {
            starts.push(addr);
        }
    }
    starts.sort_unstable();
    starts.dedup();
    starts
}

/// Parses Mach-O `LC_FUNCTION_STARTS` into sorted function start virtual addresses.
pub(crate) fn parse_macho_function_starts(data: &[u8], text_vmaddr: u64) -> Vec<u64> {
    let (Some(ncmds), Some(sizeofcmds)) = (
        u32_le(data, 16).map(|v| v as usize),
        u32_le(data, 20).map(|v| v as usize),
    ) else {
        return Vec::new();
    };
    let Some(cmds_end) = 32usize.checked_add(sizeofcmds).filter(|&e| e <= data.len()) else {
        return Vec::new();
    };
    let mut cursor = 32usize;
    let mut linkedit = None;
    for _ in 0..ncmds {
        if cursor + 8 > cmds_end {
            break;
        }
        let (Some(cmd), Some(cmdsize)) = (
            u32_le(data, cursor),
            u32_le(data, cursor + 4).map(|v| v as usize),
        ) else {
            break;
        };
        let Some(next) = cursor
            .checked_add(cmdsize)
            .filter(|&e| cmdsize >= 8 && e <= cmds_end)
        else {
            break;
        };
        if cmd == LC_FUNCTION_STARTS && cmdsize >= 16 {
            if let (Some(off), Some(sz)) = (
                u32_le(data, cursor + 8).map(|v| v as usize),
                u32_le(data, cursor + 12).map(|v| v as usize),
            ) {
                linkedit = Some((off, sz));
            }
            break;
        }
        cursor = next;
    }
    let Some((off, sz)) = linkedit else {
        return Vec::new();
    };
    let Some(bytes) = off.checked_add(sz).and_then(|end| data.get(off..end)) else {
        return Vec::new();
    };
    let mut starts = Vec::new();
    let mut pos = 0usize;
    let mut addr = text_vmaddr;
    while pos < bytes.len() {
        let Some(delta) = decode_uleb128(bytes, &mut pos) else {
            break;
        };
        if delta == 0 {
            break;
        }
        let Some(next_addr) = addr.checked_add(delta) else {
            break;
        };
        addr = next_addr;
        starts.push(addr);
    }
    starts.sort_unstable();
    starts.dedup();
    starts
}

/// Parses ELF `.symtab` `STT_FUNC` `(st_value -> st_size)` from an in-memory ELF slice.
fn parse_elf_symtab_slice(data: &[u8], is_64: bool) -> Result<Option<HashMap<u64, u64>>> {
    let (shoff, shentsize, shnum) = if is_64 {
        (
            u64_le(data, 0x28).unwrap_or(0),
            usize::from(u16_le(data, 0x3a).unwrap_or(0)),
            usize::from(u16_le(data, 0x3c).unwrap_or(0)),
        )
    } else {
        (
            u64::from(u32_le(data, 0x20).unwrap_or(0)),
            usize::from(u16_le(data, 0x2e).unwrap_or(0)),
            usize::from(u16_le(data, 0x30).unwrap_or(0)),
        )
    };
    let min_sh = if is_64 { 64 } else { 40 };
    if shoff == 0 || shnum == 0 || shentsize < min_sh {
        return Ok(None);
    }
    let Ok(sh_table) = usize::try_from(shoff) else {
        return Ok(None);
    };
    for i in 0..shnum {
        let Some(at) = i
            .checked_mul(shentsize)
            .and_then(|d| sh_table.checked_add(d))
        else {
            break;
        };
        if u32_le(data, at + 4) != Some(SHT_SYMTAB) {
            continue;
        }
        let (off, sz, entsize) = if is_64 {
            (
                u64_le(data, at + 24).unwrap_or(0),
                u64_le(data, at + 32).unwrap_or(0),
                u64_le(data, at + 56).unwrap_or(0),
            )
        } else {
            (
                u64::from(u32_le(data, at + 16).unwrap_or(0)),
                u64::from(u32_le(data, at + 20).unwrap_or(0)),
                u64::from(u32_le(data, at + 36).unwrap_or(0)),
            )
        };
        let expected_ent = if is_64 { 24 } else { 16 };
        if entsize != expected_ent || sz == 0 {
            continue;
        }
        let (Ok(start), Ok(len)) = (usize::try_from(off), usize::try_from(sz)) else {
            continue;
        };
        let Some(sym_bytes) = start.checked_add(len).and_then(|end| data.get(start..end)) else {
            continue;
        };
        let sizes = decode_elf_symtab_bytes(sym_bytes, is_64);
        if !sizes.is_empty() {
            return Ok(Some(sizes));
        }
    }
    Ok(None)
}

fn decode_elf_symtab_bytes(sym_bytes: &[u8], is_64: bool) -> HashMap<u64, u64> {
    let mut sizes: HashMap<u64, u64> = HashMap::new();
    if is_64 {
        for row in sym_bytes.chunks_exact(24) {
            let st_info = row[4];
            let st_shndx = u16::from_le_bytes(row[6..8].try_into().expect("2"));
            if (st_info & 0x0f) != STT_FUNC || st_shndx == SHN_UNDEF || st_shndx >= SHN_LORESERVE {
                continue;
            }
            let st_value = u64::from_le_bytes(row[8..16].try_into().expect("8"));
            let st_size = u64::from_le_bytes(row[16..24].try_into().expect("8"));
            if st_value != 0 && st_size > 0 {
                sizes
                    .entry(st_value)
                    .and_modify(|existing| *existing = (*existing).max(st_size))
                    .or_insert(st_size);
            }
        }
    } else {
        for row in sym_bytes.chunks_exact(16) {
            let st_value = u64::from(u32::from_le_bytes(row[4..8].try_into().expect("4")));
            let st_size = u64::from(u32::from_le_bytes(row[8..12].try_into().expect("4")));
            let st_info = row[12];
            let st_shndx = u16::from_le_bytes(row[14..16].try_into().expect("2"));
            if (st_info & 0x0f) != STT_FUNC || st_shndx == SHN_UNDEF || st_shndx >= SHN_LORESERVE {
                continue;
            }
            let addr = st_value & !1;
            if addr != 0 && st_size > 0 {
                sizes
                    .entry(addr)
                    .and_modify(|existing| *existing = (*existing).max(st_size))
                    .or_insert(st_size);
            }
        }
    }
    sizes
}

// ---------------------------------------------------------------------------
// External debug symbols loader (ELF .so / symbols.zip / Mach-O .dSYM / .xcarchive)
// Uses Seek/Read on files so 500–900 MiB debug binaries need minimal RAM.
// ---------------------------------------------------------------------------

struct TempFileGuard(PathBuf);

impl Drop for TempFileGuard {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

fn read_exact_at<R: Read + Seek>(reader: &mut R, offset: u64, len: usize) -> Result<Vec<u8>> {
    reader.seek(SeekFrom::Start(offset))?;
    let mut buf = vec![0u8; len];
    reader.read_exact(&mut buf)?;
    Ok(buf)
}

pub(crate) fn load_debug_symbols(path: &Path, target: &BinaryMetadata) -> Result<DebugSymbols> {
    let meta = path
        .metadata()
        .map_err(|error| format!("{}: {error}", path.display()))?;
    if meta.is_dir() {
        let resolved = resolve_debug_symbol_dir(path, target)?;
        return load_debug_symbols_from_file(&resolved, &resolved.display().to_string(), target);
    }
    let mut file = File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut magic = [0u8; 4];
    file.read_exact(&mut magic)
        .map_err(|e| format!("{}: {e}", path.display()))?;
    if magic == [b'P', b'K', 3, 4] {
        return load_debug_symbols_from_zip(path, target);
    }
    load_debug_symbols_from_file(path, &path.display().to_string(), target)
}

fn resolve_debug_symbol_dir(dir: &Path, target: &BinaryMetadata) -> Result<PathBuf> {
    // 1. `.dSYM` bundle directory (`Contents/Resources/DWARF/<module>`)
    let dwarf_dir = dir.join("Contents/Resources/DWARF");
    if dwarf_dir.is_dir() {
        return find_dwarf_binary_in_dir(&dwarf_dir, &target.module);
    }
    // 2. `.xcarchive` directory (`dSYMs/<module>.framework.dSYM` or `<module>.app.dSYM`)
    let dsyms_dir = dir.join("dSYMs");
    if dsyms_dir.is_dir() {
        let preferred = [
            dsyms_dir.join(format!("{}.framework.dSYM/Contents/Resources/DWARF", target.module)),
            dsyms_dir.join(format!("{}.app.dSYM/Contents/Resources/DWARF", target.module)),
        ];
        for cand in preferred {
            if cand.is_dir() {
                return find_dwarf_binary_in_dir(&cand, &target.module);
            }
        }
        return Err(format!(
            "no matching dSYM for module {:?} in {}",
            target.module,
            dsyms_dir.display()
        )
        .into());
    }
    // 3. Directory holding `<abi>/libil2cpp.so` or `libil2cpp.so`
    let names = debug_library_names(&target.module);
    for parent in [dir.join(&target.abi), dir.to_path_buf()] {
        for name in &names {
            let cand = parent.join(name);
            if cand.is_file() {
                return Ok(cand);
            }
        }
    }
    Err(format!(
        "could not locate debug symbols for {} ({}) inside {}",
        target.module,
        target.abi,
        dir.display()
    )
    .into())
}

/// The file names an unstripped library goes by, fullest symbols first: Unity
/// writes `libil2cpp.so`, `.dbg.so` or `.sym.so`, and the Android Gradle
/// plugin (Unity 6) `.so.dbg` or `.so.sym`.
fn debug_library_names(module: &str) -> Vec<String> {
    let mut names = Vec::new();
    for library in [module, "libil2cpp.so"] {
        let stem = library.strip_suffix(".so").unwrap_or(library);
        for name in [
            library.to_owned(),
            format!("{library}.dbg"),
            format!("{stem}.dbg.so"),
            format!("{library}.sym"),
            format!("{stem}.sym.so"),
        ] {
            if !names.contains(&name) {
                names.push(name);
            }
        }
    }
    names
}

fn find_dwarf_binary_in_dir(dwarf_dir: &Path, module: &str) -> Result<PathBuf> {
    let direct = dwarf_dir.join(module);
    if direct.is_file() {
        return Ok(direct);
    }
    let mut files: Vec<PathBuf> = std::fs::read_dir(dwarf_dir)?
        .filter_map(|e| Some(e.ok()?.path()))
        .filter(|p| p.is_file())
        .collect();
    files.sort();
    match files.len() {
        1 => Ok(files.remove(0)),
        0 => Err(format!("no DWARF binary found in {}", dwarf_dir.display()).into()),
        _ => Err(format!(
            "multiple DWARF binaries in {} and none named {:?}",
            dwarf_dir.display(),
            module
        )
        .into()),
    }
}

fn load_debug_symbols_from_zip(zip_path: &Path, target: &BinaryMetadata) -> Result<DebugSymbols> {
    if target.format != "elf" {
        return Err(format!(
            "{}: zip symbol archives are supported for Android ELF builds (got {})",
            zip_path.display(),
            target.format
        )
        .into());
    }
    let mut archive = ZipArchive::new(File::open(zip_path)?)
        .map_err(|e| format!("{}: {e}", zip_path.display()))?;
    let names: Vec<String> = archive
        .file_names()
        .filter_map(|n| Some(n.ok()?.into_owned()))
        .collect();

    let library_names = debug_library_names(&target.module);
    let member_name = [target.abi.clone(), format!("lib/{}", target.abi)]
        .iter()
        .flat_map(|dir| library_names.iter().map(move |name| format!("{dir}/{name}")))
        .collect::<Vec<_>>()
        .iter()
        .find(|cand| names.iter().any(|n| n == *cand))
        .cloned()
        .or_else(|| {
            let matches: Vec<&String> = names
                .iter()
                .filter(|n| {
                    let base = n.rsplit('/').next().unwrap_or(n);
                    library_names.iter().any(|name| name == base)
                })
                .collect();
            if matches.len() == 1 {
                Some(matches[0].clone())
            } else {
                None
            }
        })
        .ok_or_else(|| {
            format!(
                "{}: no debug symbol library found for ABI {}",
                zip_path.display(),
                target.abi
            )
        })?;

    let mut entry = archive
        .by_name(&member_name)
        .map_err(|e| format!("{}: {member_name}: {e}", zip_path.display()))?;
    if entry.size() > MAX_DEBUG_ZIP_ENTRY_BYTES {
        return Err(format!(
            "{}!{member_name} exceeds {} MiB limit",
            zip_path.display(),
            MAX_DEBUG_ZIP_ENTRY_BYTES >> 20
        )
        .into());
    }

    let id = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let temp_path = std::env::temp_dir().join(format!(
        "fathom-symbols-{}-{id}.so",
        std::process::id()
    ));
    let guard = TempFileGuard(temp_path.clone());
    {
        let mut out = File::create(&temp_path)?;
        let mut limited = (&mut entry).take(MAX_DEBUG_ZIP_ENTRY_BYTES + 1);
        let written = std::io::copy(&mut limited, &mut out)?;
        if written > MAX_DEBUG_ZIP_ENTRY_BYTES {
            return Err(format!(
                "{}!{member_name} exceeded {} MiB while extracting",
                zip_path.display(),
                MAX_DEBUG_ZIP_ENTRY_BYTES >> 20
            )
            .into());
        }
    }
    let origin = format!("{}!{member_name}", zip_path.display());
    let loaded = load_debug_symbols_from_file(&guard.0, &origin, target);
    drop(guard);
    loaded
}

fn load_debug_symbols_from_file(
    path: &Path,
    origin: &str,
    target: &BinaryMetadata,
) -> Result<DebugSymbols> {
    let mut file = File::open(path).map_err(|e| format!("{origin}: {e}"))?;
    let file_len = file.metadata()?.len();
    let mut magic = [0u8; 4];
    file.read_exact(&mut magic)
        .map_err(|e| format!("{origin}: {e}"))?;

    match magic {
        [0x7f, b'E', b'L', b'F'] => {
            if target.format != "elf" {
                return Err(format!(
                    "symbol file {origin} is ELF, but indexed binary is {}",
                    target.format
                )
                .into());
            }
            load_elf_debug_symbols_reader(&mut file, file_len, origin, target)
        }
        MH_MAGIC_64_BYTES | FAT_MAGIC | FAT_CIGAM | FAT_MAGIC_64 | FAT_CIGAM_64 => {
            if target.format != "mach-o" {
                return Err(format!(
                    "symbol file {origin} is Mach-O, but indexed binary is {}",
                    target.format
                )
                .into());
            }
            load_macho_debug_symbols_reader(&mut file, file_len, origin, target)
        }
        _ => Err(format!("{origin}: unsupported debug symbol file format").into()),
    }
}

fn verify_symbol_build_id(
    origin: &str,
    target: &BinaryMetadata,
    sym_build_id: Option<&str>,
) -> Result<bool> {
    match (target.build_id.as_deref(), sym_build_id) {
        (Some(expected), Some(actual)) => {
            let exp_norm = normalize_build_id(expected)?;
            let act_norm = normalize_build_id(actual)?;
            if exp_norm != act_norm {
                return Err(format!(
                    "debug symbols build ID mismatch for {origin}: binary has {expected}, symbols have {actual}"
                )
                .into());
            }
            Ok(true)
        }
        (Some(expected), None) => Err(format!(
            "debug symbols {origin} have no build ID / UUID; cannot verify against binary build ID {expected}"
        )
        .into()),
        (None, _) => Ok(false),
    }
}

fn load_elf_debug_symbols_reader<R: Read + Seek>(
    reader: &mut R,
    file_len: u64,
    origin: &str,
    target: &BinaryMetadata,
) -> Result<DebugSymbols> {
    if file_len < 64 {
        return Err(format!("{origin}: truncated ELF header").into());
    }
    let header = read_exact_at(reader, 0, 64)?;
    if header[5] != 1 {
        return Err(format!("{origin}: ELF symbols must be little-endian").into());
    }
    let is_64 = match header[4] {
        ELFCLASS64 => true,
        ELFCLASS32 => false,
        _ => return Err(format!("{origin}: unsupported ELF class").into()),
    };
    let expected_64 = target.pointer_size == 8;
    if is_64 != expected_64 {
        return Err(format!(
            "{origin}: ELF pointer width mismatch (expected {}-bit for {})",
            target.pointer_size * 8,
            target.abi
        )
        .into());
    }
    let e_machine = u16_le(&header, 18).ok_or("truncated ELF header")?;
    let expected_machine = if is_64 { EM_AARCH64 } else { EM_ARM };
    if e_machine != expected_machine {
        return Err(format!(
            "{origin}: ELF architecture mismatch (machine {e_machine}, expected {expected_machine})"
        )
        .into());
    }

    let (phoff, phentsize, phnum, shoff, shentsize, shnum) = if is_64 {
        (
            u64_le(&header, 0x20).ok_or("header")?,
            usize::from(u16_le(&header, 0x36).ok_or("header")?),
            usize::from(u16_le(&header, 0x38).ok_or("header")?),
            u64_le(&header, 0x28).ok_or("header")?,
            usize::from(u16_le(&header, 0x3a).ok_or("header")?),
            usize::from(u16_le(&header, 0x3c).ok_or("header")?),
        )
    } else {
        (
            u64::from(u32_le(&header, 0x1c).ok_or("header")?),
            usize::from(u16_le(&header, 0x2a).ok_or("header")?),
            usize::from(u16_le(&header, 0x2c).ok_or("header")?),
            u64::from(u32_le(&header, 0x20).ok_or("header")?),
            usize::from(u16_le(&header, 0x2e).ok_or("header")?),
            usize::from(u16_le(&header, 0x30).ok_or("header")?),
        )
    };

    // Read PT_NOTE for GNU Build ID.
    let mut build_id: Option<String> = None;
    let min_ph = if is_64 { 56 } else { 32 };
    if phnum > 0 && phentsize >= min_ph {
        let ph_bytes_len = phnum
            .checked_mul(phentsize)
            .ok_or("program header size overflow")?;
        if phoff.checked_add(ph_bytes_len as u64).is_some_and(|e| e <= file_len) {
            let ph_bytes = read_exact_at(reader, phoff, ph_bytes_len)?;
            for i in 0..phnum {
                let at = i * phentsize;
                let kind = u32_le(&ph_bytes, at).unwrap_or(0);
                if kind != PT_NOTE {
                    continue;
                }
                let (offset, filesz, align) = if is_64 {
                    (
                        u64_le(&ph_bytes, at + 8).unwrap_or(0),
                        u64_le(&ph_bytes, at + 32).unwrap_or(0),
                        u64_le(&ph_bytes, at + 48).unwrap_or(4),
                    )
                } else {
                    (
                        u64::from(u32_le(&ph_bytes, at + 4).unwrap_or(0)),
                        u64::from(u32_le(&ph_bytes, at + 16).unwrap_or(0)),
                        u64::from(u32_le(&ph_bytes, at + 28).unwrap_or(4)),
                    )
                };
                if filesz > 0
                    && filesz <= 1024 * 1024
                    && offset.checked_add(filesz).is_some_and(|e| e <= file_len)
                {
                    let note = read_exact_at(reader, offset, filesz as usize)?;
                    if let Some(id) = parse_gnu_build_id_from_notes(&note, align as usize)
                        .or_else(|| parse_gnu_build_id_from_notes(&note, 4))
                    {
                        build_id = Some(id);
                        break;
                    }
                }
            }
        }
    }

    // Read section headers to locate SHT_SYMTAB and fallback SHT_NOTE.
    let min_sh = if is_64 { 64 } else { 40 };
    if shoff == 0 || shnum == 0 || shentsize < min_sh {
        return Err(format!("{origin}: ELF symbol file has no section headers").into());
    }
    let sh_bytes_len = shnum
        .checked_mul(shentsize)
        .ok_or("section header size overflow")?;
    if shoff.checked_add(sh_bytes_len as u64).is_none_or(|e| e > file_len) {
        return Err(format!("{origin}: truncated ELF section header table").into());
    }
    let sh_bytes = read_exact_at(reader, shoff, sh_bytes_len)?;
    let mut symtab_loc: Option<(u64, u64, u64)> = None;
    for i in 0..shnum {
        let at = i * shentsize;
        let sh_type = u32_le(&sh_bytes, at + 4).unwrap_or(0);
        let (off, sz, entsize, align) = if is_64 {
            (
                u64_le(&sh_bytes, at + 24).unwrap_or(0),
                u64_le(&sh_bytes, at + 32).unwrap_or(0),
                u64_le(&sh_bytes, at + 56).unwrap_or(0),
                u64_le(&sh_bytes, at + 48).unwrap_or(4),
            )
        } else {
            (
                u64::from(u32_le(&sh_bytes, at + 16).unwrap_or(0)),
                u64::from(u32_le(&sh_bytes, at + 20).unwrap_or(0)),
                u64::from(u32_le(&sh_bytes, at + 36).unwrap_or(0)),
                u64::from(u32_le(&sh_bytes, at + 32).unwrap_or(4)),
            )
        };
        if sh_type == SHT_NOTE
            && build_id.is_none()
            && sz > 0
            && sz <= 1024 * 1024
            && off.checked_add(sz).is_some_and(|e| e <= file_len)
        {
            let note = read_exact_at(reader, off, sz as usize)?;
            build_id = parse_gnu_build_id_from_notes(&note, align as usize)
                .or_else(|| parse_gnu_build_id_from_notes(&note, 4));
        }
        if sh_type == SHT_SYMTAB {
            symtab_loc = Some((off, sz, entsize));
        }
    }

    let build_id_verified = verify_symbol_build_id(origin, target, build_id.as_deref())?;

    let (sym_off, sym_sz, entsize) =
        symtab_loc.ok_or_else(|| format!("{origin}: ELF symbol file has no .symtab section"))?;
    let expected_ent = if is_64 { 24 } else { 16 };
    if entsize != expected_ent {
        return Err(format!("{origin}: unexpected .symtab entry size {entsize}").into());
    }
    if sym_sz == 0 || sym_sz > MAX_SYMTAB_BYTES || sym_off.checked_add(sym_sz).is_none_or(|e| e > file_len) {
        return Err(format!("{origin}: unreadable or oversized .symtab ({sym_sz} bytes)").into());
    }
    let sym_bytes = read_exact_at(reader, sym_off, sym_sz as usize)?;
    let exact_sizes = decode_elf_symtab_bytes(&sym_bytes, is_64);
    if exact_sizes.is_empty() {
        return Err(format!("{origin}: .symtab contained no defined STT_FUNC symbols").into());
    }

    Ok(DebugSymbols {
        origin: origin.to_owned(),
        kind: DebugSymbolKind::ElfSymtab,
        build_id,
        build_id_verified,
        exact_sizes,
        function_starts: Vec::new(),
    })
}

fn find_macho_arm64_slice_offset<R: Read + Seek>(
    reader: &mut R,
    file_len: u64,
    origin: &str,
) -> Result<(u64, u64)> {
    let head = read_exact_at(reader, 0, 8)?;
    let magic: [u8; 4] = head[0..4].try_into().expect("4");
    if magic == MH_MAGIC_64_BYTES {
        return Ok((0, file_len));
    }
    let is_64 = matches!(magic, FAT_MAGIC_64 | FAT_CIGAM_64);
    let be = matches!(magic, FAT_MAGIC | FAT_MAGIC_64);
    let read_u32 = |b: &[u8]| {
        let a: [u8; 4] = b.try_into().expect("4");
        if be { u32::from_be_bytes(a) } else { u32::from_le_bytes(a) }
    };
    let read_u64 = |b: &[u8]| {
        let a: [u8; 8] = b.try_into().expect("8");
        if be { u64::from_be_bytes(a) } else { u64::from_le_bytes(a) }
    };
    let nfat = read_u32(&head[4..8]) as usize;
    let entry_size = if is_64 { 32 } else { 20 };
    if nfat == 0 || nfat > 64 {
        return Err(format!("{origin}: invalid universal Mach-O slice count {nfat}").into());
    }
    let table = read_exact_at(reader, 8, nfat * entry_size)?;
    for i in 0..nfat {
        let row = &table[i * entry_size..(i + 1) * entry_size];
        let cputype = read_u32(&row[0..4]);
        let (off, sz) = if is_64 {
            (read_u64(&row[8..16]), read_u64(&row[16..24]))
        } else {
            (u64::from(read_u32(&row[8..12])), u64::from(read_u32(&row[12..16])))
        };
        if cputype == CPU_TYPE_ARM64 && off.checked_add(sz).is_some_and(|e| e <= file_len) {
            return Ok((off, sz));
        }
    }
    Err(format!("{origin}: universal Mach-O has no ARM64 slice").into())
}

fn load_macho_debug_symbols_reader<R: Read + Seek>(
    reader: &mut R,
    file_len: u64,
    origin: &str,
    target: &BinaryMetadata,
) -> Result<DebugSymbols> {
    let (slice_off, slice_len) = find_macho_arm64_slice_offset(reader, file_len, origin)?;
    if slice_len < 32 {
        return Err(format!("{origin}: truncated Mach-O header").into());
    }
    let header = read_exact_at(reader, slice_off, 32)?;
    if u32_le(&header, 0) != Some(MH_MAGIC_64) || u32_le(&header, 4) != Some(CPU_TYPE_ARM64) {
        return Err(format!("{origin}: Mach-O symbols must be 64-bit little-endian ARM64").into());
    }
    let ncmds = u32_le(&header, 16).ok_or("header")? as usize;
    let sizeofcmds = u32_le(&header, 20).ok_or("header")? as usize;
    if 32u64.checked_add(sizeofcmds as u64).is_none_or(|e| e > slice_len) {
        return Err(format!("{origin}: truncated Mach-O load commands").into());
    }
    let cmds = read_exact_at(reader, slice_off + 32, sizeofcmds)?;

    let mut build_id: Option<String> = None;
    let mut symtab: Option<(u64, usize, u64, usize)> = None;
    let mut exec_sections: Vec<bool> = Vec::new(); // 0-indexed for Mach-O 1-based n_sect

    let mut cursor = 0usize;
    for _ in 0..ncmds {
        if cursor + 8 > cmds.len() {
            return Err(format!("{origin}: truncated Mach-O load command").into());
        }
        let cmd = u32_le(&cmds, cursor).ok_or("cmd")?;
        let cmdsize = u32_le(&cmds, cursor + 4).ok_or("cmdsize")? as usize;
        let next = cursor
            .checked_add(cmdsize)
            .filter(|&e| cmdsize >= 8 && e <= cmds.len())
            .ok_or("load command extends past sizeofcmds")?;

        match cmd {
            LC_UUID if cmdsize >= 24 => {
                let bytes: [u8; 16] = cmds[cursor + 8..cursor + 24].try_into().expect("16");
                build_id = Some(format_uuid(bytes));
            }
            LC_SYMTAB if cmdsize >= 24 => {
                let symoff = u64::from(u32_le(&cmds, cursor + 8).ok_or("symoff")?);
                let nsyms = u32_le(&cmds, cursor + 12).ok_or("nsyms")? as usize;
                let stroff = u64::from(u32_le(&cmds, cursor + 16).ok_or("stroff")?);
                let strsize = u32_le(&cmds, cursor + 20).ok_or("strsize")? as usize;
                symtab = Some((symoff, nsyms, stroff, strsize));
            }
            LC_SEGMENT_64 if cmdsize >= 72 => {
                let initprot = u32_le(&cmds, cursor + 60).ok_or("initprot")?;
                let nsects = u32_le(&cmds, cursor + 64).ok_or("nsects")? as usize;
                let seg_exec = initprot & VM_PROT_EXECUTE != 0;
                if 72usize
                    .checked_add(nsects.saturating_mul(80))
                    .is_some_and(|need| need <= cmdsize)
                {
                    for s in 0..nsects {
                        let sat = cursor + 72 + s * 80;
                        let sectname = fixed_cstr(&cmds[sat..sat + 16]);
                        let sect_flags = u32_le(&cmds, sat + 64).unwrap_or(0);
                        let is_code_sect = seg_exec
                            && (sectname == "il2cpp"
                                || sectname == "__text"
                                || sect_flags
                                    & (S_ATTR_PURE_INSTRUCTIONS | S_ATTR_SOME_INSTRUCTIONS)
                                    != 0);
                        exec_sections.push(is_code_sect);
                    }
                }
            }
            _ => {}
        }
        cursor = next;
    }

    let build_id_verified = verify_symbol_build_id(origin, target, build_id.as_deref())?;

    let (symoff, nsyms, stroff, strsize) =
        symtab.ok_or_else(|| format!("{origin}: Mach-O symbol file has no LC_SYMTAB"))?;
    let sym_bytes_len = nsyms
        .checked_mul(16)
        .ok_or("LC_SYMTAB symbol table size overflow")?;
    if sym_bytes_len == 0
        || (sym_bytes_len as u64) > MAX_SYMTAB_BYTES
        || symoff
            .checked_add(sym_bytes_len as u64)
            .is_none_or(|e| e > slice_len)
    {
        return Err(format!("{origin}: unreadable LC_SYMTAB ({nsyms} symbols)").into());
    }
    let sym_bytes = read_exact_at(reader, slice_off + symoff, sym_bytes_len)?;
    // Optionally read string table to filter out local temporary `ltmp*` labels when present.
    let strtab: Option<Vec<u8>> = if strsize > 0
        && (strsize as u64) <= MAX_SYMTAB_BYTES
        && stroff
            .checked_add(strsize as u64)
            .is_some_and(|e| e <= slice_len)
    {
        Some(read_exact_at(reader, slice_off + stroff, strsize)?)
    } else {
        None
    };

    let mut starts = Vec::new();
    for row in sym_bytes.chunks_exact(16) {
        let n_strx = u32::from_le_bytes(row[0..4].try_into().expect("4")) as usize;
        let n_type = row[4];
        let n_sect = usize::from(row[5]);
        let n_value = u64::from_le_bytes(row[8..16].try_into().expect("8"));
        if (n_type & N_STAB) != 0 || (n_type & N_TYPE) != N_SECT || n_sect == 0 || n_value == 0 {
            continue;
        }
        if !exec_sections.get(n_sect - 1).copied().unwrap_or(false) {
            continue;
        }
        if let Some(tab) = strtab.as_deref()
            && let Some(tail) = tab.get(n_strx..)
        {
            let name = fixed_cstr(tail);
            if name.starts_with("ltmp") || name.starts_with("l_") {
                continue;
            }
        }
        starts.push(n_value);
    }
    starts.sort_unstable();
    starts.dedup();
    if starts.is_empty() {
        return Err(format!("{origin}: LC_SYMTAB contained no defined code symbols").into());
    }

    Ok(DebugSymbols {
        origin: origin.to_owned(),
        kind: DebugSymbolKind::MachoDsymSymtab,
        build_id,
        build_id_verified,
        exact_sizes: HashMap::new(),
        function_starts: starts,
    })
}

/// Finds the containing code section for `address`, if any.
pub(crate) fn containing_code_section<'a>(
    sections: &'a [CodeSection],
    address: u64,
) -> Option<&'a CodeSection> {
    sections
        .iter()
        .find(|s| address >= s.start && address < s.end)
}

/// Computes the next-start distance within `address`'s code section, returning `0` if invalid/capped.
pub(crate) fn next_start_length(
    starts: &[u64],
    code_sections: &[CodeSection],
    address: u64,
    align: u64,
    max_bytes: u64,
) -> u64 {
    let section_end = containing_code_section(code_sections, address).map(|s| s.end);
    let idx = starts.partition_point(|&s| s <= address);
    let next_start = starts.get(idx).copied();
    let end = match (next_start, section_end) {
        (Some(n), Some(se)) => Some(n.min(se)),
        (Some(n), None) => Some(n),
        (None, Some(se)) => Some(se),
        (None, None) => None,
    };
    end.and_then(|e| e.checked_sub(address))
        .filter(|&len| (align..=max_bytes).contains(&len) && len.is_multiple_of(align))
        .unwrap_or(0)
}

/// Helper for tests and diagnostics: merges two boundary maps deterministically.
#[allow(dead_code)]
pub(crate) fn summarize_sections(sections: &[CodeSection]) -> BTreeMap<String, (u64, u64)> {
    sections
        .iter()
        .map(|s| (s.name.clone(), (s.start, s.end)))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Cursor;

    fn build_synthetic_elf64(
        build_id: Option<&[u8]>,
        funcs: &[(u64, u64)],
        eh_fdes: &[(u64, u64)],
    ) -> Vec<u8> {
        let mut buf = vec![0u8; 0x6000];
        // ELF64 header
        buf[0..6].copy_from_slice(&[0x7f, b'E', b'L', b'F', ELFCLASS64, 1]);
        buf[16..18].copy_from_slice(&ET_DYN.to_le_bytes());
        buf[18..20].copy_from_slice(&EM_AARCH64.to_le_bytes());
        let phoff = 0x40u64;
        let phentsize = 56u16;
        let phnum: u16 = if build_id.is_some() { 3 } else { 2 };
        buf[0x20..0x28].copy_from_slice(&phoff.to_le_bytes());
        buf[0x36..0x38].copy_from_slice(&phentsize.to_le_bytes());
        buf[0x38..0x3a].copy_from_slice(&phnum.to_le_bytes());

        // PT_LOAD 0: R at 0x0..0x1000
        let mut p = 0x40usize;
        buf[p..p + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
        buf[p + 4..p + 8].copy_from_slice(&4u32.to_le_bytes());
        buf[p + 8..p + 16].copy_from_slice(&0u64.to_le_bytes());
        buf[p + 16..p + 24].copy_from_slice(&0u64.to_le_bytes());
        buf[p + 32..p + 40].copy_from_slice(&0x1000u64.to_le_bytes());
        buf[p + 40..p + 48].copy_from_slice(&0x1000u64.to_le_bytes());
        buf[p + 48..p + 56].copy_from_slice(&0x4000u64.to_le_bytes());

        // PT_LOAD 1: RX at fileoff 0x1000, vmaddr 0x5000 (0x4000 gap!)
        p += 56;
        buf[p..p + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
        buf[p + 4..p + 8].copy_from_slice(&(4u32 | PF_X).to_le_bytes());
        buf[p + 8..p + 16].copy_from_slice(&0x1000u64.to_le_bytes());
        buf[p + 16..p + 24].copy_from_slice(&0x5000u64.to_le_bytes());
        buf[p + 32..p + 40].copy_from_slice(&0x1000u64.to_le_bytes());
        buf[p + 40..p + 48].copy_from_slice(&0x1000u64.to_le_bytes());
        buf[p + 48..p + 56].copy_from_slice(&0x4000u64.to_le_bytes());

        // Optional PT_NOTE at 0x200
        if let Some(id) = build_id {
            let note_off = 0x200usize;
            let mut note = Vec::new();
            note.extend_from_slice(&4u32.to_le_bytes());
            note.extend_from_slice(&(id.len() as u32).to_le_bytes());
            note.extend_from_slice(&NT_GNU_BUILD_ID.to_le_bytes());
            note.extend_from_slice(b"GNU\0");
            note.extend_from_slice(id);
            while !note.len().is_multiple_of(4) {
                note.push(0);
            }
            buf[note_off..note_off + note.len()].copy_from_slice(&note);

            p += 56;
            buf[p..p + 4].copy_from_slice(&PT_NOTE.to_le_bytes());
            buf[p + 4..p + 8].copy_from_slice(&4u32.to_le_bytes());
            buf[p + 8..p + 16].copy_from_slice(&(note_off as u64).to_le_bytes());
            buf[p + 16..p + 24].copy_from_slice(&(note_off as u64).to_le_bytes());
            buf[p + 32..p + 40].copy_from_slice(&(note.len() as u64).to_le_bytes());
            buf[p + 40..p + 48].copy_from_slice(&(note.len() as u64).to_le_bytes());
            buf[p + 48..p + 56].copy_from_slice(&4u64.to_le_bytes());
        }

        // .eh_frame at 0x400 (va 0x400)
        let eh_off = 0x400usize;
        let eh_va = 0x400u64;
        let mut eh = Vec::new();
        if !eh_fdes.is_empty() {
            // CIE: version 1, aug "zR\0", code_align=1, data_align=-8, ra=30, aug_len=1, fde_enc=0x1b (pcrel|sdata4)
            let cie_body: Vec<u8> = vec![
                0, 0, 0, 0, // cie_id = 0
                1, // version
                b'z', b'R', 0, // aug
                1, // code align
                0x78, // data align (-8)
                30, // ra reg
                1, // aug data len
                0x1b, // DW_EH_PE_pcrel | DW_EH_PE_sdata4
                0, 0, 0, // pad
            ];
            eh.extend_from_slice(&(cie_body.len() as u32).to_le_bytes());
            eh.extend_from_slice(&cie_body);
            for &(pc_begin, pc_range) in eh_fdes {
                let fde_body_start = eh.len() + 4;
                let cie_ptr = fde_body_start as u32; // CIE starts at 0
                let field_va = eh_va + (fde_body_start + 4) as u64;
                let rel = (pc_begin as i64 - field_va as i64) as i32;
                let mut fde_body = Vec::new();
                fde_body.extend_from_slice(&cie_ptr.to_le_bytes());
                fde_body.extend_from_slice(&rel.to_le_bytes());
                fde_body.extend_from_slice(&(pc_range as u32).to_le_bytes());
                fde_body.push(0); // aug len 0
                eh.extend_from_slice(&(fde_body.len() as u32).to_le_bytes());
                eh.extend_from_slice(&fde_body);
            }
            eh.extend_from_slice(&0u32.to_le_bytes());
            buf[eh_off..eh_off + eh.len()].copy_from_slice(&eh);
        }

        // .symtab at 0x2000
        let sym_off = 0x2000usize;
        let mut sym_bytes = Vec::new();
        sym_bytes.extend_from_slice(&[0u8; 24]); // null sym
        for &(addr, size) in funcs {
            let mut row = [0u8; 24];
            row[4] = STT_FUNC;
            row[6..8].copy_from_slice(&1u16.to_le_bytes()); // section 1
            row[8..16].copy_from_slice(&addr.to_le_bytes());
            row[16..24].copy_from_slice(&size.to_le_bytes());
            sym_bytes.extend_from_slice(&row);
        }
        buf[sym_off..sym_off + sym_bytes.len()].copy_from_slice(&sym_bytes);

        // .shstrtab at 0x3000
        let shstr_off = 0x3000usize;
        let shstr = b"\0il2cpp\0.eh_frame\0.symtab\0.shstrtab\0";
        buf[shstr_off..shstr_off + shstr.len()].copy_from_slice(shstr);

        // Section headers at 0x4000 (5 sections: NULL, il2cpp, .eh_frame, .symtab, .shstrtab)
        let shoff = 0x4000usize;
        let write_sh = |buf: &mut [u8],
                        idx: usize,
                        name: u32,
                        ty: u32,
                        flags: u64,
                        addr: u64,
                        off: u64,
                        sz: u64,
                        entsize: u64| {
            let at = shoff + idx * 64;
            buf[at..at + 4].copy_from_slice(&name.to_le_bytes());
            buf[at + 4..at + 8].copy_from_slice(&ty.to_le_bytes());
            buf[at + 8..at + 16].copy_from_slice(&flags.to_le_bytes());
            buf[at + 16..at + 24].copy_from_slice(&addr.to_le_bytes());
            buf[at + 24..at + 32].copy_from_slice(&off.to_le_bytes());
            buf[at + 32..at + 40].copy_from_slice(&sz.to_le_bytes());
            buf[at + 56..at + 64].copy_from_slice(&entsize.to_le_bytes());
        };
        write_sh(&mut buf, 1, 1, 1, SHF_ALLOC | SHF_EXECINSTR, 0x5000, 0x1000, 0x800, 0);
        write_sh(&mut buf, 2, 8, 1, SHF_ALLOC, eh_va, eh_off as u64, eh.len() as u64, 0);
        write_sh(
            &mut buf,
            3,
            18,
            if funcs.is_empty() { 0 } else { SHT_SYMTAB },
            0,
            0,
            sym_off as u64,
            sym_bytes.len() as u64,
            24,
        );
        write_sh(&mut buf, 4, 26, SHT_STRTAB, 0, 0, shstr_off as u64, shstr.len() as u64, 0);

        buf[0x28..0x30].copy_from_slice(&(shoff as u64).to_le_bytes());
        buf[0x3a..0x3c].copy_from_slice(&64u16.to_le_bytes());
        buf[0x3c..0x3e].copy_from_slice(&5u16.to_le_bytes());
        buf[0x3e..0x40].copy_from_slice(&4u16.to_le_bytes());
        buf
    }

    #[test]
    fn debug_library_names_cover_unity_and_gradle_spellings() {
        let names = debug_library_names("libil2cpp.so");
        assert_eq!(
            names,
            [
                "libil2cpp.so",
                "libil2cpp.so.dbg",
                "libil2cpp.dbg.so",
                "libil2cpp.so.sym",
                "libil2cpp.sym.so"
            ]
        );
    }

    #[test]
    fn extracts_elf64_build_id_layout_eh_frame_and_symtab_and_rejects_mismatch() {
        let id = [0xaa, 0xbb, 0xcc, 0xdd, 0x11, 0x22, 0x33, 0x44];
        let elf = build_synthetic_elf64(
            Some(&id),
            &[(0x5100, 0x40), (0x5180, 0x20)],
            &[(0x5100, 0x40), (0x5180, 0x24)],
        );
        let meta = extract_binary_metadata(&elf, "libil2cpp.so").unwrap();
        assert_eq!(meta.format, "elf");
        assert_eq!(meta.arch, "aarch64");
        assert_eq!(meta.abi, "arm64-v8a");
        assert_eq!(meta.build_id.as_deref(), Some("aabbccdd11223344"));
        assert_eq!(meta.build_id_kind, BuildIdKind::GnuBuildId);
        assert_eq!(meta.preferred_image_base, 0);
        assert_eq!(meta.code_sections.len(), 1);
        assert_eq!(meta.code_sections[0].name, "il2cpp");
        assert_eq!(meta.code_sections[0].start, 0x5000);
        assert_eq!(meta.code_sections[0].file_offset, 0x1000);

        let internal = extract_internal_bounds(&elf, &meta).unwrap();
        assert_eq!(internal.elf_eh_frame.get(&0x5100), Some(&0x40));
        assert_eq!(internal.elf_eh_frame.get(&0x5180), Some(&0x24));
        assert_eq!(
            internal.embedded_elf_symtab.as_ref().unwrap().get(&0x5100),
            Some(&0x40)
        );

        // Matching external symbols verify cleanly.
        let mut cursor = Cursor::new(&elf);
        let syms =
            load_elf_debug_symbols_reader(&mut cursor, elf.len() as u64, "sym.so", &meta).unwrap();
        assert!(syms.build_id_verified);
        assert_eq!(syms.exact_sizes.get(&0x5100), Some(&0x40));

        // Mismatched build ID must fail.
        let other = build_synthetic_elf64(Some(&[0x00, 0x11, 0x22, 0x33]), &[(0x5100, 0x40)], &[]);
        let mut other_cursor = Cursor::new(&other);
        assert!(
            load_elf_debug_symbols_reader(&mut other_cursor, other.len() as u64, "bad.so", &meta)
                .is_err()
        );
    }

    #[test]
    fn extracts_macho_uuid_non_zero_base_and_function_starts() {
        // Minimal Mach-O ARM64 with __PAGEZERO, __TEXT at 0x100000000, LC_UUID, LC_FUNCTION_STARTS
        let mut buf = vec![0u8; 0x1000];
        buf[0..4].copy_from_slice(&MH_MAGIC_64.to_le_bytes());
        buf[4..8].copy_from_slice(&CPU_TYPE_ARM64.to_le_bytes());
        buf[16..20].copy_from_slice(&4u32.to_le_bytes()); // ncmds

        let mut c = 32usize;
        // 1. __PAGEZERO
        buf[c..c + 4].copy_from_slice(&LC_SEGMENT_64.to_le_bytes());
        buf[c + 4..c + 8].copy_from_slice(&72u32.to_le_bytes());
        buf[c + 8..c + 18].copy_from_slice(b"__PAGEZERO");
        buf[c + 32..c + 40].copy_from_slice(&0x1_0000_0000u64.to_le_bytes());
        c += 72;

        // 2. __TEXT with 1 section (il2cpp)
        let seg_cmd_size = 72 + 80;
        buf[c..c + 4].copy_from_slice(&LC_SEGMENT_64.to_le_bytes());
        buf[c + 4..c + 8].copy_from_slice(&(seg_cmd_size as u32).to_le_bytes());
        buf[c + 8..c + 14].copy_from_slice(b"__TEXT");
        buf[c + 24..c + 32].copy_from_slice(&0x1_0000_0000u64.to_le_bytes());
        buf[c + 32..c + 40].copy_from_slice(&0x4000u64.to_le_bytes());
        buf[c + 40..c + 48].copy_from_slice(&0u64.to_le_bytes());
        buf[c + 48..c + 56].copy_from_slice(&0x1000u64.to_le_bytes());
        buf[c + 60..c + 64].copy_from_slice(&(1 | VM_PROT_EXECUTE).to_le_bytes());
        buf[c + 64..c + 68].copy_from_slice(&1u32.to_le_bytes());
        let s = c + 72;
        buf[s..s + 6].copy_from_slice(b"il2cpp");
        buf[s + 16..s + 22].copy_from_slice(b"__TEXT");
        buf[s + 32..s + 40].copy_from_slice(&0x1_0000_0800u64.to_le_bytes());
        buf[s + 40..s + 48].copy_from_slice(&0x400u64.to_le_bytes());
        buf[s + 48..s + 52].copy_from_slice(&0x800u32.to_le_bytes());
        buf[s + 64..s + 68].copy_from_slice(&S_ATTR_PURE_INSTRUCTIONS.to_le_bytes());
        c += seg_cmd_size;

        // 3. LC_UUID
        let uuid: [u8; 16] = [
            0xd4, 0x0a, 0x1b, 0x24, 0x21, 0xb8, 0x35, 0x38, 0xaf, 0x58, 0x5a, 0x82, 0x7b, 0x42,
            0x44, 0xf4,
        ];
        buf[c..c + 4].copy_from_slice(&LC_UUID.to_le_bytes());
        buf[c + 4..c + 8].copy_from_slice(&24u32.to_le_bytes());
        buf[c + 8..c + 24].copy_from_slice(&uuid);
        c += 24;

        // 4. LC_FUNCTION_STARTS at 0xc00: +0x800 (0x100000800), +0x40 (0x100000840), 0
        let fs_off = 0xc00usize;
        let fs_data = [0x80u8, 0x10, 0x40, 0x00]; // ULEB128(0x800) = 0x80, 0x10; ULEB128(0x40) = 0x40; 0
        buf[fs_off..fs_off + fs_data.len()].copy_from_slice(&fs_data);
        buf[c..c + 4].copy_from_slice(&LC_FUNCTION_STARTS.to_le_bytes());
        buf[c + 4..c + 8].copy_from_slice(&16u32.to_le_bytes());
        buf[c + 8..c + 12].copy_from_slice(&(fs_off as u32).to_le_bytes());
        buf[c + 12..c + 16].copy_from_slice(&(fs_data.len() as u32).to_le_bytes());
        c += 16;

        let sizeofcmds = (c - 32) as u32;
        buf[20..24].copy_from_slice(&sizeofcmds.to_le_bytes());

        let meta = extract_binary_metadata(&buf, "Payload/Game.app/Game").unwrap();
        assert_eq!(meta.format, "mach-o");
        assert_eq!(meta.preferred_image_base, 0x1_0000_0000);
        assert_eq!(
            meta.build_id.as_deref(),
            Some("D40A1B24-21B8-3538-AF58-5A827B4244F4")
        );
        assert_eq!(meta.build_id_kind, BuildIdKind::MachoUuid);
        assert_eq!(meta.module, "Game");

        let internal = extract_internal_bounds(&buf, &meta).unwrap();
        assert_eq!(
            internal.macho_function_starts,
            vec![0x1_0000_0800, 0x1_0000_0840]
        );
    }

    #[test]
    fn build_id_normalization_validates_hex_and_uuids() {
        assert_eq!(
            normalize_build_id("D40A1B24-21B8-3538-AF58-5A827B4244F4").unwrap(),
            "d40a1b2421b83538af585a827b4244f4"
        );
        assert_eq!(
            normalize_build_id("fdd14f1a9ea251ce").unwrap(),
            "fdd14f1a9ea251ce"
        );
        assert!(normalize_build_id("").is_err());
        assert!(normalize_build_id("xyz123").is_err());
        assert!(normalize_build_id("abc").is_err());
    }
}
