use std::collections::{BTreeMap, BTreeSet};

use object::elf;
use object::read::elf::{Rel, Rela, SectionHeader, Sym};
use object::{Architecture, Object, ObjectKind, SectionIndex};

pub(crate) fn terminal_import_stubs(file: &object::File<'_>) -> BTreeSet<u64> {
    plt_import_stubs(file)
        .into_iter()
        .filter_map(|(address, name)| {
            matches!(
                name.as_str(),
                "__cxa_throw@plt" | "_ZSt9terminatev@plt" | "__stack_chk_fail@plt"
            )
            .then_some(address)
        })
        .collect()
}

pub(crate) fn plt_import_stubs(file: &object::File<'_>) -> BTreeMap<u64, String> {
    verified_plt_stubs(file).unwrap_or_default()
}

fn verified_plt_stubs(file: &object::File<'_>) -> Option<BTreeMap<u64, String>> {
    if !file.is_little_endian()
        || !matches!(file.kind(), ObjectKind::Executable | ObjectKind::Dynamic)
    {
        return None;
    }
    match (file, file.architecture()) {
        (object::File::Elf64(image), Architecture::Aarch64) => verified_arm64_plt_stubs(image),
        (object::File::Elf32(image), Architecture::Arm) => verified_arm32_plt_stubs(image),
        (object::File::MachO64(image), Architecture::Aarch64) => macho_stubs(image.data()),
        _ => None,
    }
}

/// The import stubs in a Mach-O image's `__stubs`, which its indirect symbol
/// table names. They get the names an ELF PLT gives the same imports.
fn macho_stubs(data: &[u8]) -> Option<BTreeMap<u64, String>> {
    let image = fathom_il2cpp::image::Image::parse(data).ok()?;
    Some(
        image
            .plt_symbols()
            .into_iter()
            .map(|(name, address)| (address, format!("{name}@plt")))
            .collect(),
    )
}

fn verified_arm64_plt_stubs(
    image: &object::read::elf::ElfFile64<'_>,
) -> Option<BTreeMap<u64, String>> {
    let endian = image.endian();
    let data = image.data();
    let sections = image.elf_section_table();
    let symbols = image.elf_dynamic_symbol_table();
    let (_, relocations) = sections.section_by_name(endian, b".rela.plt")?;
    let (_, plt) = sections.section_by_name(endian, b".plt")?;
    let got = sections.section(relocations.info_link(endian)).ok()?;
    if !matches!(
        sections.section_name(endian, got).ok()?,
        b".got" | b".got.plt"
    ) || !got
        .sh_flags(endian)
        .contains(elf::SHF_ALLOC | elf::SHF_WRITE)
        || !plt
            .sh_flags(endian)
            .contains(elf::SHF_ALLOC | elf::SHF_EXECINSTR)
        || got.sh_type(endian) != elf::SHT_PROGBITS
        || plt.sh_type(endian) != elf::SHT_PROGBITS
        || relocations.sh_entsize(endian) != 24
    {
        return None;
    }
    let (entries, table_index) = relocations.rela(endian, data).ok()??;
    if table_index != symbols.section() {
        return None;
    }

    let got_start = got.sh_addr(endian);
    let got_end = got_start.checked_add(got.sh_size(endian))?;
    let mut slots: BTreeMap<u64, Option<String>> = BTreeMap::new();
    for entry in entries {
        let address = entry.r_offset(endian);
        if !address.is_multiple_of(8) || address < got_start || address.checked_add(8)? > got_end {
            continue;
        }
        let symbol_name = if entry.r_type(endian, false) == elf::R_AARCH64_JUMP_SLOT
            && entry.r_addend(endian) == 0
        {
            entry
                .symbol(endian, false)
                .and_then(|index| symbols.symbol(index).ok())
                .filter(|symbol| {
                    symbol.st_type() == elf::STT_FUNC
                        && matches!(symbol.st_bind(), elf::STB_GLOBAL | elf::STB_WEAK)
                        && (symbol.is_undefined(endian)
                            || symbol
                                .st_shndx(endian)
                                .index()
                                .and_then(|index| sections.section(SectionIndex(index.into())).ok())
                                .is_some_and(|section| {
                                    let address = symbol.st_value(endian);
                                    section.sh_flags(endian).contains(elf::SHF_EXECINSTR)
                                        && address.is_multiple_of(4)
                                        && address
                                            .checked_sub(section.sh_addr(endian))
                                            .is_some_and(|offset| offset < section.sh_size(endian))
                                }))
                })
                .and_then(|symbol| symbols.symbol_name(endian, symbol).ok())
                .and_then(|name| std::str::from_utf8(name).ok())
                .filter(|name| {
                    !name.is_empty() && name.len() <= 256 && !name.chars().any(char::is_control)
                })
                .map(|name| format!("{name}@plt"))
        } else {
            None
        };
        // Multiple relocations for a slot give it an ambiguous runtime target.
        slots
            .entry(address)
            .and_modify(|value| *value = None)
            .or_insert(symbol_name);
    }

    let plt_address = plt.sh_addr(endian);
    if !plt_address.is_multiple_of(16) {
        return None;
    }
    Some(
        plt.data(endian, data)
            .ok()?
            .as_chunks::<16>()
            .0
            .iter()
            .enumerate()
            .filter_map(|(index, bytes)| {
                let address = plt_address.checked_add(index as u64 * 16)?;
                let slot = plt_slot(address, bytes)?;
                let name = slots.get(&slot)?.as_ref()?.clone();
                Some((address, name))
            })
            .collect(),
    )
}

fn verified_arm32_plt_stubs(
    image: &object::read::elf::ElfFile32<'_>,
) -> Option<BTreeMap<u64, String>> {
    let endian = image.endian();
    let data = image.data();
    let sections = image.elf_section_table();
    let symbols = image.elf_dynamic_symbol_table();
    let (_, relocations) = sections.section_by_name(endian, b".rel.plt")?;
    let (_, plt) = sections.section_by_name(endian, b".plt")?;
    let got = sections
        .section(relocations.info_link(endian))
        .ok()
        .filter(|sec| {
            matches!(
                sections.section_name(endian, sec).ok(),
                Some(b".got" | b".got.plt")
            )
        })
        .or_else(|| {
            sections
                .section_by_name(endian, b".got.plt")
                .map(|(_, s)| s)
        })
        .or_else(|| sections.section_by_name(endian, b".got").map(|(_, s)| s))?;
    if !got
        .sh_flags(endian)
        .contains(elf::SHF_ALLOC | elf::SHF_WRITE)
        || !plt
            .sh_flags(endian)
            .contains(elf::SHF_ALLOC | elf::SHF_EXECINSTR)
        || got.sh_type(endian) != elf::SHT_PROGBITS
        || plt.sh_type(endian) != elf::SHT_PROGBITS
        || relocations.sh_entsize(endian) != 8
    {
        return None;
    }
    let (entries, table_index) = relocations.rel(endian, data).ok()??;
    if table_index != symbols.section() {
        return None;
    }

    let got_start = u64::from(got.sh_addr(endian));
    let got_end = got_start.checked_add(u64::from(got.sh_size(endian)))?;
    let mut slots: BTreeMap<u64, Option<String>> = BTreeMap::new();
    for entry in entries {
        let address = u64::from(entry.r_offset(endian));
        if !address.is_multiple_of(4) || address < got_start || address.checked_add(4)? > got_end {
            continue;
        }
        let symbol_name = if entry.r_type(endian) == elf::R_ARM_JUMP_SLOT {
            entry
                .symbol(endian)
                .and_then(|index| symbols.symbol(index).ok())
                .filter(|symbol| {
                    symbol.st_type() == elf::STT_FUNC
                        && matches!(symbol.st_bind(), elf::STB_GLOBAL | elf::STB_WEAK)
                })
                .and_then(|symbol| symbols.symbol_name(endian, symbol).ok())
                .and_then(|name| std::str::from_utf8(name).ok())
                .filter(|name| {
                    !name.is_empty() && name.len() <= 256 && !name.chars().any(char::is_control)
                })
                .map(|name| format!("{name}@plt"))
        } else {
            None
        };
        slots
            .entry(address)
            .and_modify(|value| *value = None)
            .or_insert(symbol_name);
    }

    let plt_address = u64::from(plt.sh_addr(endian));
    let plt_bytes = plt.data(endian, data).ok()?;
    let words: Vec<u32> = plt_bytes
        .as_chunks::<4>()
        .0
        .iter()
        .map(|chunk| u32::from_le_bytes(*chunk))
        .collect();
    let mut stubs = BTreeMap::new();
    let mut index = 0usize;
    while index + 3 <= words.len() {
        let address = plt_address.checked_add(index as u64 * 4)?;
        if let Some(slot) =
            arm32_plt_slot(address, [words[index], words[index + 1], words[index + 2]])
            && let Some(Some(name)) = slots.get(&slot)
        {
            stubs.insert(address, name.clone());
            index += 3;
            continue;
        }
        index += 1;
    }
    Some(stubs)
}

fn arm32_plt_slot(address: u64, words: [u32; 3]) -> Option<u64> {
    let [add_pc, add_ip, ldr_pc] = words;
    // Canonical ARM32 PLT entry (GNU ld, gold, lld):
    //   add ip, pc, #imm1
    //   add ip, ip, #imm2
    //   ldr pc, [ip, #imm3]!
    if add_pc & 0xffff_f000 != 0xe28f_c000
        || add_ip & 0xffff_f000 != 0xe28c_c000
        || ldr_pc & 0xffff_f000 != 0xe5bc_f000
    {
        return None;
    }
    let expand_imm = |word: u32| -> u32 {
        let rot = ((word >> 8) & 0xf) * 2;
        (word & 0xff).rotate_right(rot)
    };
    let slot = (address as u32)
        .wrapping_add(8)
        .wrapping_add(expand_imm(add_pc))
        .wrapping_add(expand_imm(add_ip))
        .wrapping_add(ldr_pc & 0xfff);
    Some(u64::from(slot))
}

fn plt_slot(address: u64, bytes: &[u8; 16]) -> Option<u64> {
    let (words, _) = bytes.as_chunks::<4>();
    let [adrp, ldr, add, br] = std::array::from_fn(|index| u32::from_le_bytes(words[index]));
    // The canonical AArch64 PLT stub uses x16 to address the slot, loads x17
    // from it, advances x16 to that same slot, and jumps through x17.
    if adrp & 0x9f00_001f != 0x9000_0010
        || ldr & 0xffc0_03ff != 0xf940_0211
        || add & 0xffc0_03ff != 0x9100_0210
        || br != 0xd61f_0220
    {
        return None;
    }
    let load_offset = u64::from((ldr >> 10) & 0xfff) * 8;
    if load_offset != u64::from((add >> 10) & 0xfff) {
        return None;
    }
    let imm = i64::from(((adrp >> 5) & 0x7ffff) << 2 | ((adrp >> 29) & 3));
    let pages = (imm << 43) >> 43;
    (address & !0xfff)
        .checked_add_signed(pages * 4096)?
        .checked_add(load_offset)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn verifies_canonical_plt_registers_and_matching_offsets() {
        let words = [0xd000_20d0_u32, 0xf942_4611, 0x9112_2210, 0xd61f_0220];
        let bytes = |words: [u32; 4]| std::array::from_fn(|i| words[i / 4].to_le_bytes()[i % 4]);
        let address = 0x5b7_f310;

        assert_eq!(plt_slot(address, &bytes(words)), Some(0x5f9_9488));
        assert_eq!(
            plt_slot(address, &bytes([words[0], words[1], words[2], 0xd61f_0200])),
            None
        );
        assert_eq!(
            plt_slot(address, &bytes([words[0], words[1], 0x9112_4210, words[3]])),
            None
        );
    }

    #[test]
    fn verifies_canonical_arm32_plt_slot_calculation() {
        let words = [0xe28f_c60fu32, 0xe28c_ca60, 0xe5bc_fdec];
        assert_eq!(arm32_plt_slot(0x1ad1cc, words), Some(0x110_dfc0));
        assert_eq!(
            arm32_plt_slot(0x1ad1cc, [0xe1a0_0000, words[1], words[2]]),
            None
        );
    }
}
