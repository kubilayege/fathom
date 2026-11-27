use std::collections::{BTreeMap, BTreeSet, btree_map::Entry};

use object::elf;
use object::read::elf::{Dyn, ElfFile64, ProgramHeader, SectionHeader};
use object::{Architecture, Object, ObjectKind};

const IL2CPP_MAGIC: u32 = 0xfab1_1baf;
const METADATA_VERSION: u32 = 31;
const HEADER_SIZE: usize = 256;
const TYPE_RECORD_SIZE: usize = 88;
const METHOD_RECORD_SIZE: usize = 36;
const RELA_SIZE: usize = 24;
const TYPE_INTERFACE: u32 = 0x20;
const METHOD_STATIC: u16 = 0x10;
const METHOD_VIRTUAL: u16 = 0x40;

type Slot = (u64, u16);

#[derive(Debug, Eq, PartialEq)]
pub(crate) struct InterfaceMethod {
    pub(crate) interface_name: String,
    pub(crate) method_name: String,
    pub(crate) parameter_count: u16,
}

pub(crate) fn resolve(
    file: &object::File<'_>,
    metadata: &[u8],
    slots: impl IntoIterator<Item = Slot>,
) -> BTreeMap<Slot, InterfaceMethod> {
    let object::File::Elf64(image) = file else {
        return BTreeMap::new();
    };
    if file.architecture() != Architecture::Aarch64
        || !file.is_little_endian()
        || file.kind() != ObjectKind::Dynamic
    {
        return BTreeMap::new();
    }
    let Some(metadata) = Metadata::parse(metadata) else {
        return BTreeMap::new();
    };
    let slots: BTreeSet<_> = slots.into_iter().collect();
    if slots.is_empty() {
        return BTreeMap::new();
    }
    let Some(type_info) = got_type_indices(image, slots.iter().map(|&(got, _)| got)) else {
        return BTreeMap::new();
    };
    let owners = metadata.owners(type_info.values().copied().collect());
    slots
        .into_iter()
        .filter_map(|pair @ (got, slot)| {
            let owner = *owners.get(type_info.get(&got)?)?.as_ref()?;
            Some((pair, metadata.interface_slot(owner, slot)?))
        })
        .collect()
}

struct Metadata<'a> {
    strings: &'a [u8],
    methods: &'a [[u8; METHOD_RECORD_SIZE]],
    types: &'a [[u8; TYPE_RECORD_SIZE]],
}

impl<'a> Metadata<'a> {
    fn parse(data: &'a [u8]) -> Option<Self> {
        // Unity 6000.0's GlobalMetadataFileInternals.h, metadata version 31 only.
        if number32(data, 0)? != IL2CPP_MAGIC || number32(data, 4)? != METADATA_VERSION {
            return None;
        }
        let strings = table_range(data, 2)?;
        let methods = table_range(data, 5)?;
        let types = table_range(data, 19)?;
        if strings.end > methods.start || methods.end > types.start {
            return None;
        }
        let (methods, method_tail) = data[methods].as_chunks();
        let (types, type_tail) = data[types].as_chunks();
        if !method_tail.is_empty() || !type_tail.is_empty() {
            return None;
        }
        Some(Self {
            strings: &data[strings],
            methods,
            types,
        })
    }

    fn owners(&self, indices: BTreeSet<u32>) -> BTreeMap<u32, Option<usize>> {
        let mut owners = BTreeMap::new();
        for (index, row) in self.types.iter().enumerate() {
            let byval_type = number32(row, 8).expect("type row holds its by-value type index");
            if indices.contains(&byval_type) {
                owners
                    .entry(byval_type)
                    .and_modify(|owner| *owner = None)
                    .or_insert(Some(index));
            }
        }
        owners
    }

    fn interface_slot(&self, owner: usize, slot: u16) -> Option<InterfaceMethod> {
        let row = self.types.get(owner)?;
        if number32(row, 28)? & TYPE_INTERFACE == 0
            || number32(row, 12)? != u32::MAX // No nested type name reconstruction.
            || number32(row, 24)? != u32::MAX // No generic interface instantiations.
            || slot == u16::MAX
        {
            return None;
        }
        let mut methods = self
            .methods
            .get(records_range(number32(row, 36)?, number16(row, 64)?)?)?
            .iter()
            .filter(|method| number16(*method, 32) == Some(slot));
        let method = methods.next()?;
        let flags = number16(method, 28)?;
        let token = number32(method, 24)?;
        if methods.next().is_some()
            || usize::try_from(number32(method, 4)?).ok()? != owner
            || number32(method, 20)? != u32::MAX
            || token >> 24 != 6
            || token & 0x00ff_ffff == 0
            || flags & (METHOD_STATIC | METHOD_VIRTUAL) != METHOD_VIRTUAL
        {
            return None;
        }
        let name = self.string(number32(row, 0)?)?;
        let namespace = self.string(number32(row, 4)?)?;
        let method_name = self.string(number32(method, 0)?)?;
        if !identifier(name)
            || !identifier(method_name)
            || (!namespace.is_empty() && !namespace.split('.').all(identifier))
        {
            return None;
        }
        let qualified = if namespace.is_empty() {
            name.to_owned()
        } else {
            format!("{namespace}.{name}")
        };
        Some(InterfaceMethod {
            interface_name: qualified,
            method_name: method_name.to_owned(),
            parameter_count: number16(method, 34)?,
        })
    }

    fn string(&self, offset: u32) -> Option<&'a str> {
        let bytes = self.strings.get(usize::try_from(offset).ok()?..)?;
        let end = bytes.iter().take(512).position(|&byte| byte == 0)?;
        str::from_utf8(&bytes[..end]).ok()
    }
}

fn table_range(data: &[u8], header_index: usize) -> Option<std::ops::Range<usize>> {
    let field = 8 + header_index * 8;
    let start = usize::try_from(number32(data, field)?).ok()?;
    let length = usize::try_from(number32(data, field + 4)?).ok()?;
    let end = start.checked_add(length)?;
    (start >= HEADER_SIZE && end <= data.len()).then_some(start..end)
}

fn records_range(start: u32, count: u16) -> Option<std::ops::Range<usize>> {
    let start = usize::try_from(start).ok()?;
    Some(start..start.checked_add(usize::from(count))?)
}

fn identifier(name: &str) -> bool {
    let mut bytes = name.bytes();
    bytes
        .next()
        .is_some_and(|byte| byte.is_ascii_alphabetic() || byte == b'_')
        && bytes.all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
}

fn got_type_indices(
    image: &ElfFile64<'_>,
    addresses: impl IntoIterator<Item = u64>,
) -> Option<BTreeMap<u64, u32>> {
    let endian = image.endian();
    let sections = image.elf_section_table();
    let (_, got) = sections.section_by_name(endian, b".got")?;
    if got.sh_type(endian) != elf::SHT_PROGBITS
        || !got
            .sh_flags(endian)
            .contains(elf::SHF_ALLOC | elf::SHF_WRITE)
    {
        return None;
    }
    let got_start = got.sh_addr(endian);
    let got_end = got_start.checked_add(got.sh_size(endian))?;
    let wanted: BTreeSet<_> = addresses
        .into_iter()
        .filter(|&address| {
            address.is_multiple_of(8)
                && address >= got_start
                && address.checked_add(8).is_some_and(|end| end <= got_end)
                && loaded_data(image, address, 8, true).is_some()
        })
        .collect();
    if wanted.is_empty() {
        return Some(BTreeMap::new());
    }
    let relocations = dynamic_relocations(image)?;
    let mut targets = BTreeMap::new();
    for (address, info, addend) in relocations.iter().copied().flat_map(rela_rows) {
        // RELATIVE with symbol index zero is a local pointer, independent of load bias.
        let target = (info == u64::from(elf::R_AARCH64_RELATIVE.0))
            .then_some(addend)
            .filter(|target| target.is_multiple_of(8));
        for &word in wanted.range(relocation_words(address, info)?) {
            match targets.entry(word) {
                Entry::Vacant(entry) => {
                    entry.insert(target.filter(|_| word == address));
                }
                Entry::Occupied(mut entry) => {
                    entry.insert(None);
                }
            }
        }
    }
    let mut usage_words: BTreeMap<_, _> = targets
        .values()
        .flatten()
        .filter_map(|&address| {
            let bytes = loaded_data(image, address, 8, true)?;
            Some((address, type_info_index(number64(bytes, 0)?)?))
        })
        .collect();
    if usage_words.is_empty() {
        return Some(BTreeMap::new());
    }
    for (address, info, _) in relocations.iter().copied().flat_map(rela_rows) {
        // A dynamically overwritten word cannot be recovered from its initial file bytes.
        for word in relocation_words(address, info)?.step_by(8) {
            usage_words.remove(&word);
        }
        if usage_words.is_empty() {
            break;
        }
    }
    Some(
        targets
            .into_iter()
            .filter_map(|(got, target)| Some((got, *usage_words.get(&target?)?)))
            .collect(),
    )
}

fn relocation_words(address: u64, info: u64) -> Option<std::ops::RangeInclusive<u64>> {
    let size = match elf::RelocationType(info as u32) {
        elf::R_AARCH64_COPY => return None,
        elf::R_AARCH64_TLSDESC => 16,
        _ => 8,
    };
    Some((address & !7)..=(address.checked_add(size - 1)? & !7))
}

fn type_info_index(word: u64) -> Option<u32> {
    let word = u32::try_from(word).ok()?;
    // The low bit marks an uninitialized encoded metadata usage. Kind 1 is TypeInfo.
    (word >> 29 == 1 && word & 1 == 1).then_some((word & 0x1fff_fffe) >> 1)
}

fn dynamic_relocations<'a>(image: &ElfFile64<'a>) -> Option<Vec<&'a [[u8; RELA_SIZE]]>> {
    let endian = image.endian();
    let mut segments = image
        .elf_program_headers()
        .iter()
        .filter(|segment| segment.p_type(endian) == elf::PT_DYNAMIC);
    let dynamic = segments.next()?.dynamic(endian, image.data()).ok()??;
    if segments.next().is_some() {
        return None;
    }
    let mut tags = BTreeMap::new();
    let terminator = dynamic
        .iter()
        .position(|row| row.tag(endian) == elf::DT_NULL)?;
    for row in &dynamic[..terminator] {
        let tag = row.tag(endian);
        if matches!(
            tag,
            elf::DT_REL
                | elf::DT_RELSZ
                | elf::DT_RELENT
                | elf::DT_RELR
                | elf::DT_RELRENT
                | elf::DT_RELRSZ
                | elf::DT_ANDROID_REL
                | elf::DT_ANDROID_RELSZ
                | elf::DT_ANDROID_RELA
                | elf::DT_ANDROID_RELASZ
                | elf::DT_ANDROID_RELR
                | elf::DT_ANDROID_RELRENT
                | elf::DT_ANDROID_RELRSZ
        ) {
            return None;
        }
        if matches!(
            tag,
            elf::DT_RELA
                | elf::DT_RELASZ
                | elf::DT_RELAENT
                | elf::DT_JMPREL
                | elf::DT_PLTRELSZ
                | elf::DT_PLTREL
        ) && tags.insert(tag.0, row.val(endian)).is_some()
        {
            return None;
        }
    }
    if *tags.get(&elf::DT_RELAENT.0)? != RELA_SIZE as u64 {
        return None;
    }
    let address = *tags.get(&elf::DT_RELA.0)?;
    let size = *tags.get(&elf::DT_RELASZ.0)?;
    let mut tables = vec![rela_table(image, address, size)?];
    match (
        tags.get(&elf::DT_JMPREL.0),
        tags.get(&elf::DT_PLTRELSZ.0),
        tags.get(&elf::DT_PLTREL.0),
    ) {
        (None, None, None) => {}
        (Some(&plt), Some(&plt_size), Some(&kind))
            if kind == elf::DT_RELA.0 as u64
                && (address.checked_add(size)? <= plt || plt.checked_add(plt_size)? <= address) =>
        {
            tables.push(rela_table(image, plt, plt_size)?);
        }
        _ => return None,
    }
    Some(tables)
}

fn rela_table<'a>(image: &ElfFile64<'a>, address: u64, size: u64) -> Option<&'a [[u8; RELA_SIZE]]> {
    let (rows, tail) = loaded_data(image, address, size, false)?.as_chunks();
    tail.is_empty().then_some(rows)
}

fn rela_rows(table: &[[u8; RELA_SIZE]]) -> impl Iterator<Item = (u64, u64, u64)> {
    table.iter().map(|row| {
        let (fields, _) = row.as_chunks::<8>();
        let [address, info, addend] =
            std::array::from_fn(|index| u64::from_le_bytes(fields[index]));
        (address, info, addend)
    })
}

fn loaded_data<'a>(
    image: &ElfFile64<'a>,
    address: u64,
    size: u64,
    writable: bool,
) -> Option<&'a [u8]> {
    let endian = image.endian();
    let end = address.checked_add(size)?;
    let mut match_bytes = None;
    for segment in image.elf_program_headers() {
        if segment.p_type(endian) != elf::PT_LOAD || segment.p_memsz(endian) == 0 {
            continue;
        }
        let start = segment.p_vaddr(endian);
        let segment_end = start.checked_add(segment.p_memsz(endian))?;
        if end <= start || address >= segment_end {
            continue;
        }
        if start > address
            || end > segment_end
            || match_bytes.is_some()
            || (writable
                && (!segment.p_flags(endian).contains(elf::PF_W)
                    || segment.p_flags(endian).contains(elf::PF_X)))
        {
            return None;
        }
        match_bytes = Some(
            segment
                .data_range(endian, image.data(), address, size)
                .ok()??,
        );
    }
    match_bytes
}

fn number16(bytes: &[u8], at: usize) -> Option<u16> {
    Some(u16::from_le_bytes(
        bytes.get(at..at.checked_add(2)?)?.try_into().ok()?,
    ))
}

fn number32(bytes: &[u8], at: usize) -> Option<u32> {
    Some(u32::from_le_bytes(
        bytes.get(at..at.checked_add(4)?)?.try_into().ok()?,
    ))
}

fn number64(bytes: &[u8], at: usize) -> Option<u64> {
    Some(u64::from_le_bytes(
        bytes.get(at..at.checked_add(8)?)?.try_into().ok()?,
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    const STRINGS: &[u8] = b"\0Game.Simulation\0IWorld\0get_Duration\0Deliver\0";
    const METHODS: usize = HEADER_SIZE + STRINGS.len();
    const TYPES: usize = METHODS + METHOD_RECORD_SIZE * 2;

    fn put32(bytes: &mut [u8], at: usize, value: u32) {
        bytes[at..at + 4].copy_from_slice(&value.to_le_bytes());
    }

    fn put16(bytes: &mut [u8], at: usize, value: u16) {
        bytes[at..at + 2].copy_from_slice(&value.to_le_bytes());
    }

    fn fixture() -> Vec<u8> {
        let mut data = vec![0; TYPES + TYPE_RECORD_SIZE];
        put32(&mut data, 0, IL2CPP_MAGIC);
        put32(&mut data, 4, METADATA_VERSION);
        for (table, offset, length) in [
            (2, HEADER_SIZE, STRINGS.len()),
            (5, METHODS, METHOD_RECORD_SIZE * 2),
            (19, TYPES, TYPE_RECORD_SIZE),
        ] {
            put32(&mut data, 8 + table * 8, offset as u32);
            put32(&mut data, 12 + table * 8, length as u32);
        }
        data[HEADER_SIZE..METHODS].copy_from_slice(STRINGS);
        let offset_of = |name: &[u8]| {
            STRINGS
                .windows(name.len())
                .position(|window| window == name)
                .unwrap() as u32
        };
        put32(&mut data, TYPES, offset_of(b"IWorld"));
        put32(&mut data, TYPES + 4, offset_of(b"Game.Simulation"));
        put32(&mut data, TYPES + 8, 29735);
        put32(&mut data, TYPES + 12, u32::MAX);
        put32(&mut data, TYPES + 24, u32::MAX);
        put32(&mut data, TYPES + 28, TYPE_INTERFACE);
        put16(&mut data, TYPES + 64, 2);
        for (index, name, slot) in [(0, &b"get_Duration"[..], 0), (1, &b"Deliver"[..], 5)] {
            let row = METHODS + index * METHOD_RECORD_SIZE;
            put32(&mut data, row, offset_of(name));
            put32(&mut data, row + 20, u32::MAX);
            put32(&mut data, row + 24, 0x0600_0001 + index as u32);
            put16(&mut data, row + 28, METHOD_VIRTUAL);
            put16(&mut data, row + 32, slot);
            put16(&mut data, row + 34, index as u16);
        }
        data
    }

    #[test]
    fn resolves_metadata_type_info_and_interface_slots() {
        let data = fixture();
        let metadata = Metadata::parse(&data).unwrap();
        let type_index = type_info_index(0x2000_e84f).unwrap();
        assert_eq!(
            metadata.owners(BTreeSet::from([type_index]))[&type_index],
            Some(0)
        );
        assert_eq!(
            metadata.interface_slot(0, 0),
            Some(InterfaceMethod {
                interface_name: "Game.Simulation.IWorld".into(),
                method_name: "get_Duration".into(),
                parameter_count: 0,
            })
        );
        assert_eq!(
            metadata.interface_slot(0, 5),
            Some(InterfaceMethod {
                interface_name: "Game.Simulation.IWorld".into(),
                method_name: "Deliver".into(),
                parameter_count: 1,
            })
        );
        assert_eq!(metadata.interface_slot(0, 1), None);
        assert_eq!(type_info_index(0x2000_e84e), None);
        assert_eq!(type_info_index(0x4000_e84f), None);
        assert_eq!(type_info_index(0x1_2000_e84f), None);
    }

    #[test]
    fn skips_duplicate_slots_and_incompatible_metadata() {
        let mut data = fixture();
        put16(&mut data, METHODS + METHOD_RECORD_SIZE + 32, 0);
        assert_eq!(Metadata::parse(&data).unwrap().interface_slot(0, 0), None);
        assert!(Metadata::parse(&data[..data.len() - 1]).is_none());
        put32(&mut data, 4, 29);
        assert!(Metadata::parse(&data).is_none());
    }
}
