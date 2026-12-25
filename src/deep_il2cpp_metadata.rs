use std::collections::{BTreeMap, BTreeSet, btree_map::Entry};

use object::elf;
use object::read::elf::{Dyn, ElfFile64, ProgramHeader, SectionHeader};
use object::{Architecture, Object, ObjectKind};

const IL2CPP_MAGIC: u32 = 0xfab1_1baf;
const VERSIONS: [u32; 6] = [24, 27, 29, 31, 39, 107];
const RELA_SIZE: usize = 24;
const RELR_SIZE: usize = 8;
const SHT_RELR_RAW: u32 = 19;
const SHT_ANDROID_RELR_RAW: u32 = 0x6fff_ff00;
const APS2_MAGIC: &[u8; 4] = b"APS2";
const RELOCATION_GROUPED_BY_INFO_FLAG: u64 = 1;
const RELOCATION_GROUPED_BY_OFFSET_DELTA_FLAG: u64 = 2;
const RELOCATION_GROUPED_BY_ADDEND_FLAG: u64 = 4;
const RELOCATION_GROUP_HAS_ADDEND_FLAG: u64 = 8;
const RELOCATION_GROUP_KNOWN_FLAGS: u64 = RELOCATION_GROUPED_BY_INFO_FLAG
    | RELOCATION_GROUPED_BY_OFFSET_DELTA_FLAG
    | RELOCATION_GROUPED_BY_ADDEND_FLAG
    | RELOCATION_GROUP_HAS_ADDEND_FLAG;
const TYPE_INTERFACE: u32 = 0x20;
const METHOD_STATIC: u16 = 0x10;
const METHOD_VIRTUAL: u16 = 0x40;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Layout {
    V24_0,
    V24_1,
    V24_2,
    V27,
    V29,
    V31,
    V39,
    V107,
}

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
    if metadata.version < 27 {
        // Pre-v27 uses Il2CppMetadataRegistration.metadataUsages instead of
        // encoded uninitialized GOT usage words.
        return BTreeMap::new();
    }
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

#[derive(Clone, Copy)]
struct Widths {
    ty: usize,
    def: usize,
    container: usize,
    parameter: usize,
    field: usize,
    /// The event, property, nested type, interface and interface offset
    /// starts of a type together with its vtable start.
    other_starts: usize,
}

fn index_width(count: usize) -> usize {
    if count <= 0xff {
        1
    } else if count <= 0xffff {
        2
    } else {
        4
    }
}

struct Cursor<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl<'a> Cursor<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, at: 0 }
    }

    fn skip(&mut self, n: usize) -> Option<()> {
        let next = self.at.checked_add(n)?;
        (next <= self.bytes.len()).then(|| self.at = next)
    }

    fn u16(&mut self) -> Option<u16> {
        let value = number16(self.bytes, self.at)?;
        self.at += 2;
        Some(value)
    }

    fn u32(&mut self) -> Option<u32> {
        let value = number32(self.bytes, self.at)?;
        self.at += 4;
        Some(value)
    }

    fn index(&mut self, width: usize) -> Option<u32> {
        let value = match width {
            1 => {
                let byte = *self.bytes.get(self.at)?;
                if byte == u8::MAX {
                    u32::MAX
                } else {
                    u32::from(byte)
                }
            }
            2 => {
                let half = number16(self.bytes, self.at)?;
                if half == u16::MAX {
                    u32::MAX
                } else {
                    u32::from(half)
                }
            }
            4 => number32(self.bytes, self.at)?,
            _ => return None,
        };
        self.at += width;
        Some(value)
    }
}

struct Metadata<'a> {
    version: u32,
    layout: Layout,
    widths: Widths,
    strings: &'a [u8],
    methods: &'a [u8],
    method_row_size: usize,
    types: &'a [u8],
    type_row_size: usize,
}

impl<'a> Metadata<'a> {
    fn parse(data: &'a [u8]) -> Option<Self> {
        if number32(data, 0)? != IL2CPP_MAGIC {
            return None;
        }
        let version = number32(data, 4)?;
        if !VERSIONS.contains(&version) {
            return None;
        }
        let v39 = version >= 39;
        let entry = if v39 { 12 } else { 8 };
        let header_sections = if version == 24 {
            let min_offset = (0..20usize)
                .filter_map(|i| {
                    let off = usize::try_from(number32(data, 8 + i * 8)?).ok()?;
                    (off > 0).then_some(off)
                })
                .min();
            let methods_len = usize::try_from(number32(data, 12 + 5 * 8)?).ok()?;
            let types_len = usize::try_from(number32(data, 12 + 19 * 8)?).ok()?;
            let v24_0_rows = methods_len.is_multiple_of(56) && types_len.is_multiple_of(104);
            let v24_1_rows = methods_len.is_multiple_of(52) && types_len.is_multiple_of(100);
            let v24_2_rows = methods_len.is_multiple_of(32) && types_len.is_multiple_of(92);
            if min_offset == Some(264)
                || (v24_2_rows && !v24_0_rows && !v24_1_rows && (methods_len > 0 || types_len > 0))
            {
                32
            } else {
                33
            }
        } else if version >= 107 {
            32
        } else {
            31
        };
        let header_size = 8 + header_sections * entry;
        let strings = table_range(data, 2, entry, header_size)?;
        let methods = table_range(data, 5, entry, header_size)?;
        let types = table_range(data, 19, entry, header_size)?;
        if strings.end > methods.start || methods.end > types.start {
            return None;
        }
        let widths = if v39 {
            let parameters = table_count(data, 10)?;
            let ty = if parameters > 0 {
                let param_bytes = table_range(data, 10, entry, header_size)?;
                param_bytes
                    .len()
                    .checked_div(parameters)
                    .and_then(|row| row.checked_sub(8))
                    .filter(|width| matches!(width, 1 | 2 | 4))?
            } else {
                4
            };
            Widths {
                ty,
                def: index_width(table_count(data, 19)?),
                container: index_width(table_count(data, 14)?),
                parameter: index_width(parameters),
                field: if version >= 107 {
                    index_width(table_count(data, 11)?)
                } else {
                    4
                },
                other_starts: if version >= 107 {
                    let mut bytes = 4;
                    for table in [3, 4, 15, 16, 18] {
                        bytes += index_width(table_count(data, table)?);
                    }
                    bytes
                } else {
                    24
                },
            }
        } else {
            Widths {
                ty: 4,
                def: 4,
                container: 4,
                parameter: 4,
                field: 4,
                other_starts: 24,
            }
        };
        let methods = &data[methods];
        let types = &data[types];
        let layout = match version {
            24 if header_sections == 32 => Layout::V24_2,
            24 => {
                let v24_0_fits =
                    methods.len().is_multiple_of(56) && types.len().is_multiple_of(104);
                let v24_1_fits =
                    methods.len().is_multiple_of(52) && types.len().is_multiple_of(100);
                if v24_0_fits && !v24_1_fits {
                    Layout::V24_0
                } else if v24_1_fits && !v24_0_fits {
                    Layout::V24_1
                } else if v24_0_fits {
                    let images = table_range(data, 21, entry, header_size).map(|r| &data[r]);
                    if images.is_some_and(|img| {
                        !img.is_empty()
                            && img.len().is_multiple_of(32)
                            && img.chunks_exact(32).all(|r| number32(r, 28) == Some(1))
                    }) {
                        Layout::V24_0
                    } else {
                        Layout::V24_1
                    }
                } else {
                    Layout::V24_1
                }
            }
            27 => Layout::V27,
            29 => Layout::V29,
            31 => Layout::V31,
            39 => Layout::V39,
            _ => Layout::V107,
        };
        let method_row_size = match layout {
            Layout::V24_0 => 56,
            Layout::V24_1 => 52,
            Layout::V24_2 | Layout::V27 | Layout::V29 => 32,
            Layout::V31 | Layout::V39 | Layout::V107 => {
                20 + widths.def + widths.ty + widths.parameter + widths.container
            }
        };
        let type_row_size = match layout {
            Layout::V24_0 => 104,
            Layout::V24_1 => 100,
            Layout::V24_2 => 92,
            Layout::V27 | Layout::V29 | Layout::V31 => 88,
            Layout::V39 | Layout::V107 => {
                40 + 3 * widths.ty + widths.container + widths.field + widths.other_starts
            }
        };
        if !methods.len().is_multiple_of(method_row_size)
            || !types.len().is_multiple_of(type_row_size)
        {
            return None;
        }
        if v39
            && (methods.len() / method_row_size != table_count(data, 5)?
                || types.len() / type_row_size != table_count(data, 19)?)
        {
            return None;
        }
        Some(Self {
            version,
            layout,
            widths,
            strings: &data[strings],
            methods,
            method_row_size,
            types,
            type_row_size,
        })
    }

    fn type_row(&self, index: usize) -> Option<&'a [u8]> {
        let start = index.checked_mul(self.type_row_size)?;
        self.types
            .get(start..start.checked_add(self.type_row_size)?)
    }

    fn method_row(&self, index: usize) -> Option<&'a [u8]> {
        let start = index.checked_mul(self.method_row_size)?;
        self.methods
            .get(start..start.checked_add(self.method_row_size)?)
    }

    fn owners(&self, indices: BTreeSet<u32>) -> BTreeMap<u32, Option<usize>> {
        let mut owners = BTreeMap::new();
        let count = self.types.len() / self.type_row_size;
        for index in 0..count {
            let row = self.type_row(index).expect("in-range type row");
            let mut c = Cursor::new(row);
            c.skip(8).expect("type row header");
            if self.layout == Layout::V24_0 {
                c.skip(4).expect("v24.0 custom attribute index");
            }
            let byval_type = c
                .index(self.widths.ty)
                .expect("type row holds its by-value type index");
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
        let row = self.type_row(owner)?;
        let mut c = Cursor::new(row);
        let name_offset = c.u32()?;
        let namespace_offset = c.u32()?;
        if self.layout == Layout::V24_0 {
            c.skip(4)?; // customAttributeIndex
        }
        let _byval_type = c.index(self.widths.ty)?;
        if self.version == 24 {
            c.skip(4)?; // byrefTypeIndex
        }
        let declaring_type = c.index(self.widths.ty)?;
        let _parent_type = c.index(self.widths.ty)?;
        if self.version < 39 {
            let _element_type = c.index(self.widths.ty)?;
        }
        if matches!(self.layout, Layout::V24_0 | Layout::V24_1) {
            c.skip(8)?; // rgctxStartIndex + rgctxCount
        }
        let generic_container = c.index(self.widths.container)?;
        let type_flags = c.u32()?;
        let _field_start = c.index(self.widths.field)?;
        let method_start = c.u32()?;
        c.skip(self.widths.other_starts)?;
        let method_count = c.u16()?;

        if type_flags & TYPE_INTERFACE == 0
            || declaring_type != u32::MAX // No nested type name reconstruction.
            || generic_container != u32::MAX // No generic interface instantiations.
            || slot == u16::MAX
        {
            return None;
        }
        let range = records_range(method_start, method_count)?;
        let mut matched = None;
        for method_index in range {
            let method = self.method_row(method_index)?;
            let mut mc = Cursor::new(method);
            let m_name_offset = mc.u32()?;
            let m_declaring = mc.index(self.widths.def)?;
            let _return_type = mc.index(self.widths.ty)?;
            if self.version >= 31 {
                mc.skip(4)?; // return_parameter_token
            }
            let _parameter_start = mc.index(self.widths.parameter)?;
            if self.layout == Layout::V24_0 {
                mc.skip(4)?; // customAttributeIndex
            }
            let m_generic = mc.index(self.widths.container)?;
            if matches!(self.layout, Layout::V24_0 | Layout::V24_1) {
                mc.skip(20)?; // methodIndex, invokerIndex, delegateWrapperIndex, rgctxStartIndex, rgctxCount
            }
            let token = mc.u32()?;
            let flags = mc.u16()?;
            mc.skip(2)?; // iflags
            let m_slot = mc.u16()?;
            let parameter_count = mc.u16()?;
            if m_slot != slot {
                continue;
            }
            if matched.is_some() {
                return None;
            }
            matched = Some((
                m_name_offset,
                m_declaring,
                m_generic,
                token,
                flags,
                parameter_count,
            ));
        }
        let (m_name_offset, m_declaring, m_generic, token, flags, parameter_count) = matched?;
        if usize::try_from(m_declaring).ok()? != owner
            || m_generic != u32::MAX
            || token >> 24 != 6
            || token & 0x00ff_ffff == 0
            || flags & (METHOD_STATIC | METHOD_VIRTUAL) != METHOD_VIRTUAL
        {
            return None;
        }
        let name = self.string(name_offset)?;
        let namespace = self.string(namespace_offset)?;
        let method_name = self.string(m_name_offset)?;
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
            parameter_count,
        })
    }

    fn string(&self, offset: u32) -> Option<&'a str> {
        let bytes = self.strings.get(usize::try_from(offset).ok()?..)?;
        let end = bytes.iter().take(512).position(|&byte| byte == 0)?;
        str::from_utf8(&bytes[..end]).ok()
    }
}

fn table_range(
    data: &[u8],
    header_index: usize,
    entry: usize,
    header_size: usize,
) -> Option<std::ops::Range<usize>> {
    let field = 8 + header_index * entry;
    let start = usize::try_from(number32(data, field)?).ok()?;
    let length = usize::try_from(number32(data, field + 4)?).ok()?;
    let end = start.checked_add(length)?;
    (start >= header_size && end <= data.len()).then_some(start..end)
}

fn table_count(data: &[u8], header_index: usize) -> Option<usize> {
    usize::try_from(number32(data, 16 + header_index * 12)?).ok()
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
    let max_relocs = (image.data().len() as u64).max(4096);
    let mut targets = BTreeMap::new();
    for &table in &relocations {
        table.for_each(max_relocs, |address, info, addend| {
            // RELATIVE with symbol index zero is a local pointer, independent of load bias.
            for &word in wanted.range(relocation_words(address, info)?) {
                match targets.entry(word) {
                    Entry::Vacant(entry) => {
                        let target = (word == address
                            && info == u64::from(elf::R_AARCH64_RELATIVE.0))
                        .then(|| match addend {
                            RelocAddend::Explicit(value) => Some(value),
                            RelocAddend::InPlace => loaded_data(image, address, 8, true)
                                .and_then(|bytes| number64(bytes, 0)),
                        })
                        .flatten()
                        .filter(|target| target.is_multiple_of(8));
                        entry.insert(target);
                    }
                    Entry::Occupied(mut entry) => {
                        entry.insert(None);
                    }
                }
            }
            Some(())
        })?;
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
    for &table in &relocations {
        if usage_words.is_empty() {
            break;
        }
        table.for_each(max_relocs, |address, info, _| {
            // A dynamically overwritten word cannot be recovered from its initial file bytes.
            for word in relocation_words(address, info)?.step_by(8) {
                usage_words.remove(&word);
            }
            Some(())
        })?;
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

#[derive(Clone, Copy)]
enum RelocAddend {
    Explicit(u64),
    InPlace,
}

#[derive(Clone, Copy)]
enum RelocationTable<'a> {
    Rela(&'a [[u8; RELA_SIZE]]),
    AndroidRela(&'a [u8]),
    AndroidRel(&'a [u8]),
    Relr(&'a [[u8; RELR_SIZE]]),
}

impl<'a> RelocationTable<'a> {
    fn for_each(
        self,
        max_relocs: u64,
        mut visit: impl FnMut(u64, u64, RelocAddend) -> Option<()>,
    ) -> Option<()> {
        match self {
            Self::Rela(rows) => {
                for (address, info, addend) in rela_rows(rows) {
                    visit(address, info, RelocAddend::Explicit(addend))?;
                }
                Some(())
            }
            Self::AndroidRela(bytes) => {
                for_each_android_packed_reloc(bytes, true, max_relocs, |address, info, addend| {
                    visit(address, info, RelocAddend::Explicit(addend as u64))
                })
            }
            Self::AndroidRel(bytes) => {
                for_each_android_packed_reloc(bytes, false, max_relocs, |address, info, _| {
                    visit(address, info, RelocAddend::InPlace)
                })
            }
            Self::Relr(entries) => {
                let info = u64::from(elf::R_AARCH64_RELATIVE.0);
                for_each_relr_entries(entries, |address| {
                    visit(address, info, RelocAddend::InPlace)
                })
            }
        }
    }
}

fn dynamic_relocations<'a>(image: &ElfFile64<'a>) -> Option<Vec<RelocationTable<'a>>> {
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
        if matches!(tag, elf::DT_REL | elf::DT_RELSZ | elf::DT_RELENT) {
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
        ) && tags.insert(tag.0, row.val(endian)).is_some()
        {
            return None;
        }
    }
    let mut tables = Vec::new();
    let mut ranges: Vec<(u64, u64)> = Vec::new();
    match (
        tags.get(&elf::DT_RELA.0),
        tags.get(&elf::DT_RELASZ.0),
        tags.get(&elf::DT_RELAENT.0),
    ) {
        (None, None, None) => {}
        (None, None, Some(&ent))
            if ent == RELA_SIZE as u64 && tags.contains_key(&elf::DT_JMPREL.0) => {}
        (Some(&address), Some(&size), Some(&ent)) if ent == RELA_SIZE as u64 => {
            tables.push(RelocationTable::Rela(rela_table(image, address, size)?));
            ranges.push((address, size));
        }
        _ => return None,
    }
    match (
        tags.get(&elf::DT_JMPREL.0),
        tags.get(&elf::DT_PLTRELSZ.0),
        tags.get(&elf::DT_PLTREL.0),
    ) {
        (None, None, None) => {}
        (Some(&plt), Some(&plt_size), Some(&kind)) if kind == elf::DT_RELA.0 as u64 => {
            tables.push(RelocationTable::Rela(rela_table(image, plt, plt_size)?));
            ranges.push((plt, plt_size));
        }
        _ => return None,
    }
    match (
        tags.get(&elf::DT_ANDROID_RELA.0),
        tags.get(&elf::DT_ANDROID_RELASZ.0),
    ) {
        (None, None) => {}
        (Some(&address), Some(&size)) => {
            let bytes = loaded_data(image, address, size, false)?;
            tables.push(RelocationTable::AndroidRela(bytes));
            ranges.push((address, size));
        }
        _ => return None,
    }
    match (
        tags.get(&elf::DT_ANDROID_REL.0),
        tags.get(&elf::DT_ANDROID_RELSZ.0),
    ) {
        (None, None) => {}
        (Some(&address), Some(&size)) => {
            let bytes = loaded_data(image, address, size, false)?;
            tables.push(RelocationTable::AndroidRel(bytes));
            ranges.push((address, size));
        }
        _ => return None,
    }
    let has_std_relr = tags.contains_key(&elf::DT_RELR.0)
        || tags.contains_key(&elf::DT_RELRSZ.0)
        || tags.contains_key(&elf::DT_RELRENT.0);
    let has_android_relr = tags.contains_key(&elf::DT_ANDROID_RELR.0)
        || tags.contains_key(&elf::DT_ANDROID_RELRSZ.0)
        || tags.contains_key(&elf::DT_ANDROID_RELRENT.0);
    if has_std_relr && has_android_relr {
        return None;
    }
    let relr_tags = if has_std_relr {
        Some((elf::DT_RELR.0, elf::DT_RELRSZ.0, elf::DT_RELRENT.0))
    } else if has_android_relr {
        Some((
            elf::DT_ANDROID_RELR.0,
            elf::DT_ANDROID_RELRSZ.0,
            elf::DT_ANDROID_RELRENT.0,
        ))
    } else {
        None
    };
    if let Some((addr_tag, size_tag, ent_tag)) = relr_tags {
        let (&address, &size, &ent) = (
            tags.get(&addr_tag)?,
            tags.get(&size_tag)?,
            tags.get(&ent_tag)?,
        );
        if ent != RELR_SIZE as u64 {
            return None;
        }
        tables.push(RelocationTable::Relr(relr_table(image, address, size)?));
        ranges.push((address, size));
    } else {
        for section in image.elf_section_table().iter() {
            if !matches!(
                section.sh_type(endian).0,
                SHT_RELR_RAW | SHT_ANDROID_RELR_RAW
            ) || !section.sh_flags(endian).contains(elf::SHF_ALLOC)
            {
                continue;
            }
            if section.sh_entsize(endian) != RELR_SIZE as u64 {
                return None;
            }
            let address = section.sh_addr(endian);
            let size = section.sh_size(endian);
            tables.push(RelocationTable::Relr(relr_table(image, address, size)?));
            ranges.push((address, size));
        }
    }
    if tables.is_empty() {
        return None;
    }
    for (index, &(a_start, a_size)) in ranges.iter().enumerate() {
        let a_end = a_start.checked_add(a_size)?;
        if a_size == 0 {
            continue;
        }
        for &(b_start, b_size) in &ranges[index + 1..] {
            let b_end = b_start.checked_add(b_size)?;
            if b_size == 0 {
                continue;
            }
            if a_start < b_end && b_start < a_end {
                return None;
            }
        }
    }
    Some(tables)
}

fn rela_table<'a>(image: &ElfFile64<'a>, address: u64, size: u64) -> Option<&'a [[u8; RELA_SIZE]]> {
    if size == 0 {
        return Some(&[]);
    }
    let (rows, tail) = loaded_data(image, address, size, false)?.as_chunks();
    tail.is_empty().then_some(rows)
}

fn relr_table<'a>(image: &ElfFile64<'a>, address: u64, size: u64) -> Option<&'a [[u8; RELR_SIZE]]> {
    if size == 0 {
        return Some(&[]);
    }
    let (entries, tail) = loaded_data(image, address, size, false)?.as_chunks();
    tail.is_empty().then_some(entries)
}

fn rela_rows(table: &[[u8; RELA_SIZE]]) -> impl Iterator<Item = (u64, u64, u64)> {
    table.iter().map(|row| {
        let (fields, _) = row.as_chunks::<8>();
        let [address, info, addend] =
            std::array::from_fn(|index| u64::from_le_bytes(fields[index]));
        (address, info, addend)
    })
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

fn for_each_relr_entries(
    entries: &[[u8; RELR_SIZE]],
    mut visit: impl FnMut(u64) -> Option<()>,
) -> Option<()> {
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

    const HEADER_SIZE: usize = 8 + 31 * 8;
    const TYPE_RECORD_SIZE: usize = 88;
    const METHOD_RECORD_SIZE: usize = 36;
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
        put32(&mut data, 4, 31);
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

    fn fixture_v39() -> Vec<u8> {
        // v39 with variable index widths: ty=2 (from 10-byte parameter rows),
        // def=1 (1 type), container=1 (0 containers), parameter=1 (1 parameter).
        let header = 8 + 31 * 12;
        let param_row = 8 + 2; // ty width = 2
        let method_row = 20 + 1 + 2 + 1 + 1; // 25 bytes
        let type_row = 68 + 3 * 2 + 1; // 75 bytes
        let strings_at = header;
        let methods_at = strings_at + STRINGS.len();
        let params_at = methods_at + method_row * 2;
        let types_at = params_at + param_row;
        let mut data = vec![0; types_at + type_row];
        put32(&mut data, 0, IL2CPP_MAGIC);
        put32(&mut data, 4, 39);
        for (table, offset, length, count) in [
            (2, strings_at, STRINGS.len(), STRINGS.len()),
            (5, methods_at, method_row * 2, 2),
            (10, params_at, param_row, 1),
            (19, types_at, type_row, 1),
        ] {
            put32(&mut data, 8 + table * 12, offset as u32);
            put32(&mut data, 12 + table * 12, length as u32);
            put32(&mut data, 16 + table * 12, count as u32);
        }
        data[strings_at..methods_at].copy_from_slice(STRINGS);
        let offset_of = |name: &[u8]| {
            STRINGS
                .windows(name.len())
                .position(|window| window == name)
                .unwrap() as u32
        };
        // TypeDef row: name(4), ns(4), byval(2), declaring(2), parent(2),
        // generic_container(1), flags(4), field_start(4), method_start(4),
        // skip 24, method_count(2).
        put32(&mut data, types_at, offset_of(b"IWorld"));
        put32(&mut data, types_at + 4, offset_of(b"Game.Simulation"));
        put16(&mut data, types_at + 8, 29735);
        put16(&mut data, types_at + 10, u16::MAX);
        put16(&mut data, types_at + 12, u16::MAX);
        data[types_at + 14] = u8::MAX;
        put32(&mut data, types_at + 15, TYPE_INTERFACE);
        put32(&mut data, types_at + 23, 0);
        put16(&mut data, types_at + 51, 2);
        // MethodDef row: name(4), declaring(1), ret(2), ret_param_tok(4),
        // param_start(1), generic_container(1), token(4), flags(2), iflags(2),
        // slot(2), param_count(2).
        for (index, name, slot) in [(0, &b"get_Duration"[..], 0), (1, &b"Deliver"[..], 5)] {
            let row = methods_at + index * method_row;
            put32(&mut data, row, offset_of(name));
            data[row + 4] = 0; // owner 0
            data[row + 12] = u8::MAX; // no generic container
            put32(&mut data, row + 13, 0x0600_0001 + index as u32);
            put16(&mut data, row + 17, METHOD_VIRTUAL);
            put16(&mut data, row + 21, slot);
            put16(&mut data, row + 23, index as u16);
        }
        data
    }

    fn fixture_pre_v31(version: u32, layout: Layout) -> Vec<u8> {
        let sections = match layout {
            Layout::V24_0 | Layout::V24_1 => 33,
            Layout::V24_2 => 32,
            _ => 31,
        };
        let header = 8 + sections * 8;
        let method_row = match layout {
            Layout::V24_0 => 56,
            Layout::V24_1 => 52,
            _ => 32,
        };
        let type_row = match layout {
            Layout::V24_0 => 104,
            Layout::V24_1 => 100,
            Layout::V24_2 => 92,
            _ => 88,
        };
        let strings_at = header;
        let methods_at = strings_at + STRINGS.len();
        let types_at = methods_at + method_row * 2;
        let mut data = vec![0; types_at + type_row];
        put32(&mut data, 0, IL2CPP_MAGIC);
        put32(&mut data, 4, version);
        put32(&mut data, 8, header as u32); // first_offset
        for (table, offset, length) in [
            (2, strings_at, STRINGS.len()),
            (5, methods_at, method_row * 2),
            (19, types_at, type_row),
        ] {
            put32(&mut data, 8 + table * 8, offset as u32);
            put32(&mut data, 12 + table * 8, length as u32);
        }
        data[strings_at..methods_at].copy_from_slice(STRINGS);
        let offset_of = |name: &[u8]| {
            STRINGS
                .windows(name.len())
                .position(|window| window == name)
                .unwrap() as u32
        };
        // TypeDef row
        let mut t = types_at;
        put32(&mut data, t, offset_of(b"IWorld"));
        t += 4;
        put32(&mut data, t, offset_of(b"Game.Simulation"));
        t += 4;
        if layout == Layout::V24_0 {
            t += 4; // customAttributeIndex
        }
        put32(&mut data, t, 29735); // byval
        t += 4;
        if version == 24 {
            t += 4; // byrefTypeIndex
        }
        put32(&mut data, t, u32::MAX); // declaringTypeIndex
        t += 4;
        put32(&mut data, t, u32::MAX); // parentIndex
        t += 4;
        put32(&mut data, t, u32::MAX); // elementTypeIndex
        t += 4;
        if matches!(layout, Layout::V24_0 | Layout::V24_1) {
            t += 8; // rgctxStartIndex + rgctxCount
        }
        put32(&mut data, t, u32::MAX); // genericContainerIndex
        t += 4;
        put32(&mut data, t, TYPE_INTERFACE); // flags
        t += 4;
        t += 4; // fieldStart
        put32(&mut data, t, 0); // methodStart
        t += 4;
        t += 24;
        put16(&mut data, t, 2); // methodCount
        // MethodDef rows
        for (index, name, slot) in [(0, &b"get_Duration"[..], 0), (1, &b"Deliver"[..], 5)] {
            let mut m = methods_at + index * method_row;
            put32(&mut data, m, offset_of(name));
            m += 4;
            put32(&mut data, m, 0); // declaringType
            m += 4;
            m += 4; // returnType
            m += 4; // parameterStart
            if layout == Layout::V24_0 {
                m += 4; // customAttributeIndex
            }
            put32(&mut data, m, u32::MAX); // genericContainerIndex
            m += 4;
            if matches!(layout, Layout::V24_0 | Layout::V24_1) {
                m += 20; // methodIndex..rgctxCount
            }
            put32(&mut data, m, 0x0600_0001 + index as u32);
            m += 4;
            put16(&mut data, m, METHOD_VIRTUAL);
            m += 4; // flags + iflags
            put16(&mut data, m, slot);
            m += 2;
            put16(&mut data, m, index as u16);
        }
        data
    }

    #[test]
    fn resolves_metadata_type_info_and_interface_slots() {
        for data in [
            fixture_pre_v31(24, Layout::V24_0),
            fixture_pre_v31(24, Layout::V24_1),
            fixture_pre_v31(24, Layout::V24_2),
            fixture_pre_v31(27, Layout::V27),
            fixture_pre_v31(29, Layout::V29),
            fixture(),
            fixture_v39(),
        ] {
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
        }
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
        put32(&mut data, 4, 23);
        assert!(Metadata::parse(&data).is_none());
    }

    fn put64(bytes: &mut [u8], at: usize, value: u64) {
        bytes[at..at + 8].copy_from_slice(&value.to_le_bytes());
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

    /// Minimal AArch64 `ET_DYN` ELF64 with a single writable `PT_LOAD` at `BASE`,
    /// `PT_DYNAMIC` at `0x100`, relocation payload(s) at `0x200..0x400`,
    /// `.got` at `BASE + 0x400..0x700`, `.data` usage words at `BASE + 0x700..0x780`,
    /// and section headers (`.shstrtab`, `.got`, plus optional `.relr.dyn`).
    fn synthetic_elf(
        tags: &[(i64, u64)],
        payloads: &[(usize, &[u8])],
        got_words: &[(usize, u64)],
        data_words: &[(usize, u64)],
        relr_section: Option<(u32, u64, u64)>,
    ) -> Vec<u8> {
        const BASE: u64 = 0x1000;
        const FILE_SIZE: usize = 0xa00;
        const SHSTR_OFF: usize = 0x780;
        const SHDR_OFF: usize = 0x800;

        let mut buf = vec![0u8; FILE_SIZE];
        // ELF64 little-endian ET_DYN EM_AARCH64
        buf[0..7].copy_from_slice(&[0x7f, b'E', b'L', b'F', 2, 1, 1]);
        put16(&mut buf, 16, elf::ET_DYN.0);
        put16(&mut buf, 18, elf::EM_AARCH64.0);
        put32(&mut buf, 20, 1);
        put64(&mut buf, 0x20, 0x40); // e_phoff
        put64(&mut buf, 0x28, SHDR_OFF as u64); // e_shoff
        put16(&mut buf, 0x34, 64); // e_ehsize
        put16(&mut buf, 0x36, 56); // e_phentsize
        put16(&mut buf, 0x38, 2); // e_phnum
        put16(&mut buf, 0x3a, 64); // e_shentsize
        let shnum: u16 = if relr_section.is_some() { 4 } else { 3 };
        put16(&mut buf, 0x3c, shnum);
        put16(&mut buf, 0x3e, 1); // e_shstrndx = section 1

        // Program headers: PT_LOAD (RW, non-exec) and PT_DYNAMIC
        let dyn_size = ((tags.len() + 1) * 16) as u64;
        for (idx, (p_type, p_flags, off, sz)) in [
            (
                elf::PT_LOAD,
                elf::PF_R.0 | elf::PF_W.0,
                0u64,
                FILE_SIZE as u64,
            ),
            (elf::PT_DYNAMIC, elf::PF_R.0, 0x100, dyn_size),
        ]
        .into_iter()
        .enumerate()
        {
            let at = 0x40 + idx * 56;
            put32(&mut buf, at, p_type.0);
            put32(&mut buf, at + 4, p_flags);
            put64(&mut buf, at + 8, off);
            put64(&mut buf, at + 16, BASE + off);
            put64(&mut buf, at + 24, BASE + off);
            put64(&mut buf, at + 32, sz);
            put64(&mut buf, at + 40, sz);
            put64(&mut buf, at + 48, 0x1000);
        }

        // Dynamic table
        for (idx, &(tag, val)) in tags.iter().chain(&[(elf::DT_NULL.0, 0)]).enumerate() {
            put64(&mut buf, 0x100 + idx * 16, tag as u64);
            put64(&mut buf, 0x108 + idx * 16, val);
        }
        for &(off, data) in payloads {
            buf[off..off + data.len()].copy_from_slice(data);
        }
        for &(off, word) in got_words {
            put64(&mut buf, off, word);
        }
        for &(off, word) in data_words {
            put64(&mut buf, off, word);
        }

        // Section name table: "\0.shstrtab\0.got\0.relr.dyn\0"
        let shstr = b"\0.shstrtab\0.got\0.relr.dyn\0";
        buf[SHSTR_OFF..SHSTR_OFF + shstr.len()].copy_from_slice(shstr);

        // Section 1: .shstrtab
        let sh1 = SHDR_OFF + 64;
        put32(&mut buf, sh1, 1);
        put32(&mut buf, sh1 + 4, elf::SHT_STRTAB.0);
        put64(&mut buf, sh1 + 24, SHSTR_OFF as u64);
        put64(&mut buf, sh1 + 32, shstr.len() as u64);

        // Section 2: .got (VA BASE + 0x400, size 0x300)
        let sh2 = SHDR_OFF + 128;
        put32(&mut buf, sh2, 11);
        put32(&mut buf, sh2 + 4, elf::SHT_PROGBITS.0);
        put64(&mut buf, sh2 + 8, (elf::SHF_ALLOC | elf::SHF_WRITE).0);
        put64(&mut buf, sh2 + 16, BASE + 0x400);
        put64(&mut buf, sh2 + 24, 0x400);
        put64(&mut buf, sh2 + 32, 0x300);

        // Optional section 3: .relr.dyn
        if let Some((sh_type, addr, size)) = relr_section {
            let sh3 = SHDR_OFF + 192;
            put32(&mut buf, sh3, 16);
            put32(&mut buf, sh3 + 4, sh_type);
            put64(&mut buf, sh3 + 8, elf::SHF_ALLOC.0);
            put64(&mut buf, sh3 + 16, addr);
            put64(&mut buf, sh3 + 24, addr - BASE);
            put64(&mut buf, sh3 + 32, size);
            put64(&mut buf, sh3 + 56, RELR_SIZE as u64);
        }

        buf
    }

    #[test]
    fn resolves_got_type_info_through_android_packed_rela_and_rel() {
        const BASE: u64 = 0x1000;
        const GOT_OK: u64 = BASE + 0x400;
        const GOT_OVERWRITTEN_DATA: u64 = BASE + 0x408;
        const GOT_SYMBOL: u64 = BASE + 0x410;
        const DATA_OK: u64 = BASE + 0x700;
        const DATA_OVERWRITTEN: u64 = BASE + 0x708;
        const USAGE_WORD: u64 = 0x2000_e84f; // kind 1 (TypeInfo), index 29735
        const R_ABS64: u64 = 257 | (1 << 32);

        // APS2 RELA:
        // - GOT_OK -> DATA_OK (valid TypeInfo)
        // - GOT_OVERWRITTEN_DATA -> DATA_OVERWRITTEN (valid target, but DATA_OVERWRITTEN is itself relocated!)
        // - GOT_SYMBOL -> ABS64 (ignored)
        // - DATA_OVERWRITTEN -> RELATIVE (invalidates DATA_OVERWRITTEN usage word)
        let mut aps2 = Vec::from(&APS2_MAGIC[..]);
        encode_sleb128(4, &mut aps2);
        encode_sleb128((GOT_OK - 8) as i64, &mut aps2);

        // Group 1 (2 entries): grouped by info + offset_delta, per-entry addend deltas
        encode_sleb128(2, &mut aps2);
        encode_sleb128(
            (RELOCATION_GROUPED_BY_INFO_FLAG
                | RELOCATION_GROUPED_BY_OFFSET_DELTA_FLAG
                | RELOCATION_GROUP_HAS_ADDEND_FLAG) as i64,
            &mut aps2,
        );
        encode_sleb128(8, &mut aps2);
        encode_sleb128(i64::from(elf::R_AARCH64_RELATIVE.0), &mut aps2);
        encode_sleb128(DATA_OK as i64, &mut aps2);
        encode_sleb128(8, &mut aps2); // DATA_OVERWRITTEN

        // Group 2 (1 entry): no has_addend, GOT_SYMBOL ABS64
        encode_sleb128(1, &mut aps2);
        encode_sleb128(0, &mut aps2);
        encode_sleb128(8, &mut aps2);
        encode_sleb128(R_ABS64 as i64, &mut aps2);

        // Group 3 (1 entry): DATA_OVERWRITTEN gets a RELATIVE relocation
        encode_sleb128(1, &mut aps2);
        encode_sleb128(
            (RELOCATION_GROUPED_BY_INFO_FLAG | RELOCATION_GROUP_HAS_ADDEND_FLAG) as i64,
            &mut aps2,
        );
        encode_sleb128(i64::from(elf::R_AARCH64_RELATIVE.0), &mut aps2);
        encode_sleb128((DATA_OVERWRITTEN - GOT_SYMBOL) as i64, &mut aps2);
        encode_sleb128((BASE + 0x740) as i64, &mut aps2);

        let elf_bytes = synthetic_elf(
            &[
                (elf::DT_ANDROID_RELA.0, BASE + 0x200),
                (elf::DT_ANDROID_RELASZ.0, aps2.len() as u64),
            ],
            &[(0x200, &aps2)],
            &[],
            &[(0x700, USAGE_WORD), (0x708, USAGE_WORD)],
            None,
        );
        let file = object::File::parse(&*elf_bytes).expect("parse ELF");
        let meta = fixture();
        let resolved = resolve(
            &file,
            &meta,
            [
                (GOT_OK, 0),
                (GOT_OK, 5),
                (GOT_OVERWRITTEN_DATA, 0),
                (GOT_SYMBOL, 0),
            ],
        );
        assert_eq!(resolved.len(), 2);
        assert_eq!(
            resolved[&(GOT_OK, 0)],
            InterfaceMethod {
                interface_name: "Game.Simulation.IWorld".into(),
                method_name: "get_Duration".into(),
                parameter_count: 0,
            }
        );
        assert_eq!(
            resolved[&(GOT_OK, 5)],
            InterfaceMethod {
                interface_name: "Game.Simulation.IWorld".into(),
                method_name: "Deliver".into(),
                parameter_count: 1,
            }
        );

        // Also verify DT_ANDROID_REL (in-place file word in .got).
        let mut aps2_rel = Vec::from(&APS2_MAGIC[..]);
        encode_sleb128(1, &mut aps2_rel);
        encode_sleb128((GOT_OK - 8) as i64, &mut aps2_rel);
        encode_sleb128(1, &mut aps2_rel);
        encode_sleb128(
            (RELOCATION_GROUPED_BY_INFO_FLAG | RELOCATION_GROUPED_BY_OFFSET_DELTA_FLAG) as i64,
            &mut aps2_rel,
        );
        encode_sleb128(8, &mut aps2_rel);
        encode_sleb128(i64::from(elf::R_AARCH64_RELATIVE.0), &mut aps2_rel);

        let rel_elf = synthetic_elf(
            &[
                (elf::DT_ANDROID_REL.0, BASE + 0x200),
                (elf::DT_ANDROID_RELSZ.0, aps2_rel.len() as u64),
            ],
            &[(0x200, &aps2_rel)],
            &[(0x400, DATA_OK)],
            &[(0x700, USAGE_WORD)],
            None,
        );
        let file = object::File::parse(&*rel_elf).expect("parse ELF");
        let resolved = resolve(&file, &meta, [(GOT_OK, 0)]);
        assert_eq!(resolved.len(), 1);
        assert_eq!(resolved[&(GOT_OK, 0)].method_name, "get_Duration");

        // Malformed APS2 yields empty map safely.
        let bad_elf = synthetic_elf(
            &[
                (elf::DT_ANDROID_RELA.0, BASE + 0x200),
                (elf::DT_ANDROID_RELASZ.0, 4),
            ],
            &[(0x200, b"APS2")],
            &[],
            &[(0x700, USAGE_WORD)],
            None,
        );
        let file = object::File::parse(&*bad_elf).expect("parse ELF");
        assert!(resolve(&file, &meta, [(GOT_OK, 0)]).is_empty());
    }

    #[test]
    fn resolves_got_type_info_through_relr_standard_android_and_combined_aps2() {
        const BASE: u64 = 0x1000;
        const GOT_BASE: u64 = BASE + 0x400; // even entry
        const GOT_BM1: u64 = BASE + 0x410; // bitmap 1, bit 1 (base + 8 + 1*8)
        const GOT_BM2: u64 = BASE + 0x600; // bitmap 2, bit 0 (base + 64*8)
        const GOT_OVERWRITTEN: u64 = BASE + 0x608; // bitmap 2, bit 1 -> points to RELR-overwritten data
        const DATA_OK: u64 = BASE + 0x700;
        const DATA_OVERWRITTEN: u64 = BASE + 0x708;
        const USAGE_WORD: u64 = 0x2000_e84f;

        // RELR entries:
        // 1. GOT_BASE (BASE + 0x400)
        // 2. bitmap 1 (base = BASE + 0x408): bit 1 -> GOT_BM1 (BASE + 0x410)
        // 3. bitmap 2 (base = BASE + 0x600): bit 0 -> GOT_BM2, bit 1 -> GOT_OVERWRITTEN
        // 4. DATA_OVERWRITTEN (even entry -> invalidates usage word at DATA_OVERWRITTEN!)
        let relr_entries = [
            GOT_BASE,
            1 | (1u64 << 2),
            1 | (1u64 << 1) | (1u64 << 2),
            DATA_OVERWRITTEN,
        ];
        let mut relr_bytes = Vec::new();
        for entry in relr_entries {
            relr_bytes.extend_from_slice(&entry.to_le_bytes());
        }

        let got_words = [
            (0x400, DATA_OK),
            (0x410, DATA_OK),
            (0x600, DATA_OK),
            (0x608, DATA_OVERWRITTEN),
        ];
        let data_words = [(0x700, USAGE_WORD), (0x708, USAGE_WORD)];
        let meta = fixture();

        for (addr_tag, size_tag, ent_tag, sh_type) in [
            (
                elf::DT_RELR.0,
                elf::DT_RELRSZ.0,
                elf::DT_RELRENT.0,
                SHT_RELR_RAW,
            ),
            (
                elf::DT_ANDROID_RELR.0,
                elf::DT_ANDROID_RELRSZ.0,
                elf::DT_ANDROID_RELRENT.0,
                SHT_ANDROID_RELR_RAW,
            ),
        ] {
            let elf_bytes = synthetic_elf(
                &[
                    (addr_tag, BASE + 0x200),
                    (size_tag, relr_bytes.len() as u64),
                    (ent_tag, RELR_SIZE as u64),
                ],
                &[(0x200, &relr_bytes)],
                &got_words,
                &data_words,
                Some((sh_type, BASE + 0x200, relr_bytes.len() as u64)),
            );
            let file = object::File::parse(&*elf_bytes).expect("parse ELF");
            let resolved = resolve(
                &file,
                &meta,
                [
                    (GOT_BASE, 0),
                    (GOT_BM1, 5),
                    (GOT_BM2, 0),
                    (GOT_OVERWRITTEN, 0),
                ],
            );
            assert_eq!(resolved.len(), 3);
            assert_eq!(resolved[&(GOT_BASE, 0)].method_name, "get_Duration");
            assert_eq!(resolved[&(GOT_BM1, 5)].method_name, "Deliver");
            assert_eq!(resolved[&(GOT_BM2, 0)].method_name, "get_Duration");
            assert!(!resolved.contains_key(&(GOT_OVERWRITTEN, 0)));
        }

        // Combined DT_RELR + DT_ANDROID_RELA (--pack-dyn-relocs=android+relr).
        const GOT_APS2: u64 = BASE + 0x420;
        let mut aps2 = Vec::from(&APS2_MAGIC[..]);
        encode_sleb128(1, &mut aps2);
        encode_sleb128((GOT_APS2 - 8) as i64, &mut aps2);
        encode_sleb128(1, &mut aps2);
        encode_sleb128(
            (RELOCATION_GROUPED_BY_INFO_FLAG
                | RELOCATION_GROUPED_BY_OFFSET_DELTA_FLAG
                | RELOCATION_GROUPED_BY_ADDEND_FLAG
                | RELOCATION_GROUP_HAS_ADDEND_FLAG) as i64,
            &mut aps2,
        );
        encode_sleb128(8, &mut aps2);
        encode_sleb128(i64::from(elf::R_AARCH64_RELATIVE.0), &mut aps2);
        encode_sleb128(DATA_OK as i64, &mut aps2);

        let combined = synthetic_elf(
            &[
                (elf::DT_RELR.0, BASE + 0x200),
                (elf::DT_RELRSZ.0, relr_bytes.len() as u64),
                (elf::DT_RELRENT.0, RELR_SIZE as u64),
                (elf::DT_ANDROID_RELA.0, BASE + 0x300),
                (elf::DT_ANDROID_RELASZ.0, aps2.len() as u64),
            ],
            &[(0x200, &relr_bytes), (0x300, &aps2)],
            &got_words,
            &data_words,
            Some((SHT_RELR_RAW, BASE + 0x200, relr_bytes.len() as u64)),
        );
        let file = object::File::parse(&*combined).expect("parse ELF");
        let resolved = resolve(&file, &meta, [(GOT_BASE, 0), (GOT_APS2, 5)]);
        assert_eq!(resolved.len(), 2);
        assert_eq!(resolved[&(GOT_BASE, 0)].method_name, "get_Duration");
        assert_eq!(resolved[&(GOT_APS2, 5)].method_name, "Deliver");
    }
}
