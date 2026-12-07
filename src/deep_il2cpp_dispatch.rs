use std::collections::{BTreeMap, BTreeSet};
use std::fs::File;
use std::io::Read;
use std::path::Path;

use object::{Object, ObjectSection, SectionFlags, SectionKind};
use serde::{Deserialize, Serialize};

use crate::deep_il2cpp_metadata::InterfaceMethod;
use crate::inspect::Result;

const INSTRUCTION_BYTES: u64 = 4;
const MIN_LOOKUP_INSTRUCTIONS: usize = 18;
const MAX_METHOD_BYTES: usize = 128 * 1024;
const MAX_METADATA_BYTES: u64 = 128 * 1024 * 1024;

#[derive(Clone, Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct ResolvedCall {
    block_address: String,
    address: String,
    interface_name: String,
    method_name: String,
    slot: u16,
    #[serde(skip_serializing_if = "Option::is_none")]
    direct_argument_count: Option<u16>,
}

#[derive(Clone, Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct ResolvedSwitch {
    field_offset: u32,
    null_handler: String,
    cases: [SwitchCase; 2],
}

#[derive(Clone, Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
struct SwitchCase {
    value: u32,
    assigned_value: u32,
    call_address: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    return_field_offset: Option<u32>,
}

#[derive(Clone, Default, Deserialize, Serialize)]
pub(crate) struct DispatchResolution {
    pub(crate) calls: Vec<ResolvedCall>,
    pub(crate) switch_summary: Option<(u64, ResolvedSwitch)>,
}

#[derive(Debug, Eq, PartialEq)]
struct DispatchSite {
    lookup: usize,
    fast: usize,
    block: u64,
    call: u64,
    got: u64,
    slot: u16,
    integer_argument_count: Option<u16>,
}

impl ResolvedCall {
    pub(crate) fn instruction_address(&self) -> Option<u64> {
        u64::from_str_radix(self.address.strip_prefix("0x")?, 16).ok()
    }

    fn from_site(site: &DispatchSite, method: &InterfaceMethod) -> Self {
        Self {
            block_address: format!("{:#x}", site.block),
            address: format!("{:#x}", site.call),
            interface_name: method.interface_name.clone(),
            method_name: method.method_name.clone(),
            slot: site.slot,
            direct_argument_count: site
                .integer_argument_count
                .filter(|&count| count == method.parameter_count),
        }
    }
}

/// Matches the IL2CPP ARM64 interface-offset search, including its fallback,
/// before asking the matching v27, v29, v31, or v39 metadata to resolve the slot.
pub(crate) fn resolve(
    file: &object::File<'_>,
    code_bytes: &[u8],
    start: u64,
    metadata_path: &Path,
) -> Result<DispatchResolution> {
    if file.architecture() != object::Architecture::Aarch64 {
        return Ok(DispatchResolution::default());
    }
    let Some(code) = Code::new(start, code_bytes) else {
        return Ok(DispatchResolution::default());
    };
    let sites = dispatch_sites(file, &code, &mut BTreeMap::new());
    if sites.is_empty() {
        return Ok(DispatchResolution::default());
    }
    let names = crate::deep_il2cpp_metadata::resolve(
        file,
        &read_metadata(metadata_path)?,
        sites.iter().map(|site| (site.got, site.slot)),
    );
    Ok(materialize(&sites, &names, || {
        switch_shape(file, &code, &sites)
    }))
}

/// Resolve all known method ranges together so the metadata and relocation
/// tables are searched once for the union of the observed interface slots.
pub(crate) fn resolve_batch<'a>(
    file: &object::File<'_>,
    methods: impl IntoIterator<Item = Option<(&'a [u8], u64)>>,
    metadata_path: &Path,
) -> Result<BTreeMap<usize, DispatchResolution>> {
    if file.architecture() != object::Architecture::Aarch64 {
        return Ok(BTreeMap::new());
    }
    let mut helpers = BTreeMap::new();
    let candidates: Vec<_> = methods
        .into_iter()
        .enumerate()
        .filter_map(|(ordinal, method)| {
            let (bytes, address) = method?;
            if bytes.len() < MIN_LOOKUP_INSTRUCTIONS * INSTRUCTION_BYTES as usize {
                return None;
            }
            let code = Code::new(address, bytes)?;
            let sites = dispatch_sites(file, &code, &mut helpers);
            (!sites.is_empty()).then_some((ordinal, bytes, address, sites))
        })
        .collect();
    if candidates.is_empty() {
        return Ok(BTreeMap::new());
    }
    let names = crate::deep_il2cpp_metadata::resolve(
        file,
        &read_metadata(metadata_path)?,
        candidates
            .iter()
            .flat_map(|(_, _, _, sites)| sites.iter().map(|site| (site.got, site.slot))),
    );
    Ok(candidates
        .into_iter()
        .map(|(ordinal, bytes, address, sites)| {
            let dispatch = materialize(&sites, &names, || {
                let code = Code::new(address, bytes)?;
                switch_shape(file, &code, &sites)
            });
            (ordinal, dispatch)
        })
        .collect())
}

fn dispatch_sites(
    file: &object::File<'_>,
    code: &Code,
    helpers: &mut BTreeMap<u64, Option<u32>>,
) -> Vec<DispatchSite> {
    scan(code, |address| {
        *helpers
            .entry(address)
            .or_insert_with(|| slow_path_count_offset(file, address))
    })
}

fn materialize(
    sites: &[DispatchSite],
    names: &BTreeMap<(u64, u16), InterfaceMethod>,
    switch_summary: impl FnOnce() -> Option<(u64, ResolvedSwitch)>,
) -> DispatchResolution {
    let calls: Vec<_> = sites
        .iter()
        .filter_map(|site| {
            let method = names.get(&(site.got, site.slot))?;
            Some(ResolvedCall::from_site(site, method))
        })
        .collect();
    let switch_summary = match calls.as_slice() {
        [getter, delivery]
            if getter.direct_argument_count == Some(0)
                && delivery.direct_argument_count == Some(1)
                && getter.interface_name == delivery.interface_name =>
        {
            switch_summary()
        }
        _ => None,
    };
    DispatchResolution {
        calls,
        switch_summary,
    }
}

fn switch_shape(
    file: &object::File<'_>,
    code: &Code,
    sites: &[DispatchSite],
) -> Option<(u64, ResolvedSwitch)> {
    phase_switch(
        code,
        sites,
        |flag| is_metadata_flag(file, flag),
        |helper| is_metadata_initializer(file, helper),
    )
}

fn read_metadata(path: &Path) -> Result<Vec<u8>> {
    if !path.metadata()?.is_file() {
        return Err("Choose a regular IL2CPP metadata file".into());
    }
    let file = File::open(path)?;
    let properties = file.metadata()?;
    if !properties.is_file() || properties.len() > MAX_METADATA_BYTES {
        return Err("Choose a regular IL2CPP metadata file up to 128 MiB".into());
    }
    let mut bytes = Vec::new();
    file.take(MAX_METADATA_BYTES + 1).read_to_end(&mut bytes)?;
    if bytes.len() as u64 > MAX_METADATA_BYTES {
        return Err("The IL2CPP metadata exceeds 128 MiB".into());
    }
    Ok(bytes)
}

struct Code {
    start: u64,
    instructions: Vec<u32>,
}

impl Code {
    fn new(start: u64, bytes: &[u8]) -> Option<Self> {
        if !start.is_multiple_of(INSTRUCTION_BYTES)
            || !bytes.len().is_multiple_of(INSTRUCTION_BYTES as usize)
            || bytes.len() > MAX_METHOD_BYTES
        {
            return None;
        }
        start.checked_add(bytes.len() as u64)?;
        Some(Self {
            start,
            instructions: words(bytes),
        })
    }

    fn address(&self, index: usize) -> u64 {
        self.start + index as u64 * INSTRUCTION_BYTES
    }

    fn index(&self, address: u64) -> Option<usize> {
        let offset = address.checked_sub(self.start)?;
        let index = (offset / INSTRUCTION_BYTES) as usize;
        (offset.is_multiple_of(INSTRUCTION_BYTES) && index < self.instructions.len())
            .then_some(index)
    }

    fn target(&self, index: usize) -> Option<u64> {
        branch_target(*self.instructions.get(index)?, self.address(index))
    }
}

fn words(bytes: &[u8]) -> Vec<u32> {
    bytes
        .chunks_exact(4)
        .map(|word| u32::from_le_bytes(word.try_into().expect("four bytes per instruction")))
        .collect()
}

const INTERFACE_OFFSETS_COUNT_V29_0: u32 = 0x12a;
const INTERFACE_OFFSETS_COUNT_V29_1: u32 = 0x12e;

fn interface_offsets_count(word: u32) -> Option<u32> {
    match word & 0xfffffc00 {
        0x79425400 => Some(INTERFACE_OFFSETS_COUNT_V29_0), // LDRH wR, [xC, #0x12a] (v27 / v29.0)
        0x79425c00 => Some(INTERFACE_OFFSETS_COUNT_V29_1), // LDRH wR, [xC, #0x12e] (v29.1 / v31 / v39)
        _ => None,
    }
}

fn scan(code: &Code, mut slow_path_count: impl FnMut(u64) -> Option<u32>) -> Vec<DispatchSite> {
    // Most methods have no interface dispatch. Only index branch edges when
    // a window has the required ADRP, class count load and two fallback branches.
    let candidates: Vec<_> = code
        .instructions
        .windows(MIN_LOOKUP_INSTRUCTIONS)
        .enumerate()
        .filter_map(|(index, row)| {
            (row[0] & 0x9f000000 == 0x90000000
                && interface_offsets_count(row[3]).is_some()
                && row[16] & 0xfc000000 == 0x94000000
                && row[17] & 0xfc000000 == 0x14000000)
                .then_some(index)
        })
        .collect();
    if candidates.is_empty() {
        return Vec::new();
    }
    let mut incoming = BTreeMap::<usize, Vec<usize>>::new();
    for index in 0..code.instructions.len() {
        if let Some(target) = code.target(index).and_then(|address| code.index(address)) {
            incoming.entry(target).or_default().push(index);
        }
    }
    let mut sites: Vec<_> = candidates
        .into_iter()
        .filter_map(|index| dispatch_at(code, index, &incoming, &mut slow_path_count))
        .collect();
    sites.sort_unstable_by_key(|site| site.call);
    // One dispatch must have one unambiguous type/slot.
    let conflicted: BTreeSet<_> = sites
        .windows(2)
        .filter(|pair| pair[0].call == pair[1].call)
        .map(|pair| pair[0].call)
        .collect();
    sites.retain(|site| !conflicted.contains(&site.call));
    sites
}

/// Recover the whole two-case IL2CPP method shape. The two disjoint lookup sequences
/// and their fast paths have already been checked by `scan`. Check all instructions
/// between those sequences, including both exits, before replacing the printed body.
fn phase_switch(
    code: &Code,
    sites: &[DispatchSite],
    is_flag: impl FnOnce(u64) -> bool,
    is_initializer: impl FnOnce(u64) -> bool,
) -> Option<(u64, ResolvedSwitch)> {
    let row = &code.instructions;
    let [getter, delivery] = sites else {
        return None;
    };
    if row.len() != 79
        || getter.lookup != 19
        || getter.fast != 58
        || getter.block != code.address(61)
        || getter.call != code.address(63)
        || delivery.lookup != 40
        || delivery.fast != 68
        || delivery.block != code.address(72)
        || delivery.call != code.address(77)
        || getter.got != delivery.got
        || getter.slot == delivery.slot
    {
        return None;
    }

    // The method keeps the instance in x19 and the world interface in x20.
    // Its lazy guard initializes the same type usage as both interface calls read.
    if row[..2] != [0xa9be57fe, 0xa9014ff4] // Save x30, x21, x20 and x19.
        || rd(row[2]) != 21
        || row[3..5] != [mov_x(20, 1), mov_x(19, 0)]
        || row[5] & 0xffc003ff != 0x394002a8 // LDRB w8, [x21, #flag]
        || row[6] != 0x370000c8 // TBNZ w8, #0, branch to the state load.
        || rd(row[7]) != 0
        || row[8] & 0xffc003ff != 0xf9400000 // LDR x0, [x0, #got]
        || row[9] & 0xfc000000 != 0x94000000
        || row[10] != 0x52800028 // MOV w8, #1
        || row[11] != row[5] & !0x00400000 // Store w8 back to the same byte.
        || row[12] & 0xffc003ff != 0xb9400268 // LDR w8, [x19, #state]
        || row[13] & 0xffc003ff != 0x7100011f // CMP w8, #nonzero case
        || row[14..16] != [0x540002e0, 0x35000648] // B.EQ nonzero case, CBNZ default.
        || row[18] != 0xb4000794 // CBZ x20, null path.
        || row[39] != 0xb40004f4 // CBZ x20, the same null path.
        || row[19 + 1] != 0xf9400288 // Both dispatches load the same receiver's class.
        || row[40 + 1] != 0xf9400288
        || row[64] & 0xffc003ff != 0xbd000260 // STR s0, [x19, #result]
        || row[65..68] != [0xa9414ff4, 0xa8c257fe, 0xd65f03c0] // Default or getter return.
        || row[61..64] != [0xa9400408, mov_x(0, 20), 0xd63f0100] // Getter uses BLR x8.
        || row[72..78] != [
            0xa9400803, mov_x(0, 20), mov_x(1, 19), 0xa9414ff4, 0xa8c257fe, 0xd61f0060,
        ] // Delivery tail-calls with this as its only managed argument.
        || row[78] & 0xfc000000 != 0x94000000
    {
        return None;
    }
    let loaded_got =
        adrp(row[7], code.address(7))?.checked_add(u64::from((row[8] >> 10) & 0xfff) * 8)?;
    let flag = adrp(row[2], code.address(2))?.checked_add(u64::from((row[5] >> 10) & 0xfff))?;
    let initializer = code.target(9)?;
    let null_handler = code.target(78)?;
    if loaded_got != getter.got
        || code.index(initializer).is_some()
        || code.index(null_handler).is_some()
        || !is_flag(flag)
        || !is_initializer(initializer)
    {
        return None;
    }

    let field_offset = ((row[12] >> 10) & 0xfff) * 4;
    let return_field_offset = ((row[64] >> 10) & 0xfff) * 4;
    let value = (row[13] >> 10) & 0xfff;
    if value == 0 || field_offset == return_field_offset {
        return None;
    }
    let transition = |parse_at: usize| {
        let load = row[parse_at];
        let store = row[parse_at + 1];
        (load & 0xffe0001f == 0x52800008 && store == (row[12] & !0x00400000))
            .then_some((load >> 5) & 0xffff)
    };
    Some((
        null_handler,
        ResolvedSwitch {
            field_offset,
            null_handler: format!("{null_handler:#x}"),
            cases: [
                SwitchCase {
                    value: 0,
                    assigned_value: transition(16)?,
                    call_address: format!("{:#x}", getter.call),
                    return_field_offset: Some(return_field_offset),
                },
                SwitchCase {
                    value,
                    assigned_value: transition(37)?,
                    call_address: format!("{:#x}", delivery.call),
                    return_field_offset: None,
                },
            ],
        },
    ))
}

fn is_metadata_flag(file: &object::File<'_>, address: u64) -> bool {
    file.section_by_name(".bss").is_some_and(|section| {
        section.kind() == SectionKind::UninitializedData
            && address
                .checked_sub(section.address())
                .is_some_and(|offset| offset < section.size())
            && matches!(section.flags(), SectionFlags::Elf { sh_flags, .. }
                if sh_flags.contains(object::elf::SHF_ALLOC | object::elf::SHF_WRITE))
    })
}

pub(crate) fn is_metadata_initializer(file: &object::File<'_>, address: u64) -> bool {
    // Stock Unity initialization wrapper with an acquire/release barrier.
    const WRAPPER: [u32; 5] = [0xf81f0ffe, 0x94000000, 0xd5033bbf, 0xf84107fe, 0xd65f03c0];
    let Some(body) = executable_words(file, address, WRAPPER.len()) else {
        return false;
    };
    if !fingerprint(file, address, &body, &WRAPPER) {
        return false;
    }
    branch_target(body[1], address + 4).is_some_and(|thunk| is_metadata_usage_thunk(file, thunk))
}

pub(crate) fn is_metadata_usage_thunk(file: &object::File<'_>, thunk: u64) -> bool {
    let Some(thunk_body) = executable_words(file, thunk, 2) else {
        return false;
    };
    // Initialize a single metadata usage. The target examines the encoded bit and
    // decodes the usage kind and index, rather than invoking a managed initializer.
    if thunk_body[0] != 0x52800021 || thunk_body[1] & 0xfc000000 != 0x14000000 {
        return false;
    }
    const USAGE: [u32; 19] = [
        0xf81d0ffe, 0xa90157f6, 0xa9024ff4, 0xaa0003f3, 0x2a0103f5, 0xaa1f03e0, 0xaa1303e1,
        0x94000000, 0xaa0003e8, 0xd5033bbf, 0x37000068, 0xaa0803e0, 0x14000061, 0xd35d7d09,
        0x53017114, 0xaa1f03e0, 0x71000d3f, 0x540004ed, 0x7100153f,
    ];
    branch_target(thunk_body[1], thunk + 4).is_some_and(|usage| {
        executable_words(file, usage, USAGE.len())
            .is_some_and(|body| fingerprint(file, usage, &body, &USAGE))
    })
}

fn dispatch_at(
    code: &Code,
    start: usize,
    incoming: &BTreeMap<usize, Vec<usize>>,
    slow_path_count: &mut impl FnMut(u64) -> Option<u32>,
) -> Option<DispatchSite> {
    let row = code
        .instructions
        .get(start..start + MIN_LOOKUP_INSTRUCTIONS)?;
    let count_offset = interface_offsets_count(row[3])?;
    let (got_reg, receiver, class, count, cursor, candidate) = (
        rd(row[0]),
        rn(row[1]),
        rd(row[1]),
        rd(row[3]),
        rd(row[6]),
        rd(row[8]),
    );
    if [got_reg, receiver, class, count, cursor, candidate].contains(&31)
        || !(19..=28).contains(&receiver)
        || [got_reg, class, count, cursor, candidate].contains(&receiver)
        || [got_reg, 1].contains(&class)
        || [got_reg, class, 1].contains(&count)
        || [class, count, 1].contains(&cursor)
        || [class, count, 1, cursor].contains(&candidate)
        || !unsigned_load_with_immediate(row[1], 0xf9400000, class, receiver, 0)
        || row[2] & 0xffc003ff != (0xf9400000 | got_reg << 5 | got_reg)
        || !unsigned_load_with_immediate(row[3], 0x79400000, count, class, count_offset / 2)
        || !unsigned_load_with_immediate(row[4], 0xf9400000, 1, got_reg, 0)
        || row[5] & 0xff00001f != (0xb4000000 | count)
        || code.target(start + 5)? != code.address(start + 14)
        || !unsigned_load_with_immediate(row[6], 0xf9400000, cursor, class, 0xb0 / 8)
        || row[7] != add_x_imm(cursor, cursor, 8)
        || row[8] != (0xf8500000 | (0x1f8 << 12) | cursor << 5 | candidate)
        || row[9] != (0xeb00001f | 1 << 16 | candidate << 5) // CMP candidate, x1
        || row[10] & 0xff00001f != 0x54000000 // B.EQ
        || row[11] != (0xf1000400 | count << 5 | count) // SUBS count, count, 1
        || row[12] != add_x_imm(cursor, cursor, 0x10)
        || row[13] & 0xff00001f != 0x54000001 // B.NE loop
        || code.target(start + 13)? != code.address(start + 8)
        || row[16] & 0xfc000000 != 0x94000000 // BL slow path
        || row[17] & 0xfc000000 != 0x14000000
    // B common invoke
    {
        return None;
    }
    let got =
        adrp(row[0], code.address(start))?.checked_add(u64::from((row[2] >> 10) & 0xfff) * 8)?;
    let parse_slot = |word: u32| match word {
        0x2a1f03e2 => Some(0), // MOV w2, wzr
        word if word & 0xffe0001f == 0x52800002 => Some(((word >> 5) & 0xffff) as u16),
        _ => None,
    };
    // Older NDK Clang (Unity 2021.3 / 2022.3) often schedules `MOV w2, #slot`
    // before `MOV x0, receiver` on the slow-path fallback.
    let slot = if row[14] == mov_x(0, receiver) {
        parse_slot(row[15])?
    } else if row[15] == mov_x(0, receiver) {
        parse_slot(row[14])?
    } else {
        return None;
    };

    let fast = code.index(code.target(start + 10)?)?;
    let invoke = code.index(code.target(start + 17)?)?;
    if fast < start + row.len()
        || invoke <= fast
        || !no_fallthrough(*code.instructions.get(fast.checked_sub(1)?)?)
        || !fast_slot(&code.instructions[fast..invoke], cursor, class, slot)
    {
        return None;
    }
    let invocation = invoke_at(code, invoke, receiver)?;
    let call = invocation.index;
    let expected = [
        (start + 5, start + 14),
        (start + 10, fast),
        (start + 13, start + 8),
        (start + 17, invoke),
    ];
    for covered in [start + 1..start + row.len(), fast..call + 1] {
        for (target, sources) in incoming.range(covered) {
            if sources
                .iter()
                .any(|source| !expected.contains(&(*source, *target)))
            {
                return None;
            }
        }
    }
    if slow_path_count(code.target(start + 16)?) != Some(count_offset) {
        return None;
    }
    Some(DispatchSite {
        lookup: start,
        fast,
        block: code.address(invoke),
        call: code.address(call),
        got,
        slot,
        integer_argument_count: invocation.integer_argument_count,
    })
}

fn fast_slot(row: &[u32], cursor: u32, class: u32, slot: u16) -> bool {
    match row {
        [load, add, table] if slot == 0 => {
            let entry = rd(*load);
            let address = rd(*add);
            entry != 31
                && entry != class
                && address != 31
                && unsigned_load_with_immediate(*load, 0xb9800000, entry, cursor, 0) // LDRSW
                && *add == (0x8b001000 | entry << 16 | class << 5 | address) // ADD X, X, X, LSL #4
                && *table == add_x_imm(0, address, 0x138)
        }
        [load, plus_slot, add, table] => {
            let entry = rd(*load);
            let sum = rd(*plus_slot);
            let address = rd(*add);
            entry != 31
                && entry != class
                && sum != 31
                && sum != class
                && address != 31
                && slot <= 0xfff
                && unsigned_load_with_immediate(*load, 0xb9400000, entry, cursor, 0) // LDR W
                && *plus_slot == (0x11000000 | u32::from(slot) << 10 | entry << 5 | sum)
                && *add == (0x8b20d000 | sum << 16 | class << 5 | address) // ADD X, X, W, SXTW #4
                && *table == add_x_imm(0, address, 0x138)
        }
        _ => false,
    }
}

struct Invocation {
    index: usize,
    integer_argument_count: Option<u16>,
}

fn invoke_at(code: &Code, start: usize, receiver: u32) -> Option<Invocation> {
    let pair = *code.instructions.get(start)?;
    if pair & 0xffff83e0 != 0xa9400000 {
        return None; // LDP function, method metadata, [x0]
    }
    let (function, method) = (rd(pair), (pair >> 10) & 31);
    if !(1..=18).contains(&function) || !(1..=7).contains(&method) || function == method {
        return None;
    }
    let mut set_receiver = false;
    let mut restored_link = false;
    let mut restored_sp = false;
    let mut restored_callee = false;
    let mut restored_regs: u32 = 0;
    let mut arg_mask: Option<u8> = Some(0);
    for index in start + 1..start + 12 {
        let word = *code.instructions.get(index)?;
        let tail_transfer = word == (0xd61f0000 | function << 5);
        if tail_transfer || word == (0xd63f0000 | function << 5) {
            if !set_receiver || restored_link != tail_transfer || restored_sp != tail_transfer {
                return None;
            }
            // A direct call display needs x0 = receiver, contiguous x1..xN user args,
            // and x(arity + 1) = MethodInfo.
            let integer_argument_count = arg_mask.and_then(|mask| {
                let count = mask.count_ones() as u16;
                let contiguous = count <= 4 && mask == ((1u8 << count) - 1);
                (contiguous
                    && method == u32::from(count) + 1
                    && (tail_transfer || !restored_callee))
                    .then_some(count)
            });
            return Some(Invocation {
                index,
                integer_argument_count,
            });
        }
        if !set_receiver
            && !restored_sp
            && (restored_regs & (1 << receiver)) == 0
            && word == mov_x(0, receiver)
        {
            set_receiver = true;
            continue;
        }
        let destination = rd(word);
        let source = (word >> 16) & 31;
        if !restored_sp
            && word == mov_x(destination, source)
            && (1..=7).contains(&destination)
            && destination != method
            && destination != function
            && (19..=28).contains(&source)
        {
            arg_mask = match (arg_mask, destination, restored_callee) {
                (Some(mask), 1..=4, false) if mask & (1u8 << (destination - 1)) == 0 => {
                    Some(mask | (1u8 << (destination - 1)))
                }
                _ => None,
            };
            continue;
        }
        // A tail call can restore pairs of callee-saved registers, then link register and SP.
        // Older NDK Clang (Unity 2021.3 / v29.0) restores x30 in an offset pair
        // (e.g. `ldp x19, x30, [sp, #0x10]`) before popping SP with a final post-indexed
        // callee-saved load (`ldp x21, x20, [sp], #0x20` or `ldr x20, [sp], #0x20`).
        let second = (word >> 10) & 31;
        if word & 0xffc003e0 == 0xa94003e0 && !restored_sp {
            if (19..=29).contains(&destination) && (19..=29).contains(&second) {
                restored_callee = true;
                restored_regs |= (1 << destination) | (1 << second);
                continue;
            }
            if !restored_link
                && ((destination == 30 && (19..=29).contains(&second))
                    || (second == 30 && (19..=29).contains(&destination)))
            {
                restored_callee = true;
                restored_link = true;
                restored_regs |= (1 << destination) | (1 << second);
                continue;
            }
        }
        if restored_sp {
            return None;
        }
        let pair_pop_imm = (word >> 15) & 0x7f;
        let single_pop_imm = (word >> 12) & 0x1ff;
        let pops_lr_pair = word & 0xffc003e0 == 0xa8c003e0
            && matches!(pair_pop_imm, 1..=63)
            && ((destination == 30 && (19..=29).contains(&second))
                || (second == 30 && (19..=29).contains(&destination)));
        let pops_lr_single = word & 0xffe00fff == 0xf84007fe && matches!(single_pop_imm, 1..=255);
        if !restored_link && (pops_lr_pair || pops_lr_single) {
            restored_link = true;
            restored_sp = true;
            continue;
        }
        let pops_callee_pair = word & 0xffc003e0 == 0xa8c003e0
            && matches!(pair_pop_imm, 1..=63)
            && (19..=29).contains(&destination)
            && (19..=29).contains(&second);
        let pops_callee_single = word & 0xffe00fe0 == 0xf84007e0
            && matches!(single_pop_imm, 1..=255)
            && (19..=29).contains(&destination);
        if restored_link && (pops_callee_pair || pops_callee_single) {
            restored_callee = true;
            restored_sp = true;
            restored_regs |= 1 << destination;
            if pops_callee_pair {
                restored_regs |= 1 << second;
            }
            continue;
        }
        return None;
    }
    None
}

fn rd(word: u32) -> u32 {
    word & 31
}

fn rn(word: u32) -> u32 {
    (word >> 5) & 31
}

fn mov_x(destination: u32, source: u32) -> u32 {
    0xaa0003e0 | source << 16 | destination
}

fn add_x_imm(destination: u32, source: u32, immediate: u32) -> u32 {
    0x91000000 | immediate << 10 | source << 5 | destination
}

fn unsigned_load_with_immediate(word: u32, opcode: u32, to: u32, base: u32, scaled: u32) -> bool {
    word == (opcode | scaled << 10 | base << 5 | to)
}

fn sign_extend(value: u32, bits: u32) -> i64 {
    i64::from(((value << (32 - bits)) as i32) >> (32 - bits))
}

fn adrp(word: u32, pc: u64) -> Option<u64> {
    if word & 0x9f000000 != 0x90000000 {
        return None;
    }
    let encoded = ((word >> 29) & 3) | ((word >> 3) & 0x1ffffc);
    (pc & !0xfff).checked_add_signed(sign_extend(encoded, 21) * 4096)
}

fn branch_target(word: u32, pc: u64) -> Option<u64> {
    let delta = if word & 0x7c000000 == 0x14000000 {
        sign_extend(word & 0x03ffffff, 26) // B or BL
    } else if word & 0xff000010 == 0x54000000 || word & 0x7e000000 == 0x34000000 {
        sign_extend((word >> 5) & 0x7ffff, 19) // B.cond, CBZ or CBNZ
    } else if word & 0x7e000000 == 0x36000000 {
        sign_extend((word >> 5) & 0x3fff, 14) // TBZ or TBNZ
    } else {
        return None;
    };
    pc.checked_add_signed(delta * 4)
}

fn no_fallthrough(word: u32) -> bool {
    word & 0xfc000000 == 0x14000000 || matches!(word & 0xfffffc1f, 0xd61f0000 | 0xd65f0000)
}

fn executable_words(file: &object::File<'_>, address: u64, count: usize) -> Option<Vec<u32>> {
    let mut sections = file.sections().filter_map(|section| {
        let SectionFlags::Elf { sh_flags, .. } = section.flags() else {
            return None;
        };
        if !sh_flags.contains(object::elf::SHF_EXECINSTR) {
            return None;
        }
        section
            .data_range(address, (count * 4) as u64)
            .ok()
            .flatten()
            .map(words)
    });
    let result = sections.next()?;
    (result.len() == count && sections.next().is_none()).then_some(result)
}

/// Fingerprint the stock IL2CPP slow-path wrapper (v27, v29, v31, or v39).
/// Position-dependent direct calls are validated as executable; the first helper
/// must contain the matching variance lookup ending in the same vtable entry calculation.
pub(crate) fn slow_path(file: &object::File<'_>, address: u64) -> bool {
    slow_path_count_offset(file, address).is_some()
}

fn slow_path_count_offset(file: &object::File<'_>, address: u64) -> Option<u32> {
    if slow_path_v31(file, address) {
        return Some(INTERFACE_OFFSETS_COUNT_V29_1);
    }
    slow_path_v29(file, address)
}

fn slow_path_v31(file: &object::File<'_>, address: u64) -> bool {
    // Save receiver, interface and slot; look up class, then test the optional
    // COM path (v31/v39 bitfield at +0x135 bit 12). All internal branches must
    // retain their exact destinations.
    const BODY: [u32; 34] = [
        0xa9bd5ffe, 0xa90157f6, 0xa9024ff4, 0xf9400015, 0xaa0003f6, 0x2a0203f3, 0xaa0103f4,
        0xaa1503e0, 0x94000000, 0xaa0003f7, 0xb50001e0, 0x9104d6a8, 0x79400108, 0x36600228,
        0xf9400ac8, 0xb40001e8, 0xaa1603e0, 0xaa1403e1, 0x2a1303e2, 0x94000000, 0xb4000140,
        0xf9400408, 0xaa0003f7, 0xf9401100, 0x94000000, 0xa9424ff4, 0xaa1703e0, 0xa94157f6,
        0xa8c35ffe, 0xd65f03c0, 0xaa1503e0, 0xaa1403e1, 0x2a1303e2, 0x94000000,
    ];
    let Some(body) = executable_words(file, address, BODY.len()) else {
        return false;
    };
    fingerprint(file, address, &body, &BODY)
        && branch_target(body[8], address + 8 * 4)
            .is_some_and(|lookup| variance_lookup(file, lookup, INTERFACE_OFFSETS_COUNT_V29_1))
}

fn slow_path_v29(file: &object::File<'_>, address: u64) -> Option<u32> {
    // Stock v27/v29 slow-path wrapper: identical to v31 except the COM flag is
    // loaded with a single `ldrb w8, [x21, #0x136]` (v29.1, count at +0x12e) or
    // `ldrb w8, [x21, #0x133]` (v27/v29.0, count at +0x12a) followed by `tbz w8, #4`,
    // and older NDK Clang pairs callee-saved registers in reverse stack order.
    const PROLOGUE_NEW: [u32; 3] = [0xa9bd5ffe, 0xa90157f6, 0xa9024ff4];
    const EPILOGUE_NEW: [u32; 5] = [0xa9424ff4, 0xa94157f6, 0xaa1703e0, 0xa8c35ffe, 0xd65f03c0];
    const EPILOGUE_NEW_ALT: [u32; 5] = [0xa9424ff4, 0xaa1703e0, 0xa94157f6, 0xa8c35ffe, 0xd65f03c0];
    const PROLOGUE_OLD: [u32; 3] = [0xa9bd5bf7, 0xa90153f5, 0xa9027bf3];
    const EPILOGUE_OLD: [u32; 5] = [0xa9427bf3, 0xa94153f5, 0xaa1703e0, 0xa8c35bf7, 0xd65f03c0];
    const HEAD: [u32; 8] = [
        0xf9400015, 0xaa0003f6, 0x2a0203f3, 0xaa0103f4, 0xaa1503e0, 0x94000000, 0xaa0003f7,
        0xb50001c0,
    ];
    const MID: [u32; 12] = [
        0x36200228, 0xf9400ac8, 0xb40001e8, 0xaa1603e0, 0xaa1403e1, 0x2a1303e2, 0x94000000,
        0xb4000140, 0xf9400408, 0xaa0003f7, 0xf9401100, 0x94000000,
    ];
    const TAIL: [u32; 4] = [0xaa1503e0, 0xaa1403e1, 0x2a1303e2, 0x94000000];

    let body = executable_words(file, address, 33)?;
    let frame_matches = (body[0..3] == PROLOGUE_NEW
        && (body[24..29] == EPILOGUE_NEW || body[24..29] == EPILOGUE_NEW_ALT))
        || (body[0..3] == PROLOGUE_OLD && body[24..29] == EPILOGUE_OLD);
    if !frame_matches {
        return None;
    }
    let count_offset = match body[11] {
        0x3944daa8 => INTERFACE_OFFSETS_COUNT_V29_1, // ldrb w8, [x21, #0x136]
        0x3944cea8 => INTERFACE_OFFSETS_COUNT_V29_0, // ldrb w8, [x21, #0x133]
        _ => return None,
    };
    if !fingerprint(file, address + 3 * 4, &body[3..11], &HEAD)
        || !fingerprint(file, address + 12 * 4, &body[12..24], &MID)
        || !fingerprint(file, address + 29 * 4, &body[29..33], &TAIL)
    {
        return None;
    }
    let lookup = branch_target(body[8], address + 8 * 4)?;
    variance_lookup(file, lookup, count_offset).then_some(count_offset)
}

fn variance_lookup(file: &object::File<'_>, address: u64, count_offset: u32) -> bool {
    let ldrh_x0 = 0x79400008 | ((count_offset / 2) << 10);
    let ldrh_x20 = 0x79400288 | ((count_offset / 2) << 10);

    // Stock shrink-wrapped generic-variance table scan (v31/v39 and newer NDK Clang).
    let body_v31: [u32; 38] = [
        0xf9403028, 0xb4000328, 0xf81c0ffe, 0xa9015ff8, 0xa90257f6, 0xa9034ff4, ldrh_x0,
        0xaa0003f4, 0x34000208, 0x2a0203f3, 0xaa0103f5, 0xaa1f03f6, 0xaa1f03f7, 0xf9405a98,
        0xaa1503e0, 0xaa1403e2, 0xf8766b01, 0x94000000, 0x37000140, ldrh_x20, 0x910006f7,
        0x910042d6, 0xeb0802ff, 0x54fffec3, 0xaa1f03e0, 0x14000008, 0xaa1f03e0, 0xd65f03c0,
        0x8b160308, 0xb9400908, 0x0b332108, 0x8b28d288, 0x9104e100, 0xa9434ff4, 0xa94257f6,
        0xa9415ff8, 0xf84407fe, 0xd65f03c0,
    ];
    if executable_words(file, address, body_v31.len())
        .is_some_and(|body| fingerprint(file, address, &body, &body_v31))
    {
        return true;
    }

    // Stock non-shrink-wrapped generic-variance table scan (Unity 2022.3 / v29.1).
    let body_v29: [u32; 36] = [
        0xf81c0ffe, 0xa9015ff8, 0xa90257f6, 0xa9034ff4, 0xf9403028, 0xb4000268, ldrh_x0,
        0xaa0003f4, 0x34000208, 0x2a0203f3, 0xaa0103f5, 0xaa1f03f6, 0xaa1f03f7, 0xf9405a98,
        0xaa1503e0, 0xaa1403e2, 0xf8766b01, 0x94000000, 0x37000180, ldrh_x20, 0x910006f7,
        0x910042d6, 0xeb0802ff, 0x54fffec3, 0xaa1f03e0, 0xa9434ff4, 0xa94257f6, 0xa9415ff8,
        0xf84407fe, 0xd65f03c0, 0x8b160308, 0xb9400908, 0x0b332108, 0x8b28d288, 0x9104e100,
        0x17fffff6,
    ];
    if executable_words(file, address, body_v29.len())
        .is_some_and(|body| fingerprint(file, address, &body, &body_v29))
    {
        return true;
    }

    // Stock inlined generic-variance table scan (Unity 2021.3 / v29.0, count at +0x12a).
    if count_offset == INTERFACE_OFFSETS_COUNT_V29_0 {
        const BODY_V29_12A_INLINED: [u32; 98] = [
            0xd101c3ff, 0xa9016ffc, 0xa90267fa, 0xa9035ff8, 0xa90457f6, 0xa9054ff4, 0xa9067bfd,
            0xaa0103f5, 0xf9403021, 0xb4000921, 0xaa0003f4, 0xf94002a0, 0x2a0203f3, 0x94000000,
            0x79425688, 0x34000868, 0xaa0003f6, 0xaa1f03fa, 0xf90007f5, 0xb90007f3, 0xf9405a9b,
            0xd37cef48, 0xf8686b68, 0xf9403113, 0xb40006d3, 0xf94007e8, 0xf9400260, 0xf9403115,
            0xf94002a1, 0x94000000, 0x36000600, 0xaa1603e0, 0x94000000, 0x7100041f, 0x5400064b,
            0xf940067c, 0xf94006bd, 0xaa1f03f7, 0x2a0003f3, 0xaa1603e0, 0x2a1703e1, 0x94000000,
            0x94000000, 0xf94007a8, 0x12000415, 0x52800021, 0xf8777908, 0xaa0803e0, 0x94000000,
            0xf9400788, 0xaa0003f8, 0x52800021, 0xf8777908, 0xaa0803e0, 0x94000000, 0xaa0003f9,
            0x340000f5, 0xaa1803e0, 0x94000000, 0x37000080, 0xaa1903e0, 0x94000000, 0x360000e0,
            0xeb19031f, 0x540001c1, 0x910006f7, 0xeb17027f, 0x54fffc81, 0x14000010, 0x710006bf,
            0x54000081, 0xaa1803e0, 0xaa1903e1, 0x14000003, 0xaa1903e0, 0xaa1803e1, 0x94000000,
            0x3707fe80, 0x79425688, 0x9100075a, 0xeb08035f, 0x54fff863, 0xaa1f03e0, 0x14000007,
            0x8b1a1368, 0xb9400908, 0xb94007e9, 0x0b292108, 0x8b28d288, 0x9104e100, 0xa9467bfd,
            0xa9454ff4, 0xa94457f6, 0xa9435ff8, 0xa94267fa, 0xa9416ffc, 0x9101c3ff, 0xd65f03c0,
        ];
        if executable_words(file, address, BODY_V29_12A_INLINED.len())
            .is_some_and(|body| fingerprint(file, address, &body, &BODY_V29_12A_INLINED))
        {
            return true;
        }
    }

    false
}

fn fingerprint(file: &object::File<'_>, address: u64, body: &[u32], profile: &[u32]) -> bool {
    body.iter()
        .zip(profile)
        .enumerate()
        .all(|(index, (&word, &expected))| {
            if expected != 0x94000000 {
                return word == expected;
            }
            let pc = address + index as u64 * 4;
            word & 0xfc000000 == 0x94000000
                && branch_target(word, pc)
                    .is_some_and(|target| executable_words(file, target, 1).is_some())
        })
}

#[cfg(test)]
mod tests {
    use super::*;

    const BASE: u64 = 0x100000;
    const SLOW: u64 = BASE + 0x440;

    fn fixture(slot: u16) -> Vec<u32> {
        let mut instructions = vec![
            0x9000000a, // ADRP x10, current page
            0xf9400288, // LDR x8, [x20]
            0xf941f14a, // LDR x10, [x10, #0x3e0]
            0x79425d09, // LDRH w9, [x8, #0x12e]
            0xf9400141, // LDR x1, [x10]
            0xb4000129, // CBZ x9, fallback
            0xf940590a, // LDR x10, [x8, #0xb0]
            0x9100214a, // ADD x10, x10, #8
            0xf85f814b, // LDUR x11, [x10, #-8]
            0xeb01017f, // CMP x11, x1
            0x54000100, // B.EQ fast path
            0xf1000529, // SUBS x9, x9, #1
            0x9100414a, // ADD x10, x10, #0x10
            0x54ffff61, // B.NE comparison
            0xaa1403e0, // MOV x0, x20
        ];
        instructions.push(if slot == 0 {
            0x2a1f03e2 // MOV w2, wzr
        } else {
            0x52800002 | u32::from(slot) << 5 // MOV w2, slot
        });
        instructions.push(0x94000100); // BL external helper
        if slot == 0 {
            instructions.extend([
                0x14000004, // B invoke
                0xb9800149, 0x8b091108, 0x9104e100, // vtable[offset]
                0xa9400408, 0xaa1403e0, 0xd63f0100, // Invoke using BLR
                0xd65f03c0,
            ]);
        } else {
            instructions.extend([
                0x14000005, // B invoke
                0xb9400149,
                0x11000129 | u32::from(slot) << 10,
                0x8b29d108,
                0x9104e100,
                0xa9400803,
                0xaa1403e0,
                0xaa1303e1, // vtable[offset + slot] and invocation
                0xa9414ff4,
                0xa8c257fe,
                0xd61f0060, // frame restore and tail transfer
            ]);
        }
        instructions
    }

    fn sites_with_count(instructions: &[u32], slow: Option<u32>) -> Vec<DispatchSite> {
        let code: Vec<u8> = instructions
            .iter()
            .flat_map(|word| word.to_le_bytes())
            .collect();
        scan(&Code::new(BASE, &code).unwrap(), |address| {
            (address == SLOW).then_some(slow).flatten()
        })
    }

    fn sites(instructions: &[u32], slow: bool) -> Vec<DispatchSite> {
        sites_with_count(instructions, slow.then_some(INTERFACE_OFFSETS_COUNT_V29_1))
    }

    fn phase_fixture() -> Vec<u32> {
        let branch_link =
            |index: u64, address| 0x94000000 | ((address - BASE - index * 4) / 4) as u32;
        let mut getter = fixture(0);
        getter[10] = 0x540003a0; // Branch to its separate fast path.
        getter[16] = branch_link(35, SLOW);
        getter[17] = 0x14000019;
        let mut delivery = fixture(5);
        delivery[10] = 0x54000240;
        delivery[16] = branch_link(56, SLOW);
        delivery[17] = 0x1400000f;

        let mut method = vec![
            0xa9be57fe,
            0xa9014ff4,
            0x90000015,
            0xaa0103f4,
            0xaa0003f3,
            0x394312a8,
            0x370000c8,
            0x90000000,
            0xf941f000,
            branch_link(9, BASE + 0x400),
            0x52800028,
            0x390312a8,
            0xb9407a68,
            0x71000d1f,
            0x540002e0,
            0x35000648,
            0x52800028,
            0xb9007a68,
            0xb4000794,
        ];
        method.extend_from_slice(&getter[..18]);
        method.extend_from_slice(&[0x52800088, 0xb9007a68, 0xb40004f4]);
        method.extend_from_slice(&delivery[..18]);
        method.extend_from_slice(&getter[18..24]);
        method.extend_from_slice(&[0xbd008260, 0xa9414ff4, 0xa8c257fe, 0xd65f03c0]);
        method.extend_from_slice(&delivery[18..]);
        method.push(branch_link(78, BASE + 0x480));
        method
    }

    fn phase_of(instructions: &[u32]) -> Option<serde_json::Value> {
        let code = Code {
            start: BASE,
            instructions: instructions.to_vec(),
        };
        let sites = scan(&code, |address| {
            (address == SLOW).then_some(INTERFACE_OFFSETS_COUNT_V29_1)
        });
        phase_switch(
            &code,
            &sites,
            |flag| flag == BASE + 0xc4,
            |init| init == BASE + 0x400,
        )
        .map(|(_, summary)| serde_json::to_value(summary).unwrap())
    }

    #[test]
    fn recovers_whole_switch_with_dynamic_phase_and_result_fields() {
        let mut method = phase_fixture();
        method[12] = 0xb9400268 | (0x8c / 4) << 10;
        method[13] = 0x7100011f | 7 << 10;
        method[16] = 0x52800008 | 30 << 5;
        method[17] = method[12] & !0x00400000;
        method[37] = 0x52800008 | 49 << 5;
        method[38] = method[17];
        method[64] = 0xbd000260 | (0x84 / 4) << 10;
        let summary = phase_of(&method).unwrap();
        assert_eq!(
            summary,
            serde_json::json!({
                "fieldOffset": 0x8c,
                "nullHandler": format!("{:#x}", BASE + 0x480),
                "cases": [
                    {"value": 0, "assignedValue": 30, "callAddress": format!("{:#x}", BASE + 63 * 4), "returnFieldOffset": 0x84},
                    {"value": 7, "assignedValue": 49, "callAddress": format!("{:#x}", BASE + 77 * 4)},
                ],
            })
        );
    }

    #[test]
    fn rejects_mutated_switch_side_effects_and_control_flow() {
        let method = phase_fixture();
        assert!(phase_of(&method).is_some());
        for (at, change) in [
            (9, 0x94000001),  // Unknown initialization call.
            (11, 0x390316a8), // Initializer flag is written to a different byte.
            (15, 0x35000628), // Default branch enters the timer store.
            (18, 0xb4000774), // Null receiver jumps into a call instead of the null path.
            (38, 0xb9008268), // The second transition writes a different field.
            (64, 0xbd008261), // Getter stores the wrong floating-point register.
            (74, 0xaa1403e1), // Tail-call argument is the receiver instead of this.
            (78, 0xd65f03c0), // Null receiver returns.
        ] {
            let mut mutant = method.clone();
            mutant[at] = change;
            assert!(phase_of(&mutant).is_none(), "instruction {at}");
        }
        let mut extra = method;
        extra.push(0xd503201f);
        assert!(phase_of(&extra).is_none());
    }

    #[test]
    fn matches_slot_zero_call_and_nonzero_tail_dispatch() {
        for (slot, block, call, count) in [(0, 21, 23, 0), (5, 22, 27, 1)] {
            assert_eq!(
                sites(&fixture(slot), true),
                [DispatchSite {
                    lookup: 0,
                    fast: 18,
                    block: BASE + block * 4,
                    call: BASE + call * 4,
                    got: BASE + 0x3e0,
                    slot,
                    integer_argument_count: Some(count),
                }]
            );
        }
    }

    #[test]
    fn only_matching_method_info_register_and_managed_arity_authorize_direct_call() {
        let mut method = InterfaceMethod {
            interface_name: "Game.IWorld".into(),
            method_name: "Deliver".into(),
            parameter_count: 0,
        };
        let call = ResolvedCall::from_site(&sites(&fixture(5), true).pop().unwrap(), &method);
        let row = serde_json::to_value(call).unwrap();
        assert_eq!(row["methodName"], "Deliver");
        assert!(row.get("directArgumentCount").is_none());

        method.parameter_count = 1;
        let call = ResolvedCall::from_site(&sites(&fixture(5), true).pop().unwrap(), &method);
        assert_eq!(
            serde_json::to_value(call).unwrap()["directArgumentCount"],
            1
        );

        let mut instructions = fixture(5);
        instructions[22] = 0xa9401003; // LDP x3, x4, [x0]
        assert_eq!(sites(&instructions, true)[0].integer_argument_count, None);

        let mut instructions = fixture(5);
        instructions[24] = mov_x(4, 19); // No proven x1 user argument.
        assert_eq!(sites(&instructions, true)[0].integer_argument_count, None);

        let mut instructions = fixture(5);
        instructions.swap(24, 25); // x1 setup follows a callee-register restore.
        assert_eq!(sites(&instructions, true)[0].integer_argument_count, None);
    }

    #[test]
    fn requires_both_paths_to_agree_and_rejects_extra_incoming_edges() {
        let mut code = fixture(5);
        assert!(sites(&code, false).is_empty()); // unrecognized helper
        code[19] = 0x11001929; // vtable[offset + 6], fallback still 5
        assert!(sites(&code, true).is_empty());

        let mut code = fixture(0);
        code.push(0x17fffffc); // another edge into the common invoke block at index 21
        assert!(sites(&code, true).is_empty());
    }

    #[test]
    fn matches_v29_count_offset_swapped_fallback_and_older_clang_epilogues() {
        // v29.0 (0x12a) with swapped `mov w2, #5; mov x0, x20` and older NDK Clang
        // tail-call epilogue: `ldp x19, x30, [sp, #0x10]; ldp x21, x20, [sp], #0x20; br x3`.
        let mut code = fixture(5);
        code[3] = 0x79425509; // LDRH w9, [x8, #0x12a]
        code.swap(14, 15); // MOV w2, #5 before MOV x0, x20
        code[25] = 0xa9417bf3; // LDP x19, x30, [sp, #0x10]
        code[26] = 0xa8c253f5; // LDP x21, x20, [sp], #0x20
        assert_eq!(
            sites_with_count(&code, Some(INTERFACE_OFFSETS_COUNT_V29_0)),
            [DispatchSite {
                lookup: 0,
                fast: 18,
                block: BASE + 22 * 4,
                call: BASE + 27 * 4,
                got: BASE + 0x3e0,
                slot: 5,
                integer_argument_count: Some(1),
            }]
        );
        // Mismatched slow-path count offset must be rejected.
        assert!(sites_with_count(&code, Some(INTERFACE_OFFSETS_COUNT_V29_1)).is_empty());

        // Older NDK Clang interleaving `mov x0, x20` after `ldp x19, x30, [sp, #0x10]`
        // and before `ldr x20, [sp], #0x20`.
        let mut interleaved = code.clone();
        interleaved[23] = mov_x(1, 19);
        interleaved[24] = 0xa9417bf3; // LDP x19, x30, [sp, #0x10]
        interleaved[25] = mov_x(0, 20);
        interleaved[26] = 0xf84207f4; // LDR x20, [sp], #0x20
        assert_eq!(
            sites_with_count(&interleaved, Some(INTERFACE_OFFSETS_COUNT_V29_0)),
            [DispatchSite {
                lookup: 0,
                fast: 18,
                block: BASE + 22 * 4,
                call: BASE + 27 * 4,
                got: BASE + 0x3e0,
                slot: 5,
                integer_argument_count: Some(1),
            }]
        );

        // Single-pair older Clang tail-call epilogue: `ldp x19, x30, [sp], #0x10`.
        let mut single_pair = fixture(5);
        single_pair[3] = 0x79425509;
        single_pair.swap(14, 15);
        single_pair.splice(25..27, [0xa8c17bf3]); // LDP x19, x30, [sp], #0x10
        assert_eq!(
            sites_with_count(&single_pair, Some(INTERFACE_OFFSETS_COUNT_V29_0)),
            [DispatchSite {
                lookup: 0,
                fast: 18,
                block: BASE + 22 * 4,
                call: BASE + 26 * 4,
                got: BASE + 0x3e0,
                slot: 5,
                integer_argument_count: Some(1),
            }]
        );

        // Reject `mov x0, receiver` after receiver (x20) has already been restored from stack.
        let mut clobbered_receiver = interleaved.clone();
        clobbered_receiver[24] = 0xa9417bf4; // LDP x20, x30, [sp, #0x10]
        assert!(
            sites_with_count(&clobbered_receiver, Some(INTERFACE_OFFSETS_COUNT_V29_0)).is_empty()
        );

        // Reject tail-call `br` when x30 was restored without popping SP.
        let mut missing_sp_pop = code.clone();
        missing_sp_pop.remove(26);
        assert!(sites_with_count(&missing_sp_pop, Some(INTERFACE_OFFSETS_COUNT_V29_0)).is_empty());

        // Reject non-tail `blr` if x30 was restored.
        let mut blr_with_lr_restore = missing_sp_pop;
        blr_with_lr_restore[26] = 0xd63f0060; // BLR x3
        assert!(
            sites_with_count(&blr_with_lr_restore, Some(INTERFACE_OFFSETS_COUNT_V29_0)).is_empty()
        );

        // Reject v29.1 (0x12e) site if slow path reports v29.0 (0x12a).
        assert!(sites_with_count(&fixture(0), Some(INTERFACE_OFFSETS_COUNT_V29_0)).is_empty());
    }

    fn minimal_aarch64_elf(text_va: u64, text_words: &[u32]) -> Vec<u8> {
        let mut code = Vec::with_capacity(text_words.len() * 4);
        for word in text_words {
            code.extend_from_slice(&word.to_le_bytes());
        }
        let shstrtab: &[u8] = b"\0.text\0.shstrtab\0";
        let ehdr_size = 64usize;
        let text_off = ehdr_size;
        let shstr_off = text_off + code.len();
        let sh_off = (shstr_off + shstrtab.len() + 7) & !7;
        let mut bytes = vec![0u8; sh_off + 3 * 64];
        // ELF64 header (little-endian AArch64 ET_DYN)
        bytes[0..4].copy_from_slice(b"\x7fELF");
        bytes[4] = 2; // ELFCLASS64
        bytes[5] = 1; // ELFDATA2LSB
        bytes[6] = 1; // EV_CURRENT
        bytes[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
        bytes[18..20].copy_from_slice(&183u16.to_le_bytes()); // EM_AARCH64
        bytes[20..24].copy_from_slice(&1u32.to_le_bytes()); // EV_CURRENT
        bytes[40..48].copy_from_slice(&(sh_off as u64).to_le_bytes()); // e_shoff
        bytes[52..54].copy_from_slice(&64u16.to_le_bytes()); // e_ehsize
        bytes[58..60].copy_from_slice(&64u16.to_le_bytes()); // e_shentsize
        bytes[60..62].copy_from_slice(&3u16.to_le_bytes()); // e_shnum
        bytes[62..64].copy_from_slice(&2u16.to_le_bytes()); // e_shstrndx
        bytes[text_off..text_off + code.len()].copy_from_slice(&code);
        bytes[shstr_off..shstr_off + shstrtab.len()].copy_from_slice(shstrtab);
        let write_shdr = |buf: &mut [u8],
                          idx: usize,
                          name: u32,
                          kind: u32,
                          flags: u64,
                          addr: u64,
                          off: u64,
                          size: u64| {
            let base = sh_off + idx * 64;
            buf[base..base + 4].copy_from_slice(&name.to_le_bytes());
            buf[base + 4..base + 8].copy_from_slice(&kind.to_le_bytes());
            buf[base + 8..base + 16].copy_from_slice(&flags.to_le_bytes());
            buf[base + 16..base + 24].copy_from_slice(&addr.to_le_bytes());
            buf[base + 24..base + 32].copy_from_slice(&off.to_le_bytes());
            buf[base + 32..base + 40].copy_from_slice(&size.to_le_bytes());
        };
        write_shdr(
            &mut bytes,
            1,
            1,
            1,
            0x6,
            text_va,
            text_off as u64,
            code.len() as u64,
        );
        write_shdr(
            &mut bytes,
            2,
            7,
            3,
            0,
            0,
            shstr_off as u64,
            shstrtab.len() as u64,
        );
        bytes
    }

    #[test]
    fn fingerprints_v29_and_v31_slow_paths_with_matching_variance_lookups() {
        let bl = |from: usize, to: usize| {
            let delta = (to as i64 - from as i64) as u32 & 0x03ff_ffff;
            0x9400_0000 | delta
        };

        let make_v29_slow = |prologue: [u32; 3],
                             ldrb: u32,
                             epilogue: [u32; 5],
                             var_idx: usize,
                             stub_idx: usize,
                             slow_idx: usize| {
            let mut w = Vec::with_capacity(33);
            w.extend_from_slice(&prologue);
            w.extend_from_slice(&[
                0xf9400015,
                0xaa0003f6,
                0x2a0203f3,
                0xaa0103f4,
                0xaa1503e0,
                bl(slow_idx + 8, var_idx),
                0xaa0003f7,
                0xb50001c0,
                ldrb,
                0x36200228,
                0xf9400ac8,
                0xb40001e8,
                0xaa1603e0,
                0xaa1403e1,
                0x2a1303e2,
                bl(slow_idx + 18, stub_idx),
                0xb4000140,
                0xf9400408,
                0xaa0003f7,
                0xf9401100,
                bl(slow_idx + 23, stub_idx),
            ]);
            w.extend_from_slice(&epilogue);
            w.extend_from_slice(&[
                0xaa1503e0,
                0xaa1403e1,
                0x2a1303e2,
                bl(slow_idx + 32, stub_idx),
            ]);
            w
        };

        let make_v29_var = |count_offset: u32, stub_idx: usize, var_idx: usize| -> Vec<u32> {
            let ldrh_x0 = 0x79400008 | ((count_offset / 2) << 10);
            let ldrh_x20 = 0x79400288 | ((count_offset / 2) << 10);
            vec![
                0xf81c0ffe,
                0xa9015ff8,
                0xa90257f6,
                0xa9034ff4,
                0xf9403028,
                0xb4000268,
                ldrh_x0,
                0xaa0003f4,
                0x34000208,
                0x2a0203f3,
                0xaa0103f5,
                0xaa1f03f6,
                0xaa1f03f7,
                0xf9405a98,
                0xaa1503e0,
                0xaa1403e2,
                0xf8766b01,
                bl(var_idx + 17, stub_idx),
                0x37000180,
                ldrh_x20,
                0x910006f7,
                0x910042d6,
                0xeb0802ff,
                0x54fffec3,
                0xaa1f03e0,
                0xa9434ff4,
                0xa94257f6,
                0xa9415ff8,
                0xf84407fe,
                0xd65f03c0,
                0x8b160308,
                0xb9400908,
                0x0b332108,
                0x8b28d288,
                0x9104e100,
                0x17fffff6,
            ]
        };

        // Build one ELF containing:
        // [0]: stub `ret`
        // [1..37]: v29.1 variance_lookup (0x12e)
        // [37..70]: v29.1 slow_path (mahjong layout: 0x136 + EPILOGUE_NEW)
        // [70..168]: v29.0 inlined variance_lookup (beecolony layout: 0x12a)
        // [168..201]: v29.0 slow_path (beecolony layout: 0x133 + PROLOGUE_OLD/EPILOGUE_OLD)
        // [201..234]: mismatched v29.0 slow_path (0x133) calling 0x12e variance_lookup -> must reject!
        // [234..267]: mismatched prologue/epilogue -> must reject!
        let mut text = vec![0xd65f03c0u32]; // [0] stub
        let var_12e_idx = text.len();
        text.extend(make_v29_var(INTERFACE_OFFSETS_COUNT_V29_1, 0, var_12e_idx));

        let slow_v29_1_idx = text.len();
        text.extend(make_v29_slow(
            [0xa9bd5ffe, 0xa90157f6, 0xa9024ff4],
            0x3944daa8,
            [0xa9424ff4, 0xa94157f6, 0xaa1703e0, 0xa8c35ffe, 0xd65f03c0],
            var_12e_idx,
            0,
            slow_v29_1_idx,
        ));

        let var_12a_inlined_idx = text.len();
        let mut inlined = vec![
            0xd101c3ff, 0xa9016ffc, 0xa90267fa, 0xa9035ff8, 0xa90457f6, 0xa9054ff4, 0xa9067bfd,
            0xaa0103f5, 0xf9403021, 0xb4000921, 0xaa0003f4, 0xf94002a0, 0x2a0203f3, 0x94000000,
            0x79425688, 0x34000868, 0xaa0003f6, 0xaa1f03fa, 0xf90007f5, 0xb90007f3, 0xf9405a9b,
            0xd37cef48, 0xf8686b68, 0xf9403113, 0xb40006d3, 0xf94007e8, 0xf9400260, 0xf9403115,
            0xf94002a1, 0x94000000, 0x36000600, 0xaa1603e0, 0x94000000, 0x7100041f, 0x5400064b,
            0xf940067c, 0xf94006bd, 0xaa1f03f7, 0x2a0003f3, 0xaa1603e0, 0x2a1703e1, 0x94000000,
            0x94000000, 0xf94007a8, 0x12000415, 0x52800021, 0xf8777908, 0xaa0803e0, 0x94000000,
            0xf9400788, 0xaa0003f8, 0x52800021, 0xf8777908, 0xaa0803e0, 0x94000000, 0xaa0003f9,
            0x340000f5, 0xaa1803e0, 0x94000000, 0x37000080, 0xaa1903e0, 0x94000000, 0x360000e0,
            0xeb19031f, 0x540001c1, 0x910006f7, 0xeb17027f, 0x54fffc81, 0x14000010, 0x710006bf,
            0x54000081, 0xaa1803e0, 0xaa1903e1, 0x14000003, 0xaa1903e0, 0xaa1803e1, 0x94000000,
            0x3707fe80, 0x79425688, 0x9100075a, 0xeb08035f, 0x54fff863, 0xaa1f03e0, 0x14000007,
            0x8b1a1368, 0xb9400908, 0xb94007e9, 0x0b292108, 0x8b28d288, 0x9104e100, 0xa9467bfd,
            0xa9454ff4, 0xa94457f6, 0xa9435ff8, 0xa94267fa, 0xa9416ffc, 0x9101c3ff, 0xd65f03c0,
        ];
        for (offset, word) in inlined.iter_mut().enumerate() {
            if *word == 0x94000000 {
                *word = bl(var_12a_inlined_idx + offset, 0);
            }
        }
        text.extend(inlined);

        let slow_v29_0_idx = text.len();
        text.extend(make_v29_slow(
            [0xa9bd5bf7, 0xa90153f5, 0xa9027bf3],
            0x3944cea8,
            [0xa9427bf3, 0xa94153f5, 0xaa1703e0, 0xa8c35bf7, 0xd65f03c0],
            var_12a_inlined_idx,
            0,
            slow_v29_0_idx,
        ));

        let mismatched_offset_idx = text.len();
        text.extend(make_v29_slow(
            [0xa9bd5bf7, 0xa90153f5, 0xa9027bf3],
            0x3944cea8, // 0x12a COM flag
            [0xa9427bf3, 0xa94153f5, 0xaa1703e0, 0xa8c35bf7, 0xd65f03c0],
            var_12e_idx, // mismatched 0x12e variance lookup
            0,
            mismatched_offset_idx,
        ));

        let mismatched_frame_idx = text.len();
        text.extend(make_v29_slow(
            [0xa9bd5ffe, 0xa90157f6, 0xa9024ff4], // PROLOGUE_NEW
            0x3944daa8,
            [0xa9427bf3, 0xa94153f5, 0xaa1703e0, 0xa8c35bf7, 0xd65f03c0], // EPILOGUE_OLD
            var_12e_idx,
            0,
            mismatched_frame_idx,
        ));

        let elf_bytes = minimal_aarch64_elf(BASE, &text);
        let file = object::File::parse(&*elf_bytes).unwrap();

        assert_eq!(
            slow_path_count_offset(&file, BASE + slow_v29_1_idx as u64 * 4),
            Some(INTERFACE_OFFSETS_COUNT_V29_1)
        );
        assert!(slow_path(&file, BASE + slow_v29_1_idx as u64 * 4));
        assert_eq!(
            slow_path_count_offset(&file, BASE + slow_v29_0_idx as u64 * 4),
            Some(INTERFACE_OFFSETS_COUNT_V29_0)
        );
        assert!(slow_path(&file, BASE + slow_v29_0_idx as u64 * 4));
        assert_eq!(
            slow_path_count_offset(&file, BASE + mismatched_offset_idx as u64 * 4),
            None
        );
        assert_eq!(
            slow_path_count_offset(&file, BASE + mismatched_frame_idx as u64 * 4),
            None
        );
    }
}
