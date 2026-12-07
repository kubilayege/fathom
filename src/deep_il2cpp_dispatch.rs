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

/// Matches the Unity 6000 ARM64 interface-offset search, including its fallback,
/// before asking the matching v31 or v39 metadata to resolve the slot.
pub(crate) fn resolve(
    file: &object::File<'_>,
    code_bytes: &[u8],
    start: u64,
    metadata_path: &Path,
) -> Result<DispatchResolution> {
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
    helpers: &mut BTreeMap<u64, bool>,
) -> Vec<DispatchSite> {
    scan(code, |address| {
        *helpers
            .entry(address)
            .or_insert_with(|| slow_path(file, address))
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

fn scan(code: &Code, mut is_slow_path: impl FnMut(u64) -> bool) -> Vec<DispatchSite> {
    // Most methods have no interface dispatch. Only index branch edges when
    // a window has the required ADRP, class count load and two fallback branches.
    let candidates: Vec<_> = code
        .instructions
        .windows(MIN_LOOKUP_INSTRUCTIONS)
        .enumerate()
        .filter_map(|(index, row)| {
            (row[0] & 0x9f000000 == 0x90000000
                && row[3] & 0xfffffc00 == (0x79400000 | ((0x12e / 2) << 10))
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
        .filter_map(|index| dispatch_at(code, index, &incoming, &mut is_slow_path))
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
    is_slow_path: &mut impl FnMut(u64) -> bool,
) -> Option<DispatchSite> {
    let row = code
        .instructions
        .get(start..start + MIN_LOOKUP_INSTRUCTIONS)?;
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
        || !unsigned_load_with_immediate(row[3], 0x79400000, count, class, 0x12e / 2)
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
        || row[14] != mov_x(0, receiver)
        || row[16] & 0xfc000000 != 0x94000000 // BL slow path
        || row[17] & 0xfc000000 != 0x14000000
    // B common invoke
    {
        return None;
    }
    let got =
        adrp(row[0], code.address(start))?.checked_add(u64::from((row[2] >> 10) & 0xfff) * 8)?;
    let slot = match row[15] {
        0x2a1f03e2 => 0, // MOV w2, wzr
        word if word & 0xffe0001f == 0x52800002 => ((word >> 5) & 0xffff) as u16,
        _ => return None,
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
    if !is_slow_path(code.target(start + 16)?) {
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
    if !(1..=18).contains(&function)
        || !(1..=7).contains(&method)
        || function == method
        || code.instructions.get(start + 1) != Some(&mov_x(0, receiver))
    {
        return None;
    }
    let mut restored_link = false;
    let mut restored_callee = false;
    let mut arg_mask: Option<u8> = Some(0);
    for index in start + 2..start + 12 {
        let word = *code.instructions.get(index)?;
        let tail_transfer = word == (0xd61f0000 | function << 5);
        if tail_transfer || word == (0xd63f0000 | function << 5) {
            if restored_link != tail_transfer {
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
        let destination = rd(word);
        let source = (word >> 16) & 31;
        if !restored_link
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
        let second = (word >> 10) & 31;
        if word & 0xffc003e0 == 0xa94003e0
            && (19..=29).contains(&destination)
            && (19..=29).contains(&second)
            && !restored_link
        {
            restored_callee = true;
            continue;
        }
        // ldp x30, xR, [sp], #imm  OR  ldr x30, [sp], #imm
        let restores_lr_pair = word & 0xffc003ff == 0xa8c003fe && (19..=29).contains(&second);
        let restores_lr_single = word & 0xffe00fff == 0xf84007fe;
        if (!restores_lr_pair && !restores_lr_single) || restored_link {
            return None;
        }
        restored_link = true;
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

/// Fingerprint the stock v31 slow-path wrapper. Position-dependent direct calls
/// are validated as executable; the first helper must contain the stock
/// variance lookup ending in the same vtable entry calculation.
pub(crate) fn slow_path(file: &object::File<'_>, address: u64) -> bool {
    // Save receiver, interface and slot; look up class, then test the optional
    // COM path. All internal branches must retain their exact destinations.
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
            .is_some_and(|lookup| variance_lookup(file, lookup))
}

fn variance_lookup(file: &object::File<'_>, address: u64) -> bool {
    // Stock generic-variance table scan, with its slot and vtable calculation.
    const BODY: [u32; 38] = [
        0xf9403028, 0xb4000328, 0xf81c0ffe, 0xa9015ff8, 0xa90257f6, 0xa9034ff4, 0x79425c08,
        0xaa0003f4, 0x34000208, 0x2a0203f3, 0xaa0103f5, 0xaa1f03f6, 0xaa1f03f7, 0xf9405a98,
        0xaa1503e0, 0xaa1403e2, 0xf8766b01, 0x94000000, 0x37000140, 0x79425e88, 0x910006f7,
        0x910042d6, 0xeb0802ff, 0x54fffec3, 0xaa1f03e0, 0x14000008, 0xaa1f03e0, 0xd65f03c0,
        0x8b160308, 0xb9400908, 0x0b332108, 0x8b28d288, 0x9104e100, 0xa9434ff4, 0xa94257f6,
        0xa9415ff8, 0xf84407fe, 0xd65f03c0,
    ];
    executable_words(file, address, BODY.len())
        .is_some_and(|body| fingerprint(file, address, &body, &BODY))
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

    fn sites(instructions: &[u32], slow: bool) -> Vec<DispatchSite> {
        let code: Vec<u8> = instructions
            .iter()
            .flat_map(|word| word.to_le_bytes())
            .collect();
        scan(&Code::new(BASE, &code).unwrap(), |address| {
            slow && address == SLOW
        })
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
        let sites = scan(&code, |address| address == SLOW);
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
}
