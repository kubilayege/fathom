use std::collections::BTreeSet;
use std::ops::Range;

use ghidra_decompiler::address::Address;
use ghidra_decompiler::architecture::Architecture;
use ghidra_decompiler::database::Database;
use ghidra_decompiler::error::{Error, Result};
use ghidra_decompiler::funcdata::Funcdata;
use ghidra_decompiler::loadimage::LoadImage;

const AARCH64_INSTRUCTION_BYTES: u64 = 4;
const HELPER_SCAN_INSTRUCTIONS: usize = 32;
const TAIL_PROLOGUE_SCAN_BYTES: usize = 32 * AARCH64_INSTRUCTION_BYTES as usize;
const PROOF_INSTRUCTION_BUDGET: usize = 512;
const PROOF_DEPTH_LIMIT: usize = 8;
/// How far a conditional branch may skip ahead within a straight-line path.
const SKIP_LIMIT_BYTES: u64 = 8 * AARCH64_INSTRUCTION_BYTES;

pub(crate) fn apply_tail_transfers(
    function: &mut Funcdata,
    architecture: &mut Architecture,
    start: &Address,
    length: u64,
    known_entries: &BTreeSet<u64>,
    executable_ranges: &[Range<u64>],
) -> Result<()> {
    if length == 0 {
        return Ok(());
    }
    let first = start.get_offset();
    let end = first
        .checked_add(length)
        .ok_or_else(|| Error::Lowlevel("The method range overflows the address space".into()))?;
    if !first.is_multiple_of(AARCH64_INSTRUCTION_BYTES)
        || !length.is_multiple_of(AARCH64_INSTRUCTION_BYTES)
    {
        return Err(Error::Lowlevel(
            "The method range must be ARM64-aligned".into(),
        ));
    }

    let loader = architecture
        .loader
        .as_deref()
        .ok_or_else(|| Error::Lowlevel("Missing method image".into()))?;
    let scan_length =
        length.min(u64::from(architecture.max_instructions) * AARCH64_INSTRUCTION_BYTES);
    let extent = first..end;
    if scan_length == length
        && let Some(site) =
            unnamed_tail_transfer(loader, start, &extent, known_entries, executable_ranges)?
    {
        function
            .get_override()
            .insert_flow_override(&site, "callreturn")?;
    }

    let mut bytes = vec![0u8; scan_length as usize];
    loader.load_fill(&mut bytes, start)?;
    let words: Vec<u32> = arm64_words(&bytes).collect();
    for (index, &instruction) in words.iter().enumerate() {
        let site_offset = index as u64 * AARCH64_INSTRUCTION_BYTES;
        let pc = first + site_offset;
        let is_direct_tail = is_tail_transfer(instruction, pc, &extent, known_entries);
        let is_indirect_tail = is_tail_indirect_branch_instruction(instruction)
            && is_epilogue_tail_branch(&words, index);
        if is_direct_tail || is_indirect_tail {
            function
                .get_override()
                .insert_flow_override(&start.add(site_offset as i64), "callreturn")?;
        }
    }
    Ok(())
}

pub(crate) fn arm32_direct_branch_target(instruction: u32, site: u64) -> Option<u64> {
    let displacement = i64::from((instruction as i32) << 8 >> 8) * 4;
    let pc = site.checked_add(8)?;
    if instruction & 0xfe00_0000 == 0xfa00_0000 {
        // BLX <label>: H bit at bit 24 adds halfword offset (+2).
        let half = i64::from((instruction >> 23) & 2);
        pc.checked_add_signed(displacement + half)
    } else {
        pc.checked_add_signed(displacement)
    }
}

pub(crate) fn apply_arm32_tail_transfers(
    function: &mut Funcdata,
    architecture: &mut Architecture,
    start: &Address,
    length: u64,
    thumb: bool,
    known_entries: &BTreeSet<u64>,
) -> Result<()> {
    if length == 0 || thumb {
        return Ok(());
    }
    let first = start.get_offset();
    let end = first
        .checked_add(length)
        .ok_or_else(|| Error::Lowlevel("The method range overflows the address space".into()))?;
    if !first.is_multiple_of(4) || !length.is_multiple_of(4) {
        return Ok(());
    }
    let loader = architecture
        .loader
        .as_deref()
        .ok_or_else(|| Error::Lowlevel("Missing method image".into()))?;
    let scan_length = length.min(u64::from(architecture.max_instructions) * 4);
    let extent = first..end;
    let mut bytes = vec![0u8; scan_length as usize];
    loader.load_fill(&mut bytes, start)?;
    for (index, instruction) in arm64_words(&bytes).enumerate() {
        // Unconditional ARM32 B <imm24>: cond=0xe, bits[27:24]=0xa.
        if instruction & 0xff00_0000 != 0xea00_0000 {
            continue;
        }
        let site_offset = index as u64 * 4;
        let pc = first + site_offset;
        if arm32_direct_branch_target(instruction, pc)
            .is_some_and(|target| !extent.contains(&target) && known_entries.contains(&target))
        {
            function
                .get_override()
                .insert_flow_override(&start.add(site_offset as i64), "callreturn")?;
        }
    }
    Ok(())
}

pub(crate) fn is_tail_indirect_branch_instruction(instruction: u32) -> bool {
    let masked_register = instruction & 0xffff_fc1f;
    let masked_register_pair = instruction & 0xffff_fc00;
    if !(matches!(masked_register, 0xd61f_0000 | 0xd61f_081f | 0xd61f_0c1f)
        || matches!(masked_register_pair, 0xd71f_0800 | 0xd71f_0c00))
    {
        return false;
    }
    let reg = (instruction >> 5) & 31;
    // Exclude x16/x17 (linker/PLT thunks) and x30 (return).
    reg != 16 && reg != 17 && reg != 30
}

/// Checks whether the instructions immediately preceding `words[index]` tear down
/// the current stack frame (restoring `x30` from `sp` and releasing `sp`). An
/// intra-function branch or jump table never restores `x30` and tears down `sp`.
pub(crate) fn is_epilogue_tail_branch(words: &[u32], index: usize) -> bool {
    let window_start = index.saturating_sub(8);
    let mut restored_lr = false;
    let mut released_sp = false;
    for &word in words[window_start..index].iter().rev() {
        if restores_lr_and_releases_sp(word) {
            restored_lr = true;
            released_sp = true;
            break;
        }
        if releases_sp_imm(word) {
            released_sp = true;
            continue;
        }
        if restores_lr_from_sp(word) {
            restored_lr = true;
            if released_sp {
                break;
            }
            continue;
        }
        if !is_straight_line_instruction(word) {
            break;
        }
        // If x30 is overwritten after being restored (e.g. a non-epilogue load), stop.
        if !restored_lr && writes_x30(word) {
            return false;
        }
    }
    restored_lr && released_sp
}

fn restores_lr_and_releases_sp(word: u32) -> bool {
    // ldp x30, xR, [sp], #imm  OR  ldp xR, x30, [sp], #imm
    let ldp_post =
        word & 0xffc0_03e0 == 0xa8c0_03e0 && ((word & 31) == 30 || ((word >> 10) & 31) == 30);
    // ldr x30, [sp], #imm
    let ldr_post = word & 0xffe0_0fff == 0xf840_07fe;
    ldp_post || ldr_post
}

fn restores_lr_from_sp(word: u32) -> bool {
    // ldp x30, xR, [sp, #imm]  OR  ldp xR, x30, [sp, #imm]
    let ldp_off =
        word & 0xffc0_03e0 == 0xa940_03e0 && ((word & 31) == 30 || ((word >> 10) & 31) == 30);
    // ldr x30, [sp, #imm]  (unsigned offset)
    let ldr_off = word & 0xffc0_03ff == 0xf940_03fe;
    // ldur x30, [sp, #simm]
    let ldur_off = word & 0xffe0_0fff == 0xf840_03fe;
    ldp_off || ldr_off || ldur_off
}

fn releases_sp_imm(word: u32) -> bool {
    // add sp, sp, #imm  (64-bit)
    word & 0xff80_03ff == 0x9100_03ff
}

fn writes_x30(word: u32) -> bool {
    // Conservative check: any load/data-processing writing rd=30, except stores/branches.
    let op0 = (word >> 25) & 0xf;
    if matches!(op0, 8 | 9 | 5 | 13) && (word & 31) == 30 {
        return true;
    }
    false
}

fn is_tail_transfer(
    instruction: u32,
    site: u64,
    extent: &Range<u64>,
    known_entries: &BTreeSet<u64>,
) -> bool {
    // B is a signed PC-relative imm26 scaled by four. BL, conditional and indirect branches
    // retain their ordinary decompiler semantics.
    if instruction & 0xfc00_0000 != 0x1400_0000 {
        return false;
    }
    direct_branch_target(instruction, site)
        .is_some_and(|target| !extent.contains(&target) && known_entries.contains(&target))
}

// A terminal jump into a stripped helper can make the decompiler absorb the callee as
// an internal block and misclassify earlier calls to it. Require a matching frame
// restore and a call to the same address on the straight-line path from the entry.
pub(crate) fn unnamed_tail_transfer(
    loader: &dyn LoadImage,
    start: &Address,
    extent: &Range<u64>,
    known_entries: &BTreeSet<u64>,
    executable_ranges: &[Range<u64>],
) -> Result<Option<Address>> {
    let length = extent.end - extent.start;
    const EPILOGUE_BYTES: u64 = 12;
    if length < 24 || executable_ranges.is_empty() {
        return Ok(None);
    }
    let tail = start.add((length - AARCH64_INSTRUCTION_BYTES) as i64);
    let mut epilogue = [0; EPILOGUE_BYTES as usize];
    loader.load_fill(&mut epilogue, &start.add((length - EPILOGUE_BYTES) as i64))?;
    let mut words = arm64_words(&epilogue);
    let load_link = words.next().expect("three epilogue words");
    let restore_sp = words.next().expect("three epilogue words");
    let branch = words.next().expect("three epilogue words");
    if branch & 0xfc00_0000 != 0x1400_0000 {
        return Ok(None);
    }
    let Some(target) = direct_branch_target(branch, tail.get_offset()) else {
        return Ok(None);
    };
    if extent.contains(&target)
        || known_entries.contains(&target)
        || !executable_address(executable_ranges, target)
    {
        return Ok(None);
    }

    // Match ldp x29, x30, [sp, #slot] and add sp, sp, #frame_size.
    let frame_size = (restore_sp >> 10) & 0xfff;
    let stack_slot = (load_link >> 15) & 0x7f;
    if load_link & 0xffc0_7fff != 0xa940_7bfd
        || restore_sp & 0xffc0_03ff != 0x9100_03ff
        || !frame_size.is_multiple_of(16)
        || stack_slot >= 64
        || stack_slot * 8 + 16 > frame_size
    {
        return Ok(None);
    }

    let mut prefix = [0; TAIL_PROLOGUE_SCAN_BYTES];
    let bytes =
        &mut prefix[..(length - EPILOGUE_BYTES).min(TAIL_PROLOGUE_SCAN_BYTES as u64) as usize];
    loader.load_fill(bytes, start)?;
    let mut words = arm64_words(bytes);
    // The corresponding sub and stp must save the same frame and link register slot.
    if words.next() != Some(restore_sp ^ 0x4000_0000)
        || words.next() != Some(load_link ^ 0x0040_0000)
    {
        return Ok(None);
    }
    for (index, word) in words.enumerate() {
        if word & 0xfc00_0000 == 0x9400_0000 {
            let site = extent.start + (index as u64 + 2) * AARCH64_INSTRUCTION_BYTES;
            if direct_branch_target(word, site) == Some(target) {
                return Ok(Some(tail));
            }
        } else if !is_straight_line_instruction(word) {
            break;
        }
    }
    Ok(None)
}

fn arm64_words(bytes: &[u8]) -> impl Iterator<Item = u32> + '_ {
    bytes
        .chunks_exact(4)
        .map(|bytes| u32::from_le_bytes(bytes.try_into().expect("four instruction bytes")))
}

fn is_straight_line_instruction(instruction: u32) -> bool {
    matches!((instruction >> 25) & 0xf, 4..=9 | 12..=15)
        || matches!(
            instruction,
            0xd503_201f | 0xd503_245f | 0xd503_233f | 0xd503_237f
        )
}

pub(crate) fn direct_branch_target(instruction: u32, site: u64) -> Option<u64> {
    let displacement = i64::from((instruction as i32) << 6 >> 6) * 4;
    site.checked_add_signed(displacement)
}

pub(crate) fn executable_address(ranges: &[Range<u64>], address: u64) -> bool {
    address.is_multiple_of(AARCH64_INSTRUCTION_BYTES)
        && address.checked_add(3).is_some_and(|last| {
            ranges
                .iter()
                .any(|range| range.contains(&address) && range.contains(&last))
        })
}

/// Infer wrappers only when a straight-line path reaches a verified noreturn callee.
/// Checks both final-instruction BL targets and extra observed call targets.
pub(crate) fn discover_noreturn_from_bytes(
    read: impl Fn(u64) -> Option<u32>,
    targets: impl IntoIterator<Item = (u64, u64)>,
    extra_candidates: impl IntoIterator<Item = u64>,
    known_entries: &BTreeSet<u64>,
    terminal_entries: &BTreeSet<u64>,
    executable_ranges: &[Range<u64>],
) -> BTreeSet<u64> {
    infer_noreturn_with_candidates(
        read,
        targets,
        extra_candidates,
        known_entries,
        terminal_entries,
        executable_ranges,
    )
}

/// Infer ARM32 noreturn wrappers when a straight-line ARM path reaches a verified noreturn callee.
pub(crate) fn discover_arm32_noreturn_from_bytes(
    read: impl Fn(u64) -> Option<u32>,
    candidates: impl IntoIterator<Item = u64>,
    known_entries: &BTreeSet<u64>,
    terminal_entries: &BTreeSet<u64>,
    ranges: &[Range<u64>],
) -> BTreeSet<u64> {
    let proven: BTreeSet<_> = terminal_entries
        .iter()
        .copied()
        .filter(|&address| executable_address(ranges, address))
        .collect();
    if proven.is_empty() {
        return proven;
    }
    let candidates: BTreeSet<_> = candidates
        .into_iter()
        .filter(|&address| executable_address(ranges, address))
        .collect();
    let mut proof = Arm32NoreturnProof {
        read,
        known_entries,
        candidates: &candidates,
        ranges,
        proven,
    };
    for &candidate in &candidates {
        let mut budget = PROOF_INSTRUCTION_BUDGET;
        proof.proves(candidate, &mut BTreeSet::new(), &mut budget);
    }
    proof.proven
}

fn is_arm32_straight_line(word: u32) -> bool {
    if word >> 28 != 0xe {
        return false;
    }
    // Reject branches (B/BL), BX/BLX, SVC, and anything writing PC (r15).
    match (word >> 25) & 7 {
        0 => {
            // Data processing / misc (exclude BX/BLX reg and Rd==15)
            if (word & 0x0ff0_00d0) == 0x0120_0010 {
                return false;
            }
            let rd = (word >> 12) & 0xf;
            rd != 15
        }
        1..=3 => {
            // Immediate data processing / LDR / STR (exclude Rd==15 on loads/ALU)
            let rd = (word >> 12) & 0xf;
            rd != 15
        }
        4 => {
            // LDM / STM (push/pop): straight-line unless LDM loads PC (bit 20 & bit 15)
            !((word & 0x0010_0000) != 0 && (word & 0x8000) != 0)
        }
        _ => false,
    }
}

struct Arm32NoreturnProof<'a, F> {
    read: F,
    known_entries: &'a BTreeSet<u64>,
    candidates: &'a BTreeSet<u64>,
    ranges: &'a [Range<u64>],
    proven: BTreeSet<u64>,
}

impl<F: Fn(u64) -> Option<u32>> Arm32NoreturnProof<'_, F> {
    fn proves(&mut self, start: u64, active: &mut BTreeSet<u64>, budget: &mut usize) -> bool {
        if self.proven.contains(&start) {
            return true;
        }
        if active.len() == PROOF_DEPTH_LIMIT || *budget == 0 || !active.insert(start) {
            return false;
        }
        let proven = self.proves_straight_line(start, active, budget);
        active.remove(&start);
        if proven {
            self.proven.insert(start);
        }
        proven
    }

    fn proves_straight_line(
        &mut self,
        start: u64,
        active: &mut BTreeSet<u64>,
        budget: &mut usize,
    ) -> bool {
        let mut calls = [0; HELPER_SCAN_INSTRUCTIONS];
        let mut call_count = 0;
        let mut site = start;
        for index in 0..HELPER_SCAN_INSTRUCTIONS {
            if *budget == 0 || !executable_address(self.ranges, site) {
                break;
            }
            if index != 0 && (self.known_entries.contains(&site) || self.candidates.contains(&site))
            {
                break;
            }
            *budget -= 1;
            let Some(instruction) = (self.read)(site) else {
                break;
            };
            let op = instruction & 0xff00_0000;
            if matches!(op, 0xea00_0000 | 0xeb00_0000) {
                let Some(target) = arm32_direct_branch_target(instruction, site) else {
                    break;
                };
                if self.proven.contains(&target) {
                    return true;
                }
                calls[call_count] = target;
                call_count += 1;
                if op == 0xea00_0000 {
                    break;
                }
            } else if !is_arm32_straight_line(instruction) {
                break;
            }
            let Some(next) = site.checked_add(4) else {
                break;
            };
            site = next;
        }
        calls[..call_count]
            .iter()
            .rev()
            .any(|&callee| self.proves(callee, active, budget))
    }
}

pub(crate) fn mark_noreturn(
    architecture: &mut Architecture,
    entries: &BTreeSet<u64>,
) -> Result<()> {
    let space = architecture
        .manager
        .get_default_code_space()
        .ok_or_else(|| Error::Lowlevel("Missing ARM64 address space".into()))?;
    let scope = architecture
        .symboltab_mut()?
        .get_global_scope()
        .ok_or_else(|| Error::Lowlevel("Missing global symbol scope".into()))?;
    for &offset in entries {
        let address = Address::new(space.clone(), offset);
        let symbol = match architecture
            .symboltab_mut()?
            .scope_find_function(scope, &address)
        {
            Some(symbol) => symbol,
            None => Database::scope_add_function(
                architecture,
                scope,
                &address,
                &format!("FUN_{offset:x}"),
            )?,
        };
        architecture.with_function(symbol, |function, _| {
            function.get_func_proto_mut().set_no_return(true);
            Ok(())
        })?;
    }
    Ok(())
}

#[cfg(test)]
fn infer_noreturn(
    read: impl Fn(u64) -> Option<u32>,
    targets: impl IntoIterator<Item = (u64, u64)>,
    known_entries: &BTreeSet<u64>,
    terminal_entries: &BTreeSet<u64>,
    ranges: &[Range<u64>],
) -> BTreeSet<u64> {
    infer_noreturn_with_candidates(
        read,
        targets,
        std::iter::empty(),
        known_entries,
        terminal_entries,
        ranges,
    )
}

fn infer_noreturn_with_candidates(
    read: impl Fn(u64) -> Option<u32>,
    targets: impl IntoIterator<Item = (u64, u64)>,
    extra_candidates: impl IntoIterator<Item = u64>,
    known_entries: &BTreeSet<u64>,
    terminal_entries: &BTreeSet<u64>,
    ranges: &[Range<u64>],
) -> BTreeSet<u64> {
    let proven: BTreeSet<_> = terminal_entries
        .iter()
        .copied()
        .filter(|&address| executable_address(ranges, address))
        .collect();
    if proven.is_empty() {
        return proven;
    }
    let mut candidates: BTreeSet<_> = targets
        .into_iter()
        .filter_map(|(start, length)| {
            let site = start.checked_add(length.checked_sub(AARCH64_INSTRUCTION_BYTES)?)?;
            if !executable_address(ranges, site) {
                return None;
            }
            let instruction = read(site)?;
            if instruction & 0xfc00_0000 != 0x9400_0000 {
                return None;
            }
            direct_branch_target(instruction, site)
        })
        .collect();
    candidates.extend(
        extra_candidates
            .into_iter()
            .filter(|&address| executable_address(ranges, address)),
    );
    let mut proof = NoreturnProof {
        read,
        known_entries,
        candidates: &candidates,
        ranges,
        proven,
    };
    for &candidate in &candidates {
        let mut budget = PROOF_INSTRUCTION_BUDGET;
        proof.proves(candidate, &mut BTreeSet::new(), &mut budget);
    }
    proof.proven
}

/// Where a conditional branch (`b.cond`, `cbz`, `cbnz`, `tbz`, `tbnz`) goes
/// when it is taken.
fn conditional_branch_target(instruction: u32, site: u64) -> Option<u64> {
    let (field, bits) =
        if instruction & 0xff00_0010 == 0x5400_0000 || instruction & 0x7e00_0000 == 0x3400_0000 {
            (instruction >> 5 & 0x7_ffff, 19)
        } else if instruction & 0x7e00_0000 == 0x3600_0000 {
            (instruction >> 5 & 0x3fff, 14)
        } else {
            return None;
        };
    let words = i64::from((field << (32 - bits)) as i32 >> (32 - bits));
    site.checked_add_signed(words * AARCH64_INSTRUCTION_BYTES as i64)
}

struct NoreturnProof<'a, F> {
    read: F,
    known_entries: &'a BTreeSet<u64>,
    candidates: &'a BTreeSet<u64>,
    ranges: &'a [Range<u64>],
    proven: BTreeSet<u64>,
}

impl<F: Fn(u64) -> Option<u32>> NoreturnProof<'_, F> {
    fn proves(&mut self, start: u64, active: &mut BTreeSet<u64>, budget: &mut usize) -> bool {
        if self.proven.contains(&start) {
            return true;
        }
        if active.len() == PROOF_DEPTH_LIMIT || *budget == 0 || !active.insert(start) {
            return false;
        }
        let proven = self.proves_straight_line(start, active, budget);
        active.remove(&start);
        if proven {
            self.proven.insert(start);
        }
        proven
    }

    fn proves_straight_line(
        &mut self,
        start: u64,
        active: &mut BTreeSet<u64>,
        budget: &mut usize,
    ) -> bool {
        let mut calls = [0; HELPER_SCAN_INSTRUCTIONS];
        let mut call_count = 0;
        let mut site = start;
        // Code before this address runs only when a short forward branch over
        // it is not taken. Both ways meet there, so the path goes on, but
        // nothing in between can prove it.
        let mut skipped_until = start;
        for index in 0..HELPER_SCAN_INSTRUCTIONS {
            if *budget == 0 || !executable_address(self.ranges, site) {
                break;
            }
            if index != 0 && (self.known_entries.contains(&site) || self.candidates.contains(&site))
            {
                break;
            }
            *budget -= 1;
            let Some(instruction) = (self.read)(site) else {
                break;
            };
            let opcode = instruction & 0xfc00_0000;
            if site < skipped_until {
                if opcode != 0x9400_0000 && !is_straight_line_instruction(instruction) {
                    break;
                }
            } else if let Some(target) = conditional_branch_target(instruction, site)
                && target > site
                && target - site <= SKIP_LIMIT_BYTES
            {
                skipped_until = target;
            } else if matches!(opcode, 0x1400_0000 | 0x9400_0000) {
                let Some(target) = direct_branch_target(instruction, site) else {
                    break;
                };
                if self.proven.contains(&target) {
                    return true;
                }
                calls[call_count] = target;
                call_count += 1;
                if opcode == 0x1400_0000 {
                    break;
                }
            } else if !is_straight_line_instruction(instruction) {
                // A conditional or indirect transfer, a return, a trap, and uncovered
                // instruction classes make any later part of this path unsuitable as proof.
                break;
            }
            let Some(next) = site.checked_add(AARCH64_INSTRUCTION_BYTES) else {
                break;
            };
            site = next;
        }
        // The most useful call in a compiler-generated wrapper is usually at its end.
        // Proving any earlier unconditional call also suffices, even if later flow is unknown.
        calls[..call_count]
            .iter()
            .rev()
            .any(|&callee| self.proves(callee, active, budget))
    }
}

#[cfg(test)]
mod tests {
    use super::{infer_noreturn, is_tail_transfer};
    use std::collections::{BTreeMap, BTreeSet};

    #[test]
    fn marks_only_direct_branches_to_known_external_entries() {
        let extent = 0x1000..0x1100;
        let known_entries = BTreeSet::from([0xff0, 0x1080, 0x1100]);

        assert!(is_tail_transfer(
            0x1400_0040,
            0x1000,
            &extent,
            &known_entries
        ));
        assert!(is_tail_transfer(
            0x17ff_fffc,
            0x1000,
            &extent,
            &known_entries
        ));
        assert!(!is_tail_transfer(
            0x1400_0020,
            0x1000,
            &extent,
            &known_entries
        ));
        assert!(!is_tail_transfer(
            0x1400_0041,
            0x1000,
            &extent,
            &known_entries
        ));
        assert!(!is_tail_transfer(
            0x9400_0040,
            0x1000,
            &extent,
            &known_entries
        ));
        assert!(!is_tail_transfer(
            0x5400_0800,
            0x1000,
            &extent,
            &known_entries
        ));
    }

    #[test]
    fn does_not_wrap_the_destination_address() {
        assert!(!is_tail_transfer(
            0x17ff_fffc,
            0,
            &(0..4),
            &BTreeSet::from([u64::MAX - 15]),
        ));
    }

    #[test]
    fn proves_wrappers_bottom_up_without_following_returns_or_conditional_flow() {
        fn bl(from: u64, to: u64) -> u32 {
            0x9400_0000 | (((to as i64 - from as i64) / 4) as u32 & 0x03ff_ffff)
        }
        let words = BTreeMap::from([
            (0x1000, 0xf81f_0ffe), // str x30, [sp, #-16]!
            (0x1004, bl(0x1004, 0x1040)),
            (0x1040, bl(0x1040, 0x1080)),
            (0x1080, bl(0x1080, 0x10c0)),
            (0x1100, 0xd65f_03c0), // ret
            (0x1104, bl(0x1104, 0x10c0)),
            (0x1140, 0xb400_0000), // cbz x0, .
            (0x1144, bl(0x1144, 0x10c0)),
            (0x1180, bl(0x1180, 0x1180)),
            (0x11c0, bl(0x11c0, 0x1000)),
            (0x11c4, bl(0x11c4, 0x1100)),
            (0x11c8, bl(0x11c8, 0x1140)),
            (0x11cc, bl(0x11cc, 0x1180)),
        ]);
        let proven = infer_noreturn(
            |address| words.get(&address).copied(),
            [(0x11c0, 4), (0x11c4, 4), (0x11c8, 4), (0x11cc, 4)],
            &BTreeSet::from([0x1000, 0x1100, 0x1140, 0x1180]),
            &BTreeSet::from([0x10c0]),
            &std::iter::once(0x1000..0x1200).collect::<Vec<_>>(),
        );
        assert_eq!(proven, BTreeSet::from([0x1000, 0x1040, 0x1080, 0x10c0]));
    }

    /// Unity 6000.5's raiser runs a hook only when one is set, then throws.
    #[test]
    fn proves_through_a_short_forward_skip() {
        fn bl(from: u64, to: u64) -> u32 {
            0x9400_0000 | (((to as i64 - from as i64) / 4) as u32 & 0x03ff_ffff)
        }
        let words = BTreeMap::from([
            // Throws on both ways past the branch.
            (0x1000, 0x3600_0040), // tbz w0, #0, 0x1008
            (0x1004, bl(0x1004, 0x1100)),
            (0x1008, bl(0x1008, 0x10c0)),
            // Throws only when the branch is not taken.
            (0x1040, 0xb400_0040), // cbz x0, 0x1048
            (0x1044, bl(0x1044, 0x10c0)),
            (0x1048, 0xd65f_03c0), // ret
            // Returns in the skipped code.
            (0x1080, 0x5400_0040), // b.eq 0x1088
            (0x1084, 0xd65f_03c0), // ret
            (0x1088, bl(0x1088, 0x10c0)),
            (0x1100, 0xd65f_03c0), // ret
            (0x11c0, bl(0x11c0, 0x1000)),
            (0x11c4, bl(0x11c4, 0x1040)),
            (0x11c8, bl(0x11c8, 0x1080)),
        ]);
        let proven = infer_noreturn(
            |address| words.get(&address).copied(),
            [(0x11c0, 4), (0x11c4, 4), (0x11c8, 4)],
            &BTreeSet::from([0x1000, 0x1040, 0x1080, 0x1100]),
            &BTreeSet::from([0x10c0]),
            &std::iter::once(0x1000..0x1200).collect::<Vec<_>>(),
        );
        assert_eq!(proven, BTreeSet::from([0x1000, 0x10c0]));
    }
}
