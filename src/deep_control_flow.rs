use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

use ghidra_decompiler::address::Address;
use ghidra_decompiler::architecture::Architecture;
use serde::Serialize;

use crate::deep_flow::{
    direct_branch_target, is_epilogue_tail_branch, is_tail_indirect_branch_instruction,
    unnamed_tail_transfer,
};
use crate::deep_il2cpp_dispatch::ResolvedCall;

const WORD_BYTES: u64 = 4;
const MAX_UNREACHED_CALLS: usize = 32;
const MAX_INSTRUCTIONS: usize = 32_768;
const MAX_BLOCKS: usize = 768;
const MAX_CALLS: usize = 1024;

pub(crate) struct CallTarget<'a> {
    pub(crate) name: Option<Cow<'a, str>>,
    pub(crate) file_offset: Option<u64>,
}

pub(crate) struct AnalysisContext<'a> {
    pub(crate) targets: &'a BTreeMap<u64, CallTarget<'a>>,
    pub(crate) known_entries: &'a BTreeSet<u64>,
    pub(crate) executable_ranges: &'a [Range<u64>],
    pub(crate) noreturn: &'a BTreeSet<u64>,
    /// The section that holds the managed methods' code (`il2cpp`), when
    /// the library has one: code outside it is the runtime's.
    pub(crate) managed_code: Option<Range<u64>>,
}

#[derive(Debug, Serialize)]
pub(crate) struct ControlFlow {
    entry: String,
    blocks: Vec<Block>,
    calls: Vec<Call>,
    incomplete: bool,
    #[serde(skip_serializing_if = "BTreeSet::is_empty")]
    limitations: BTreeSet<Limitation>,
    #[serde(skip)]
    reachable_indirect_calls: BTreeSet<u64>,
    /// Calls to known functions from bytes no path reaches: catch and finally
    /// handlers, which the pseudocode leaves out.
    #[serde(rename = "unreachedCalls", skip_serializing_if = "Vec::is_empty")]
    unreached_calls: Vec<UnreachedCall>,
    /// Transfers out of those bytes that may reach managed code and that
    /// `unreached_calls` does not name: a `bl` or a `b` out of the method
    /// to a function no table names, unless it is outside the managed
    /// code's section (the runtime's), `blr`, `br`, or a call past the
    /// limit on `unreached_calls`.
    #[serde(rename = "unreachedOtherCalls", skip_serializing_if = "is_zero")]
    unreached_other_calls: usize,
    /// The landing pads inside the method that its `.gcc_except_table`
    /// entry lists.
    #[serde(rename = "landingPads", skip_serializing_if = "is_zero")]
    landing_pads: usize,
}

fn is_zero(value: &usize) -> bool {
    *value == 0
}

#[derive(Debug, Serialize)]
struct UnreachedCall {
    address: String,
    target: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    name: Option<String>,
}

impl ControlFlow {
    pub(crate) fn is_reachable_indirect_call(&self, address: u64) -> bool {
        self.reachable_indirect_calls.contains(&address)
    }

    /// Records how many landing pads the method's exception table lists.
    pub(crate) fn set_landing_pads(&mut self, landing_pads: usize) {
        self.landing_pads = landing_pads;
    }
}

#[derive(Debug, Serialize)]
struct Block {
    start: String,
    end: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    detail: Option<String>,
    edges: Vec<Edge>,
}

#[derive(Debug, Serialize)]
struct Edge {
    kind: EdgeKind,
    #[serde(skip_serializing_if = "Option::is_none")]
    target: Option<String>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
enum EdgeKind {
    Taken,
    Fallthrough,
    Jump,
    TailCall,
    Return,
    Indirect,
    Stop,
    Unresolved,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
struct Call {
    address: String,
    block: String,
    kind: CallKind,
    #[serde(skip_serializing_if = "Option::is_none")]
    target: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    name: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    target_offset: Option<String>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
enum CallKind {
    Direct,
    Indirect,
    TailDirect,
    TailIndirect,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize)]
#[serde(rename_all = "camelCase")]
enum Limitation {
    OutsideBounds,
    IndirectTarget,
    UnsupportedInstruction,
    AnalysisLimit,
    BoundsEnd,
    Unreadable,
}

#[derive(Clone, Copy)]
enum Instruction {
    Next,
    DirectCall(Option<u64>),
    IndirectCall,
    Jump(Option<u64>),
    Conditional { target: Option<u64>, word: u32 },
    DirectTail(u64),
    IndirectTail(u32),
    IndirectJump(u32),
    Return(&'static str),
    Stop(&'static str),
    Unsupported,
}

impl Instruction {
    fn call(self) -> Option<(CallKind, Option<u64>)> {
        match self {
            Self::DirectCall(target) => Some((CallKind::Direct, target)),
            Self::IndirectCall => Some((CallKind::Indirect, None)),
            Self::DirectTail(target) => Some((CallKind::TailDirect, Some(target))),
            Self::IndirectTail(_) => Some((CallKind::TailIndirect, None)),
            _ => None,
        }
    }
}

fn hex(address: u64) -> String {
    format!("{address:#x}")
}

pub(crate) fn analyze(
    architecture: &Architecture,
    entry: u64,
    length: u64,
    context: &AnalysisContext<'_>,
    resolved_calls: &[ResolvedCall],
) -> Option<ControlFlow> {
    if length == 0 || !length.is_multiple_of(WORD_BYTES) {
        return None;
    }
    let extent = entry..entry.checked_add(length)?;
    let mut graph = ControlFlow {
        entry: hex(entry),
        blocks: Vec::new(),
        calls: Vec::new(),
        incomplete: false,
        limitations: BTreeSet::new(),
        reachable_indirect_calls: BTreeSet::new(),
        unreached_calls: Vec::new(),
        unreached_other_calls: 0,
        landing_pads: 0,
    };
    let scan_length = length.min(MAX_INSTRUCTIONS as u64 * WORD_BYTES);
    let mut bytes = vec![0u8; scan_length as usize];
    let space = architecture.manager.get_default_code_space()?;
    let start = Address::new(space, entry);
    let loader = architecture.loader.as_deref()?;
    if loader.load_fill(&mut bytes, &start).is_err() {
        graph.limitations.insert(Limitation::Unreadable);
        graph.incomplete = true;
        return Some(graph);
    }
    let unnamed_tail = (scan_length == length)
        .then(|| {
            unnamed_tail_transfer(
                loader,
                &start,
                &extent,
                context.known_entries,
                context.executable_ranges,
            )
            .ok()
            .flatten()
        })
        .flatten()
        .map(|address| address.get_offset());
    let dispatch_sites: BTreeSet<_> = resolved_calls
        .iter()
        .filter_map(ResolvedCall::instruction_address)
        .collect();
    graph.walk(&bytes, &extent, context, unnamed_tail, &dispatch_sites);
    Some(graph)
}

impl ControlFlow {
    fn walk(
        &mut self,
        bytes: &[u8],
        extent: &Range<u64>,
        context: &AnalysisContext<'_>,
        unnamed_tail: Option<u64>,
        dispatch_sites: &BTreeSet<u64>,
    ) {
        let words: Vec<u32> = bytes
            .chunks_exact(4)
            .map(|chunk| u32::from_le_bytes(chunk.try_into().expect("word")))
            .collect();
        let mut visited = vec![None; words.len()];
        let mut leaders = vec![false; visited.len()];
        // Walk reachable instructions first. A backward edge may split an already visited range.
        let index_of = |address: u64| -> Option<usize> {
            let offset = address.checked_sub(extent.start)?;
            (offset.is_multiple_of(WORD_BYTES) && offset < bytes.len() as u64)
                .then_some((offset / WORD_BYTES) as usize)
        };
        let pc_at = |index: usize| extent.start + index as u64 * WORD_BYTES;
        leaders[0] = true;
        let mut pending = vec![0];
        while let Some(index) = pending.pop() {
            if visited[index].is_some() {
                continue;
            }
            let pc = pc_at(index);
            let instruction = decode(
                &words,
                index,
                pc,
                extent,
                context,
                unnamed_tail,
                dispatch_sites,
            );
            visited[index] = Some(instruction);
            if matches!(
                instruction,
                Instruction::IndirectCall | Instruction::IndirectTail(_)
            ) {
                self.reachable_indirect_calls.insert(pc);
            }
            let jump = match instruction {
                Instruction::Jump(target) | Instruction::Conditional { target, .. } => target,
                _ => None,
            };
            if let Some(target) = jump.and_then(index_of) {
                leaders[target] = true;
                if visited[target].is_none() {
                    pending.push(target);
                }
            }
            let proceeds = matches!(instruction, Instruction::Next | Instruction::IndirectCall);
            let conditional = matches!(instruction, Instruction::Conditional { word, .. }
                if !unconditional_flags(word));
            let returning_call = matches!(instruction, Instruction::DirectCall(target)
                if !is_noreturn(target, context));
            if (proceeds || conditional || returning_call) && index + 1 < visited.len() {
                leaders[index + 1] |= conditional;
                if visited[index + 1].is_none() {
                    pending.push(index + 1);
                }
            }
        }

        let mut block = None;
        for (index, current) in visited.iter().copied().enumerate() {
            let Some(instruction) = current else {
                continue;
            };
            let pc = pc_at(index);
            let active = block.get_or_insert(pc);
            if let Some((kind, target)) = instruction.call() {
                if self.calls.len() == MAX_CALLS {
                    self.limitations.insert(Limitation::AnalysisLimit);
                } else {
                    let match_target = target.and_then(|value| context.targets.get(&value));
                    self.calls.push(Call {
                        address: hex(pc),
                        block: hex(*active),
                        kind,
                        target: target.map(hex),
                        name: match_target
                            .and_then(|result| result.name.as_deref())
                            .map(str::to_owned),
                        target_offset: match_target.and_then(|result| result.file_offset).map(hex),
                    });
                }
            }
            let next = pc + WORD_BYTES;
            let stop = match instruction {
                Instruction::Next | Instruction::IndirectCall => false,
                Instruction::DirectCall(target) => is_noreturn(target, context),
                _ => true,
            };
            if stop || index + 1 >= visited.len() || leaders[index + 1] {
                let start = block.take().expect("active block");
                let (detail, edges) = self.block_exit(instruction, stop, next, extent, &index_of);
                self.blocks.push(Block {
                    start: hex(start),
                    end: hex(pc),
                    detail,
                    edges,
                });
                if self.blocks.len() == MAX_BLOCKS
                    && visited[index + 1..].iter().any(Option::is_some)
                {
                    self.limitations.insert(Limitation::AnalysisLimit);
                    break;
                }
            }
        }
        self.incomplete = !self.limitations.is_empty();
        // With every edge resolved, what is left over is not reachable code. A word there
        // only counts when it is a call to a function the method table or the PLT names.
        if !self.incomplete {
            for (index, word) in words.iter().copied().enumerate() {
                if visited[index].is_some() {
                    continue;
                }
                let pc = pc_at(index);
                // Code a table names is a call worth naming; other code
                // outside the managed code's section is the runtime's.
                let runtime = |target: u64| {
                    !context.targets.contains_key(&target)
                        && context
                            .managed_code
                            .as_ref()
                            .is_some_and(|managed| !managed.contains(&target))
                };
                if word & 0xffff_fc1f == 0xd63f_0000 || word & 0xffff_fc1f == 0xd61f_0000 {
                    // `blr`, `br`
                    self.unreached_other_calls += 1;
                    continue;
                }
                if word & 0xfc00_0000 == 0x1400_0000 {
                    // `b` out of the method
                    match direct_branch_target(word, pc) {
                        Some(target) if extent.contains(&target) || runtime(target) => {}
                        _ => self.unreached_other_calls += 1,
                    }
                    continue;
                }
                if word & 0xfc00_0000 != 0x9400_0000 {
                    continue;
                }
                let target = direct_branch_target(word, pc);
                match target.and_then(|target| Some((target, context.targets.get(&target)?))) {
                    Some((target, known)) if self.unreached_calls.len() < MAX_UNREACHED_CALLS => {
                        self.unreached_calls.push(UnreachedCall {
                            address: hex(pc),
                            target: hex(target),
                            name: known.name.as_deref().map(str::to_owned),
                        });
                    }
                    None if target.is_some_and(runtime) => {}
                    _ => self.unreached_other_calls += 1,
                }
            }
        }
    }

    fn block_exit(
        &mut self,
        instruction: Instruction,
        stops: bool,
        next: u64,
        extent: &Range<u64>,
        index_of: &impl Fn(u64) -> Option<usize>,
    ) -> (Option<String>, Vec<Edge>) {
        let edge = |kind, target: Option<u64>| Edge {
            kind,
            target: target.map(hex),
        };
        let mut follow = |kind, target: Option<u64>| match target {
            Some(value) if index_of(value).is_some() => edge(kind, target),
            Some(value) if extent.contains(&value) => {
                self.limitations.insert(Limitation::AnalysisLimit);
                edge(EdgeKind::Unresolved, target)
            }
            _ => {
                self.limitations.insert(if kind == EdgeKind::Fallthrough {
                    Limitation::BoundsEnd
                } else {
                    Limitation::OutsideBounds
                });
                edge(EdgeKind::Unresolved, target)
            }
        };
        match instruction {
            Instruction::Next | Instruction::IndirectCall => {
                (None, vec![follow(EdgeKind::Fallthrough, Some(next))])
            }
            Instruction::DirectCall(target) if stops => (
                Some("bl (noreturn)".into()),
                vec![edge(EdgeKind::Stop, target)],
            ),
            Instruction::DirectCall(_) => (None, vec![follow(EdgeKind::Fallthrough, Some(next))]),
            Instruction::Jump(target) => (Some("b".into()), vec![follow(EdgeKind::Jump, target)]),
            Instruction::Conditional { target, word } => {
                let detail = branch_detail(word);
                if unconditional_flags(word) {
                    return (Some(detail), vec![follow(EdgeKind::Jump, target)]);
                }
                (
                    Some(detail),
                    vec![
                        follow(EdgeKind::Taken, target),
                        follow(EdgeKind::Fallthrough, Some(next)),
                    ],
                )
            }
            Instruction::DirectTail(target) => (
                Some("b".into()),
                vec![edge(EdgeKind::TailCall, Some(target))],
            ),
            Instruction::IndirectTail(word) => (
                Some(indirect_detail(word)),
                vec![edge(EdgeKind::TailCall, None)],
            ),
            Instruction::IndirectJump(word) => {
                self.limitations.insert(Limitation::IndirectTarget);
                (
                    Some(indirect_detail(word)),
                    vec![edge(EdgeKind::Indirect, None)],
                )
            }
            Instruction::Return(mnemonic) => {
                (Some(mnemonic.into()), vec![edge(EdgeKind::Return, None)])
            }
            Instruction::Stop(mnemonic) => {
                (Some(mnemonic.into()), vec![edge(EdgeKind::Stop, None)])
            }
            Instruction::Unsupported => {
                self.limitations.insert(Limitation::UnsupportedInstruction);
                (None, vec![edge(EdgeKind::Unresolved, None)])
            }
        }
    }
}

fn is_noreturn(target: Option<u64>, context: &AnalysisContext<'_>) -> bool {
    target.is_some_and(|target| context.noreturn.contains(&target))
}

fn unconditional_flags(word: u32) -> bool {
    word & 0xff00_0000 == 0x5400_0000 && word & 0xf >= 0xe
}

fn decode(
    words: &[u32],
    index: usize,
    pc: u64,
    extent: &Range<u64>,
    context: &AnalysisContext<'_>,
    unnamed_tail: Option<u64>,
    dispatch_sites: &BTreeSet<u64>,
) -> Instruction {
    let word = words[index];
    match word & 0xfc00_0000 {
        0x9400_0000 => return Instruction::DirectCall(direct_branch_target(word, pc)),
        0x1400_0000 => {
            let target = direct_branch_target(word, pc);
            if let Some(target) = target
                && !extent.contains(&target)
                && (context.known_entries.contains(&target)
                    || context.noreturn.contains(&target)
                    || unnamed_tail == Some(pc))
            {
                return Instruction::DirectTail(target);
            }
            return Instruction::Jump(target);
        }
        _ => {}
    }
    if let Some(bits) = match word & 0x7e00_0000 {
        0x3400_0000 => Some(19),                            // CBZ and CBNZ
        0x3600_0000 => Some(14),                            // TBZ and TBNZ
        _ if word & 0xff00_0000 == 0x5400_0000 => Some(19), // B.cond and BC.cond
        _ => None,
    } {
        let shift = 64 - bits;
        let displacement = (i64::from(word >> 5) << shift >> shift) * 4;
        return Instruction::Conditional {
            target: pc.checked_add_signed(displacement),
            word,
        };
    }

    let masked_register = word & 0xffff_fc1f;
    let masked_register_pair = word & 0xffff_fc00;
    if matches!(masked_register, 0xd63f_0000 | 0xd63f_081f | 0xd63f_0c1f)
        || matches!(masked_register_pair, 0xd73f_0800 | 0xd73f_0c00)
    {
        return Instruction::IndirectCall;
    }
    if matches!(masked_register, 0xd61f_0000 | 0xd61f_081f | 0xd61f_0c1f)
        || matches!(masked_register_pair, 0xd71f_0800 | 0xd71f_0c00)
    {
        return if dispatch_sites.contains(&pc)
            || (is_tail_indirect_branch_instruction(word) && is_epilogue_tail_branch(words, index))
        {
            Instruction::IndirectTail(word)
        } else {
            Instruction::IndirectJump(word)
        };
    }
    if masked_register == 0xd65f_0000 {
        return Instruction::Return("ret");
    }
    match word {
        0xd65f_0bff => return Instruction::Return("retaa"),
        0xd65f_0fff => return Instruction::Return("retab"),
        0xd69f_03e0 | 0xd69f_0bff | 0xd69f_0fff | 0xd6bf_03e0 => {
            return Instruction::IndirectJump(word);
        }
        _ => {}
    }
    match word & 0xffe0_001f {
        0xd420_0000 => return Instruction::Stop("brk"),
        0xd440_0000 => return Instruction::Stop("hlt"),
        0xd400_0001..=0xd400_0003 => return Instruction::IndirectCall,
        _ => {}
    }
    if word & 0xffff_0000 == 0 {
        return Instruction::Stop("udf");
    }
    if matches!((word >> 25) & 0xf, 0xa | 0xb) && word & 0xff00_0000 != 0xd500_0000 {
        return Instruction::Unsupported;
    }
    Instruction::Next
}

fn branch_detail(word: u32) -> String {
    let register = word & 31;
    let nonzero = (word >> 24) & 1 != 0;
    match word & 0x7e00_0000 {
        0x3400_0000 => {
            let name = if nonzero { "cbnz" } else { "cbz" };
            let register_type = if word >> 31 == 1 { 'x' } else { 'w' };
            format!("{name} {register_type}{register}")
        }
        0x3600_0000 => {
            let bit = (word >> 31 << 5) | ((word >> 19) & 31);
            let name = if nonzero { "tbnz" } else { "tbz" };
            let register_type = if bit >= 32 { 'x' } else { 'w' };
            format!("{name} {register_type}{register}, #{bit}")
        }
        _ => {
            const FLAGS: [&str; 16] = [
                "eq", "ne", "hs", "lo", "mi", "pl", "vs", "vc", "hi", "ls", "ge", "lt", "gt", "le",
                "al", "nv",
            ];
            let branch = if word & 0x10 == 0 { "b" } else { "bc" };
            format!("{branch}.{}", FLAGS[(word & 15) as usize])
        }
    }
}

fn indirect_detail(word: u32) -> String {
    match word {
        0xd69f_03e0 => "eret".into(),
        0xd69f_0bff => "eretaa".into(),
        0xd69f_0fff => "eretab".into(),
        0xd6bf_03e0 => "drps".into(),
        _ => {
            let register = (word >> 5) & 31;
            let mnemonic = match word & 0xffff_fc1f {
                0xd61f_0000 => "br",
                0xd61f_081f => "braaz",
                0xd61f_0c1f => "brabz",
                _ => {
                    return format!(
                        "{} x{register}, x{}",
                        if word & 0x400 == 0 { "braa" } else { "brab" },
                        word & 31,
                    );
                }
            };
            format!("{mnemonic} x{register}")
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn walk(
        words: &[u32],
        context: &AnalysisContext<'_>,
        dispatch_sites: &BTreeSet<u64>,
    ) -> ControlFlow {
        let entry = 0x1000;
        let bytes: Vec<_> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
        let extent = entry..entry + bytes.len() as u64;
        let mut graph = ControlFlow {
            entry: hex(entry),
            blocks: Vec::new(),
            calls: Vec::new(),
            incomplete: false,
            limitations: BTreeSet::new(),
            reachable_indirect_calls: BTreeSet::new(),
            unreached_calls: Vec::new(),
            unreached_other_calls: 0,
            landing_pads: 0,
        };
        graph.walk(&bytes, &extent, context, None, dispatch_sites);
        graph
    }

    #[test]
    fn splits_loop_targets_and_does_not_follow_unreachable_calls() {
        let words = [
            0xb400_00a0, // cbz x0, 0x1014
            0xd503_201f, // nop
            0x9400_000e, // bl 0x1040
            0xd63f_0120, // blr x9
            0x3607_ffc0, // tbz w0, #0, 0x1008
            0xd61f_0100, // br x8
            0x9400_0016, // unreachable bl 0x1070
        ];
        let targets = BTreeMap::from([(
            0x1040,
            CallTarget {
                name: Some("Worker".into()),
                file_offset: Some(0x40),
            },
        )]);
        let entries = BTreeSet::from([0x1040]);
        let mut context = AnalysisContext {
            targets: &targets,
            known_entries: &entries,
            executable_ranges: &[],
            noreturn: &BTreeSet::new(),
            managed_code: None,
        };

        let graph = walk(&words, &context, &BTreeSet::new());
        let blocks: Vec<_> = graph
            .blocks
            .iter()
            .map(|block| (block.start.as_str(), block.end.as_str()))
            .collect();
        assert_eq!(
            blocks,
            [
                ("0x1000", "0x1000"),
                ("0x1004", "0x1004"),
                ("0x1008", "0x1010"),
                ("0x1014", "0x1014")
            ]
        );
        assert_eq!(graph.blocks[0].detail.as_deref(), Some("cbz x0"));
        assert_eq!(graph.blocks[0].edges[0].kind, EdgeKind::Taken);
        assert_eq!(graph.blocks[0].edges[0].target.as_deref(), Some("0x1014"));
        assert_eq!(graph.blocks[0].edges[1].kind, EdgeKind::Fallthrough);
        assert_eq!(graph.blocks[2].edges[0].target.as_deref(), Some("0x1008"));
        assert_eq!(graph.blocks[3].edges[0].kind, EdgeKind::Indirect);
        assert_eq!(
            graph.limitations,
            BTreeSet::from([Limitation::IndirectTarget])
        );
        assert_eq!(graph.calls.len(), 2);
        assert_eq!(graph.calls[0].name.as_deref(), Some("Worker"));
        assert_eq!(graph.calls[0].target_offset.as_deref(), Some("0x40"));
        assert_eq!(graph.calls[1].kind, CallKind::Indirect);

        let graph = walk(&words, &context, &BTreeSet::from([0x1014]));
        assert!(!graph.incomplete);
        assert_eq!(graph.calls[2].kind, CallKind::TailIndirect);
        assert_eq!(graph.blocks[3].edges[0].kind, EdgeKind::TailCall);

        context.noreturn = &entries;
        let graph = walk(&words, &context, &BTreeSet::new());
        assert_eq!(graph.calls.len(), 1);
        assert_eq!(graph.blocks[1].end, "0x1008");
        assert_eq!(graph.blocks[1].edges[0].kind, EdgeKind::Stop);
    }

    #[test]
    fn returning_call_keeps_fallthrough_at_a_block_boundary() {
        let targets = BTreeMap::new();
        let entries = BTreeSet::new();
        let context = AnalysisContext {
            targets: &targets,
            known_entries: &entries,
            executable_ranges: &[],
            noreturn: &entries,
            managed_code: None,
        };
        let graph = walk(&[0x3400_0040, 0x9400_000f, 0xd65f_03c0], &context, &entries);
        assert!(!graph.incomplete);
        assert_eq!(graph.calls[0].target.as_deref(), Some("0x1040"));
        assert_eq!(graph.blocks[1].edges[0].kind, EdgeKind::Fallthrough);
        assert_eq!(graph.blocks[1].edges[0].target.as_deref(), Some("0x1008"));
        assert_eq!(graph.blocks[2].edges[0].kind, EdgeKind::Return);
        let graph = walk(&[0x1400_0010], &context, &entries);
        assert_eq!(graph.blocks[0].edges[0].kind, EdgeKind::Unresolved);
        assert_eq!(
            graph.limitations,
            BTreeSet::from([Limitation::OutsideBounds])
        );
    }

    #[test]
    fn calls_in_bytes_no_path_reaches_are_listed_apart() {
        let handler = 0x2000;
        let targets = BTreeMap::from([(
            handler,
            CallTarget {
                name: Some("__cxa_begin_catch@plt".into()),
                file_offset: None,
            },
        )]);
        let entries = BTreeSet::from([handler]);
        let context = AnalysisContext {
            targets: &targets,
            known_entries: &entries,
            executable_ranges: &[],
            noreturn: &BTreeSet::new(),
            managed_code: None,
        };
        // ret ; bl 0x2000 (a landing pad) ; bl 0x3000 (not a known function) ; ret
        let graph = walk(
            &[0xd65f_03c0, 0x9400_03ff, 0x9400_07fe, 0xd65f_03c0],
            &context,
            &BTreeSet::new(),
        );
        assert!(!graph.incomplete);
        assert!(graph.calls.is_empty());
        assert_eq!(graph.unreached_other_calls, 1);
        assert_eq!(graph.unreached_calls.len(), 1);
        // The same call into code outside the managed code's section is
        // the runtime's; `blr x8` may reach anything.
        let runtime = AnalysisContext {
            managed_code: Some(0x1000..0x2000),
            ..context
        };
        let graph = walk(
            &[0xd65f_03c0, 0x9400_03ff, 0x9400_07fe, 0xd65f_03c0],
            &runtime,
            &BTreeSet::new(),
        );
        assert_eq!(graph.unreached_other_calls, 0);
        let graph = walk(
            &[0xd65f_03c0, 0x9400_03ff, 0xd63f_0100, 0xd65f_03c0],
            &runtime,
            &BTreeSet::new(),
        );
        assert_eq!(graph.unreached_other_calls, 1);
        assert_eq!(graph.unreached_calls[0].address, "0x1004");
        assert_eq!(
            graph.unreached_calls[0].name.as_deref(),
            Some("__cxa_begin_catch@plt")
        );
    }

    #[test]
    fn recognizes_epilogue_indirect_tail_calls_as_tail_indirect() {
        let targets = BTreeMap::new();
        let entries = BTreeSet::new();
        let context = AnalysisContext {
            targets: &targets,
            known_entries: &entries,
            executable_ranges: &[],
            noreturn: &entries,
            managed_code: None,
        };
        // ldr x30, [sp], #0x20 ; br x2
        let graph = walk(&[0xf842_07fe, 0xd61f_0040], &context, &entries);
        assert!(!graph.incomplete);
        assert_eq!(graph.calls.len(), 1);
        assert_eq!(graph.calls[0].kind, CallKind::TailIndirect);
        assert_eq!(graph.blocks[0].edges[0].kind, EdgeKind::TailCall);
        assert!(graph.is_reachable_indirect_call(0x1004));
    }
}
