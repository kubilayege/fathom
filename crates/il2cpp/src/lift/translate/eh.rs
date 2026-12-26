//! Exception handling (`try`/`catch`/`finally`) recovery from ELF `.eh_frame`
//! landing pads analysed alongside the normal CFG by Ghidra.
//!
//! Soundness invariant: whenever a method has non-empty `.eh_frame` call sites
//! (`!self.eh_sites.is_empty()`), [`Translator::plan_eh`] MUST either return a
//! validated [`EhPlan`] that lowers every handler to legal ECMA-335 CIL
//! exception clauses, or return `Err("exception handling not supported")`.
//! Silently dropping handlers is never permitted.

use super::handler_values::HandlerValue;
use super::*;
use crate::lift::ghidra::is_eh_cond_addr;
use std::collections::{BTreeMap, VecDeque};

macro_rules! eh_fail {
    ($tag:expr) => {
        if std::env::var_os("FATHOM_LIFT_DEBUG").is_some() {
            return Err(format!("exception handling not supported ({})", $tag));
        } else {
            return Err("exception handling not supported".into());
        }
    };
}

/// One `catch` arm guarding a `try` region.
pub(super) struct CatchArm {
    pub catch_ty: Ty,
    pub entry: i32,
    pub blocks: HashSet<i32>,
    pub wrapper_vns: HashSet<VarnodeId>,
    pub ex_local: Option<u16>,
}

/// One `finally` arm guarding a `try` region.
pub(super) struct FinallyArm {
    pub entry: i32,
    pub blocks: HashSet<i32>,
    pub exits: HashSet<i32>,
    pub continuation: i32,
    pub active_ex_highs: HashSet<u32>,
}

pub(super) enum HandlerKind {
    Catches(Vec<CatchArm>),
    Finally(FinallyArm),
}

pub(super) struct TryRegion {
    pub lp: i32,
    pub try_blocks: HashSet<i32>,
    pub handler: HandlerKind,
}

/// Identifies either the `try` body (`None`) or handler arm `Some(k)` of
/// `regions[region_idx]`.
pub(super) type RegionSlot = (usize, Option<usize>);

/// A validated plan for emitting a method with CIL exception handling clauses.
pub(super) struct EhPlan {
    /// Regions ordered innermost-first for ECMA-335 clause emission.
    pub regions: Vec<TryRegion>,
    /// Enclosing region stack (outermost first) for each emitted block.
    pub enclosing: HashMap<i32, Vec<RegionSlot>>,
    /// Normal-flow edges `(src, finally_entry) -> continuation` redirected to
    /// `leave continuation`.
    pub finally_redirects: HashMap<(i32, i32), i32>,
    /// `Cbranch` ops at the end of a `finally` handler replaced by `endfinally`.
    pub endfinally_ops: HashSet<OpId>,
    /// C++ EH bookkeeping ops (`__cxa_end_catch`, `__activeExceptions` pushes,
    /// `active_ex` zero initialisers) dropped from CIL.
    pub dropped_ops: HashSet<OpId>,
    /// `active_ex` SSA high variables excluded from stack-liveness and emission.
    pub active_ex_highs: HashSet<u32>,
    /// `Load(wrapper)` output varnode -> `(region_idx, catch_arm_idx)`.
    pub catch_ex_loads: HashMap<VarnodeId, (usize, usize)>,
    /// `finally_entry` -> `(phi_out, load_ptr)` values reloaded from memory at
    /// `finally` entry because clang hoisted the load out of the normal path
    /// and placed a reload inside the unemitted landing pad.
    pub finally_reloads: HashMap<i32, Vec<(VarnodeId, VarnodeId)>>,
    /// Merges of what a register held at each call that throws to a `catch`.
    pub handler_values: Vec<HandlerValue>,
    /// `Call` ops inside a `catch` handler that rethrow the active exception.
    pub rethrow_calls: HashSet<OpId>,
    /// Synthetic 0-op blocks that emit a single CIL `rethrow` (cloned from a
    /// shared `Raise` tail across multiple clang-duplicated `finally` handlers).
    pub synth_rethrows: HashSet<i32>,
    /// Tree-ordered block emission sequence ensuring every region is contiguous.
    pub order: Vec<i32>,
    /// Region boundaries placed immediately before `order[pos]`.
    pub boundary_before: HashMap<usize, Vec<RegionSlot>>,
    /// Region boundaries placed immediately after `order[pos]`.
    pub boundary_after: HashMap<usize, Vec<RegionSlot>>,
    /// Shared exit trampoline `(label, ret_local)` used for `Return` inside
    /// `try` or `catch` (allocated lazily during emission).
    pub ret_trampoline: Option<(usize, Option<u16>)>,
    /// Synthetic 0-op dispatcher blocks giving a multi-entry `try` region a
    /// single entry (its first instruction): `dispatcher -> (entries in
    /// switch order, int local selecting the entry)`. The local is allocated
    /// before emission.
    pub entry_dispatch: HashMap<i32, (Vec<i32>, Option<u16>)>,
    /// Entry block of a dispatched region -> `(dispatcher, switch index)`.
    /// A jump into the entry from outside the region sets the local and
    /// branches (or `leave`s) to the dispatcher instead.
    pub entry_of: HashMap<i32, (i32, usize)>,
    /// Dispatcher of a `try` inside a dispatched one -> the dispatcher whose
    /// local it reads.
    pub dispatch_after: HashMap<i32, i32>,
    /// First blocks of `try` regions that start with code no handler's
    /// call-site range covers: the index of the op the `try` starts at.
    pub split_entries: HashMap<i32, usize>,
}

impl EhPlan {
    /// Whether an edge from `src` to `dst` exits at least one enclosing `try`
    /// or `catch` region (and therefore must use CIL `leave`).
    pub(super) fn exits_region(&self, src: i32, dst: i32) -> bool {
        let Some(src_stack) = self.enclosing.get(&src) else {
            return false;
        };
        if src_stack.is_empty() {
            return false;
        }
        let dst_stack = self.enclosing.get(&dst).map(Vec::as_slice).unwrap_or(&[]);
        !dst_stack.starts_with(src_stack)
    }

    /// Whether `block` is inside any `try` or `handler` region.
    pub(super) fn in_region(&self, block: i32) -> bool {
        self.enclosing
            .get(&block)
            .is_some_and(|stack| !stack.is_empty())
    }
}

impl<'x, 'e, 'a, 'r> Translator<'x, 'e, 'a, 'r> {
    /// Recognises a synthetic `ram[EH_COND_ADDR]` condition injected by
    /// `ghidra.rs`, including when Ghidra tail-merges identical post-call EH
    /// branches and joins their `ram[EH_COND_ADDR]` varnodes with a
    /// `Multiequal`. Returns the blocks defining the `ram[EH_COND_ADDR]` leaves
    /// so every throwing call site feeding a merged EH branch is seeded into
    /// its `try` region.
    pub(super) fn eh_cond_sources(&self, root: VarnodeId) -> Option<Vec<i32>> {
        let mut sources = Vec::new();
        let mut visited = HashSet::default();
        let mut found_leaf = false;
        let mut work = vec![(root, 0usize)];
        while let Some((v, depth)) = work.pop() {
            if depth > 12 {
                return None;
            }
            if !visited.insert(v) {
                continue;
            }
            if self.space(v) == "ram" && is_eh_cond_addr(self.f.vn(v).get_offset()) {
                if let Some(d) = self.def(v) {
                    match d.code() {
                        OpCode::Multiequal if d.num_input() > 0 => {
                            for i in 0..d.num_input() {
                                work.push((d.get_in(i), depth + 1));
                            }
                            continue;
                        }
                        OpCode::Copy | OpCode::Cast => {
                            work.push((d.get_in(0), depth + 1));
                            continue;
                        }
                        _ => {
                            if let Some(p) = d.get_parent() {
                                sources.push(self.block_index(p));
                            }
                        }
                    }
                }
                found_leaf = true;
                continue;
            }
            let op = self.def(v)?;
            match op.code() {
                OpCode::Copy | OpCode::Cast | OpCode::BoolNegate => {
                    work.push((op.get_in(0), depth + 1));
                }
                OpCode::IntAnd => {
                    if self.constant(op.get_in(1)) == Some(1) {
                        work.push((op.get_in(0), depth + 1));
                    } else if self.constant(op.get_in(0)) == Some(1) {
                        work.push((op.get_in(1), depth + 1));
                    } else {
                        return None;
                    }
                }
                OpCode::IntEqual | OpCode::IntNotequal => {
                    if self.constant(op.get_in(1)) == Some(0) {
                        work.push((op.get_in(0), depth + 1));
                    } else if self.constant(op.get_in(0)) == Some(0) {
                        work.push((op.get_in(1), depth + 1));
                    } else {
                        return None;
                    }
                }
                OpCode::Multiequal if op.num_input() > 0 => {
                    for i in 0..op.num_input() {
                        work.push((op.get_in(i), depth + 1));
                    }
                }
                OpCode::Load if self.constant(op.get_in(1)).is_some_and(is_eh_cond_addr) => {
                    found_leaf = true;
                    if let Some(p) = op.get_parent() {
                        sources.push(self.block_index(p));
                    }
                }
                _ => return None,
            }
        }
        found_leaf.then_some(sources)
    }

    /// Whether `start` (through at most 4 pure jump trampolines) is a C++
    /// `noexcept` terminate-only landing pad (`__clang_call_terminate`,
    /// `std::terminate`, or `abort`) with no normal exit.
    fn is_terminate_pad(
        &self,
        mut b: i32,
        by_block: &BTreeMap<i32, Vec<OpId>>,
        by_index: &HashMap<i32, BlockId>,
    ) -> bool {
        let empty = Vec::new();
        let mut seen = Vec::new();
        for _ in 0..5 {
            if seen.contains(&b) {
                return false;
            }
            seen.push(b);
            let Some(&bid) = by_index.get(&b) else {
                return false;
            };
            let fb = self.f.block(bid);
            let ops = by_block.get(&b).unwrap_or(&empty);
            let mut has_term = false;
            let mut has_other_effect = false;
            for &o in ops {
                let op = self.op(o);
                match op.code() {
                    OpCode::Call => {
                        if matches!(
                            self.rt.helper(self.target(op)),
                            Some(Helper::Terminate | Helper::Abort)
                        ) {
                            has_term = true;
                        } else {
                            has_other_effect = true;
                        }
                    }
                    OpCode::Callind | OpCode::Store => {
                        has_other_effect = true;
                    }
                    _ => {}
                }
            }
            if has_term && !has_other_effect && fb.size_out() == 0 {
                return true;
            }
            let pure_jump = !has_other_effect
                && ops.iter().all(|&o| {
                    matches!(
                        self.op(o).code(),
                        OpCode::Branch
                            | OpCode::Copy
                            | OpCode::Cast
                            | OpCode::Subpiece
                            | OpCode::Piece
                            | OpCode::Multiequal
                            | OpCode::Indirect
                    )
                });
            if !pure_jump || fb.size_out() != 1 {
                return false;
            }
            b = self.block_index(fb.get_out(0));
        }
        false
    }

    /// Follows at most 8 pure jump or `__cxa_end_catch` cleanup trampoline
    /// blocks from `start` to find a landing pad block calling
    /// `__cxa_begin_catch`.
    fn find_cxa_begin_catch_block(
        &self,
        mut b: i32,
        by_block: &BTreeMap<i32, Vec<OpId>>,
        by_index: &HashMap<i32, BlockId>,
    ) -> Option<(i32, OpId)> {
        let empty = Vec::new();
        let mut seen = Vec::new();
        for _ in 0..8 {
            if seen.contains(&b) {
                return None;
            }
            seen.push(b);
            let ops = by_block.get(&b).unwrap_or(&empty);
            for &o in ops {
                let op = self.op(o);
                if op.code() == OpCode::Call
                    && self.rt.helper(self.target(op)) == Some(Helper::CxaBeginCatch)
                {
                    return Some((b, o));
                }
            }
            let fb = self.f.block(*by_index.get(&b)?);
            let next_b = if fb.size_out() == 1 {
                let pure_or_end_catch = ops.iter().all(|&o| {
                    let op = self.op(o);
                    matches!(
                        op.code(),
                        OpCode::Branch
                            | OpCode::Copy
                            | OpCode::Cast
                            | OpCode::Subpiece
                            | OpCode::Piece
                            | OpCode::Multiequal
                            | OpCode::Indirect
                    ) || (op.code() == OpCode::Call
                        && self.rt.helper(self.target(op)) == Some(Helper::CxaEndCatch))
                });
                if !pure_or_end_catch {
                    return None;
                }
                self.block_index(fb.get_out(0))
            } else if fb.size_out() == 2
                && let Some(&last) = ops.last()
                && self.op(last).code() == OpCode::Cbranch
                && self.eh_cond_sources(self.op(last).get_in(1)).is_some()
            {
                let o0 = self.block_index(fb.get_out(0));
                let o1 = self.block_index(fb.get_out(1));
                let t0 = self.is_terminate_pad(o0, by_block, by_index);
                let t1 = self.is_terminate_pad(o1, by_block, by_index);
                let next = match (t0, t1) {
                    (true, false) => o1,
                    (false, true) => o0,
                    _ => return None,
                };
                let ok_ops = ops.iter().all(|&o| {
                    let op = self.op(o);
                    matches!(
                        op.code(),
                        OpCode::Branch
                            | OpCode::Cbranch
                            | OpCode::Copy
                            | OpCode::Cast
                            | OpCode::Subpiece
                            | OpCode::Piece
                            | OpCode::Multiequal
                            | OpCode::Indirect
                            | OpCode::BoolNegate
                            | OpCode::IntEqual
                            | OpCode::IntNotequal
                            | OpCode::IntAnd
                    ) || (op.code() == OpCode::Load
                        && self.constant(op.get_in(1)).is_some_and(is_eh_cond_addr))
                        || (op.code() == OpCode::Call
                            && self.rt.helper(self.target(op)) == Some(Helper::CxaEndCatch))
                });
                if !ok_ops {
                    return None;
                }
                next
            } else {
                return None;
            };
            b = next_b;
        }
        None
    }

    /// Collects all synthetic EH `Cbranch` edges before normal block pruning:
    /// returns `(eh_edges, eh_seed_lps, eh_cbranch_ops, lp_begin_ops)` where
    /// `eh_edges` maps `block -> normal_succ` (including synthetic EH edges
    /// targeting C++ `noexcept` terminate pads) and `eh_seed_lps` maps every
    /// protected block (including throwing call blocks feeding a
    /// `Multiequal`-merged EH branch) to its `lp_block`.
    #[allow(clippy::type_complexity)]
    pub(super) fn detect_eh_edges(
        &self,
        blocks: &[BlockId],
        by_block: &BTreeMap<i32, Vec<OpId>>,
        by_index: &HashMap<i32, BlockId>,
    ) -> R<(
        HashMap<i32, i32>,
        HashMap<i32, i32>,
        HashSet<OpId>,
        HashMap<i32, OpId>,
    )> {
        let mut eh_edges = HashMap::default();
        let mut eh_seed_lps = HashMap::default();
        let mut eh_cbranch_ops = HashSet::default();
        let mut lp_begin_ops = HashMap::default();
        let empty = Vec::new();
        for &b in blocks {
            let idx = self.block_index(b);
            let ops = by_block.get(&idx).unwrap_or(&empty);
            let Some(&last) = ops.last() else { continue };
            let op = self.op(last);
            if op.code() != OpCode::Cbranch {
                continue;
            }
            let Some(sources) = self.eh_cond_sources(op.get_in(1)) else {
                continue;
            };
            let fb = self.f.block(b);
            if fb.size_out() != 2 {
                eh_fail!("step2");
            }
            let out0 = self.block_index(fb.get_out(0));
            let out1 = self.block_index(fb.get_out(1));
            let t0 = self.is_terminate_pad(out0, by_block, by_index);
            let t1 = self.is_terminate_pad(out1, by_block, by_index);
            match (t0, t1) {
                (true, false) => {
                    eh_edges.insert(idx, out1);
                    eh_cbranch_ops.insert(last);
                    continue;
                }
                (false, true) => {
                    eh_edges.insert(idx, out0);
                    eh_cbranch_ops.insert(last);
                    continue;
                }
                (true, true) => eh_fail!("step3"),
                (false, false) => {}
            }
            let lp0 = self.find_cxa_begin_catch_block(out0, by_block, by_index);
            let lp1 = self.find_cxa_begin_catch_block(out1, by_block, by_index);
            let (normal, lp_block, begin_op) = match (lp0, lp1) {
                (Some((lp, begin)), None) => (out1, lp, begin),
                (None, Some((lp, begin))) => (out0, lp, begin),
                _ => eh_fail!("step3"),
            };
            eh_edges.insert(idx, normal);
            if let Some(&prev) = eh_seed_lps.get(&idx)
                && prev != lp_block
            {
                eh_fail!("step3b");
            }
            eh_seed_lps.insert(idx, lp_block);
            for src in sources {
                if let Some(&prev) = eh_seed_lps.get(&src)
                    && prev != lp_block
                {
                    eh_fail!("step3b");
                }
                eh_seed_lps.insert(src, lp_block);
            }
            eh_cbranch_ops.insert(last);
            lp_begin_ops.insert(lp_block, begin_op);
        }
        if lp_begin_ops.is_empty() {
            eh_fail!("step4");
        }
        Ok((eh_edges, eh_seed_lps, eh_cbranch_ops, lp_begin_ops))
    }

    /// Builds and validates the complete [`EhPlan`] for a method that has
    /// `.eh_frame` exception handlers. Returns `Err("exception handling not supported")`
    /// on any pattern that cannot be lowered cleanly and soundly to ECMA-335 CIL.
    ///
    /// With `store_and_go_on`, a landing pad that is no dispatch over catch
    /// types is written as what it does: `catch (Exception e)` that keeps `e`
    /// in a variable and goes on with the code after the `try`, which throws
    /// it at the end of the `finally`. With `whole_dispatch`, so is one that
    /// is a dispatch: its type tests become part of the handler.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn plan_eh(
        &mut self,
        entry: i32,
        blocks: &[BlockId],
        by_block: &mut BTreeMap<i32, Vec<OpId>>,
        by_index: &HashMap<i32, BlockId>,
        successors: &mut HashMap<i32, Vec<i32>>,
        eh_seed_lps: HashMap<i32, i32>,
        eh_cbranch_ops: HashSet<OpId>,
        lp_begin_ops: HashMap<i32, OpId>,
        transferred_seeds: &HashMap<i32, i32>,
        store_and_go_on: bool,
        whole_dispatch: bool,
    ) -> R<EhPlan> {
        // 0. Strip ARM64 stack-protector canary checks (`mrs tpidr_el0`, load
        //    at `+0x28`, compare with stack canary slot, branch to
        //    `__stack_chk_fail`) before reachability and LP parsing so they
        //    neither split `__cxa_allocate_exception` -> `__cxa_throw` nor emit
        //    untranslatable `Callother(tpidr_el0)` ops.
        let mut excluded_blocks: HashSet<i32> = HashSet::default();
        let mut active_ex_highs: HashSet<u32> = HashSet::default();
        let mut pre_dropped_ops: HashSet<OpId> = HashSet::default();
        self.strip_stack_canaries(
            by_block,
            by_index,
            successors,
            &mut excluded_blocks,
            &mut active_ex_highs,
            &mut pre_dropped_ops,
        );

        // 1. Compute normal-flow reachability from `entry` (ignoring EH edges,
        //    which were already forced to their normal successor in `successors`).
        let mut normal_reached: HashSet<i32> = HashSet::default();
        let mut stack = vec![entry];
        while let Some(b) = stack.pop() {
            if normal_reached.insert(b) {
                stack.extend(successors.get(&b).cloned().unwrap_or_default());
            }
        }

        // 2. Collect live try-seed blocks per landing pad.
        let mut try_seeds: BTreeMap<i32, HashSet<i32>> = BTreeMap::new();
        for (&b, &lp) in &eh_seed_lps {
            if normal_reached.contains(&b) {
                try_seeds.entry(lp).or_default().insert(b);
            }
        }
        for (&keep, &lp) in transferred_seeds {
            if normal_reached.contains(&keep) {
                try_seeds.entry(lp).or_default().insert(keep);
            }
        }
        // Also collect try seeds from catch-handler blocks (nested try inside catch).
        let mut all_lps: Vec<i32> = lp_begin_ops.keys().copied().collect();
        all_lps.sort_unstable();

        // 3. Parse every landing pad into Catches, Finally, or duplicated Finally.
        let mut parsed_regions: Vec<(i32, HashSet<i32>, HandlerKind)> = Vec::new();
        let mut lp_dispatch_blocks: HashMap<i32, HashSet<i32>> = HashMap::default();
        let mut endfinally_ops: HashSet<OpId> = HashSet::default();
        let mut finally_reloads: HashMap<i32, Vec<(VarnodeId, VarnodeId)>> = HashMap::default();
        let mut pre_rethrow_calls: HashSet<OpId> = HashSet::default();
        let mut hoisted_ex_vns: HashSet<VarnodeId> = HashSet::default();
        let mut pre_active_ex_count_slots: HashSet<u64> = HashSet::default();
        let mut raw_catch_entries: Vec<(usize, usize, i32, HashSet<VarnodeId>)> = Vec::new();
        let mut dup_finally_blocks: Vec<HashSet<i32>> = Vec::new();
        // The landing pads emitted as the start of a handler that goes on
        // with normal code.
        let mut stored_lps: HashSet<i32> = HashSet::default();

        for &lp in &all_lps {
            let begin_op = lp_begin_ops[&lp];
            let wrapper_vns = self.wrapper_varnodes(begin_op);
            let chain = match whole_dispatch {
                true => None,
                false => self.parse_catch_chain(lp, &wrapper_vns, by_block, successors)?,
            };
            if let Some((arms, excl, h_ex, h_counts)) = chain {
                lp_dispatch_blocks.insert(lp, excl.clone());
                excluded_blocks.extend(excl);
                hoisted_ex_vns.extend(h_ex);
                pre_active_ex_count_slots.extend(h_counts);
                let ridx = parsed_regions.len();
                let mut catch_arms = Vec::with_capacity(arms.len());
                for (aidx, (catch_ty, arm_entry)) in arms.into_iter().enumerate() {
                    raw_catch_entries.push((ridx, aidx, arm_entry, wrapper_vns.clone()));
                    catch_arms.push(CatchArm {
                        catch_ty,
                        entry: arm_entry,
                        blocks: HashSet::default(),
                        wrapper_vns: wrapper_vns.clone(),
                        ex_local: None,
                    });
                }
                parsed_regions.push((lp, HashSet::default(), HandlerKind::Catches(catch_arms)));
            } else if !store_and_go_on
                && let Some((fin, excl, ef_ops, reloads)) = self.parse_finally_lp(
                    lp,
                    &wrapper_vns,
                    by_block,
                    by_index,
                    successors,
                    &pre_dropped_ops,
                )?
            {
                lp_dispatch_blocks.insert(lp, excl.clone());
                excluded_blocks.extend(excl);
                endfinally_ops.extend(ef_ops);
                active_ex_highs.extend(fin.active_ex_highs.iter().copied());
                if !reloads.is_empty() {
                    finally_reloads
                        .entry(fin.entry)
                        .or_default()
                        .extend(reloads);
                }
                parsed_regions.push((lp, HashSet::default(), HandlerKind::Finally(fin)));
            } else if let Some((arm, drop_ops, rethrows, forced_edges)) = self
                .parse_duplicated_finally_lp(
                    lp,
                    begin_op,
                    &wrapper_vns,
                    by_block,
                    successors,
                    &normal_reached,
                    &pre_dropped_ops,
                )?
                .filter(|(arm, ..)| {
                    // Not when another handler goes on in its blocks.
                    !store_and_go_on
                        || arm.blocks.iter().filter(|&&b| b != lp).all(|b| {
                            by_index.get(b).is_none_or(|&id| {
                                let fb = self.f.block(id);
                                (0..fb.size_in())
                                    .all(|i| arm.blocks.contains(&self.block_index(fb.get_in(i))))
                            })
                        })
                })
            {
                lp_dispatch_blocks.insert(lp, HashSet::from_iter([lp]));
                pre_dropped_ops.extend(drop_ops);
                pre_rethrow_calls.extend(rethrows);
                for (src, dst) in forced_edges {
                    successors.insert(src, vec![dst]);
                }
                dup_finally_blocks.push(arm.blocks.clone());
                parsed_regions.push((lp, HashSet::default(), HandlerKind::Catches(vec![arm])));
            } else if (store_and_go_on || whole_dispatch)
                && by_block.get(&lp).is_some_and(|ops| ops.contains(&begin_op))
                && let Some(catch_ty) = self.rt.library_type("Exception").map(|def| Ty::Def {
                    def,
                    value_type: false,
                })
            {
                pre_dropped_ops.insert(begin_op);
                raw_catch_entries.push((parsed_regions.len(), 0, lp, wrapper_vns.clone()));
                stored_lps.insert(lp);
                let arm = CatchArm {
                    catch_ty,
                    entry: lp,
                    blocks: HashSet::default(),
                    wrapper_vns,
                    ex_local: None,
                };
                parsed_regions.push((lp, HashSet::default(), HandlerKind::Catches(vec![arm])));
            } else {
                eh_fail!("step14");
            }
        }

        // 4. Compute exclusive blocks for each catch arm.
        let mut next_synth: i32 = -1;
        let mut synth_blocks: HashSet<i32> = HashSet::default();
        let mut synth_rethrows: HashSet<i32> = HashSet::default();

        // Clone shared pure-`Raise` tail blocks across multiple clang-duplicated
        // `finally` (`DupFin`) handlers so each handler has a disjoint `rethrow`
        // block (ECMA-335 requires sibling handlers to be disjoint).
        {
            let empty = Vec::new();
            let dup_fin_entries: HashSet<i32> = parsed_regions
                .iter()
                .filter_map(|(lp, _, handler)| match handler {
                    HandlerKind::Catches(arms)
                        if arms.len() == 1
                            && arms[0].entry == *lp
                            && arms[0].catch_ty == Ty::Primitive(kind::OBJECT) =>
                    {
                        Some(*lp)
                    }
                    _ => None,
                })
                .collect();
            let mut df_counts: HashMap<i32, usize> = HashMap::default();
            for bs in &dup_finally_blocks {
                for &b in bs {
                    *df_counts.entry(b).or_default() += 1;
                }
            }
            let shared_rethrows: HashSet<i32> = df_counts
                .into_iter()
                .filter(|&(b, c)| {
                    if (c < 2 && !excluded_blocks.contains(&b) && !normal_reached.contains(&b))
                        || dup_fin_entries.contains(&b)
                        || !successors.get(&b).is_none_or(Vec::is_empty)
                    {
                        return false;
                    }
                    let ops = by_block.get(&b).unwrap_or(&empty);
                    let mut has_rethrow = false;
                    for &o in ops {
                        if pre_rethrow_calls.contains(&o) {
                            has_rethrow = true;
                            continue;
                        }
                        if matches!(
                            self.op(o).code(),
                            OpCode::Call | OpCode::Callind | OpCode::Callother | OpCode::Store
                        ) {
                            return false;
                        }
                    }
                    has_rethrow
                })
                .map(|(b, _)| b)
                .collect();
            if !shared_rethrows.is_empty() {
                dup_finally_blocks.clear();
                for (lp, _, handler) in &mut parsed_regions {
                    if let HandlerKind::Catches(arms) = handler
                        && arms.len() == 1
                        && arms[0].entry == *lp
                        && arms[0].catch_ty == Ty::Primitive(kind::OBJECT)
                    {
                        let arm = &mut arms[0];
                        let to_clone: Vec<i32> = arm
                            .blocks
                            .iter()
                            .copied()
                            .filter(|b| shared_rethrows.contains(b))
                            .collect();
                        for old_b in to_clone {
                            let synth = next_synth;
                            next_synth -= 1;
                            arm.blocks.remove(&old_b);
                            arm.blocks.insert(synth);
                            synth_blocks.insert(synth);
                            synth_rethrows.insert(synth);
                            successors.insert(synth, Vec::new());
                            for &pred in &arm.blocks {
                                if let Some(ss) = successors.get_mut(&pred) {
                                    for s in ss.iter_mut() {
                                        if *s == old_b {
                                            *s = synth;
                                        }
                                    }
                                }
                            }
                        }
                        dup_finally_blocks.push(arm.blocks.clone());
                    }
                }
                for old_b in shared_rethrows {
                    let still_referenced = successors.values().any(|ss| ss.contains(&old_b));
                    if !still_referenced && !normal_reached.contains(&old_b) {
                        excluded_blocks.insert(old_b);
                    }
                }
            }
        }
        let mut reach_from_arm: Vec<HashSet<i32>> = Vec::with_capacity(raw_catch_entries.len());
        let mut tail_merged_arm: Vec<Option<i32>> = vec![None; raw_catch_entries.len()];
        for (idx, &(_, _, arm_entry, _)) in raw_catch_entries.iter().enumerate() {
            if normal_reached.contains(&arm_entry) {
                // Clang tail-merged this catch body directly into a normal block
                // (e.g. `catch { }` or `catch { return default; }`). Emit a
                // synthetic 0-op handler block that pops the exception and
                // executes `leave arm_entry`.
                let synth = next_synth;
                next_synth -= 1;
                successors.insert(synth, vec![arm_entry]);
                synth_blocks.insert(synth);
                tail_merged_arm[idx] = Some(synth);
                reach_from_arm.push(HashSet::from_iter([synth]));
                continue;
            }
            let mut r = HashSet::default();
            let mut q = VecDeque::new();
            q.push_back(arm_entry);
            while let Some(b) = q.pop_front() {
                if excluded_blocks.contains(&b) || normal_reached.contains(&b) || !r.insert(b) {
                    continue;
                }
                for &s in successors.get(&b).map(Vec::as_slice).unwrap_or(&[]) {
                    q.push_back(s);
                }
            }
            if !r.contains(&arm_entry) {
                eh_fail!("step15");
            }
            reach_from_arm.push(r);
        }
        // The arms of a `try` that is wholly inside another arm (the one a
        // `when` filter's own exceptions end in, say): where both go on
        // together is still inside the outer arm.
        let throwing: Vec<Vec<i32>> = raw_catch_entries
            .iter()
            .map(|&(ridx, ..)| {
                let lp = parsed_regions[ridx].0;
                eh_seed_lps
                    .iter()
                    .filter(|&(b, &to)| {
                        // Not the raises folded into a check.
                        to == lp
                            && (normal_reached.contains(b)
                                || reach_from_arm.iter().any(|r| r.contains(b)))
                    })
                    .map(|(&b, _)| b)
                    .collect()
            })
            .collect();
        // Not where the `try` would start with the handler, which has to take
        // the exception first: that `try` goes around the outer one instead.
        let mut direct: Vec<Vec<bool>> = reach_from_arm
            .iter()
            .zip(&raw_catch_entries)
            .map(|(reach, &(_, _, start, _))| {
                throwing
                    .iter()
                    .map(|seeds| {
                        !seeds.is_empty() && seeds.iter().all(|&b| b != start && reach.contains(&b))
                    })
                    .collect()
            })
            .collect();
        // The regions whose type tests throw on to each arm's `try`, which is
        // therefore around them: in the outer arm only if they are.
        let passes_on: Vec<Vec<usize>> = raw_catch_entries
            .iter()
            .map(|&(ridx, ..)| {
                let to = parsed_regions[ridx].0;
                raw_catch_entries
                    .iter()
                    .enumerate()
                    .filter(|&(_, &(from, ..))| {
                        let from = parsed_regions[from].0;
                        from != to
                            && lp_dispatch_blocks.get(&from).is_some_and(|bs| {
                                bs.iter().any(|b| eh_seed_lps.get(b) == Some(&to))
                            })
                    })
                    .map(|(from, _)| from)
                    .collect()
            })
            .collect();
        // Blocks reachable from multiple distinct catch arms belong outside both
        // arms (shared post-catch tail / epilogue).
        let only_from = |holds: &[Vec<bool>], i: usize, b: i32| {
            reach_from_arm
                .iter()
                .enumerate()
                .all(|(k, reach)| k == i || !reach.contains(&b) || holds[i][k] && !holds[k][i])
        };
        let holds = loop {
            let mut holds = direct.clone();
            for via in 0..holds.len() {
                for i in 0..holds.len() {
                    if holds[i][via] {
                        for k in 0..holds.len() {
                            holds[i][k] |= holds[via][k];
                        }
                    }
                }
            }
            let mut same = true;
            for (i, row) in direct.iter_mut().enumerate() {
                for (k, inside) in row.iter_mut().enumerate() {
                    if *inside
                        && (passes_on[k].iter().any(|&from| !holds[i][from])
                            || throwing[k].iter().any(|&b| !only_from(&holds, i, b)))
                    {
                        *inside = false;
                        same = false;
                    }
                }
            }
            if same {
                break holds;
            }
        };
        let mut shared_catch_tails: HashSet<i32> = HashSet::default();
        for (i, &(ridx, aidx, arm_entry, ref wrapper_vns)) in raw_catch_entries.iter().enumerate() {
            if let Some(synth) = tail_merged_arm[i] {
                if let HandlerKind::Catches(arms) = &mut parsed_regions[ridx].2 {
                    arms[aidx].entry = synth;
                    arms[aidx].blocks = HashSet::from_iter([synth]);
                }
                continue;
            }
            let exclusive: HashSet<i32> = reach_from_arm
                .iter()
                .enumerate()
                .filter(|&(k, _)| k == i || holds[i][k] && !holds[k][i])
                .flat_map(|(_, reach)| reach.iter().copied())
                .filter(|&b| only_from(&holds, i, b))
                .collect();
            if !exclusive.contains(&arm_entry) {
                // Clang merged multiple identical catch arms (e.g.
                // `catch (FileNotFoundException) { return Missing; }
                //  catch (DirectoryNotFoundException) { return Missing; }`)
                // onto the same entry block. When the shared tail neither uses
                // the caught exception wrapper, nor rethrows, nor has nested
                // EH seeds, nor reads values computed in unemitted dispatch
                // blocks, give each arm a synthetic 0-op handler block that
                // `leave`s to the shared post-catch tail.
                let empty = Vec::new();
                let pure_shared_tail = reach_from_arm[i].iter().all(|&b| {
                    if eh_seed_lps.contains_key(&b) {
                        return false;
                    }
                    let ops = by_block.get(&b).unwrap_or(&empty);
                    for &o in ops {
                        let op = self.op(o);
                        if op.code() == OpCode::Call
                            && matches!(
                                self.rt.helper(self.target(op)),
                                Some(Helper::CxaRethrow | Helper::CxaThrow)
                            )
                        {
                            return false;
                        }
                        if op.code() == OpCode::Load && wrapper_vns.contains(&op.get_in(1)) {
                            return false;
                        }
                        if matches!(op.code(), OpCode::Multiequal | OpCode::Indirect) {
                            if op.code() == OpCode::Multiequal
                                && let Some(out) = op.get_out()
                                && matches!(self.space(out).as_str(), "register" | "unique")
                                && !self.key(out).is_some_and(|h| active_ex_highs.contains(&h))
                            {
                                let fb_opt = by_index.get(&b).map(|&bid| self.f.block(bid));
                                if let Some(fb) = fb_opt {
                                    for k in 0..op.num_input().min(fb.size_in()) {
                                        let pred = self.block_index(fb.get_in(k));
                                        if excluded_blocks.contains(&pred) {
                                            let u = op.get_in(k);
                                            if self.f.vn(u).is_constant()
                                                || self.key(u) != self.key(out)
                                            {
                                                return false;
                                            }
                                            if let Some(d) = self.f.vn(u).get_def()
                                                && let Some(db) = self
                                                    .op(d)
                                                    .get_parent()
                                                    .map(|p| self.block_index(p))
                                                && excluded_blocks.contains(&db)
                                            {
                                                return false;
                                            }
                                        }
                                    }
                                }
                            }
                            continue;
                        }
                        for k in 0..op.num_input() {
                            let inp = op.get_in(k);
                            if wrapper_vns.contains(&inp) {
                                return false;
                            }
                            if matches!(self.space(inp).as_str(), "register" | "unique")
                                && let Some(d) = self.f.vn(inp).get_def()
                                && let Some(db) =
                                    self.op(d).get_parent().map(|p| self.block_index(p))
                                && excluded_blocks.contains(&db)
                            {
                                return false;
                            }
                        }
                    }
                    true
                });
                if !pure_shared_tail {
                    eh_fail!("step16");
                }
                let synth = next_synth;
                next_synth -= 1;
                successors.insert(synth, vec![arm_entry]);
                synth_blocks.insert(synth);
                shared_catch_tails.extend(reach_from_arm[i].iter().copied());
                if let HandlerKind::Catches(arms) = &mut parsed_regions[ridx].2 {
                    arms[aidx].entry = synth;
                    arms[aidx].blocks = HashSet::from_iter([synth]);
                }
                continue;
            }
            if let HandlerKind::Catches(arms) = &mut parsed_regions[ridx].2 {
                arms[aidx].blocks = exclusive;
            }
        }

        // 5. Compute the complete set of emitted blocks (normal_reached plus all
        //    catch-reachable & duplicated-finally blocks, minus excluded_blocks).
        let mut live_blocks: HashSet<i32> = normal_reached.clone();
        for set in &reach_from_arm {
            live_blocks.extend(set.iter().copied());
        }
        for set in &dup_finally_blocks {
            live_blocks.extend(set.iter().copied());
        }
        live_blocks.extend(synth_blocks.iter().copied());
        live_blocks.retain(|b| !excluded_blocks.contains(b));

        // Add any nested-try seeds from live catch/finally blocks.
        for (&b, &lp) in &eh_seed_lps {
            if live_blocks.contains(&b) {
                try_seeds.entry(lp).or_default().insert(b);
            }
        }
        for (&keep, &lp) in transferred_seeds {
            if live_blocks.contains(&keep) {
                try_seeds.entry(lp).or_default().insert(keep);
            }
        }

        // Identify lexical nesting from `.gcc_except_table` edges: when an
        // inner region's dispatch/rethrow prologue or handler blocks carry a
        // synthetic EH edge to an outer region's landing pad, the entire inner
        // `try` and its handler live inside the outer `try`.
        let mut nested_edges: Vec<(i32, i32)> = Vec::new();
        for &(inner_lp, _, ref handler) in &parsed_regions {
            let mut probe: Vec<i32> = lp_dispatch_blocks
                .get(&inner_lp)
                .into_iter()
                .flatten()
                .copied()
                .collect();
            match handler {
                HandlerKind::Catches(arms) => {
                    for a in arms {
                        probe.extend(a.blocks.iter().copied());
                    }
                }
                HandlerKind::Finally(fin) => {
                    probe.extend(fin.blocks.iter().copied());
                }
            }
            // The exception a handler keeps is thrown at the end of the
            // `finally`, which is in every `try` around this one.
            if stored_lps.contains(&inner_lp) {
                probe.extend(self.throws_of(&lp_begin_ops[&inner_lp], by_block));
            }
            for b in probe {
                if let Some(&outer_lp) = eh_seed_lps.get(&b)
                    && outer_lp != inner_lp
                    && lp_begin_ops.contains_key(&outer_lp)
                    && !nested_edges.contains(&(outer_lp, inner_lp))
                {
                    nested_edges.push((outer_lp, inner_lp));
                }
            }
        }

        // Which regions lie inside which, through any depth: (outer, inner).
        let mut inside: HashSet<(i32, i32)> = nested_edges.iter().copied().collect();
        loop {
            let more: Vec<(i32, i32)> = inside
                .iter()
                .flat_map(|&(a, b)| {
                    inside
                        .iter()
                        .filter(move |&&(c, _)| c == b)
                        .map(move |&(_, d)| (a, d))
                })
                .filter(|pair| !inside.contains(pair))
                .collect();
            if more.is_empty() {
                break;
            }
            inside.extend(more);
        }
        // Live blocks containing a call or check whose throw is not covered by
        // any call-site handler range cannot belong to a `try` unless they are
        // direct entry seeds (handled by `split_entries`). Blocking forward
        // expansion at them stops a `try` inside an outer loop from wrapping
        // around the loop back-edge and swallowing unprotected loop code.
        let mut unprotected_blocks: HashSet<i32> = HashSet::default();
        for &b in &live_blocks {
            if self
                .unprotected_throw(b, by_block, by_index, &pre_dropped_ops)?
                .is_some()
            {
                unprotected_blocks.insert(b);
            }
        }
        // A block whose call throws to another handler, not one of a `try`
        // inside this one: the `try` does not reach through it (it sits in
        // a loop with the `try`, before or after it). Only a call's own
        // exception edge says so: a check's raiser may be one Clang shares
        // between checks of different `try`s.
        let elsewhere = |lp: i32, b: i32| {
            eh_seed_lps
                .get(&b)
                .is_some_and(|&other| other != lp && !inside.contains(&(lp, other)))
        };
        let compute_try_blocks =
            |lp: i32, seeds: &HashSet<i32>, handler: &HandlerKind| -> R<HashSet<i32>> {
                if seeds.is_empty() {
                    eh_fail!("step18");
                }
                let handler_blocks: HashSet<i32> = match handler {
                    HandlerKind::Catches(arms) => {
                        arms.iter().flat_map(|a| a.blocks.iter().copied()).collect()
                    }
                    HandlerKind::Finally(fin) => fin.blocks.clone(),
                };
                // Verify no try seed is inside its own handler.
                if seeds.iter().any(|s| handler_blocks.contains(s)) {
                    eh_fail!("step19");
                }
                // Start with seeds plus any live block whose ops lie in a call-site
                // targeting this landing pad (not in its handler).
                let mut region_try: HashSet<i32> = seeds.clone();
                let stop_set: HashSet<i32> = match handler {
                    HandlerKind::Finally(fin) => {
                        let mut s = fin.blocks.clone();
                        s.insert(fin.continuation);
                        s
                    }
                    HandlerKind::Catches(_) => handler_blocks.clone(),
                };
                // Forward reachability from seeds without crossing `stop_set` or `excluded`.
                let mut fwd: HashSet<i32> = HashSet::default();
                let mut q: VecDeque<i32> = seeds.iter().copied().collect();
                while let Some(b) = q.pop_front() {
                    if stop_set.contains(&b)
                        || excluded_blocks.contains(&b)
                        || !live_blocks.contains(&b)
                        || (!seeds.contains(&b)
                            && (elsewhere(lp, b) || unprotected_blocks.contains(&b)))
                        || !fwd.insert(b)
                    {
                        continue;
                    }
                    for &s in successors.get(&b).map(Vec::as_slice).unwrap_or(&[]) {
                        q.push_back(s);
                    }
                }
                // Backward reachability to seeds (and to `finally.entry` for finally)
                // within `fwd`: captures internal control-flow blocks inside `try`
                // (loops, if/else without calls).
                let mut rev_preds: HashMap<i32, Vec<i32>> = HashMap::default();
                for &b in &fwd {
                    for &s in successors.get(&b).map(Vec::as_slice).unwrap_or(&[]) {
                        rev_preds.entry(s).or_default().push(b);
                    }
                }
                let mut bwd: HashSet<i32> = HashSet::default();
                let mut bq: VecDeque<i32> = seeds.iter().copied().collect();
                if let HandlerKind::Finally(fin) = handler {
                    for &p in rev_preds.get(&fin.entry).map(Vec::as_slice).unwrap_or(&[]) {
                        bq.push_back(p);
                    }
                }
                while let Some(b) = bq.pop_front() {
                    if !fwd.contains(&b) || !bwd.insert(b) {
                        continue;
                    }
                    for &p in rev_preds.get(&b).map(Vec::as_slice).unwrap_or(&[]) {
                        bq.push_back(p);
                    }
                }
                region_try.extend(bwd);
                Ok(region_try)
            };

        // Initial `try_blocks` computation from each region's own seeds.
        // An outer region whose entire body is an inner `try/catch` may have no
        // direct live seeds yet and receive its seeds via `nested_edges` below.
        for (lp, try_blocks, handler) in &mut parsed_regions {
            if let Some(seeds) = try_seeds.get(lp)
                && !seeds.is_empty()
            {
                *try_blocks = compute_try_blocks(*lp, seeds, handler)?;
            }
        }

        // Propagate inner regions' `try_blocks ∪ handler_blocks` into enclosing
        // outer regions' `try_seeds` and recompute so early returns / awaits
        // inside an inner `try` stay properly nested inside the outer `try`.
        for _ in 0..parsed_regions.len() {
            let mut changed = false;
            for &(outer_lp, inner_lp) in &nested_edges {
                let Some(inner_idx) = parsed_regions.iter().position(|r| r.0 == inner_lp) else {
                    continue;
                };
                let Some(outer_idx) = parsed_regions.iter().position(|r| r.0 == outer_lp) else {
                    continue;
                };
                let mut inner_all = parsed_regions[inner_idx].1.clone();
                match &parsed_regions[inner_idx].2 {
                    HandlerKind::Catches(arms) => {
                        for a in arms {
                            inner_all.extend(a.blocks.iter().copied());
                        }
                    }
                    HandlerKind::Finally(fin) => {
                        inner_all.extend(fin.blocks.iter().copied());
                    }
                }
                if inner_all.is_empty() {
                    continue;
                }
                let outer_h: HashSet<i32> = match &parsed_regions[outer_idx].2 {
                    HandlerKind::Catches(arms) => {
                        arms.iter().flat_map(|a| a.blocks.iter().copied()).collect()
                    }
                    HandlerKind::Finally(fin) => fin.blocks.clone(),
                };
                if !inner_all.is_disjoint(&outer_h) {
                    continue;
                }
                let seeds = try_seeds.entry(outer_lp).or_default();
                let before = seeds.len();
                seeds.extend(inner_all);
                if seeds.len() > before || parsed_regions[outer_idx].1.is_empty() {
                    let updated =
                        compute_try_blocks(outer_lp, seeds, &parsed_regions[outer_idx].2)?;
                    parsed_regions[outer_idx].1 = updated;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }

        for (_, try_blocks, _) in &parsed_regions {
            if try_blocks.is_empty() {
                eh_fail!("step17");
            }
        }

        // Convert to `Vec<TryRegion>`.
        let mut regions: Vec<TryRegion> = parsed_regions
            .into_iter()
            .map(|(lp, try_blocks, handler)| TryRegion {
                lp,
                try_blocks,
                handler,
            })
            .collect();

        // For `Finally` regions where clang placed an early-exit branch (e.g.
        // `using (var r = new R()) { if (cond) return 7; return r.Use(); }`)
        // right after the pre-`try` setup call in a single block `d`, absorb
        // non-throwing branches leading only to `try ∪ {fin.entry}` and split
        // `d`'s trailing pure `Cbranch` into a synthetic single `try` entry.
        for r in &mut regions {
            let HandlerKind::Finally(ref fin) = r.handler else {
                continue;
            };
            let mut bad_preds: Vec<i32> = Vec::new();
            for &b in &live_blocks {
                if r.try_blocks.contains(&b) || fin.blocks.contains(&b) {
                    continue;
                }
                if successors.get(&b).is_some_and(|ss| ss.contains(&fin.entry)) {
                    bad_preds.push(b);
                }
            }
            if bad_preds.is_empty() {
                continue;
            }
            let mut cand = r.try_blocks.clone();
            let mut ok_absorb = true;
            for &bp in &bad_preds {
                if eh_seed_lps.get(&bp).is_some_and(|&lp| lp != r.lp)
                    || successors
                        .get(&bp)
                        .is_some_and(|ss| ss.iter().any(|s| !cand.contains(s) && *s != fin.entry))
                {
                    ok_absorb = false;
                    break;
                }
                cand.insert(bp);
            }
            if !ok_absorb {
                continue;
            }
            // Pull in pure forwarding/branch blocks whose successors all land
            // in `cand ∪ {fin.entry}` and that have no calls or stores.
            loop {
                let mut added = false;
                for &b in &live_blocks {
                    if cand.contains(&b) || fin.blocks.contains(&b) || b == entry {
                        continue;
                    }
                    let Some(ss) = successors.get(&b) else {
                        continue;
                    };
                    if ss.is_empty()
                        || ss.iter().any(|s| !cand.contains(s) && *s != fin.entry)
                        || eh_seed_lps.get(&b).is_some_and(|&lp| lp != r.lp)
                    {
                        continue;
                    }
                    let has_effect = by_block.get(&b).is_some_and(|ops| {
                        ops.iter().any(|&o| {
                            matches!(
                                self.op(o).code(),
                                OpCode::Call | OpCode::Callind | OpCode::Store
                            )
                        })
                    });
                    if !has_effect {
                        cand.insert(b);
                        added = true;
                    }
                }
                if !added {
                    break;
                }
            }
            // Check external predecessors of `cand`.
            let mut ext_preds: Vec<i32> = Vec::new();
            let mut entries_into_cand: HashSet<i32> = HashSet::default();
            for &b in &live_blocks {
                if cand.contains(&b) || fin.blocks.contains(&b) {
                    continue;
                }
                if let Some(ss) = successors.get(&b) {
                    let mut enters = false;
                    for &s in ss {
                        if cand.contains(&s) {
                            enters = true;
                            entries_into_cand.insert(s);
                        }
                    }
                    if enters {
                        ext_preds.push(b);
                    }
                }
            }
            if entries_into_cand.len() == 1 && !cand.contains(&entry) {
                r.try_blocks = cand;
            } else if ext_preds.len() == 1 && !cand.contains(&entry) {
                let d = ext_preds[0];
                let d_succs = successors.get(&d).cloned().unwrap_or_default();
                let all_in_cand = !d_succs.is_empty()
                    && d_succs.iter().all(|s| cand.contains(s) || *s == fin.entry);
                if all_in_cand
                    && eh_seed_lps.get(&d).is_none()
                    && let Some(d_ops) = by_block.get(&d)
                    && d_ops
                        .last()
                        .is_some_and(|&o| self.op(o).code() == OpCode::Cbranch)
                {
                    let split_at = d_ops
                        .iter()
                        .rposition(|&o| {
                            matches!(
                                self.op(o).code(),
                                OpCode::Call | OpCode::Callind | OpCode::Store | OpCode::Multiequal
                            )
                        })
                        .map_or(0, |i| i + 1);
                    if split_at > 0 && split_at < d_ops.len() {
                        let synth = next_synth;
                        next_synth -= 1;
                        let tail = by_block.get_mut(&d).unwrap().split_off(split_at);
                        by_block.insert(synth, tail);
                        successors.insert(d, vec![synth]);
                        successors.insert(synth, d_succs);
                        live_blocks.insert(synth);
                        cand.insert(synth);
                        r.try_blocks = cand;
                    }
                }
            }
        }

        // Close multi-entry `try` regions upward to their lowest common
        // dominator when every block on paths from `lca` to the current `try`
        // entries is non-throwing (no calls, no div/rem, no conflicting EH
        // edges, not in any handler). This recovers the single `try` entry when
        // Clang starts `.gcc_except_table` call-site ranges past a non-throwing
        // dispatch header (such as `async` `MoveNext` state switches or
        // `try { if (c) A(); else B(); } catch { ... }`).
        {
            let mut all_handlers: HashSet<i32> = excluded_blocks.clone();
            for r in &regions {
                all_handlers.extend(region_handler_blocks(r));
            }
            let (rpo, rpo_idx, idom) = compute_dominators(entry, &live_blocks, successors);
            let mut preds: HashMap<i32, Vec<i32>> = HashMap::default();
            for &b in &rpo {
                if all_handlers.contains(&b) {
                    continue;
                }
                for &s in successors.get(&b).map(Vec::as_slice).unwrap_or(&[]) {
                    if rpo_idx.contains_key(&s) && !all_handlers.contains(&s) {
                        preds.entry(s).or_default().push(b);
                    }
                }
            }
            for ri in 0..regions.len() {
                let entries =
                    region_entries(entry, &live_blocks, successors, &regions[ri].try_blocks);
                if entries.len() <= 1 {
                    continue;
                }
                let mut lca_opt: Option<i32> = None;
                let mut all_reachable = true;
                for &e in &entries {
                    if !rpo_idx.contains_key(&e) {
                        all_reachable = false;
                        break;
                    }
                    lca_opt = Some(match lca_opt {
                        None => e,
                        Some(cur) => intersect_dom(&idom, &rpo_idx, cur, e),
                    });
                }
                let (true, Some(lca)) = (all_reachable, lca_opt) else {
                    continue;
                };
                // Collect every block on paths from `lca` to `entries` not yet
                // in `regions[ri].try_blocks`.
                let mut bridge: HashSet<i32> = HashSet::default();
                let mut q: VecDeque<i32> = entries.iter().copied().collect();
                let mut ok = true;
                while let Some(cur) = q.pop_front() {
                    if cur == lca {
                        continue;
                    }
                    for &p in preds.get(&cur).map(Vec::as_slice).unwrap_or(&[]) {
                        if regions[ri].try_blocks.contains(&p) || bridge.contains(&p) {
                            continue;
                        }
                        if !dominates(&idom, lca, p) {
                            ok = false;
                            break;
                        }
                        bridge.insert(p);
                        if p != lca {
                            q.push_back(p);
                        }
                    }
                    if !ok {
                        break;
                    }
                }
                if !ok || bridge.is_empty() {
                    continue;
                }
                let is_non_throwing = |b: i32| {
                    !all_handlers.contains(&b)
                        && eh_seed_lps.get(&b).is_none()
                        && by_block.get(&b).is_none_or(|ops| {
                            !ops.iter().any(|&o| {
                                matches!(
                                    self.op(o).code(),
                                    OpCode::Call
                                        | OpCode::Callind
                                        | OpCode::IntDiv
                                        | OpCode::IntSdiv
                                        | OpCode::IntRem
                                        | OpCode::IntSrem
                                )
                            })
                        })
                };
                if !bridge.iter().all(|&b| is_non_throwing(b)) {
                    continue;
                }
                let mut cand = regions[ri].try_blocks.clone();
                cand.extend(bridge.iter().copied());
                // For `Finally`, never pull in a block that can exit outside
                // `cand ∪ {fin.entry}` (that path did not execute `finally`).
                if let HandlerKind::Finally(ref fin) = regions[ri].handler {
                    let stays_in = bridge.iter().all(|&b| {
                        successors.get(&b).is_some_and(|ss| {
                            !ss.is_empty() && ss.iter().all(|s| cand.contains(s) || *s == fin.entry)
                        })
                    });
                    if !stays_in {
                        continue;
                    }
                }
                // Never widen an inner `try` past an enclosing `try` (or into
                // a partial overlap with another region's `try_blocks`).
                let nesting_ok = regions.iter().enumerate().all(|(rj, other)| {
                    rj == ri
                        || widening_preserves_nesting(
                            &regions[ri].try_blocks,
                            &cand,
                            &other.try_blocks,
                        )
                });
                if nesting_ok && region_entries(entry, &live_blocks, successors, &cand).len() == 1 {
                    regions[ri].try_blocks = cand;
                }
            }
        }

        // Expand an outer `try` region to also encompass inner handler blocks
        // when the inner `try` is strictly inside the outer `try` and the inner
        // handler is disjoint from the outer handler (e.g. `try { try { ... }
        // catch { x = 1; } } finally { ... }` where `x = 1` has no call site).
        for _ in 0..regions.len() {
            let mut changed = false;
            for outer in 0..regions.len() {
                for inner in 0..regions.len() {
                    if outer == inner {
                        continue;
                    }
                    if !regions[inner]
                        .try_blocks
                        .is_subset(&regions[outer].try_blocks)
                    {
                        continue;
                    }
                    let outer_h: HashSet<i32> = region_handler_blocks(&regions[outer]);
                    let inner_h: HashSet<i32> = region_handler_blocks(&regions[inner]);
                    if inner_h.is_disjoint(&outer_h)
                        && !inner_h.is_subset(&regions[outer].try_blocks)
                    {
                        regions[outer].try_blocks.extend(inner_h);
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }

        // Sort regions innermost-first (smaller `try_blocks` first, tie-break by
        // `Catches` before `Finally` when sharing the exact same `try_blocks`).
        regions.sort_by_key(|r| {
            let is_finally = matches!(r.handler, HandlerKind::Finally(_));
            (r.try_blocks.len(), is_finally, r.lp)
        });

        // A normal exit from a `try` with a `finally` handler must pass through
        // the handler's entry. Clang drops the `finally` call on a path where
        // it proved the body a no-op from values it knows there (an async
        // `MoveNext` suspending returns from inside `try { } finally { if
        // (state < 0) Dispose(); }` after `state = 0`, which it never writes
        // back to the local), but in CIL every exit from the `try` runs the
        // `finally`, with the local as it was. Fail closed.
        for r in &regions {
            let HandlerKind::Finally(fin) = &r.handler else {
                continue;
            };
            for &b in &r.try_blocks {
                let returns = by_block.get(&b).is_some_and(|ops| {
                    ops.iter().any(|&o| {
                        let op = self.op(o);
                        op.code() == OpCode::Return && op.get_halt_type() == 0
                    })
                });
                let leaves = successors
                    .get(&b)
                    .map(Vec::as_slice)
                    .unwrap_or(&[])
                    .iter()
                    .any(|s| {
                        // Exception exits (a raise, or Ghidra's halting return
                        // after a throwing call) run the `finally` both ways.
                        let exceptional = by_block.get(s).is_some_and(|ops| {
                            self.is_raise_block(ops)
                                || ops.last().is_some_and(|&o| {
                                    let op = self.op(o);
                                    op.code() == OpCode::Return && op.get_halt_type() != 0
                                })
                        });
                        !r.try_blocks.contains(s)
                            && *s != fin.entry
                            && !fin.blocks.contains(s)
                            && !excluded_blocks.contains(s)
                            && !exceptional
                    });
                if returns || leaves {
                    eh_fail!("finally_bypass");
                }
            }
        }

        // Give each multi-entry `try` region a single entry: a synthetic
        // dispatcher `d` placed as the region's first instruction, switching on
        // a local that every entering jump sets (`ldc i; stloc; br/leave d`).
        // Clang jump-threads into the middle of a `try` (e.g. an `await`
        // resumed inside an inner `try` of an async `MoveNext`); widening the
        // region instead would route exceptions from outside it into its
        // handler. Every entering edge still runs its own edge copies before
        // the jump, so values reach each entry exactly as before. Fails closed
        // (keeps the multi-entry error below) when the method entry is inside
        // the region, when an entering edge comes from a `finally` (its exit is
        // an `endfinally`, not a jump) or from outside a region enclosing this
        // one (the jump would enter that region mid-way), or when an entry
        // already belongs to another dispatcher.
        let mut entry_dispatch: HashMap<i32, (Vec<i32>, Option<u16>)> = HashMap::default();
        let mut entry_of: HashMap<i32, (i32, usize)> = HashMap::default();
        let mut dispatch_after: HashMap<i32, i32> = HashMap::default();
        {
            let finally_blocks: HashSet<i32> = regions
                .iter()
                .filter_map(|r| match &r.handler {
                    HandlerKind::Finally(fin) => Some(fin.blocks.iter().copied()),
                    HandlerKind::Catches(_) => None,
                })
                .flatten()
                .collect();
            let mut done: Vec<HashSet<i32>> = Vec::new();
            for ri in 0..regions.len() {
                let try_set = regions[ri].try_blocks.clone();
                if done.contains(&try_set) || try_set.contains(&entry) {
                    continue;
                }
                let mut edges: Vec<(i32, i32)> = Vec::new();
                for &b in &live_blocks {
                    if try_set.contains(&b) {
                        continue;
                    }
                    for &s in successors.get(&b).map(Vec::as_slice).unwrap_or(&[]) {
                        if try_set.contains(&s) {
                            edges.push((b, s));
                        }
                    }
                }
                let mut entries: Vec<i32> = edges.iter().map(|&(_, s)| s).collect();
                entries.sort_unstable();
                entries.dedup();
                if entries.len() < 2 || entries.len() > 255 {
                    continue;
                }
                // Block sets strictly enclosing this `try`:
                // - Any enclosing handler block set (`catch`/`finally`) must
                //   contain every entering predecessor `p`.
                // - Any enclosing `try` set `bs` must EITHER contain every
                //   entering predecessor `p`, OR have all of its own entries
                //   (from outside `bs`) inside `entries` (and not contain the
                //   method entry) so placing dispatcher `d` inside `try_set ⊂ bs`
                //   simultaneously gives both `try_set` and `bs` the single
                //   entry `d`.
                let mut enclosing_handlers: Vec<&HashSet<i32>> = Vec::new();
                let mut enclosing_trys: Vec<&HashSet<i32>> = Vec::new();
                for r in &regions {
                    if r.try_blocks != try_set && try_set.is_subset(&r.try_blocks) {
                        enclosing_trys.push(&r.try_blocks);
                    }
                    match &r.handler {
                        HandlerKind::Catches(arms) => {
                            for a in arms {
                                if try_set.is_subset(&a.blocks) {
                                    enclosing_handlers.push(&a.blocks);
                                }
                            }
                        }
                        HandlerKind::Finally(fin) => {
                            if try_set.is_subset(&fin.blocks) {
                                enclosing_handlers.push(&fin.blocks);
                            }
                        }
                    }
                }
                let entry_set: HashSet<i32> = entries.iter().copied().collect();
                let enclosing_trys_ok = enclosing_trys.iter().all(|bs| {
                    enclosing_try_allows_shared_dispatch(
                        entry,
                        &live_blocks,
                        successors,
                        bs,
                        &edges,
                        &entry_set,
                    )
                });
                let sound = entries.iter().all(|e| !entry_of.contains_key(e))
                    && enclosing_trys_ok
                    && edges.iter().all(|&(p, _)| {
                        !finally_blocks.contains(&p)
                            && enclosing_handlers.iter().all(|bs| bs.contains(&p))
                    });
                if !sound {
                    continue;
                }
                let d = next_synth;
                next_synth -= 1;
                for r in regions.iter_mut() {
                    if try_set.is_subset(&r.try_blocks) {
                        r.try_blocks.insert(d);
                    }
                    match &mut r.handler {
                        HandlerKind::Catches(arms) => {
                            for a in arms.iter_mut() {
                                if try_set.is_subset(&a.blocks) {
                                    a.blocks.insert(d);
                                }
                            }
                        }
                        HandlerKind::Finally(fin) => {
                            if try_set.is_subset(&fin.blocks) {
                                fin.blocks.insert(d);
                            }
                        }
                    }
                }
                live_blocks.insert(d);
                for (i, &e) in entries.iter().enumerate() {
                    entry_of.insert(e, (d, i));
                }
                entry_dispatch.insert(d, (entries, None));
                done.push(try_set);
            }
            // A `try` entered in several places too, inside one that has a
            // dispatcher now: every jump into it goes through that one, which
            // goes on to a dispatcher of its own, reading the same local.
            let mut through: HashMap<i32, i32> =
                entry_of.iter().map(|(&e, &(d, _))| (e, d)).collect();
            for ri in (0..regions.len()).rev() {
                let try_set = regions[ri].try_blocks.clone();
                if done.contains(&try_set) || try_set.contains(&entry) {
                    continue;
                }
                let entries = region_entries(entry, &live_blocks, successors, &try_set);
                let firsts: HashSet<Option<(i32, i32)>> = entries
                    .iter()
                    .map(|e| Some((entry_of.get(e)?.0, *through.get(e)?)))
                    .collect();
                let (true, Some(&Some((outer, last)))) =
                    (entries.len() > 1 && firsts.len() == 1, firsts.iter().next())
                else {
                    continue;
                };
                // Only from outside the dispatched `try`, which is around
                // this one: a jump inside it sets no local.
                let around = regions
                    .iter()
                    .filter(|r| r.try_blocks.contains(&outer))
                    .min_by_key(|r| r.try_blocks.len());
                let sound = around.is_some_and(|r| {
                    try_set.is_subset(&r.try_blocks)
                        && !try_set.contains(&last)
                        && live_blocks.iter().all(|b| {
                            !r.try_blocks.contains(b)
                                || try_set.contains(b)
                                || successors
                                    .get(b)
                                    .is_none_or(|ss| ss.iter().all(|s| !entries.contains(s)))
                        })
                });
                if !sound {
                    continue;
                }
                let d = next_synth;
                next_synth -= 1;
                for r in regions.iter_mut() {
                    if try_set.is_subset(&r.try_blocks) {
                        r.try_blocks.insert(d);
                    }
                    match &mut r.handler {
                        HandlerKind::Catches(arms) => {
                            for a in arms.iter_mut() {
                                if try_set.is_subset(&a.blocks) {
                                    a.blocks.insert(d);
                                }
                            }
                        }
                        HandlerKind::Finally(fin) => {
                            if try_set.is_subset(&fin.blocks) {
                                fin.blocks.insert(d);
                            }
                        }
                    }
                }
                live_blocks.insert(d);
                let all = &mut entry_dispatch.get_mut(&last).unwrap().0;
                // Those it is never entered with go anywhere in the `try`.
                let any = *entries.iter().min().unwrap();
                let own = all
                    .iter()
                    .map(|e| if entries.contains(e) { *e } else { any })
                    .collect();
                for e in all.iter_mut().filter(|e| entries.contains(e)) {
                    *e = d;
                }
                for &e in &entries {
                    through.insert(e, d);
                }
                entry_dispatch.insert(d, (own, None));
                dispatch_after.insert(d, outer);
                done.push(try_set);
            }
        }

        // 6. Validate ECMA-335 region nesting & finally entry invariants.
        let mut all_slots: Vec<(RegionSlot, HashSet<i32>)> = Vec::new();
        for (ri, r) in regions.iter().enumerate() {
            if r.try_blocks.is_empty() {
                eh_fail!("step20");
            }
            all_slots.push(((ri, None), r.try_blocks.clone()));
            match &r.handler {
                HandlerKind::Catches(arms) => {
                    for (ai, arm) in arms.iter().enumerate() {
                        if arm.blocks.is_empty() {
                            eh_fail!("step21");
                        }
                        all_slots.push(((ri, Some(ai)), arm.blocks.clone()));
                    }
                }
                HandlerKind::Finally(fin) => {
                    if fin.blocks.is_empty() {
                        eh_fail!("step22");
                    }
                    all_slots.push(((ri, Some(0)), fin.blocks.clone()));
                }
            }
        }
        // Every pair of slots must be either disjoint or strictly/properly nested.
        for i in 0..all_slots.len() {
            for j in i + 1..all_slots.len() {
                let (si, bi) = &all_slots[i];
                let (sj, bj) = &all_slots[j];
                if bi.is_disjoint(bj) || bi.is_subset(bj) || bj.is_subset(bi) {
                    // Two distinct handler regions cannot have the exact same block set.
                    if bi == bj && si.1.is_some() && sj.1.is_some() {
                        eh_fail!("step23");
                    }
                    continue;
                }
                eh_fail!("step24");
            }
        }
        // Function entry must not be inside any handler region.
        for &(slot, ref bs) in &all_slots {
            if slot.1.is_some() && bs.contains(&entry) {
                eh_fail!("step25");
            }
        }

        // Validate finally entry & build `finally_redirects`.
        let mut finally_redirects: HashMap<(i32, i32), i32> = HashMap::default();
        for r in &regions {
            if let HandlerKind::Finally(fin) = &r.handler {
                // Every normal-flow predecessor of `fin.entry` must be inside
                // `r.try_blocks` (or inside `fin.blocks` itself, e.g. loop back-edge).
                for &b in &live_blocks {
                    if fin.blocks.contains(&b) {
                        continue;
                    }
                    for &s in successors.get(&b).map(Vec::as_slice).unwrap_or(&[]) {
                        if fin.blocks.contains(&s) {
                            if s != fin.entry || !r.try_blocks.contains(&b) {
                                eh_fail!("step26");
                            }
                            // For nested `try/finally` (e.g. stacked `using`),
                            // an inner `finally`'s continuation may be the entry
                            // of an enclosing `finally`. Chase through enclosing
                            // `finally` handlers so `leave` targets the block
                            // outside all of them (ECMA-335 forbids `leave` into
                            // a handler block).
                            let mut target = fin.continuation;
                            let mut seen = HashSet::default();
                            while seen.insert(target) {
                                let next = regions.iter().find_map(|r2| match &r2.handler {
                                    HandlerKind::Finally(f2)
                                        if f2.entry == target && r2.try_blocks.contains(&b) =>
                                    {
                                        Some(f2.continuation)
                                    }
                                    _ => None,
                                });
                                match next {
                                    Some(n) => target = n,
                                    None => break,
                                }
                            }
                            let enters_handler = regions.iter().any(|r2| match &r2.handler {
                                HandlerKind::Finally(f2) => {
                                    f2.blocks.contains(&target) && !f2.blocks.contains(&b)
                                }
                                HandlerKind::Catches(arms) => arms
                                    .iter()
                                    .any(|a| a.blocks.contains(&target) && !a.blocks.contains(&b)),
                            });
                            if enters_handler {
                                eh_fail!("step26");
                            }
                            finally_redirects.insert((b, fin.entry), target);
                        }
                    }
                }
                // No block inside `fin.blocks` may branch outside `fin.blocks`
                // except via `fin.exits`.
                for &b in &fin.blocks {
                    if fin.exits.contains(&b) {
                        continue;
                    }
                    for &s in successors.get(&b).map(Vec::as_slice).unwrap_or(&[]) {
                        if !fin.blocks.contains(&s) && !excluded_blocks.contains(&s) {
                            eh_fail!("step27");
                        }
                    }
                }
            }
        }

        // Validate no normal edge enters a catch handler from outside it.
        for r in &regions {
            if let HandlerKind::Catches(arms) = &r.handler {
                for arm in arms {
                    for &b in &live_blocks {
                        if arm.blocks.contains(&b) {
                            continue;
                        }
                        for &s in successors.get(&b).map(Vec::as_slice).unwrap_or(&[]) {
                            if arm.blocks.contains(&s) {
                                eh_fail!("step28");
                            }
                        }
                    }
                }
            }
        }
        // Validate every `try` region has a single entry block (ECMA-335 CIL
        // forbids branching into the middle of a `try` region from outside).
        let mut try_entries: HashMap<usize, i32> = HashMap::default();
        for (ri, r) in regions.iter().enumerate() {
            let mut entries: HashSet<i32> = HashSet::default();
            if r.try_blocks.contains(&entry) {
                entries.insert(entry);
            }
            for &b in &live_blocks {
                if r.try_blocks.contains(&b) {
                    continue;
                }
                for &s in successors.get(&b).map(Vec::as_slice).unwrap_or(&[]) {
                    if r.try_blocks.contains(&s) {
                        // A jump from outside a dispatched region enters at
                        // its dispatcher.
                        let mut at = entry_of.get(&s).copied();
                        while let Some((d, i)) = at
                            && !r.try_blocks.contains(&d)
                        {
                            let next = entry_dispatch[&d].0[i];
                            at = entry_dispatch.contains_key(&next).then_some((next, i));
                        }
                        entries.insert(at.map_or(s, |(d, _)| d));
                    }
                }
            }
            if entries.len() != 1 {
                eh_fail!("multi_entry_try");
            }
            try_entries.insert(ri, *entries.iter().next().unwrap());
        }

        // 7. Build region containment tree and compute contiguous emission order.
        let Some(eh_emit::EhOrder {
            enclosing,
            order,
            boundary_before,
            boundary_after,
        }) = eh_emit::compute_eh_order(
            entry,
            &regions,
            &try_entries,
            &all_slots,
            &live_blocks,
            &{
                let mut with_dispatch = successors.clone();
                for (&d, (entries, _)) in &entry_dispatch {
                    with_dispatch.insert(d, entries.clone());
                }
                with_dispatch
            },
            &finally_redirects,
        )
        else {
            eh_fail!("order");
        };

        // 8. Scan emitted ops for `__cxa_end_catch`, `Load(wrapper)` in catch
        //    handlers, `__activeExceptions` bookkeeping, and `rethrow` calls.
        let mut dropped_ops: HashSet<OpId> = pre_dropped_ops;
        let mut catch_ex_loads: HashMap<VarnodeId, (usize, usize)> = HashMap::default();
        let mut rethrow_calls: HashSet<OpId> = pre_rethrow_calls;
        let mut active_ex_array_bases: HashSet<u64> = HashSet::default();
        let mut active_ex_count_slots: HashSet<u64> = pre_active_ex_count_slots;
        let empty = Vec::new();

        for &b in &shared_catch_tails {
            for &o in by_block.get(&b).unwrap_or(&empty) {
                let op = self.op(o);
                if op.code() == OpCode::Call
                    && self.rt.helper(self.target(op)) == Some(Helper::CxaEndCatch)
                {
                    dropped_ops.insert(o);
                }
            }
        }
        for (ri, r) in regions.iter().enumerate() {
            if let HandlerKind::Catches(arms) = &r.handler {
                for (ai, arm) in arms.iter().enumerate() {
                    for &b in &arm.blocks {
                        for &o in by_block.get(&b).unwrap_or(&empty) {
                            let op = self.op(o);
                            match op.code() {
                                OpCode::Call => match self.rt.helper(self.target(op)) {
                                    Some(Helper::CxaEndCatch) => {
                                        dropped_ops.insert(o);
                                    }
                                    Some(Helper::CxaRethrow) => {
                                        rethrow_calls.insert(o);
                                    }
                                    Some(Helper::CxaThrow)
                                        if stored_lps.contains(&r.lp)
                                            && let Some(gone) =
                                                self.throws_again(op, &arm.wrapper_vns) =>
                                    {
                                        rethrow_calls.insert(o);
                                        dropped_ops.extend(gone);
                                    }
                                    _ => {}
                                },
                                OpCode::Load if arm.wrapper_vns.contains(&op.get_in(1)) => {
                                    if let Some(out) = op.get_out() {
                                        catch_ex_loads.insert(out, (ri, ai));
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                }
            }
        }

        // Detect IL2CPP `__activeExceptions[__activeExceptionsCount++] = ex`
        // bookkeeping stores inside catch handlers (see `GetCachedJson`).
        for &b in &order {
            for &o in by_block.get(&b).unwrap_or(&empty) {
                let op = self.op(o);
                if op.code() != OpCode::Store {
                    continue;
                }
                let val = op.get_in(2);
                let is_caught_ex = catch_ex_loads.contains_key(&val)
                    || self.def(val).is_some_and(|d| {
                        matches!(d.code(), OpCode::Copy | OpCode::Cast)
                            && catch_ex_loads.contains_key(&d.get_in(0))
                    });
                if !is_caught_ex {
                    continue;
                }
                if let Some((base_off, count_off)) =
                    self.match_active_exceptions_store(op.get_in(1))
                {
                    dropped_ops.insert(o);
                    active_ex_array_bases.insert(base_off);
                    if let Some(c) = count_off {
                        active_ex_count_slots.insert(c);
                    }
                }
            }
        }
        // Drop writes to `__activeExceptionsCount` slots and detect `rethrow`
        // calls that load from `__activeExceptions`.
        for &b in &order {
            for &o in by_block.get(&b).unwrap_or(&empty) {
                let op = self.op(o);
                if let Some(out) = op.get_out()
                    && self.space(out) == "stack"
                    && active_ex_count_slots.contains(&self.f.vn(out).get_offset())
                {
                    dropped_ops.insert(o);
                    if let Some(h) = self.key(out) {
                        active_ex_highs.insert(h);
                    }
                }
                if op.code() == OpCode::Call
                    && self.rt.helper(self.target(op)) == Some(Helper::Raise)
                    && op.num_input() > 1
                    && (self.is_load_from_active_exceptions(op.get_in(1), &active_ex_array_bases)
                        || hoisted_ex_vns.contains(&op.get_in(1)))
                {
                    rethrow_calls.insert(o);
                }
            }
        }
        // Also drop any `Copy #0` into `active_ex_highs` (normal-path init of
        // `active_ex = null` before `finally`).
        for &b in &order {
            for &o in by_block.get(&b).unwrap_or(&empty) {
                let op = self.op(o);
                if let Some(out) = op.get_out()
                    && self.key(out).is_some_and(|h| active_ex_highs.contains(&h))
                {
                    dropped_ops.insert(o);
                }
            }
        }
        // Ensure no `Call __cxa_begin_catch` or `Call __cxa_end_catch` remains
        // unhandled in emitted blocks.
        let _ = blocks;
        for &b in &order {
            for &o in by_block.get(&b).unwrap_or(&empty) {
                let op = self.op(o);
                if op.code() == OpCode::Call
                    && !dropped_ops.contains(&o)
                    && !rethrow_calls.contains(&o)
                    && matches!(
                        self.rt.helper(self.target(op)),
                        Some(
                            Helper::CxaBeginCatch
                                | Helper::CxaEndCatch
                                | Helper::CxaAllocateException
                                | Helper::CxaThrow
                                | Helper::UnwindResume
                        )
                    )
                {
                    eh_fail!(format!(
                        "step30: {:?} in block {b}",
                        self.rt.helper(self.target(op))
                    ));
                }
            }
        }

        // A merge in a catch handler (or in the landing pad before it) takes,
        // over each exception edge, the value a register had when the call
        // threw. Ghidra puts that edge's copy after the call (where the
        // call's exception skips it) or in the landing pad (which is not
        // emitted), so the handler only sees it when the input is the same
        // variable as the merge (I2 `LoadFile` logs `fileName` or
        // `UpdateFilename(...)`'s result, depending on which call threw).
        // Stack and global merges are memory, kept in place.
        // Landing-pad blocks: from each exception edge's target up to the
        // block that begins the catch.
        let mut lp_blocks: HashSet<i32> = lp_begin_ops.keys().copied().collect();
        for bs in lp_dispatch_blocks.values() {
            lp_blocks.extend(bs.iter().copied());
        }
        {
            let mut work: Vec<i32> = Vec::new();
            for &o in &eh_cbranch_ops {
                let Some(bid) = self.op(o).get_parent() else {
                    continue;
                };
                let b = self.block_index(bid);
                let normal = successors.get(&b).and_then(|s| s.first().copied());
                let fb = self.f.block(bid);
                for j in 0..fb.size_out() {
                    let t = self.block_index(fb.get_out(j));
                    if Some(t) != normal {
                        work.push(t);
                    }
                }
            }
            while let Some(b) = work.pop() {
                if !lp_blocks.insert(b) || lp_begin_ops.contains_key(&b) {
                    continue;
                }
                let Some(&bid) = by_index.get(&b) else {
                    continue;
                };
                let fb = self.f.block(bid);
                for j in 0..fb.size_out() {
                    work.push(self.block_index(fb.get_out(j)));
                }
            }
        }
        // Those emitted are part of their handlers.
        lp_blocks.retain(|b| !stored_lps.contains(b));
        let written: HashSet<i32> = order.iter().copied().collect();
        let mut handler_values: Vec<HandlerValue> = Vec::new();
        for (ri, r) in regions.iter().enumerate() {
            let HandlerKind::Catches(arms) = &r.handler else {
                continue;
            };
            let goes_on = stored_lps.contains(&r.lp);
            for arm in arms {
                let read_in_arm = |t: &Self, v: VarnodeId| -> bool {
                    let mut work = vec![(v, 0)];
                    while let Some((x, depth)) = work.pop() {
                        for &u in t.f.vn(x).descend() {
                            let uop = t.op(u);
                            let ub = uop.get_parent().map(|b| t.block_index(b));
                            if ub.is_some_and(|b| goes_on || arm.blocks.contains(&b))
                                && !dropped_ops.contains(&u)
                            {
                                if !matches!(uop.code(), OpCode::Multiequal | OpCode::Indirect) {
                                    return true;
                                }
                            }
                            if depth < 6
                                && matches!(
                                    uop.code(),
                                    OpCode::Copy | OpCode::Cast | OpCode::Multiequal
                                )
                                && let Some(o) = uop.get_out()
                            {
                                work.push((o, depth + 1));
                            }
                        }
                    }
                    false
                };
                for (&b, ops) in by_block.iter() {
                    if !arm.blocks.contains(&b) && !lp_blocks.contains(&b) {
                        continue;
                    }
                    let Some(&bid) = by_index.get(&b) else {
                        continue;
                    };
                    let fb = self.f.block(bid);
                    for &o in ops {
                        let op = self.op(o);
                        if op.code() != OpCode::Multiequal || dropped_ops.contains(&o) {
                            continue;
                        }
                        let Some(out) = op.get_out() else { continue };
                        if !matches!(self.space(out).as_str(), "register" | "unique" | "stack")
                            || self.key(out).is_some_and(|h| active_ex_highs.contains(&h))
                            || self.only_method_info(out)
                            || self.invariant_behind(out).is_some()
                            || !(read_in_arm(self, out)
                                || self.read_after_catch(
                                    out,
                                    if arm.blocks.contains(&b) {
                                        b
                                    } else {
                                        arm.entry
                                    },
                                    by_block,
                                    by_index,
                                    &dropped_ops,
                                ))
                        {
                            continue;
                        }
                        let mut fault: Option<String> = None;
                        for i in 0..op.num_input().min(fb.size_in()) {
                            let pred = self.block_index(fb.get_in(i));
                            if !r.try_blocks.contains(&pred) && !lp_blocks.contains(&pred) {
                                continue;
                            }
                            // The value the variable gets over this edge,
                            // and where it is written into the variable.
                            let u = op.get_in(i);
                            if self.f.vn(u).is_constant() || self.key(u) != self.key(out) {
                                fault = Some(format!("input {i} from {pred}"));
                                break;
                            }
                            let Some(d) = self.f.vn(u).get_def() else {
                                continue;
                            };
                            let Some(db) = self.op(d).get_parent().map(|x| self.block_index(x))
                            else {
                                continue;
                            };
                            if lp_blocks.contains(&db) {
                                fault = Some(format!("input {i} set in landing pad {db}"));
                                break;
                            }
                            if r.try_blocks.contains(&db) {
                                let ops = by_block.get(&db).map(Vec::as_slice).unwrap_or(&[]);
                                let at = ops.iter().position(|&x| x == d).unwrap_or(0);
                                if ops[..at].iter().any(|&x| {
                                    matches!(self.op(x).code(), OpCode::Call | OpCode::Callind)
                                }) {
                                    fault = Some(format!("input {i} set after a call in {db}"));
                                    break;
                                }
                            }
                        }
                        let Some(fault) = fault else { continue };
                        if handler_values
                            .iter()
                            .any(|h: &HandlerValue| h.region == ri && h.out == out)
                        {
                            continue;
                        }
                        match self.plan_handler_value(
                            op,
                            b,
                            ri,
                            &r.try_blocks,
                            &written,
                            &lp_blocks,
                            &eh_cbranch_ops,
                            by_block,
                            by_index,
                            successors,
                        ) {
                            Ok(h) => handler_values.push(h),
                            Err(e) => eh_fail!(format!(
                                "catch merge over an exception edge: {e}: block {b} {fault}"
                            )),
                        }
                    }
                }
            }
        }

        // A block whose call throws to the handler of a `try` around this
        // one, put in this `try` any other way, would throw into this
        // `try`'s handler here: fail.
        for r in &regions {
            for &b in &r.try_blocks {
                if elsewhere(r.lp, b)
                    && !regions.iter().any(|q| {
                        Some(&q.lp) == eh_seed_lps.get(&b) && q.try_blocks.is_subset(&r.try_blocks)
                    })
                {
                    eh_fail!(format!(
                        "try block {b} throws to the handler of a try around it"
                    ));
                }
            }
        }

        // A `try` holds only what a handler's call-site range covers: a call
        // the ranges leave out (Ghidra merged the block across the range's
        // start), or a check whose raiser they leave out, throws past the
        // handler natively but into it here.
        // Its first block may start with such calls when nothing in the
        // `try` comes back to it: they go before the `try`, which starts
        // where the range does.
        let mut split_entries: HashMap<i32, usize> = HashMap::default();
        for r in &regions {
            for &b in &r.try_blocks {
                match self.unprotected_throw(b, by_block, by_index, &dropped_ops)? {
                    None => {}
                    Some(Some(at))
                        if successors.iter().all(|(src, dsts)| {
                            !dsts.contains(&b) || !r.try_blocks.contains(src)
                        }) && !entry_of.contains_key(&b)
                            && split_entries.get(&b).is_none_or(|&k| k == at) =>
                    {
                        split_entries.insert(b, at);
                    }
                    Some(_) => {
                        eh_fail!(format!(
                            "a throw no call-site range covers in try block {b}"
                        ));
                    }
                }
            }
        }

        let _ = eh_cbranch_ops;
        Ok(EhPlan {
            regions,
            enclosing,
            finally_redirects,
            endfinally_ops,
            dropped_ops,
            active_ex_highs,
            catch_ex_loads,
            finally_reloads,
            handler_values,
            rethrow_calls,
            synth_rethrows,
            order,
            boundary_before,
            boundary_after,
            ret_trampoline: None,
            entry_dispatch,
            entry_of,
            dispatch_after,
            split_entries,
        })
    }
}

impl<'x, 'e, 'a, 'r> Translator<'x, 'e, 'a, 'r> {
    /// Detects and strips ARM64 stack-protector canary checks
    /// (`mrs tpidr_el0`, load at `+0x28`, compare with stack canary slot,
    /// branch to `__stack_chk_fail`).
    fn strip_stack_canaries(
        &self,
        by_block: &BTreeMap<i32, Vec<OpId>>,
        by_index: &HashMap<i32, BlockId>,
        successors: &mut HashMap<i32, Vec<i32>>,
        excluded_blocks: &mut HashSet<i32>,
        active_ex_highs: &mut HashSet<u32>,
        pre_dropped_ops: &mut HashSet<OpId>,
    ) {
        let empty = Vec::new();
        let is_stack_chk_fail_block = |b: i32| -> bool {
            if !successors.get(&b).is_none_or(Vec::is_empty) {
                return false;
            }
            for &o in by_block.get(&b).unwrap_or(&empty) {
                let op = self.op(o);
                match op.code() {
                    OpCode::Call => {
                        return self.rt.helper(self.target(op)) == Some(Helper::Abort);
                    }
                    OpCode::Callind | OpCode::Store => return false,
                    _ => {}
                }
            }
            false
        };
        // Traces a value loaded from `tpidr_el0 + 0x28`, returning
        // `(tpidr_callother_op, ops_to_drop)` if matched.
        let match_tpidr_canary_load = |mut v: VarnodeId| -> Option<(OpId, Vec<OpId>)> {
            let mut ops = Vec::new();
            for _ in 0..4 {
                let d = self.f.vn(v).get_def()?;
                let op = self.op(d);
                if matches!(op.code(), OpCode::Copy | OpCode::Cast) {
                    ops.push(d);
                    v = op.get_in(0);
                } else {
                    break;
                }
            }
            let load_id = self.f.vn(v).get_def()?;
            let load_op = self.op(load_id);
            if load_op.code() != OpCode::Load {
                return None;
            }
            ops.push(load_id);
            let mut ptr = load_op.get_in(1);
            for _ in 0..4 {
                let d = self.f.vn(ptr).get_def()?;
                let op = self.op(d);
                if matches!(op.code(), OpCode::Copy | OpCode::Cast) {
                    ops.push(d);
                    ptr = op.get_in(0);
                } else {
                    break;
                }
            }
            let add_id = self.f.vn(ptr).get_def()?;
            let add_op = self.op(add_id);
            if add_op.code() != OpCode::IntAdd {
                return None;
            }
            let base = if self.constant(add_op.get_in(1)) == Some(0x28) {
                add_op.get_in(0)
            } else if self.constant(add_op.get_in(0)) == Some(0x28) {
                add_op.get_in(1)
            } else {
                return None;
            };
            ops.push(add_id);
            let mut cur = base;
            for _ in 0..4 {
                let d = self.f.vn(cur).get_def()?;
                let op = self.op(d);
                if matches!(op.code(), OpCode::Copy | OpCode::Cast) {
                    ops.push(d);
                    cur = op.get_in(0);
                } else {
                    break;
                }
            }
            let tpidr_id = self.f.vn(cur).get_def()?;
            let tpidr_op = self.op(tpidr_id);
            if tpidr_op.code() == OpCode::Callother
                && tpidr_op.num_input() >= 2
                && self.register(tpidr_op.get_in(1)).as_deref() == Some("tpidr_el0")
            {
                Some((tpidr_id, ops))
            } else {
                None
            }
        };

        let mut tpidr_ops: HashSet<OpId> = HashSet::default();
        let mut canary_highs: HashSet<u32> = HashSet::default();
        let mut canary_stack_offs: HashSet<u64> = HashSet::default();
        let mut updates: Vec<(i32, i32)> = Vec::new();
        for (&b, ops) in by_block {
            // Inspect the raw Ghidra block successors (not only `successors`):
            // `flow.rs::skippable` can mistake a canary check right before a
            // `RaiseNamed` block for a null/bounds check and force the edge to
            // `__stack_chk_fail`, which we must undo here.
            let raw_outs: Vec<i32> = match by_index.get(&b) {
                Some(&bid) => {
                    let fb = self.f.block(bid);
                    (0..fb.size_out())
                        .map(|i| self.block_index(fb.get_out(i)))
                        .collect()
                }
                None => successors.get(&b).cloned().unwrap_or_default(),
            };
            if raw_outs.len() != 2 {
                continue;
            }
            let Some(&last) = ops.last() else { continue };
            let last_op = self.op(last);
            if last_op.code() != OpCode::Cbranch {
                continue;
            }
            let f0 = is_stack_chk_fail_block(raw_outs[0]);
            let f1 = is_stack_chk_fail_block(raw_outs[1]);
            let (fail_s, keep_s) = match (f0, f1) {
                (true, false) => (raw_outs[0], raw_outs[1]),
                (false, true) => (raw_outs[1], raw_outs[0]),
                _ => continue,
            };
            let mut cond = last_op.get_in(1);
            let mut check_ops = vec![last];
            for _ in 0..4 {
                let Some(d) = self.f.vn(cond).get_def() else {
                    break;
                };
                let op = self.op(d);
                if matches!(op.code(), OpCode::Copy | OpCode::Cast | OpCode::BoolNegate) {
                    check_ops.push(d);
                    cond = op.get_in(0);
                } else {
                    break;
                }
            }
            let Some(cmp_id) = self.f.vn(cond).get_def() else {
                continue;
            };
            let cmp_op = self.op(cmp_id);
            if !matches!(cmp_op.code(), OpCode::IntEqual | OpCode::IntNotequal) {
                continue;
            }
            check_ops.push(cmp_id);
            let (a, c) = (cmp_op.get_in(0), cmp_op.get_in(1));
            let matched = if let Some((tid, lops)) = match_tpidr_canary_load(a) {
                Some((tid, lops, c))
            } else if let Some((tid, lops)) = match_tpidr_canary_load(c) {
                Some((tid, lops, a))
            } else {
                None
            };
            let Some((tpidr_id, load_ops, mut slot_vn)) = matched else {
                continue;
            };
            for _ in 0..4 {
                let Some(d) = self.f.vn(slot_vn).get_def() else {
                    break;
                };
                let op = self.op(d);
                if matches!(op.code(), OpCode::Copy | OpCode::Cast) {
                    slot_vn = op.get_in(0);
                } else {
                    break;
                }
            }
            if self.space(slot_vn) != "stack" {
                continue;
            }
            canary_stack_offs.insert(self.f.vn(slot_vn).get_offset());
            if let Some(h) = self.key(slot_vn) {
                canary_highs.insert(h);
            }
            tpidr_ops.insert(tpidr_id);
            pre_dropped_ops.extend(check_ops);
            pre_dropped_ops.extend(load_ops);
            excluded_blocks.insert(fail_s);
            updates.push((b, keep_s));
        }
        if updates.is_empty() {
            return;
        }
        for (b, keep_s) in updates {
            successors.insert(b, vec![keep_s]);
        }
        // Propagate `canary_highs` to any `Multiequal` merging only canary slots.
        loop {
            let mut added = false;
            for ops in by_block.values() {
                for &o in ops {
                    let op = self.op(o);
                    if op.code() == OpCode::Multiequal
                        && op.num_input() > 0
                        && let Some(out) = op.get_out()
                        && let Some(oh) = self.key(out)
                        && !canary_highs.contains(&oh)
                        && (0..op.num_input()).all(|i| {
                            let inv = op.get_in(i);
                            self.key(inv).is_some_and(|h| canary_highs.contains(&h))
                                || (self.space(inv) == "stack"
                                    && canary_stack_offs.contains(&self.f.vn(inv).get_offset()))
                        })
                    {
                        canary_highs.insert(oh);
                        added = true;
                    }
                }
            }
            if !added {
                break;
            }
        }
        // Drop prologue `tpidr_el0 + 0x28` load chains that only feed `canary_highs`
        // (and drop the `Callother` itself once all its uses are dropped).
        for &tpidr_id in &tpidr_ops {
            let Some(tpidr_out) = self.op(tpidr_id).get_out() else {
                continue;
            };
            for &u in self.f.vn(tpidr_out).descend() {
                if pre_dropped_ops.contains(&u) {
                    continue;
                }
                let uop = self.op(u);
                if uop.code() != OpCode::IntAdd
                    || (self.constant(uop.get_in(1)) != Some(0x28)
                        && self.constant(uop.get_in(0)) != Some(0x28))
                {
                    continue;
                }
                let mut chain = vec![u];
                let mut cur = match uop.get_out() {
                    Some(v) => v,
                    None => continue,
                };
                let mut load_out = None;
                for _ in 0..4 {
                    let ds = self.f.vn(cur).descend();
                    if ds.len() != 1 {
                        break;
                    }
                    let d = ds[0];
                    let dop = self.op(d);
                    match dop.code() {
                        OpCode::Copy | OpCode::Cast => {
                            chain.push(d);
                            if let Some(o) = dop.get_out() {
                                cur = o;
                            } else {
                                break;
                            }
                        }
                        OpCode::Load => {
                            chain.push(d);
                            load_out = dop.get_out();
                            break;
                        }
                        _ => break,
                    }
                }
                let Some(lv) = load_out else { continue };
                let mut store_ops = Vec::new();
                let only_feeds_canary = self.f.vn(lv).descend().iter().all(|&lu| {
                    if pre_dropped_ops.contains(&lu) {
                        return true;
                    }
                    let luop = self.op(lu);
                    match luop.code() {
                        OpCode::Multiequal | OpCode::Indirect => luop
                            .get_out()
                            .and_then(|o| self.key(o))
                            .is_some_and(|h| canary_highs.contains(&h)),
                        OpCode::Copy | OpCode::Cast => {
                            let ok = luop
                                .get_out()
                                .and_then(|o| self.key(o))
                                .is_some_and(|h| canary_highs.contains(&h));
                            if ok {
                                store_ops.push(lu);
                            }
                            ok
                        }
                        OpCode::Store => {
                            let ok = luop.get_in(2) == lv
                                && self
                                    .stack_ptr_offset(luop.get_in(1))
                                    .is_some_and(|off| canary_stack_offs.contains(&off));
                            if ok {
                                store_ops.push(lu);
                            }
                            ok
                        }
                        _ => false,
                    }
                });
                if only_feeds_canary {
                    pre_dropped_ops.extend(chain);
                    pre_dropped_ops.extend(store_ops);
                }
            }
            if self
                .f
                .vn(tpidr_out)
                .descend()
                .iter()
                .all(|u| pre_dropped_ops.contains(u))
            {
                pre_dropped_ops.insert(tpidr_id);
            }
        }
        active_ex_highs.extend(canary_highs);
    }

    /// The ops that make what the `__cxa_throw` call `throw` throws, when it
    /// is a copy of what the handler caught.
    fn throws_again(&self, throw: &PcodeOp, wrapper: &HashSet<VarnodeId>) -> Option<Vec<OpId>> {
        let mut made = throw.get_in(1);
        while let Some(op) = self.def(made)
            && matches!(op.code(), OpCode::Copy | OpCode::Cast)
        {
            made = op.get_in(0);
        }
        let call = self.f.vn(made).get_def()?;
        let allocates = self.op(call).code() == OpCode::Call
            && self.rt.helper(self.target(self.op(call))) == Some(Helper::CxaAllocateException);
        if !allocates {
            return None;
        }
        let mut gone = vec![call];
        let mut work = vec![made];
        let mut holds = false;
        while let Some(v) = work.pop() {
            for &u in self.f.vn(v).descend() {
                let op = self.op(u);
                match op.code() {
                    OpCode::Copy | OpCode::Cast => {
                        gone.push(u);
                        work.extend(op.get_out());
                    }
                    OpCode::Store if op.get_in(1) == v => {
                        let read = self.def(op.get_in(2))?;
                        holds = read.code() == OpCode::Load && wrapper.contains(&read.get_in(1));
                        gone.push(u);
                    }
                    OpCode::Call if self.rt.helper(self.target(op)) == Some(Helper::CxaThrow) => {}
                    _ => return None,
                }
            }
        }
        holds.then_some(gone)
    }

    /// The blocks that throw the exception caught at `begin_op` once it has
    /// gone through variables.
    fn throws_of(&self, begin_op: &OpId, by_block: &BTreeMap<i32, Vec<OpId>>) -> Vec<i32> {
        let wrapper = self.wrapper_varnodes(*begin_op);
        let mut work: Vec<VarnodeId> = Vec::new();
        for &w in &wrapper {
            for &u in self.f.vn(w).descend() {
                let op = self.op(u);
                if op.code() == OpCode::Load && op.get_in(1) == w {
                    work.extend(op.get_out());
                }
            }
        }
        let mut seen: HashSet<VarnodeId> = HashSet::default();
        let mut raises: HashSet<OpId> = HashSet::default();
        while let Some(v) = work.pop() {
            if !seen.insert(v) {
                continue;
            }
            for &u in self.f.vn(v).descend() {
                let op = self.op(u);
                match op.code() {
                    OpCode::Copy | OpCode::Cast | OpCode::Multiequal | OpCode::Indirect => {
                        work.extend(op.get_out());
                    }
                    OpCode::Call if self.rt.helper(self.target(op)) == Some(Helper::Raise) => {
                        raises.insert(u);
                    }
                    _ => {}
                }
            }
        }
        by_block
            .iter()
            .filter(|(_, ops)| ops.iter().any(|o| raises.contains(o)))
            .map(|(&b, _)| b)
            .collect()
    }

    /// The start of the call-site range with a handler an address is in.
    fn handling_site(&self, at: u64) -> Option<u64> {
        self.eh_sites
            .iter()
            .find(|s| s.action > 0 && s.start <= at && at < s.end)
            .map(|s| s.start)
    }

    /// Whether a call at an address may throw past every handler: its
    /// range has no landing pad, or one that only cleans up. (A call in no
    /// range is one the compiler knows does not throw.)
    fn unhandled_at(&self, at: u64) -> bool {
        self.eh_unwind_only.iter().any(|&(s, e)| s <= at && at < e)
            || self
                .eh_sites
                .iter()
                .any(|s| s.action == 0 && s.start <= at && at < s.end)
    }

    /// What in block `b` may throw at an address no handler's call-site
    /// range covers (a call, or a raiser its check branches to): `None`
    /// when nothing does; `Some(Some(k))` when only calls before op `k`
    /// do, op `k` being the first in the range of the first covered call.
    fn unprotected_throw(
        &mut self,
        b: i32,
        by_block: &BTreeMap<i32, Vec<OpId>>,
        by_index: &HashMap<i32, BlockId>,
        eh_dropped: &HashSet<OpId>,
    ) -> R<Option<Option<usize>>> {
        let empty = Vec::new();
        let ops = by_block.get(&b).unwrap_or(&empty);
        let mut unhandled: Vec<usize> = Vec::new();
        let mut first_handled: Option<(usize, u64)> = None;
        for (i, &o) in ops.iter().enumerate() {
            if eh_dropped.contains(&o) {
                continue;
            }
            let op = self.op(o);
            if !matches!(op.code(), OpCode::Call | OpCode::Callind) {
                continue;
            }
            let at = op.get_addr().get_offset();
            let covered_start = self.handling_site(at);
            if let Some(start) = covered_start
                && first_handled.is_none()
            {
                first_handled = Some((i, start));
            }
            if op.code() == OpCode::Call
                && matches!(
                    self.rt.helper(self.target(op)),
                    Some(
                        Helper::ClassInit
                            | Helper::ClassInitReturn
                            | Helper::MetadataInit
                            | Helper::MetadataInitInline
                            | Helper::MethodRgctxInit
                            | Helper::WriteBarrier
                            | Helper::IsInst
                            | Helper::CxaBeginCatch
                            | Helper::CxaEndCatch
                            | Helper::Memcpy
                            | Helper::Memset
                            | Helper::Memmove
                            | Helper::Libm(_)
                    )
                )
            {
                continue;
            }
            if covered_start.is_none() && self.unhandled_at(at) {
                unhandled.push(i);
            }
        }
        // A check whose failure arm calls a raiser.
        let mut raise_unhandled = false;
        if let Some(&block) = by_index.get(&b) {
            let fb = self.f.block(block);
            if fb.size_out() == 2 {
                for i in 0..2 {
                    let target = self.block_index(fb.get_out(i));
                    for &o in by_block.get(&target).unwrap_or(&empty) {
                        let op = self.op(o);
                        if op.code() == OpCode::Call
                            && matches!(
                                self.rt.helper(self.target(op)),
                                Some(Helper::RaiseNamed(_))
                            )
                            && self.handling_site(op.get_addr().get_offset()).is_none()
                            && self.unhandled_at(op.get_addr().get_offset())
                        {
                            raise_unhandled = true;
                        }
                    }
                }
            }
        }
        if unhandled.is_empty() && !raise_unhandled {
            return Ok(None);
        }
        if raise_unhandled {
            return Ok(Some(None));
        }
        let Some((first, start)) = first_handled else {
            return Ok(Some(None));
        };
        let k = ops
            .iter()
            .position(|&o| self.op(o).get_addr().get_offset() >= start)
            .unwrap_or(first)
            .min(first);
        Ok(Some(unhandled.iter().all(|&i| i < k).then_some(k)))
    }
}

fn region_entries(
    entry: i32,
    live_blocks: &HashSet<i32>,
    successors: &HashMap<i32, Vec<i32>>,
    try_blocks: &HashSet<i32>,
) -> HashSet<i32> {
    let mut entries = HashSet::default();
    if try_blocks.contains(&entry) {
        entries.insert(entry);
    }
    for &b in live_blocks {
        if try_blocks.contains(&b) {
            continue;
        }
        for &s in successors.get(&b).map(Vec::as_slice).unwrap_or(&[]) {
            if try_blocks.contains(&s) {
                entries.insert(s);
            }
        }
    }
    entries
}

pub(super) fn compute_dominators(
    entry: i32,
    live_blocks: &HashSet<i32>,
    successors: &HashMap<i32, Vec<i32>>,
) -> (Vec<i32>, HashMap<i32, usize>, HashMap<i32, i32>) {
    // Iterative DFS postorder from `entry`.
    let mut visited = HashSet::default();
    let mut postorder = Vec::new();
    let mut stack: Vec<(i32, usize)> = Vec::new();
    if live_blocks.contains(&entry) {
        visited.insert(entry);
        stack.push((entry, 0));
    }
    while let Some((b, next_i)) = stack.pop() {
        let succs = successors.get(&b).map(Vec::as_slice).unwrap_or(&[]);
        if next_i < succs.len() {
            stack.push((b, next_i + 1));
            let s = succs[next_i];
            if live_blocks.contains(&s) && visited.insert(s) {
                stack.push((s, 0));
            }
        } else {
            postorder.push(b);
        }
    }
    postorder.reverse();
    let rpo = postorder;
    let rpo_idx: HashMap<i32, usize> = rpo.iter().enumerate().map(|(i, &b)| (b, i)).collect();
    let mut preds: HashMap<i32, Vec<i32>> = HashMap::default();
    for &b in &rpo {
        for &s in successors.get(&b).map(Vec::as_slice).unwrap_or(&[]) {
            if rpo_idx.contains_key(&s) {
                preds.entry(s).or_default().push(b);
            }
        }
    }
    let mut idom: HashMap<i32, i32> = HashMap::default();
    if let Some(&root) = rpo.first() {
        idom.insert(root, root);
    }
    let mut changed = true;
    while changed {
        changed = false;
        for &b in rpo.iter().skip(1) {
            let mut new_idom: Option<i32> = None;
            for &p in preds.get(&b).map(Vec::as_slice).unwrap_or(&[]) {
                if !idom.contains_key(&p) {
                    continue;
                }
                new_idom = Some(match new_idom {
                    None => p,
                    Some(cur) => intersect_dom(&idom, &rpo_idx, p, cur),
                });
            }
            if let Some(d) = new_idom
                && idom.get(&b).copied() != Some(d)
            {
                idom.insert(b, d);
                changed = true;
            }
        }
    }
    (rpo, rpo_idx, idom)
}

fn intersect_dom(
    idom: &HashMap<i32, i32>,
    rpo_idx: &HashMap<i32, usize>,
    mut a: i32,
    mut b: i32,
) -> i32 {
    while a != b {
        while rpo_idx[&a] > rpo_idx[&b] {
            a = idom[&a];
        }
        while rpo_idx[&b] > rpo_idx[&a] {
            b = idom[&b];
        }
    }
    a
}

pub(super) fn dominates(idom: &HashMap<i32, i32>, dom: i32, mut node: i32) -> bool {
    loop {
        if node == dom {
            return true;
        }
        let Some(&parent) = idom.get(&node) else {
            return false;
        };
        if parent == node {
            return false;
        }
        node = parent;
    }
}

fn region_handler_blocks(r: &TryRegion) -> HashSet<i32> {
    match &r.handler {
        HandlerKind::Catches(arms) => arms.iter().flat_map(|a| a.blocks.iter().copied()).collect(),
        HandlerKind::Finally(fin) => fin.blocks.clone(),
    }
}

/// Returns true if widening a `try` region from `old_try` to `cand` preserves
/// ECMA-335 nesting with respect to `other_try`: an inner (or co-located)
/// `try` never widens outside `other_try`, and `cand` never partially overlaps
/// `other_try`.
fn widening_preserves_nesting(
    old_try: &HashSet<i32>,
    cand: &HashSet<i32>,
    other_try: &HashSet<i32>,
) -> bool {
    if old_try.is_subset(other_try) {
        return cand.is_subset(other_try);
    }
    cand.is_disjoint(other_try) || cand.is_subset(other_try) || other_try.is_subset(cand)
}

/// Returns true if placing an entry dispatcher inside a multi-entry inner `try`
/// (with entering `edges` and entry blocks `inner_entries`) is sound with
/// respect to a strictly enclosing `outer_try`: either every entering
/// predecessor is already inside `outer_try`, or `outer_try` does not contain
/// the method `entry` and every external entry of `outer_try` is also in
/// `inner_entries` (so both `inner` and `outer` share the same single entry
/// dispatcher).
fn enclosing_try_allows_shared_dispatch(
    entry: i32,
    live_blocks: &HashSet<i32>,
    successors: &HashMap<i32, Vec<i32>>,
    outer_try: &HashSet<i32>,
    edges: &[(i32, i32)],
    inner_entries: &HashSet<i32>,
) -> bool {
    if edges.iter().all(|&(p, _)| outer_try.contains(&p)) {
        return true;
    }
    if outer_try.contains(&entry) {
        return false;
    }
    let outer_entries = region_entries(entry, live_blocks, successors, outer_try);
    !outer_entries.is_empty() && outer_entries.is_subset(inner_entries)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dominator_lca_and_region_entries_on_switch_dispatch() {
        // b0 -> [b2, b1], b1 -> [b2], b2 -> [b3, b4], b3 -> [b5], b4 -> [b6], b5/b6 -> [b7]
        let live: HashSet<i32> = (0..=7).collect();
        let succs: HashMap<i32, Vec<i32>> = [
            (0, vec![2, 1]),
            (1, vec![2]),
            (2, vec![3, 4]),
            (3, vec![5]),
            (4, vec![6]),
            (5, vec![7]),
            (6, vec![7]),
            (7, vec![]),
        ]
        .into_iter()
        .collect();
        let (_, rpo_idx, idom) = compute_dominators(0, &live, &succs);
        assert_eq!(intersect_dom(&idom, &rpo_idx, 5, 6), 2);
        assert!(dominates(&idom, 2, 3));
        assert!(dominates(&idom, 2, 4));
        assert!(!dominates(&idom, 2, 1));
        let try_before: HashSet<i32> = [5, 6].into_iter().collect();
        assert_eq!(
            region_entries(0, &live, &succs, &try_before),
            [5, 6].into_iter().collect()
        );
        let try_after: HashSet<i32> = [2, 3, 4, 5, 6].into_iter().collect();
        assert_eq!(
            region_entries(0, &live, &succs, &try_after),
            [2].into_iter().collect()
        );
    }

    #[test]
    fn widening_never_escapes_enclosing_try_or_partially_overlaps() {
        let inner: HashSet<i32> = [2, 3].into_iter().collect();
        let outer: HashSet<i32> = [1, 2, 3, 4].into_iter().collect();
        // Widening inner to stay within outer is allowed.
        let cand_inside: HashSet<i32> = [1, 2, 3].into_iter().collect();
        assert!(widening_preserves_nesting(&inner, &cand_inside, &outer));
        // Widening inner past outer (e.g. pulling in b0) is rejected.
        let cand_escape: HashSet<i32> = [0, 1, 2, 3].into_iter().collect();
        assert!(!widening_preserves_nesting(&inner, &cand_escape, &outer));
        // Widening a co-located try past its sibling is rejected.
        assert!(!widening_preserves_nesting(&outer, &cand_escape, &outer));
        // Partial overlap with a disjoint sibling is rejected.
        let sibling: HashSet<i32> = [4, 5].into_iter().collect();
        let cand_overlap: HashSet<i32> = [2, 3, 4].into_iter().collect();
        assert!(!widening_preserves_nesting(&inner, &cand_overlap, &sibling));
    }

    #[test]
    fn shared_dispatch_allowed_only_when_outer_entries_match_inner() {
        // b0 -> [b1, b2]; inner = {1, 2}, outer = {1, 2, 3}, b1 -> [b3], b2 -> [b3].
        let live: HashSet<i32> = [0, 1, 2, 3].into_iter().collect();
        let succs: HashMap<i32, Vec<i32>> =
            [(0, vec![1, 2]), (1, vec![3]), (2, vec![3]), (3, vec![])]
                .into_iter()
                .collect();
        let outer: HashSet<i32> = [1, 2, 3].into_iter().collect();
        let edges = vec![(0, 1), (0, 2)];
        let inner_entries: HashSet<i32> = [1, 2].into_iter().collect();
        assert!(enclosing_try_allows_shared_dispatch(
            0,
            &live,
            &succs,
            &outer,
            &edges,
            &inner_entries,
        ));
        // If b0 also jumps directly to b3 (an outer-only entry), shared dispatch is unsound.
        let mut succs_extra = succs.clone();
        succs_extra.insert(0, vec![1, 2, 3]);
        assert!(!enclosing_try_allows_shared_dispatch(
            0,
            &live,
            &succs_extra,
            &outer,
            &edges,
            &inner_entries,
        ));
        // If every entering predecessor is inside `outer`, dispatch is local to `inner`.
        let outer_with_entry: HashSet<i32> = [0, 1, 2, 3].into_iter().collect();
        assert!(enclosing_try_allows_shared_dispatch(
            0,
            &live,
            &succs,
            &outer_with_entry,
            &edges,
            &inner_entries,
        ));
        // If `outer` contains the method entry AND an entering edge comes from
        // outside `outer`, shared dispatch is unsound.
        let mut live_ext = live.clone();
        live_ext.insert(4);
        let mut succs_ext = succs.clone();
        succs_ext.insert(4, vec![1]);
        let edges_ext = vec![(0, 1), (0, 2), (4, 1)];
        assert!(!enclosing_try_allows_shared_dispatch(
            0,
            &live_ext,
            &succs_ext,
            &outer_with_entry,
            &edges_ext,
            &inner_entries,
        ));
    }
}
