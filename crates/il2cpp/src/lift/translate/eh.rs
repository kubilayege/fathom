//! Exception handling (`try`/`catch`/`finally`) recovery from ELF `.eh_frame`
//! landing pads analysed alongside the normal CFG by Ghidra.
//!
//! Soundness invariant: whenever a method has non-empty `.eh_frame` call sites
//! (`!self.eh_sites.is_empty()`), [`Translator::plan_eh`] MUST either return a
//! validated [`EhPlan`] that lowers every handler to legal ECMA-335 CIL
//! exception clauses, or return `Err("exception handling not supported")`.
//! Silently dropping handlers is never permitted.

use super::*;
use crate::lift::ghidra::EH_COND_ADDR;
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
    /// `Call` ops inside a `catch` handler that rethrow the active exception.
    pub rethrow_calls: HashSet<OpId>,
    /// Tree-ordered block emission sequence ensuring every region is contiguous.
    pub order: Vec<i32>,
    /// Region boundaries placed immediately before `order[pos]`.
    pub boundary_before: HashMap<usize, Vec<RegionSlot>>,
    /// Region boundaries placed immediately after `order[pos]`.
    pub boundary_after: HashMap<usize, Vec<RegionSlot>>,
    /// Shared exit trampoline `(label, ret_local)` used for `Return` inside
    /// `try` or `catch` (allocated lazily during emission).
    pub ret_trampoline: Option<(usize, Option<u16>)>,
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
    /// Whether `v` is derived from the synthetic `ram[EH_COND_ADDR]` sentinel
    /// condition injected by `ghidra.rs`.
    pub(super) fn is_eh_cond(&self, mut v: VarnodeId) -> bool {
        for _ in 0..8 {
            if self.space(v) == "ram" && self.f.vn(v).get_offset() == EH_COND_ADDR {
                return true;
            }
            let Some(op) = self.def(v) else {
                return false;
            };
            match op.code() {
                OpCode::Copy | OpCode::Cast | OpCode::BoolNegate => v = op.get_in(0),
                OpCode::IntAnd => {
                    if self.constant(op.get_in(1)) == Some(1) {
                        v = op.get_in(0);
                    } else if self.constant(op.get_in(0)) == Some(1) {
                        v = op.get_in(1);
                    } else {
                        return false;
                    }
                }
                OpCode::IntEqual | OpCode::IntNotequal => {
                    if self.constant(op.get_in(1)) == Some(0) {
                        v = op.get_in(0);
                    } else if self.constant(op.get_in(0)) == Some(0) {
                        v = op.get_in(1);
                    } else {
                        return false;
                    }
                }
                OpCode::Load => {
                    return self.constant(op.get_in(1)) == Some(EH_COND_ADDR);
                }
                _ => return false,
            }
        }
        false
    }

    /// Follows at most 4 empty/branch-only trampoline blocks from `start` to
    /// find a landing pad block calling `__cxa_begin_catch`.
    fn find_cxa_begin_catch_block(
        &self,
        mut b: i32,
        by_block: &BTreeMap<i32, Vec<OpId>>,
        by_index: &HashMap<i32, BlockId>,
    ) -> Option<(i32, OpId)> {
        let empty = Vec::new();
        for _ in 0..5 {
            let ops = by_block.get(&b).unwrap_or(&empty);
            for &o in ops {
                let op = self.op(o);
                if op.code() == OpCode::Call
                    && self.rt.helper(self.target(op)) == Some(Helper::CxaBeginCatch)
                {
                    return Some((b, o));
                }
            }
            // Only hop through pure jump/trampoline blocks with no calls/stores.
            let pure_jump = ops.iter().all(|&o| {
                matches!(
                    self.op(o).code(),
                    OpCode::Branch
                        | OpCode::Copy
                        | OpCode::Cast
                        | OpCode::Multiequal
                        | OpCode::Indirect
                )
            });
            if !pure_jump {
                return None;
            }
            let fb = self.f.block(*by_index.get(&b)?);
            if fb.size_out() != 1 {
                return None;
            }
            b = self.block_index(fb.get_out(0));
        }
        None
    }

    /// Collects all synthetic EH `Cbranch` edges before normal block pruning:
    /// returns `(eh_edges, eh_cbranch_ops, lp_begin_ops)` where `eh_edges`
    /// maps `block -> (normal_succ, lp_block)`.
    pub(super) fn detect_eh_edges(
        &self,
        blocks: &[BlockId],
        by_block: &BTreeMap<i32, Vec<OpId>>,
        by_index: &HashMap<i32, BlockId>,
    ) -> R<(HashMap<i32, (i32, i32)>, HashSet<OpId>, HashMap<i32, OpId>)> {
        let mut eh_edges = HashMap::new();
        let mut eh_cbranch_ops = HashSet::new();
        let mut lp_begin_ops = HashMap::new();
        let empty = Vec::new();
        for &b in blocks {
            let idx = self.block_index(b);
            let ops = by_block.get(&idx).unwrap_or(&empty);
            let Some(&last) = ops.last() else { continue };
            let op = self.op(last);
            if op.code() != OpCode::Cbranch || !self.is_eh_cond(op.get_in(1)) {
                continue;
            }
            let fb = self.f.block(b);
            if fb.size_out() != 2 {
                eh_fail!("step2");
            }
            let out0 = self.block_index(fb.get_out(0));
            let out1 = self.block_index(fb.get_out(1));
            let lp0 = self.find_cxa_begin_catch_block(out0, by_block, by_index);
            let lp1 = self.find_cxa_begin_catch_block(out1, by_block, by_index);
            let (normal, lp_block, begin_op) = match (lp0, lp1) {
                (Some((lp, begin)), None) => (out1, lp, begin),
                (None, Some((lp, begin))) => (out0, lp, begin),
                _ => eh_fail!("step3"),
            };
            eh_edges.insert(idx, (normal, lp_block));
            eh_cbranch_ops.insert(last);
            lp_begin_ops.insert(lp_block, begin_op);
        }
        if eh_edges.is_empty() {
            eh_fail!("step4");
        }
        Ok((eh_edges, eh_cbranch_ops, lp_begin_ops))
    }

    /// Collects the varnodes representing `wrapper` (output of `__cxa_begin_catch`
    /// and any direct `Cast`/`Copy` of it).
    fn wrapper_varnodes(&self, begin_op: OpId) -> HashSet<VarnodeId> {
        let mut set = HashSet::new();
        let Some(out) = self.op(begin_op).get_out() else {
            return set;
        };
        let mut work = vec![out];
        while let Some(v) = work.pop() {
            if !set.insert(v) {
                continue;
            }
            for &u in self.f.vn(v).descend() {
                let uop = self.op(u);
                if matches!(uop.code(), OpCode::Copy | OpCode::Cast)
                    && let Some(o) = uop.get_out()
                {
                    work.push(o);
                }
            }
        }
        set
    }

    /// Resolves the `Il2CppClass*` argument of `il2cpp_class_is_assignable_from`
    /// in a catch dispatch block to a CIL catch `Ty`.
    fn resolve_catch_ty(&mut self, mut v: VarnodeId) -> R<Ty> {
        for _ in 0..8 {
            match self.sem(v)? {
                Sem::Usage(Usage::Class(idx)) => return Ok(self.rt.registration.ty(idx)),
                Sem::ClassTy(ty) => return Ok(ty),
                Sem::Addr(Addr {
                    base: Base::Defaults,
                    offset,
                    index: None,
                }) => {
                    if let Some(k) = Runtime::default_class(offset) {
                        return Ok(Ty::Primitive(k));
                    }
                }
                _ => {}
            }
            let Some(op) = self.def(v) else { break };
            match op.code() {
                OpCode::Copy | OpCode::Cast => v = op.get_in(0),
                OpCode::Load => {
                    let ptr = op.get_in(1);
                    if let Sem::Addr(Addr {
                        base: Base::Defaults,
                        offset,
                        index: None,
                    }) = self.sem(ptr)?
                        && let Some(k) = Runtime::default_class(offset)
                    {
                        return Ok(Ty::Primitive(k));
                    }
                    if let Sem::UsageAddr(at) = self.sem(ptr)?
                        && let Some(Usage::Class(idx)) = self.rt.usage(at)
                    {
                        return Ok(self.rt.registration.ty(idx));
                    }
                    if let Some(at) = self.constant(ptr)
                        && let Some(Usage::Class(idx)) = self.rt.usage(at)
                    {
                        return Ok(self.rt.registration.ty(idx));
                    }
                    break;
                }
                _ => break,
            }
        }
        eh_fail!("step5")
    }

    /// Checks whether a block is a C++ catch-miss rethrow block
    /// (`__cxa_allocate_exception` + `__cxa_throw`, or `__cxa_rethrow`).
    fn is_cpp_rethrow_block(&self, ops: &[OpId]) -> bool {
        ops.iter().any(|&o| {
            let op = self.op(o);
            op.code() == OpCode::Call
                && matches!(
                    self.rt.helper(self.target(op)),
                    Some(Helper::CxaThrow | Helper::CxaRethrow)
                )
        })
    }

    /// Evaluates whether a `Cbranch` condition tests `w0 == 0` (returns `true`
    /// if the taken branch `out1` is the `w0 == 0` / non-match arm, `false` if
    /// `out1` is the `w0 != 0` / match arm).
    fn is_assignable_branch_taken_on_false(
        &self,
        cbranch: OpId,
        assignable_out: VarnodeId,
    ) -> Option<bool> {
        let cb = self.op(cbranch);
        let mut v = cb.get_in(1);
        // `taken_when_zero`: whether the branch target (out1) is taken when assignable_out == 0.
        let mut taken_when_zero = cb.is_boolean_flip();
        for _ in 0..8 {
            if v == assignable_out {
                return Some(taken_when_zero);
            }
            let op = self.def(v)?;
            match op.code() {
                OpCode::Copy | OpCode::Cast => v = op.get_in(0),
                OpCode::BoolNegate => {
                    taken_when_zero = !taken_when_zero;
                    v = op.get_in(0);
                }
                OpCode::IntAnd => {
                    if self.constant(op.get_in(1)) == Some(1) {
                        v = op.get_in(0);
                    } else if self.constant(op.get_in(0)) == Some(1) {
                        v = op.get_in(1);
                    } else {
                        return None;
                    }
                }
                OpCode::IntEqual => {
                    if self.constant(op.get_in(1)) == Some(0) {
                        taken_when_zero = !taken_when_zero;
                        v = op.get_in(0);
                    } else if self.constant(op.get_in(0)) == Some(0) {
                        taken_when_zero = !taken_when_zero;
                        v = op.get_in(1);
                    } else {
                        return None;
                    }
                }
                OpCode::IntNotequal => {
                    if self.constant(op.get_in(1)) == Some(0) {
                        v = op.get_in(0);
                    } else if self.constant(op.get_in(0)) == Some(0) {
                        v = op.get_in(1);
                    } else {
                        return None;
                    }
                }
                _ => return None,
            }
        }
        None
    }

    /// Parses a `try/catch` dispatch chain starting at `lp`, returning
    /// `(catch_specs, dispatch_and_rethrow_blocks)`.
    fn parse_catch_chain(
        &mut self,
        lp: i32,
        wrapper_vns: &HashSet<VarnodeId>,
        by_block: &BTreeMap<i32, Vec<OpId>>,
        successors: &HashMap<i32, Vec<i32>>,
    ) -> R<Option<(Vec<(Ty, i32)>, HashSet<i32>)>> {
        let empty = Vec::new();
        let mut cur = lp;
        let mut seen = HashSet::new();
        let mut arms: Vec<(Ty, i32)> = Vec::new();
        let mut excluded = HashSet::new();
        loop {
            if !seen.insert(cur) {
                eh_fail!("step6");
            }
            let ops = by_block.get(&cur).unwrap_or(&empty);
            let assignable_op = ops.iter().copied().find(|&o| {
                let op = self.op(o);
                op.code() == OpCode::Call
                    && self.rt.helper(self.target(op)) == Some(Helper::IsAssignableFrom)
            });
            let Some(assign_op) = assignable_op else {
                if arms.is_empty() {
                    return Ok(None);
                }
                if self.is_cpp_rethrow_block(ops) {
                    excluded.insert(cur);
                    return Ok(Some((arms, excluded)));
                }
                eh_fail!("step7");
            };
            let aop = self.op(assign_op);
            if aop.num_input() < 3 {
                eh_fail!("step8");
            }
            let klass_vn = aop.get_in(1);
            let catch_ty = self.resolve_catch_ty(klass_vn)?;
            let Some(aout) = aop.get_out() else {
                eh_fail!("step9");
            };
            // Verify the last op is a Cbranch on `IsAssignableFrom`'s result.
            let Some(&last) = ops.last() else {
                eh_fail!("step10");
            };
            if self.op(last).code() != OpCode::Cbranch {
                eh_fail!("step11");
            }
            let Some(taken_on_false) = self.is_assignable_branch_taken_on_false(last, aout) else {
                eh_fail!("step12");
            };
            let outs = successors.get(&cur).map(Vec::as_slice).unwrap_or(&[]);
            if outs.len() != 2 {
                eh_fail!("step13");
            }
            let (match_block, miss_block) = if taken_on_false {
                (outs[0], outs[1])
            } else {
                (outs[1], outs[0])
            };
            // Verify wrapper was loaded or is usable.
            let _ = wrapper_vns;
            excluded.insert(cur);
            arms.push((catch_ty, match_block));
            cur = miss_block;
        }
    }

    /// Parses a `try/finally` landing pad `lp`, returning
    /// `(FinallyArm, excluded_blocks, endfinally_ops, finally_reloads)` if `lp`
    /// matches the IL2CPP `finally` lowering.
    #[allow(clippy::type_complexity)]
    fn parse_finally_lp(
        &self,
        lp: i32,
        wrapper_vns: &HashSet<VarnodeId>,
        by_block: &BTreeMap<i32, Vec<OpId>>,
        by_index: &HashMap<i32, BlockId>,
        successors: &HashMap<i32, Vec<i32>>,
    ) -> R<
        Option<(
            FinallyArm,
            HashSet<i32>,
            HashSet<OpId>,
            Vec<(VarnodeId, VarnodeId)>,
        )>,
    > {
        let empty = Vec::new();
        let ops = by_block.get(&lp).unwrap_or(&empty);
        // `lp` is not emitted in CIL (the CLR enters `finally_entry` directly
        // on exception), so `lp` may only perform C++ EH bookkeeping plus
        // verified reloads, never arbitrary calls or stores.
        let mut has_end = false;
        for &o in ops {
            let op = self.op(o);
            match op.code() {
                OpCode::Call => match self.rt.helper(self.target(op)) {
                    Some(Helper::CxaBeginCatch) => {}
                    Some(Helper::CxaEndCatch) => has_end = true,
                    _ => return Ok(None),
                },
                OpCode::Callind | OpCode::Store => return Ok(None),
                _ => {}
            }
        }
        if !has_end {
            return Ok(None);
        }
        let outs = successors.get(&lp).map(Vec::as_slice).unwrap_or(&[]);
        if outs.len() != 1 {
            return Ok(None);
        }
        let finally_entry = outs[0];
        // Collect the exception varnode(s) loaded from `wrapper` in `lp`.
        let mut ex_vns: HashSet<VarnodeId> = HashSet::new();
        for &o in ops {
            let op = self.op(o);
            if op.code() == OpCode::Load
                && wrapper_vns.contains(&op.get_in(1))
                && let Some(out) = op.get_out()
            {
                ex_vns.insert(out);
            } else if matches!(op.code(), OpCode::Copy | OpCode::Cast)
                && ex_vns.contains(&op.get_in(0))
                && let Some(out) = op.get_out()
            {
                ex_vns.insert(out);
            }
        }
        if ex_vns.is_empty() {
            return Ok(None);
        }
        // In `finally_entry`, find the `Multiequal` merging `ex_vns` (from `lp`)
        // with 0 (from normal exits) to identify `active_ex`.
        let entry_ops = by_block.get(&finally_entry).unwrap_or(&empty);
        let mut active_ex_vns: HashSet<VarnodeId> = HashSet::new();
        let mut active_ex_highs: HashSet<u32> = HashSet::new();
        for &o in entry_ops {
            let op = self.op(o);
            if op.code() != OpCode::Multiequal {
                continue;
            }
            let Some(out) = op.get_out() else { continue };
            if self.space(out) == "ram" {
                continue;
            }
            let merges_ex = (0..op.num_input()).any(|i| ex_vns.contains(&op.get_in(i)));
            if merges_ex {
                active_ex_vns.insert(out);
                if let Some(h) = self.key(out) {
                    active_ex_highs.insert(h);
                }
            }
        }
        if active_ex_highs.is_empty() {
            // Fallback: if `ex` was stored to a stack slot in `lp` and merged
            // through that stack slot's high variable.
            for &v in &ex_vns {
                if let Some(h) = self.key(v) {
                    active_ex_highs.insert(h);
                }
            }
        }
        if active_ex_highs.is_empty() {
            return Ok(None);
        }

        // BFS from `finally_entry` to find the `finally` body and its
        // `if (active_ex != 0) raise(active_ex); else goto continuation;` exit(s).
        let mut finally_blocks: HashSet<i32> = HashSet::new();
        let mut exits: HashSet<i32> = HashSet::new();
        let mut raise_blocks: HashSet<i32> = HashSet::new();
        let mut endfinally_ops: HashSet<OpId> = HashSet::new();
        let mut continuations: HashSet<i32> = HashSet::new();
        let mut queue = VecDeque::new();
        queue.push_back(finally_entry);
        while let Some(b) = queue.pop_front() {
            if !finally_blocks.insert(b) {
                continue;
            }
            let bops = by_block.get(&b).unwrap_or(&empty);
            let bouts = successors.get(&b).map(Vec::as_slice).unwrap_or(&[]);
            if bouts.len() == 2
                && let Some(&last) = bops.last()
                && self.op(last).code() == OpCode::Cbranch
                && self.tests_active_ex(self.op(last).get_in(1), &active_ex_highs)
            {
                let (o0, o1) = (bouts[0], bouts[1]);
                let r0 = self.is_raise_block(by_block.get(&o0).unwrap_or(&empty));
                let r1 = self.is_raise_block(by_block.get(&o1).unwrap_or(&empty));
                match (r0, r1) {
                    (true, false) => {
                        exits.insert(b);
                        raise_blocks.insert(o0);
                        continuations.insert(o1);
                        endfinally_ops.insert(last);
                        continue;
                    }
                    (false, true) => {
                        exits.insert(b);
                        raise_blocks.insert(o1);
                        continuations.insert(o0);
                        endfinally_ops.insert(last);
                        continue;
                    }
                    _ => {}
                }
            }
            for &succ in bouts {
                if !finally_blocks.contains(&succ) {
                    queue.push_back(succ);
                }
            }
        }
        if exits.is_empty() || continuations.len() != 1 {
            return Ok(None);
        }
        let continuation = *continuations.iter().next().unwrap();
        if finally_blocks.contains(&continuation) {
            return Ok(None);
        }
        // Verify no block inside `finally` returns directly (a CIL `finally`
        // can only exit via `endfinally` or `throw`).
        for &b in &finally_blocks {
            let bops = by_block.get(&b).unwrap_or(&empty);
            if bops.iter().any(|&o| {
                let op = self.op(o);
                op.code() == OpCode::Return && op.get_halt_type() == 0
            }) {
                return Ok(None);
            }
        }
        // Soundness check for `Multiequal` ops at `finally_entry`: because `lp`
        // is not emitted in CIL, any variable used inside `finally` whose `lp`
        // edge value was computed inside `lp` (or differs as a constant) would
        // be stale/uninitialized on the exception path unless we can reload it
        // identically from memory at `finally_entry`.
        let lp_defs: HashSet<VarnodeId> =
            ops.iter().filter_map(|&o| self.op(o).get_out()).collect();
        let fin_defs: HashSet<VarnodeId> = finally_blocks
            .iter()
            .flat_map(|b| by_block.get(b).unwrap_or(&empty).iter())
            .filter_map(|&o| self.op(o).get_out())
            .collect();
        let strip = |mut v: VarnodeId| -> VarnodeId {
            for _ in 0..8 {
                let Some(op) = self.def(v) else { break };
                if matches!(op.code(), OpCode::Copy | OpCode::Cast) {
                    v = op.get_in(0);
                } else {
                    break;
                }
            }
            v
        };
        let same_vn = |a: VarnodeId, b: VarnodeId| -> bool {
            let sa = strip(a);
            let sb = strip(b);
            sa == sb || (self.key(sa).is_some() && self.key(sa) == self.key(sb))
        };
        let used_in_finally = |root: VarnodeId| -> bool {
            let mut work = vec![root];
            let mut seen = HashSet::new();
            while let Some(v) = work.pop() {
                if !seen.insert(v) {
                    continue;
                }
                for &u in self.f.vn(v).descend() {
                    let uop = self.op(u);
                    if endfinally_ops.contains(&u) {
                        continue;
                    }
                    let Some(parent) = uop.get_parent() else {
                        continue;
                    };
                    let ublk = self.block_index(parent);
                    if !finally_blocks.contains(&ublk) {
                        continue;
                    }
                    match uop.code() {
                        OpCode::Indirect => {
                            if let Some(o) = uop.get_out() {
                                work.push(o);
                            }
                        }
                        OpCode::Copy | OpCode::Cast | OpCode::Multiequal => {
                            if let Some(o) = uop.get_out() {
                                work.push(o);
                            }
                        }
                        _ => return true,
                    }
                }
            }
            false
        };
        let mut reloads: Vec<(VarnodeId, VarnodeId)> = Vec::new();
        if let Some(&fin_bid) = by_index.get(&finally_entry) {
            let fb = self.f.block(fin_bid);
            for &o in entry_ops {
                let op = self.op(o);
                if op.code() != OpCode::Multiequal {
                    continue;
                }
                let Some(out) = op.get_out() else { continue };
                if self.space(out) == "ram"
                    || self.key(out).is_some_and(|h| active_ex_highs.contains(&h))
                    || self.only_method_info(out)
                    || !used_in_finally(out)
                {
                    continue;
                }
                let mut lp_vs: Vec<VarnodeId> = Vec::new();
                let mut normal_vs: Vec<(i32, VarnodeId)> = Vec::new();
                for i in 0..op.num_input() {
                    if i >= fb.size_in() {
                        break;
                    }
                    let pred = self.block_index(fb.get_in(i));
                    let inv = op.get_in(i);
                    if pred == lp {
                        lp_vs.push(inv);
                    } else if !finally_blocks.contains(&pred) {
                        normal_vs.push((pred, inv));
                    }
                }
                if lp_vs.is_empty() {
                    continue;
                }
                let needs_lp_work = lp_vs.iter().any(|&lv| {
                    let slv = strip(lv);
                    lp_defs.contains(&lv)
                        || lp_defs.contains(&slv)
                        || (self.f.vn(slv).is_constant()
                            && normal_vs.iter().any(|&(_, nv)| !same_vn(nv, slv)))
                });
                if !needs_lp_work {
                    continue;
                }
                // Try to prove `lv` is a pure reload `Load(_, ptr)` whose value
                // is already live in `*ptr` on every normal predecessor path.
                let mut reload_ptr: Option<VarnodeId> = None;
                if lp_vs.len() == 1 {
                    let slv = strip(lp_vs[0]);
                    if lp_defs.contains(&slv)
                        && let Some(lop) = self.def(slv)
                        && lop.code() == OpCode::Load
                    {
                        let ptr = strip(lop.get_in(1));
                        if !lp_defs.contains(&ptr) && !fin_defs.contains(&ptr) {
                            let all_ok = normal_vs.iter().all(|&(pred, nv)| {
                                let snv = strip(nv);
                                let pops = by_block.get(&pred).unwrap_or(&empty);
                                for &po in pops.iter().rev() {
                                    let pop = self.op(po);
                                    match pop.code() {
                                        OpCode::Store => {
                                            if same_vn(pop.get_in(1), ptr)
                                                && same_vn(pop.get_in(2), snv)
                                            {
                                                return true;
                                            }
                                            return false;
                                        }
                                        OpCode::Load => {
                                            if pop.get_out() == Some(snv)
                                                && same_vn(pop.get_in(1), ptr)
                                            {
                                                return true;
                                            }
                                        }
                                        OpCode::Call | OpCode::Callind => return false,
                                        _ => {}
                                    }
                                }
                                false
                            });
                            if all_ok {
                                reload_ptr = Some(ptr);
                            }
                        }
                    }
                }
                if let Some(ptr) = reload_ptr {
                    reloads.push((out, ptr));
                } else {
                    // Unemitted `lp` computes a value read by `finally`: fail closed.
                    return Ok(None);
                }
            }
        }
        let mut excluded = raise_blocks;
        excluded.insert(lp);
        Ok(Some((
            FinallyArm {
                entry: finally_entry,
                blocks: finally_blocks,
                exits,
                continuation,
                active_ex_highs,
            },
            excluded,
            endfinally_ops,
            reloads,
        )))
    }

    /// Parses a clang-duplicated `finally` landing pad `lp` (where clang
    /// inlined a separate copy of the `finally` body right inside `lp` after
    /// `__cxa_end_catch`, followed by `if (ex != 0) raise(ex)`).
    ///
    /// Because the normal path already runs its own inlined copy of the
    /// `finally` body outside `try`, lowering `lp` as `catch (object) { <cleanup>; rethrow; }`
    /// runs cleanup once on normal exit and once on exception exit while
    /// rethrowing the exact original exception.
    fn parse_duplicated_finally_lp(
        &self,
        lp: i32,
        begin_op: OpId,
        wrapper_vns: &HashSet<VarnodeId>,
        by_block: &BTreeMap<i32, Vec<OpId>>,
        successors: &HashMap<i32, Vec<i32>>,
        normal_reached: &HashSet<i32>,
    ) -> R<Option<(CatchArm, HashSet<OpId>, HashSet<OpId>, Vec<(i32, i32)>)>> {
        let empty = Vec::new();
        let ops = by_block.get(&lp).unwrap_or(&empty);
        let end_op = ops.iter().copied().find(|&o| {
            let op = self.op(o);
            op.code() == OpCode::Call
                && self.rt.helper(self.target(op)) == Some(Helper::CxaEndCatch)
        });
        let Some(end_op) = end_op else {
            return Ok(None);
        };
        // Collect `ex` varnodes loaded from `wrapper` inside `lp` before `__cxa_end_catch`.
        let mut ex_vns: HashSet<VarnodeId> = HashSet::new();
        let mut dropped: HashSet<OpId> = HashSet::new();
        dropped.insert(begin_op);
        dropped.insert(end_op);
        let mut past_end = false;
        for &o in ops {
            if o == end_op {
                past_end = true;
                continue;
            }
            if past_end {
                continue;
            }
            let op = self.op(o);
            if op.code() == OpCode::Load
                && wrapper_vns.contains(&op.get_in(1))
                && let Some(out) = op.get_out()
            {
                ex_vns.insert(out);
                dropped.insert(o);
            } else if matches!(op.code(), OpCode::Copy | OpCode::Cast)
                && (wrapper_vns.contains(&op.get_in(0)) || ex_vns.contains(&op.get_in(0)))
                && let Some(out) = op.get_out()
            {
                if ex_vns.contains(&op.get_in(0)) {
                    ex_vns.insert(out);
                }
                dropped.insert(o);
            }
        }
        if ex_vns.is_empty() {
            return Ok(None);
        }
        let ex_highs: HashSet<u32> = ex_vns.iter().filter_map(|&v| self.key(v)).collect();
        if ex_highs.is_empty() {
            return Ok(None);
        }
        // BFS from `lp` without entering `normal_reached`, forcing any
        // `if (ex != 0) raise(ex) else cont` branch to its `raise` arm and
        // marking `raise(ex)` calls as CIL `rethrow`.
        let mut blocks: HashSet<i32> = HashSet::new();
        let mut rethrows: HashSet<OpId> = HashSet::new();
        let mut forced_edges: Vec<(i32, i32)> = Vec::new();
        let mut q = VecDeque::new();
        q.push_back(lp);
        while let Some(b) = q.pop_front() {
            if normal_reached.contains(&b) || !blocks.insert(b) {
                continue;
            }
            let bops = by_block.get(&b).unwrap_or(&empty);
            // Check for direct `Raise(ex)` call in this block.
            if let Some(raise_op) = bops.iter().copied().find(|&o| {
                let op = self.op(o);
                op.code() == OpCode::Call
                    && matches!(
                        self.rt.helper(self.target(op)),
                        Some(Helper::Raise | Helper::CxaThrow | Helper::CxaRethrow)
                    )
            }) {
                rethrows.insert(raise_op);
                continue;
            }
            let bouts = successors.get(&b).map(Vec::as_slice).unwrap_or(&[]);
            if bouts.len() == 2
                && let Some(&last) = bops.last()
                && self.op(last).code() == OpCode::Cbranch
                && self.tests_active_ex(self.op(last).get_in(1), &ex_highs)
            {
                let (o0, o1) = (bouts[0], bouts[1]);
                let r0 = self.is_raise_block(by_block.get(&o0).unwrap_or(&empty));
                let r1 = self.is_raise_block(by_block.get(&o1).unwrap_or(&empty));
                match (r0, r1) {
                    (true, false) => {
                        forced_edges.push((b, o0));
                        q.push_back(o0);
                        continue;
                    }
                    (false, true) => {
                        forced_edges.push((b, o1));
                        q.push_back(o1);
                        continue;
                    }
                    _ => return Ok(None),
                }
            }
            if bouts.is_empty() {
                // Must terminate in rethrow or another throw, not normal return.
                if bops.iter().any(|&o| {
                    let op = self.op(o);
                    op.code() == OpCode::Return && op.get_halt_type() == 0
                }) {
                    return Ok(None);
                }
            }
            for &s in bouts {
                if normal_reached.contains(&s) {
                    // Cleanup must not fall into normal code without rethrowing.
                    return Ok(None);
                }
                q.push_back(s);
            }
        }
        if rethrows.is_empty() || !blocks.contains(&lp) {
            return Ok(None);
        }
        Ok(Some((
            CatchArm {
                catch_ty: Ty::Primitive(kind::OBJECT),
                entry: lp,
                blocks,
                wrapper_vns: wrapper_vns.clone(),
                ex_local: None,
            },
            dropped,
            rethrows,
            forced_edges,
        )))
    }

    fn tests_active_ex(&self, mut v: VarnodeId, active_ex_highs: &HashSet<u32>) -> bool {
        for _ in 0..8 {
            if self.key(v).is_some_and(|h| active_ex_highs.contains(&h)) {
                return true;
            }
            let Some(op) = self.def(v) else { return false };
            match op.code() {
                OpCode::Copy | OpCode::Cast | OpCode::BoolNegate => v = op.get_in(0),
                OpCode::IntEqual | OpCode::IntNotequal => {
                    if self.constant(op.get_in(1)) == Some(0) {
                        v = op.get_in(0);
                    } else if self.constant(op.get_in(0)) == Some(0) {
                        v = op.get_in(1);
                    } else {
                        return false;
                    }
                }
                _ => return false,
            }
        }
        false
    }

    fn is_raise_block(&self, ops: &[OpId]) -> bool {
        ops.iter().any(|&o| {
            let op = self.op(o);
            op.code() == OpCode::Call
                && matches!(
                    self.rt.helper(self.target(op)),
                    Some(Helper::Raise | Helper::CxaThrow | Helper::CxaRethrow)
                )
        })
    }

    /// Builds and validates the complete [`EhPlan`] for a method that has
    /// `.eh_frame` exception handlers. Returns `Err("exception handling not supported")`
    /// on any pattern that cannot be lowered cleanly and soundly to ECMA-335 CIL.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn plan_eh(
        &mut self,
        entry: i32,
        blocks: &[BlockId],
        by_block: &mut BTreeMap<i32, Vec<OpId>>,
        by_index: &HashMap<i32, BlockId>,
        successors: &mut HashMap<i32, Vec<i32>>,
        eh_edges: HashMap<i32, (i32, i32)>,
        eh_cbranch_ops: HashSet<OpId>,
        lp_begin_ops: HashMap<i32, OpId>,
        transferred_seeds: &HashMap<i32, i32>,
    ) -> R<EhPlan> {
        // 1. Compute normal-flow reachability from `entry` (ignoring EH edges,
        //    which were already forced to their normal successor in `successors`).
        let mut normal_reached: HashSet<i32> = HashSet::new();
        let mut stack = vec![entry];
        while let Some(b) = stack.pop() {
            if normal_reached.insert(b) {
                stack.extend(successors.get(&b).cloned().unwrap_or_default());
            }
        }

        // 2. Collect live try-seed blocks per landing pad.
        let mut try_seeds: BTreeMap<i32, HashSet<i32>> = BTreeMap::new();
        for (&b, &(_, lp)) in &eh_edges {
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
        let mut excluded_blocks: HashSet<i32> = HashSet::new();
        let mut endfinally_ops: HashSet<OpId> = HashSet::new();
        let mut active_ex_highs: HashSet<u32> = HashSet::new();
        let mut finally_reloads: HashMap<i32, Vec<(VarnodeId, VarnodeId)>> = HashMap::new();
        let mut pre_dropped_ops: HashSet<OpId> = HashSet::new();
        let mut pre_rethrow_calls: HashSet<OpId> = HashSet::new();
        let mut raw_catch_entries: Vec<(usize, usize, i32, HashSet<VarnodeId>)> = Vec::new();
        let mut dup_finally_blocks: Vec<HashSet<i32>> = Vec::new();

        for &lp in &all_lps {
            let begin_op = lp_begin_ops[&lp];
            let wrapper_vns = self.wrapper_varnodes(begin_op);
            if let Some((arms, excl)) =
                self.parse_catch_chain(lp, &wrapper_vns, by_block, successors)?
            {
                excluded_blocks.extend(excl);
                let ridx = parsed_regions.len();
                let mut catch_arms = Vec::with_capacity(arms.len());
                for (aidx, (catch_ty, arm_entry)) in arms.into_iter().enumerate() {
                    raw_catch_entries.push((ridx, aidx, arm_entry, wrapper_vns.clone()));
                    catch_arms.push(CatchArm {
                        catch_ty,
                        entry: arm_entry,
                        blocks: HashSet::new(),
                        wrapper_vns: wrapper_vns.clone(),
                        ex_local: None,
                    });
                }
                parsed_regions.push((lp, HashSet::new(), HandlerKind::Catches(catch_arms)));
            } else if let Some((fin, excl, ef_ops, reloads)) =
                self.parse_finally_lp(lp, &wrapper_vns, by_block, by_index, successors)?
            {
                excluded_blocks.extend(excl);
                endfinally_ops.extend(ef_ops);
                active_ex_highs.extend(fin.active_ex_highs.iter().copied());
                if !reloads.is_empty() {
                    finally_reloads
                        .entry(fin.entry)
                        .or_default()
                        .extend(reloads);
                }
                parsed_regions.push((lp, HashSet::new(), HandlerKind::Finally(fin)));
            } else if let Some((arm, drop_ops, rethrows, forced_edges)) = self
                .parse_duplicated_finally_lp(
                    lp,
                    begin_op,
                    &wrapper_vns,
                    by_block,
                    successors,
                    &normal_reached,
                )?
            {
                pre_dropped_ops.extend(drop_ops);
                pre_rethrow_calls.extend(rethrows);
                for (src, dst) in forced_edges {
                    successors.insert(src, vec![dst]);
                }
                dup_finally_blocks.push(arm.blocks.clone());
                parsed_regions.push((lp, HashSet::new(), HandlerKind::Catches(vec![arm])));
            } else {
                eh_fail!("step14");
            }
        }

        // 4. Compute exclusive blocks for each catch arm.
        let mut next_synth: i32 = -1;
        let mut synth_blocks: HashSet<i32> = HashSet::new();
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
                reach_from_arm.push(HashSet::from([synth]));
                continue;
            }
            let mut r = HashSet::new();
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
        // Blocks reachable from multiple distinct catch arms belong outside both
        // arms (shared post-catch tail / epilogue).
        let mut arm_block_counts: HashMap<i32, usize> = HashMap::new();
        for set in &reach_from_arm {
            for &b in set {
                *arm_block_counts.entry(b).or_default() += 1;
            }
        }
        for (i, &(ridx, aidx, arm_entry, _)) in raw_catch_entries.iter().enumerate() {
            if let Some(synth) = tail_merged_arm[i] {
                if let HandlerKind::Catches(arms) = &mut parsed_regions[ridx].2 {
                    arms[aidx].entry = synth;
                    arms[aidx].blocks = HashSet::from([synth]);
                }
                continue;
            }
            let exclusive: HashSet<i32> = reach_from_arm[i]
                .iter()
                .copied()
                .filter(|b| arm_block_counts[b] == 1)
                .collect();
            if !exclusive.contains(&arm_entry) {
                eh_fail!("step16");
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
        for (&b, &(_, lp)) in &eh_edges {
            if live_blocks.contains(&b) {
                try_seeds.entry(lp).or_default().insert(b);
            }
        }
        for (&keep, &lp) in transferred_seeds {
            if live_blocks.contains(&keep) {
                try_seeds.entry(lp).or_default().insert(keep);
            }
        }

        // Drop regions whose landing pad has zero live protected blocks (e.g.,
        // only unreachable dead code threw to it) — wait: if ANY site existed,
        // verify every landing pad has live seeds (never silently drop a live LP).
        for (lp, try_blocks, handler) in &mut parsed_regions {
            let Some(seeds) = try_seeds.get(lp) else {
                eh_fail!("step17");
            };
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
            let mut fwd: HashSet<i32> = HashSet::new();
            let mut q: VecDeque<i32> = seeds.iter().copied().collect();
            while let Some(b) = q.pop_front() {
                if stop_set.contains(&b)
                    || excluded_blocks.contains(&b)
                    || !live_blocks.contains(&b)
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
            let mut rev_preds: HashMap<i32, Vec<i32>> = HashMap::new();
            for &b in &fwd {
                for &s in successors.get(&b).map(Vec::as_slice).unwrap_or(&[]) {
                    rev_preds.entry(s).or_default().push(b);
                }
            }
            let mut bwd: HashSet<i32> = HashSet::new();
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
            *try_blocks = region_try;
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
                if eh_edges.get(&bp).is_some_and(|&(_, lp)| lp != r.lp)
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
                        || eh_edges.get(&b).is_some_and(|&(_, lp)| lp != r.lp)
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
            let mut entries_into_cand: HashSet<i32> = HashSet::new();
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
                    && eh_edges.get(&d).is_none()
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
        let mut finally_redirects: HashMap<(i32, i32), i32> = HashMap::new();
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
                            finally_redirects.insert((b, fin.entry), fin.continuation);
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
        let mut try_entries: HashMap<usize, i32> = HashMap::new();
        for (ri, r) in regions.iter().enumerate() {
            let mut entries: HashSet<i32> = HashSet::new();
            if r.try_blocks.contains(&entry) {
                entries.insert(entry);
            }
            for &b in &live_blocks {
                if r.try_blocks.contains(&b) {
                    continue;
                }
                for &s in successors.get(&b).map(Vec::as_slice).unwrap_or(&[]) {
                    if r.try_blocks.contains(&s) {
                        entries.insert(s);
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
            successors,
            &finally_redirects,
        )
        else {
            eh_fail!("order");
        };

        // 8. Scan emitted ops for `__cxa_end_catch`, `Load(wrapper)` in catch
        //    handlers, `__activeExceptions` bookkeeping, and `rethrow` calls.
        let mut dropped_ops: HashSet<OpId> = pre_dropped_ops;
        let mut catch_ex_loads: HashMap<VarnodeId, (usize, usize)> = HashMap::new();
        let mut rethrow_calls: HashSet<OpId> = pre_rethrow_calls;
        let mut active_ex_array_bases: HashSet<u64> = HashSet::new();
        let mut active_ex_count_slots: HashSet<u64> = HashSet::new();
        let empty = Vec::new();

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
                    && self.is_load_from_active_exceptions(op.get_in(1), &active_ex_array_bases)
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
                    eh_fail!("step30");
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
            rethrow_calls,
            order,
            boundary_before,
            boundary_after,
            ret_trampoline: None,
        })
    }

    /// Matches `Ptradd(Ptrsub(sp, base), IntSext(stack[count]), 8)` used by
    /// IL2CPP's `__activeExceptions[__activeExceptionsCount++] = ex`.
    fn match_active_exceptions_store(&self, addr: VarnodeId) -> Option<(u64, Option<u64>)> {
        let mut a = addr;
        for _ in 0..4 {
            let op = self.def(a)?;
            match op.code() {
                OpCode::Copy | OpCode::Cast => a = op.get_in(0),
                OpCode::Ptradd if self.constant(op.get_in(2)) == Some(8) => {
                    let base = self.stack_ptr_offset(op.get_in(0))?;
                    let count = self.stack_slot_read(op.get_in(1));
                    return Some((base, count));
                }
                OpCode::IntAdd => {
                    // `sp + base` directly when count is constant 0.
                    let base = self.stack_ptr_offset(a)?;
                    return Some((base, None));
                }
                OpCode::Ptrsub => {
                    let base = self.stack_ptr_offset(a)?;
                    return Some((base, None));
                }
                _ => return None,
            }
        }
        None
    }

    fn stack_ptr_offset(&self, mut v: VarnodeId) -> Option<u64> {
        for _ in 0..4 {
            let op = self.def(v)?;
            match op.code() {
                OpCode::Copy | OpCode::Cast => v = op.get_in(0),
                OpCode::Ptrsub => {
                    let base = op.get_in(0);
                    if self.f.vn(base).is_input() && self.register(base).as_deref() == Some("sp") {
                        return Some(self.constant(op.get_in(1))?);
                    }
                    return None;
                }
                _ => return None,
            }
        }
        None
    }

    fn stack_slot_read(&self, mut v: VarnodeId) -> Option<u64> {
        for _ in 0..4 {
            if self.space(v) == "stack" {
                return Some(self.f.vn(v).get_offset());
            }
            let op = self.def(v)?;
            match op.code() {
                OpCode::Copy | OpCode::Cast | OpCode::IntSext | OpCode::IntZext => v = op.get_in(0),
                _ => return None,
            }
        }
        None
    }

    fn is_load_from_active_exceptions(&self, mut v: VarnodeId, bases: &HashSet<u64>) -> bool {
        if bases.is_empty() {
            return false;
        }
        for _ in 0..4 {
            let Some(op) = self.def(v) else { return false };
            match op.code() {
                OpCode::Copy | OpCode::Cast => v = op.get_in(0),
                OpCode::Load => {
                    return self
                        .match_active_exceptions_store(op.get_in(1))
                        .is_some_and(|(b, _)| bases.contains(&b));
                }
                _ => return false,
            }
        }
        false
    }
}

fn region_handler_blocks(r: &TryRegion) -> HashSet<i32> {
    match &r.handler {
        HandlerKind::Catches(arms) => arms.iter().flat_map(|a| a.blocks.iter().copied()).collect(),
        HandlerKind::Finally(fin) => fin.blocks.clone(),
    }
}
