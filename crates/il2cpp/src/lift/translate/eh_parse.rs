//! Landing-pad, catch-chain, and finally-dispatch pattern parsers for ELF EH recovery.

use super::eh::*;
use super::*;
use std::collections::{BTreeMap, VecDeque};

/// A value fixed for the whole method body (see `invariant_behind`).
#[derive(Clone, PartialEq, Debug)]
pub(super) enum Invariant {
    Usage(Usage),
    UsageAddr(u64),
    StackAddr(u64),
}

macro_rules! eh_fail {
    ($tag:expr) => {
        if std::env::var_os("FATHOM_LIFT_DEBUG").is_some() {
            return Err(format!("exception handling not supported ({})", $tag));
        } else {
            return Err("exception handling not supported".into());
        }
    };
}

impl<'x, 'e, 'a, 'r> Translator<'x, 'e, 'a, 'r> {
    /// Collects the varnodes representing `wrapper` (output of `__cxa_begin_catch`
    /// and any direct `Cast`/`Copy` of it).
    pub(super) fn wrapper_varnodes(&self, begin_op: OpId) -> HashSet<VarnodeId> {
        let mut set = HashSet::default();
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

    /// Whether `v` is the exception a C++ catch clause read from what it
    /// caught.
    pub(super) fn is_caught_exception(&self, v: VarnodeId) -> bool {
        let Some(load) = self.def(v) else {
            return false;
        };
        if load.code() != OpCode::Load {
            return false;
        }
        let mut at = load.get_in(1);
        for _ in 0..4 {
            let Some(op) = self.def(at) else {
                return false;
            };
            match op.code() {
                OpCode::Copy | OpCode::Cast => at = op.get_in(0),
                OpCode::Call => {
                    return self.rt.helper(self.target(op)) == Some(Helper::CxaBeginCatch);
                }
                _ => return false,
            }
        }
        false
    }

    /// Resolves the `Il2CppClass*` argument of `il2cpp_class_is_assignable_from`
    /// in a catch dispatch block to a CIL catch `Ty`.
    pub(super) fn resolve_catch_ty(&mut self, mut v: VarnodeId) -> R<Ty> {
        for _ in 0..8 {
            match self.sem(v)? {
                Sem::Usage(Usage::Class(idx)) => return Ok(self.rt.registration.ty(idx)),
                Sem::ClassTy(ty) => return Ok(ty),
                Sem::Addr(Addr {
                    base: Base::Defaults,
                    offset,
                    index: None,
                }) => {
                    if let Some(k) = self.rt.default_class(offset) {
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
                        && let Some(k) = self.rt.default_class(offset)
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
    pub(super) fn is_cpp_rethrow_block(&self, ops: &[OpId]) -> bool {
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
    pub(super) fn is_assignable_branch_taken_on_false(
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
    /// `(catch_specs, dispatch_and_rethrow_blocks, hoisted_ex_vns, hoisted_count_slots)`.
    #[allow(clippy::type_complexity)]
    pub(super) fn parse_catch_chain(
        &mut self,
        lp: i32,
        wrapper_vns: &HashSet<VarnodeId>,
        by_block: &BTreeMap<i32, Vec<OpId>>,
        successors: &HashMap<i32, Vec<i32>>,
    ) -> R<
        Option<(
            Vec<(Ty, i32)>,
            HashSet<i32>,
            HashSet<VarnodeId>,
            HashSet<u64>,
        )>,
    > {
        let empty = Vec::new();
        let mut cur = lp;
        let mut seen = HashSet::default();
        let mut arms: Vec<(Ty, i32, VarnodeId)> = Vec::new();
        let mut excluded = HashSet::default();
        loop {
            if !seen.insert(cur) {
                eh_fail!("step6");
            }
            // In nested `try/catch` (e.g. `try/catch` inside `async MoveNext`),
            // synthetic EH edges on `metadata_init` or `IsAssignableFrom` can
            // split a catch-dispatch arm across linear forced-successor blocks.
            let mut arm_blocks: Vec<i32> = Vec::new();
            let mut scan = cur;
            let mut found_assign: Option<(i32, OpId)> = None;
            for _ in 0..6 {
                let sops = by_block.get(&scan).unwrap_or(&empty);
                if let Some(ao) = sops.iter().copied().find(|&o| {
                    let op = self.op(o);
                    op.code() == OpCode::Call
                        && self.rt.helper(self.target(op)) == Some(Helper::IsAssignableFrom)
                }) {
                    arm_blocks.push(scan);
                    found_assign = Some((scan, ao));
                    break;
                }
                let ok_prologue = sops.iter().all(|&o| {
                    let op = self.op(o);
                    match op.code() {
                        OpCode::Call => matches!(
                            self.rt.helper(self.target(op)),
                            Some(
                                Helper::CxaBeginCatch
                                    | Helper::MetadataInit
                                    | Helper::MetadataInitInline
                                    | Helper::ClassInit
                                    | Helper::ClassInitReturn
                                    | Helper::MethodRgctxInit
                            )
                        ),
                        OpCode::Callind | OpCode::Store => false,
                        _ => true,
                    }
                });
                let souts = successors.get(&scan).map(Vec::as_slice).unwrap_or(&[]);
                if ok_prologue && souts.len() == 1 && !seen.contains(&souts[0]) {
                    arm_blocks.push(scan);
                    seen.insert(souts[0]);
                    scan = souts[0];
                } else {
                    break;
                }
            }
            let Some((assign_blk, assign_op)) = found_assign else {
                if arms.is_empty() {
                    return Ok(None);
                }
                let ops = by_block.get(&cur).unwrap_or(&empty);
                let mut rethrow_ok = false;
                if self.is_cpp_rethrow_block(ops) {
                    excluded.insert(cur);
                    rethrow_ok = true;
                } else {
                    // Handle `__cxa_allocate_exception` split from `__cxa_throw`
                    // by a synthetic EH edge inside an outer `try`.
                    let outs = successors.get(&cur).map(Vec::as_slice).unwrap_or(&[]);
                    if outs.len() == 1
                        && ops.iter().any(|&o| {
                            let op = self.op(o);
                            op.code() == OpCode::Call
                                && self.rt.helper(self.target(op))
                                    == Some(Helper::CxaAllocateException)
                        })
                        && self.is_cpp_rethrow_block(by_block.get(&outs[0]).unwrap_or(&empty))
                    {
                        excluded.insert(cur);
                        excluded.insert(outs[0]);
                        rethrow_ok = true;
                    }
                }
                if !rethrow_ok {
                    eh_fail!("step7");
                }
                // Clang sometimes merges identical catch prologues
                // (`__activeExceptions[count++] = *wrapper; __cxa_end_catch;`)
                // across two catch arms and re-branches on arm `i`'s
                // `IsAssignableFrom` result `aout`. Split such a shared
                // prologue block back into the two arms' true entries.
                let mut hoisted_ex_vns: HashSet<VarnodeId> = HashSet::default();
                let mut hoisted_count_slots: HashSet<u64> = HashSet::default();
                let mut split_done: HashSet<i32> = HashSet::default();
                for i in 0..arms.len() {
                    let mb = arms[i].1;
                    if split_done.contains(&mb) {
                        continue;
                    }
                    let same_idxs: Vec<usize> = arms
                        .iter()
                        .enumerate()
                        .filter(|&(_, a)| a.1 == mb)
                        .map(|(idx, _)| idx)
                        .collect();
                    if same_idxs.len() != 2 || same_idxs[0] != i {
                        continue;
                    }
                    let j = same_idxs[1];
                    let mb_outs = successors.get(&mb).map(Vec::as_slice).unwrap_or(&[]);
                    let mb_ops = by_block.get(&mb).unwrap_or(&empty);
                    if mb_outs.len() != 2 {
                        continue;
                    }
                    let Some(&last) = mb_ops.last() else {
                        continue;
                    };
                    if self.op(last).code() != OpCode::Cbranch {
                        continue;
                    }
                    let Some(taken_on_false) =
                        self.is_assignable_branch_taken_on_false(last, arms[i].2)
                    else {
                        continue;
                    };
                    let mut mb_ex: HashSet<VarnodeId> = HashSet::default();
                    let mut mb_counts: HashSet<u64> = HashSet::default();
                    let mut has_end = false;
                    let mut ok_mb = true;
                    for &o in mb_ops {
                        let op = self.op(o);
                        match op.code() {
                            OpCode::Call => {
                                if self.rt.helper(self.target(op)) == Some(Helper::CxaEndCatch) {
                                    has_end = true;
                                } else {
                                    ok_mb = false;
                                    break;
                                }
                            }
                            OpCode::Load => {
                                if wrapper_vns.contains(&op.get_in(1))
                                    && let Some(out) = op.get_out()
                                {
                                    mb_ex.insert(out);
                                } else {
                                    ok_mb = false;
                                    break;
                                }
                            }
                            OpCode::Store => {
                                let val = op.get_in(2);
                                if mb_ex.contains(&val)
                                    && let Some((_, count_off)) =
                                        self.match_active_exceptions_store(op.get_in(1))
                                {
                                    if let Some(c) = count_off {
                                        mb_counts.insert(c);
                                    }
                                } else {
                                    ok_mb = false;
                                    break;
                                }
                            }
                            OpCode::Copy | OpCode::Cast => {
                                if mb_ex.contains(&op.get_in(0))
                                    && let Some(out) = op.get_out()
                                {
                                    mb_ex.insert(out);
                                }
                            }
                            OpCode::Subpiece
                            | OpCode::Piece
                            | OpCode::Multiequal
                            | OpCode::Indirect
                            | OpCode::IntSext
                            | OpCode::IntZext
                            | OpCode::IntAdd
                            | OpCode::IntAnd
                            | OpCode::IntEqual
                            | OpCode::IntNotequal
                            | OpCode::BoolNegate
                            | OpCode::Ptrsub
                            | OpCode::Ptradd
                            | OpCode::Cbranch => {}
                            _ => {
                                ok_mb = false;
                                break;
                            }
                        }
                    }
                    if !ok_mb || !has_end {
                        continue;
                    }
                    // Verify no op in `mb` defines a non-`ex` register/unique
                    // value read outside `mb` (except `__activeExceptionsCount`
                    // bookkeeping), and any `mb_ex` read outside `mb` is only
                    // passed to `Helper::Raise` (a CIL `rethrow`).
                    let mut mb_count_vns: HashSet<VarnodeId> = HashSet::default();
                    for &o in mb_ops {
                        let op = self.op(o);
                        if matches!(op.code(), OpCode::Copy | OpCode::Cast | OpCode::IntAdd)
                            && op.num_input() >= 1
                            && self.space(op.get_in(0)) == "stack"
                            && mb_counts.contains(&self.f.vn(op.get_in(0)).get_offset())
                            && let Some(out) = op.get_out()
                        {
                            mb_count_vns.insert(out);
                        }
                    }
                    let escapes_badly = mb_ops.iter().any(|&o| {
                        let op = self.op(o);
                        if matches!(op.code(), OpCode::Multiequal | OpCode::Indirect) {
                            return false;
                        }
                        let Some(out) = op.get_out() else {
                            return false;
                        };
                        if !matches!(self.space(out).as_str(), "register" | "unique") {
                            return false;
                        }
                        if mb_count_vns.contains(&out) {
                            return false;
                        }
                        self.f.vn(out).descend().iter().any(|&u| {
                            let uop = self.op(u);
                            let Some(parent) = uop.get_parent() else {
                                return false;
                            };
                            if self.block_index(parent) == mb
                                || matches!(uop.code(), OpCode::Indirect | OpCode::Multiequal)
                            {
                                return false;
                            }
                            if mb_ex.contains(&out)
                                && uop.code() == OpCode::Call
                                && self.rt.helper(self.target(uop)) == Some(Helper::Raise)
                            {
                                return false;
                            }
                            true
                        })
                    });
                    if escapes_badly {
                        continue;
                    }
                    let (arm_i_target, arm_j_target) = if taken_on_false {
                        (mb_outs[0], mb_outs[1])
                    } else {
                        (mb_outs[1], mb_outs[0])
                    };
                    arms[i].1 = arm_i_target;
                    arms[j].1 = arm_j_target;
                    excluded.insert(mb);
                    hoisted_ex_vns.extend(mb_ex);
                    hoisted_count_slots.extend(mb_counts);
                    split_done.insert(mb);
                }
                let out_arms = arms.into_iter().map(|(ty, blk, _)| (ty, blk)).collect();
                return Ok(Some((
                    out_arms,
                    excluded,
                    hoisted_ex_vns,
                    hoisted_count_slots,
                )));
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
            // The `Cbranch` testing `IsAssignableFrom`'s result lives either at
            // the end of `assign_blk` or in its single forced successor when
            // `IsAssignableFrom` itself carries a synthetic EH edge.
            let assign_outs = successors
                .get(&assign_blk)
                .map(Vec::as_slice)
                .unwrap_or(&[]);
            let branch_blk = if assign_outs.len() == 1 {
                let next = assign_outs[0];
                let nops = by_block.get(&next).unwrap_or(&empty);
                let pure_branch = nops.iter().all(|&o| {
                    !matches!(
                        self.op(o).code(),
                        OpCode::Call | OpCode::Callind | OpCode::Store
                    )
                });
                if !pure_branch {
                    eh_fail!("step11");
                }
                arm_blocks.push(next);
                seen.insert(next);
                next
            } else {
                assign_blk
            };
            let bops = by_block.get(&branch_blk).unwrap_or(&empty);
            let Some(&last) = bops.last() else {
                eh_fail!("step10");
            };
            if self.op(last).code() != OpCode::Cbranch {
                eh_fail!("step11");
            }
            let Some(taken_on_false) = self.is_assignable_branch_taken_on_false(last, aout) else {
                eh_fail!("step12");
            };
            let outs = successors
                .get(&branch_blk)
                .map(Vec::as_slice)
                .unwrap_or(&[]);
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
            excluded.extend(arm_blocks);
            arms.push((catch_ty, match_block, aout));
            cur = miss_block;
        }
    }

    /// Parses a `try/finally` landing pad `lp`, returning
    /// `(FinallyArm, excluded_blocks, endfinally_ops, finally_reloads)` if `lp`
    /// matches the IL2CPP `finally` lowering.
    #[allow(clippy::type_complexity)]
    pub(super) fn parse_finally_lp(
        &self,
        lp: i32,
        wrapper_vns: &HashSet<VarnodeId>,
        by_block: &BTreeMap<i32, Vec<OpId>>,
        by_index: &HashMap<i32, BlockId>,
        successors: &HashMap<i32, Vec<i32>>,
        pre_dropped_ops: &HashSet<OpId>,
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
        let mut ex_vns: HashSet<VarnodeId> = HashSet::default();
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
        let mut active_ex_vns: HashSet<VarnodeId> = HashSet::default();
        let mut active_ex_highs: HashSet<u32> = HashSet::default();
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
        let mut finally_blocks: HashSet<i32> = HashSet::default();
        let mut exits: HashSet<i32> = HashSet::default();
        let mut raise_blocks: HashSet<i32> = HashSet::default();
        let mut endfinally_ops: HashSet<OpId> = HashSet::default();
        let mut continuations: HashSet<i32> = HashSet::default();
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
                let r0 = self.resolve_raise_target(o0, by_block, successors, pre_dropped_ops);
                let r1 = self.resolve_raise_target(o1, by_block, successors, pre_dropped_ops);
                match (r0, r1) {
                    (Some((rb, tramps)), None) => {
                        exits.insert(b);
                        raise_blocks.insert(rb);
                        raise_blocks.extend(tramps);
                        continuations.insert(o1);
                        endfinally_ops.insert(last);
                        continue;
                    }
                    (None, Some((rb, tramps))) => {
                        exits.insert(b);
                        raise_blocks.insert(rb);
                        raise_blocks.extend(tramps);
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
        // Clang sometimes places a small normal-exit-selector prelude block
        // right between `lp` and the real `finally` merge entry (e.g. setting
        // exit selector `w20 = 0; w21 = 0;` or return value `x25 = 0` that is
        // only read after `finally`), while other `try` exits (e.g. `return`)
        // set their own selector and branch straight to the real `finally`
        // entry. Advance `finally_entry` past such pure prelude blocks when
        // nothing inside the remaining `finally` body reads values computed
        // there.
        let mut finally_entry = finally_entry;
        let mut skipped_entries: HashSet<i32> = HashSet::default();
        for _ in 0..4 {
            if exits.contains(&finally_entry) {
                break;
            }
            let cur_outs = successors
                .get(&finally_entry)
                .map(Vec::as_slice)
                .unwrap_or(&[]);
            if cur_outs.len() != 1 {
                break;
            }
            let next = cur_outs[0];
            if !finally_blocks.contains(&next) || next == finally_entry {
                break;
            }
            // Only advance if `next` has another predecessor from outside
            // `{lp} ∪ finally_blocks` (i.e. `next` is a merge of multiple `try`
            // exits).
            let has_other_try_pred = by_index.get(&next).is_some_and(|&nbid| {
                let nfb = self.f.block(nbid);
                (0..nfb.size_in()).any(|i| {
                    let p = self.block_index(nfb.get_in(i));
                    p != lp && !finally_blocks.contains(&p)
                })
            });
            if !has_other_try_pred {
                break;
            }
            let cur_ops = by_block.get(&finally_entry).unwrap_or(&empty);
            let pure_prelude = cur_ops.iter().all(|&o| {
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
            if !pure_prelude {
                break;
            }
            let mut remaining = finally_blocks.clone();
            remaining.remove(&finally_entry);
            let reads_prelude_in_remaining = cur_ops.iter().any(|&o| {
                let op = self.op(o);
                if matches!(op.code(), OpCode::Multiequal | OpCode::Indirect) {
                    return false;
                }
                let Some(out) = op.get_out() else {
                    return false;
                };
                if self.space(out) == "ram"
                    || self.key(out).is_some_and(|h| active_ex_highs.contains(&h))
                    || self.only_method_info(out)
                {
                    return false;
                }
                let mut work = vec![out];
                let mut seen = HashSet::default();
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
                        if !remaining.contains(&ublk) {
                            continue;
                        }
                        match uop.code() {
                            OpCode::Indirect
                            | OpCode::Copy
                            | OpCode::Cast
                            | OpCode::Multiequal
                            | OpCode::Subpiece
                            | OpCode::Piece
                            | OpCode::IntLeft
                            | OpCode::IntRight => {
                                if let Some(o2) = uop.get_out() {
                                    work.push(o2);
                                }
                            }
                            _ => return true,
                        }
                    }
                }
                false
            });
            if reads_prelude_in_remaining {
                break;
            }
            finally_blocks.remove(&finally_entry);
            skipped_entries.insert(finally_entry);
            // Propagate `active_ex_vns`/`active_ex_highs` across `Multiequal`s
            // at the new `finally_entry`.
            for &o in by_block.get(&next).unwrap_or(&empty) {
                let op = self.op(o);
                if op.code() != OpCode::Multiequal {
                    continue;
                }
                let Some(out) = op.get_out() else { continue };
                if self.space(out) == "ram" {
                    continue;
                }
                if (0..op.num_input()).any(|i| {
                    let inv = op.get_in(i);
                    active_ex_vns.contains(&inv)
                        || self.key(inv).is_some_and(|h| active_ex_highs.contains(&h))
                }) {
                    active_ex_vns.insert(out);
                    if let Some(h) = self.key(out) {
                        active_ex_highs.insert(h);
                    }
                }
            }
            finally_entry = next;
        }
        let entry_ops = by_block.get(&finally_entry).unwrap_or(&empty);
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
        //
        // Exclude pure pass-through ops inside `lp`: call-clobber `Indirect`
        // annotations on `__cxa_begin_catch`/`__cxa_end_catch` (not folding a
        // store) and `Multiequal` joins whose inputs are all non-constant
        // pre-`lp` members of the same high variable.
        let mut lp_defs: HashSet<VarnodeId> = HashSet::default();
        let mut lp_passthroughs: HashSet<VarnodeId> = HashSet::default();
        for &blk in std::iter::once(&lp).chain(skipped_entries.iter()) {
            for &o in by_block.get(&blk).unwrap_or(&empty) {
                let op = self.op(o);
                let Some(out) = op.get_out() else { continue };
                let passthrough = match op.code() {
                    OpCode::Indirect => {
                        !self.folded_stack_store(op)
                            && self.key(out).is_some()
                            && self.key(op.get_in(0)) == self.key(out)
                            && !lp_defs.contains(&op.get_in(0))
                    }
                    OpCode::Multiequal if op.num_input() > 0 => {
                        self.key(out).is_some()
                            && (0..op.num_input()).all(|i| {
                                let inv = op.get_in(i);
                                !self.f.vn(inv).is_constant()
                                    && self.key(inv) == self.key(out)
                                    && !lp_defs.contains(&inv)
                            })
                    }
                    _ => false,
                };
                if passthrough {
                    lp_passthroughs.insert(out);
                } else {
                    lp_defs.insert(out);
                }
            }
        }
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
            let mut seen = HashSet::default();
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
                        OpCode::Copy
                        | OpCode::Cast
                        | OpCode::Multiequal
                        | OpCode::Subpiece
                        | OpCode::Piece
                        | OpCode::IntLeft
                        | OpCode::IntRight => {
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
                    if pred == lp || skipped_entries.contains(&pred) {
                        lp_vs.push(inv);
                    } else if !finally_blocks.contains(&pred) {
                        normal_vs.push((pred, inv));
                    }
                }
                if lp_vs.is_empty() {
                    continue;
                }
                // Every edge brings the same metadata usage or the same
                // address in this frame (e.g. a spilled `&enumerator`
                // reloaded in `lp`): the value at `finally_entry` does not
                // depend on the unemitted `lp`.
                if let Some(inv) = self.invariant_behind(out)
                    && lp_vs
                        .iter()
                        .chain(normal_vs.iter().map(|(_, v)| v))
                        .all(|&v| self.invariant_behind(v).as_ref() == Some(&inv))
                {
                    continue;
                }
                let needs_lp_work = lp_vs.iter().any(|&lv| {
                    let slv = strip(lv);
                    self.set_after_throwing(lv, lp, by_block, by_index)
                        || lp_defs.contains(&lv)
                        || lp_defs.contains(&slv)
                        || (lp_passthroughs.contains(&lv) && self.key(lv) != self.key(out))
                        || (lp_passthroughs.contains(&slv) && self.key(slv) != self.key(out))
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

    /// Whether `v`, live at the end of landing pad `lp`, is written into its
    /// variable by a throwing block after the call that throws: an exception
    /// then finds what the variable held before.
    fn set_after_throwing(
        &self,
        v: VarnodeId,
        lp: i32,
        by_block: &BTreeMap<i32, Vec<OpId>>,
        by_index: &HashMap<i32, BlockId>,
    ) -> bool {
        let Some(fb) = by_index.get(&lp).map(|&b| self.f.block(b)) else {
            return false;
        };
        let before: Vec<i32> = (0..fb.size_in())
            .map(|i| self.block_index(fb.get_in(i)))
            .collect();
        let mut work = vec![v];
        let mut seen: HashSet<VarnodeId> = HashSet::default();
        while let Some(x) = work.pop() {
            if !seen.insert(x) {
                continue;
            }
            let Some(d) = self.f.vn(x).get_def() else {
                continue;
            };
            let op = self.op(d);
            let Some(at) = op.get_parent().map(|b| self.block_index(b)) else {
                continue;
            };
            if at == lp {
                match op.code() {
                    OpCode::Multiequal => work.extend((0..op.num_input()).map(|i| op.get_in(i))),
                    OpCode::Copy | OpCode::Cast | OpCode::Indirect => work.push(op.get_in(0)),
                    _ => {}
                }
            } else if before.contains(&at) && op.code() != OpCode::Multiequal {
                let ops = by_block.get(&at).map(Vec::as_slice).unwrap_or(&[]);
                let place = ops.iter().position(|&o| o == d);
                let call = ops
                    .iter()
                    .rposition(|&o| matches!(self.op(o).code(), OpCode::Call | OpCode::Callind));
                if call.is_some() && place > call {
                    return true;
                }
            }
        }
        false
    }

    /// A value that is the same on every path through it, if any: one
    /// metadata usage (a usage slot read from `ram`, directly or through a
    /// constant or GOT pointer) or one address in this frame (`sp + c`).
    /// Followed through copies, casts, `Indirect`s (a call's may-modify
    /// annotation keeps the slot's value; a folded store carries the stored
    /// value) and `Multiequal`s, so a register spilled to a stack slot and
    /// reloaded resolves to what was spilled. Every leaf must agree. Pure
    /// (no `sem` memo), so it is safe while exception regions are parsed.
    pub(super) fn invariant_behind(&self, v: VarnodeId) -> Option<Invariant> {
        // Work items are `(varnode, dst_off, src_off, len)`: the `len` bytes
        // starting at `src_off` in `varnode` supply bytes `[dst_off .. dst_off + len]`
        // of the root value `v`.
        let width = self.f.vn(v).get_size() as u64;
        if width == 0 {
            return None;
        }
        let mut seen: HashSet<(VarnodeId, u64, u64, u64)> = HashSet::default();
        let mut work = vec![(v, 0u64, 0u64, width)];
        let mut found: Option<Invariant> = None;
        while let Some((x, dst_off, src_off, len)) = work.pop() {
            if len == 0 || !seen.insert((x, dst_off, src_off, len)) {
                continue;
            }
            if seen.len() > 256 {
                return None;
            }
            let n = self.f.vn(x);
            let xsz = n.get_size() as u64;
            if n.is_constant() || src_off + len > xsz {
                return None;
            }
            let aligned_leaf = dst_off == src_off && xsz == width;
            let leaf = if self.space(x) == "ram" {
                if !aligned_leaf {
                    return None;
                }
                if let Some(u) = self.rt.usage(n.get_offset()) {
                    Invariant::Usage(u)
                } else if i64::from(n.get_size()) == self.layout.ptr_size
                    && let Some(target) = self.rt.image.pointer(n.get_offset())
                    && self.rt.usage(target).is_some()
                {
                    Invariant::UsageAddr(target)
                } else {
                    return None;
                }
            } else {
                let op = self.def(x)?;
                match op.code() {
                    OpCode::Copy | OpCode::Cast | OpCode::Indirect => {
                        work.push((op.get_in(0), dst_off, src_off, len));
                        continue;
                    }
                    OpCode::Multiequal => {
                        for i in 0..op.num_input() {
                            work.push((op.get_in(i), dst_off, src_off, len));
                        }
                        continue;
                    }
                    // Byte moves: track where each slice's bytes come from.
                    OpCode::Subpiece => {
                        let inner = op.get_in(0);
                        let c = self.constant(op.get_in(1))?;
                        if src_off + c + len > self.f.vn(inner).get_size() as u64 {
                            return None;
                        }
                        work.push((inner, dst_off, src_off + c, len));
                        continue;
                    }
                    OpCode::Piece => {
                        let hi = op.get_in(0);
                        let lo = op.get_in(1);
                        let lsz = self.f.vn(lo).get_size() as u64;
                        if src_off < lsz {
                            let lo_len = (lsz - src_off).min(len);
                            work.push((lo, dst_off, src_off, lo_len));
                        }
                        if src_off + len > lsz {
                            let hi_src = src_off.saturating_sub(lsz);
                            let hi_dst = dst_off + lsz.saturating_sub(src_off);
                            let hi_len = (src_off + len) - src_off.max(lsz);
                            work.push((hi, hi_dst, hi_src, hi_len));
                        }
                        continue;
                    }
                    OpCode::IntZext => {
                        let inner = op.get_in(0);
                        if src_off + len > self.f.vn(inner).get_size() as u64 {
                            return None;
                        }
                        work.push((inner, dst_off, src_off, len));
                        continue;
                    }
                    OpCode::IntLeft => {
                        let bits = self.constant(op.get_in(1))?;
                        if bits % 8 != 0 || src_off < bits / 8 {
                            return None;
                        }
                        work.push((op.get_in(0), dst_off, src_off - bits / 8, len));
                        continue;
                    }
                    OpCode::IntRight => {
                        let inner = op.get_in(0);
                        let bits = self.constant(op.get_in(1))?;
                        if bits % 8 != 0
                            || src_off + bits / 8 + len > self.f.vn(inner).get_size() as u64
                        {
                            return None;
                        }
                        work.push((inner, dst_off, src_off + bits / 8, len));
                        continue;
                    }
                    _ if !aligned_leaf => return None,
                    OpCode::Ptrsub => Invariant::StackAddr(self.stack_ptr_offset(x)?),
                    OpCode::Load => {
                        let ptr = op.get_in(1);
                        if let Some(c) = self.constant(ptr) {
                            Invariant::Usage(self.rt.usage(c)?)
                        } else if self.space(ptr) == "ram"
                            && i64::from(self.f.vn(ptr).get_size()) == self.layout.ptr_size
                            && let Some(target) = self.rt.image.pointer(self.f.vn(ptr).get_offset())
                        {
                            Invariant::Usage(self.rt.usage(target)?)
                        } else {
                            return None;
                        }
                    }
                    _ => return None,
                }
            };
            match &found {
                None => found = Some(leaf),
                Some(f) if *f == leaf => {}
                Some(_) => return None,
            }
        }
        found
    }

    /// Parses a clang-duplicated `finally` landing pad `lp` (where clang
    /// inlined a separate copy of the `finally` body right inside `lp` after
    /// `__cxa_end_catch`, followed by `if (ex != 0) raise(ex)`).
    ///
    /// Because the normal path already runs its own inlined copy of the
    /// `finally` body outside `try`, lowering `lp` as `catch (object) { <cleanup>; rethrow; }`
    /// runs cleanup once on normal exit and once on exception exit while
    /// rethrowing the exact original exception.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn parse_duplicated_finally_lp(
        &self,
        lp: i32,
        begin_op: OpId,
        wrapper_vns: &HashSet<VarnodeId>,
        by_block: &BTreeMap<i32, Vec<OpId>>,
        successors: &HashMap<i32, Vec<i32>>,
        normal_reached: &HashSet<i32>,
        pre_dropped_ops: &HashSet<OpId>,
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
        let mut ex_vns: HashSet<VarnodeId> = HashSet::default();
        let mut dropped: HashSet<OpId> = HashSet::default();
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
        // marking `raise(ex)` calls as CIL `rethrow`. A pure-`Raise` tail
        // block shared with another `finally` handler may appear in
        // `normal_reached`; allow entering it as a `raise` arm so the caller
        // can clone it into a private `synth_rethrows` block.
        let mut blocks: HashSet<i32> = HashSet::default();
        let mut rethrows: HashSet<OpId> = HashSet::default();
        let mut forced_edges: Vec<(i32, i32)> = Vec::new();
        let mut allowed_shared_raises: HashSet<i32> = HashSet::default();
        let mut q = VecDeque::new();
        q.push_back(lp);
        while let Some(b) = q.pop_front() {
            if (normal_reached.contains(&b) && !allowed_shared_raises.contains(&b))
                || !blocks.insert(b)
            {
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
                let check_raise = |target: i32| -> Option<(i32, Vec<i32>)> {
                    let (rb, tramps) =
                        self.resolve_raise_target(target, by_block, successors, pre_dropped_ops)?;
                    let r_ops = by_block.get(&rb).unwrap_or(&empty);
                    let r_outs = successors.get(&rb).map(Vec::as_slice).unwrap_or(&[]);
                    let ok = (!normal_reached.contains(&rb)
                        && tramps.iter().all(|t| !normal_reached.contains(t)))
                        || self.is_pure_raise_block(r_ops, r_outs);
                    ok.then_some((rb, tramps))
                };
                let r0 = check_raise(o0);
                let r1 = check_raise(o1);
                match (r0, r1) {
                    (Some((rb, _tramps)), None) => {
                        if normal_reached.contains(&rb) {
                            allowed_shared_raises.insert(rb);
                        }
                        forced_edges.push((b, rb));
                        q.push_back(rb);
                        continue;
                    }
                    (None, Some((rb, _tramps))) => {
                        if normal_reached.contains(&rb) {
                            allowed_shared_raises.insert(rb);
                        }
                        forced_edges.push((b, rb));
                        q.push_back(rb);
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
                if normal_reached.contains(&s) && !allowed_shared_raises.contains(&s) {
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

    pub(super) fn tests_active_ex(&self, mut v: VarnodeId, active_ex_highs: &HashSet<u32>) -> bool {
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

    pub(super) fn is_raise_block(&self, ops: &[OpId]) -> bool {
        ops.iter().any(|&o| {
            let op = self.op(o);
            op.code() == OpCode::Call
                && matches!(
                    self.rt.helper(self.target(op)),
                    Some(Helper::Raise | Helper::CxaThrow | Helper::CxaRethrow)
                )
        })
    }

    pub(super) fn resolve_raise_target(
        &self,
        mut b: i32,
        by_block: &BTreeMap<i32, Vec<OpId>>,
        successors: &HashMap<i32, Vec<i32>>,
        pre_dropped_ops: &HashSet<OpId>,
    ) -> Option<(i32, Vec<i32>)> {
        let empty = Vec::new();
        let mut tramps = Vec::new();
        for _ in 0..4 {
            let ops = by_block.get(&b).unwrap_or(&empty);
            if self.is_raise_block(ops) {
                // What else it does only happens after an exception: the
                // `fault` block of an iterator, say.
                let only_raises = ops.iter().all(|&o| {
                    let op = self.op(o);
                    match op.code() {
                        _ if pre_dropped_ops.contains(&o) => true,
                        OpCode::Call => matches!(
                            self.rt.helper(self.target(op)),
                            Some(Helper::Raise | Helper::CxaThrow | Helper::CxaRethrow)
                        ),
                        OpCode::Callind | OpCode::Callother | OpCode::Store => false,
                        _ => true,
                    }
                });
                return only_raises.then_some((b, tramps));
            }
            let outs = successors.get(&b).map(Vec::as_slice).unwrap_or(&[]);
            if outs.len() != 1 || tramps.contains(&b) {
                return None;
            }
            let pure = ops.iter().all(|&o| {
                pre_dropped_ops.contains(&o)
                    || matches!(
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
            if !pure {
                return None;
            }
            tramps.push(b);
            b = outs[0];
        }
        None
    }

    pub(super) fn is_pure_raise_block(&self, ops: &[OpId], outs: &[i32]) -> bool {
        if !outs.is_empty() {
            return false;
        }
        let mut has_raise = false;
        for &o in ops {
            let op = self.op(o);
            match op.code() {
                OpCode::Call => {
                    if matches!(
                        self.rt.helper(self.target(op)),
                        Some(Helper::Raise | Helper::CxaThrow | Helper::CxaRethrow)
                    ) {
                        has_raise = true;
                    } else {
                        return false;
                    }
                }
                OpCode::Callind | OpCode::Callother | OpCode::Store => return false,
                OpCode::Return if op.get_halt_type() == 0 => return false,
                _ => {}
            }
        }
        has_raise
    }

    /// Matches `Ptradd(Ptrsub(sp, base), IntSext(stack[count]), 8)` used by
    /// IL2CPP's `__activeExceptions[__activeExceptionsCount++] = ex`.
    pub(super) fn match_active_exceptions_store(
        &self,
        addr: VarnodeId,
    ) -> Option<(u64, Option<u64>)> {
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
                // The same with the scale folded into the index, and part of
                // the base with it: `sp + b + (count * 8 + k)`.
                OpCode::Ptradd if self.constant(op.get_in(2)) == Some(1) => {
                    let base = self.stack_ptr_offset(op.get_in(0))?;
                    let index = self.def(op.get_in(1))?;
                    let (scaled, k) = match index.code() {
                        OpCode::IntAdd => (index.get_in(0), self.constant(index.get_in(1))?),
                        OpCode::IntMult => (op.get_in(1), 0),
                        _ => return None,
                    };
                    let mult = self.def(scaled)?;
                    if mult.code() != OpCode::IntMult || self.constant(mult.get_in(1)) != Some(8) {
                        return None;
                    }
                    let count = self.stack_slot_read(mult.get_in(0));
                    return Some((base.wrapping_add(k), count));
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

    pub(super) fn stack_ptr_offset(&self, mut v: VarnodeId) -> Option<u64> {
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

    pub(super) fn stack_slot_read(&self, mut v: VarnodeId) -> Option<u64> {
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

    pub(super) fn is_load_from_active_exceptions(
        &self,
        mut v: VarnodeId,
        bases: &HashSet<u64>,
    ) -> bool {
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
