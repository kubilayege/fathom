//! Recovery of inlined `System.Collections.Generic.List<T>.Clear()` calls.
//!
//! Handles both the reference-containing form (`old_size = _size`, `_size = 0`,
//! `_version++`, `if (old_size > 0) Array.Clear(_items, 0, old_size)`) and the
//! branchless form (`_size = 0`, `_version++`) for elements without managed
//! references and lists known to be empty.

use super::*;
use crate::lift::dead::Use;

impl<'x, 'e, 'a, 'r> Translator<'x, 'e, 'a, 'r> {
    /// Extracts a `size > 0` check `(size_vn, true_out_is_gt_zero, cond_ops)`
    /// from a `Cbranch` condition for inlined `List<T>.Clear()`.
    fn signed_gt_zero_branch(
        &self,
        cond_vn: VarnodeId,
        mut flip: bool,
        allowed_blocks: &HashSet<i32>,
    ) -> Option<(VarnodeId, bool, Vec<OpId>)> {
        let mut cur = cond_vn;
        let mut ops = Vec::new();
        for _ in 0..6 {
            let def_id = self.f.vn(cur).get_def()?;
            let def_block = self.op(def_id).get_parent().map(|b| self.block_index(b))?;
            if !allowed_blocks.contains(&def_block) {
                return None;
            }
            let op = self.op(def_id);
            match op.code() {
                OpCode::Copy | OpCode::Cast => {
                    ops.push(def_id);
                    cur = op.get_in(0);
                }
                OpCode::BoolNegate => {
                    ops.push(def_id);
                    flip = !flip;
                    cur = op.get_in(0);
                }
                OpCode::IntSless => {
                    // `0 <s size` iff `size > 0`; `size <s 1` iff `!(size > 0)`.
                    if self.constant(op.get_in(0)) == Some(0) {
                        ops.push(def_id);
                        return Some((op.get_in(1), !flip, ops));
                    }
                    if self.constant(op.get_in(1)) == Some(1) {
                        ops.push(def_id);
                        return Some((op.get_in(0), flip, ops));
                    }
                    return None;
                }
                OpCode::IntSlessequal => {
                    // `size <=s 0` iff `!(size > 0)`; `1 <=s size` iff `size > 0`.
                    if self.constant(op.get_in(1)) == Some(0) {
                        ops.push(def_id);
                        return Some((op.get_in(0), flip, ops));
                    }
                    if self.constant(op.get_in(0)) == Some(1) {
                        ops.push(def_id);
                        return Some((op.get_in(1), !flip, ops));
                    }
                    return None;
                }
                OpCode::IntNotequal => {
                    // For non-negative `List._size`, `size != 0` iff `size > 0`.
                    if self.constant(op.get_in(1)) == Some(0) {
                        ops.push(def_id);
                        return Some((op.get_in(0), !flip, ops));
                    }
                    if self.constant(op.get_in(0)) == Some(0) {
                        ops.push(def_id);
                        return Some((op.get_in(1), !flip, ops));
                    }
                    return None;
                }
                OpCode::IntEqual => {
                    if self.constant(op.get_in(1)) == Some(0) {
                        ops.push(def_id);
                        return Some((op.get_in(0), flip, ops));
                    }
                    if self.constant(op.get_in(0)) == Some(0) {
                        ops.push(def_id);
                        return Some((op.get_in(1), flip, ops));
                    }
                    return None;
                }
                _ => return None,
            }
        }
        None
    }

    /// Whether `out` is a dead caller-saved register clobber (e.g. `x1` from a
    /// void call's `Indirect #0`) that only flows into `Multiequal`/packing ops
    /// whose sole consumers are dropped ops or noreturn runtime `RaiseNamed`
    /// helpers that ignore register inputs.
    fn is_dead_clobber_use(&mut self, out: VarnodeId, ignore_ops: &HashSet<OpId>) -> bool {
        let mut work = vec![out];
        let mut seen = HashSet::default();
        while let Some(v) = work.pop() {
            if !seen.insert(v) {
                continue;
            }
            for &u in self.f.vn(v).descend() {
                if ignore_ops.contains(&u) || self.dropped.contains(&u) {
                    continue;
                }
                let uop = self.op(u);
                match uop.code() {
                    OpCode::Indirect => {}
                    OpCode::Multiequal
                    | OpCode::Copy
                    | OpCode::Cast
                    | OpCode::Piece
                    | OpCode::Subpiece
                    | OpCode::IntLeft
                    | OpCode::IntRight => {
                        if let Some(next) = uop.get_out() {
                            if self.space(next) == "stack" {
                                return false;
                            }
                            work.push(next);
                        }
                    }
                    OpCode::Call => {
                        let target = self.target(uop);
                        match self.rt.helper(target) {
                            Some(Helper::RaiseNamed(_)) => {}
                            Some(Helper::NullCheck) if uop.get_in(1) != v => {}
                            // A register the callee does not read.
                            None if self.unread_argument(u, v) => {}
                            _ => return false,
                        }
                    }
                    _ => return false,
                }
            }
        }
        true
    }

    /// `v` through copies, casts and what calls may have overwritten.
    fn past_clobbers(&self, mut v: VarnodeId) -> VarnodeId {
        for _ in 0..8 {
            match self.def(v) {
                Some(d) if matches!(d.code(), OpCode::Copy | OpCode::Cast | OpCode::Indirect) => {
                    v = d.get_in(0);
                }
                _ => break,
            }
        }
        v
    }

    /// `v == 0` or `v != 0` (`flip`ped): `v`, and whether true means null.
    pub(super) fn null_test(
        &self,
        mut cond: VarnodeId,
        mut flip: bool,
    ) -> Option<(VarnodeId, bool)> {
        for _ in 0..4 {
            let d = self.def(cond)?;
            match d.code() {
                OpCode::Copy | OpCode::Cast => cond = d.get_in(0),
                OpCode::BoolNegate => {
                    flip = !flip;
                    cond = d.get_in(0);
                }
                OpCode::IntEqual | OpCode::IntNotequal => {
                    let (a, b) = (d.get_in(0), d.get_in(1));
                    let v = if self.constant(b) == Some(0) {
                        a
                    } else if self.constant(a) == Some(0) {
                        b
                    } else {
                        return None;
                    };
                    return Some((v, (d.code() == OpCode::IntEqual) ^ flip));
                }
                _ => return None,
            }
        }
        None
    }

    /// Whether `a` (a merge: each value it merges) and `b` are loads of the
    /// same place.
    fn loads_same_place(&mut self, a: VarnodeId, b: VarnodeId) -> bool {
        let b = self.past_clobbers(b);
        let Some(second) = self.def(b).filter(|d| d.code() == OpCode::Load) else {
            return false;
        };
        let Ok(Some(second)) = self.place_of(second.get_in(1)) else {
            return false;
        };
        let mut work = vec![a];
        let mut seen = HashSet::default();
        while let Some(v) = work.pop() {
            let v = self.past_clobbers(v);
            if !seen.insert(v) {
                continue;
            }
            match self.def(v) {
                Some(d) if d.code() == OpCode::Load => match self.place_of(d.get_in(1)) {
                    Ok(Some(first)) if self.same_place(&first, &second) => {}
                    _ => return false,
                },
                Some(d) if d.code() == OpCode::Multiequal && seen.len() < 16 => {
                    work.extend((0..d.num_input()).map(|i| d.get_in(i)));
                }
                _ => return false,
            }
        }
        true
    }

    /// Whether call `o` has `v` only in registers its callee does not read:
    /// after its parameters (the hidden `MethodInfo`, or no argument at all),
    /// or a parameter its code ignores.
    fn unread_argument(&mut self, o: OpId, v: VarnodeId) -> bool {
        let op = self.op(o);
        let Ok(Some((_, types))) = self.call_params(op) else {
            return false;
        };
        let Ok(slots) = self.arg_slots(o, &types) else {
            return false;
        };
        !types.iter().any(|t| self.is_struct(t))
            && slots.iter().enumerate().all(|(k, &slot)| {
                slot >= op.num_input()
                    || op.get_in(slot) != v
                    || matches!(self.argument_use(op, k), Ok(Use::Ignored))
            })
    }

    /// Extracts a `RuntimeHelpers.IsReferenceOrContainsReferences<T>()` boolean
    /// branch `(check_call, elem_ty, true_out_is_ref, cond_ops)` inside an
    /// inlined `List<T>.Clear()`.
    fn is_ref_check_branch(
        &mut self,
        cond_vn: VarnodeId,
        mut flip: bool,
        allowed_blocks: &HashSet<i32>,
    ) -> Option<(OpId, Ty, bool, Vec<OpId>)> {
        let mut cur = cond_vn;
        let mut ops = Vec::new();
        for _ in 0..8 {
            let def_id = self.f.vn(cur).get_def()?;
            let def_block = self.op(def_id).get_parent().map(|b| self.block_index(b))?;
            if !allowed_blocks.contains(&def_block) {
                return None;
            }
            let op = self.op(def_id);
            match op.code() {
                OpCode::Copy | OpCode::Cast | OpCode::IntZext | OpCode::IntSext => {
                    ops.push(def_id);
                    cur = op.get_in(0);
                }
                OpCode::Subpiece if self.constant(op.get_in(1)) == Some(0) => {
                    ops.push(def_id);
                    cur = op.get_in(0);
                }
                OpCode::BoolNegate => {
                    ops.push(def_id);
                    flip = !flip;
                    cur = op.get_in(0);
                }
                OpCode::IntAnd => {
                    if self.constant(op.get_in(1)) == Some(1) {
                        ops.push(def_id);
                        cur = op.get_in(0);
                    } else if self.constant(op.get_in(0)) == Some(1) {
                        ops.push(def_id);
                        cur = op.get_in(1);
                    } else {
                        return None;
                    }
                }
                OpCode::IntEqual => {
                    if self.constant(op.get_in(1)) == Some(0) {
                        ops.push(def_id);
                        flip = !flip;
                        cur = op.get_in(0);
                    } else if self.constant(op.get_in(0)) == Some(0) {
                        ops.push(def_id);
                        flip = !flip;
                        cur = op.get_in(1);
                    } else {
                        return None;
                    }
                }
                OpCode::IntNotequal => {
                    if self.constant(op.get_in(1)) == Some(0) {
                        ops.push(def_id);
                        cur = op.get_in(0);
                    } else if self.constant(op.get_in(0)) == Some(0) {
                        ops.push(def_id);
                        cur = op.get_in(1);
                    } else {
                        return None;
                    }
                }
                OpCode::Call => {
                    if op.num_input() != 2 {
                        return None;
                    }
                    let spec = match self.sem(op.get_in(1)) {
                        Ok(Sem::RgctxMethod(spec)) => spec,
                        Ok(Sem::Usage(Usage::MethodSpec(s))) => {
                            self.rt.registration.method_spec(s)?
                        }
                        _ => return None,
                    };
                    let md = self.rt.metadata.method(spec.method)?;
                    let td = self.rt.metadata.type_def(md.declaring_type)?;
                    if td.namespace != "System.Runtime.CompilerServices"
                        || td.name != "RuntimeHelpers"
                        || md.name != "IsReferenceOrContainsReferences"
                        || spec.method_args.len() != 1
                    {
                        return None;
                    }
                    return Some((def_id, spec.method_args[0].clone(), !flip, ops));
                }
                _ => return None,
            }
        }
        None
    }

    /// Whether `call_op` invokes `System.Array.Clear(Array, int, int)`.
    fn is_array_clear_call(&mut self, call_op: &PcodeOp) -> bool {
        let Ok(Some(c)) = self.callee(call_op) else {
            return false;
        };
        let Some(m) = self.rt.metadata.method(c.method) else {
            return false;
        };
        if !c.is_static || m.name != "Clear" || m.parameter_count != 3 {
            return false;
        }
        self.rt
            .metadata
            .type_def(m.declaring_type)
            .is_some_and(|d| d.namespace == "System" && d.name == "Array")
    }

    /// Recovers inlined `List<T>.Clear()` calls before `successors` and `order`
    /// are finalized:
    /// 1. Reference-containing `List<T>.Clear()`: `old_size = list._size`,
    ///    `list._size = 0`, `list._version++`, `if (old_size > 0) Array.Clear(list._items, 0, old_size)`.
    /// 2. Value-type `List<T>.Clear()` (no references in `T`): `list._size = 0`
    ///    and `list._version++` with no intervening calls.
    pub(super) fn recover_list_clears(
        &mut self,
        blocks: &[BlockId],
        by_block: &std::collections::BTreeMap<i32, Vec<OpId>>,
        by_index: &HashMap<i32, BlockId>,
        forced: &mut HashMap<i32, i32>,
        eh_seed_lps: Option<&HashMap<i32, i32>>,
        transferred_eh_seeds: &mut HashMap<i32, i32>,
    ) -> R<()> {
        let empty = Vec::new();
        let build_edges = |f: &Funcdata, forced: &HashMap<i32, i32>| {
            let mut live_succs: HashMap<i32, Vec<i32>> = HashMap::default();
            let mut live_preds: HashMap<i32, Vec<i32>> = HashMap::default();
            for &b in blocks {
                let idx = f.block(b).get_index();
                let succs: Vec<i32> = if let Some(&k) = forced.get(&idx) {
                    vec![k]
                } else {
                    let fb = f.block(b);
                    (0..fb.size_out())
                        .map(|i| f.block(fb.get_out(i)).get_index())
                        .collect()
                };
                for &s in &succs {
                    live_preds.entry(s).or_default().push(idx);
                }
                live_succs.insert(idx, succs);
            }
            (live_succs, live_preds)
        };

        // Pass 0: runtime `IsReferenceOrContainsReferences<T>()` RGCTX diamond:
        //   list._version = list._version + 1;
        //   if (!IsRefOrContainsRefs(typeof(T))) {
        //       list._size = 0;
        //   } else {
        //       old_size = list._size; list._size = 0;
        //       if (old_size > 0) Array.Clear(list._items, 0, old_size);
        //   }
        let mut changed = true;
        while changed {
            changed = false;
            let (live_succs, live_preds) = build_edges(self.f, forced);
            for &b in blocks {
                let head = self.block_index(b);
                if forced.contains_key(&head) {
                    continue;
                }
                let head_ops = by_block.get(&head).unwrap_or(&empty);
                let Some(&cb_op) = head_ops.last() else {
                    continue;
                };
                if self.op(cb_op).code() != OpCode::Cbranch {
                    continue;
                }
                let fb = self.f.block(b);
                if fb.size_out() != 2 {
                    continue;
                }
                let false_out = self.block_index(fb.get_out(0));
                let true_out = self.block_index(fb.get_out(1));

                let mut pre_chain = vec![head];
                let mut cur = head;
                for _ in 0..6 {
                    let Some(pred) =
                        self.only_way_in(cur, by_block, &live_succs, &live_preds, None)
                    else {
                        break;
                    };
                    if pre_chain.contains(&pred) {
                        break;
                    }
                    pre_chain.push(pred);
                    cur = pred;
                }
                pre_chain.reverse();
                let pre_set: HashSet<i32> = pre_chain.iter().copied().collect();

                let cond_vn = self.op(cb_op).get_in(1);
                let flip = self.op(cb_op).is_boolean_flip();
                let Some((check_call, check_elem_ty, true_out_is_ref, cond_ops)) =
                    self.is_ref_check_branch(cond_vn, flip, &pre_set)
                else {
                    continue;
                };
                let (ref_arm, val_arm) = if true_out_is_ref {
                    (true_out, false_out)
                } else {
                    (false_out, true_out)
                };
                if ref_arm == val_arm || ref_arm == head || val_arm == head {
                    continue;
                }
                if live_preds.get(&val_arm).map(Vec::as_slice) != Some(&[head])
                    || live_preds.get(&ref_arm).map(Vec::as_slice) != Some(&[head])
                {
                    continue;
                }

                // Verify `val_arm`: single `list._size = 0` store and no other side effects.
                let val_ops = by_block.get(&val_arm).unwrap_or(&empty);
                let val_succs = live_succs.get(&val_arm).cloned().unwrap_or_default();
                let mut val_size_zero: Option<(OpId, Ty, VarnodeId)> = None;
                let mut val_void_ret = false;
                let mut val_ok = true;
                for &o in val_ops {
                    if self.dropped.contains(&o) {
                        continue;
                    }
                    let op = self.op(o);
                    match op.code() {
                        OpCode::Indirect | OpCode::Multiequal | OpCode::Branch => {}
                        OpCode::Copy => {
                            // A global that keeps its value is no write.
                            let src = op.get_in(0);
                            if op.get_out().is_some_and(|out| {
                                self.space(out) == "ram"
                                    && (self.space(src) != "ram"
                                        || self.f.vn(out).get_offset()
                                            != self.f.vn(src).get_offset())
                            }) {
                                val_ok = false;
                                break;
                            }
                        }
                        OpCode::Return => {
                            if op.num_input() <= 1 {
                                val_void_ret = true;
                            } else {
                                val_ok = false;
                                break;
                            }
                        }
                        OpCode::Store => {
                            if val_size_zero.is_some()
                                || self.constant(self.peel_int(op.get_in(2))) != Some(0)
                            {
                                val_ok = false;
                                break;
                            }
                            if let Ok(Some(Place::Field {
                                owner,
                                field,
                                owner_ty,
                                object,
                                ..
                            })) = self.place_of(op.get_in(1))
                                && let Some(info) = self.list_info(&owner_ty)
                                && owner == info.def
                                && field == info.size_field
                                && info.elem_ty == check_elem_ty
                            {
                                val_size_zero = Some((o, owner_ty, object));
                            } else {
                                val_ok = false;
                                break;
                            }
                        }
                        OpCode::Call | OpCode::Callind | OpCode::Cbranch | OpCode::Branchind => {
                            val_ok = false;
                            break;
                        }
                        _ => {}
                    }
                }
                let Some((val_size_op, list_ty, list_vn)) = val_size_zero else {
                    continue;
                };
                if !val_ok {
                    continue;
                }
                let Some(info) = self.list_info(&list_ty) else {
                    continue;
                };
                let val_exit: Option<i32> = if val_void_ret && val_succs.is_empty() {
                    None
                } else if !val_void_ret && val_succs.len() == 1 {
                    Some(val_succs[0])
                } else {
                    continue;
                };

                // Verify `ref_arm`: `old_size = list._size`, `list._size = 0`,
                // `if (old_size > 0) Array.Clear(list._items, 0, old_size)`,
                // exiting to the exact same `val_exit` (or void `Return`).
                let ref_ops = by_block.get(&ref_arm).unwrap_or(&empty);
                let Some(&ref_cb) = ref_ops.last() else {
                    continue;
                };
                if self.op(ref_cb).code() != OpCode::Cbranch || forced.contains_key(&ref_arm) {
                    continue;
                }
                let Some(&ref_bid) = by_index.get(&ref_arm) else {
                    continue;
                };
                let ref_fb = self.f.block(ref_bid);
                if ref_fb.size_out() != 2 {
                    continue;
                }
                let ref_false = self.block_index(ref_fb.get_out(0));
                let ref_true = self.block_index(ref_fb.get_out(1));
                let ref_set: HashSet<i32> = [ref_arm].into_iter().collect();
                let Some((size_vn_raw, ref_true_is_gt, _)) = self.signed_gt_zero_branch(
                    self.op(ref_cb).get_in(1),
                    self.op(ref_cb).is_boolean_flip(),
                    &ref_set,
                ) else {
                    continue;
                };
                let (clear_arm, ref_skip) = if ref_true_is_gt {
                    (ref_true, ref_false)
                } else {
                    (ref_false, ref_true)
                };
                if clear_arm == ref_skip
                    || clear_arm == ref_arm
                    || clear_arm == head
                    || live_preds.get(&clear_arm).map(Vec::as_slice) != Some(&[ref_arm])
                {
                    continue;
                }
                let is_void_ret_blk = |blk: i32| -> bool {
                    live_succs.get(&blk).is_some_and(Vec::is_empty)
                        && by_block.get(&blk).unwrap_or(&empty).iter().all(|&o| {
                            self.dropped.contains(&o)
                                || match self.op(o).code() {
                                    OpCode::Indirect | OpCode::Multiequal => true,
                                    OpCode::Copy => self.op(o).get_out().is_some_and(|out| {
                                        let src = self.op(o).get_in(0);
                                        self.space(out) == "ram"
                                            && self.space(src) == "ram"
                                            && self.f.vn(out).get_offset()
                                                == self.f.vn(src).get_offset()
                                    }),
                                    OpCode::Return => self.op(o).num_input() <= 1,
                                    _ => false,
                                }
                        })
                };
                let clear_succs = live_succs.get(&clear_arm).cloned().unwrap_or_default();
                let exits_match = match val_exit {
                    Some(join) => {
                        ref_skip == join
                            && (clear_succs == vec![join]
                                || (clear_succs.is_empty() && is_void_ret_blk(join)))
                    }
                    None => {
                        is_void_ret_blk(ref_skip)
                            && (clear_succs.is_empty()
                                || (clear_succs.len() == 1 && is_void_ret_blk(clear_succs[0])))
                    }
                };
                if !exits_match {
                    continue;
                }
                let size_vn = self.peel_int(size_vn_raw);
                let Some(old_size_load_op) = self.f.vn(size_vn).get_def() else {
                    continue;
                };
                if self.op(old_size_load_op).code() != OpCode::Load
                    || !ref_ops.contains(&old_size_load_op)
                {
                    continue;
                }
                let Ok(Some(Place::Field {
                    owner: so,
                    field: sf,
                    object: sobj,
                    ..
                })) = self.place_of(self.op(old_size_load_op).get_in(1))
                else {
                    continue;
                };
                if so != info.def || sf != info.size_field || !self.same_vn(sobj, list_vn) {
                    continue;
                }
                // Check `ref_arm` has ONLY `list._size = 0` store and no calls.
                let mut ref_size_zero = false;
                let mut ref_ok = true;
                for &o in ref_ops {
                    if o == ref_cb || self.dropped.contains(&o) {
                        continue;
                    }
                    let op = self.op(o);
                    match op.code() {
                        OpCode::Call | OpCode::Callind | OpCode::Return => {
                            ref_ok = false;
                            break;
                        }
                        OpCode::Store => {
                            if ref_size_zero
                                || self.constant(self.peel_int(op.get_in(2))) != Some(0)
                            {
                                ref_ok = false;
                                break;
                            }
                            if let Ok(Some(Place::Field {
                                owner,
                                field,
                                object,
                                ..
                            })) = self.place_of(op.get_in(1))
                                && owner == info.def
                                && field == info.size_field
                                && self.same_vn(object, list_vn)
                            {
                                ref_size_zero = true;
                            } else {
                                ref_ok = false;
                                break;
                            }
                        }
                        _ => {}
                    }
                }
                if !ref_ok || !ref_size_zero {
                    continue;
                }
                // Check `clear_arm` has single `Array.Clear(list._items, 0, old_size)` call.
                let clear_ops = by_block.get(&clear_arm).unwrap_or(&empty);
                let mut clear_call = None;
                let mut clear_ok = true;
                for &o in clear_ops {
                    if self.dropped.contains(&o) {
                        continue;
                    }
                    let op = self.op(o);
                    match op.code() {
                        OpCode::Indirect | OpCode::Multiequal | OpCode::Branch => {}
                        OpCode::Return => {
                            if !clear_succs.is_empty() || op.num_input() > 1 {
                                clear_ok = false;
                                break;
                            }
                        }
                        OpCode::Store | OpCode::Callind | OpCode::Cbranch | OpCode::Branchind => {
                            clear_ok = false;
                            break;
                        }
                        OpCode::Call => {
                            if self.is_pure_runtime_init_call(op) {
                                continue;
                            }
                            if clear_call.is_some()
                                || !self.is_array_clear_call(op)
                                || op.num_input() < 4
                            {
                                clear_ok = false;
                                break;
                            }
                            let arr_arg = self.peel_copy_cast(op.get_in(1));
                            let idx_arg = self.peel_int(op.get_in(2));
                            let len_arg = self.peel_int(op.get_in(3));
                            if self.constant(idx_arg) != Some(0) || !self.same_vn(len_arg, size_vn)
                            {
                                clear_ok = false;
                                break;
                            }
                            let Some(arr_def) = self.f.vn(arr_arg).get_def() else {
                                clear_ok = false;
                                break;
                            };
                            if self.op(arr_def).code() != OpCode::Load {
                                clear_ok = false;
                                break;
                            }
                            let Ok(Some(Place::Field {
                                owner: ao,
                                field: af,
                                object: aobj,
                                ..
                            })) = self.place_of(self.op(arr_def).get_in(1))
                            else {
                                clear_ok = false;
                                break;
                            };
                            if ao != info.def
                                || af != info.items_field
                                || !self.same_vn(aobj, list_vn)
                            {
                                clear_ok = false;
                                break;
                            }
                            clear_call = Some(o);
                        }
                        _ => {}
                    }
                }
                if !clear_ok || clear_call.is_none() {
                    continue;
                }

                // Match `list._version = list._version + 1` in `pre_ops` with no
                // intervening non-init calls other than `check_call`.
                let mut pre_ops: Vec<OpId> = Vec::new();
                for &pb in &pre_chain {
                    for &o in by_block.get(&pb).unwrap_or(&empty) {
                        if o == cb_op {
                            break;
                        }
                        if !self.dropped.contains(&o) && !self.synthetic_calls.contains_key(&o) {
                            pre_ops.push(o);
                        }
                    }
                }
                let mut ver_match: Option<(usize, usize, OpId, OpId, OpId)> = None;
                let mut blocked = false;
                for (i, &o) in pre_ops.iter().enumerate().rev() {
                    if o == check_call {
                        continue;
                    }
                    let op = self.op(o);
                    match op.code() {
                        OpCode::Callind => {
                            blocked = true;
                            break;
                        }
                        OpCode::Call if !self.is_pure_runtime_init_call(op) => {
                            blocked = true;
                            break;
                        }
                        OpCode::Store => {
                            if let Ok(Some(Place::Field {
                                owner,
                                field,
                                object,
                                ..
                            })) = self.place_of(op.get_in(1))
                                && owner == info.def
                                && field == info.version_field
                                && self.same_vn(object, list_vn)
                            {
                                let val = self.peel_int(op.get_in(2));
                                if let Some(add_op) = self.f.vn(val).get_def()
                                    && self.op(add_op).code() == OpCode::IntAdd
                                {
                                    let a = self.op(add_op).get_in(0);
                                    let b_in = self.op(add_op).get_in(1);
                                    let base = if self.constant(b_in) == Some(1) {
                                        Some(self.peel_int(a))
                                    } else if self.constant(a) == Some(1) {
                                        Some(self.peel_int(b_in))
                                    } else {
                                        None
                                    };
                                    if let Some(base_vn) = base
                                        && let Some(ver_load_op) = self.f.vn(base_vn).get_def()
                                        && let Some(vlp) =
                                            pre_ops.iter().position(|&p| p == ver_load_op)
                                        && vlp < i
                                        && self.op(ver_load_op).code() == OpCode::Load
                                        && let Ok(Some(Place::Field {
                                            owner: lo,
                                            field: lf,
                                            object: lobj,
                                            ..
                                        })) = self.place_of(self.op(ver_load_op).get_in(1))
                                        && lo == info.def
                                        && lf == info.version_field
                                        && self.same_vn(lobj, list_vn)
                                    {
                                        ver_match = Some((vlp, i, ver_load_op, add_op, o));
                                        break;
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                }
                if blocked {
                    continue;
                }
                let Some((_, _, ver_load_op, ver_add_op, ver_store_op)) = ver_match else {
                    continue;
                };

                // Check no non-ram value computed in the dropped diamond escapes.
                let mut diamond_ops: HashSet<OpId> = HashSet::default();
                diamond_ops.extend(ref_ops.iter().copied());
                diamond_ops.extend(clear_ops.iter().copied());
                if val_exit.is_some() {
                    diamond_ops.extend(val_ops.iter().copied());
                }
                let arm_escapes = diamond_ops.iter().any(|&o| {
                    let op = self.op(o);
                    if op.code() == OpCode::Indirect {
                        return false;
                    }
                    let Some(out) = op.get_out() else {
                        return false;
                    };
                    if self.space(out) == "ram" {
                        return false;
                    }
                    self.f.vn(out).descend().iter().any(|&u| {
                        if diamond_ops.contains(&u) {
                            return false;
                        }
                        !self.is_dead_clobber_use(out, &diamond_ops)
                    })
                });
                if arm_escapes {
                    continue;
                }

                let mut drop_set: HashSet<OpId> = HashSet::default();
                drop_set.insert(ver_load_op);
                drop_set.insert(ver_add_op);
                drop_set.insert(check_call);
                drop_set.extend(cond_ops.iter().copied());
                if val_exit.is_none() {
                    drop_set.insert(val_size_op);
                }
                loop {
                    let mut grew = false;
                    for &o in &pre_ops {
                        if drop_set.contains(&o) || o == ver_store_op {
                            continue;
                        }
                        let op = self.op(o);
                        let pure_rgctx = op.code() == OpCode::Load
                            && op.get_out().is_some_and(|out| {
                                matches!(
                                    self.sem(out).ok(),
                                    Some(
                                        Sem::Usage(_)
                                            | Sem::MethodClass(_)
                                            | Sem::SpecClassRgctx(_)
                                            | Sem::RgctxMethod(_)
                                            | Sem::ClassTy(_)
                                            | Sem::TypeTy(_)
                                    )
                                )
                            });
                        if !pure_rgctx
                            && !matches!(
                                op.code(),
                                OpCode::Copy
                                    | OpCode::Cast
                                    | OpCode::IntSext
                                    | OpCode::IntZext
                                    | OpCode::Subpiece
                                    | OpCode::IntAdd
                                    | OpCode::Ptradd
                            )
                        {
                            continue;
                        }
                        let Some(out) = op.get_out() else { continue };
                        if self.space(out) == "ram" {
                            continue;
                        }
                        let uses = self.f.vn(out).descend();
                        if !uses.is_empty()
                            && uses.iter().all(|u| {
                                drop_set.contains(u)
                                    || diamond_ops.contains(u)
                                    || *u == ver_store_op
                                    || *u == cb_op
                            })
                            && drop_set.insert(o)
                        {
                            grew = true;
                        }
                    }
                    if !grew {
                        break;
                    }
                }
                let dropped_escapes = drop_set.iter().any(|&o| {
                    let Some(out) = self.op(o).get_out() else {
                        return false;
                    };
                    if self.space(out) == "ram" {
                        return false;
                    }
                    self.f.vn(out).descend().iter().any(|u| {
                        !drop_set.contains(u)
                            && !diamond_ops.contains(u)
                            && *u != ver_store_op
                            && *u != cb_op
                    })
                });
                if dropped_escapes {
                    continue;
                }

                let target_blk = val_exit.unwrap_or(val_arm);
                forced.insert(head, target_blk);
                if let Some(seeds) = eh_seed_lps
                    && let Some(&lp) = seeds
                        .get(&clear_arm)
                        .or_else(|| seeds.get(&ref_arm))
                        .or_else(|| seeds.get(&val_arm))
                {
                    transferred_eh_seeds.entry(head).or_insert(lp);
                }
                self.dropped.extend(drop_set);
                let clear_callee = Callee {
                    method: info.clear_method,
                    spec: Some(crate::registration::MethodSpec {
                        method: info.clear_method,
                        class_args: vec![info.elem_ty.clone()],
                        method_args: Vec::new(),
                    }),
                    ret: Ty::Primitive(kind::VOID),
                    is_static: false,
                };
                self.synthetic_calls
                    .insert(ver_store_op, (clear_callee, list_vn));
                changed = true;
                break;
            }
        }

        // Pass 1: guarded `Array.Clear` form (reference types / ref-containing structs).
        let mut changed = true;
        while changed {
            changed = false;
            let (live_succs, live_preds) = build_edges(self.f, forced);
            for &b in blocks {
                let head = self.block_index(b);
                if forced.contains_key(&head) {
                    continue;
                }
                let head_ops = by_block.get(&head).unwrap_or(&empty);
                let Some(&cb_op) = head_ops.last() else {
                    continue;
                };
                if self.op(cb_op).code() != OpCode::Cbranch {
                    continue;
                }
                let fb = self.f.block(b);
                if fb.size_out() != 2 {
                    continue;
                }
                let false_out = self.block_index(fb.get_out(0));
                let true_out = self.block_index(fb.get_out(1));

                let mut pre_chain = vec![head];
                let mut cur = head;
                for _ in 0..6 {
                    let Some(pred) =
                        self.only_way_in(cur, by_block, &live_succs, &live_preds, None)
                    else {
                        break;
                    };
                    if pre_chain.contains(&pred) {
                        break;
                    }
                    pre_chain.push(pred);
                    cur = pred;
                }
                pre_chain.reverse();
                let pre_set: HashSet<i32> = pre_chain.iter().copied().collect();

                let cond_vn = self.op(cb_op).get_in(1);
                let flip = self.op(cb_op).is_boolean_flip();
                let Some((size_vn_raw, true_out_is_gt, cond_ops)) =
                    self.signed_gt_zero_branch(cond_vn, flip, &pre_set)
                else {
                    continue;
                };
                let (clear_arm, join) = if true_out_is_gt {
                    (true_out, false_out)
                } else {
                    (false_out, true_out)
                };
                if clear_arm == join || clear_arm == head {
                    continue;
                }
                if live_preds.get(&clear_arm).map(Vec::as_slice) != Some(&[head]) {
                    continue;
                }
                // Walk forced-init chain inside `clear_arm` if present.
                let mut clear_chain = vec![clear_arm];
                let mut clear_cur = clear_arm;
                for _ in 0..4 {
                    if !forced.contains_key(&clear_cur) {
                        break;
                    }
                    let Some(&next) = live_succs.get(&clear_cur).and_then(|s| s.first()) else {
                        break;
                    };
                    if next == join
                        || clear_chain.contains(&next)
                        || next == head
                        || live_preds.get(&next).map(Vec::as_slice) != Some(&[clear_cur])
                    {
                        break;
                    }
                    clear_chain.push(next);
                    clear_cur = next;
                }
                let clear_tail = *clear_chain.last().unwrap();
                let clear_succs = live_succs.get(&clear_tail).cloned().unwrap_or_default();
                let join_is_void_ret = live_succs.get(&join).is_some_and(Vec::is_empty)
                    && by_block.get(&join).unwrap_or(&empty).iter().all(|&o| {
                        self.dropped.contains(&o)
                            || match self.op(o).code() {
                                OpCode::Indirect | OpCode::Multiequal => true,
                                OpCode::Copy => self
                                    .op(o)
                                    .get_out()
                                    .is_some_and(|out| self.space(out) == "ram"),
                                OpCode::Return => self.op(o).num_input() <= 1,
                                _ => false,
                            }
                    });
                let tail_return_clear = clear_succs.is_empty() && join_is_void_ret;
                let hoisted_join_branch = clear_succs.len() == 2
                    && !forced.contains_key(&clear_tail)
                    && live_succs.get(&join).map(Vec::as_slice) == Some(clear_succs.as_slice())
                    && by_block
                        .get(&clear_tail)
                        .and_then(|ops| ops.last())
                        .zip(by_block.get(&join).and_then(|ops| ops.last()))
                        .is_some_and(|(&c_cb, &j_cb)| {
                            let cop = self.op(c_cb);
                            let jop = self.op(j_cb);
                            if cop.code() != OpCode::Cbranch || jop.code() != OpCode::Cbranch {
                                return false;
                            }
                            let cmp_of = |t: &mut Self, mut v: VarnodeId, mut flip: bool| {
                                for _ in 0..4 {
                                    let Some(d) = t.def(v) else { break };
                                    match d.code() {
                                        OpCode::Copy | OpCode::Cast => v = d.get_in(0),
                                        OpCode::BoolNegate => {
                                            flip = !flip;
                                            v = d.get_in(0);
                                        }
                                        OpCode::IntEqual | OpCode::IntNotequal => {
                                            let is_eq = (d.code() == OpCode::IntEqual) ^ flip;
                                            let (a, b) = (d.get_in(0), d.get_in(1));
                                            let target = if t.constant(b) == Some(0) {
                                                a
                                            } else if t.constant(a) == Some(0) {
                                                b
                                            } else {
                                                return None;
                                            };
                                            let load_place = t
                                                .def(t.peel_copy_cast(target))
                                                .filter(|ld| ld.code() == OpCode::Load)
                                                .and_then(|ld| t.place_of(ld.get_in(1)).ok().flatten());
                                            return Some((is_eq, target, load_place));
                                        }
                                        _ => break,
                                    }
                                }
                                None
                            };
                            let Some((ce, cv, cp)) = cmp_of(self, cop.get_in(1), cop.is_boolean_flip())
                            else {
                                return false;
                            };
                            let Some((je, jv, jp)) = cmp_of(self, jop.get_in(1), jop.is_boolean_flip())
                            else {
                                return false;
                            };
                            ce == je
                                && (self.same_vn(cv, jv)
                                    || matches!((cp, jp), (Some(a), Some(b)) if self.same_place(&a, &b)))
                        });

                // Match `old_size = list._size`. It may live in `pre_chain` or in a
                // dominating block (e.g. a `for (i < list.Count)` loop header right
                // before `list.Clear()`).
                let size_vn = self.peel_int(size_vn_raw);
                let Some(old_size_load_op) = self.f.vn(size_vn).get_def() else {
                    continue;
                };
                if self.op(old_size_load_op).code() != OpCode::Load {
                    continue;
                }
                let Ok(Some(Place::Field {
                    owner: size_owner,
                    field: size_field,
                    owner_ty: list_ty,
                    object: list_vn,
                    ..
                })) = self.place_of(self.op(old_size_load_op).get_in(1))
                else {
                    continue;
                };
                let Some(info) = self.list_info(&list_ty) else {
                    continue;
                };
                if size_owner != info.def || size_field != info.size_field {
                    continue;
                }
                // The null check of what is read again after `Array.Clear`: the list,
                // which is not null.
                let rechecks_list = clear_succs.len() == 2
                    && clear_succs.contains(&join)
                    && !forced.contains_key(&clear_tail)
                    && by_block
                        .get(&clear_tail)
                        .and_then(|ops| ops.last())
                        .is_some_and(|&cb| {
                            let op = self.op(cb);
                            let taken = by_index
                                .get(&clear_tail)
                                .map(|&t| self.block_index(self.f.block(t).get_out(1)));
                            op.code() == OpCode::Cbranch
                                && self
                                    .null_test(op.get_in(1), op.is_boolean_flip())
                                    .is_some_and(|(v, true_is_null)| {
                                        (taken == Some(join)) != true_is_null
                                            && self.loads_same_place(list_vn, v)
                                    })
                        });
                let hoisted_join_branch = hoisted_join_branch || rechecks_list;
                if !tail_return_clear && !hoisted_join_branch && clear_succs != vec![join] {
                    continue;
                }

                // Flatten active ops in `pre_chain` before `cb_op`.
                let mut pre_ops: Vec<OpId> = Vec::new();
                for &pb in &pre_chain {
                    for &o in by_block.get(&pb).unwrap_or(&empty) {
                        if o == cb_op {
                            break;
                        }
                        if !self.dropped.contains(&o) && !self.synthetic_calls.contains_key(&o) {
                            pre_ops.push(o);
                        }
                    }
                }
                let old_size_pos = pre_ops.iter().position(|&o| o == old_size_load_op);

                // Find `list._size = 0` and `list._version = list._version + 1` in `pre_ops`
                // with no intervening non-init calls before `cb_op`.
                let mut size_zero_match: Option<(usize, OpId)> = None;
                let mut ver_match: Option<(usize, usize, OpId, OpId, OpId)> = None;
                let mut blocked = false;
                for (i, &o) in pre_ops.iter().enumerate().rev() {
                    let op = self.op(o);
                    match op.code() {
                        OpCode::Callind => {
                            blocked = true;
                            break;
                        }
                        OpCode::Call if !self.is_pure_runtime_init_call(op) => {
                            blocked = true;
                            break;
                        }
                        OpCode::Store => {
                            if let Ok(Some(Place::Field {
                                owner,
                                field,
                                object,
                                ..
                            })) = self.place_of(op.get_in(1))
                                && owner == info.def
                                && self.same_vn(object, list_vn)
                            {
                                if field == info.size_field
                                    && size_zero_match.is_none()
                                    && old_size_pos.is_none_or(|p| i > p)
                                    && self.constant(self.peel_int(op.get_in(2))) == Some(0)
                                {
                                    size_zero_match = Some((i, o));
                                } else if field == info.version_field && ver_match.is_none() {
                                    let val = self.peel_int(op.get_in(2));
                                    if let Some(add_op) = self.f.vn(val).get_def()
                                        && self.op(add_op).code() == OpCode::IntAdd
                                    {
                                        let a = self.op(add_op).get_in(0);
                                        let b = self.op(add_op).get_in(1);
                                        let base = if self.constant(b) == Some(1) {
                                            Some(self.peel_int(a))
                                        } else if self.constant(a) == Some(1) {
                                            Some(self.peel_int(b))
                                        } else {
                                            None
                                        };
                                        if let Some(base_vn) = base
                                            && let Some(ver_load_op) = self.f.vn(base_vn).get_def()
                                            && let Some(vlp) =
                                                pre_ops.iter().position(|&p| p == ver_load_op)
                                            && vlp < i
                                            && self.op(ver_load_op).code() == OpCode::Load
                                            && let Ok(Some(Place::Field {
                                                owner: lo,
                                                field: lf,
                                                object: lobj,
                                                ..
                                            })) = self.place_of(self.op(ver_load_op).get_in(1))
                                            && lo == info.def
                                            && lf == info.version_field
                                            && self.same_vn(lobj, list_vn)
                                        {
                                            ver_match = Some((vlp, i, ver_load_op, add_op, o));
                                        }
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                    if size_zero_match.is_some() && ver_match.is_some() {
                        break;
                    }
                }
                if blocked {
                    continue;
                }
                let (
                    Some((size_zero_pos, size_zero_op)),
                    Some((ver_load_pos, ver_store_pos, ver_load_op, ver_add_op, ver_store_op)),
                ) = (size_zero_match, ver_match)
                else {
                    continue;
                };
                let earliest = old_size_pos
                    .map_or(ver_load_pos, |p| p.min(ver_load_pos))
                    .min(size_zero_pos);
                let has_intervening_call = pre_ops[earliest..].iter().any(|&o| {
                    let op = self.op(o);
                    op.code() == OpCode::Callind
                        || (op.code() == OpCode::Call && !self.is_pure_runtime_init_call(op))
                });
                if has_intervening_call {
                    continue;
                }

                // Verify `clear_chain`: single `Array.Clear(list._items, 0, old_size)` call
                // with no other observable side effects.
                let mut clear_ops_all: Vec<OpId> = Vec::new();
                let mut array_clear_call: Option<OpId> = None;
                let mut clear_void_ret = false;
                let mut clear_ok = true;
                for &cb in &clear_chain {
                    for &o in by_block.get(&cb).unwrap_or(&empty) {
                        clear_ops_all.push(o);
                        if self.dropped.contains(&o) {
                            continue;
                        }
                        let op = self.op(o);
                        match op.code() {
                            OpCode::Indirect | OpCode::Multiequal | OpCode::Branch => {}
                            OpCode::Return => {
                                if tail_return_clear && cb == clear_tail && op.num_input() <= 1 {
                                    clear_void_ret = true;
                                } else {
                                    clear_ok = false;
                                    break;
                                }
                            }
                            OpCode::Cbranch => {
                                if !forced.contains_key(&cb)
                                    && !(hoisted_join_branch
                                        && cb == clear_tail
                                        && array_clear_call.is_some())
                                {
                                    clear_ok = false;
                                    break;
                                }
                            }
                            OpCode::Store | OpCode::Callind => {
                                clear_ok = false;
                                break;
                            }
                            OpCode::Call => {
                                if self.is_pure_runtime_init_call(op) {
                                    continue;
                                }
                                if array_clear_call.is_some()
                                    || !self.is_array_clear_call(op)
                                    || op.num_input() < 4
                                {
                                    clear_ok = false;
                                    break;
                                }
                                // Check `Array.Clear(list._items, 0, old_size)`.
                                let arr_arg = self.peel_copy_cast(op.get_in(1));
                                let idx_arg = self.peel_int(op.get_in(2));
                                let len_arg = self.peel_int(op.get_in(3));
                                if self.constant(idx_arg) != Some(0)
                                    || !self.same_vn(len_arg, size_vn)
                                {
                                    clear_ok = false;
                                    break;
                                }
                                let Some(arr_def) = self.f.vn(arr_arg).get_def() else {
                                    clear_ok = false;
                                    break;
                                };
                                if self.op(arr_def).code() != OpCode::Load {
                                    clear_ok = false;
                                    break;
                                }
                                let Ok(Some(Place::Field {
                                    owner: ao,
                                    field: af,
                                    object: aobj,
                                    ..
                                })) = self.place_of(self.op(arr_def).get_in(1))
                                else {
                                    clear_ok = false;
                                    break;
                                };
                                if ao != info.def
                                    || af != info.items_field
                                    || !self.same_vn(aobj, list_vn)
                                {
                                    clear_ok = false;
                                    break;
                                }
                                array_clear_call = Some(o);
                            }
                            _ => {}
                        }
                    }
                    if !clear_ok {
                        break;
                    }
                }
                let Some(array_clear_call) = array_clear_call else {
                    continue;
                };
                if !clear_ok || (tail_return_clear && !clear_void_ret) {
                    continue;
                }
                // If `items` was loaded in `pre_ops` rather than `clear_chain`, we must
                // drop it too (and verify it doesn't escape).
                let clear_op_set: HashSet<OpId> = clear_ops_all.iter().copied().collect();
                let arr_load_op = self
                    .f
                    .vn(self.peel_copy_cast(self.op(array_clear_call).get_in(1)))
                    .get_def()
                    .unwrap();
                let arr_in_pre = !clear_op_set.contains(&arr_load_op);
                if arr_in_pre && !pre_ops.contains(&arr_load_op) {
                    continue;
                }

                // Ensure no computed non-ram value in `clear_chain` escapes outside `clear_chain`.
                let join_pred_indices = by_index.get(&join).and_then(|&jb_id| {
                    let jb = self.f.block(jb_id);
                    let ci = (0..jb.size_in())
                        .find(|&i| self.block_index(jb.get_in(i)) == clear_tail)?
                        as i32;
                    let hi =
                        (0..jb.size_in()).find(|&i| self.block_index(jb.get_in(i)) == head)? as i32;
                    Some((ci, hi))
                });
                // `this.items` read again after `Array.Clear` is the value read before
                // it: `Clear` writes nothing but the list and its array. So is a class
                // read again because the call overwrote its register.
                let mut reloads: HashSet<OpId> = HashSet::default();
                for &o in &clear_ops_all {
                    let op = self.op(o);
                    let (Some(out), Some((ci, hi))) = (op.get_out(), join_pred_indices) else {
                        continue;
                    };
                    if !matches!(op.code(), OpCode::Load | OpCode::Copy | OpCode::Cast) {
                        continue;
                    }
                    let mut same = true;
                    for &u in self.f.vn(out).descend() {
                        if clear_op_set.contains(&u) {
                            continue;
                        }
                        let uop = self.op(u);
                        if uop.code() != OpCode::Multiequal
                            || uop.get_parent().map(|b| self.block_index(b)) != Some(join)
                            || uop.get_in(ci) != out
                        {
                            same = same && self.is_dead_clobber_use(out, &clear_op_set);
                            continue;
                        }
                        let before = self.past_clobbers(uop.get_in(hi));
                        // Metadata: a class, or where its static fields are.
                        match (self.sem(before), self.sem(out)) {
                            (Ok(Sem::Statics(a)), Ok(Sem::Statics(b))) if a == b => continue,
                            (Ok(Sem::Usage(a)), Ok(Sem::Usage(b))) if a == b => continue,
                            _ => {}
                        }
                        same = same && self.loads_same_place(before, out);
                    }
                    if same {
                        reloads.insert(o);
                    }
                }
                let clear_escapes = clear_ops_all.iter().any(|&o| {
                    let op = self.op(o);
                    if op.code() == OpCode::Indirect || reloads.contains(&o) {
                        return false;
                    }
                    let Some(out) = op.get_out() else {
                        return false;
                    };
                    if self.space(out) == "ram" {
                        return false;
                    }
                    self.f.vn(out).descend().iter().any(|&u| {
                        if clear_op_set.contains(&u) {
                            return false;
                        }
                        if self.is_dead_clobber_use(out, &clear_op_set) {
                            return false;
                        }
                        if matches!(op.code(), OpCode::Copy | OpCode::Cast)
                            && let Some((ci, hi)) = join_pred_indices
                        {
                            let uop = self.op(u);
                            if uop.code() == OpCode::Multiequal
                                && uop.get_parent().map(|b| self.block_index(b)) == Some(join)
                                && uop.get_in(ci) == out
                            {
                                let src = self.past_clobbers(op.get_in(0));
                                let defined_in_clear = self
                                    .f
                                    .vn(src)
                                    .get_def()
                                    .is_some_and(|d| clear_op_set.contains(&d));
                                if !defined_in_clear {
                                    let head_src = self.past_clobbers(uop.get_in(hi));
                                    if self.same_vn(src, head_src)
                                        || (self.constant(src).is_some()
                                            && self.constant(src) == self.constant(head_src))
                                    {
                                        return false;
                                    }
                                }
                            }
                        }
                        true
                    })
                });
                if clear_escapes {
                    continue;
                }

                // Anchor the synthetic `list.Clear()` call on the later of
                // `size_zero_op` and `ver_store_op`, dropping the earlier store and
                // all dead private-field/branch ops.
                let (drop_store, anchor_op) = if size_zero_pos < ver_store_pos {
                    (size_zero_op, ver_store_op)
                } else {
                    (ver_store_op, size_zero_op)
                };
                let mut drop_set: HashSet<OpId> = HashSet::default();
                drop_set.insert(ver_load_op);
                drop_set.insert(ver_add_op);
                drop_set.insert(drop_store);
                if arr_in_pre {
                    drop_set.insert(arr_load_op);
                }
                drop_set.extend(cond_ops.iter().copied());
                let expand_drop = |t: &Self, drop_set: &mut HashSet<OpId>| {
                    loop {
                        let mut grew = false;
                        for &o in &pre_ops {
                            if drop_set.contains(&o) || o == anchor_op {
                                continue;
                            }
                            let op = t.op(o);
                            if !matches!(
                                op.code(),
                                OpCode::Copy
                                    | OpCode::Cast
                                    | OpCode::IntSext
                                    | OpCode::IntZext
                                    | OpCode::Subpiece
                                    | OpCode::IntAdd
                                    | OpCode::Ptradd
                            ) {
                                continue;
                            }
                            let Some(out) = op.get_out() else { continue };
                            if t.space(out) == "ram" {
                                continue;
                            }
                            let uses = t.f.vn(out).descend();
                            if !uses.is_empty()
                                && uses.iter().all(|u| {
                                    drop_set.contains(u)
                                        || clear_op_set.contains(u)
                                        || *u == anchor_op
                                        || *u == cb_op
                                })
                                && drop_set.insert(o)
                            {
                                grew = true;
                            }
                        }
                        if !grew {
                            break;
                        }
                    }
                };
                expand_drop(self, &mut drop_set);
                if old_size_pos.is_some()
                    && let Some(size_out) = self.op(old_size_load_op).get_out()
                    && self.f.vn(size_out).descend().iter().all(|u| {
                        drop_set.contains(u)
                            || clear_op_set.contains(u)
                            || *u == anchor_op
                            || *u == cb_op
                    })
                {
                    drop_set.insert(old_size_load_op);
                    expand_drop(self, &mut drop_set);
                }
                let dropped_escapes = drop_set.iter().any(|&o| {
                    let Some(out) = self.op(o).get_out() else {
                        return false;
                    };
                    if self.space(out) == "ram" {
                        return false;
                    }
                    self.f.vn(out).descend().iter().any(|u| {
                        !drop_set.contains(u)
                            && !clear_op_set.contains(u)
                            && *u != anchor_op
                            && *u != cb_op
                    })
                });
                if dropped_escapes {
                    continue;
                }

                forced.insert(head, join);
                if let Some(seeds) = eh_seed_lps
                    && let Some(&lp) = seeds.get(&clear_arm)
                {
                    transferred_eh_seeds.entry(head).or_insert(lp);
                }
                self.dropped.extend(drop_set);
                let clear_callee = Callee {
                    method: info.clear_method,
                    spec: Some(crate::registration::MethodSpec {
                        method: info.clear_method,
                        class_args: vec![info.elem_ty.clone()],
                        method_args: Vec::new(),
                    }),
                    ret: Ty::Primitive(kind::VOID),
                    is_static: false,
                };
                self.synthetic_calls
                    .insert(anchor_op, (clear_callee, list_vn));
                changed = true;
                break;
            }
        }

        // Pass 2: branchless `List<T>.Clear()` (`_size = 0` + `_version++`).
        let mut changed = true;
        while changed {
            changed = false;
            let (_, live_preds) = build_edges(self.f, forced);
            for &b in blocks {
                let idx = self.block_index(b);
                let ops: Vec<OpId> = by_block
                    .get(&idx)
                    .unwrap_or(&empty)
                    .iter()
                    .copied()
                    .filter(|o| !self.dropped.contains(o) && !self.synthetic_calls.contains_key(o))
                    .collect();
                for (i, &size_zero_op) in ops.iter().enumerate() {
                    let op = self.op(size_zero_op);
                    if op.code() != OpCode::Store
                        || self.constant(self.peel_int(op.get_in(2))) != Some(0)
                    {
                        continue;
                    }
                    let Ok(Some(Place::Field {
                        owner,
                        field,
                        owner_ty: list_ty,
                        object: list_vn,
                        ..
                    })) = self.place_of(op.get_in(1))
                    else {
                        continue;
                    };
                    let Some(info) = self.list_info(&list_ty) else {
                        continue;
                    };
                    // Where the elements hold references, this is what is
                    // left once the compiler knew the list to be empty (after
                    // a loop to its end). Any other `Array.Clear` still
                    // names the private `_items` and keeps the method out.
                    if owner != info.def || field != info.size_field {
                        continue;
                    }
                    // Look for a matching `list._version = list._version + 1` in the same
                    // block (either before or after `size_zero_op`) with no intervening
                    // non-init calls or other accesses to `list._size`/`list._version`.
                    let mut ver_match: Option<(usize, usize, OpId, OpId, OpId)> = None;
                    for (j, &vo) in ops.iter().enumerate() {
                        if j == i {
                            continue;
                        }
                        let vop = self.op(vo);
                        if vop.code() != OpCode::Store {
                            continue;
                        }
                        let Ok(Some(Place::Field {
                            owner: vo_owner,
                            field: vo_field,
                            object: vo_obj,
                            ..
                        })) = self.place_of(vop.get_in(1))
                        else {
                            continue;
                        };
                        if vo_owner != info.def
                            || vo_field != info.version_field
                            || !self.same_vn(vo_obj, list_vn)
                        {
                            continue;
                        }
                        let val = self.peel_int(vop.get_in(2));
                        let Some(add_op) = self.f.vn(val).get_def() else {
                            continue;
                        };
                        if self.op(add_op).code() != OpCode::IntAdd {
                            continue;
                        }
                        let a = self.op(add_op).get_in(0);
                        let b_in = self.op(add_op).get_in(1);
                        let base = if self.constant(b_in) == Some(1) {
                            Some(self.peel_int(a))
                        } else if self.constant(a) == Some(1) {
                            Some(self.peel_int(b_in))
                        } else {
                            None
                        };
                        let Some(base_vn) = base else { continue };
                        let Some(ver_load_op) = self.f.vn(base_vn).get_def() else {
                            continue;
                        };
                        if self.op(ver_load_op).code() != OpCode::Load {
                            continue;
                        }
                        let Ok(Some(Place::Field {
                            owner: lo,
                            field: lf,
                            object: lobj,
                            ..
                        })) = self.place_of(self.op(ver_load_op).get_in(1))
                        else {
                            continue;
                        };
                        if lo != info.def
                            || lf != info.version_field
                            || !self.same_vn(lobj, list_vn)
                        {
                            continue;
                        }
                        let vlp = if let Some(p) = ops.iter().position(|&p| p == ver_load_op) {
                            if p >= j {
                                continue;
                            }
                            p
                        } else {
                            // Allow `ver_load_op` (and `add_op`) in a close dominating
                            // ancestor block when every intervening block is pure (no
                            // calls or stores, e.g. a branchless float `fcsel` diamond).
                            let Some(vl_blk) = self
                                .op(ver_load_op)
                                .get_parent()
                                .map(|pb| self.block_index(pb))
                            else {
                                continue;
                            };
                            let mut seen_b: HashSet<i32> = HashSet::default();
                            let mut work_b: Vec<i32> =
                                live_preds.get(&idx).cloned().unwrap_or_default();
                            let mut reached_vl = false;
                            let mut pure_path = !work_b.is_empty();
                            while let Some(pb) = work_b.pop() {
                                if !seen_b.insert(pb) {
                                    continue;
                                }
                                if seen_b.len() > 8 {
                                    pure_path = false;
                                    break;
                                }
                                let p_ops = by_block.get(&pb).unwrap_or(&empty);
                                let start_idx = if pb == vl_blk {
                                    reached_vl = true;
                                    p_ops
                                        .iter()
                                        .position(|&x| x == ver_load_op)
                                        .map_or(p_ops.len(), |pos| pos + 1)
                                } else {
                                    0
                                };
                                for &po in &p_ops[start_idx..] {
                                    if self.dropped.contains(&po) {
                                        continue;
                                    }
                                    let pop = self.op(po);
                                    if matches!(pop.code(), OpCode::Store | OpCode::Callind)
                                        || (pop.code() == OpCode::Call
                                            && !self.is_pure_runtime_init_call(pop))
                                    {
                                        pure_path = false;
                                        break;
                                    }
                                }
                                if !pure_path {
                                    break;
                                }
                                if pb != vl_blk {
                                    let Some(preds) = live_preds.get(&pb) else {
                                        pure_path = false;
                                        break;
                                    };
                                    if preds.is_empty() {
                                        pure_path = false;
                                        break;
                                    }
                                    work_b.extend(preds.iter().copied());
                                }
                            }
                            if !pure_path || !reached_vl {
                                continue;
                            }
                            0
                        };
                        let lo_pos = i.min(vlp);
                        let hi_pos = i.max(j);
                        let blocked = ops[lo_pos..=hi_pos].iter().any(|&mid| {
                            if mid == size_zero_op || mid == vo || mid == ver_load_op {
                                return false;
                            }
                            let mop = self.op(mid);
                            match mop.code() {
                                OpCode::Callind => true,
                                OpCode::Call => !self.is_pure_runtime_init_call(mop),
                                OpCode::Store | OpCode::Load => {
                                    if let Ok(Some(Place::Field {
                                        owner: mo,
                                        field: mf,
                                        object: mobj,
                                        ..
                                    })) = self.place_of(mop.get_in(1))
                                    {
                                        mo == info.def
                                            && (mf == info.size_field || mf == info.version_field)
                                            && self.same_vn(mobj, list_vn)
                                    } else {
                                        false
                                    }
                                }
                                _ => false,
                            }
                        });
                        if !blocked {
                            ver_match = Some((vlp, j, ver_load_op, add_op, vo));
                            break;
                        }
                    }
                    let Some((_, ver_store_pos, ver_load_op, ver_add_op, ver_store_op)) = ver_match
                    else {
                        continue;
                    };
                    let (drop_store, anchor_op) = if i < ver_store_pos {
                        (size_zero_op, ver_store_op)
                    } else {
                        (ver_store_op, size_zero_op)
                    };
                    let mut drop_set: HashSet<OpId> = HashSet::default();
                    drop_set.insert(ver_load_op);
                    drop_set.insert(ver_add_op);
                    drop_set.insert(drop_store);
                    loop {
                        let mut grew = false;
                        for &o in &ops {
                            if drop_set.contains(&o) || o == anchor_op {
                                continue;
                            }
                            let oop = self.op(o);
                            if !matches!(
                                oop.code(),
                                OpCode::Copy
                                    | OpCode::Cast
                                    | OpCode::IntSext
                                    | OpCode::IntZext
                                    | OpCode::Subpiece
                                    | OpCode::IntAdd
                                    | OpCode::Ptradd
                            ) {
                                continue;
                            }
                            let Some(out) = oop.get_out() else { continue };
                            if self.space(out) == "ram" {
                                continue;
                            }
                            let uses = self.f.vn(out).descend();
                            if !uses.is_empty()
                                && uses.iter().all(|u| drop_set.contains(u) || *u == anchor_op)
                                && drop_set.insert(o)
                            {
                                grew = true;
                            }
                        }
                        if !grew {
                            break;
                        }
                    }
                    let dropped_escapes = drop_set.iter().any(|&o| {
                        let Some(out) = self.op(o).get_out() else {
                            return false;
                        };
                        if self.space(out) == "ram" {
                            return false;
                        }
                        self.f
                            .vn(out)
                            .descend()
                            .iter()
                            .any(|u| !drop_set.contains(u) && *u != anchor_op)
                    });
                    if dropped_escapes {
                        continue;
                    }
                    self.dropped.extend(drop_set);
                    let clear_callee = Callee {
                        method: info.clear_method,
                        spec: Some(crate::registration::MethodSpec {
                            method: info.clear_method,
                            class_args: vec![info.elem_ty.clone()],
                            method_args: Vec::new(),
                        }),
                        ret: Ty::Primitive(kind::VOID),
                        is_static: false,
                    };
                    self.synthetic_calls
                        .insert(anchor_op, (clear_callee, list_vn));
                    changed = true;
                    break;
                }
                if changed {
                    break;
                }
            }
        }
        Ok(())
    }
}
