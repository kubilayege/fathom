//! Recovery of inlined `System.Collections.Generic.List<T>.Clear()` calls.
//!
//! Handles both the reference-containing form (`old_size = _size`, `_size = 0`,
//! `_version++`, `if (old_size > 0) Array.Clear(_items, 0, old_size)`) and the
//! branchless value-type form (`_size = 0`, `_version++` when `T` contains no
//! managed references).

use super::*;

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
            let mut live_succs: HashMap<i32, Vec<i32>> = HashMap::new();
            let mut live_preds: HashMap<i32, Vec<i32>> = HashMap::new();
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
                    let Some(preds) = live_preds.get(&cur) else {
                        break;
                    };
                    if preds.len() != 1 {
                        break;
                    }
                    let pred = preds[0];
                    if pre_chain.contains(&pred)
                        || live_succs.get(&pred).map(Vec::as_slice) != Some(&[cur])
                    {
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
                if !tail_return_clear && clear_succs != vec![join] {
                    continue;
                }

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
                                if !forced.contains_key(&cb) {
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
                let unwrap_ssa = |mut v: VarnodeId| -> VarnodeId {
                    for _ in 0..8 {
                        let Some(d) = self.def(v) else { break };
                        if matches!(d.code(), OpCode::Copy | OpCode::Cast | OpCode::Indirect) {
                            v = d.get_in(0);
                        } else {
                            break;
                        }
                    }
                    v
                };
                let clear_escapes = clear_ops_all.iter().any(|&o| {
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
                        if clear_op_set.contains(&u) {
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
                                let src = unwrap_ssa(op.get_in(0));
                                let defined_in_clear = self
                                    .f
                                    .vn(src)
                                    .get_def()
                                    .is_some_and(|d| clear_op_set.contains(&d));
                                if !defined_in_clear {
                                    let head_src = unwrap_ssa(uop.get_in(hi));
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
                let mut drop_set: HashSet<OpId> = HashSet::new();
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

        // Pass 2: branchless value-type `List<T>.Clear()` (`_size = 0` + `_version++`
        // when `T` contains no managed references).
        let mut changed = true;
        while changed {
            changed = false;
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
                    if owner != info.def
                        || field != info.size_field
                        || self.type_contains_references(&info.elem_ty, 0)
                    {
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
                        let Some(vlp) = ops.iter().position(|&p| p == ver_load_op) else {
                            continue;
                        };
                        if vlp >= j || self.op(ver_load_op).code() != OpCode::Load {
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
                    let mut drop_set: HashSet<OpId> = HashSet::new();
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
