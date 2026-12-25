//! Recovery of inlined `System.Collections.Generic.List<T>` operations.
//!
//! IL2CPP frequently inlines `List<T>.Add(T item)` into callers, exposing
//! `List<T>`'s private fields (`_version`, `_items`, `_size`) and its private
//! slow-path helper `AddWithResize(T item)`:
//!
//! ```text
//!   list._version = list._version + 1;
//!   T[] items = list._items;
//!   int size = list._size;
//!   if ((uint)size < (uint)items.Length) {   // fast arm
//!       list._size = size + 1;
//!       items[size] = item;                  // (+ optional WriteBarrier)
//!   } else {                                 // slow arm
//!       list.AddWithResize(item);
//!   }
//! ```
//!
//! Recognizing this exact diamond CFG before `successors`/`order` are built
//! lets us drop the private `_version`/`_items`/`_size`/`Length` ops, force
//! the branch to the slow arm, and rewrite its `AddWithResize(list, item)`
//! call into `List<T>.Add(list, item)`. Because `Add` and `AddWithResize`
//! share the exact same managed signature and ARM64 ABI for every `T`
//! (reference types, primitives, HFA structs, packed structs, indirect
//! structs, and fully shared generics), the existing call emitter handles
//! every argument shape without duplicating ABI logic.

use super::*;

#[derive(Clone, Debug)]
pub(super) struct ListInfo {
    pub(super) def: u32,
    pub(super) elem_ty: Ty,
    pub(super) items_field: u32,
    pub(super) size_field: u32,
    pub(super) version_field: u32,
    pub(super) add_method: u32,
    pub(super) add_with_resize_method: u32,
    pub(super) clear_method: u32,
}

impl<'x, 'e, 'a, 'r> Translator<'x, 'e, 'a, 'r> {
    /// Identifies `System.Collections.Generic.List<T>` and resolves its
    /// private backing fields (`_items`, `_size`, `_version`) and `Add` /
    /// `AddWithResize` / `Clear` methods from metadata.
    pub(super) fn list_info(&self, ty: &Ty) -> Option<ListInfo> {
        let Ty::GenericInst {
            def,
            value_type: false,
            args,
        } = ty
        else {
            return None;
        };
        if args.len() != 1 {
            return None;
        }
        let d = self.rt.metadata.type_def(*def)?;
        if d.namespace != "System.Collections.Generic" || d.name != "List`1" {
            return None;
        }
        let mut items_field = None;
        let mut size_field = None;
        let mut version_field = None;
        for i in 0..u32::from(d.field_count) {
            let field = self.rt.metadata.field(d.field_start + i)?;
            match field.name {
                "_items" => items_field = Some(i),
                "_size" => size_field = Some(i),
                "_version" => version_field = Some(i),
                _ => {}
            }
        }
        let mut add_method = None;
        let mut add_with_resize_method = None;
        let mut clear_method = None;
        for m in d.method_start..d.method_start + u32::from(d.method_count) {
            let method = self.rt.metadata.method(m)?;
            if method.flags & 0x10 != 0 {
                continue;
            }
            match (method.name, method.parameter_count) {
                ("Add", 1) => add_method = Some(m),
                ("AddWithResize", 1) => add_with_resize_method = Some(m),
                ("Clear", 0) => clear_method = Some(m),
                _ => {}
            }
        }
        Some(ListInfo {
            def: *def,
            elem_ty: args[0].clone(),
            items_field: items_field?,
            size_field: size_field?,
            version_field: version_field?,
            add_method: add_method?,
            add_with_resize_method: add_with_resize_method?,
            clear_method: clear_method?,
        })
    }

    /// Whether values of `ty` are or may contain managed object references
    /// (conservatively true for unknown layouts and generic type parameters).
    pub(super) fn type_contains_references(&self, ty: &Ty, depth: usize) -> bool {
        if depth > 8 {
            return true;
        }
        match ty {
            Ty::Primitive(k) => matches!(*k, kind::STRING | kind::OBJECT),
            Ty::SzArray(_) | Ty::Array(..) | Ty::Var(_) | Ty::MVar(_) | Ty::Unknown => true,
            Ty::Ptr(_) | Ty::FnPtr => false,
            Ty::Def {
                value_type: false, ..
            }
            | Ty::GenericInst {
                value_type: false, ..
            } => true,
            Ty::Def {
                def,
                value_type: true,
            } => {
                let Some(d) = self.rt.metadata.type_def(*def) else {
                    return true;
                };
                if d.is_enum() {
                    return false;
                }
                let Some(layout) = self.rt.layouts.of(ty) else {
                    return true;
                };
                layout
                    .fields
                    .iter()
                    .any(|(_, _, fty)| self.type_contains_references(fty, depth + 1))
            }
            Ty::GenericInst {
                def,
                value_type: true,
                args,
            } => {
                let Some(d) = self.rt.metadata.type_def(*def) else {
                    return true;
                };
                if d.is_enum() {
                    return false;
                }
                let Some(layout) = self.rt.layouts.of(ty) else {
                    return true;
                };
                layout.fields.iter().any(|(_, _, fty)| {
                    let sub = subst(fty, args, &[]);
                    self.type_contains_references(&sub, depth + 1)
                })
            }
        }
    }

    /// Peels trivial integer/copy casts (`Copy`, `Cast`, `IntSext`, `IntZext`,
    /// low `Subpiece(_, 0)`) to reach the underlying value varnode.
    pub(super) fn peel_int(&self, mut v: VarnodeId) -> VarnodeId {
        for _ in 0..8 {
            let Some(op) = self.def(v) else { break };
            match op.code() {
                OpCode::Copy | OpCode::Cast | OpCode::IntSext | OpCode::IntZext => {
                    v = op.get_in(0);
                }
                OpCode::Subpiece if self.constant(op.get_in(1)) == Some(0) => {
                    v = op.get_in(0);
                }
                _ => break,
            }
        }
        v
    }

    /// Peels `Copy` / `Cast` chains.
    pub(super) fn peel_copy_cast(&self, mut v: VarnodeId) -> VarnodeId {
        for _ in 0..8 {
            let Some(op) = self.def(v) else { break };
            match op.code() {
                OpCode::Copy | OpCode::Cast => v = op.get_in(0),
                _ => break,
            }
        }
        v
    }

    /// Extracts an unsigned less-than comparison `(lhs, rhs, true_out_is_lt)`
    /// from a `Cbranch` condition, collecting all ops forming the condition.
    fn unsigned_lt_branch(
        &self,
        cond_vn: VarnodeId,
        mut flip: bool,
        allowed_blocks: &HashSet<i32>,
    ) -> Option<(VarnodeId, VarnodeId, bool, Vec<OpId>)> {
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
                OpCode::IntLess => {
                    ops.push(def_id);
                    // `IntLess(a, b)` is true iff `a <u b`.
                    // With `flip == false`, `true_out` is taken when `a <u b`.
                    return Some((op.get_in(0), op.get_in(1), !flip, ops));
                }
                OpCode::IntLessequal => {
                    ops.push(def_id);
                    // `IntLessEqual(b, a)` is true iff `b <=u a` iff `!(a <u b)`.
                    // So `a <u b` takes `false_out` when `flip == false`.
                    return Some((op.get_in(1), op.get_in(0), flip, ops));
                }
                _ => return None,
            }
        }
        None
    }

    /// Whether `op` is a `Call` to a runtime metadata/class-init helper that
    /// does not mutate managed `List<T>` state.
    pub(super) fn is_pure_runtime_init_call(&mut self, op: &PcodeOp) -> bool {
        if op.code() != OpCode::Call {
            return false;
        }
        let target = self.target(op);
        if matches!(
            self.rt.helper(target),
            Some(
                Helper::ClassInit
                    | Helper::ClassInitReturn
                    | Helper::MethodRgctxInit
                    | Helper::MetadataInit
                    | Helper::MetadataInitInline
                    | Helper::NullCheck
                    | Helper::ArrayElementTypeCheck
                    | Helper::MemoryBarrier
            )
        ) {
            return true;
        }
        self.is_metadata_init(op).unwrap_or(false)
    }

    /// Checks whether `val_vn` is `base_vn + 1` (returning the `IntAdd` op and
    /// any intermediate copy/cast ops).
    fn is_plus_one(&self, val_vn: VarnodeId, base_vn: VarnodeId) -> Option<OpId> {
        let v = self.peel_int(val_vn);
        let def_id = self.f.vn(v).get_def()?;
        let op = self.op(def_id);
        if op.code() != OpCode::IntAdd {
            return None;
        }
        let a = op.get_in(0);
        let b = op.get_in(1);
        let matches_pair = |x: VarnodeId, y: VarnodeId| -> bool {
            self.constant(y) == Some(1) && self.same_vn(self.peel_int(x), self.peel_int(base_vn))
        };
        if matches_pair(a, b) || matches_pair(b, a) {
            Some(def_id)
        } else {
            None
        }
    }

    /// Whether `call_op` invokes `info.add_with_resize_method` (direct concrete
    /// code, inline copy, shared reference-type generic code, or hinted spec).
    fn is_add_with_resize_call(&mut self, call_op: &PcodeOp, info: &ListInfo) -> bool {
        let target = self.target(call_op);
        if self.rt.helper(target).is_some() {
            return false;
        }
        let mut candidates = self.rt.methods.get(&target).cloned().unwrap_or_default();
        let mut specs = self.rt.specs.get(&target).cloned().unwrap_or_default();
        if candidates.is_empty()
            && specs.is_empty()
            && let Some(matched) = self.rt.inline_copy(target)
        {
            candidates = matched.methods;
            specs = matched.specs;
        }
        if !candidates.is_empty() || !specs.is_empty() {
            let all_methods_match = candidates.iter().all(|&m| m == info.add_with_resize_method);
            let all_specs_match = specs.iter().all(|&sp| {
                self.rt
                    .registration
                    .method_spec(sp)
                    .is_some_and(|s| s.method == info.add_with_resize_method)
            });
            return all_methods_match && all_specs_match;
        }
        matches!(
            self.callee(call_op),
            Ok(Some(c)) if c.method == info.add_with_resize_method
        )
    }

    /// Whether `store_addr` writes into `items_vn[size_vn]` (or a byte slice
    /// within that element for multi-word struct stores).
    fn is_list_elem_addr(
        &mut self,
        store_addr: VarnodeId,
        store_size: i64,
        items_vn: VarnodeId,
        size_vn: VarnodeId,
        elem_size: i64,
    ) -> R<bool> {
        let Some(addr) = self.addr_of(store_addr)? else {
            return Ok(false);
        };
        let Base::Object(arr) = addr.base else {
            return Ok(false);
        };
        if !self.same_vn(arr, items_vn) {
            return Ok(false);
        }
        let Some((Index::Value(idx), scale)) = addr.index else {
            return Ok(false);
        };
        if scale != elem_size || !self.same_vn(self.peel_int(idx), self.peel_int(size_vn)) {
            return Ok(false);
        }
        let arr_elems = self.layout.array_elements;
        Ok(addr.offset >= arr_elems && addr.offset + store_size <= arr_elems + elem_size)
    }

    /// Whether a non-struct value stored in the fast arm matches the `item`
    /// argument passed to `AddWithResize` in the slow arm.
    fn same_item_scalar(
        &mut self,
        stored: VarnodeId,
        item_arg: VarnodeId,
        shared: bool,
    ) -> R<bool> {
        let s = self.peel_int(stored);
        let a = self.peel_int(item_arg);
        if self.same_vn(s, a) {
            return Ok(true);
        }
        if let (Some(cs), Some(ca)) = (self.constant(s), self.constant(a))
            && cs == ca
        {
            return Ok(true);
        }
        // Under full generic sharing, value-type `item_arg` is a `void*` pointer
        // to a stack slot while the fast arm loads the value from that slot.
        if shared
            && let Some(def) = self.def(s)
            && def.code() == OpCode::Load
            && let (Some(ps), Some(pa)) = (self.place_of(def.get_in(1))?, self.place_of(a)?)
            && self.same_place(&ps, &pa)
        {
            return Ok(true);
        }
        Ok(false)
    }

    /// Recovers inlined `List<T>.Add(item)` diamonds across the function before
    /// `successors` and `order` are finalized.
    pub(super) fn recover_list_adds(
        &mut self,
        blocks: &[BlockId],
        by_block: &std::collections::BTreeMap<i32, Vec<OpId>>,
        by_index: &HashMap<i32, BlockId>,
        forced: &mut HashMap<i32, i32>,
        eh_seed_lps: Option<&HashMap<i32, i32>>,
        transferred_eh_seeds: &mut HashMap<i32, i32>,
    ) -> R<()> {
        let empty = Vec::new();
        // Live CFG edges reflecting already-folded `forced` branches.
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

                // Walk linear unique-predecessor chain into `head` (up to 12 blocks),
                // since IL2CPP emits `ClassInit` / `list == null` / `items == null` checks
                // between `_version++`/`_items` and `_size <u items.Length` (already
                // collapsed via `forced`).
                let mut pre_chain = vec![head];
                let mut cur = head;
                for _ in 0..12 {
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
                let Some((lhs_vn, rhs_vn, true_out_is_lt, cond_ops)) =
                    self.unsigned_lt_branch(cond_vn, flip, &pre_set)
                else {
                    continue;
                };
                let (fast_arm, slow_arm) = if true_out_is_lt {
                    (true_out, false_out)
                } else {
                    (false_out, true_out)
                };
                if fast_arm == slow_arm || fast_arm == head || slow_arm == head {
                    continue;
                }
                // Both arms must be private to this diamond (single live pred `head`).
                if live_preds.get(&fast_arm).map(Vec::as_slice) != Some(&[head])
                    || live_preds.get(&slow_arm).map(Vec::as_slice) != Some(&[head])
                {
                    continue;
                }

                // Match `lhs_vn = list._size` and `rhs_vn = items.Length` where `items = list._items`.
                let size_vn = self.peel_int(lhs_vn);
                let Some(size_load_op) = self.f.vn(size_vn).get_def() else {
                    continue;
                };
                if self.op(size_load_op).code() != OpCode::Load
                    || !self
                        .op(size_load_op)
                        .get_parent()
                        .is_some_and(|p| pre_set.contains(&self.block_index(p)))
                {
                    continue;
                }
                let Ok(Some(Place::Field {
                    owner: size_owner,
                    field: size_field,
                    owner_ty: list_ty,
                    object: list_vn,
                    ..
                })) = self.place_of(self.op(size_load_op).get_in(1))
                else {
                    continue;
                };
                let Some(info) = self.list_info(&list_ty) else {
                    continue;
                };
                if size_owner != info.def || size_field != info.size_field {
                    continue;
                }

                let len_vn = self.peel_int(rhs_vn);
                let Some(len_load_op) = self.f.vn(len_vn).get_def() else {
                    continue;
                };
                if self.op(len_load_op).code() != OpCode::Load
                    || !self
                        .op(len_load_op)
                        .get_parent()
                        .is_some_and(|p| pre_set.contains(&self.block_index(p)))
                {
                    continue;
                }
                let Ok(Some(Place::Length(items_vn_raw))) =
                    self.place_of(self.op(len_load_op).get_in(1))
                else {
                    continue;
                };
                let items_vn = self.peel_copy_cast(items_vn_raw);
                let Some(items_load_op) = self.f.vn(items_vn).get_def() else {
                    continue;
                };
                if self.op(items_load_op).code() != OpCode::Load
                    || !self
                        .op(items_load_op)
                        .get_parent()
                        .is_some_and(|p| pre_set.contains(&self.block_index(p)))
                {
                    continue;
                }
                let Ok(Some(Place::Field {
                    owner: items_owner,
                    field: items_field,
                    object: items_list_vn,
                    ..
                })) = self.place_of(self.op(items_load_op).get_in(1))
                else {
                    continue;
                };
                if items_owner != info.def
                    || items_field != info.items_field
                    || !self.same_vn(items_list_vn, list_vn)
                {
                    continue;
                }

                // Flatten `pre_chain` ops up to (not including) `cb_op` in execution order.
                let mut pre_ops: Vec<OpId> = Vec::new();
                for &pb in &pre_chain {
                    for &o in by_block.get(&pb).unwrap_or(&empty) {
                        if o == cb_op {
                            break;
                        }
                        if !self.dropped.contains(&o) {
                            pre_ops.push(o);
                        }
                    }
                }
                let pos_of = |target_op: OpId| pre_ops.iter().position(|&o| o == target_op);
                let (Some(items_pos), Some(size_pos), Some(len_pos)) = (
                    pos_of(items_load_op),
                    pos_of(size_load_op),
                    pos_of(len_load_op),
                ) else {
                    continue;
                };

                // Find `list._version = list._version + 1` in `pre_ops` with no
                // intervening observable calls between the version/items/size
                // accesses and `cb_op`.
                let mut ver_match: Option<(usize, OpId, OpId, OpId)> = None;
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
                                && field == info.version_field
                                && self.same_vn(object, list_vn)
                            {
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
                                        && let Some(ver_load_pos) = pos_of(ver_load_op)
                                        && ver_load_pos < i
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
                                        ver_match = Some((ver_load_pos, ver_load_op, add_op, o));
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
                let Some((ver_load_pos, ver_load_op, ver_add_op, ver_store_op)) = ver_match else {
                    continue;
                };
                // No non-init calls between the earliest List.Add op and `cb_op`.
                let earliest = ver_load_pos.min(items_pos).min(size_pos).min(len_pos);
                let has_intervening_call = pre_ops[earliest..].iter().any(|&o| {
                    let op = self.op(o);
                    op.code() == OpCode::Callind
                        || (op.code() == OpCode::Call && !self.is_pure_runtime_init_call(op))
                });
                if has_intervening_call {
                    continue;
                }

                // Walk `slow_chain` (`slow_arm` plus any single-pred/single-succ
                // forced init blocks leading to `AddWithResize`).
                let mut slow_chain = vec![slow_arm];
                let mut slow_cur = slow_arm;
                for _ in 0..4 {
                    if !forced.contains_key(&slow_cur) {
                        break;
                    }
                    let Some(&next) = live_succs.get(&slow_cur).and_then(|s| s.first()) else {
                        break;
                    };
                    if slow_chain.contains(&next)
                        || next == head
                        || next == fast_arm
                        || live_preds.get(&next).map(Vec::as_slice) != Some(&[slow_cur])
                    {
                        break;
                    }
                    slow_chain.push(next);
                    slow_cur = next;
                }
                let slow_tail = *slow_chain.last().unwrap();

                // Verify `slow_chain`: single managed call to `List<T>.AddWithResize(list, item, mi)`
                // with no other observable side effects, exiting to `join` or void `Return`.
                let slow_succs = live_succs.get(&slow_tail).cloned().unwrap_or_default();
                let mut add_resize_call: Option<OpId> = None;
                let mut slow_ok = true;
                let mut slow_void_ret = false;
                for &sb in &slow_chain {
                    let sops = by_block.get(&sb).unwrap_or(&empty);
                    for &o in sops {
                        if self.dropped.contains(&o) {
                            continue;
                        }
                        let op = self.op(o);
                        match op.code() {
                            OpCode::Indirect | OpCode::Multiequal | OpCode::Branch => {}
                            OpCode::Return => {
                                if sb == slow_tail && op.num_input() <= 1 {
                                    slow_void_ret = true;
                                } else {
                                    slow_ok = false;
                                    break;
                                }
                            }
                            OpCode::Cbranch => {
                                if !forced.contains_key(&sb) {
                                    slow_ok = false;
                                    break;
                                }
                            }
                            OpCode::Callind => {
                                if let Ok(Sem::RgctxFn(spec)) = self.sem(op.get_in(0))
                                    && spec.method == info.add_with_resize_method
                                {
                                    if add_resize_call.is_some() {
                                        slow_ok = false;
                                        break;
                                    }
                                    let callpoint = op.get_addr().get_offset();
                                    let fixed = self.fixed_calls.contains(&callpoint);
                                    if !fixed
                                        && (op.num_input() != 4 || self.is_struct(&info.elem_ty))
                                    {
                                        *self.call_proto_req = vec![CallProtoRequest {
                                            callpoint,
                                            method: info.add_with_resize_method,
                                            class_args: spec.class_args.clone(),
                                            method_args: spec.method_args.clone(),
                                            spec: None,
                                        }];
                                        fail!(
                                            "NEEDCALLPROTO:{callpoint}:{}",
                                            info.add_with_resize_method
                                        );
                                    }
                                    if op.num_input() != 4 || !self.same_vn(op.get_in(1), list_vn) {
                                        slow_ok = false;
                                        break;
                                    }
                                    add_resize_call = Some(o);
                                } else {
                                    slow_ok = false;
                                    break;
                                }
                            }
                            OpCode::Store => {
                                // Only stack-slot stores preparing an indirect struct argument
                                // for `AddWithResize` are permitted before the call.
                                if add_resize_call.is_some()
                                    || !matches!(
                                        self.addr_of(op.get_in(1))?,
                                        Some(Addr {
                                            base: Base::Stack(_),
                                            ..
                                        })
                                    )
                                {
                                    slow_ok = false;
                                    break;
                                }
                            }
                            OpCode::Call => {
                                if self.is_pure_runtime_init_call(op) {
                                    continue;
                                }
                                if add_resize_call.is_some()
                                    || !self.is_add_with_resize_call(op, &info)
                                {
                                    slow_ok = false;
                                    break;
                                }
                                if op.num_input() != 4 || !self.same_vn(op.get_in(1), list_vn) {
                                    slow_ok = false;
                                    break;
                                }
                                add_resize_call = Some(o);
                            }
                            _ => {}
                        }
                    }
                    if !slow_ok {
                        break;
                    }
                }
                let Some(add_resize_call) = add_resize_call else {
                    continue;
                };
                if !slow_ok {
                    continue;
                }
                let slow_exit: Option<i32> = if slow_void_ret && slow_succs.is_empty() {
                    None
                } else if !slow_void_ret && slow_succs.len() == 1 {
                    Some(slow_succs[0])
                } else {
                    continue;
                };

                // Verify `fast_arm`: exits to the exact same `join` (or void `Return`),
                // performs `list._size = size + 1` and stores `item` into `items[size]`
                // (+ optional `WriteBarrier`), with no other observable side effects.
                let fast_ops = by_block.get(&fast_arm).unwrap_or(&empty);
                let fast_succs = live_succs.get(&fast_arm).cloned().unwrap_or_default();
                let mut fast_void_ret = false;
                let mut size_store_seen = false;
                let mut elem_stores: Vec<OpId> = Vec::new();
                let mut fast_ok = true;
                let elem_size = self.element_size(&info.elem_ty);
                for &o in fast_ops {
                    if self.dropped.contains(&o) {
                        continue;
                    }
                    let op = self.op(o);
                    match op.code() {
                        OpCode::Indirect | OpCode::Multiequal | OpCode::Branch => {}
                        OpCode::Return => {
                            if op.num_input() <= 1 {
                                fast_void_ret = true;
                            } else {
                                fast_ok = false;
                                break;
                            }
                        }
                        OpCode::Cbranch => {
                            if !forced.contains_key(&fast_arm) {
                                fast_ok = false;
                                break;
                            }
                        }
                        OpCode::Callind => {
                            fast_ok = false;
                            break;
                        }
                        OpCode::Call => {
                            let target = self.target(op);
                            if self.rt.helper(target) == Some(Helper::WriteBarrier)
                                || self.is_pure_runtime_init_call(op)
                            {
                                continue;
                            }
                            fast_ok = false;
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
                                && field == info.size_field
                                && self.same_vn(object, list_vn)
                                && self.is_plus_one(op.get_in(2), size_vn).is_some()
                            {
                                if size_store_seen {
                                    fast_ok = false;
                                    break;
                                }
                                size_store_seen = true;
                                continue;
                            }
                            let store_size = i64::from(self.f.vn(op.get_in(2)).get_size());
                            if self.is_list_elem_addr(
                                op.get_in(1),
                                store_size,
                                items_vn,
                                size_vn,
                                elem_size,
                            )? {
                                elem_stores.push(o);
                                continue;
                            }
                            fast_ok = false;
                            break;
                        }
                        _ => {}
                    }
                }
                if !fast_ok || !size_store_seen || elem_stores.is_empty() {
                    continue;
                }
                let fast_exit: Option<i32> = if fast_void_ret && fast_succs.is_empty() {
                    None
                } else if !fast_void_ret && fast_succs.len() == 1 {
                    Some(fast_succs[0])
                } else {
                    continue;
                };
                if fast_exit != slow_exit {
                    continue;
                }

                // Soundness check: verify the scalar/reference item stored in `fast_arm`
                // matches the item passed to `AddWithResize` in `slow_arm`.
                let item_arg = self.op(add_resize_call).get_in(2);
                let shared_item = if self.op(add_resize_call).code() == OpCode::Call {
                    let resize_target = self.target(self.op(add_resize_call));
                    self.rt
                        .fully_shared_param(resize_target, info.add_with_resize_method, 0)
                } else {
                    false
                };
                if !self.is_struct(&info.elem_ty) {
                    if elem_stores.len() != 1
                        || !self.same_item_scalar(
                            self.op(elem_stores[0]).get_in(2),
                            item_arg,
                            shared_item,
                        )?
                    {
                        continue;
                    }
                }

                // Ensure no non-ram value computed in `fast_arm` escapes outside `fast_arm`.
                // `Indirect` ops only thread existing stack/register variables across
                // `WriteBarrier` calls into `join`'s `Multiequal`s and emit no IL.
                // Likewise, edge `Copy`/`Cast` ops of a pre-diamond value (or constant)
                // feeding only `Multiequal`s in `join` whose `slow_tail` edge carries the
                // exact same value (peeling `Indirect`/`Copy`/`Cast`) are pure SSA copies.
                let fast_op_set: HashSet<OpId> = fast_ops.iter().copied().collect();
                let join_pred_indices = fast_exit.and_then(|join| {
                    let jb = self.f.block(*by_index.get(&join)?);
                    let fi = (0..jb.size_in())
                        .find(|&i| self.block_index(jb.get_in(i)) == fast_arm)?
                        as i32;
                    let si = (0..jb.size_in())
                        .find(|&i| self.block_index(jb.get_in(i)) == slow_tail)?
                        as i32;
                    Some((join, fi, si))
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
                let fast_escapes = fast_ops.iter().any(|&o| {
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
                        if fast_op_set.contains(&u) {
                            return false;
                        }
                        if matches!(op.code(), OpCode::Copy | OpCode::Cast)
                            && let Some((join, fi, si)) = join_pred_indices
                        {
                            let uop = self.op(u);
                            if uop.code() == OpCode::Multiequal
                                && uop.get_parent().map(|b| self.block_index(b)) == Some(join)
                                && uop.get_in(fi) == out
                            {
                                let src = unwrap_ssa(op.get_in(0));
                                let defined_in_fast = self
                                    .f
                                    .vn(src)
                                    .get_def()
                                    .is_some_and(|d| fast_op_set.contains(&d));
                                if !defined_in_fast {
                                    let slow_src = unwrap_ssa(uop.get_in(si));
                                    if self.same_vn(src, slow_src)
                                        || (self.constant(src).is_some()
                                            && self.constant(src) == self.constant(slow_src))
                                    {
                                        return false;
                                    }
                                }
                            }
                        }
                        true
                    })
                });
                if fast_escapes {
                    continue;
                }

                // Collect ops to drop in `pre_chain` (including trivial single-purpose
                // casts/extensions like `x10 = IntSext(Cast(size))` that only fed `fast_arm`
                // or the dropped condition, and forced null-check ops on `items_vn`).
                let mut forced_null_ops: HashSet<OpId> = HashSet::default();
                for &pb in &pre_chain {
                    if pb == head || !forced.contains_key(&pb) {
                        continue;
                    }
                    let pops = by_block.get(&pb).unwrap_or(&empty);
                    if let Some(&last) = pops.last()
                        && self.op(last).code() == OpCode::Cbranch
                    {
                        forced_null_ops.insert(last);
                        let mut work = vec![self.op(last).get_in(1)];
                        while let Some(v) = work.pop() {
                            if let Some(d) = self.f.vn(v).get_def()
                                && pops.contains(&d)
                                && matches!(
                                    self.op(d).code(),
                                    OpCode::IntEqual
                                        | OpCode::IntNotequal
                                        | OpCode::BoolNegate
                                        | OpCode::Copy
                                        | OpCode::Cast
                                )
                                && forced_null_ops.insert(d)
                            {
                                let dop = self.op(d);
                                for i in 0..dop.num_input() {
                                    work.push(dop.get_in(i));
                                }
                            }
                        }
                    }
                }
                let mut drop_set: HashSet<OpId> = HashSet::default();
                drop_set.insert(ver_load_op);
                drop_set.insert(ver_add_op);
                drop_set.insert(ver_store_op);
                drop_set.insert(items_load_op);
                drop_set.insert(len_load_op);
                drop_set.extend(cond_ops.iter().copied());
                let expand_drop_set = |t: &Self, drop_set: &mut HashSet<OpId>| {
                    loop {
                        let mut grew = false;
                        for &o in &pre_ops {
                            if drop_set.contains(&o) {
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
                                    | OpCode::IntMult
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
                                        || fast_op_set.contains(u)
                                        || forced_null_ops.contains(u)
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
                expand_drop_set(self, &mut drop_set);
                // `list._size` is publicly readable as `list.Count`; drop `size_load_op`
                // only when no code outside the diamond reads it (otherwise leave it
                // alive so `int n = list.Count; list.Add(x);` lifts cleanly).
                if let Some(size_out) = self.op(size_load_op).get_out()
                    && self.f.vn(size_out).descend().iter().all(|u| {
                        drop_set.contains(u)
                            || fast_op_set.contains(u)
                            || forced_null_ops.contains(u)
                            || *u == cb_op
                    })
                {
                    drop_set.insert(size_load_op);
                    expand_drop_set(self, &mut drop_set);
                }
                // Check that no dropped op's output escapes outside the diamond.
                let dropped_escapes = drop_set.iter().any(|&o| {
                    let Some(out) = self.op(o).get_out() else {
                        return false;
                    };
                    if self.space(out) == "ram" {
                        return false;
                    }
                    self.f.vn(out).descend().iter().any(|u| {
                        !drop_set.contains(u)
                            && !fast_op_set.contains(u)
                            && !forced_null_ops.contains(u)
                            && *u != cb_op
                    })
                });
                if dropped_escapes {
                    continue;
                }

                // Rewrite: force `head -> slow_arm`, drop the private-field/check ops,
                // and redirect `AddWithResize` to `List<T>.Add`.
                forced.insert(head, slow_arm);
                if let Some(seeds) = eh_seed_lps
                    && let Some(&lp) = seeds.get(&fast_arm)
                {
                    transferred_eh_seeds.entry(slow_arm).or_insert(lp);
                }
                self.dropped.extend(drop_set);
                let add_callee = Callee {
                    method: info.add_method,
                    spec: Some(crate::registration::MethodSpec {
                        method: info.add_method,
                        class_args: vec![info.elem_ty.clone()],
                        method_args: Vec::new(),
                    }),
                    ret: Ty::Primitive(kind::VOID),
                    is_static: false,
                };
                self.callee_overrides.insert(
                    op_key(self.op(add_resize_call)),
                    (add_callee, info.add_with_resize_method),
                );
                changed = true;
                break;
            }
        }
        Ok(())
    }
}
