//! Inlined external methods whose dispatch the compiler shares.
//!
//! `UniTask`'s `GetResult`, `SetResult` and the like all end in
//! `if (source != null) source.Method(token)`. Two of them in one method often
//! share the end of the lookup and the call itself: what is called, on what and
//! with what then comes from merges, and only the way in says which one it is.
//! [`Translator::shared_dispatch`] starts from the null test instead of the
//! call, and reads every merge the way control comes from that test.

use super::inlined_ext::{ExtArg, ExtCall};
use super::same_code::Code;
use super::*;
use crate::lift::ext_templates::{ExtBody, resolve_iface_def};
use std::collections::BTreeMap;

/// Control flow as the recoveries so far left it.
pub(super) struct LiveFlow<'m> {
    pub by_block: &'m BTreeMap<i32, Vec<OpId>>,
    pub succs: &'m HashMap<i32, Vec<i32>>,
    pub preds: &'m HashMap<i32, Vec<i32>>,
    pub reached: &'m HashSet<i32>,
}

/// An inlined method found from its null test.
pub(super) struct SharedDispatch {
    /// The branch the call takes the place of.
    pub branch: OpId,
    pub call: ExtCall,
    /// Where control goes after it: the arm without a call.
    pub to: i32,
    /// The blocks that look up and call.
    pub region: Vec<i32>,
    pub dropped: Vec<OpId>,
    /// Loads nothing may need any more.
    pub loads: Vec<OpId>,
}

/// The blocks from a null test to the call, and the test.
struct Region {
    head: i32,
    blocks: HashSet<i32>,
}

impl Translator<'_, '_, '_, '_> {
    /// `v` for control that came into `region` from its test: through copies,
    /// and through merges that merge one value on the edges of the region.
    fn value_in(&self, v: VarnodeId, region: &Region) -> VarnodeId {
        self.value_in_from(v, region, 6)
    }

    fn value_in_from(&self, v: VarnodeId, region: &Region, depth: u32) -> VarnodeId {
        let v = self.peel_copy_cast(v);
        let ways = self.merged_in(v, region);
        let Some((&first, rest)) = ways.split_first().filter(|_| depth > 0) else {
            return v;
        };
        let first = self.value_in_from(first, region, depth - 1);
        if (rest.iter()).all(|&w| self.same_vn(self.value_in_from(w, region, depth - 1), first)) {
            first
        } else {
            v
        }
    }

    /// What merge `v` in `region` merges on the edges of the region; nothing
    /// for a value that is no such merge.
    fn merged_in(&self, v: VarnodeId, region: &Region) -> Vec<VarnodeId> {
        let Some(op) = self.def(v).filter(|d| d.code() == OpCode::Multiequal) else {
            return Vec::new();
        };
        let Some(parent) = op.get_parent() else {
            return Vec::new();
        };
        if !region.blocks.contains(&self.block_index(parent)) {
            return Vec::new();
        }
        let block = self.f.block(parent);
        (0..op.num_input())
            .filter(|&i| {
                let from = self.block_index(block.get_in(i as _));
                from == region.head || region.blocks.contains(&from)
            })
            .map(|i| op.get_in(i))
            .collect()
    }

    /// The interface, the slot and the object of the interface call `ci`.
    fn dispatched_in(&mut self, ci: OpId, region: &Region) -> Option<(VarnodeId, u32, i64)> {
        let target = self.op(ci).get_in(0);
        if let Ok(Sem::VSlot {
            object,
            slot,
            method: false,
            interface: Some(interface),
        }) = self.sem(target)
        {
            let def = match interface {
                InterfaceRef::Type(t) => match self.rt.registration.ty(t) {
                    Ty::Def { def, .. } | Ty::GenericInst { def, .. } => def,
                    _ => return None,
                },
                InterfaceRef::Spec(s) => {
                    let spec = self.rt.registration.method_spec(s)?;
                    self.rt.metadata.method(spec.method)?.declaring_type
                }
            };
            return Some((self.value_in(object, region), def, slot));
        }
        let load = self
            .def(self.value_in(target, region))
            .filter(|d| d.code() == OpCode::Load)?;
        let entry = self.value_in(load.get_in(1), region);
        let mut ways = self.merged_in(entry, region);
        if ways.is_empty() {
            ways.push(entry);
        }
        let mut found = None;
        let mut fast = Vec::new();
        for way in ways {
            let way = self.value_in(way, region);
            let Some(call) = self
                .def(way)
                .filter(|d| d.code() == OpCode::Call && d.num_input() == 4)
            else {
                fast.push(way);
                continue;
            };
            let target = self.target(call);
            let helper = self.rt.helper(target);
            if found.is_some()
                || helper != Some(Helper::InterfaceInvokeSlowPath)
                    && (helper.is_some()
                        || self.rt.methods.contains_key(&target)
                        || self.rt.specs.contains_key(&target))
            {
                return None;
            }
            let object = self.value_in(call.get_in(1), region);
            let interface = self.value_in(call.get_in(2), region);
            let slot = self.constant(self.value_in(call.get_in(3), region))? as i64;
            let def = resolve_iface_def(
                self.f,
                self.rt,
                interface,
                self.class_rgctx,
                self.layout.static_fields,
            )?;
            found = Some((object, def, slot));
        }
        let (object, def, slot) = found?;
        // The other ways are an entry of the object's own class.
        let of_class = |v: VarnodeId| {
            self.def(self.value_in(v, region)).is_some_and(|d| {
                d.code() == OpCode::Load && self.same_vn(self.value_in(d.get_in(1), region), object)
            })
        };
        for mut v in fast {
            let mut found = false;
            for _ in 0..6 {
                let Some(d) = self
                    .def(self.value_in(v, region))
                    .filter(|d| matches!(d.code(), OpCode::IntAdd | OpCode::Ptradd))
                else {
                    break;
                };
                if of_class(d.get_in(0)) || of_class(d.get_in(1)) {
                    found = true;
                    break;
                }
                v = d.get_in(0);
            }
            if !found {
                return None;
            }
        }
        Some((object, def, slot))
    }

    /// The inlined method that begins with the null test at the end of
    /// block `head`.
    pub(super) fn shared_dispatch(
        &mut self,
        head: i32,
        flow: &LiveFlow,
    ) -> R<Option<SharedDispatch>> {
        let Some(&branch) = flow.by_block.get(&head).and_then(|ops| ops.last()) else {
            return Ok(None);
        };
        let op = self.op(branch);
        let Some(&[on_false, on_true]) = flow.succs.get(&head).map(Vec::as_slice) else {
            return Ok(None);
        };
        if op.code() != OpCode::Cbranch
            || self.ext_calls.contains_key(&branch)
            || on_false == on_true
        {
            return Ok(None);
        }
        let cond = op.get_in(1);
        let Some((object, true_is_null)) = self.null_test(cond, op.is_boolean_flip()) else {
            return Ok(None);
        };
        let (null_out, first) = if true_is_null {
            (on_true, on_false)
        } else {
            (on_false, on_true)
        };
        let object = self.peel_copy_cast(object);
        let kept = self
            .merged_with_slot(object, flow.by_block)?
            .unwrap_or(object);
        let Some((object_place, object_src)) = self.place_of_field_vn(kept, false) else {
            return Ok(None);
        };
        let owners = self.external_struct_ancestors(&object_place);
        if owners.is_empty() {
            return Ok(None);
        }

        // The lookup, up to the one interface call.
        let mut region = Region {
            head,
            blocks: HashSet::default(),
        };
        let mut order = Vec::new();
        let mut called: Option<OpId> = None;
        let mut work = std::collections::VecDeque::from([first]);
        while let Some(b) = work.pop_front() {
            if !region.blocks.insert(b) {
                continue;
            }
            if b == head || b == null_out || region.blocks.len() > 40 {
                return Ok(None);
            }
            order.push(b);
            let calls: Vec<OpId> = (flow.by_block.get(&b).into_iter().flatten().copied())
                .filter(|&o| self.op(o).code() == OpCode::Callind && !self.dropped.contains(&o))
                .collect();
            let call = calls.first().copied();
            if !self.is_clean_iface_arm_block(b, call.unwrap_or(branch), flow.by_block) {
                return Ok(None);
            }
            if let Some(call) = call {
                if called.replace(call).is_some() {
                    return Ok(None);
                }
                continue;
            }
            let next = flow.succs.get(&b).map_or(&[][..], Vec::as_slice);
            if next.is_empty() {
                return Ok(None);
            }
            work.extend(next);
        }
        let Some(called) = called else {
            return Ok(None);
        };
        let Some((on, interface, slot)) = self.dispatched_in(called, &region) else {
            return Ok(None);
        };
        if !self.same_vn(on, object) {
            return Ok(None);
        }
        let missing: Vec<u32> = (owners.iter().map(|o| o.1))
            .filter(|def| !self.ext_templates.contains_key(def))
            .collect();
        if !missing.is_empty() {
            self.wanted_templates.extend(missing);
            return Ok(None);
        }

        for (receiver, owner, owner_ty, path) in owners.iter().rev() {
            for template in self.ext_templates[owner].clone() {
                let ExtBody::GuardedIface {
                    field_path,
                    iface_def,
                    slot: template_slot,
                    extra_field_paths,
                    extra_param_count,
                    null_store,
                    returns_bool_ne_zero,
                    null_ret_field_path,
                    ..
                } = &template.body
                else {
                    continue;
                };
                if (field_path, *iface_def, *template_slot) != (path, interface, slot) {
                    continue;
                }
                // The arguments: fields of the receiver, then the parameters, and
                // maybe the `MethodInfo`.
                let fields = extra_field_paths.len();
                let given = self.op(called).num_input() - 2;
                let wanted = (fields + *extra_param_count) as i32;
                if given != wanted && given != wanted + 1 {
                    continue;
                }
                let mut sources = vec![object_src];
                let mut good = true;
                for (k, want) in extra_field_paths.iter().enumerate() {
                    let v = self.value_in(self.op(called).get_in(2 + k as i32), &region);
                    let Some((place, src)) = self.place_of_field_vn(v, true) else {
                        good = false;
                        break;
                    };
                    good &= self
                        .external_struct_ancestors(&place)
                        .iter()
                        .any(|(p, o, _, fp)| {
                            o == owner && fp == want && self.same_place(p, receiver)
                        });
                    sources.push(src);
                }
                let mut params = Vec::new();
                for k in 0..*extra_param_count {
                    let mut v =
                        self.value_in(self.op(called).get_in(2 + (fields + k) as i32), &region);
                    // A `bool` made 0 or 1 again for the call.
                    if let Some(d) = self.def(v)
                        && d.code() == OpCode::IntNotequal
                        && self.constant(d.get_in(1)) == Some(0)
                        && self.f.vn(d.get_in(0)).get_size() == 1
                        && self.takes_bool(template.method, k as u32, owner_ty)
                    {
                        v = self.value_in(d.get_in(0), &region);
                    }
                    // It must be there before the call.
                    let made_in = self.def(v).and_then(PcodeOp::get_parent);
                    good &= made_in.is_none_or(|b| !region.blocks.contains(&self.block_index(b)));
                    params.push(v);
                }
                if !good {
                    continue;
                }
                for &src in &sources {
                    good = good
                        && self.lane_unclobbered_to_anchor(
                            receiver,
                            src,
                            head,
                            &order,
                            flow.by_block,
                            flow.preds,
                        )?;
                }
                if !good {
                    continue;
                }
                let Some(method) = self.rt.metadata.method(template.method) else {
                    continue;
                };
                let returns = self.rt.registration.ty(method.return_type);
                let is_void = returns == Ty::Primitive(kind::VOID);
                let mut dropped: Vec<OpId> = self
                    .f
                    .vn(self.peel_copy_cast(cond))
                    .get_def()
                    .into_iter()
                    .collect();
                let mut results = Vec::new();
                // The method's own store in the arm without a call.
                let mut own = Vec::new();
                match (null_store, null_ret_field_path) {
                    (None, None) if is_void => {
                        if self.arm_value_needed(null_out, &region.blocks, None, flow.by_block) {
                            continue;
                        }
                    }
                    (Some((path, param)), None) if is_void => {
                        let Some(&param) = params.get(*param) else {
                            continue;
                        };
                        let stored = (receiver, *owner, path);
                        let Some(store) = self.only_store(null_out, head, stored, param, flow)?
                        else {
                            continue;
                        };
                        dropped.extend(&store);
                        own = store;
                    }
                    (None, Some(path)) if !is_void && !returns_bool_ne_zero => {
                        let class_args: &[Ty] = match owner_ty {
                            Ty::GenericInst { args, .. } => args.as_slice(),
                            _ => &[],
                        };
                        let Some(found) = self.inlined_results(
                            (receiver, *owner, path),
                            &subst(&returns, class_args, &[]),
                            (head, null_out),
                            &order,
                            flow.by_block,
                            (flow.succs, flow.preds),
                            flow.reached,
                        )?
                        else {
                            continue;
                        };
                        let returned = self.op(called).get_out().map(|v| (v, &found[..]));
                        if self.arm_value_needed(null_out, &region.blocks, returned, flow.by_block)
                        {
                            continue;
                        }
                        dropped.extend(self.made_by_reads(&found));
                        results = found;
                    }
                    _ => continue,
                }
                let code = Code {
                    by_block: flow.by_block,
                    succs: flow.succs,
                };
                if !self.null_arm_goes_on_alike(called, null_out, &own, &code) {
                    continue;
                }
                let call = ExtCall {
                    method: template.method,
                    parent_ty: matches!(owner_ty, Ty::GenericInst { .. }).then(|| owner_ty.clone()),
                    receiver: Some(receiver.clone()),
                    args: params.into_iter().map(ExtArg::Vn).collect(),
                    returns: !is_void,
                    out_vn: None,
                    store_to_local: false,
                    noreturn_throw: false,
                    branch_on_ret: None,
                    results,
                };
                return Ok(Some(SharedDispatch {
                    branch,
                    call,
                    to: null_out,
                    region: order,
                    dropped,
                    loads: sources.iter().filter_map(|s| s.load()).collect(),
                }));
            }
        }
        Ok(None)
    }

    /// Where register `v` merges what a struct on the stack has on the same
    /// ways, the merge of the struct's bytes.
    fn merged_with_slot(
        &mut self,
        v: VarnodeId,
        by_block: &BTreeMap<i32, Vec<OpId>>,
    ) -> R<Option<VarnodeId>> {
        let Some(merge) = self
            .f
            .vn(v)
            .get_def()
            .filter(|&d| self.op(d).code() == OpCode::Multiequal && self.space(v) != "stack")
        else {
            return Ok(None);
        };
        let Some(parent) = self.op(merge).get_parent() else {
            return Ok(None);
        };
        let ways = self.op(merge).num_input();
        for &m in by_block
            .get(&self.block_index(parent))
            .into_iter()
            .flatten()
        {
            let op = self.op(m);
            let Some(slot) = op.get_out().filter(|&out| {
                op.code() == OpCode::Multiequal
                    && op.num_input() == ways
                    && self.space(out) == "stack"
                    && self.struct_slot_for_vn(out).is_some()
            }) else {
                continue;
            };
            let mut same = true;
            for i in 0..ways {
                let a = self.stack_value_before(self.op(merge).get_in(i))?;
                let b = self.stack_value_before(self.op(m).get_in(i))?;
                same = same && self.same_vn(a, b);
            }
            if same {
                return Ok(Some(slot));
            }
        }
        Ok(None)
    }

    /// `v` before copies and calls that cannot have written it.
    fn stack_value_before(&mut self, v: VarnodeId) -> R<VarnodeId> {
        let mut v = self.peel_copy_cast(v);
        for _ in 0..32 {
            let Some(d) = self.f.vn(v).get_def() else {
                break;
            };
            if self.op(d).code() != OpCode::Indirect || self.space(v) != "stack" {
                break;
            }
            let at = self.f.vn(v).get_offset() as i64;
            let end = at + i64::from(self.f.vn(v).get_size());
            if self.may_write_stack(d, at, end, &mut Default::default())? {
                break;
            }
            v = self.peel_copy_cast(self.op(d).get_in(0));
        }
        Ok(v)
    }

    /// `v` as `region`, which writes no memory, was entered with it: before
    /// copies, a call's pass-throughs, and merges of one value.
    fn entered_with(&self, v: VarnodeId, region: &HashSet<i32>, depth: u32) -> VarnodeId {
        let v = self.peel_copy_cast(v);
        let Some(op) = self.def(v).filter(|d| {
            depth > 0 && (d.get_parent()).is_some_and(|b| region.contains(&self.block_index(b)))
        }) else {
            return v;
        };
        match op.code() {
            OpCode::Indirect
                if !self.folded_stack_store(op) && self.constant(op.get_in(0)).is_none() =>
            {
                self.entered_with(op.get_in(0), region, depth - 1)
            }
            OpCode::Multiequal => {
                let first = self.entered_with(op.get_in(0), region, depth - 1);
                let one = (1..op.num_input()).all(|i| {
                    self.same_vn(self.entered_with(op.get_in(i), region, depth - 1), first)
                });
                if one { first } else { v }
            }
            _ => v,
        }
    }

    /// What `v` is in block `b` when control comes there from `from`.
    fn merged_from(&self, v: VarnodeId, b: i32, from: i32) -> VarnodeId {
        let peeled = self.peel_copy_cast(v);
        let merged = self.def(peeled).filter(|d| d.code() == OpCode::Multiequal);
        let Some((op, parent)) = merged.and_then(|d| Some((d, d.get_parent()?))) else {
            return v;
        };
        let block = self.f.block(parent);
        let way = (0..op.num_input()).find(|&i| self.block_index(block.get_in(i as _)) == from);
        match way {
            Some(i) if self.block_index(parent) == b => op.get_in(i),
            _ => v,
        }
    }

    /// Whether block `b`, where the `region` that `head` leads into ends
    /// (at its block `tail`), does nothing but test again whether `object` is
    /// null, going to `null_out` when it is.
    ///
    /// `if (task.IsCompleted) task.GetResult()` tests the task's source
    /// twice. When the first test finds null the compiler goes right to what
    /// follows the second: `head` may go to `b` instead of there.
    pub(super) fn tests_null_again(
        &mut self,
        b: i32,
        (head, tail, null_out): (i32, i32, i32),
        object: VarnodeId,
        region: &HashSet<i32>,
        by_block: &BTreeMap<i32, Vec<OpId>>,
    ) -> bool {
        let Some(&branch) = by_block.get(&b).and_then(|ops| ops.last()) else {
            return false;
        };
        let op = self.op(branch);
        if op.code() != OpCode::Cbranch || !self.is_clean_iface_arm_block(b, branch, by_block) {
            return false;
        }
        let Some((tested, true_is_null)) = self.null_test(op.get_in(1), op.is_boolean_flip())
        else {
            return false;
        };
        let Some(parent) = op.get_parent() else {
            return false;
        };
        let goes = self
            .f
            .block(parent)
            .get_out(if true_is_null { 1 } else { 0 });
        if self.block_index(goes) != null_out {
            return false;
        }
        let object = self.peel_copy_cast(object);
        let at_tail =
            |t: &Self, v: VarnodeId| t.entered_with(t.merged_from(v, b, tail), region, 12);
        if !self.same_vn(at_tail(self, tested), object) {
            return false;
        }
        // What `b` merges must be there without the region, and `null_out`
        // must get what it got from `head`.
        for at in [b, null_out] {
            for &m in by_block.get(&at).into_iter().flatten() {
                let merge = self.op(m);
                let Some(out) = merge
                    .get_out()
                    .filter(|_| merge.code() == OpCode::Multiequal)
                else {
                    continue;
                };
                if self.space(out) == "ram"
                    || self.f.vn(out).descend().is_empty()
                    || self.is_dead_phi_value(out)
                {
                    continue;
                }
                let merge = self.op(m);
                let good = if at == b {
                    let v = self.merged_from(out, b, tail);
                    let was = self.entered_with(v, region, 12);
                    let made_here = self
                        .def(was)
                        .and_then(PcodeOp::get_parent)
                        .is_some_and(|p| region.contains(&self.block_index(p)));
                    let in_slot = self.space(was) == "stack"
                        && self.f.vn(was).get_offset() == self.f.vn(out).get_offset()
                        && self.struct_slot_for_vn(out).is_some();
                    self.same_vn(was, object)
                        || !made_here && (in_slot || self.key(was) == self.key(out))
                } else {
                    let first = self.entered_with(self.merged_from(out, at, head), region, 12);
                    let then = self.merged_from(out, at, b);
                    let then = at_tail(self, then);
                    merge.num_input() >= 2 && self.same_vn(first, then)
                };
                if !good {
                    return false;
                }
            }
        }
        true
    }

    /// Whether parameter `k` of `method`, of type `owner`, is a `bool`.
    fn takes_bool(&self, method: u32, k: u32, owner: &Ty) -> bool {
        let class_args: &[Ty] = match owner {
            Ty::GenericInst { args, .. } => args.as_slice(),
            _ => &[],
        };
        self.rt
            .metadata
            .method(method)
            .and_then(|m| self.rt.metadata.parameter(m.parameter_start + k))
            .map(|p| subst(&self.rt.registration.ty(p.type_index), class_args, &[]))
            == Some(Ty::Primitive(kind::BOOLEAN))
    }

    /// The store with which block `b`, only entered from `head`, keeps
    /// `param` in field `stored.2` of `stored.0`, and its write barrier; `None`
    /// when it does anything else before it.
    fn only_store(
        &mut self,
        b: i32,
        head: i32,
        stored: (&Place, u32, &crate::lift::ext_templates::FieldPath),
        param: VarnodeId,
        flow: &LiveFlow,
    ) -> R<Option<Vec<OpId>>> {
        if flow.preds.get(&b).map(Vec::as_slice) != Some(&[head]) {
            return Ok(None);
        }
        let mut found = None;
        for &o in flow.by_block.get(&b).into_iter().flatten() {
            let op = self.op(o);
            if self.dropped.contains(&o) {
                continue;
            }
            match op.code() {
                OpCode::Store => {
                    let Ok(Some(place)) = self.place_of(op.get_in(1)) else {
                        return Ok(None);
                    };
                    let there =
                        self.external_struct_ancestors(&place)
                            .iter()
                            .any(|(p, o, _, fp)| {
                                *o == stored.1 && fp == stored.2 && self.same_place(p, stored.0)
                            });
                    let value = self.peel_copy_cast(op.get_in(2));
                    if !there || !self.same_vn(value, param) {
                        return Ok(None);
                    }
                    found = Some((o, op.get_in(1)));
                    break;
                }
                OpCode::Call if self.is_pure_runtime_init_call(op) => {}
                OpCode::Call | OpCode::Callind | OpCode::Cbranch | OpCode::Return => {
                    return Ok(None);
                }
                _ => {}
            }
        }
        let Some((store, at)) = found else {
            return Ok(None);
        };
        let mut dropped = vec![store];
        for &o in &flow.by_block[&b] {
            let op = self.op(o);
            if op.code() == OpCode::Call
                && self.rt.helper(self.target(op)) == Some(Helper::WriteBarrier)
                && self.same_vn(self.peel_copy_cast(op.get_in(1)), self.peel_copy_cast(at))
            {
                dropped.push(o);
            }
        }
        Ok(Some(dropped))
    }
}
