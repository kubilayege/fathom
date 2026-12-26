//! Passes over the whole function before any code is written: inlined
//! constructors, what stack slots hold, and arguments nothing reads.

use super::*;
use crate::lift::dead::{Use, argument_use};

impl<'x, 'e, 'a, 'r> Translator<'x, 'e, 'a, 'r> {
    /// Finds base constructor calls on new objects of a derived class (an
    /// inlined constructor) and works out which constructor ran.
    pub(super) fn plan_constructors(
        &mut self,
        order: &[i32],
        by_block: &std::collections::BTreeMap<i32, Vec<OpId>>,
    ) -> R<()> {
        for &b in order {
            let ops = by_block.get(&b).cloned().unwrap_or_default();
            for (pos, &o) in ops.iter().enumerate() {
                let op = self.op(o);
                if op.code() != OpCode::Call || op.num_input() < 2 {
                    continue;
                }
                let Some(callee) = self.callee(op)? else {
                    continue;
                };
                let name = self
                    .rt
                    .metadata
                    .method(callee.method)
                    .map_or("", |m| m.name);
                if name != ".ctor" {
                    continue;
                }
                let object = op.get_in(1);
                // `new` of a class whose constructor was inlined, or this
                // constructor's base call when the base class's
                // constructor was inlined into it.
                let (class, on_this) = match self.sem(object)? {
                    Sem::Uninit(ty) => (ty, false),
                    _ if self.sig.constructor && self.is_this(object)? => {
                        let own = self.rt.metadata.type_def(self.owner).ok_or("type")?;
                        if own.parent == NONE {
                            continue;
                        }
                        (self.rt.registration.ty(own.parent), true)
                    }
                    _ => continue,
                };
                let callee_owner = self.e.layout.method_owner[callee.method as usize];
                if on_this && callee_owner == self.owner {
                    continue;
                }
                let k = match class {
                    Ty::Def { def, .. } => def,
                    Ty::GenericInst { def, .. } if on_this && callee_owner != def => {
                        fail!("a base constructor of a generic class inlined")
                    }
                    _ => continue,
                };
                if callee_owner == k {
                    continue;
                }
                let object_high = self.key(object);
                // Stores into the new object's fields in this block.
                let mut before = Vec::new();
                let mut after = Vec::new();
                for (q, &so) in ops.iter().enumerate() {
                    let store = self.op(so);
                    if store.code() != OpCode::Store {
                        continue;
                    }
                    if let Some(Place::Field {
                        object: target,
                        owner,
                        field,
                        ..
                    }) = self.place_of(store.get_in(1))?
                        && self.key(target) == object_high
                        // This class's own fields are not the base
                        // constructor's to set.
                        && !(on_this && owner == self.owner)
                    {
                        let entry = (so, (owner, field), store.get_in(2));
                        if q < pos {
                            before.push(entry);
                        } else {
                            after.push(entry);
                        }
                    }
                }
                let kd = self.rt.metadata.type_def(k).ok_or("type")?;
                let mut found = Vec::new();
                let missing =
                    (kd.method_start..kd.method_start + u32::from(kd.method_count)).any(|mi| {
                        self.rt
                            .metadata
                            .method(mi)
                            .is_some_and(|m| m.name == ".ctor" && m.flags & 0x10 == 0)
                            && !self.templates.contains_key(&mi)
                    });
                if missing {
                    self.wanted_templates.push(k);
                    continue;
                }
                for mi in kd.method_start..kd.method_start + u32::from(kd.method_count) {
                    let Some(m) = self.rt.metadata.method(mi) else {
                        continue;
                    };
                    if m.name != ".ctor" || m.flags & 0x10 != 0 {
                        continue;
                    }
                    let template = match self.templates.get(&mi) {
                        None | Some(None) => continue,
                        Some(Some(t)) => t.clone(),
                    };
                    let calls = self.template_calls(&template, &ops, pos, &after);
                    if let Some(calls) = calls
                        && let Some(args) = self.match_template(
                            &template,
                            &callee,
                            op,
                            &class,
                            &before,
                            &after,
                            m.parameter_count,
                        )?
                    {
                        found.push((mi, args, template.after.len(), calls));
                    }
                }
                if std::env::var_os("FATHOM_LIFT_TRACE").is_some() {
                    eprintln!(
                        "  inlined constructor of {}: {} before, {} after, {} matches, templates {:?}",
                        kd.name,
                        before.len(),
                        after.len(),
                        found.len(),
                        (kd.method_start..kd.method_start + u32::from(kd.method_count))
                            .map(|mi| self.templates.get(&mi).map(|t| t.is_some()))
                            .collect::<Vec<_>>()
                    );
                }
                if found.len() != 1 {
                    fail!(
                        "an inlined constructor of {} that {} of its constructors match",
                        kd.name,
                        found.len()
                    );
                }
                let (ctor, args, after_count, calls) = found.pop().unwrap();
                if on_this {
                    self.base_plans.insert(o, (ctor, args));
                } else {
                    self.plans.insert(o, (ctor, args));
                }
                self.dropped.extend(calls);
                self.dropped.extend(before.iter().map(|e| e.0));
                self.dropped
                    .extend(after.iter().take(after_count).map(|e| e.0));
            }
        }
        Ok(())
    }

    /// The static calls whose results the stores in `after` keep, one for
    /// each the constructor of `template` makes. They run inside the
    /// constructor, so nothing else may happen before them (`ops` from
    /// `pos`, the base constructor's call), nor use their results.
    fn template_calls(
        &self,
        template: &Template,
        ops: &[OpId],
        pos: usize,
        after: &[(OpId, (u32, u32), VarnodeId)],
    ) -> Option<Vec<OpId>> {
        let mut calls = Vec::new();
        for (i, (_, source)) in template.after.iter().enumerate() {
            let Source::Call(target) = source else {
                continue;
            };
            let mut value = after.get(i)?.2;
            let call = loop {
                let def = self.f.vn(value).get_def()?;
                let op = self.op(def);
                if self.f.vn(value).descend().len() != 1 {
                    return None;
                }
                match op.code() {
                    OpCode::Copy | OpCode::Cast => value = op.get_in(0),
                    OpCode::Call if self.target(op) == *target => break def,
                    _ => return None,
                }
            };
            let at = ops.iter().position(|&o| o == call)?;
            if at < pos {
                return None;
            }
            for &o in &ops[pos + 1..at] {
                let op = self.op(o);
                let ours = match op.code() {
                    OpCode::Store => after[..i].iter().any(|(store, ..)| *store == o),
                    OpCode::Call => {
                        calls.contains(&o)
                            || matches!(
                                self.rt.helper(self.target(op)),
                                Some(
                                    Helper::ClassInit
                                        | Helper::MetadataInit
                                        | Helper::MetadataInitInline
                                        | Helper::MemoryBarrier
                                        | Helper::WriteBarrier
                                )
                            )
                    }
                    OpCode::Callind | OpCode::Callother => false,
                    _ => true,
                };
                if !ours {
                    return None;
                }
            }
            calls.push(call);
        }
        Some(calls)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn match_template(
        &self,
        template: &Template,
        callee: &Callee,
        call: &PcodeOp,
        class: &Ty,
        before: &[(OpId, (u32, u32), VarnodeId)],
        after: &[(OpId, (u32, u32), VarnodeId)],
        parameters: u16,
    ) -> R<Option<Vec<VarnodeId>>> {
        if template.base.0 != callee.method
            || template.before.len() != before.len()
            || after.len() < template.after.len()
        {
            return Ok(None);
        }
        let mut bound: Vec<Option<VarnodeId>> = vec![None; usize::from(parameters) + 1];
        let f = self.f;
        let mut bind = |source: &Source, actual: VarnodeId| -> bool {
            match source {
                Source::Param(0) => false,
                Source::Param(i) => match bound.get(*i as usize) {
                    Some(None) => {
                        bound[*i as usize] = Some(actual);
                        true
                    }
                    Some(Some(earlier)) => {
                        *earlier == actual
                            || (f.vn(*earlier).is_constant()
                                && f.vn(actual).is_constant()
                                && f.vn(*earlier).get_offset() == f.vn(actual).get_offset())
                    }
                    None => false,
                },
                Source::Const(c, size) => {
                    let n = f.vn(actual);
                    let mask = if *size >= 8 {
                        u64::MAX
                    } else {
                        (1u64 << (size * 8)) - 1
                    };
                    n.is_constant() && n.get_offset() & mask == c & mask
                }
                // Checked by `template_calls`.
                Source::Call(_) => true,
            }
        };
        if call.num_input() < 2 + template.base.1.len() as i32 {
            return Ok(None);
        }
        for (i, source) in template.base.1.iter().enumerate() {
            if !bind(source, call.get_in(2 + i as i32)) {
                return Ok(None);
            }
        }
        for (stores, wanted) in [
            (before, &template.before),
            (&after[..template.after.len()], &template.after),
        ] {
            for ((_, field, value), (offset, source)) in stores.iter().zip(wanted.iter()) {
                let expected = self
                    .instance_field(class, *offset)
                    .map(|(o, fi, ..)| (o, fi));
                if expected != Some(*field) || !bind(source, *value) {
                    return Ok(None);
                }
            }
        }
        Ok(bound[1..].iter().copied().collect::<Option<Vec<_>>>())
    }

    /// Records a struct kept on the stack at `slot`, keeping the enclosing
    /// struct when one shares its start address with a nested struct field.
    fn record_struct_slot(&mut self, slot: u64, ty: Ty) {
        // Incoming stack parameters live at non-negative offsets above `sp`
        // and must not be turned into local struct slots.
        if (slot as i64) >= 0 {
            return;
        }
        if let Some(existing) = self.struct_slots.get(&slot) {
            if *existing == ty {
                return;
            }
            let at = |t: &Ty| Place::Slot {
                start: slot,
                ty: t.clone(),
            };
            if self.place_of_type(at(existing), &ty).is_some() {
                return;
            }
            if self.place_of_type(at(&ty), existing).is_some() {
                self.struct_slots.insert(slot, ty);
                return;
            }
        }
        self.struct_slots.insert(slot, ty);
    }

    /// Types stack slots by the `ref`/`out` parameters their addresses go
    /// to. When `successors` is given (the final pass on reachable blocks),
    /// detects stack slots reused by incompatible struct types across
    /// non-overlapping lifetimes and assigns per-op / per-varnode types.
    pub(super) fn find_stack_types(
        &mut self,
        order: &[i32],
        by_block: &std::collections::BTreeMap<i32, Vec<OpId>>,
        successors: Option<&HashMap<i32, Vec<i32>>>,
    ) -> R<()> {
        let stack_at = |t: &mut Self, v: VarnodeId| match t.sem(v) {
            Ok(Sem::Addr(Addr {
                base: Base::Stack(slot),
                offset,
                index: None,
            })) => {
                let at = slot.wrapping_add(offset as u64);
                ((at as i64) < 0).then_some(at)
            }
            _ => None,
        };
        let mut built: Vec<(OpId, VarnodeId, Ty)> = Vec::new();
        let mut from_sources: Vec<(OpId, u64, u64, i64, Ty)> = Vec::new();
        // `(op, start, ty, is_write, built_vns)`: `built_vns` holds the stack
        // varnodes directly read when the struct was assembled via `stack_pieces`.
        let mut events: Vec<(OpId, u64, Ty, bool, Vec<VarnodeId>)> = Vec::new();
        let mut add_event = |t: &mut Self,
                             op: OpId,
                             slot: u64,
                             ty: Ty,
                             is_write: bool,
                             built_vns: Vec<VarnodeId>| {
            if (slot as i64) < 0 && t.size_of(&ty) > 0 {
                t.record_struct_slot(slot, ty.clone());
                events.push((op, slot, ty, is_write, built_vns));
            }
        };
        for &b in order {
            for &o in by_block.get(&b).map(Vec::as_slice).unwrap_or(&[]) {
                if self.dropped.contains(&o) {
                    continue;
                }
                let op = self.op(o);
                // A struct value's bytes kept on the stack: collect candidates
                // and validate after scalar stack_types are known so storing
                // one extracted scalar field (e.g. `x.value` into an `int`
                // local) does not invent a phantom enclosing struct slot.
                if matches!(
                    op.code(),
                    OpCode::Copy | OpCode::Indirect | OpCode::Subpiece
                ) && let Some(out) = op.get_out()
                    && self.space(out) == "stack"
                    && (self.f.vn(out).get_offset() as i64) < 0
                    && let Some((at, ty)) = self.struct_source(op)?
                {
                    let slot = self.f.vn(out).get_offset();
                    let start = slot.wrapping_sub(at as u64);
                    let width = i64::from(self.f.vn(out).get_size());
                    from_sources.push((o, start, slot, width, ty));
                }
                if op.code() == OpCode::Return
                    && op.num_input() > 1
                    && self.is_struct(&self.sig.ret.ty)
                    && !self.returns_indirect()
                {
                    built.push((o, op.get_in(1), self.sig.ret.ty.clone()));
                }
                // The value a box copies, of the boxed type.
                if op.code() == OpCode::Call
                    && op.num_input() > 2
                    && self.rt.helper(self.target(op)) == Some(Helper::Box)
                    && let Ok(Sem::Usage(Usage::Class(t))) = self.sem(op.get_in(1))
                    && let Some(slot) = stack_at(self, op.get_in(2))
                {
                    let ty = self.rt.registration.ty(t);
                    if self.is_struct(&ty) {
                        if self.passes(&ty) != abi::Pass::None {
                            add_event(self, o, slot, ty, false, Vec::new());
                        }
                    } else if !is_ref(&ty) {
                        self.stack_types.entry(slot).or_insert(ty);
                    }
                    continue;
                }
                // Out-pointer stack slots passed to libm helpers or CompareExchange.
                if op.code() == OpCode::Call {
                    match self.rt.helper(self.target(op)) {
                        // A value of a type parameter copied to the stack.
                        Some(Helper::Memcpy | Helper::Memmove)
                            if op.num_input() > 3
                                && let Ok(Sem::TypeSize(ty)) = self.sem(op.get_in(3)) =>
                        {
                            if let Some(slot) = stack_at(self, op.get_in(1)) {
                                if self.is_struct(&ty) {
                                    add_event(self, o, slot, ty, true, Vec::new());
                                } else {
                                    self.stack_types.entry(slot).or_insert(ty);
                                }
                            }
                            continue;
                        }
                        // A field of a struct on the stack, found by its address.
                        Some(Helper::FieldAddress)
                            if op.num_input() > 2
                                && let Some(ty) = self.fields_owner(op.get_in(2)) =>
                        {
                            if self.is_struct(&ty)
                                && let Some(slot) = stack_at(self, op.get_in(1))
                            {
                                add_event(self, o, slot, ty, false, Vec::new());
                            }
                            continue;
                        }
                        Some(Helper::Libm(MathFn::Modf { single })) if op.num_input() > 2 => {
                            if let Some(slot) = stack_at(self, op.get_in(2)) {
                                let ty = Ty::Primitive(if single { kind::R4 } else { kind::R8 });
                                self.stack_types.entry(slot).or_insert(ty);
                            }
                            continue;
                        }
                        Some(Helper::Libm(MathFn::Sincos { single })) if op.num_input() > 3 => {
                            let ty = Ty::Primitive(if single { kind::R4 } else { kind::R8 });
                            for i in [2, 3] {
                                if let Some(slot) = stack_at(self, op.get_in(i)) {
                                    self.stack_types.entry(slot).or_insert(ty.clone());
                                }
                            }
                            continue;
                        }
                        Some(Helper::CompareExchange64) if op.num_input() > 3 => {
                            if let Some(slot) = stack_at(self, op.get_in(1))
                                && let Some(ty) = self
                                    .ty(op.get_in(2))
                                    .ok()
                                    .flatten()
                                    .or_else(|| self.ty(op.get_in(3)).ok().flatten())
                            {
                                self.stack_types.entry(slot).or_insert(ty);
                            }
                            continue;
                        }
                        _ => {}
                    }
                }
                // A direct call, or a virtual one given its method's
                // prototype.
                let (method, ret) = match op.code() {
                    OpCode::Call => match self.callee(op) {
                        Ok(Some(c)) => (c.method, c.ret),
                        _ => continue,
                    },
                    OpCode::Callind => match self.sem(op.get_in(0)) {
                        Ok(Sem::VSlot {
                            object,
                            slot,
                            interface,
                            ..
                        }) => match self.virtual_method(object, slot, interface) {
                            Ok(Some((m, owner))) => (m, self.return_type(m, &owner)),
                            _ => continue,
                        },
                        Ok(Sem::GenericVirtual {
                            spec,
                            method: false,
                            ..
                        }) => {
                            let Some(s) = self.rt.registration.method_spec(spec) else {
                                continue;
                            };
                            let Some(md) = self.rt.metadata.method(s.method) else {
                                continue;
                            };
                            (
                                s.method,
                                subst(
                                    &self.rt.registration.ty(md.return_type),
                                    &s.class_args,
                                    &s.method_args,
                                ),
                            )
                        }
                        Ok(Sem::RgctxFn(spec)) => {
                            let Some(md) = self.rt.metadata.method(spec.method) else {
                                continue;
                            };
                            (
                                spec.method,
                                subst(
                                    &self.rt.registration.ty(md.return_type),
                                    &spec.class_args,
                                    &spec.method_args,
                                ),
                            )
                        }
                        _ => {
                            let fixed = self.fixed_calls.contains(&op.get_addr().get_offset());
                            if let Ok(Some((_, invoke, dty, args, result))) =
                                self.delegate_invoke(o)
                                && let Some(dm) = self.rt.metadata.method(invoke)
                            {
                                let class = match &dty {
                                    Ty::GenericInst { args, .. } => args.clone(),
                                    _ => Vec::new(),
                                };
                                let ret =
                                    subst(&self.rt.registration.ty(dm.return_type), &class, &[]);
                                if fixed
                                    && self.passes_ret(&ret) == abi::Pass::Indirect
                                    && op.num_input() > 1
                                    && let Some(slot) = stack_at(self, op.get_in(1))
                                {
                                    add_event(self, o, slot, ret, true, Vec::new());
                                } else if let Some(buffer) = result
                                    && let Some(slot) = stack_at(self, buffer)
                                {
                                    self.stack_types.insert(slot, ret);
                                }
                                for (p, &arg) in args.iter().enumerate() {
                                    let Some(param) =
                                        self.rt.metadata.parameter(dm.parameter_start + p as u32)
                                    else {
                                        continue;
                                    };
                                    let ty = subst(
                                        &self.rt.registration.ty(param.type_index),
                                        &class,
                                        &[],
                                    );
                                    let by_ref =
                                        self.rt.registration.type_use(param.type_index).by_ref;
                                    if fixed
                                        && self.is_struct(&ty)
                                        && (by_ref || self.passes(&ty) == abi::Pass::Indirect)
                                        && let Some(slot) = stack_at(self, arg)
                                    {
                                        add_event(self, o, slot, ty, false, Vec::new());
                                    } else if !self.is_struct(&ty)
                                        && (by_ref || !is_ref(&ty))
                                        && let Some(slot) = stack_at(self, arg)
                                    {
                                        self.stack_types.entry(slot).or_insert(ty);
                                    }
                                }
                            }
                            continue;
                        }
                    },
                    _ => continue,
                };
                let Some(m) = self.rt.metadata.method(method) else {
                    continue;
                };
                // The memory a struct result (or fully shared return buffer) goes to.
                let shared_ret =
                    op.code() == OpCode::Call && self.rt.fully_shared_ret(self.target(op), method);
                let hidden = !shared_ret && self.passes_ret(&ret) == abi::Pass::Indirect;
                if hidden
                    && op.num_input() > 1
                    && let Some(slot) = stack_at(self, op.get_in(1))
                {
                    add_event(self, o, slot, ret.clone(), true, Vec::new());
                }
                if shared_ret
                    && op.num_input() >= 3
                    && let Some(slot) = stack_at(self, op.get_in(op.num_input() - 2))
                {
                    if self.is_struct(&ret) {
                        if self.passes(&ret) != abi::Pass::None {
                            add_event(self, o, slot, ret.clone(), true, Vec::new());
                        }
                    } else {
                        let merged = match self.stack_types.get(&slot) {
                            Some(existing)
                                if is_ref(existing) && is_ref(&ret) && *existing != ret =>
                            {
                                self.common_ref_type(existing, &ret)
                            }
                            _ => ret.clone(),
                        };
                        self.stack_types.insert(slot, merged);
                    }
                }
                let Ok(Some((_, types))) = self.call_params(op) else {
                    continue;
                };
                let first = 1 + i32::from(hidden);
                // Where each argument is among the inputs: in order, but
                // by register for a call Ghidra guessed the inputs of.
                let positions: Vec<i32> = if op.code() == OpCode::Callind
                    && !self.fixed_calls.contains(&op.get_addr().get_offset())
                {
                    match self.arg_slots(o, &types) {
                        Ok(p) => p,
                        Err(_) => continue,
                    }
                } else {
                    (first..first + types.len() as i32).collect()
                };
                for (k, ty) in types.iter().enumerate() {
                    let Some(&at) = positions.get(k) else { break };
                    if at < 1 || at >= op.num_input() {
                        continue;
                    }
                    let arg = op.get_in(at);
                    let instance = m.flags & 0x10 == 0;
                    let param_offset = usize::from(instance);
                    // A value type's method takes the value by reference.
                    let ty = if k == 0 && instance {
                        match self.rt.metadata.type_def(m.declaring_type) {
                            Some(d) if d.is_value_type() => {
                                if is_primitive_def(&d) || d.is_enum() {
                                    if let Some(slot) = stack_at(self, arg) {
                                        self.stack_types
                                            .insert(slot, self.rt.registration.ty(d.byval_type));
                                    }
                                    continue;
                                }
                                Ty::Ptr(Box::new(ty.clone()))
                            }
                            _ => continue,
                        }
                    } else if op.code() == OpCode::Call
                        && k >= param_offset
                        && !matches!(ty, Ty::Ptr(_))
                        && !is_ref(ty)
                        && self.rt.fully_shared_param(
                            self.target(op),
                            method,
                            (k - param_offset) as u32,
                        )
                    {
                        Ty::Ptr(Box::new(ty.clone()))
                    } else {
                        ty.clone()
                    };
                    match &ty {
                        Ty::Ptr(inner) => {
                            if let Some(slot) = stack_at(self, arg) {
                                if self.is_struct(inner) {
                                    if self.passes(inner) != abi::Pass::None {
                                        add_event(
                                            self,
                                            o,
                                            slot,
                                            (**inner).clone(),
                                            false,
                                            Vec::new(),
                                        );
                                    }
                                } else {
                                    self.stack_types.insert(slot, (**inner).clone());
                                }
                            }
                        }
                        t if self.is_struct(t) => match self.passes(t) {
                            abi::Pass::Indirect => {
                                if let Some(slot) = stack_at(self, arg) {
                                    add_event(self, o, slot, t.clone(), false, Vec::new());
                                }
                            }
                            _ => built.push((o, arg, t.clone())),
                        },
                        _ => {}
                    }
                }
            }
        }
        // Record struct slots from struct_source candidates: whole-struct
        // writes, or partial writes whose pieces cover multiple offsets (not
        // a single scalar field extracted into its own scalar local).
        let mut by_start: HashMap<(u64, Ty), (HashSet<u64>, Vec<OpId>)> = HashMap::default();
        for &(op_id, start, slot, width, ref ty) in &from_sources {
            if slot == start && width == self.size_of(ty) {
                add_event(self, op_id, start, ty.clone(), true, Vec::new());
            } else {
                let entry = by_start.entry((start, ty.clone())).or_default();
                entry.0.insert(slot);
                entry.1.push(op_id);
            }
        }
        for ((start, ty), (slots, ops)) in by_start {
            if slots.len() > 1 {
                for op_id in ops {
                    add_event(self, op_id, start, ty.clone(), true, Vec::new());
                }
            }
        }
        // A struct put together from stack slots: a struct kept there, provided
        // either multiple distinct fields live on the stack or one piece covers
        // the whole struct (a single spilled scalar field is not a stack struct).
        for (op_id, v, ty) in built {
            let mut pieces = Vec::new();
            self.stack_pieces(v, 0, &mut pieces);
            let starts: HashSet<u64> = pieces
                .iter()
                .map(|&(at, slot)| slot.wrapping_sub(at as u64))
                .collect();
            if starts.len() == 1 {
                let start = *starts.iter().next().unwrap();
                let mut vns = Vec::new();
                self.stack_piece_vns(v, &mut vns);
                let distinct_slots: HashSet<u64> = pieces.iter().map(|&(_, slot)| slot).collect();
                let whole_single =
                    vns.len() == 1 && i64::from(self.f.vn(vns[0]).get_size()) == self.size_of(&ty);
                if distinct_slots.len() > 1 || whole_single {
                    add_event(self, op_id, start, ty, false, vns);
                }
            }
        }
        drop(add_event);
        // Propagate struct slot types across whole-struct stack-to-stack copies
        // (e.g. untyped intermediate scratch buffers used across `ClassInit`
        // for `PrimeTween.TweenSettings` / `Easing` or `UnityEngine.Ray`).
        let mut stack_copies: Vec<(i32, OpId, u64, u64, i64)> = Vec::new();
        for &b in order {
            for &o in by_block.get(&b).map(Vec::as_slice).unwrap_or(&[]) {
                if self.dropped.contains(&o) {
                    continue;
                }
                let op = self.op(o);
                if self.is_stack_self_view(op) {
                    continue;
                }
                let Some(out) = op.get_out() else {
                    continue;
                };
                if self.space(out) != "stack" {
                    continue;
                }
                let dst_off = self.f.vn(out).get_offset();
                if (dst_off as i64) >= 0 {
                    continue;
                }
                let width = i64::from(self.f.vn(out).get_size());
                let src_off = match op.code() {
                    OpCode::Copy | OpCode::Cast => {
                        // Through a register it may wait in.
                        let mut inp = op.get_in(0);
                        while self.space(inp) != "stack"
                            && let Some(d) = self
                                .def(inp)
                                .filter(|d| matches!(d.code(), OpCode::Copy | OpCode::Cast))
                        {
                            inp = d.get_in(0);
                        }
                        (self.space(inp) == "stack"
                            && i64::from(self.f.vn(inp).get_size()) == width)
                            .then(|| self.f.vn(inp).get_offset())
                    }
                    OpCode::Indirect if self.folded_stack_store(op) => {
                        let inp = op.get_in(0);
                        (self.space(inp) == "stack"
                            && i64::from(self.f.vn(inp).get_size()) == width)
                            .then(|| self.f.vn(inp).get_offset())
                    }
                    OpCode::Subpiece => {
                        let inp = op.get_in(0);
                        (self.space(inp) == "stack")
                            .then(|| {
                                self.constant(op.get_in(1))
                                    .map(|c| self.f.vn(inp).get_offset().wrapping_add(c))
                            })
                            .flatten()
                    }
                    _ => None,
                };
                if let Some(src_off) = src_off
                    && (src_off as i64) < 0
                    && src_off != dst_off
                {
                    stack_copies.push((b, o, dst_off, src_off, width));
                }
            }
        }
        if !stack_copies.is_empty() {
            let covers_all_leaves =
                |t: &Self, ty: &Ty, spans: &[(i64, i64)], require_multi_leaf: bool| -> bool {
                    if t.fields_settable(ty) {
                        return false;
                    }
                    let probe = Place::Local {
                        local: u16::MAX,
                        ty: ty.clone(),
                    };
                    let Some(leaves) = t.leaves(probe, ty) else {
                        return false;
                    };
                    if leaves.is_empty() || (require_multi_leaf && leaves.len() <= 1) {
                        return false;
                    }
                    leaves.iter().all(|(off, _, fty)| {
                        let w = t.size_of(fty);
                        (0..w).all(|k| spans.iter().any(|&(s, e)| s <= *off + k && *off + k < e))
                    })
                };
            let range_overlaps_any = |events: &[(OpId, u64, Ty, bool, Vec<VarnodeId>)],
                                      t: &Self,
                                      start: u64,
                                      size: i64|
             -> bool {
                let a = start as i64;
                let b = a.wrapping_add(size);
                events.iter().any(|&(_, es, ref et, _, _)| {
                    let ea = es as i64;
                    let eb = ea.wrapping_add(t.size_of(et));
                    a < eb && ea < b
                })
            };
            let slot_is_uncontested = |events: &[(OpId, u64, Ty, bool, Vec<VarnodeId>)],
                                       t: &Self,
                                       start: u64,
                                       ty: &Ty|
             -> bool {
                events
                    .iter()
                    .all(|&(_, es, ref et, _, _)| t.slots_compatible(start, ty, es, et))
            };
            let mut propagated: HashSet<(u64, Ty, bool)> = HashSet::default();
            for _ in 0..4 {
                let mut changed = false;
                // Forward: uncontested typed source stack slot -> completely untyped destination stack slot.
                let mut fwd: HashMap<(i32, u64, u64, Ty), (Vec<(i64, i64)>, Vec<OpId>)> =
                    HashMap::default();
                // Backward: uncontested typed destination stack slot -> completely untyped source stack slot.
                let mut bwd: HashMap<(i32, u64, u64, Ty), (Vec<(i64, i64)>, Vec<OpId>)> =
                    HashMap::default();
                for &(b, o, dst_off, src_off, width) in &stack_copies {
                    if let Some((src_start, ty)) = self.slot_in_map(&self.struct_slots, src_off) {
                        let rel = src_off.wrapping_sub(src_start) as i64;
                        let dst_start = dst_off.wrapping_sub(rel as u64);
                        if (dst_start as i64) < 0
                            && dst_start != src_start
                            && rel + width <= self.size_of(&ty)
                            && slot_is_uncontested(&events, self, src_start, &ty)
                        {
                            let entry = fwd.entry((b, src_start, dst_start, ty)).or_default();
                            entry.0.push((rel, rel + width));
                            entry.1.push(o);
                        }
                    }
                    if let Some((dst_start, ty)) = self.slot_in_map(&self.struct_slots, dst_off) {
                        let rel = dst_off.wrapping_sub(dst_start) as i64;
                        let src_start = src_off.wrapping_sub(rel as u64);
                        if (src_start as i64) < 0
                            && src_start != dst_start
                            && rel + width <= self.size_of(&ty)
                            && slot_is_uncontested(&events, self, dst_start, &ty)
                        {
                            let entry = bwd.entry((b, src_start, dst_start, ty)).or_default();
                            entry.0.push((rel, rel + width));
                            entry.1.push(o);
                        }
                    }
                }
                for ((_, _, dst_start, ty), (spans, ops)) in fwd {
                    let sz = self.size_of(&ty);
                    if sz > 0
                        && !range_overlaps_any(&events, self, dst_start, sz)
                        && covers_all_leaves(self, &ty, &spans, false)
                        && propagated.insert((dst_start, ty.clone(), true))
                    {
                        for op_id in ops {
                            self.record_struct_slot(dst_start, ty.clone());
                            events.push((op_id, dst_start, ty.clone(), true, Vec::new()));
                        }
                        changed = true;
                    }
                }
                for ((_, src_start, _, ty), (spans, ops)) in bwd {
                    let sz = self.size_of(&ty);
                    if sz > 0
                        && !range_overlaps_any(&events, self, src_start, sz)
                        && covers_all_leaves(self, &ty, &spans, true)
                        && propagated.insert((src_start, ty.clone(), false))
                    {
                        for op_id in ops {
                            self.record_struct_slot(src_start, ty.clone());
                            events.push((op_id, src_start, ty.clone(), false, Vec::new()));
                        }
                        changed = true;
                    }
                }
                if !changed {
                    break;
                }
            }
        }
        // Drop nested struct slots that are fields of an enclosing struct
        // slot, and scalar stack_types covered by a struct slot.
        let all: Vec<(u64, Ty, u64)> = self
            .struct_slots
            .iter()
            .map(|(&s, t)| (s, t.clone(), self.size_of(t) as u64))
            .collect();
        let mut nested = Vec::new();
        for &(s, ref t, size) in &all {
            let inside_outer = all.iter().any(|&(os, ref ot, osize)| {
                s.checked_sub(os).is_some_and(|delta| {
                    delta > 0
                        && delta.checked_add(size).is_some_and(|end| end <= osize)
                        && self
                            .inside_any(
                                Place::Slot {
                                    start: os,
                                    ty: ot.clone(),
                                },
                                ot,
                                delta as i64,
                            )
                            .and_then(|p| self.place_of_type(p, t))
                            .is_some()
                })
            });
            if inside_outer {
                nested.push(s);
            }
        }
        for s in nested {
            self.struct_slots.remove(&s);
        }
        if let Some(succs) = successors {
            let records = self.cleanup_records(order, by_block);
            self.resolve_contested_stack_slots(order, by_block, succs, &events, &records);
        }
        let covered: Vec<u64> = self
            .stack_types
            .keys()
            .copied()
            .filter(|&s| self.struct_slot_at(s).is_some())
            .collect();
        for s in covered {
            self.stack_types.remove(&s);
        }
        // What stack varnodes are depends on the structs found.
        if !self.struct_slots.is_empty()
            || !self.op_struct_slots.is_empty()
            || !self.vn_struct_slots.is_empty()
        {
            self.sem_memo.clear();
            self.ty_memo.clear();
        }
        Ok(())
    }

    /// Whether two struct-slot sightings `(s1, t1)` and `(s2, t2)` can coexist
    /// without conflict (identical, disjoint byte ranges, or one nested inside
    /// a field of the other).
    fn slots_compatible(&self, s1: u64, t1: &Ty, s2: u64, t2: &Ty) -> bool {
        if s1 == s2 && t1 == t2 {
            return true;
        }
        let a1 = s1 as i64;
        let b1 = a1.wrapping_add(self.size_of(t1));
        let a2 = s2 as i64;
        let b2 = a2.wrapping_add(self.size_of(t2));
        if b1 <= a2 || b2 <= a1 {
            return true;
        }
        if a1 <= a2
            && b2 <= b1
            && self
                .inside_any(
                    Place::Slot {
                        start: s1,
                        ty: t1.clone(),
                    },
                    t1,
                    a2 - a1,
                )
                .and_then(|p| self.place_of_type(p, t2))
                .is_some()
        {
            return true;
        }
        if a2 <= a1
            && b1 <= b2
            && self
                .inside_any(
                    Place::Slot {
                        start: s2,
                        ty: t2.clone(),
                    },
                    t2,
                    a1 - a2,
                )
                .and_then(|p| self.place_of_type(p, t1))
                .is_some()
        {
            return true;
        }
        false
    }

    /// Updates `state` so `[start, start + size_of(ty))` holds `ty`, preserving
    /// an already-active enclosing struct when `ty` is one of its fields, and
    /// evicting any overlapping incompatible slots.
    fn set_active_slot(&self, state: &mut std::collections::BTreeMap<u64, Ty>, start: u64, ty: Ty) {
        let size = self.size_of(&ty);
        if size <= 0 || (start as i64) >= 0 {
            return;
        }
        let a = start as i64;
        let b = a.wrapping_add(size);
        // Preserve an enclosing active struct if `(start, ty)` is a field of it.
        if let Some((os, ot)) = self.slot_in_map(state, start) {
            let oa = os as i64;
            let ob = oa.wrapping_add(self.size_of(&ot));
            if oa <= a
                && b <= ob
                && self
                    .inside_any(
                        Place::Slot {
                            start: os,
                            ty: ot.clone(),
                        },
                        &ot,
                        a - oa,
                    )
                    .and_then(|p| self.place_of_type(p, &ty))
                    .is_some()
            {
                return;
            }
        }
        let evict: Vec<u64> = state
            .iter()
            .filter(|&(&os, ot)| {
                let oa = os as i64;
                let ob = oa.wrapping_add(self.size_of(ot));
                oa < b && a < ob
            })
            .map(|(&os, _)| os)
            .collect();
        for os in evict {
            state.remove(&os);
        }
        state.insert(start, ty);
    }

    /// The records C++ keeps on the stack for a `finally` around a value on the
    /// stack, `{ no exception yet, &value }`, as (first op, start,
    /// what is written). The compiler puts them where a struct it no longer needs was.
    fn cleanup_records(
        &mut self,
        order: &[i32],
        by_block: &std::collections::BTreeMap<i32, Vec<OpId>>,
    ) -> Vec<(OpId, u64, Vec<VarnodeId>)> {
        let mut out = Vec::new();
        for &b in order {
            let ops = by_block.get(&b).map(Vec::as_slice).unwrap_or(&[]);
            // Pointers to the stack stored, by the slot they are stored in.
            let mut pointers: HashMap<u64, usize> = HashMap::default();
            let mut zeros: Vec<(u64, usize)> = Vec::new();
            for (i, &o) in ops.iter().enumerate() {
                let op = self.op(o);
                let Some(v) = op.get_out() else { continue };
                if self.dropped.contains(&o) {
                    continue;
                }
                // Both at once: `(0:&value) << 64`.
                if op.code() == OpCode::IntLeft
                    && self.space(v) == "stack"
                    && self.f.vn(v).get_size() == 16
                    && self.constant(op.get_in(1)) == Some(64)
                    && let Some(pair) = self.def(op.get_in(0))
                    && pair.code() == OpCode::Piece
                    && self.stack_ptr_offset(pair.get_in(1)).is_some()
                {
                    out.push((o, self.f.vn(v).get_offset(), vec![v]));
                    continue;
                }
                if op.code() != OpCode::Copy || self.f.vn(v).get_size() != 8 {
                    continue;
                }
                if self.space(v) == "stack" && self.constant(op.get_in(0)) == Some(0) {
                    zeros.push((self.f.vn(v).get_offset(), i));
                } else if self.stack_ptr_offset(op.get_in(0)).is_some() {
                    if self.space(v) == "stack" {
                        pointers.insert(self.f.vn(v).get_offset(), i);
                    }
                    // Kept elsewhere until paths meet.
                    for &u in self.f.vn(v).descend() {
                        let uop = self.op(u);
                        if uop.code() == OpCode::Multiequal
                            && let Some(merged) = uop.get_out()
                            && self.space(merged) == "stack"
                        {
                            pointers.insert(self.f.vn(merged).get_offset(), i);
                        }
                    }
                }
            }
            // Or handed to the merge as it is.
            let fb = ops.last().and_then(|&o| self.op(o).get_parent());
            for &(start, i) in &zeros {
                let Some(fb) = fb else { break };
                let fb = self.f.block(fb);
                let merged = (0..fb.size_out()).any(|k| {
                    let next = self.f.block(fb.get_out(k));
                    let Some(edge) =
                        (0..next.size_in()).find(|&j| self.block_index(next.get_in(j)) == b)
                    else {
                        return false;
                    };
                    let next = self.block_index(fb.get_out(k));
                    by_block.get(&next).is_some_and(|ops| {
                        ops.iter().map(|&o| self.op(o)).any(|op| {
                            op.code() == OpCode::Multiequal
                                && op.get_out().is_some_and(|m| {
                                    self.space(m) == "stack"
                                        && self.f.vn(m).get_offset() == start.wrapping_add(8)
                                })
                                && self.stack_ptr_offset(op.get_in(edge as i32)).is_some()
                        })
                    })
                });
                if merged && !pointers.contains_key(&start.wrapping_add(8)) {
                    out.extend(self.op(ops[i]).get_out().map(|v| (ops[i], start, vec![v])));
                }
            }
            for (start, i) in zeros {
                if let Some(&j) = pointers.get(&start.wrapping_add(8))
                    && self.op(ops[i]).get_addr() == self.op(ops[j]).get_addr()
                {
                    let written = [i, j].map(|k| self.op(ops[k]).get_out());
                    out.push((
                        ops[i.min(j)],
                        start,
                        written.into_iter().flatten().collect(),
                    ));
                }
            }
        }
        out
    }

    /// Detects stack byte ranges reused by incompatible struct types across
    /// lifetimes and runs forward/backward per-lifetime typing so each op and
    /// stack varnode sees its active struct type.
    fn resolve_contested_stack_slots(
        &mut self,
        order: &[i32],
        by_block: &std::collections::BTreeMap<i32, Vec<OpId>>,
        successors: &HashMap<i32, Vec<i32>>,
        events: &[(OpId, u64, Ty, bool, Vec<VarnodeId>)],
        records: &[(OpId, u64, Vec<VarnodeId>)],
    ) {
        const RECORD: i64 = 16;
        // Deduplicate `(slot, ty)` pairs to detect any conflict quickly.
        let mut unique: Vec<(u64, Ty)> = Vec::new();
        for (_, slot, ty, _, _) in events {
            if !unique.iter().any(|(s, t)| s == slot && t == ty) {
                unique.push((*slot, ty.clone()));
            }
        }
        let mut contested_idx: HashSet<usize> = HashSet::default();
        for i in 0..unique.len() {
            for j in (i + 1)..unique.len() {
                if !self.slots_compatible(unique[i].0, &unique[i].1, unique[j].0, &unique[j].1) {
                    contested_idx.insert(i);
                    contested_idx.insert(j);
                }
            }
        }
        for (i, (slot, ty)) in unique.iter().enumerate() {
            let s = *slot as i64;
            let e = s.wrapping_add(self.size_of(ty));
            if records
                .iter()
                .any(|&(_, r, _)| s < (r as i64).wrapping_add(RECORD) && (r as i64) < e)
            {
                contested_idx.insert(i);
            }
        }
        if contested_idx.is_empty() {
            return;
        }
        // Build merged contested intervals (transitively including any event
        // overlapping a contested interval).
        let mut ranges: Vec<(i64, i64)> = contested_idx
            .iter()
            .map(|&i| {
                let s = unique[i].0 as i64;
                (s, s.wrapping_add(self.size_of(&unique[i].1)))
            })
            .collect();
        loop {
            ranges.sort_unstable();
            let mut merged: Vec<(i64, i64)> = Vec::new();
            for (s, e) in ranges {
                if let Some(last) = merged.last_mut()
                    && s <= last.1
                {
                    last.1 = last.1.max(e);
                } else {
                    merged.push((s, e));
                }
            }
            ranges = merged;
            let mut grew = false;
            for (slot, ty) in &unique {
                let s = *slot as i64;
                let e = s.wrapping_add(self.size_of(ty));
                if ranges.iter().any(|&(rs, re)| s < re && rs < e)
                    && !ranges.iter().any(|&(rs, re)| rs <= s && e <= re)
                {
                    ranges.push((s, e));
                    grew = true;
                }
            }
            if !grew {
                break;
            }
        }
        self.contested_ranges = ranges;
        // Keep only uncontested slots in `self.struct_slots`.
        let drop_uncontested: Vec<u64> = self
            .struct_slots
            .iter()
            .filter(|&(&s, t)| {
                let a = s as i64;
                let b = a.wrapping_add(self.size_of(t));
                self.contested_ranges
                    .iter()
                    .any(|&(rs, re)| a < re && rs < b)
            })
            .map(|(&s, _)| s)
            .collect();
        for s in drop_uncontested {
            self.struct_slots.remove(&s);
        }

        // Group events by op and map each Call/Callind's Indirect group to it.
        let mut events_by_op: HashMap<OpId, Vec<(u64, Ty, bool, Vec<VarnodeId>)>> =
            HashMap::default();
        for (op, slot, ty, is_write, built_vns) in events {
            events_by_op.entry(*op).or_default().push((
                *slot,
                ty.clone(),
                *is_write,
                built_vns.clone(),
            ));
        }
        let mut indirect_owner: HashMap<OpId, OpId> = HashMap::default();
        let mut call_indirects: HashMap<OpId, Vec<OpId>> = HashMap::default();
        for &b in order {
            let Some(ops) = by_block.get(&b) else {
                continue;
            };
            for (idx, &o) in ops.iter().enumerate() {
                let op = self.op(o);
                if matches!(op.code(), OpCode::Call | OpCode::Callind) {
                    let addr = op.get_addr();
                    let mut group = Vec::new();
                    let mut j = idx;
                    while j > 0 {
                        j -= 1;
                        let po = ops[j];
                        let pop = self.op(po);
                        if pop.code() == OpCode::Indirect && pop.get_addr() == addr {
                            indirect_owner.insert(po, o);
                            group.push(po);
                        } else {
                            break;
                        }
                    }
                    group.reverse();
                    if !group.is_empty() {
                        call_indirects.insert(o, group);
                    }
                }
            }
        }

        let op_has_conflict = |op_id: OpId, slot: u64, ty: &Ty| -> bool {
            events_by_op.get(&op_id).is_some_and(|evs| {
                evs.iter()
                    .any(|(ps, pt, _, _)| !self.slots_compatible(*ps, pt, slot, ty))
            })
        };
        let vn_overlaps = |v: VarnodeId, s: i64, e: i64| -> bool {
            if self.space(v) != "stack" {
                return false;
            }
            let va = self.f.vn(v).get_offset() as i64;
            let vb = va.wrapping_add(i64::from(self.f.vn(v).get_size()));
            va < e && s < vb
        };

        // SSA backward setup seeding: for each consuming event (`!is_write`),
        // trace the stack varnodes reaching it (through `built_vns` or the
        // call's `Indirect`s, stepping across pass-through `Indirect`s and
        // `Multiequal`s) back to their initializing stack writes.
        // `None` means multiple incompatible lifetimes claimed the same op.
        let mut backward_tags: HashMap<OpId, Option<(u64, Ty)>> = HashMap::default();
        let mut claim_backward = |op_id: OpId, slot: u64, ty: &Ty| match backward_tags.get(&op_id) {
            None => {
                backward_tags.insert(op_id, Some((slot, ty.clone())));
            }
            Some(Some((ps, pt))) if self.slots_compatible(*ps, pt, slot, ty) => {
                // Prefer the enclosing struct when nested.
                if *ps != slot || pt != ty {
                    let pa = *ps as i64;
                    let pb = pa.wrapping_add(self.size_of(pt));
                    let a = slot as i64;
                    let b = a.wrapping_add(self.size_of(ty));
                    if a <= pa && pb <= b {
                        backward_tags.insert(op_id, Some((slot, ty.clone())));
                    }
                }
            }
            Some(_) => {
                backward_tags.insert(op_id, None);
            }
        };

        // Precompute which stack varnodes are directly referenced by `built_vns`
        // of any event, so we never re-tag a varnode used by an incompatible event.
        let mut built_vn_events: HashMap<VarnodeId, Vec<(u64, Ty)>> = HashMap::default();
        for (_, slot, ty, _, built_vns) in events {
            for &bv in built_vns {
                built_vn_events
                    .entry(bv)
                    .or_default()
                    .push((*slot, ty.clone()));
            }
        }

        // Check whether stack varnode `v` flows (through pass-through Indirects
        // or Multiequals) to any incompatible consuming SlotEvent. An
        // `is_write: true` event on a later call overwrites/kills the slot
        // rather than reading the old value, so stop exploring along that edge.
        let op_has_consuming_conflict = |op_id: OpId, slot: u64, ty: &Ty| -> bool {
            events_by_op.get(&op_id).is_some_and(|evs| {
                evs.iter()
                    .any(|(ps, pt, is_w, _)| !is_w && !self.slots_compatible(*ps, pt, slot, ty))
            })
        };
        let op_has_writing_conflict = |op_id: OpId, slot: u64, ty: &Ty| -> bool {
            events_by_op.get(&op_id).is_some_and(|evs| {
                evs.iter()
                    .any(|(ps, pt, is_w, _)| *is_w && !self.slots_compatible(*ps, pt, slot, ty))
            })
        };
        let vn_feeds_conflict = |v: VarnodeId, slot: u64, ty: &Ty| -> bool {
            let mut seen: HashSet<VarnodeId> = HashSet::default();
            let mut work = vec![v];
            while let Some(cur) = work.pop() {
                if !seen.insert(cur) {
                    continue;
                }
                if let Some(evs) = built_vn_events.get(&cur)
                    && evs
                        .iter()
                        .any(|(ps, pt)| !self.slots_compatible(*ps, pt, slot, ty))
                {
                    return true;
                }
                for &u in self.f.vn(cur).descend() {
                    if self.dropped.contains(&u) {
                        continue;
                    }
                    if op_has_consuming_conflict(u, slot, ty) {
                        return true;
                    }
                    let uop = self.op(u);
                    if uop.code() == OpCode::Indirect {
                        if let Some(&owner_call) = indirect_owner.get(&u) {
                            if op_has_consuming_conflict(owner_call, slot, ty) {
                                return true;
                            }
                            if op_has_writing_conflict(owner_call, slot, ty) {
                                continue;
                            }
                        }
                        if !self.folded_stack_store(uop)
                            && let Some(out) = uop.get_out()
                        {
                            work.push(out);
                        }
                    } else if uop.code() == OpCode::Multiequal
                        && let Some(out) = uop.get_out()
                    {
                        work.push(out);
                    }
                }
            }
            false
        };

        for (call_op, slot, ty, is_write, built_vns) in events {
            if *is_write {
                continue;
            }
            let s = *slot as i64;
            let e = s.wrapping_add(self.size_of(ty));
            let mut work: Vec<VarnodeId> = Vec::new();
            for &bv in built_vns {
                if vn_overlaps(bv, s, e) {
                    work.push(bv);
                }
            }
            if let Some(inds) = call_indirects.get(call_op) {
                for &io in inds {
                    let iop = self.op(io);
                    let Some(out) = iop.get_out() else {
                        continue;
                    };
                    if !vn_overlaps(out, s, e) {
                        continue;
                    }
                    if self.folded_stack_store(iop) {
                        if !op_has_conflict(io, *slot, ty) {
                            claim_backward(io, *slot, ty);
                        }
                    } else {
                        work.push(iop.get_in(0));
                    }
                }
            }
            let mut visited: HashSet<VarnodeId> = HashSet::default();
            while let Some(v) = work.pop() {
                if !vn_overlaps(v, s, e) || !visited.insert(v) {
                    continue;
                }
                let Some(def_id) = self.f.vn(v).get_def() else {
                    continue;
                };
                if self.dropped.contains(&def_id) || op_has_conflict(def_id, *slot, ty) {
                    continue;
                }
                let dop = self.op(def_id);
                match dop.code() {
                    OpCode::Call | OpCode::Callind => {}
                    OpCode::Indirect if !self.folded_stack_store(dop) => {
                        if let Some(&owner_call) = indirect_owner.get(&def_id)
                            && op_has_conflict(owner_call, *slot, ty)
                        {
                            continue;
                        }
                        work.push(dop.get_in(0));
                    }
                    OpCode::Multiequal => {
                        if !vn_feeds_conflict(v, *slot, ty) {
                            claim_backward(def_id, *slot, ty);
                        }
                        for k in 0..dop.num_input() {
                            work.push(dop.get_in(k));
                        }
                    }
                    OpCode::Copy
                    | OpCode::Cast
                    | OpCode::Piece
                    | OpCode::Subpiece
                    | OpCode::IntAnd
                    | OpCode::IntOr
                    | OpCode::IntZext
                    | OpCode::Indirect => {
                        if vn_feeds_conflict(v, *slot, ty) {
                            continue;
                        }
                        claim_backward(def_id, *slot, ty);
                        if matches!(
                            dop.code(),
                            OpCode::Piece | OpCode::Subpiece | OpCode::IntAnd | OpCode::IntOr
                        ) {
                            for k in 0..dop.num_input() {
                                work.push(dop.get_in(k));
                            }
                        }
                    }
                    _ => {}
                }
            }
        }

        // Compute per-op activation triggers:
        // - For a Call/Callind with a SlotEvent, activate right before its
        //   contiguous Indirect group so the call's Indirect stack outputs get
        //   the new type.
        // - Add all unambiguous SSA backward setup triggers.
        // - For a consuming event (`!is_write`), also scan backward in the same
        //   block over contiguous pre-call stack setup writes into `[s, e)`.
        let mut triggers: HashMap<OpId, Vec<(u64, Ty)>> = HashMap::default();
        for (op_id, tag) in backward_tags {
            if let Some((slot, ty)) = tag {
                triggers.entry(op_id).or_default().push((slot, ty));
            }
        }
        for &b in order {
            let Some(ops) = by_block.get(&b) else {
                continue;
            };
            for (idx, &o) in ops.iter().enumerate() {
                let Some(evs) = events_by_op.get(&o) else {
                    continue;
                };
                let group_start = call_indirects
                    .get(&o)
                    .and_then(|g| g.first())
                    .and_then(|first_ind| ops.iter().position(|&x| x == *first_ind))
                    .unwrap_or(idx);
                for (slot, ty, is_write, _) in evs {
                    triggers
                        .entry(ops[group_start])
                        .or_default()
                        .push((*slot, ty.clone()));
                    if !is_write {
                        let s = *slot as i64;
                        let e = s.wrapping_add(self.size_of(ty));
                        let mut earliest: Option<usize> = None;
                        let mut j = group_start;
                        while j > 0 {
                            j -= 1;
                            let po = ops[j];
                            if self.dropped.contains(&po) {
                                continue;
                            }
                            let pop = self.op(po);
                            if matches!(pop.code(), OpCode::Call | OpCode::Callind) {
                                break;
                            }
                            if pop.code() == OpCode::Multiequal
                                || (pop.code() == OpCode::Indirect && !self.folded_stack_store(pop))
                            {
                                continue;
                            }
                            if op_has_conflict(po, *slot, ty) {
                                break;
                            }
                            let writes_overlap =
                                pop.get_out().is_some_and(|v| vn_overlaps(v, s, e));
                            let reads_overlap =
                                (0..pop.num_input()).any(|k| vn_overlaps(pop.get_in(k), s, e));
                            if reads_overlap && !writes_overlap {
                                break;
                            }
                            if writes_overlap {
                                earliest = Some(j);
                            }
                        }
                        if let Some(k) = earliest {
                            triggers
                                .entry(ops[k])
                                .or_default()
                                .push((*slot, ty.clone()));
                        }
                    }
                }
            }
        }

        // Helper: unwrap `Copy`/`Cast` to a stack source varnode if any.
        let stack_src = |t: &Self, mut v: VarnodeId| -> Option<VarnodeId> {
            for _ in 0..4 {
                if t.space(v) == "stack" {
                    return Some(v);
                }
                match t.def(v) {
                    Some(d) if matches!(d.code(), OpCode::Copy | OpCode::Cast) => v = d.get_in(0),
                    _ => return None,
                }
            }
            None
        };

        // Helper: step `state` over one op `ops[idx]`, also detecting whole or
        // multi-slice stack-to-stack struct copies from `state`.
        let step_op = |t: &Self,
                       ops: &[OpId],
                       idx: usize,
                       state: &mut std::collections::BTreeMap<u64, Ty>| {
            let o = ops[idx];
            if t.dropped.contains(&o) {
                return;
            }
            for &(at, start, _) in records {
                if at == o {
                    let a = start as i64;
                    state.retain(|&s, ty| {
                        let s = s as i64;
                        s.wrapping_add(t.size_of(ty)) <= a || a.wrapping_add(RECORD) <= s
                    });
                }
            }
            if let Some(ts) = triggers.get(&o) {
                for (slot, ty) in ts {
                    t.set_active_slot(state, *slot, ty.clone());
                }
            }
            let op = t.op(o);
            if (matches!(op.code(), OpCode::Copy | OpCode::Cast)
                || (op.code() == OpCode::Indirect && t.folded_stack_store(op)))
                && let Some(out) = op.get_out()
                && t.space(out) == "stack"
                && (t.f.vn(out).get_offset() as i64) < 0
                && let Some(src) = stack_src(t, op.get_in(0))
                && let Some((src_start, src_ty)) = t.slot_in_map(state, t.f.vn(src).get_offset())
            {
                let src_off = t.f.vn(src).get_offset();
                let dst_off = t.f.vn(out).get_offset();
                let rel = src_off.wrapping_sub(src_start);
                let dst_start = dst_off.wrapping_sub(rel);
                if dst_start != src_start && (dst_start as i64) < 0 {
                    let w = i64::from(t.f.vn(out).get_size());
                    let whole = w == t.size_of(&src_ty);
                    let multi = if whole {
                        true
                    } else {
                        let mut found = false;
                        for &no in &ops[idx + 1..] {
                            if t.dropped.contains(&no) {
                                continue;
                            }
                            let nop = t.op(no);
                            if matches!(nop.code(), OpCode::Call | OpCode::Callind) {
                                break;
                            }
                            if (matches!(nop.code(), OpCode::Copy | OpCode::Cast)
                                || (nop.code() == OpCode::Indirect && t.folded_stack_store(nop)))
                                && let Some(nout) = nop.get_out()
                                && t.space(nout) == "stack"
                                && let Some(nsrc) = stack_src(t, nop.get_in(0))
                            {
                                let nsrc_off = t.f.vn(nsrc).get_offset();
                                let nrel = nsrc_off.wrapping_sub(src_start);
                                if nrel < t.size_of(&src_ty) as u64
                                    && nrel != rel
                                    && t.f.vn(nout).get_offset().wrapping_sub(nrel) == dst_start
                                {
                                    found = true;
                                    break;
                                }
                            }
                        }
                        found
                    };
                    if multi {
                        t.set_active_slot(state, dst_start, src_ty);
                    }
                }
            }
        };

        // Forward dataflow to a fixed point across `order`.
        let mut block_in: HashMap<i32, std::collections::BTreeMap<u64, Ty>> = HashMap::default();
        if let Some(&entry) = order.first() {
            block_in.insert(entry, self.struct_slots.clone());
        }
        let reachable: HashSet<i32> = order.iter().copied().collect();
        for _ in 0..16 {
            let mut changed = false;
            for &b in order {
                let Some(mut state) = block_in.get(&b).cloned() else {
                    continue;
                };
                if let Some(ops) = by_block.get(&b) {
                    for idx in 0..ops.len() {
                        step_op(self, ops, idx, &mut state);
                    }
                }
                for &succ in successors.get(&b).map(Vec::as_slice).unwrap_or(&[]) {
                    if !reachable.contains(&succ) {
                        continue;
                    }
                    match block_in.get_mut(&succ) {
                        None => {
                            block_in.insert(succ, state.clone());
                            changed = true;
                        }
                        Some(existing) => {
                            let before = existing.len();
                            existing.retain(|k, v| state.get(k) == Some(v));
                            if existing.len() != before {
                                changed = true;
                            }
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }

        // Populate `op_struct_slots` and `vn_struct_slots` for contested slots.
        self.op_struct_slots.clear();
        self.vn_struct_slots.clear();
        self.contested_spills.clear();
        self.unread_records.clear();
        let mut untyped_contested: Vec<VarnodeId> = Vec::new();
        for &b in order {
            let Some(mut state) = block_in.get(&b).cloned() else {
                continue;
            };
            let Some(ops) = by_block.get(&b) else {
                continue;
            };
            for idx in 0..ops.len() {
                let o = ops[idx];
                step_op(self, ops, idx, &mut state);
                let contested_state: std::collections::BTreeMap<u64, Ty> = state
                    .iter()
                    .filter(|&(&s, t)| {
                        let a = s as i64;
                        let e = a.wrapping_add(self.size_of(t));
                        self.contested_ranges
                            .iter()
                            .any(|&(rs, re)| a < re && rs < e)
                    })
                    .map(|(&s, t)| (s, t.clone()))
                    .collect();
                if !contested_state.is_empty() {
                    self.op_struct_slots.insert(o, contested_state);
                }
                let op = self.op(o);
                if let Some(out) = op.get_out()
                    && self.space(out) == "stack"
                {
                    let off = self.f.vn(out).get_offset();
                    if self.is_contested_stack_offset(off) {
                        if let Some((start, ty)) = self.slot_in_map(&state, off) {
                            self.vn_struct_slots.insert(out, (start, ty));
                        } else if !matches!(op.code(), OpCode::Multiequal)
                            && !(op.code() == OpCode::Indirect && !self.folded_stack_store(op))
                        {
                            untyped_contested.push(out);
                        }
                    }
                }
            }
        }

        let record_writes: HashSet<VarnodeId> = records.iter().flat_map(|r| r.2.clone()).collect();
        // Identify untyped contested stack writes that are provably pure scalar
        // register spills (read directly via SSA and never feeding any
        // overlapping struct-slot call or typed struct varnode).
        for v in untyped_contested {
            let va = self.f.vn(v).get_offset() as i64;
            let vb = va.wrapping_add(i64::from(self.f.vn(v).get_size()));
            let mut seen: HashSet<VarnodeId> = HashSet::default();
            let mut work = vec![v];
            let mut has_direct_read = false;
            let mut unsafe_use = false;
            while let Some(cur) = work.pop() {
                if !seen.insert(cur) {
                    continue;
                }
                if built_vn_events.contains_key(&cur) {
                    unsafe_use = true;
                    break;
                }
                for &u in self.f.vn(cur).descend() {
                    if self.dropped.contains(&u) {
                        continue;
                    }
                    let uop = self.op(u);
                    if uop.code() == OpCode::Indirect && !self.folded_stack_store(uop) {
                        // A call that writes a whole struct there ends the
                        // record, which it cannot read.
                        if record_writes.contains(&v)
                            && let Some(evs) =
                                indirect_owner.get(&u).and_then(|c| events_by_op.get(c))
                            && evs.iter().any(|(ps, pt, is_write, _)| {
                                let pa = *ps as i64;
                                *is_write && pa <= va && vb <= pa.wrapping_add(self.size_of(pt))
                            })
                            && evs.iter().all(|(ps, pt, is_write, _)| {
                                let pa = *ps as i64;
                                *is_write || pa >= vb || pa.wrapping_add(self.size_of(pt)) <= va
                            })
                        {
                            continue;
                        }
                        if let Some(&owner_call) = indirect_owner.get(&u)
                            && events_by_op.get(&owner_call).is_some_and(|evs| {
                                evs.iter().any(|(ps, pt, _, _)| {
                                    let pa = *ps as i64;
                                    let pb = pa.wrapping_add(self.size_of(pt));
                                    pa < vb && va < pb
                                })
                            })
                        {
                            unsafe_use = true;
                            break;
                        }
                        if let Some(out) = uop.get_out() {
                            if self.vn_struct_slots.contains_key(&out) {
                                unsafe_use = true;
                                break;
                            }
                            work.push(out);
                        }
                    } else if uop.code() == OpCode::Multiequal {
                        if let Some(out) = uop.get_out() {
                            if self.vn_struct_slots.contains_key(&out) {
                                unsafe_use = true;
                                break;
                            }
                            work.push(out);
                        }
                    } else if uop
                        .get_out()
                        .is_some_and(|out| self.vn_struct_slots.contains_key(&out))
                    {
                        unsafe_use = true;
                        break;
                    } else if record_writes.contains(&v)
                        && matches!(uop.code(), OpCode::Subpiece | OpCode::Piece)
                        && let Some(out) = uop.get_out()
                    {
                        work.push(out);
                    } else if record_writes.contains(&v)
                        && matches!(
                            self.invariant_behind(cur),
                            Some(super::eh_parse::Invariant::StackAddr(_))
                        )
                    {
                        // Reads the address of the value, which `sem` knows.
                    } else {
                        has_direct_read = true;
                    }
                }
                if unsafe_use {
                    break;
                }
            }
            if unsafe_use {
                continue;
            }
            if has_direct_read {
                self.contested_spills.insert(v);
            } else if record_writes.contains(&v) {
                // The handler that reads it is a `finally` here.
                self.unread_records.insert(v);
            }
        }
    }

    /// The struct value whose bytes `op` copies, with the offset in it
    /// they start at.
    pub(super) fn struct_source(&mut self, op: &PcodeOp) -> R<Option<(i64, Ty)>> {
        let (mut v, mut at) = match op.code() {
            OpCode::Copy | OpCode::Indirect => (op.get_in(0), 0),
            OpCode::Subpiece => match self.constant(op.get_in(1)) {
                Some(c) => (op.get_in(0), c as i64),
                None => return Ok(None),
            },
            _ => return Ok(None),
        };
        for _ in 0..8 {
            if self.f.vn(v).is_constant() {
                return Ok(None);
            }
            if let Some(t) = self.struct_value(v)? {
                return Ok(Some((at, t)));
            }
            // A load of several fields of a struct in memory.
            if let Sem::Wide(a) = self.sem(v)?
                && let Some(leaf) = self.place_at(a)?
                && let Some((outer, ty, offset)) = self.outermost_struct(&leaf)
            {
                let _ = outer;
                return Ok(Some((at + offset, ty)));
            }
            match self.def(v) {
                Some(d) if matches!(d.code(), OpCode::Copy | OpCode::Cast) => v = d.get_in(0),
                Some(d) if d.code() == OpCode::Subpiece => {
                    at += self.constant(d.get_in(1)).ok_or("subpiece")? as i64;
                    v = d.get_in(0);
                }
                Some(d) if d.code() == OpCode::Piece => {
                    let hi = d.get_in(0);
                    let lo = d.get_in(1);
                    let lo_w = i64::from(self.f.vn(lo).get_size());
                    let load_outer = |t: &mut Self, x: VarnodeId| -> R<Option<(Place, Ty, i64)>> {
                        let Some(ld) = t.def(x) else {
                            return Ok(None);
                        };
                        if ld.code() != OpCode::Load {
                            return Ok(None);
                        }
                        let Some(p) = t.place_of(ld.get_in(1))? else {
                            return Ok(None);
                        };
                        Ok(t.outermost_struct(&p))
                    };
                    if let (Some((lo_o, lo_ty, lo_off)), Some((hi_o, hi_ty, hi_off))) =
                        (load_outer(self, lo)?, load_outer(self, hi)?)
                        && lo_ty == hi_ty
                        && self.same_place(&lo_o, &hi_o)
                        && lo_off + lo_w == hi_off
                    {
                        return Ok(Some((at + lo_off, lo_ty)));
                    }
                    return Ok(None);
                }
                _ => return Ok(None),
            }
        }
        Ok(None)
    }

    /// The stack varnodes a value is put together from, with where each
    /// goes in it: (offset in the value, stack offset).
    pub(super) fn stack_pieces(&self, v: VarnodeId, at: i64, out: &mut Vec<(i64, u64)>) {
        if self.space(v) == "stack" {
            out.push((at, self.f.vn(v).get_offset()));
            return;
        }
        let Some(op) = self.def(v) else { return };
        match op.code() {
            OpCode::Copy | OpCode::Cast => self.stack_pieces(op.get_in(0), at, out),
            OpCode::Piece => {
                let low = op.get_in(1);
                self.stack_pieces(low, at, out);
                let width = i64::from(self.f.vn(low).get_size());
                self.stack_pieces(op.get_in(0), at + width, out);
            }
            _ => {}
        }
    }

    fn stack_piece_vns(&self, v: VarnodeId, out: &mut Vec<VarnodeId>) {
        if self.space(v) == "stack" {
            out.push(v);
            return;
        }
        let Some(op) = self.def(v) else { return };
        match op.code() {
            OpCode::Copy | OpCode::Cast | OpCode::Subpiece => {
                self.stack_piece_vns(op.get_in(0), out)
            }
            OpCode::Piece => {
                self.stack_piece_vns(op.get_in(1), out);
                self.stack_piece_vns(op.get_in(0), out);
            }
            _ => {}
        }
    }

    /// Finds the value written to stack offset `target_off` at or before `pos`
    /// in `ops` (either via an attached `Indirect` or a preceding `Copy`/`Cast`/`Store`).
    fn find_fake_box_write(
        &mut self,
        ops: &[OpId],
        pos: usize,
        ind_by_off: &HashMap<u64, (OpId, VarnodeId)>,
        target_off: u64,
        want_size: Option<i32>,
    ) -> Option<(VarnodeId, Vec<OpId>)> {
        if let Some(&(io, src)) = ind_by_off.get(&target_off) {
            let out = self.op(io).get_out()?;
            if want_size.is_none_or(|sz| self.f.vn(out).get_size() == sz) {
                let mut ops_used = vec![io];
                if self.space(src) == "stack"
                    && self.f.vn(src).get_offset() == target_off
                    && let Some(d) = self.f.vn(src).get_def()
                {
                    let dop = self.op(d);
                    if matches!(dop.code(), OpCode::Copy | OpCode::Cast) {
                        ops_used.push(d);
                        return Some((dop.get_in(0), ops_used));
                    }
                }
                return Some((src, ops_used));
            }
        }
        for &po in ops[..pos].iter().rev() {
            let pop = self.op(po);
            if matches!(pop.code(), OpCode::Copy | OpCode::Cast)
                && let Some(out) = pop.get_out()
                && self.space(out) == "stack"
                && self.f.vn(out).get_offset() == target_off
                && want_size.is_none_or(|sz| self.f.vn(out).get_size() == sz)
            {
                return Some((pop.get_in(0), vec![po]));
            }
            if pop.code() == OpCode::Store
                && let Ok(Sem::Addr(Addr {
                    base: Base::Stack(sb),
                    offset: so,
                    index: None,
                })) = self.sem(pop.get_in(1))
                && sb.wrapping_add(so as u64) == target_off
                && want_size.is_none_or(|sz| self.f.vn(pop.get_in(2)).get_size() == sz)
            {
                return Some((pop.get_in(2), vec![po]));
            }
        }
        None
    }

    /// Recognises IL2CPP's stack-allocated `Il2CppFakeBox<T>` passed as the
    /// receiver (`x0`) of an instance call on a reference type (`System.Enum`,
    /// `System.ValueType`, `System.Object`):
    ///
    /// - `stack[slot + 0x00]` (8 B): `Il2CppClass*` of a value type `T`
    /// - `stack[slot + 0x08]` (8 B): monitor sentinel `-1L` (`0xffff_ffff_ffff_ffff`) or `0`
    /// - `stack[slot + 0x10]` (`size_of(T)` B): payload value of type `T`
    ///
    /// Records the call in `self.fake_boxes` so emission lowers it to
    /// `constrained. T; callvirt` (for virtual methods) or `box T; call` (for
    /// non-virtual methods), and drops the dead fake-box header/payload stack
    /// writes when nothing else reads them.
    pub(super) fn plan_fake_boxes(
        &mut self,
        order: &[i32],
        by_block: &std::collections::BTreeMap<i32, Vec<OpId>>,
    ) -> R<()> {
        let empty = Vec::new();
        for &b in order {
            let ops = by_block.get(&b).unwrap_or(&empty);
            for (pos, &o) in ops.iter().enumerate() {
                if self.dropped.contains(&o)
                    || self.plans.contains_key(&o)
                    || self.base_plans.contains_key(&o)
                {
                    continue;
                }
                let op = self.op(o);
                if op.code() != OpCode::Call {
                    continue;
                }
                let Ok(Some(callee)) = self.callee(op) else {
                    continue;
                };
                if callee.is_static {
                    continue;
                }
                let Some(m) = self.rt.metadata.method(callee.method) else {
                    continue;
                };
                let class = callee.spec.as_ref().map_or(&[][..], |s| &s.class_args);
                let Some(owner_ty) = self.owner_ty(m.declaring_type, class) else {
                    continue;
                };
                if !is_ref(&owner_ty) {
                    continue;
                }
                let abi_method = self
                    .callee_overrides
                    .get(&op_key(op))
                    .map_or(callee.method, |(_, orig)| *orig);
                let hidden = !self.rt.fully_shared_ret(self.target(op), abi_method)
                    && self.passes_ret(&callee.ret) == abi::Pass::Indirect;
                let recv_slot = 1 + i32::from(hidden);
                if recv_slot >= op.num_input() {
                    continue;
                }
                let recv = op.get_in(recv_slot);
                let Sem::Addr(Addr {
                    base: Base::Stack(base_slot),
                    offset,
                    index: None,
                }) = self.sem(recv)?
                else {
                    continue;
                };
                let slot = base_slot.wrapping_add(offset as u64);
                let call_addr = op.get_addr().get_offset();

                // Gather Indirect ops immediately attached to `o` on stack slots
                // `[slot, slot + 0x10 + ...]`.
                let mut ind_by_off: HashMap<u64, (OpId, VarnodeId)> = HashMap::default();
                for &io in ops[..pos].iter().rev() {
                    let iop = self.op(io);
                    if iop.code() != OpCode::Indirect || iop.get_addr().get_offset() != call_addr {
                        break;
                    }
                    if let Some(out) = iop.get_out()
                        && self.space(out) == "stack"
                    {
                        ind_by_off.insert(self.f.vn(out).get_offset(), (io, iop.get_in(0)));
                    }
                }

                let ptr_sz = self.layout.ptr_size as i32;
                let ptr_u64 = self.layout.ptr_size as u64;
                let hdr_u64 = self.layout.object_header as u64;
                // 1. Check `slot + 0x00` holds `Il2CppClass*` of a value type `T`.
                let Some((klass_vn, klass_ops)) =
                    self.find_fake_box_write(ops, pos, &ind_by_off, slot, Some(ptr_sz))
                else {
                    continue;
                };
                let boxed_ty = match self.sem(klass_vn)? {
                    Sem::Usage(Usage::Class(idx)) => self.rt.registration.ty(idx),
                    Sem::ClassTy(ty) => ty,
                    _ => continue,
                };
                if is_ref(&boxed_ty) || self.is_struct(&boxed_ty) {
                    continue;
                }
                let Ok(val_size) = i32::try_from(self.size_of(&boxed_ty)) else {
                    continue;
                };
                if val_size <= 0 {
                    continue;
                }

                // 2. Check `slot + ptr_size` holds monitor sentinel `-1` (or `0`).
                let Some((mon_vn, mon_ops)) = self.find_fake_box_write(
                    ops,
                    pos,
                    &ind_by_off,
                    slot.wrapping_add(ptr_u64),
                    Some(ptr_sz),
                ) else {
                    continue;
                };
                let neg_one = if ptr_sz == 4 {
                    u64::from(u32::MAX)
                } else {
                    u64::MAX
                };
                if !matches!(self.constant(mon_vn), Some(c) if c == 0 || c == neg_one || c == u64::MAX)
                {
                    continue;
                }

                // 3. Check `slot + object_header` holds the payload value of size `val_size`.
                let Some((val_vn, val_ops)) = self.find_fake_box_write(
                    ops,
                    pos,
                    &ind_by_off,
                    slot.wrapping_add(hdr_u64),
                    Some(val_size),
                ) else {
                    continue;
                };
                if self.space(val_vn) == "stack"
                    && self.f.vn(val_vn).get_offset() == slot.wrapping_add(hdr_u64)
                {
                    // Uninitialized stack slot at +header; not a real value.
                    continue;
                }

                // Drop fake-box header/payload stack write ops that have no
                // non-Indirect readers outside the fake-box call.
                let all_ind: HashSet<OpId> = klass_ops
                    .iter()
                    .chain(&mon_ops)
                    .chain(&val_ops)
                    .copied()
                    .collect();
                for &wo in &all_ind {
                    let wop = self.op(wo);
                    if wop.code() == OpCode::Indirect {
                        self.dropped.insert(wo);
                        if let Some(out) = wop.get_out() {
                            self.coalesced_dead.insert(out);
                        }
                    } else if let Some(out) = wop.get_out() {
                        let used_elsewhere = self.f.vn(out).descend().iter().any(|&u| {
                            !all_ind.contains(&u)
                                && !self.dropped.contains(&u)
                                && self.op(u).code() != OpCode::Indirect
                        });
                        if !used_elsewhere {
                            self.dropped.insert(wo);
                            self.coalesced_dead.insert(out);
                        }
                    } else if wop.code() == OpCode::Store {
                        self.dropped.insert(wo);
                    }
                }

                self.fake_boxes.insert(o, (boxed_ty, val_vn, recv_slot));
            }
        }
        Ok(())
    }

    /// Checks whether candidate receiver `v` is soundly defined and live with
    /// an un-clobbered value before call `(call_blk, call_pos)` for parameter
    /// type `param`.
    #[allow(clippy::too_many_arguments)]
    fn is_valid_receiver_at(
        &mut self,
        v: VarnodeId,
        param: &Ty,
        call_blk: i32,
        call_pos: usize,
        by_block: &std::collections::BTreeMap<i32, Vec<OpId>>,
        preds: &HashMap<i32, Vec<i32>>,
        live_blocks: &HashSet<i32>,
        idom: &HashMap<i32, i32>,
    ) -> R<bool> {
        if self.f.vn(v).is_constant() || self.coalesced_dead.contains(&v) {
            return Ok(false);
        }
        let Some(t) = self.ty(v)? else {
            return Ok(false);
        };
        if !is_ref(&t) || !self.fits(&t, param) {
            return Ok(false);
        }
        // Unwrap transparent Copy/Cast/non-folded-Indirect chains to find the
        // real defining op (or function parameter) and verify every step in
        // the chain dominates `(call_blk, call_pos)` and is not dropped.
        let mut cur = v;
        let mut def_loc: Option<(i32, usize, OpId)> = None;
        let mut base_v = v;
        for _ in 0..16 {
            if self.f.vn(cur).is_constant() || self.coalesced_dead.contains(&cur) {
                return Ok(false);
            }
            let Some(dop_id) = self.f.vn(cur).get_def() else {
                // Must be a genuine function parameter, not an undefined reg.
                if !self
                    .key(cur)
                    .is_some_and(|h| self.arg_of_high.contains_key(&h))
                {
                    return Ok(false);
                }
                base_v = cur;
                def_loc = None;
                break;
            };
            if self.dropped.contains(&dop_id) {
                return Ok(false);
            }
            let dop = self.op(dop_id);
            let Some(pblk) = dop.get_parent() else {
                return Ok(false);
            };
            let dblk = self.block_index(pblk);
            if !live_blocks.contains(&dblk) || !eh::dominates(idom, dblk, call_blk) {
                return Ok(false);
            }
            let Some(dpos) = by_block
                .get(&dblk)
                .and_then(|ops| ops.iter().position(|&x| x == dop_id))
            else {
                return Ok(false);
            };
            if dblk == call_blk && dpos >= call_pos {
                return Ok(false);
            }
            if matches!(dop.code(), OpCode::Copy | OpCode::Cast)
                || (dop.code() == OpCode::Indirect && !self.folded_stack_store(dop))
            {
                cur = dop.get_in(0);
                continue;
            }
            base_v = cur;
            def_loc = Some((dblk, dpos, dop_id));
            break;
        }
        // Verify that the CIL local for `v` (`self.key(v)`) is not overwritten
        // by another op on any path from `def_loc` (or method entry) to
        // `(call_blk, call_pos)`.
        if let Some(h) = self.key(v) {
            let writes_h = |u: OpId| -> bool {
                if self.dropped.contains(&u) {
                    return false;
                }
                if def_loc.is_some_and(|(_, _, dop)| dop == u) {
                    return false;
                }
                let uop = self.op(u);
                if uop.code() == OpCode::Indirect && !self.folded_stack_store(uop) {
                    return false;
                }
                let Some(out) = uop.get_out() else {
                    return false;
                };
                out != v && out != base_v && self.key(out) == Some(h)
            };
            let empty = Vec::new();
            let call_ops = by_block.get(&call_blk).unwrap_or(&empty);
            match def_loc {
                Some((dblk, dpos, _)) if dblk == call_blk => {
                    if call_ops[dpos + 1..call_pos].iter().copied().any(writes_h) {
                        return Ok(false);
                    }
                }
                _ => {
                    if call_ops[..call_pos].iter().copied().any(writes_h) {
                        return Ok(false);
                    }
                    let stop_blk = def_loc.map(|(dblk, _, _)| dblk);
                    let mut visited: HashSet<i32> = HashSet::default();
                    let mut work: Vec<i32> = preds
                        .get(&call_blk)
                        .map(Vec::as_slice)
                        .unwrap_or(&[])
                        .to_vec();
                    let mut hit_def_blk = false;
                    let mut revisited_call_blk = false;
                    while let Some(pb) = work.pop() {
                        if Some(pb) == stop_blk {
                            hit_def_blk = true;
                            continue;
                        }
                        if pb == call_blk {
                            revisited_call_blk = true;
                            continue;
                        }
                        if !visited.insert(pb) {
                            continue;
                        }
                        if by_block
                            .get(&pb)
                            .unwrap_or(&empty)
                            .iter()
                            .copied()
                            .any(writes_h)
                        {
                            return Ok(false);
                        }
                        if let Some(ps) = preds.get(&pb) {
                            work.extend(ps.iter().copied());
                        }
                    }
                    if hit_def_blk
                        && let Some((dblk, dpos, _)) = def_loc
                        && by_block
                            .get(&dblk)
                            .unwrap_or(&empty)
                            .get(dpos + 1..)
                            .unwrap_or(&[])
                            .iter()
                            .copied()
                            .any(writes_h)
                    {
                        return Ok(false);
                    }
                    if revisited_call_blk && call_ops[call_pos..].iter().copied().any(writes_h) {
                        return Ok(false);
                    }
                }
            }
        }
        Ok(true)
    }

    /// Returns whether `arg` (a `Sem::Value` / `Sem::Uninit` call argument) is
    /// type-compatible with `param`, either directly, via a recorded type test
    /// (`is`/`as`), or across all non-null arms of a `Multiequal` merge (e.g.
    /// `cond ? existingT : (obj as T)` where the merged type widened to a base
    /// class / `object`).
    fn arg_fits_param(&mut self, arg: VarnodeId, param: &Ty) -> R<bool> {
        let Some(actual) = self.ty(arg)? else {
            return Ok(true);
        };
        // An integer in a float's register or the other way was put there
        // (`fmov s0, w8`, or a float loaded from an integer's place): the
        // argument is its bits ([`super::values::bit_cast`]). Passing the
        // parameter's default instead drops a value the callee reads.
        if super::values::bit_cast(&actual, param).is_some() {
            return Ok(true);
        }
        // A struct of one field is passed as that field.
        if self.is_struct(&actual)
            && let Some(leaves) = self.leaves(
                Place::Local {
                    local: u16::MAX,
                    ty: actual.clone(),
                },
                &actual,
            )
            && let [(0, _, only)] = leaves.as_slice()
            && self.size_of(only) == self.size_of(&actual)
            && (self.fits(only, param) || super::values::bit_cast(only, param).is_some())
        {
            return Ok(true);
        }
        if self.fits(&actual, param)
            || self
                .tested(arg)
                .iter()
                .any(|&k| self.fits(&self.rt.registration.ty(k), param))
        {
            return Ok(true);
        }
        let rv = self.root(arg);
        if self.def(rv).is_none_or(|d| d.code() != OpCode::Multiequal) {
            return Ok(false);
        }
        let mut leaves = Vec::new();
        let mut work = vec![rv];
        let mut seen = HashSet::default();
        while let Some(cur) = work.pop() {
            let r = self.root(cur);
            if !seen.insert(r) {
                continue;
            }
            if self.constant(r) == Some(0) {
                continue;
            }
            if let Some(op) = self.def(r) {
                match op.code() {
                    OpCode::Multiequal => {
                        for i in 0..op.num_input() {
                            work.push(op.get_in(i));
                        }
                        continue;
                    }
                    // What a call leaves in a stack slot whose address it got
                    // is a value of its own.
                    OpCode::Indirect
                        if !self.f.vn(op.get_in(0)).is_constant() && self.space(r) != "stack" =>
                    {
                        work.push(op.get_in(0));
                        continue;
                    }
                    _ => {}
                }
            }
            leaves.push(r);
        }
        if leaves.is_empty() {
            return Ok(false);
        }
        for leaf in leaves {
            if !matches!(self.sem(leaf)?, Sem::Value | Sem::Uninit(_)) {
                return Ok(false);
            }
            let fits_ty = self.ty(leaf)?.is_none_or(|lt| {
                self.fits(&lt, param) || super::values::bit_cast(&lt, param).is_some()
            });
            let fits_tested = self
                .tested(leaf)
                .iter()
                .any(|&k| self.fits(&self.rt.registration.ty(k), param));
            if !fits_ty && !fits_tested {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether `arg` is kept in a register that is no argument's: the code
    /// moved it into the argument's place for the call.
    fn moved_for_call(&self, arg: VarnodeId) -> bool {
        const X0: u64 = 0x4000;
        let root = self.root(arg);
        // x19 to x28, which calls leave alone.
        !self.rt.image.is_32bit()
            && self.space(root) == "register"
            && (X0 + 19 * 8..X0 + 29 * 8).contains(&self.f.vn(root).get_offset())
    }

    /// Whether the code a call runs reads parameter `k` (`this` first).
    pub(super) fn argument_use(&mut self, op: &PcodeOp, k: usize) -> R<Use> {
        if op.code() != OpCode::Call || self.rt.image.is_32bit() {
            return Ok(Use::Unknown);
        }
        let target = self.target(op);
        let Ok(Some(callee)) = self.callee(op) else {
            return Ok(Use::Unknown);
        };
        let (class, generic) = callee.spec.as_ref().map_or((Vec::new(), Vec::new()), |s| {
            (s.class_args.clone(), s.method_args.clone())
        });
        let m = self.rt.metadata.method(callee.method).ok_or("method")?;
        let mut slots = Vec::new();
        if !callee.is_static {
            slots.push(Slot::Pointer);
        }
        for i in 0..u32::from(m.parameter_count) {
            let p = self
                .rt
                .metadata
                .parameter(m.parameter_start + i)
                .ok_or("parameter")?;
            let u = self.rt.registration.type_use(p.type_index);
            slots.push(if self.rt.fully_shared_param(target, callee.method, i) {
                Slot::Pointer
            } else {
                crate::lift::slot(
                    &self.rt.layouts,
                    &TypeUse {
                        ty: subst(&u.ty, &class, &generic),
                        ..u
                    },
                )
            });
        }
        Ok(match abi::assign(&slots).get(k) {
            Some(Some((false, r))) => argument_use(self.rt, target, *r),
            _ => Use::Unknown,
        })
    }

    /// Finds call arguments the caller never set: the register still holds
    /// a value of a type the parameter cannot take.
    pub(super) fn find_dead_args(
        &mut self,
        order: &[i32],
        by_block: &std::collections::BTreeMap<i32, Vec<OpId>>,
        successors: &HashMap<i32, Vec<i32>>,
    ) -> R<()> {
        let empty = Vec::new();
        // Record in-block outlined `Helper::NullCheck(x)` calls alongside
        // dropped `Cbranch` null checks so dead-receiver recovery sees both.
        for &b in order {
            for &o in by_block.get(&b).unwrap_or(&empty) {
                if self.dropped.contains(&o) {
                    continue;
                }
                let op = self.op(o);
                if op.code() == OpCode::Call
                    && self.rt.helper(self.target(op)) == Some(Helper::NullCheck)
                    && op.num_input() >= 2
                {
                    let x = op.get_in(1);
                    if !self.f.vn(x).is_constant() {
                        self.null_checked.push((b, Some(o), x));
                    }
                }
            }
        }

        // Lazy CFG dominators & predecessor map (built only if a dead receiver
        // is encountered). Include synthetic EH edges from `try_blocks` to
        // handler entries so blocks inside `catch`/`finally` have sound idoms.
        let mut dom_cache: Option<(HashSet<i32>, HashMap<i32, i32>, HashMap<i32, Vec<i32>>)> = None;

        for &b in order {
            let ops = by_block.get(&b).unwrap_or(&empty);
            for (call_pos, &o) in ops.iter().enumerate() {
                let op = self.op(o);
                if !matches!(op.code(), OpCode::Call | OpCode::Callind)
                    || self.plans.contains_key(&o)
                    || self.base_plans.contains_key(&o)
                {
                    continue;
                }
                let Some((_, types)) = self.call_params(op)? else {
                    continue;
                };
                let Ok(slots) = self.arg_slots(o, &types) else {
                    continue;
                };
                let is_instance = types.len() > op_params(self, op)?;
                for (k, param) in types.iter().enumerate() {
                    let slot = slots[k];
                    if slot >= op.num_input() {
                        break;
                    }
                    // A `FakeBox` call already supplies its own receiver.
                    if k == 0 && self.fake_boxes.contains_key(&o) {
                        continue;
                    }
                    // A struct's bytes come in pieces of other types.
                    if self.is_struct(param) {
                        continue;
                    }
                    let arg = op.get_in(slot);
                    let is_receiver = k == 0 && is_instance;
                    let dead = if self.f.vn(arg).is_constant() {
                        // A constant (0 / null) in the receiver slot of an
                        // instance call on a reference type is never a valid
                        // receiver; treat it as unset so we recover the real
                        // receiver or fail closed.
                        is_receiver && is_ref(param)
                    } else {
                        match self.sem(arg)? {
                            // A register clobbered by an earlier call (or merged
                            // with one on an init path): the callee never reads it.
                            Sem::Ignore => true,
                            // A register holding a value of another type was
                            // left as it was. A value the code reads from a
                            // stack slot for the call is passed on purpose
                            // (a slot reused for results of several types).
                            Sem::Value | Sem::Uninit(_) => {
                                self.space(self.root(arg)) != "stack"
                                    && !self.arg_fits_param(arg, param)?
                            }
                            // The same of a field of a struct an earlier
                            // call returned in registers.
                            Sem::Packed if is_ref(param) && self.f.vn(arg).get_size() == 8 => {
                                match self.part(arg, 0, 8)? {
                                    Some(part) => self
                                        .part_ty(&part)?
                                        .is_some_and(|t| is_ref(&t) && !self.fits(&t, param)),
                                    None => false,
                                }
                            }
                            _ => false,
                        }
                    };
                    // What the callee reads was put there for it: the type
                    // this method gives the value is what is wrong.
                    if dead && !is_receiver {
                        match self.argument_use(op, k)? {
                            Use::Read => fail!("an argument the callee reads as another type"),
                            Use::Unknown if self.moved_for_call(arg) => {
                                fail!("an argument moved for the callee, of another type")
                            }
                            Use::Unknown | Use::Ignored => {}
                        }
                    }
                    if dead {
                        self.dead_args.insert((o, slot));
                        if is_receiver {
                            let (live_blocks, idom, preds) = dom_cache.get_or_insert_with(|| {
                                let live: HashSet<i32> = order.iter().copied().collect();
                                let mut dom_succs = successors.clone();
                                if let Some(eh) = &self.eh {
                                    for reg in &eh.regions {
                                        let entries: Vec<i32> = match &reg.handler {
                                            eh::HandlerKind::Catches(arms) => {
                                                arms.iter().map(|a| a.entry).collect()
                                            }
                                            eh::HandlerKind::Finally(fin) => vec![fin.entry],
                                        };
                                        for &tb in &reg.try_blocks {
                                            let s = dom_succs.entry(tb).or_default();
                                            for &e in &entries {
                                                if !s.contains(&e) {
                                                    s.push(e);
                                                }
                                            }
                                        }
                                    }
                                }
                                let entry = order.first().copied().unwrap_or(0);
                                let (_, _, idom) = eh::compute_dominators(entry, &live, &dom_succs);
                                let mut preds: HashMap<i32, Vec<i32>> = HashMap::default();
                                for (&src, dsts) in &dom_succs {
                                    if !live.contains(&src) {
                                        continue;
                                    }
                                    for &dst in dsts {
                                        if live.contains(&dst) {
                                            preds.entry(dst).or_default().push(src);
                                        }
                                    }
                                }
                                (live, idom, preds)
                            });
                            let live_blocks = live_blocks.clone();
                            let idom = idom.clone();
                            let preds = preds.clone();

                            // For virtual calls (`Callind`), the vtable lookup
                            // itself names the exact receiver object.
                            let mut found: Option<VarnodeId> = None;
                            if op.code() == OpCode::Callind {
                                let vslot_obj = match self.sem(op.get_in(0))? {
                                    Sem::VSlot { object, .. }
                                    | Sem::GenericVirtual { object, .. } => Some(object),
                                    _ => None,
                                };
                                if let Some(obj) = vslot_obj
                                    && self.is_valid_receiver_at(
                                        obj,
                                        param,
                                        b,
                                        call_pos,
                                        by_block,
                                        &preds,
                                        &live_blocks,
                                        &idom,
                                    )?
                                {
                                    found = Some(obj);
                                }
                            }

                            // Otherwise walk up the dominator chain from `b` to
                            // find the nearest dominating null-checked value
                            // that is soundly defined and un-clobbered before `o`.
                            if found.is_none() {
                                let checks = self.null_checked.clone();
                                // 1. Earlier in-block `Helper::NullCheck` calls
                                // in `b` (never end-of-block Cbranch in `b`!).
                                let mut in_blk: Vec<(usize, VarnodeId)> = checks
                                    .iter()
                                    .filter_map(|&(cb, cop, v)| {
                                        if cb != b {
                                            return None;
                                        }
                                        let cop = cop?;
                                        let cpos = ops.iter().position(|&x| x == cop)?;
                                        (cpos < call_pos).then_some((cpos, v))
                                    })
                                    .collect();
                                in_blk.sort_by_key(|&(cpos, _)| std::cmp::Reverse(cpos));
                                for (_, v) in in_blk {
                                    if self.is_valid_receiver_at(
                                        v,
                                        param,
                                        b,
                                        call_pos,
                                        by_block,
                                        &preds,
                                        &live_blocks,
                                        &idom,
                                    )? {
                                        found = Some(v);
                                        break;
                                    }
                                }

                                // 2. Strict dominators of `b`, nearest first.
                                let mut cur = b;
                                while found.is_none() {
                                    let Some(&parent) = idom.get(&cur) else {
                                        break;
                                    };
                                    if parent == cur {
                                        break;
                                    }
                                    cur = parent;
                                    let cur_ops = by_block.get(&cur).unwrap_or(&empty);
                                    // End-of-block Cbranch null checks execute
                                    // last in `cur`, so check them before
                                    // earlier in-block NullCheck calls.
                                    let mut cands: Vec<(usize, VarnodeId)> = checks
                                        .iter()
                                        .filter_map(|&(cb, cop, v)| {
                                            if cb != cur {
                                                return None;
                                            }
                                            let rank = match cop {
                                                None => cur_ops.len(),
                                                Some(cop) => {
                                                    cur_ops.iter().position(|&x| x == cop)?
                                                }
                                            };
                                            Some((rank, v))
                                        })
                                        .collect();
                                    cands.sort_by_key(|&(rank, _)| std::cmp::Reverse(rank));
                                    for (_, v) in cands {
                                        if self.is_valid_receiver_at(
                                            v,
                                            param,
                                            b,
                                            call_pos,
                                            by_block,
                                            &preds,
                                            &live_blocks,
                                            &idom,
                                        )? {
                                            found = Some(v);
                                            break;
                                        }
                                    }
                                }
                            }

                            if let Some(v) = found {
                                self.receivers.insert(o, v);
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// Pushes the receiver of a call whose receiver register was left
    /// unset: the null-checked value, else this method's own `this`.
    pub(super) fn unset_receiver(&mut self, param: &Ty) -> R<()> {
        if let Some(v) = self.current.and_then(|c| self.receivers.get(&c).copied()) {
            return self.load(v, Some(param));
        }
        self.unset_arg(param, true)
    }

    /// Pushes what a call passes for an argument the caller left unset:
    /// `this` for a receiver when this method's `this` fits, the default
    /// value for any other parameter.
    pub(super) fn unset_arg(&mut self, param: &Ty, receiver: bool) -> R<()> {
        if receiver {
            // Only this method's own `this`, when its class is or derives
            // from the callee's (and never pass a value-type `ref this` where
            // a reference-type receiver is expected).
            let callee_owner = match param {
                Ty::Def { def, .. } | Ty::GenericInst { def, .. } => *def,
                _ => fail!("a call whose receiver the caller did not set"),
            };
            if self.sig.is_static
                || (self.sig.params.first().is_some_and(|p| p.ty.by_ref) && is_ref(param))
                || !(self.owner == callee_owner || self.derives_from(callee_owner))
            {
                fail!("a call whose receiver the caller did not set");
            }
            self.asm.ldarg(0);
            return Ok(());
        }
        match param {
            t if is_ref(t) => self.asm.ldnull(),
            Ty::Primitive(kind::R4) => self.asm.ldc_r4(0.0),
            Ty::Primitive(kind::R8) => self.asm.ldc_r8(0.0),
            Ty::Primitive(kind::I8 | kind::U8) => self.asm.ldc_i8(0),
            Ty::Ptr(_) => fail!("an unset by-reference argument"),
            // A struct's default: a local nothing writes.
            t if self.is_struct(t) => {
                let l = self.temp(t);
                self.asm.ldloc(l);
            }
            _ => self.asm.ldc_i4(0),
        }
        Ok(())
    }
}
