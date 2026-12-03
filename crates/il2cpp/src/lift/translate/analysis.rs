//! Passes over the whole function before any code is written: stepping
//! pointers, inlined constructors, what stack slots hold, and arguments
//! nothing reads.

use super::*;

impl<'x, 'e, 'a, 'r> Translator<'x, 'e, 'a, 'r> {
    /// Finds pointers stepped through arrays: a merge of an address with
    /// itself plus a constant.
    pub(super) fn find_inductions(&mut self, merges: &[OpId], lenient: bool) -> R<()> {
        for &o in merges {
            let op = self.op(o);
            let Some(m) = op.get_out() else { continue };
            let Some(h) = self.key(m) else { continue };
            if self.inductions.contains_key(&h) {
                continue;
            }
            let mut steps = Vec::new();
            let mut starts = Vec::new();
            for i in 0..op.num_input() {
                let x = op.get_in(i);
                let r = self.root(x);
                let from_self = |v: VarnodeId| self.key(v) == Some(h);
                let step = self.def(r).and_then(|d| match d.code() {
                    OpCode::Ptradd if from_self(d.get_in(0)) => Some(
                        self.constant(d.get_in(1))? as i64 * self.constant(d.get_in(2))? as i64,
                    ),
                    OpCode::IntAdd if from_self(d.get_in(0)) => {
                        self.constant(d.get_in(1)).map(|c| c as i64)
                    }
                    OpCode::IntAdd if from_self(d.get_in(1)) => {
                        self.constant(d.get_in(0)).map(|c| c as i64)
                    }
                    _ => None,
                });
                match step {
                    Some(s) => steps.push((x, s)),
                    None => starts.push(x),
                }
            }
            if steps.is_empty()
                || starts.is_empty()
                || steps.iter().any(|&(_, s)| s != steps[0].1 || s <= 0)
            {
                continue;
            }
            let mut start: Option<Addr> = None;
            let mut ok = true;
            for &x in &starts {
                if self.f.vn(x).get_def().is_none() {
                    ok = false;
                    break;
                }
                let sem = match self.sem(x) {
                    Ok(sem) => sem,
                    // Not known yet (an object an interface call not yet
                    // found returns, say).
                    Err(_) if lenient => {
                        ok = false;
                        break;
                    }
                    Err(e) => return Err(e),
                };
                match sem {
                    Sem::Addr(a) if a.index.is_none() && start.as_ref().is_none_or(|s| *s == a) => {
                        start = Some(a)
                    }
                    _ => {
                        ok = false;
                        break;
                    }
                }
            }
            let (true, Some(start)) = (ok, start) else {
                continue;
            };
            self.inductions.insert(
                h,
                Induction {
                    base: start.base,
                    offset: start.offset,
                    step: steps[0].1,
                },
            );
            for &x in &starts {
                self.induction_start.insert(x, h);
            }
            for &(x, _) in &steps {
                self.induction_step.insert(x, h);
            }
        }
        Ok(())
    }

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
                for mi in kd.method_start..kd.method_start + u32::from(kd.method_count) {
                    let Some(m) = self.rt.metadata.method(mi) else {
                        continue;
                    };
                    if m.name != ".ctor" || m.flags & 0x10 != 0 {
                        continue;
                    }
                    let template = match self.templates.get(&mi) {
                        None => fail!("NEEDCTOR:{k}"),
                        Some(None) => continue,
                        Some(Some(t)) => t.clone(),
                    };
                    if let Some(args) = self.match_template(
                        &template,
                        &callee,
                        op,
                        &class,
                        &before,
                        &after,
                        m.parameter_count,
                    )? {
                        found.push((mi, args, template.after.len()));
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
                let (ctor, args, after_count) = found.pop().unwrap();
                if on_this {
                    self.base_plans.insert(o, (ctor, args));
                } else {
                    self.plans.insert(o, (ctor, args));
                }
                self.dropped.extend(before.iter().map(|e| e.0));
                self.dropped
                    .extend(after.iter().take(after_count).map(|e| e.0));
            }
        }
        Ok(())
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
                        _ => {
                            if self.fixed_calls.contains(&op.get_addr().get_offset())
                                && let Ok(Some((_, invoke, dty, args))) = self.delegate_invoke(o)
                                && let Some(dm) = self.rt.metadata.method(invoke)
                            {
                                let class = match &dty {
                                    Ty::GenericInst { args, .. } => args.clone(),
                                    _ => Vec::new(),
                                };
                                let ret =
                                    subst(&self.rt.registration.ty(dm.return_type), &class, &[]);
                                if self.passes(&ret) == abi::Pass::Indirect
                                    && op.num_input() > 1
                                    && let Some(slot) = stack_at(self, op.get_in(1))
                                {
                                    add_event(self, o, slot, ret, true, Vec::new());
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
                                    if self.is_struct(&ty)
                                        && (by_ref || self.passes(&ty) == abi::Pass::Indirect)
                                        && let Some(slot) = stack_at(self, arg)
                                    {
                                        add_event(self, o, slot, ty, false, Vec::new());
                                    } else if by_ref
                                        && !self.is_struct(&ty)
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
                let hidden = !shared_ret && self.passes(&ret) == abi::Pass::Indirect;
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
        let mut by_start: HashMap<(u64, Ty), (HashSet<u64>, Vec<OpId>)> = HashMap::new();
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
            self.resolve_contested_stack_slots(order, by_block, succs, &events);
        }
        let covered: Vec<u64> = self
            .stack_types
            .keys()
            .copied()
            .filter(|&s| self.struct_slot_at(s).is_some() || self.is_contested_stack_offset(s))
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

    /// Detects stack byte ranges reused by incompatible struct types across
    /// lifetimes and runs forward/backward per-lifetime typing so each op and
    /// stack varnode sees its active struct type.
    fn resolve_contested_stack_slots(
        &mut self,
        order: &[i32],
        by_block: &std::collections::BTreeMap<i32, Vec<OpId>>,
        successors: &HashMap<i32, Vec<i32>>,
        events: &[(OpId, u64, Ty, bool, Vec<VarnodeId>)],
    ) {
        // Deduplicate `(slot, ty)` pairs to detect any conflict quickly.
        let mut unique: Vec<(u64, Ty)> = Vec::new();
        for (_, slot, ty, _, _) in events {
            if !unique.iter().any(|(s, t)| s == slot && t == ty) {
                unique.push((*slot, ty.clone()));
            }
        }
        let mut contested_idx: HashSet<usize> = HashSet::new();
        for i in 0..unique.len() {
            for j in (i + 1)..unique.len() {
                if !self.slots_compatible(unique[i].0, &unique[i].1, unique[j].0, &unique[j].1) {
                    contested_idx.insert(i);
                    contested_idx.insert(j);
                }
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
        let mut events_by_op: HashMap<OpId, Vec<(u64, Ty, bool, Vec<VarnodeId>)>> = HashMap::new();
        for (op, slot, ty, is_write, built_vns) in events {
            events_by_op.entry(*op).or_default().push((
                *slot,
                ty.clone(),
                *is_write,
                built_vns.clone(),
            ));
        }
        let mut indirect_owner: HashMap<OpId, OpId> = HashMap::new();
        let mut call_indirects: HashMap<OpId, Vec<OpId>> = HashMap::new();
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
        let mut backward_tags: HashMap<OpId, Option<(u64, Ty)>> = HashMap::new();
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
        let mut built_vn_events: HashMap<VarnodeId, Vec<(u64, Ty)>> = HashMap::new();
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
            let mut seen: HashSet<VarnodeId> = HashSet::new();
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
            let mut visited: HashSet<VarnodeId> = HashSet::new();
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
        let mut triggers: HashMap<OpId, Vec<(u64, Ty)>> = HashMap::new();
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
        let mut block_in: HashMap<i32, std::collections::BTreeMap<u64, Ty>> = HashMap::new();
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

        // Identify untyped contested stack writes that are provably pure scalar
        // register spills (read directly via SSA and never feeding any
        // overlapping struct-slot call or typed struct varnode).
        for v in untyped_contested {
            let va = self.f.vn(v).get_offset() as i64;
            let vb = va.wrapping_add(i64::from(self.f.vn(v).get_size()));
            let mut seen: HashSet<VarnodeId> = HashSet::new();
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
                    } else {
                        has_direct_read = true;
                    }
                }
                if unsafe_use {
                    break;
                }
            }
            if has_direct_read && !unsafe_use {
                self.contested_spills.insert(v);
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

    /// Finds call arguments the caller never set: the register still holds
    /// a value of a type the parameter cannot take.
    pub(super) fn find_dead_args(
        &mut self,
        order: &[i32],
        by_block: &std::collections::BTreeMap<i32, Vec<OpId>>,
    ) -> R<()> {
        for &b in order {
            for &o in by_block.get(&b).map(Vec::as_slice).unwrap_or(&[]) {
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
                for (k, param) in types.iter().enumerate() {
                    let slot = slots[k];
                    if slot >= op.num_input() {
                        break;
                    }
                    // A struct's bytes come in pieces of other types.
                    if self.is_struct(param) {
                        continue;
                    }
                    let arg = op.get_in(slot);
                    if self.f.vn(arg).is_constant() {
                        continue;
                    }
                    let dead = match self.sem(arg)? {
                        // A register clobbered by an earlier call (or merged
                        // with one on an init path): the callee never reads it.
                        Sem::Ignore => true,
                        Sem::Value | Sem::Uninit(_) => {
                            let tested = self.tested(arg);
                            self.ty(arg)?.is_some_and(|actual| {
                                !self.fits(&actual, param)
                                    && !tested
                                        .iter()
                                        .any(|&k| self.fits(&self.rt.registration.ty(k), param))
                            })
                        }
                        _ => false,
                    };
                    if dead {
                        self.dead_args.insert((o, slot));
                        // The receiver the code null-checked last before
                        // the call, when one fits.
                        if k == 0 && types.len() > op_params(self, op)? {
                            let mut found = None;
                            for (block, v) in self.null_checked.clone() {
                                if block <= b
                                    && let Ok(Some(t)) = self.ty(v)
                                    && self.fits(&t, param)
                                {
                                    found = Some(v);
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
            // from the callee's.
            let callee_owner = match param {
                Ty::Def { def, .. } | Ty::GenericInst { def, .. } => *def,
                _ => fail!("a call whose receiver the caller did not set"),
            };
            if self.sig.is_static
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
