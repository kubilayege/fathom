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
    /// to.
    pub(super) fn find_stack_types(
        &mut self,
        order: &[i32],
        by_block: &std::collections::BTreeMap<i32, Vec<OpId>>,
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
        let mut built: Vec<(VarnodeId, Ty)> = Vec::new();
        let mut from_sources: Vec<(u64, u64, i64, Ty)> = Vec::new();
        for &b in order {
            for &o in by_block.get(&b).map(Vec::as_slice).unwrap_or(&[]) {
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
                    from_sources.push((start, slot, width, ty));
                }
                if op.code() == OpCode::Return
                    && op.num_input() > 1
                    && self.is_struct(&self.sig.ret.ty)
                    && !self.returns_indirect()
                {
                    built.push((op.get_in(1), self.sig.ret.ty.clone()));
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
                            self.record_struct_slot(slot, ty);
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
                                    self.record_struct_slot(slot, ret);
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
                                        self.record_struct_slot(slot, ty);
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
                    self.record_struct_slot(slot, ret.clone());
                }
                if shared_ret
                    && op.num_input() >= 3
                    && let Some(slot) = stack_at(self, op.get_in(op.num_input() - 2))
                {
                    if self.is_struct(&ret) {
                        if self.passes(&ret) != abi::Pass::None {
                            self.record_struct_slot(slot, ret.clone());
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
                                        self.record_struct_slot(slot, (**inner).clone());
                                    }
                                } else {
                                    self.stack_types.insert(slot, (**inner).clone());
                                }
                            }
                        }
                        t if self.is_struct(t) => match self.passes(t) {
                            abi::Pass::Indirect => {
                                if let Some(slot) = stack_at(self, arg) {
                                    self.record_struct_slot(slot, t.clone());
                                }
                            }
                            _ => built.push((arg, t.clone())),
                        },
                        _ => {}
                    }
                }
            }
        }
        // Record struct slots from struct_source candidates: whole-struct
        // writes, or partial writes whose pieces cover multiple offsets (not
        // a single scalar field extracted into its own scalar local).
        let mut by_start: HashMap<(u64, Ty), HashSet<u64>> = HashMap::new();
        for &(start, slot, width, ref ty) in &from_sources {
            if slot == start && width == self.size_of(ty) {
                self.record_struct_slot(start, ty.clone());
            } else {
                by_start
                    .entry((start, ty.clone()))
                    .or_default()
                    .insert(slot);
            }
        }
        for ((start, ty), slots) in by_start {
            if slots.len() > 1 {
                self.record_struct_slot(start, ty);
            }
        }
        // A struct put together from stack slots: a struct kept there.
        for (v, ty) in built {
            let mut pieces = Vec::new();
            self.stack_pieces(v, 0, &mut pieces);
            let starts: HashSet<u64> = pieces
                .iter()
                .map(|&(at, slot)| slot.wrapping_sub(at as u64))
                .collect();
            if starts.len() == 1 {
                let start = *starts.iter().next().unwrap();
                self.record_struct_slot(start, ty);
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
        if !self.struct_slots.is_empty() {
            self.sem_memo.clear();
            self.ty_memo.clear();
        }
        Ok(())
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
