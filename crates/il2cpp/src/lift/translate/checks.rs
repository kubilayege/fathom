//! Null checks IL2CPP makes that the C# does not need: a null check is
//! dropped when the code goes on to dereference the value before it does
//! anything else, so that the dereference fails where the check would. A
//! check the dereference does not cover (an effect runs first on some
//! path, or no path dereferences the value) is kept where the code makes
//! it: `if (x == null) throw new NullReferenceException();`.

use super::*;

/// What one op does, for a null check of `x` in front of it.
enum Step {
    /// Reads or writes through `x`: fails where the check would.
    Deref,
    /// Throws `NullReferenceException` itself.
    Throws,
    /// Nothing C# can see.
    Nothing,
    /// An effect, a return, or another exception.
    Observable,
}

impl<'x, 'e, 'a, 'r> Translator<'x, 'e, 'a, 'r> {
    fn same_value(&self, a: VarnodeId, b: VarnodeId) -> bool {
        let (ra, rb) = (self.root(a), self.root(b));
        ra == rb || self.key(ra).is_some_and(|k| Some(k) == self.key(rb))
    }

    /// Whether `v` is the checked value: `xs` is it and the merges that
    /// carry it on the way.
    fn is_x(&self, v: VarnodeId, xs: &[VarnodeId]) -> bool {
        xs.iter().any(|&x| self.same_value(v, x))
    }

    /// Whether `addr` is a field, element or length of the object `x`
    /// (past the object header).
    /// For a bounds check (`at` the index it checks), an element of the
    /// array `xs`.
    fn addr_in(
        &mut self,
        addr: VarnodeId,
        xs: &[VarnodeId],
        addrs: &[VarnodeId],
        at: Option<VarnodeId>,
    ) -> bool {
        if self.is_x(addr, addrs) {
            return true;
        }
        let Ok(Some(Addr {
            base: Base::Object(o),
            offset,
            index,
        })) = self.address(addr)
        else {
            return false;
        };
        if !self.is_x(o, xs) {
            return false;
        }
        // An element covers a bounds check whatever its index: the lift
        // keeps loop counters the code merged apart, so the same index is
        // not always the same variable.
        match at {
            None => offset >= 0x10 || index.is_some(),
            Some(_) => offset >= 0x20 || index.is_some(),
        }
    }

    /// `v` without the copies, casts and extensions an index goes through.
    fn strip_ext(&self, mut v: VarnodeId) -> VarnodeId {
        for _ in 0..8 {
            match self.def(v) {
                Some(op)
                    if matches!(
                        op.code(),
                        OpCode::Copy | OpCode::Cast | OpCode::IntZext | OpCode::IntSext
                    ) =>
                {
                    v = op.get_in(0);
                }
                _ => break,
            }
        }
        v
    }

    /// A bounds check's condition: `index` compared with `array.Length`:
    /// (array, index).
    pub(super) fn bounds_test(&mut self, cond: VarnodeId) -> R<Option<(VarnodeId, VarnodeId)>> {
        let mut c = cond;
        for _ in 0..4 {
            match self.def(c) {
                Some(op) if matches!(op.code(), OpCode::BoolNegate | OpCode::Copy) => {
                    c = op.get_in(0);
                }
                _ => break,
            }
        }
        let Some(op) = self.def(c) else {
            return Ok(None);
        };
        if !matches!(
            op.code(),
            OpCode::IntLess | OpCode::IntLessequal | OpCode::IntSless | OpCode::IntSlessequal
        ) {
            return Ok(None);
        }
        for (len, at) in [(op.get_in(0), op.get_in(1)), (op.get_in(1), op.get_in(0))] {
            if let Some(load) = self.def(self.strip_ext(len))
                && load.code() == OpCode::Load
                && let Some(Addr {
                    base: Base::Object(array),
                    offset: 0x18,
                    index: None,
                }) = self.address(load.get_in(1))?
            {
                return Ok(Some((array, at)));
            }
        }
        Ok(None)
    }

    /// Whether code the lift writes reads `v`: a kept variable, or a value
    /// a kept op other than a comparison takes (a struct read whole).
    fn read_by_kept_code(&self, v: VarnodeId) -> bool {
        self.is_needed(v)
            || self.f.vn(v).descend().iter().any(|&d| {
                !self.dropped.contains(&d)
                    && !matches!(
                        self.f.op(d).code(),
                        OpCode::IntEqual
                            | OpCode::IntNotequal
                            | OpCode::IntLess
                            | OpCode::IntLessequal
                            | OpCode::IntSless
                            | OpCode::IntSlessequal
                            | OpCode::Cbranch
                            | OpCode::BoolNegate
                            | OpCode::Indirect
                    )
            })
    }

    /// Whether `addr` is in an object this code allocated and has not
    /// constructed yet: nothing else sees it.
    fn fresh_object(&mut self, addr: VarnodeId) -> bool {
        match self.address(addr) {
            Ok(Some(Addr {
                base: Base::Object(o),
                ..
            })) => matches!(self.sem(o), Ok(Sem::Uninit(_))),
            _ => false,
        }
    }

    fn is_delegate_ctor(&self, m: u32) -> bool {
        let Some(method) = self.rt.metadata.method(m) else {
            return false;
        };
        if method.name != ".ctor" {
            return false;
        }
        let owner = self.e.layout.method_owner[m as usize];
        self.rt
            .metadata
            .type_def(owner)
            .filter(|d| d.parent != NONE)
            .is_some_and(|d| match self.rt.registration.ty(d.parent) {
                Ty::Def { def, .. } => self
                    .rt
                    .metadata
                    .type_def(def)
                    .is_some_and(|p| p.namespace == "System" && p.name == "MulticastDelegate"),
                _ => false,
            })
    }

    fn null_check_step(
        &mut self,
        o: OpId,
        xs: &[VarnodeId],
        addrs: &[VarnodeId],
        at: Option<VarnodeId>,
    ) -> R<Step> {
        // A bounds check: only an access to the element covers it.
        let on_x = |found: bool| {
            if found && at.is_none() {
                Step::Deref
            } else {
                Step::Observable
            }
        };
        if self.dropped.contains(&o) {
            return Ok(Step::Nothing);
        }
        let op = self.op(o);
        Ok(match op.code() {
            OpCode::Load => {
                if self.addr_in(op.get_in(1), xs, addrs, at)
                    && op.get_out().is_some_and(|v| self.read_by_kept_code(v))
                {
                    Step::Deref
                } else {
                    Step::Nothing
                }
            }
            OpCode::Store => {
                let addr = op.get_in(1);
                if self.addr_in(addr, xs, addrs, at) {
                    Step::Deref
                } else if self.fresh_object(addr)
                    || self.space(op.get_in(0)) == "stack"
                    || matches!(
                        self.address(addr),
                        Ok(Some(Addr {
                            base: Base::Stack(_),
                            ..
                        }))
                    )
                {
                    Step::Nothing
                } else {
                    Step::Observable
                }
            }
            OpCode::Call | OpCode::Callind => {
                if let Some((_, receiver)) = self.synthetic_calls.get(&o) {
                    return Ok(on_x(self.is_x(*receiver, xs)));
                }
                if let Some(mut ec) = self.ext_calls.get(&o).cloned() {
                    // What the receiver place reads.
                    let mut on = Vec::new();
                    ec.args.clear();
                    if ec.receiver.is_some() {
                        self.ext_call_inputs(&ec, &mut on);
                    }
                    return Ok(on_x(on.iter().any(|&v| self.is_x(v, xs))));
                }
                // `ref x.field` (or an element) passed: its address is taken
                // first.
                for k in 1..op.num_input() {
                    if self.addr_in(op.get_in(k), xs, addrs, at) {
                        return Ok(Step::Deref);
                    }
                }
                if op.code() == OpCode::Call {
                    match self.rt.helper(self.target(op)) {
                        Some(Helper::RaiseNamed("NullReferenceException")) if at.is_none() => {
                            return Ok(Step::Throws);
                        }
                        Some(Helper::RaiseNamed("IndexOutOfRangeException")) if at.is_some() => {
                            return Ok(Step::Throws);
                        }
                        Some(
                            Helper::NullCheck
                            | Helper::IsInst
                            | Helper::ClassInit
                            | Helper::ClassInitReturn
                            | Helper::MetadataInit
                            | Helper::MetadataInitInline
                            | Helper::MethodRgctxInit
                            | Helper::WriteBarrier
                            | Helper::ObjectNew
                            | Helper::NewArray
                            | Helper::Box
                            | Helper::GetGenericVirtualMethod
                            | Helper::InterfaceInvokeSlowPath
                            | Helper::IsAssignableFrom,
                        ) => return Ok(Step::Nothing),
                        Some(_) => return Ok(Step::Observable),
                        None => {}
                    }
                }
                if let Some(&r) = self.receivers.get(&o)
                    && self.is_x(r, xs)
                {
                    return Ok(on_x(true));
                }
                if op.code() == OpCode::Callind
                    && let Ok(Some((d, ..))) = self.delegate_invoke(o)
                {
                    return Ok(on_x(self.is_x(d, xs)));
                }
                if op.code() == OpCode::Callind
                    && let Ok(Sem::VSlot { object, .. } | Sem::GenericVirtual { object, .. }) =
                        self.sem(op.get_in(0))
                    && self.is_x(object, xs)
                {
                    return Ok(on_x(true));
                }
                // A delegate's constructor runs no managed code.
                if let Ok(Some((m, _))) = self.call_params(op)
                    && self.is_delegate_ctor(m)
                {
                    return Ok(Step::Nothing);
                }
                // A call of an instance method on `x`.
                if !self.plans.contains_key(&o)
                    && !self.base_plans.contains_key(&o)
                    && let Ok(Some((m, types))) = self.call_params(op)
                    && self
                        .rt
                        .metadata
                        .method(m)
                        .is_some_and(|d| d.flags & 0x10 == 0)
                    && let Ok(slots) = self.arg_slots(o, &types)
                    && let Some(&slot) = slots.first()
                    && slot < op.num_input()
                    && self.is_x(op.get_in(slot), xs)
                {
                    return Ok(on_x(true));
                }
                Step::Observable
            }
            // A division throws only by zero (or -1, signed).
            OpCode::IntDiv | OpCode::IntSdiv | OpCode::IntRem | OpCode::IntSrem => {
                let size = self.f.vn(op.get_in(1)).get_size().min(8);
                let ones = u64::MAX >> (64 - 8 * size);
                let signed = matches!(op.code(), OpCode::IntSdiv | OpCode::IntSrem);
                match self.constant(op.get_in(1)) {
                    Some(c) if c != 0 && !(signed && c == ones) => Step::Nothing,
                    _ => Step::Observable,
                }
            }
            OpCode::Return | OpCode::Branchind | OpCode::Callother => Step::Observable,
            _ => Step::Nothing,
        })
    }

    /// Whether every path from op `start` of block `block` dereferences `x`
    /// (or throws `NullReferenceException`) before anything observable.
    /// A merge that takes `x` from the block a path comes through is `x`
    /// on that path.
    pub(super) fn null_check_covered(
        &mut self,
        x: VarnodeId,
        at: Option<VarnodeId>,
        block: i32,
        start: usize,
        by_block: &std::collections::BTreeMap<i32, Vec<OpId>>,
        by_index: &HashMap<i32, BlockId>,
        successors: &HashMap<i32, Vec<i32>>,
    ) -> R<bool> {
        let empty = Vec::new();
        type Carried = (Vec<VarnodeId>, Vec<VarnodeId>);
        let mut work: Vec<(i32, usize, Carried)> = vec![(block, start, (vec![x], Vec::new()))];
        let mut seen: HashSet<(i32, Carried)> = HashSet::default();
        let mut steps = 0usize;
        while let Some((b, from, carried)) = work.pop() {
            let (xs, addrs) = &carried;
            // A block followed once with the same values answers for every
            // way into it; a loop back into one did nothing observable.
            if from == 0 && !seen.insert((b, carried.clone())) {
                continue;
            }
            let ops = by_block.get(&b).unwrap_or(&empty);
            let mut ended = false;
            for &o in ops.iter().skip(from) {
                steps += 1;
                if steps > 4000 {
                    return Ok(false);
                }
                match self.null_check_step(o, xs, addrs, at)? {
                    Step::Deref | Step::Throws => {
                        ended = true;
                        break;
                    }
                    Step::Observable => return Ok(false),
                    Step::Nothing => {}
                }
            }
            if ended {
                continue;
            }
            // A cast checked here of another value throws
            // InvalidCastException first.
            if let Some(&(object, _)) = self.cast_checks.get(&b)
                && !self.is_x(object, xs)
            {
                return Ok(false);
            }
            let succ = successors.get(&b).cloned().unwrap_or_default();
            if succ.is_empty() {
                return Ok(false);
            }
            for s in succ {
                let (mut next, mut next_addrs) = carried.clone();
                if let Some(&sb) = by_index.get(&s) {
                    let fb = self.f.block(sb);
                    if let Some(i) =
                        (0..fb.size_in()).find(|&i| self.block_index(fb.get_in(i)) == b)
                    {
                        for &o in by_block.get(&s).unwrap_or(&empty) {
                            let op = self.op(o);
                            if op.code() != OpCode::Multiequal || (i as i32) >= op.num_input() {
                                continue;
                            }
                            let (input, Some(out)) = (op.get_in(i as i32), op.get_out()) else {
                                continue;
                            };
                            if self.is_x(input, xs) {
                                if !next.contains(&out) {
                                    next.push(out);
                                }
                            } else if self.addr_in(input, xs, addrs, at)
                                && !next_addrs.contains(&out)
                            {
                                next_addrs.push(out);
                            }
                        }
                    }
                }
                next.sort_unstable();
                next_addrs.sort_unstable();
                work.push((s, 0, (next, next_addrs)));
            }
        }
        Ok(true)
    }
}

impl<'x, 'e, 'a, 'r> Translator<'x, 'e, 'a, 'r> {
    /// The null checks no dereference covers ([`Self::null_check_covered`]),
    /// kept: at the end of a block that branched to the raiser, or at an
    /// outlined `NullCheck` call. Their values.
    pub(super) fn plan_null_checks(
        &mut self,
        by_block: &std::collections::BTreeMap<i32, Vec<OpId>>,
        by_index: &HashMap<i32, BlockId>,
        successors: &HashMap<i32, Vec<i32>>,
    ) -> R<Vec<VarnodeId>> {
        let mut kept = Vec::new();
        let empty = Vec::new();
        let checks = self.null_checked.clone();
        let mut done: HashSet<(i32, Option<OpId>)> = HashSet::default();
        for (b, call, x) in checks {
            if !done.insert((b, call)) || !successors.contains_key(&b) {
                continue;
            }
            // A value only code the C# calls instead reads (a list's items
            // in an inlined `List.Add`) is that code's to check.
            if !self.is_needed(x)
                || self.sem(x)? != Sem::Value
                || !self.ty(x)?.is_some_and(|t| is_ref(&t))
            {
                continue;
            }
            let ops = by_block.get(&b).unwrap_or(&empty);
            let covered = match call {
                Some(c) => {
                    let Some(at) = ops.iter().position(|&o| o == c) else {
                        continue;
                    };
                    self.null_check_covered(x, None, b, at + 1, by_block, by_index, successors)?
                }
                None => {
                    if successors.get(&b).is_none_or(|next| next.len() != 1) {
                        continue;
                    }
                    // From the end of the block, through the edge's merges.
                    self.null_check_covered(x, None, b, ops.len(), by_block, by_index, successors)?
                }
            };
            if covered {
                continue;
            }
            match call {
                Some(c) => {
                    self.null_check_ops.insert(c, x);
                }
                None => {
                    self.null_checks.insert(b, x);
                }
            }
            kept.push(x);
        }
        for (b, array, at) in self.bounds_checked.clone() {
            if self.bounds_checks.contains_key(&b)
                || successors.get(&b).is_none_or(|next| next.len() != 1)
                || !self.is_needed(array)
                || self.sem(array)? != Sem::Value
                || self.sem(at)? != Sem::Value
                || !matches!(self.ty(array)?, Some(Ty::SzArray(_)))
            {
                continue;
            }
            let ops = by_block.get(&b).unwrap_or(&empty);
            if self.null_check_covered(
                array,
                Some(at),
                b,
                ops.len(),
                by_block,
                by_index,
                successors,
            )? {
                continue;
            }
            self.bounds_checks.insert(b, (array, at));
            kept.push(array);
            kept.push(at);
        }
        Ok(kept)
    }

    /// `if ((uint)index >= (uint)array.Length) throw new IndexOutOfRangeException();`
    pub(super) fn emit_bounds_check(&mut self, array: VarnodeId, at: VarnodeId) -> R<()> {
        let ctor = self
            .rt
            .library_ctor("IndexOutOfRangeException")
            .ok_or("IndexOutOfRangeException's constructor")?;
        let wide = self.f.vn(at).get_size() == 8;
        self.spill();
        let index_ty = Ty::Primitive(if wide { kind::I8 } else { kind::I4 });
        self.load(at, Some(&index_ty))?;
        self.load(array, None)?;
        self.asm.ldlen();
        // conv.i8 / conv.i4
        self.asm.unary(if wide { 0x6a } else { 0x69 });
        let ok = self.asm.label();
        // clt.un
        self.asm.compare(5);
        self.asm.brtrue(ok);
        let token = self.e.method_ref(ctor, None);
        self.asm.newobj(token, 0);
        self.asm.throw();
        self.asm.place(ok);
        Ok(())
    }

    /// `if (x == null) throw new NullReferenceException();`
    pub(super) fn emit_null_check(&mut self, x: VarnodeId) -> R<()> {
        let ctor = self
            .rt
            .library_ctor("NullReferenceException")
            .ok_or("NullReferenceException's constructor")?;
        self.spill();
        self.load(x, None)?;
        let ok = self.asm.label();
        self.asm.brtrue(ok);
        let token = self.e.method_ref(ctor, None);
        self.asm.newobj(token, 0);
        self.asm.throw();
        self.asm.place(ok);
        Ok(())
    }
}
