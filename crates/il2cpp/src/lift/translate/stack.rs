//! Variables and the IL stack: the local or argument a value lives in,
//! loading and storing values, and values left on the stack for the one
//! op that reads them.

use super::*;

impl<'x, 'e, 'a, 'r> Translator<'x, 'e, 'a, 'r> {
    pub(super) fn sig_of(&mut self, ty: &Ty) -> TypeSig {
        self.e.sig(ty)
    }

    /// The local or argument holding `v`, for code that reads or takes the
    /// address of the variable itself.
    pub(super) fn slot_of(&mut self, v: VarnodeId) -> R<Holder> {
        let v = self.resolve_alias(v);
        if !self.keep_copy(v)? && self.taken.contains(&v) {
            fail!("a value taken from the stack read again");
        }
        if let Some(i) = self.pending.iter().position(|p| p.v == v) {
            self.spill_some(&[i]);
        }
        self.holder_of(v)
    }

    /// The local or argument holding the value of high variable `h`.
    pub(super) fn holder_of(&mut self, v: VarnodeId) -> R<Holder> {
        let h = self.key(v).ok_or("a value without a high variable")?;
        if let Some(&a) = self.arg_of_high.get(&h) {
            return Ok(Holder::Arg(a));
        }
        if let Some(&l) = self.local_of.get(&h) {
            return Ok(Holder::Local(l));
        }
        // A variable kept in a struct on the stack (a value the decompiler
        // merged with the struct's bytes there): the struct's local, which
        // the code also reads through the address.
        if self.space(v) == "stack"
            && let Some((start, ty)) = self.struct_slot_for_vn(v)
            && start == self.f.vn(v).get_offset()
            && self.size_of(&ty) == i64::from(self.f.vn(v).get_size())
        {
            let l = self.struct_slot_local(start, &ty);
            if !self.is_contested_stack_offset(start) {
                self.local_of.insert(h, l);
            }
            return Ok(Holder::Local(l));
        }
        let slot = self.members.get(&h).and_then(|ms| {
            let mut found: Option<(u64, Ty)> = None;
            for &m in ms {
                let n = self.f.vn(m);
                if self.space(m) != "stack" {
                    continue;
                }
                if let Some((start, ty)) = self.struct_slot_for_vn(m)
                    && start == n.get_offset()
                    && self.size_of(&ty) == i64::from(n.get_size())
                {
                    match &found {
                        None => found = Some((start, ty)),
                        Some(prev) if *prev == (start, ty) => {}
                        Some(_) => return None,
                    }
                }
            }
            found
        });
        if let Some((start, ty)) = slot {
            let l = self.struct_slot_local(start, &ty);
            if !self.is_contested_stack_offset(start) {
                self.local_of.insert(h, l);
            }
            return Ok(Holder::Local(l));
        }
        let mut ty = match self.ty(v)? {
            Some(t) => t,
            // A variable only constants flow into takes its type from
            // where it goes: `return null` must not be a long.
            None => match self.use_type(v, 0)? {
                Some(t) => t,
                None => int_ty(self.f.vn(v).get_size()),
            },
        };
        // A single-field struct (like `TimeSpan` or a 1-ref-field MessagePipe
        // wrapper) and its field may share one high variable across branches:
        // prefer the struct type so loads of the struct's field promote to
        // whole-struct loads (for reference types, only when the struct's sole
        // field is a compatible reference).
        if !self.is_struct(&ty)
            && let Some(ms) = self.members.get(&h).cloned()
        {
            let size = i64::from(self.f.vn(v).get_size());
            let ty_is_ref = is_ref(&ty);
            for m in ms {
                if m != v
                    && let Some(st) = self.ty(m)?
                    && self.is_struct(&st)
                    && self.size_of(&st) == size
                    && (!ty_is_ref
                        || self
                            .single_ref_field(&st, size)
                            .is_some_and(|f| self.assignable_ref(&ty, &f)))
                {
                    ty = st;
                    break;
                }
            }
            if !self.is_struct(&ty)
                && !ty_is_ref
                && let Some(st) = self.struct_variable(v)?
                && self.size_of(&st) == size
            {
                ty = st;
            }
        }
        // When a high variable holds references of different classes or
        // interfaces across branches, declare the local with their common
        // supertype so every branch stores cleanly and readers downcast.
        if is_ref(&ty)
            && let Some(ms) = self.members.get(&h).cloned()
        {
            for m in ms {
                // A merged address has a local of its own, for what its
                // loads read (`place_addr_local`).
                if matches!(self.sem(m), Ok(Sem::PlaceAddr(_))) {
                    continue;
                }
                if let Some(mt) = self.ty(m)?
                    && is_ref(&mt)
                    && mt != ty
                {
                    ty = self.common_ref_type(&ty, &mt);
                }
            }
        }
        // Never declare a local as `bool` when any member of its high variable
        // (or any input to a member `Multiequal`) holds a non-0/1 constant or a
        // non-bool integer/enum value.
        if ty == Ty::Primitive(kind::BOOLEAN)
            && let Some(widened) = self.widened_bool_high_ty(h, self.f.vn(v).get_size())?
        {
            ty = widened;
        }
        // Nor as a 32-bit number when a constant it takes has more bits: two
        // fields of a struct put into one register (`new Vector2Int(1, 3)`).
        if self.f.vn(v).get_size() == 8
            && matches!(&ty, Ty::Primitive(_))
            && (1..=4).contains(&self.size_of(&ty))
            && self.takes_wide_constant(h)
        {
            ty = Ty::Primitive(kind::I8);
        }
        let sig = self.sig_of(&ty);
        self.locals.push(sig);
        let l = (self.locals.len() - 1) as u16;
        self.local_of.insert(h, l);
        self.local_types.insert(l, ty);
        Ok(Holder::Local(l))
    }

    /// Whether variable `h` takes a constant of more than 32 bits.
    fn takes_wide_constant(&self, h: u32) -> bool {
        let wide = |v: VarnodeId| {
            self.constant(v).is_some_and(|n| {
                self.f.vn(v).get_size() == 8
                    && u32::try_from(n).is_err()
                    && i32::try_from(n as i64).is_err()
            })
        };
        (self.members.get(&h).into_iter().flatten()).any(|&m| {
            wide(m)
                || self.def(m).is_some_and(|d| {
                    matches!(d.code(), OpCode::Copy | OpCode::Cast | OpCode::Multiequal)
                        && (0..d.num_input()).any(|i| wide(d.get_in(i)))
                })
        })
    }

    /// If `v` is kept in a struct-typed local or by-value parameter, returns
    /// that place and struct type without allocating a local for non-struct
    /// varnodes.
    fn struct_holder_of(&mut self, v: VarnodeId) -> R<Option<(Place, Ty)>> {
        if self.deferred_vn.contains_key(&v) || self.pending.iter().any(|p| p.v == v) {
            return Ok(None);
        }
        let Some(h) = self.key(v) else {
            return Ok(None);
        };
        if let Some(&a) = self.arg_of_high.get(&h) {
            let p = &self.sig.params[usize::from(a)].ty;
            return Ok((!p.by_ref && self.is_struct(&p.ty)).then(|| {
                let st = p.ty.clone();
                (
                    Place::Pointee {
                        arg: a,
                        ty: st.clone(),
                    },
                    st,
                )
            }));
        }
        if let Some(&l) = self.local_of.get(&h) {
            return Ok(self
                .local_types
                .get(&l)
                .filter(|t| self.is_struct(t))
                .cloned()
                .map(|st| {
                    (
                        Place::Local {
                            local: l,
                            ty: st.clone(),
                        },
                        st,
                    )
                }));
        }
        if self.struct_variable(v)?.is_none() && !self.ty(v)?.is_some_and(|t| self.is_struct(&t)) {
            return Ok(None);
        }
        Ok(match self.holder_of(v)? {
            Holder::Local(l) => self
                .local_types
                .get(&l)
                .filter(|t| self.is_struct(t))
                .cloned()
                .map(|st| {
                    (
                        Place::Local {
                            local: l,
                            ty: st.clone(),
                        },
                        st,
                    )
                }),
            Holder::Arg(a) => {
                let p = &self.sig.params[usize::from(a)].ty;
                (!p.by_ref && self.is_struct(&p.ty)).then(|| {
                    let st = p.ty.clone();
                    (
                        Place::Pointee {
                            arg: a,
                            ty: st.clone(),
                        },
                        st,
                    )
                })
            }
        })
    }

    /// Pushes the value of `v`, as type `want` when known.
    pub(super) fn load(&mut self, v: VarnodeId, want: Option<&Ty>) -> R<()> {
        if let Some(&l) = self.ext_results.get(&v) {
            self.asm.ldloc(l);
            let size = i64::from(self.f.vn(v).get_size());
            if let Some(ty) = self.merged_results.get(&v)
                && self.size_of(ty) < size
            {
                // The register had it with zeros above.
                if matches!(ty, Ty::Primitive(kind::R4 | kind::R8)) {
                    fail!("the bits of a call's result in a wider register");
                }
                match self.size_of(ty) {
                    1 => self.asm.unary(0xd2), // conv.u1
                    2 => self.asm.unary(0xd1), // conv.u2
                    _ => {}
                }
                if size == 8 {
                    self.asm.unary(0x6e); // conv.u8
                }
            }
            return self.downcast(v, want);
        }
        self.load_value(v, want)
    }

    /// When `a` is a by-reference struct parameter and `want` asks for a
    /// managed pointer to a different type (such as the struct's offset-0
    /// field), pushes the address of that offset-0 field instead of `ldarg a`.
    fn load_byref_arg(&mut self, a: u16, want: Option<&Ty>) -> R<bool> {
        let p = self.sig.params[usize::from(a)].ty.clone();
        if p.by_ref
            && let Some(Ty::Ptr(inner)) = want
            && p.ty != **inner
            && self.is_struct(&p.ty)
        {
            let place = self
                .place_of_type(Place::Pointee { arg: a, ty: p.ty }, inner)
                .ok_or("a by-reference struct parameter used as a pointer to another type")?;
            self.place_address(&place)?;
            return Ok(true);
        }
        Ok(false)
    }

    /// What stack value `v` is some bytes of, and from which byte, when no
    /// code writes the variable of `v`: Ghidra cuts the bytes of one slot
    /// into others (`stack[s]:4 = Subpiece stack[s]:8`), which is no write
    /// (see [`Self::emit`]), so the bytes are only in the variable of the
    /// wider value.
    fn view_no_code_makes(&self, v: VarnodeId) -> Option<(VarnodeId, i64)> {
        let d = self.def(v)?;
        let n = self.f.vn(v);
        if d.code() != OpCode::Subpiece
            || !self.is_stack_self_view(d)
            || self.packed_merge_stores.contains_key(&v)
            || self.stack_range_has_types(n.get_offset(), n.get_size())
            || self.key(v) == self.key(d.get_in(0))
        {
            return None;
        }
        let (src, offset) = (d.get_in(0), self.constant(d.get_in(1))? as i64);
        (!self.pieces_in_variable_of(src, v)).then_some((src, offset))
    }

    /// Whether every store that made `src` wrote it piece by piece, one of
    /// them to the variable of `v`: `v` is read there.
    fn pieces_in_variable_of(&self, src: VarnodeId, v: VarnodeId) -> bool {
        let n = self.f.vn(v);
        self.makers(src).is_some_and(|makers| {
            makers.iter().all(|&d| {
                d.code() == OpCode::Piece
                    && self.is_stack_self_view(d)
                    && (0..2).map(|i| d.get_in(i)).any(|x| {
                        let x_n = self.f.vn(x);
                        self.key(x) == self.key(v)
                            && x_n.get_offset() == n.get_offset()
                            && x_n.get_size() == n.get_size()
                    })
            })
        })
    }

    /// The ops that made stack value `v`, through merges and calls that leave
    /// its slot alone; none when the method was entered with it.
    fn makers(&self, v: VarnodeId) -> Option<Vec<&'x PcodeOp>> {
        let mut found = Vec::new();
        let mut work = vec![v];
        let mut seen = HashSet::default();
        while let Some(x) = work.pop() {
            if !seen.insert(x) {
                continue;
            }
            let d = self.def(x)?;
            match d.code() {
                OpCode::Multiequal => work.extend((0..d.num_input()).map(|i| d.get_in(i))),
                OpCode::Indirect if !self.folded_stack_store(d) => work.push(d.get_in(0)),
                _ => found.push(d),
            }
        }
        Some(found)
    }

    /// The one value stores made stack value `v` with.
    fn stored_in(&self, v: VarnodeId) -> Option<VarnodeId> {
        let makers = self.makers(v)?;
        let value = makers.first()?.get_in(0);
        makers
            .iter()
            .all(|d| matches!(d.code(), OpCode::Indirect | OpCode::Copy) && d.get_in(0) == value)
            .then_some(value)
    }

    /// Pushes bytes `offset..offset + size` of `src`, a stack value.
    fn load_view(&mut self, src: VarnodeId, offset: i64, size: i64, want: Option<&Ty>) -> R<()> {
        let at = self.f.vn(src).get_offset();
        let lo = at as i64 + offset;
        if !self.slot_range_still_holds(src, lo, lo + size, &mut super::parts::Views::default())? {
            fail!("some bytes of a stack value read after its slot is written again");
        }
        // The one store that wrote the slot: that part of what it stored.
        let src = match self.stored_in(src) {
            Some(value) if self.struct_slot_for_vn(src).is_none() => value,
            _ => src,
        };
        let part = self
            .part(src, offset, size)?
            .ok_or("some bytes of a stack value")?;
        self.emit_part(&part, want)
    }

    /// The field of the struct slot at `start` that stack varnode `v` is.
    fn slot_leaf(&self, v: VarnodeId, start: u64, ty: &Ty) -> Option<super::parts::Part> {
        let n = self.f.vn(v);
        self.leaf(
            Place::Slot {
                start,
                ty: ty.clone(),
            },
            ty,
            n.get_offset().wrapping_sub(start) as i64,
            i64::from(n.get_size()),
        )
    }

    /// Reads `v`, of type `ty`, where its slot may hold another value: from a
    /// local nothing sets (see [`Self::late_slot_locals`]).
    fn load_late(&mut self, v: VarnodeId, ty: &Ty, want: Option<&Ty>) -> R<()> {
        let l = match self.late_slot_locals.get(&v) {
            Some(&l) => l,
            None => {
                let l = self.temp(ty);
                self.late_slot_locals.insert(v, l);
                l
            }
        };
        self.asm.ldloc(l);
        self.downcast_from(ty, want)
    }

    /// Copies the stack values made by `o` that are read after their slot
    /// holds others (one `out` variable passed to several calls, say).
    pub(super) fn keep_slot_values(&mut self, o: OpId) -> R<()> {
        let mut made: Vec<VarnodeId> = Vec::new();
        for &v in &self.kept_slots {
            let Some(mut d) = self.f.vn(v).get_def() else {
                continue;
            };
            // A call's results are there after the call.
            let dop = self.op(d);
            if dop.code() == OpCode::Indirect && self.space(dop.get_in(1)) == "iop" {
                d = PcodeOp::get_op_from_const(self.f.vn(dop.get_in(1)).get_addr());
            }
            if d == o {
                made.push(v);
            }
        }
        made.sort_unstable_by_key(|v| v.0);
        for v in made {
            let written_elsewhere = |o: OpId| {
                self.dropped.contains(&o)
                    || self.inline_skip.contains(&o)
                    || self.struct_writes.contains_key(&o)
                    || self.zeroings.contains_key(&o)
            };
            if written_elsewhere(o) || self.f.vn(v).get_def().is_some_and(written_elsewhere) {
                continue;
            }
            let t = match self.struct_slot_for_vn(v) {
                Some((start, ty)) => {
                    let Some(p) = self.slot_leaf(v, start, &ty) else {
                        continue;
                    };
                    let Some(t) = self.part_ty(&p)? else {
                        continue;
                    };
                    self.spill();
                    self.emit_part(&p, Some(&t))?;
                    t
                }
                None => {
                    self.spill();
                    let Holder::Local(l) = self.slot_of(v)? else {
                        continue;
                    };
                    let Some(t) = self.local_types.get(&l).cloned() else {
                        continue;
                    };
                    self.asm.ldloc(l);
                    t
                }
            };
            let l = self.temp(&t);
            self.asm.stloc(l);
            self.kept_slot_locals.insert(v, l);
        }
        Ok(())
    }

    fn load_value(&mut self, v: VarnodeId, want: Option<&Ty>) -> R<()> {
        let v = self.resolve_alias(v);
        if !self.f.vn(v).is_input()
            && let Some(a) = self.byref_arg(v)?
        {
            if !self.load_byref_arg(a, want)? {
                self.asm.ldarg(a);
            }
            return Ok(());
        }
        let n = self.f.vn(v);
        if n.is_constant() {
            let value = n.get_offset();
            let size = n.get_size();
            match want {
                Some(t) if is_ref(t) => {
                    if value != 0 {
                        fail!("a non-null constant reference");
                    }
                    self.asm.ldnull();
                }
                // Zero of a type parameter or struct: default(T). `initobj`
                // works for both reference and value types, whereas
                // `ldnull; unbox.any T` throws NullReferenceException when T is
                // a value type and `ldc.i8 0` produces an invalid struct cast.
                Some(t) if matches!(t, Ty::Var(_) | Ty::MVar(_)) || self.is_struct(t) => {
                    if value != 0 {
                        fail!("a non-zero constant of a struct or type parameter");
                    }
                    let tmp = self.temp(t);
                    self.asm.ldloca(tmp);
                    let token = self.e.type_def_or_ref(t);
                    self.asm.initobj(token);
                    self.asm.ldloc(tmp);
                }
                Some(Ty::Primitive(kind::R4)) => self.asm.ldc_r4(f32::from_bits(value as u32)),
                Some(Ty::Primitive(kind::R8)) => self.asm.ldc_r8(f64::from_bits(value)),
                Some(Ty::Primitive(kind::I8 | kind::U8)) => self.asm.ldc_i8(value as i64),
                _ if size == 8 => self.asm.ldc_i8(value as i64),
                _ => self.asm.ldc_i4(value as i32),
            }
            return Ok(());
        }
        // A field inside a struct kept on the stack read directly as a stack
        // varnode (e.g. Subpiece of a struct slot): read that field from the
        // struct's local rather than creating an uninitialized scalar local.
        if self.space(v) == "stack"
            && let Some((start, ty)) = self.struct_slot_for_vn(v)
            && (n.get_offset() != start || i64::from(n.get_size()) != self.size_of(&ty))
        {
            if let Some(p) = self.slot_leaf(v, start, &ty) {
                if let Some(&l) = self.kept_slot_locals.get(&v) {
                    self.asm.ldloc(l);
                    return match self.local_types.get(&l).cloned() {
                        Some(t) => self.downcast_from(&t, want),
                        None => Ok(()),
                    };
                }
                let lo = n.get_offset() as i64;
                let hi = lo.wrapping_add(i64::from(n.get_size()));
                if !self.slot_range_still_holds(v, lo, hi, &mut super::parts::Views::default())? {
                    let t = self.part_ty(&p)?.ok_or("a stack value of no known type")?;
                    return self.load_late(v, &t, want);
                }
                return self.emit_part(&p, want);
            }
        }
        match self.sem(v)? {
            // A whole struct where one is wanted.
            Sem::Packed | Sem::Wide(_)
                if want.is_some_and(|w| {
                    self.is_struct(w) && self.size_of(w) == i64::from(n.get_size())
                }) =>
            {
                return self.build_struct(v, want.expect("checked"));
            }
            // One field of a struct's bytes (whole width, or zero-extended
            // from a smaller field at offset 0).
            Sem::Packed | Sem::Wide(_) => {
                let size = i64::from(n.get_size());
                if let Some(part) = self.part(v, 0, size)? {
                    return self.emit_part(&part, want);
                }
                if let Some((part, src_size, mask_bit0)) = self.zero_extended_part(v)? {
                    return self.emit_zero_extended_part(&part, src_size, mask_bit0, size, want);
                }
                if let Some((part, src_off, src_size)) = self.shifted_zero_extended_part(v)? {
                    self.emit_zero_extended_part(&part, src_size, false, size, None)?;
                    self.asm.ldc_i4((src_off * 8) as i32);
                    self.asm.binary(0x62); // shl
                    return Ok(());
                }
                if let Some((part, _)) = self.sign_extended_part(v)? {
                    self.emit_part(&part, None)?;
                    if size == 8 {
                        self.asm.unary(0x6a); // conv.i8
                    }
                    return Ok(());
                }
                fail!("a struct's bytes used as one value");
            }
            // A struct of one field used as that field.
            Sem::Value
                if want.is_none_or(|w| !self.is_struct(w) && !has_generic(w))
                    && self.struct_value(v)?.is_some() =>
            {
                let size = i64::from(n.get_size());
                let part = self.part(v, 0, size)?.ok_or("a struct used as a number")?;
                let pty = self.part_ty(&part)?;
                self.emit_part(&part, want)?;
                if let Some(t) = pty
                    && is_ref(&t)
                {
                    self.downcast_from(&t, want)?;
                }
                return Ok(());
            }
            // A struct's only field read where the struct is wanted (a
            // struct of one field kept as that field): the struct.
            Sem::Value
                if let Some(w) = want
                    && self.is_struct(w)
                    && self.size_of(w) == i64::from(n.get_size())
                    && self.ty(v)?.is_some_and(|t| {
                        !self.is_struct(&t)
                            && (!is_ref(&t)
                                || self
                                    .single_ref_field(w, i64::from(n.get_size()))
                                    .is_some_and(|f| self.assignable_ref(&t, &f)))
                    })
                    && self.struct_variable(v)?.as_ref() != Some(w) =>
            {
                return self.build_struct(v, w);
            }
            // A variable or parameter that keeps a struct read as a number or
            // reference: if it is a single-field struct of the same size (e.g.
            // `TimeSpan` or a 1-ref-field MessagePipe wrapper), read its field
            // (or getter); otherwise C# has no such conversion.
            Sem::Value
                if want.is_none_or(|w| !self.is_struct(w) && !has_generic(w))
                    && let Some((outer, st)) = self.struct_holder_of(v)? =>
            {
                if self.size_of(&st) == i64::from(n.get_size())
                    && let Some(p) = self.leaf(outer, &st, 0, i64::from(n.get_size()))
                {
                    let pty = self.part_ty(&p)?;
                    self.emit_part(&p, want)?;
                    if let Some(t) = pty
                        && is_ref(&t)
                    {
                        self.downcast_from(&t, want)?;
                    }
                    return Ok(());
                }
                fail!("a struct variable read as a number")
            }
            Sem::Value => {}
            // A new object, once its constructor ran: in the variable the
            // constructor call stored it in.
            Sem::Uninit(_) => {
                let holder = self.uninit_origin(v)?;
                if !self.constructed.contains(&holder) {
                    fail!("an object used before its constructor ran");
                }
                if let Some(w) = want {
                    if self.is_struct(w) && self.size_of(w) == i64::from(n.get_size()) {
                        return self.build_struct(holder, w);
                    }
                    if !is_ref(w) && !matches!(w, Ty::Var(_) | Ty::MVar(_)) {
                        fail!("a reference used as a number");
                    }
                }
                if holder != v {
                    return match self.slot_of(holder)? {
                        Holder::Arg(a) => {
                            self.asm.ldarg(a);
                            let p = self.sig.params[usize::from(a)].ty.ty.clone();
                            self.downcast_from(&p, want)
                        }
                        Holder::Local(l) => {
                            self.asm.ldloc(l);
                            if let Some(lt) = self.local_types.get(&l).cloned() {
                                self.downcast_from(&lt, want)
                            } else {
                                self.downcast(holder, want)
                            }
                        }
                    };
                }
            }
            // The address of a struct, field, or element: a managed pointer.
            s @ (Sem::Addr(_) | Sem::Statics(_)) => {
                if let Some(Ty::Ptr(inner)) = want {
                    let a = match s {
                        Sem::Addr(a) => a,
                        Sem::Statics(t) => Addr {
                            base: Base::Statics(t),
                            offset: 0,
                            index: None,
                        },
                        _ => unreachable!(),
                    };
                    let candidate = self.place_at_any(a)?;
                    if self.is_struct(inner) {
                        let place = candidate
                            .and_then(|p| self.place_of_type(p, inner))
                            .ok_or("the address of a struct of another type")?;
                        return self.place_address(&place);
                    }
                    if let Some(p) = candidate
                        && self.place_ty(&p).is_some_and(|t| self.is_struct(&t))
                    {
                        let place = self
                            .place_of_type(p, inner)
                            .ok_or("the address of a struct of another type")?;
                        return self.place_address(&place);
                    }
                }
                if want.is_some_and(is_ref) {
                    fail!("a managed address used as an object reference");
                }
                if let Some(w) = want
                    && !matches!(w, Ty::Ptr(_) | Ty::Primitive(kind::I | kind::U))
                {
                    fail!("a managed address used as a scalar value");
                }
                return match self.place_of(v)? {
                    Some(Place::Stack(slot)) => {
                        let inner = match want {
                            Some(Ty::Ptr(inner)) => Some(inner.as_ref()),
                            other => other,
                        };
                        let local = self.stack_local(slot, inner)?;
                        if let Some(Ty::Ptr(want_inner)) = want
                            && let Some(lt) = self.local_types.get(&local).cloned()
                            && lt != **want_inner
                            && self.is_struct(&lt)
                        {
                            let place = self
                                .place_of_type(Place::Local { local, ty: lt }, want_inner)
                                .ok_or("the address of a struct of another type")?;
                            return self.place_address(&place);
                        }
                        self.asm.ldloca(local);
                        Ok(())
                    }
                    Some(Place::Field {
                        owner,
                        field,
                        owner_ty,
                        object,
                        ..
                    }) => {
                        let recv_ty = self.ty(object)?;
                        self.load_addr_vn(object, Some(&owner_ty))?;
                        let token =
                            self.field_token_on(owner, field, &owner_ty, recv_ty.as_ref())?;
                        self.asm.ldflda(token);
                        Ok(())
                    }
                    Some(Place::Static {
                        owner,
                        field,
                        owner_ty,
                        ..
                    }) => {
                        let token = self.field_token(owner, field, &owner_ty)?;
                        self.asm.ldsflda(token);
                        Ok(())
                    }
                    Some(Place::Element {
                        array,
                        index,
                        constant,
                        element,
                    }) => {
                        self.load_addr_vn(array, None)?;
                        self.element_index(index, constant)?;
                        let token = self.e.type_def_or_ref(&element);
                        self.asm.ldelema(token);
                        Ok(())
                    }
                    Some(
                        p @ (Place::Inner { .. }
                        | Place::Slot { .. }
                        | Place::Local { .. }
                        | Place::Result { .. }
                        | Place::Value { .. }),
                    ) => self.place_address(&p),
                    _ => fail!("an address not understood used as a value"),
                };
            }
            // A field handle: `ldtoken` of the field.
            Sem::Usage(Usage::Field(type_index, field)) => {
                let owner = match self.rt.registration.ty(type_index) {
                    Ty::Def { def, .. } => def,
                    _ => fail!("a field handle of a generic type"),
                };
                let index = self.rt.metadata.type_def(owner).ok_or("type")?.field_start + field;
                let token = self.e.field_ref(owner, index, None);
                self.asm.ldtoken(token);
                return Ok(());
            }
            // A type handle (`typeof(T)` hands it to
            // `Type.GetTypeFromHandle`): a `RuntimeTypeHandle` holds the
            // type's `Il2CppType*`, which the usage is, so `ldtoken` of the
            // type.
            Sem::Usage(Usage::Type(type_index))
                if want.is_some_and(|w| {
                    matches!(w, Ty::Def { def, value_type: true }
                    if self.rt.metadata.type_def(*def).is_some_and(|d| {
                        d.namespace == "System" && d.name == "RuntimeTypeHandle"
                    }))
                }) =>
            {
                let used = self.rt.registration.type_use(type_index);
                if used.by_ref {
                    fail!("a handle of a by-reference type");
                }
                let token = self.e.type_def_or_ref(&used.ty);
                self.asm.ldtoken(token);
                return Ok(());
            }
            Sem::Usage(Usage::String(index)) => {
                let text = self
                    .rt
                    .metadata
                    .string_literal(index)
                    .ok_or("string literal")?
                    .to_string();
                let token = self.e.user_string(&text);
                self.asm.ldstr(token);
                return Ok(());
            }
            Sem::Mixed(msg) => fail!("{msg}"),
            other => fail!("a value standing for {other:?} used as a value"),
        }
        if self.is_reg_input(v)
            || matches!(
                self.stack_param_of(v)?,
                Some(StackParam::Whole(_) | StackParam::MethodInfo)
            )
        {
            match self.input_arg(v)? {
                Some(a) => {
                    if self.load_byref_arg(a, want)? {
                        return Ok(());
                    }
                    self.asm.ldarg(a);
                    return self.downcast(v, want);
                }
                None => fail!("the MethodInfo argument used as a value"),
            }
        }
        // A stack slot read before anything wrote it: an incoming stack
        // argument above the frame, or a local the code reads unset (its
        // IL local starts zeroed).
        if n.is_input() && self.space(v) == "stack" && (n.get_offset() as i64) >= 0 {
            fail!("a parameter passed on the stack");
        }
        if let Some(&def) = self.deferred_vn.get(&v) {
            if want.is_some_and(is_ref) && self.ty(v)?.is_some_and(|t| !is_ref(&t)) {
                fail!("a number used as a reference");
            }
            self.emit_deferred(def, v)?;
            return self.downcast(v, want);
        }
        if self.take(v) {
            if want.is_some_and(is_ref) && self.ty(v)?.is_some_and(|t| !is_ref(&t)) {
                fail!("a number used as a reference");
            }
            return self.downcast(v, want);
        }
        if self.space(v) == "stack"
            && let Some((src, offset)) = self.view_no_code_makes(v)
        {
            return self.load_view(src, offset, i64::from(n.get_size()), want);
        }
        if self.space(v) == "stack" {
            if let Some(&l) = self.kept_slot_locals.get(&v) {
                self.asm.ldloc(l);
                return self.downcast(v, want);
            }
            let lo = n.get_offset() as i64;
            let hi = lo.wrapping_add(i64::from(n.get_size()));
            if !self.slot_range_still_holds(v, lo, hi, &mut super::parts::Views::default())? {
                let Holder::Local(l) = self.slot_of(v)? else {
                    fail!("a stack value read after its slot is written again");
                };
                let t = self.local_types.get(&l).cloned();
                let t = t.ok_or("a stack value of no known type")?;
                return self.load_late(v, &t, want);
            }
        }
        match self.slot_of(v)? {
            Holder::Arg(a) => {
                if self.load_byref_arg(a, want)? {
                    return Ok(());
                }
                self.asm.ldarg(a);
                let p = self.sig.params[usize::from(a)].ty.ty.clone();
                self.downcast_held(v, &p, want)
            }
            Holder::Local(l) => {
                if want.is_some_and(is_ref)
                    && self
                        .local_types
                        .get(&l)
                        .is_some_and(|t| !is_ref(t) && !matches!(t, Ty::Ptr(_)))
                {
                    fail!("a number used as a reference");
                }
                self.asm.ldloc(l);
                if let Some(lt) = self.local_types.get(&l).cloned() {
                    self.downcast_held(v, &lt, want)
                } else {
                    self.downcast(v, want)
                }
            }
        }
    }

    /// The type of `local`, the variable of stack slot `slot`: as declared,
    /// else the slot's.
    pub(super) fn stack_local_ty(&self, local: u16, slot: u64) -> Option<Ty> {
        self.local_types
            .get(&local)
            .or_else(|| self.stack_types.get(&slot))
            .cloned()
    }

    /// The local a stack slot lives in: the high variable Ghidra made of
    /// it, or a new local of the type the use wants.
    pub(super) fn stack_local(&mut self, slot: u64, want: Option<&Ty>) -> R<u16> {
        let want_size = self
            .stack_types
            .get(&slot)
            .or(want)
            .map(|t| self.size_of(t));
        // Ignore Ghidra-combined `Piece` stack classes (which `emit_stack_piece`
        // splits across adjacent scalar slots) so they never shadow the actual
        // scalar local at `slot`.
        let is_piece_class = |m: VarnodeId| -> bool {
            self.key(m).is_some_and(|h| {
                self.members.get(&h).is_some_and(|ms| {
                    ms.iter().any(|&x| {
                        self.space(x) == "stack"
                            && self.def(x).is_some_and(|d| d.code() == OpCode::Piece)
                    })
                })
            })
        };
        let real_at_slot: Vec<VarnodeId> = self
            .members
            .values()
            .flatten()
            .copied()
            .filter(|&m| {
                self.space(m) == "stack" && self.f.vn(m).get_offset() == slot && !is_piece_class(m)
            })
            .collect();
        // What the address of the slot leads to.
        let tied = |&m: &VarnodeId| self.f.vn(m).is_addr_tied();
        let real_at_slot: Vec<VarnodeId> = if real_at_slot.iter().any(tied) {
            real_at_slot.into_iter().filter(tied).collect()
        } else {
            real_at_slot
        };
        let is_zero_init_wide = |m: VarnodeId, ws: i64| -> bool {
            if i64::from(self.f.vn(m).get_size()) <= ws {
                return false;
            }
            let Some(h) = self.key(m) else {
                return false;
            };
            let Some(ms) = self.members.get(&h) else {
                return false;
            };
            let mut saw_def = false;
            for &x in ms {
                let Some(d) = self.def(x) else {
                    continue;
                };
                match d.code() {
                    OpCode::Multiequal => {}
                    OpCode::Indirect if !self.folded_stack_store(d) => {}
                    OpCode::Copy if self.is_zero(d.get_in(0)) => saw_def = true,
                    _ => return false,
                }
            }
            saw_def
        };
        let found = match want_size {
            Some(ws) => {
                let exact = real_at_slot
                    .iter()
                    .copied()
                    .filter(|&m| i64::from(self.f.vn(m).get_size()) == ws)
                    .min_by_key(|&m| m.0);
                if exact.is_some() {
                    exact
                } else if !real_at_slot.is_empty() {
                    let zero_wide = real_at_slot
                        .iter()
                        .copied()
                        .filter(|&m| is_zero_init_wide(m, ws))
                        .min_by_key(|&m| m.0);
                    if zero_wide.is_some() {
                        zero_wide
                    } else {
                        fail!("stack slot reused with incompatible size");
                    }
                } else {
                    None
                }
            }
            None => real_at_slot
                .iter()
                .copied()
                .min_by_key(|&m| (self.f.vn(m).get_size(), m.0)),
        };
        if let Some(m) = found
            && let Holder::Local(l) = self.slot_of(m)?
        {
            return Ok(l);
        }
        let key = u32::MAX - (slot as u32 & 0xffff);
        if let Some(&l) = self.local_of.get(&key) {
            return Ok(l);
        }
        let ty = self
            .stack_types
            .get(&slot)
            .cloned()
            .or_else(|| want.cloned())
            .ok_or("a stack slot of unknown type")?;
        let sig = self.sig_of(&ty);
        self.locals.push(sig);
        let l = (self.locals.len() - 1) as u16;
        self.local_of.insert(key, l);
        Ok(l)
    }

    /// The local of stack varnode `v`: its slot's when code may reach the
    /// slot through its address, or that of `v`'s own variable, one of
    /// several the slot may hold in turn.
    pub(super) fn merge_local(&mut self, v: VarnodeId, want: Option<&Ty>) -> R<u16> {
        if !self.f.vn(v).is_addr_tied()
            && let Holder::Local(l) = self.holder_of(v)?
        {
            return Ok(l);
        }
        self.stack_local(self.f.vn(v).get_offset(), want)
    }

    /// Validates `v`'s type against its holder and returns the holder.
    fn checked_holder(&mut self, v: VarnodeId) -> R<Holder> {
        let holder = self.holder_of(v)?;
        // One register reused for references of unrelated classes: one C#
        // variable cannot hold both.
        let declared = match holder {
            Holder::Arg(a) => {
                let p = &self.sig.params[usize::from(a)];
                (!p.ty.by_ref).then(|| p.ty.ty.clone())
            }
            Holder::Local(l) => self.local_types.get(&l).cloned(),
        };
        let declared_local = match holder {
            Holder::Local(_) => declared.clone().filter(
                |t| matches!(t, Ty::Primitive(k) if (kind::BOOLEAN..=kind::U8).contains(k)),
            ),
            Holder::Arg(_) => None,
        };
        if self.ty(v)? == Some(Ty::Primitive(kind::VOID)) {
            fail!("the result of a call that returns nothing used as a value");
        }
        if let (Some(d), Some(t)) = (declared, self.ty(v)?) {
            if is_ref(&d) && is_ref(&t) && !self.assignable_ref(&t, &d) {
                fail!("one variable for references of unrelated classes");
            }
            // Nor a reference and a number (including enums, which share 4-byte
            // register width with references on 32-bit targets).
            let number = |t: &Ty| {
                matches!(t, Ty::Primitive(k) if (kind::BOOLEAN..=kind::R8).contains(k)
                    || matches!(*k, kind::I | kind::U))
                    || self.is_enum(t)
            };
            if (is_ref(&d) && number(&t)) || (number(&d) && is_ref(&t)) {
                fail!("one variable for a reference and a number");
            }
            if (is_ref(&d) && self.is_struct(&t)) || (self.is_struct(&d) && is_ref(&t)) {
                let compatible = if self.is_struct(&d) && is_ref(&t) {
                    self.single_ref_field(&d, self.size_of(&d))
                        .is_some_and(|f| self.assignable_ref(&t, &f))
                } else {
                    self.single_ref_field(&t, self.size_of(&t))
                        .is_some_and(|f| self.assignable_ref(&f, &d))
                };
                if !compatible {
                    fail!("one variable for a reference and a struct");
                }
            }
            if (number(&d) && self.is_struct(&t)) || (self.is_struct(&d) && number(&t)) {
                fail!("one variable for a struct and a number");
            }
        }
        // A stack value kept in an integer local, whose upper bytes are
        // another local: `stloc` fills the one and the other never gets its
        // part. Ghidra writes two adjacent
        // `int` locals as one 8-byte value (`IntLeft(IntZext(hi), 32)` puts
        // `hi` in the upper local); `emit_stack_piece` and
        // `emit_stack_shifted` split the shapes they understand before this.
        if let Holder::Local(_) = holder
            && self.space(v) == "stack"
            && declared_local.is_some()
        {
            let at = self.f.vn(v).get_offset();
            let wide = u64::from(self.f.vn(v).get_size() as u32);
            if self
                .stack_types
                .keys()
                .any(|&k| (1..wide).contains(&k.wrapping_sub(at)))
            {
                fail!("a wide stack value that covers another local");
            }
        }
        Ok(holder)
    }

    /// Stores directly into `v`'s variable without leaving it on the
    /// expression stack (for string literals and constructed objects).
    pub(super) fn store_direct(&mut self, v: VarnodeId) -> R<()> {
        if self.inline_targets.last() == Some(&v) {
            return Ok(());
        }
        let holder = self.checked_holder(v)?;
        self.store_bits(v, holder)?;
        match holder {
            Holder::Arg(a) => self.asm.starg(a),
            Holder::Local(l) => self.asm.stloc(l),
        }
        Ok(())
    }

    /// When `st` is a single-field struct of size `size` whose sole scalar leaf
    /// at offset 0 has a reference type `F`, returns `Some(F)`.
    pub(super) fn single_ref_field(&self, st: &Ty, size: i64) -> Option<Ty> {
        if !self.is_struct(st) || self.size_of(st) != size {
            return None;
        }
        let probe = Place::Local {
            local: u16::MAX,
            ty: st.clone(),
        };
        let leaves = self.leaves(probe, st)?;
        if leaves.len() == 1
            && leaves[0].0 == 0
            && self.size_of(&leaves[0].2) == size
            && is_ref(&leaves[0].2)
        {
            Some(leaves[0].2.clone())
        } else {
            None
        }
    }

    /// The varnode a new object is kept in: the allocation call's output, or a
    /// `Multiequal` merging unconstructed allocations of the same class.
    pub(super) fn uninit_origin(&mut self, v: VarnodeId) -> R<VarnodeId> {
        let mut current = v;
        for _ in 0..8 {
            let Some(op) = self.def(current) else { break };
            match op.code() {
                OpCode::Multiequal => return Ok(current),
                OpCode::Call => return Ok(current),
                OpCode::Copy | OpCode::Cast | OpCode::Indirect => current = op.get_in(0),
                _ => break,
            }
        }
        self.uninit_holder(v)
    }

    /// Converts a reference of type `have` on the IL stack into a single-ref-
    /// field wrapper struct `want` via an accessible 1-arg constructor or
    /// field store.
    fn wrap_ref_into_struct(&mut self, have: &Ty, want: &Ty) -> R<()> {
        let Some((owner, fields)) = self.struct_fields(want) else {
            fail!("one variable for a reference and a struct");
        };
        if fields.len() != 1 || fields[0].1 != 0 || !self.assignable_ref(have, &fields[0].2) {
            fail!("one variable for a reference and a struct");
        }
        let (field_idx, _, field_ty) = fields[0].clone();
        let class_args: Vec<Ty> = match want {
            Ty::GenericInst { args, .. } => args.clone(),
            _ => Vec::new(),
        };
        if let Some(d) = self.rt.metadata.type_def(owner) {
            for mi in d.method_start..d.method_start + u32::from(d.method_count) {
                let Some(m) = self.rt.metadata.method(mi) else {
                    continue;
                };
                if mi == self.method
                    || m.name != ".ctor"
                    || m.flags & 0x10 != 0
                    || m.parameter_count != 1
                    || !self.accessible(owner, u32::from(m.flags & 7))
                {
                    continue;
                }
                let Some(param) = self.rt.metadata.parameter(m.parameter_start) else {
                    continue;
                };
                if param.type_index == NONE {
                    continue;
                }
                let raw = self.rt.registration.type_use(param.type_index);
                if raw.by_ref {
                    continue;
                }
                let pty = subst(&raw.ty, &class_args, &[]);
                if pty != field_ty {
                    continue;
                }
                let spec = (!class_args.is_empty()).then(|| crate::registration::MethodSpec {
                    method: mi,
                    class_args: class_args.clone(),
                    method_args: Vec::new(),
                });
                let tok = self.method_token(mi, spec.as_ref());
                self.asm.newobj(tok, 1);
                return Ok(());
            }
        }
        if self.field_visible(owner, field_idx) {
            let f_idx = self
                .rt
                .metadata
                .type_def(owner)
                .map_or(0, |d| d.field_start)
                + field_idx;
            let read_only = self
                .rt
                .metadata
                .field(f_idx)
                .is_some_and(|f| self.rt.registration.type_use(f.type_index).attrs & 0x20 != 0);
            let same_image = self.e.layout.fields[f_idx as usize].0 == self.e.image;
            if !read_only || same_image {
                let val_tmp = self.temp(have);
                self.asm.stloc(val_tmp);
                let out_tmp = self.temp(want);
                let out_tok = self.e.type_def_or_ref(want);
                self.asm.ldloca(out_tmp);
                self.asm.initobj(out_tok);
                self.asm.ldloca(out_tmp);
                self.asm.ldloc(val_tmp);
                let field_tok = self.field_token(owner, field_idx, want)?;
                self.asm.stfld(field_tok);
                self.asm.ldloc(out_tmp);
                return Ok(());
            }
        }
        fail!("one variable for a reference and a struct")
    }

    /// Unwraps a single-ref-field struct `have` on the IL stack into its sole
    /// reference field, cast to `want` if needed.
    fn unwrap_single_ref_struct(&mut self, have: &Ty, want: &Ty) -> R<()> {
        let tmp = self.temp(have);
        self.asm.stloc(tmp);
        let outer = Place::Local {
            local: tmp,
            ty: have.clone(),
        };
        let Some(p) = self.leaf(outer, have, 0, self.size_of(have)) else {
            fail!("one variable for a reference and a struct");
        };
        let pty = self.part_ty(&p)?;
        self.emit_part(&p, Some(want))?;
        if let Some(t) = pty
            && is_ref(&t)
        {
            self.downcast_from(&t, Some(want))?;
        }
        Ok(())
    }

    /// A float kept in the variable of an integer, or the other way (a
    /// register merged from both), or a single-ref-field struct aliasing its
    /// reference field: converts the value just pushed to match the variable's
    /// type. Whether it was converted.
    fn store_bits(&mut self, v: VarnodeId, holder: Holder) -> R<bool> {
        let declared = match holder {
            Holder::Arg(a) => {
                let p = &self.sig.params[usize::from(a)];
                (!p.ty.by_ref).then(|| p.ty.ty.clone())
            }
            Holder::Local(l) => self.local_types.get(&l).cloned(),
        };
        if let (Some(d), Some(t)) = (declared, self.ty(v)?) {
            if let Some(bits) = super::values::bit_cast(&t, &d) {
                self.bit_cast(bits)?;
                return Ok(true);
            }
            if self.is_struct(&d) && is_ref(&t) {
                self.wrap_ref_into_struct(&t, &d)?;
                return Ok(true);
            }
            if is_ref(&d) && self.is_struct(&t) {
                self.unwrap_single_ref_struct(&t, &d)?;
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Whether `v` (a `Sem::Uninit` copy of an allocated object) belongs to a
    /// high variable that is actually read through `v`'s own local (e.g. a
    /// `Multiequal` merge or stack slot) rather than redirected to `object`.
    pub(super) fn uninit_copy_needs_store(&mut self, v: VarnodeId) -> R<bool> {
        if self.space(v) == "stack" {
            return Ok(true);
        }
        let Some(h) = self.key(v) else {
            return Ok(false);
        };
        if self.arg_of_high.contains_key(&h) {
            return Ok(true);
        }
        let members = self.members.get(&h).cloned().unwrap_or_default();
        for m in members {
            if self.space(m) == "stack" || !matches!(self.sem(m)?, Sem::Uninit(_)) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Stores a freshly constructed object (`newobj` on top of the stack)
    /// into its allocation variable and any copy chain leading to `receiver`.
    pub(super) fn finish_newobj(&mut self, receiver: VarnodeId) -> R<()> {
        let object = self.uninit_origin(receiver)?;
        self.store(object)?;
        self.constructed.insert(object);
        self.written_uninits.insert(object);
        let mut current = receiver;
        let mut seen_keys = HashSet::default();
        if let Some(k) = self.key(object) {
            seen_keys.insert(k);
        }
        for _ in 0..8 {
            if current == object {
                break;
            }
            if let Some(k) = self.key(current)
                && seen_keys.insert(k)
                && self.uninit_copy_needs_store(current)?
            {
                self.load(object, None)?;
                self.store_direct(current)?;
            }
            self.written_uninits.insert(current);
            match self.def(current) {
                Some(op) if matches!(op.code(), OpCode::Copy | OpCode::Cast) => {
                    current = op.get_in(0);
                }
                _ => break,
            }
        }
        Ok(())
    }

    /// Pops into the holder of `v`.
    /// Stores the value on the stack in `v`'s variable; or, for a value
    /// its op computes for one later op in the same block, leaves it on
    /// the stack. If that op takes it first thing, with nothing emitted
    /// since, the two make one expression, as compiled C# does; otherwise
    /// the store goes in after all ([`Self::spill`]), so evaluation order
    /// never changes.
    pub(super) fn store(&mut self, v: VarnodeId) -> R<()> {
        if self.inline_targets.last() == Some(&v) {
            return Ok(());
        }
        let holder = self.checked_holder(v)?;
        if self.store_bits(v, holder)? {
            match holder {
                Holder::Arg(a) => self.asm.starg(a),
                Holder::Local(l) => self.asm.stloc(l),
            }
            return Ok(());
        }
        if let Some(user) = self.inlinable(v)? {
            self.pushes += 1;
            self.pending.push(Pending {
                v,
                def: self.current.ok_or("no current op")?,
                user,
                seq: self.pushes,
                end: self.asm.position(),
                holder,
                taken: false,
            });
            return Ok(());
        }
        match holder {
            Holder::Arg(a) => self.asm.starg(a),
            Holder::Local(l) => self.asm.stloc(l),
        }
        Ok(())
    }

    /// The op that reads `v`, when `v` may stay on the stack for it: a
    /// register value that the op being emitted computes, read once, later
    /// in the same block, by something other than a merge. Narrow integers
    /// are left out (a store truncates them).
    pub(super) fn inlinable(&mut self, v: VarnodeId) -> R<Option<OpId>> {
        if !self.inline_targets.is_empty() {
            return Ok(None);
        }
        let n = self.f.vn(v);
        if n.is_input() || !matches!(self.space(v).as_str(), "register" | "unique" | "join") {
            return Ok(None);
        }
        let (Some(def), [user]) = (n.get_def(), n.descend()) else {
            return Ok(None);
        };
        let user = *user;
        if self.current != Some(def)
            || self.inline_skip.contains(&user)
            || self.f.op(user).get_parent() != self.f.op(def).get_parent()
            || matches!(
                self.f.op(user).code(),
                OpCode::Multiequal | OpCode::Indirect
            )
            || self.snaps.contains_key(&v)
            || self.addr_snap_vns.contains(&v)
        {
            return Ok(None);
        }
        // Other instances of the variable need not see this one: the
        // decompiler merges only instances whose lives do not overlap, so
        // nothing reads the variable for this value but its one use.
        let Some(h) = self.key(v) else {
            return Ok(None);
        };
        if self.arg_of_high.contains_key(&h) {
            return Ok(None);
        }
        if let Some(&l) = self.local_of.get(&h)
            && self.local_types.get(&l).is_some_and(|t| self.is_struct(t))
        {
            return Ok(None);
        }
        if self.sem(v)? != Sem::Value {
            return Ok(None);
        }
        let narrow = |t: &Ty| {
            matches!(
                t,
                Ty::Primitive(kind::I1 | kind::U1 | kind::I2 | kind::U2 | kind::CHAR)
            )
        };
        Ok(match self.ty(v)? {
            Some(t) if !narrow(&t) && !self.is_struct(&t) => Some(user),
            _ => None,
        })
    }

    /// Puts a store of `p`'s value where its code ended (keeping it on the
    /// stack with `keep`), moving the recorded positions after it.
    pub(super) fn insert_store(&mut self, p: &Pending, keep: bool) {
        let before = self.asm.position();
        match p.holder {
            Holder::Arg(a) => self.asm.insert_store(p.end, a, true, keep),
            Holder::Local(l) => self.asm.insert_store(p.end, l, false, keep),
        }
        let moved = self.asm.position() - before;
        for q in self.pending.iter_mut().chain(self.inlined.iter_mut()) {
            if q.end > p.end || q.end == p.end && q.seq > p.seq {
                q.end += moved;
            }
        }
    }

    /// Stores every value still waiting on the stack where its code
    /// ended, and forgets the ones taken.
    pub(super) fn spill(&mut self) {
        let all: Vec<usize> = (0..self.pending.len()).collect();
        self.spill_some(&all);
        self.pending.clear();
    }

    /// Stores the untaken values at `indices` of the waiting ones, which
    /// leave the stack.
    pub(super) fn spill_some(&mut self, indices: &[usize]) {
        let mut chosen: Vec<Pending> = Vec::new();
        let mut keep = Vec::new();
        for (i, p) in std::mem::take(&mut self.pending).into_iter().enumerate() {
            if indices.contains(&i) && !p.taken {
                chosen.push(p);
            } else {
                keep.push(p);
            }
        }
        self.pending = keep;
        // Latest first: a store only moves what comes after it.
        chosen.sort_by_key(|p| std::cmp::Reverse((p.end, p.seq)));
        for p in &chosen {
            self.insert_store(p, false);
        }
    }

    /// Keeps a copy of `v`, which an op already took from the stack, in its
    /// variable from where it was computed: something reads it again.
    pub(super) fn keep_copy(&mut self, v: VarnodeId) -> R<bool> {
        let Some(i) = self.inlined.iter().position(|p| p.v == v) else {
            return Ok(false);
        };
        let p = self.inlined.remove(i);
        self.insert_store(&p, true);
        // Its variable holds it from now on.
        self.taken.remove(&v);
        Ok(true)
    }

    /// Takes `v` from the stack for the op being emitted, as its next
    /// operand: the op must not have emitted code yet, and must take its
    /// operands in the order they were pushed. Values waiting between its
    /// operands are not its operands and are stored; ones under its first
    /// operand stay for their own ops. Otherwise `v` is stored, and is read
    /// from its variable. Whether it took it.
    pub(super) fn take(&mut self, v: VarnodeId) -> bool {
        let Some(i) = self.pending.iter().position(|p| p.v == v) else {
            return false;
        };
        let ready = self.current == Some(self.pending[i].user)
            && self.asm.position() == self.op_start
            && self.pending[i + 1..].iter().all(|p| !p.taken);
        if !ready {
            self.spill_some(&[i]);
            return false;
        }
        if let Some(first) = self.pending.iter().position(|p| p.taken) {
            let between: Vec<usize> = (first + 1..i).collect();
            self.spill_some(&between);
        }
        let i = self
            .pending
            .iter()
            .position(|p| p.v == v)
            .expect("still waiting");
        self.pending[i].taken = true;
        self.taken.insert(v);
        let p = &self.pending[i];
        self.inlined.push(Pending {
            v: p.v,
            def: p.def,
            user: p.user,
            seq: p.seq,
            end: p.end,
            holder: p.holder,
            taken: true,
        });
        true
    }

    /// After op `o` is emitted: what it was to take and did not, what sat
    /// above its operands, and what waits under code it emitted, is
    /// stored.
    pub(super) fn settle(&mut self, o: OpId, start: usize) {
        // Code that only computes a value left waiting itself (the next
        // operand of the same expression) leaves the older ones in place.
        let pushed = self
            .pending
            .last()
            .is_some_and(|p| p.def == o && !p.taken && p.end == self.asm.position());
        let emitted = self.asm.position() != start && !pushed;
        let top_taken = self.pending.iter().rposition(|p| p.taken);
        let stale: Vec<usize> = self
            .pending
            .iter()
            .enumerate()
            .filter(|&(i, p)| {
                !p.taken
                    && p.def != o
                    && (p.user == o
                        || top_taken.is_some_and(|t| i > t)
                        // A statement leaves nothing waiting under it.
                        || (p.end <= start && emitted))
            })
            .map(|(i, _)| i)
            .collect();
        self.spill_some(&stale);
        self.pending.retain(|p| !p.taken);
    }

    pub(super) fn has_edge_stack_stores(&self, src: i32) -> bool {
        self.edge_stack_stores.keys().any(|&(s, _)| s == src)
    }

    /// If `v` traces solely through `Copy`, `Cast`, `Indirect`, and `Multiequal`
    /// to stack varnodes all at one offset with the same byte size, returns that
    /// stack offset.
    pub(super) fn same_stack_origin(&self, v: VarnodeId) -> Option<u64> {
        let size = self.f.vn(v).get_size();
        let mut work = vec![v];
        let mut seen = HashSet::default();
        let mut origin: Option<u64> = None;
        while let Some(cur) = work.pop() {
            if !seen.insert(cur) {
                continue;
            }
            if self.space(cur) == "stack" && self.f.vn(cur).get_size() == size {
                let off = self.f.vn(cur).get_offset();
                match origin {
                    None => origin = Some(off),
                    Some(prev) if prev == off => {}
                    Some(_) => return None,
                }
                continue;
            }
            let d = self.def(cur)?;
            match d.code() {
                OpCode::Copy | OpCode::Cast => work.push(d.get_in(0)),
                OpCode::Indirect => work.push(d.get_in(0)),
                OpCode::Multiequal => {
                    for i in 0..d.num_input() {
                        work.push(d.get_in(i));
                    }
                }
                OpCode::Piece => {
                    let hi = d.get_in(0);
                    let lo = d.get_in(1);
                    let lo_sz = self.f.vn(lo).get_size() as u64;
                    let lo_off = self.same_stack_origin(lo)?;
                    let hi_off = self.same_stack_origin(hi)?;
                    if hi_off != lo_off.wrapping_add(lo_sz) {
                        return None;
                    }
                    match origin {
                        None => origin = Some(lo_off),
                        Some(prev) if prev == lo_off => {}
                        Some(_) => return None,
                    }
                }
                _ => return None,
            }
        }
        origin
    }

    /// Detects folded stack stores carried on `Multiequal` inputs: when Ghidra
    /// propagates a register/constant write to `stack[off]` directly into a
    /// downstream `Multiequal` arm instead of keeping a `Copy` in the
    /// predecessor block (e.g. a struct parameter spilled before a skipped
    /// metadata-init branch).
    pub(super) fn plan_edge_stack_stores(
        &mut self,
        order: &[i32],
        by_block: &std::collections::BTreeMap<i32, Vec<OpId>>,
        by_index: &HashMap<i32, BlockId>,
        successors: &HashMap<i32, Vec<i32>>,
    ) -> R<()> {
        let empty_ops: Vec<OpId> = Vec::new();
        let emitted: HashSet<i32> = order.iter().copied().collect();
        let mut active_blocks: HashSet<BlockId> = HashSet::default();
        for &b in order {
            if let Some(&bid) = by_index.get(&b) {
                active_blocks.insert(bid);
            }
        }

        let is_piece_stack_class = |this: &Self, v: VarnodeId| -> bool {
            this.key(v).is_some_and(|h| {
                this.members.get(&h).is_some_and(|ms| {
                    ms.iter().any(|&m| {
                        this.space(m) == "stack"
                            && this.def(m).is_some_and(|d| d.code() == OpCode::Piece)
                    })
                })
            })
        };

        let has_live_scalar_read = |this: &Self, out: VarnodeId| -> bool {
            let mut work = vec![out];
            let mut seen = HashSet::default();
            while let Some(v) = work.pop() {
                if !seen.insert(v) {
                    continue;
                }
                for &u in this.f.vn(v).descend() {
                    if this.dropped.contains(&u) {
                        continue;
                    }
                    let uop = this.op(u);
                    if uop.get_parent().is_none_or(|p| !active_blocks.contains(&p)) {
                        continue;
                    }
                    match uop.code() {
                        OpCode::Indirect if !this.folded_stack_store(uop) => {
                            if let Some(o) = uop.get_out() {
                                work.push(o);
                            }
                        }
                        OpCode::Multiequal => {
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

        for &dst in order {
            let Some(&dst_bid) = by_index.get(&dst) else {
                continue;
            };
            let fb = self.f.block(dst_bid);
            let ops = by_block.get(&dst).unwrap_or(&empty_ops).clone();
            for o in ops {
                if self.dropped.contains(&o) {
                    continue;
                }
                let op = self.op(o);
                if op.code() != OpCode::Multiequal {
                    continue;
                }
                let Some(out) = op.get_out() else { continue };
                if self.coalesced_dead.contains(&out) {
                    continue;
                }
                if self.space(out) != "stack" {
                    if !self.is_needed(out)
                        || self.sem(out)? != Sem::Value
                        || self.struct_variable(out)?.is_some()
                    {
                        continue;
                    }
                    let n_in = op.num_input().min(fb.size_in());
                    for k in 0..n_in {
                        let src = self.block_index(fb.get_in(k));
                        if !emitted.contains(&src)
                            || !successors.get(&src).is_some_and(|s| s.contains(&dst))
                        {
                            continue;
                        }
                        let val = op.get_in(k);
                        if !self.f.vn(val).is_constant()
                            && self.space(val) == "stack"
                            && self.struct_slot_for_vn(val).is_some()
                            && self.sem(val)? == Sem::Packed
                            && !self.is_zero(val)
                            && self.whole_stack_struct(val).is_none()
                            && self.is_visible_scalar_packed(val)?
                        {
                            self.edge_stack_stores
                                .entry((src, dst))
                                .or_default()
                                .push((out, val));
                        }
                    }
                    continue;
                }
                if self.eh.as_ref().is_some_and(|eh| {
                    self.key(out)
                        .is_some_and(|h| eh.active_ex_highs.contains(&h))
                }) {
                    continue;
                }
                let out_slot = self.f.vn(out).get_offset();
                let is_struct = self.struct_slot_for_vn(out).is_some();
                if !is_struct {
                    if self.is_contested_stack_offset(out_slot)
                        && !self.contested_spills.contains(&out)
                    {
                        continue;
                    }
                    if is_piece_stack_class(self, out)
                        && self
                            .stack_types
                            .get(&out_slot)
                            .is_some_and(|t| self.size_of(t) < i64::from(self.f.vn(out).get_size()))
                    {
                        continue;
                    }
                    if !self.stack_types.contains_key(&out_slot) && !has_live_scalar_read(self, out)
                    {
                        continue;
                    }
                }
                let n_in = op.num_input().min(fb.size_in());
                for k in 0..n_in {
                    let src = self.block_index(fb.get_in(k));
                    if !emitted.contains(&src)
                        || !successors.get(&src).is_some_and(|s| s.contains(&dst))
                    {
                        continue;
                    }
                    let val = op.get_in(k);
                    if self
                        .coalesced_edge_stack_stores
                        .contains(&(src, dst, out, val))
                    {
                        continue;
                    }
                    if (self.space(val) == "stack" && self.f.vn(val).get_offset() == out_slot)
                        || self.same_stack_origin(val) == Some(out_slot)
                    {
                        continue;
                    }
                    if self.f.vn(val).is_input()
                        && self.space(val) != "stack"
                        && self.input_arg(val).ok().flatten().is_none()
                    {
                        continue;
                    }
                    if !self.f.vn(val).is_constant() {
                        let sem_ok = match self.sem(val) {
                            Ok(
                                Sem::Value
                                | Sem::Packed
                                | Sem::Usage(Usage::String(_))
                                | Sem::Uninit(_),
                            ) => true,
                            Ok(Sem::Wide(_)) if is_struct => true,
                            _ => false,
                        };
                        if !sem_ok {
                            continue;
                        }
                        if self.sem(val).ok() == Some(Sem::Value)
                            && self.ty(val).ok().flatten() == Some(Ty::Primitive(kind::VOID))
                        {
                            continue;
                        }
                    }
                    let list = self.edge_stack_stores.entry((src, dst)).or_default();
                    if !list.contains(&(out, val)) {
                        list.push((out, val));
                    }
                }
            }
        }
        for stores in self.edge_stack_stores.values_mut() {
            stores.sort_by_key(|&(out, val)| (self.f.vn(out).get_offset(), out.0, val.0));
        }
        Ok(())
    }

    /// Emits any folded `Multiequal` stack stores scheduled on `(src, dst)`.
    pub(super) fn emit_edge_stack_stores(&mut self, src: i32, dst: i32) -> R<()> {
        let Some(entries) = self.edge_stack_stores.get(&(src, dst)).cloned() else {
            return Ok(());
        };
        let mut emitted_slots: HashSet<u64> = HashSet::default();
        for &(out, val) in &entries {
            if let Some((start, ty)) = self.struct_slot_for_vn(out) {
                if !emitted_slots.insert(start) {
                    continue;
                }
                let group: Vec<(VarnodeId, VarnodeId)> = entries
                    .iter()
                    .copied()
                    .filter(|&(o, _)| self.struct_slot_for_vn(o).is_some_and(|(s, _)| s == start))
                    .collect();
                let struct_size = self.size_of(&ty);
                // If `src` already wrote a single whole-struct `Copy`/`Cast`
                // directly into this slot's local (same SSA class and width),
                // do not emit a duplicate store on the edge.
                if group.len() == 1 {
                    let (go, gv) = group[0];
                    if self.key(gv) == self.key(go)
                        && self.f.vn(gv).get_size() == self.f.vn(go).get_size()
                        && self.f.vn(go).get_offset() == start
                        && i64::from(self.f.vn(go).get_size()) == struct_size
                        && self.def(gv).is_some_and(|d| {
                            matches!(d.code(), OpCode::Copy | OpCode::Cast)
                                && self.sem(gv).ok() == Some(Sem::Value)
                        })
                        && self.holder_of(gv).ok()
                            == Some(Holder::Local(self.struct_slot_local(start, &ty)))
                    {
                        continue;
                    }
                }
                // Check whether all slices on this edge come from the same
                // whole struct value (e.g. an AAPCS64 register-pair struct
                // parameter spilled across a metadata-init branch) or from one
                // source stack struct slot (`Bounds` copied across a branch).
                let mut whole_src: Option<VarnodeId> = None;
                let mut all_from_whole = !group.is_empty();
                let mut slot_src: Option<(u64, Ty)> = None;
                let mut all_from_slot = !group.is_empty();
                let mut covered: Vec<(i64, i64)> = Vec::new();
                for &(go, gv) in &group {
                    let gn = self.f.vn(go);
                    let rel = gn.get_offset().wrapping_sub(start) as i64;
                    let sz = i64::from(gn.get_size());
                    covered.push((rel, rel + sz));
                    if all_from_slot {
                        if let Some(orig) = self.same_stack_origin(gv)
                            && let Some((ss, sty)) = self.slot_in_map(&self.struct_slots, orig)
                            && orig.wrapping_sub(ss) as i64 == rel
                            && sty == ty
                        {
                            match &slot_src {
                                None => slot_src = Some((ss, sty)),
                                Some((prev_ss, _)) if *prev_ss == ss => {}
                                Some(_) => all_from_slot = false,
                            }
                        } else {
                            all_from_slot = false;
                        }
                    }
                    let mut cur = gv;
                    for _ in 0..8 {
                        if let Some(d) = self.def(cur)
                            && matches!(d.code(), OpCode::Copy | OpCode::Cast)
                        {
                            cur = d.get_in(0);
                        } else {
                            break;
                        }
                    }
                    let src_vn = if let Some(d) = self.def(cur)
                        && d.code() == OpCode::Subpiece
                        && self.constant(d.get_in(1)) == Some(rel as u64)
                    {
                        Some(d.get_in(0))
                    } else if rel == 0 && sz == struct_size {
                        Some(cur)
                    } else {
                        None
                    };
                    if let Some(w) = src_vn
                        && i64::from(self.f.vn(w).get_size()) == struct_size
                    {
                        match whole_src {
                            None => whole_src = Some(w),
                            Some(prev) if prev == w => {}
                            Some(_) => {
                                all_from_whole = false;
                            }
                        }
                    } else {
                        all_from_whole = false;
                    }
                }
                covered.sort_unstable();
                let mut merged: Vec<(i64, i64)> = Vec::new();
                for (s, e) in covered {
                    if let Some(last) = merged.last_mut()
                        && s <= last.1
                    {
                        last.1 = last.1.max(e);
                    } else {
                        merged.push((s, e));
                    }
                }
                let covers_all_fields = self.struct_fields(&ty).is_some_and(|(_, fields)| {
                    !fields.is_empty()
                        && fields.iter().all(|&(_, foff, ref fty)| {
                            let fend = foff + self.size_of(fty);
                            merged.iter().any(|&(s, e)| s <= foff && fend <= e)
                        })
                });
                if all_from_slot
                    && covers_all_fields
                    && let Some((src_start, src_ty)) = slot_src
                {
                    if src_start != start {
                        self.store_place(
                            &Place::Slot {
                                start,
                                ty: ty.clone(),
                            },
                            |t| {
                                t.load_struct(
                                    &Place::Slot {
                                        start: src_start,
                                        ty: src_ty.clone(),
                                    },
                                    &ty,
                                )
                            },
                        )?;
                    }
                    continue;
                }
                if all_from_whole
                    && covers_all_fields
                    && let Some(whole) = whole_src
                {
                    self.store_place(
                        &Place::Slot {
                            start,
                            ty: ty.clone(),
                        },
                        |t| t.build_struct(whole, &ty),
                    )?;
                    continue;
                }
                if group.iter().all(|&(_, gv)| self.is_zero(gv))
                    && (covers_all_fields || !self.fields_settable(&ty))
                {
                    self.zero_slot(start, &ty)?;
                    continue;
                }
                if covers_all_fields && !self.fields_settable(&ty) {
                    let probe = Place::Local {
                        local: u16::MAX,
                        ty: ty.clone(),
                    };
                    if let Some(leaves) = self.leaves(probe, &ty)
                        && !leaves.is_empty()
                    {
                        let mut parts = Vec::with_capacity(leaves.len());
                        let mut all_parts = true;
                        for (leaf_off, _, leaf_ty) in &leaves {
                            let w = self.size_of(leaf_ty);
                            let mut found_part = None;
                            for &(go, gv) in &group {
                                let gn = self.f.vn(go);
                                let rel = gn.get_offset().wrapping_sub(start) as i64;
                                let sz = i64::from(gn.get_size());
                                if rel <= *leaf_off && *leaf_off + w <= rel + sz {
                                    found_part = self.part(gv, *leaf_off - rel, w)?;
                                    if found_part.is_some() {
                                        break;
                                    }
                                }
                            }
                            match found_part {
                                Some(p) => parts.push(p),
                                None => {
                                    all_parts = false;
                                    break;
                                }
                            }
                        }
                        if all_parts {
                            let target_slot = Place::Slot {
                                start,
                                ty: ty.clone(),
                            };
                            // Check if all leaves come from one source struct
                            // (e.g. a by-value struct parameter loaded in `src`
                            // before a ClassInit branch).
                            let mut src_places: Vec<(Place, Option<OpId>)> =
                                Vec::with_capacity(parts.len());
                            let mut all_places = true;
                            for part in &parts {
                                match part {
                                    super::parts::Part::Place(p) => {
                                        src_places.push((p.clone(), None));
                                    }
                                    super::parts::Part::Wide { load, place, .. } => {
                                        if let Some(def) = self.f.vn(*load).get_def() {
                                            src_places.push((place.clone(), Some(def)));
                                        } else {
                                            all_places = false;
                                            break;
                                        }
                                    }
                                    super::parts::Part::Value(v) => {
                                        if let Some(def) = self.f.vn(*v).get_def()
                                            && self.op(def).code() == OpCode::Load
                                            && let Some(p) =
                                                self.place_of(self.op(def).get_in(1))?
                                        {
                                            src_places.push((p, Some(def)));
                                        } else {
                                            all_places = false;
                                            break;
                                        }
                                    }
                                    _ => {
                                        all_places = false;
                                        break;
                                    }
                                }
                            }
                            let mut whole_src_place = None;
                            if all_places
                                && let Some((first_p, _)) = src_places.first()
                                && let Some(whole) = self.enclosing(first_p, &ty)
                                && !self.same_place(&whole, &target_slot)
                            {
                                let same_leaves = leaves.iter().zip(&src_places).all(
                                    |((off, _, lty), (at, _))| {
                                        self.inside(whole.clone(), &ty, *off)
                                            .is_some_and(|exp| self.same_place(&exp, at))
                                            && self.place_ty(at).as_ref() == Some(lty)
                                    },
                                );
                                // Soundness: any load must live in `src` with no
                                // following call or store in `src`.
                                let loads_safe = if same_leaves {
                                    let mut safe = true;
                                    for &(_, def_opt) in &src_places {
                                        let Some(def_id) = def_opt else {
                                            continue;
                                        };
                                        let Some(parent_bid) = self.op(def_id).get_parent() else {
                                            safe = false;
                                            break;
                                        };
                                        if self.block_index(parent_bid) != src {
                                            safe = false;
                                            break;
                                        }
                                        let mut cur_op =
                                            self.f.obank.next_in_list(def_id, PcodeOp::BASIC_LIST);
                                        while let Some(mo) = cur_op {
                                            cur_op =
                                                self.f.obank.next_in_list(mo, PcodeOp::BASIC_LIST);
                                            if self.dropped.contains(&mo) {
                                                continue;
                                            }
                                            let mop = self.op(mo);
                                            if matches!(
                                                mop.code(),
                                                OpCode::Store
                                                    | OpCode::Call
                                                    | OpCode::Callind
                                                    | OpCode::Callother
                                            ) {
                                                safe = false;
                                                break;
                                            }
                                        }
                                        if !safe {
                                            break;
                                        }
                                    }
                                    safe
                                } else {
                                    false
                                };
                                if loads_safe {
                                    whole_src_place = Some(whole);
                                }
                            }
                            if let Some(whole) = whole_src_place {
                                self.store_place(&target_slot, |t| t.load_struct(&whole, &ty))?;
                                continue;
                            }
                            if self.has_accessible_ctor(&ty)
                                || self.fields_settable_via_setters(&ty)
                            {
                                let l = self.fill(&ty, &parts)?;
                                self.store_place(&target_slot, |t| {
                                    t.asm.ldloc(l);
                                    Ok(())
                                })?;
                                continue;
                            }
                        }
                    }
                }
                for (go, gv) in group {
                    let gn = self.f.vn(go);
                    let rel = gn.get_offset().wrapping_sub(start) as i64;
                    if rel == 0
                        && i64::from(gn.get_size()) == struct_size
                        && !self.fields_settable(&ty)
                    {
                        if self.is_zero(gv) {
                            self.zero_slot(start, &ty)?;
                        } else {
                            self.store_place(
                                &Place::Slot {
                                    start,
                                    ty: ty.clone(),
                                },
                                |t| t.build_struct(gv, &ty),
                            )?;
                        }
                    } else {
                        let a = Addr {
                            base: Base::Stack(start),
                            offset: rel,
                            index: None,
                        };
                        self.store_fields(&a, gv)?;
                    }
                }
                continue;
            }
            // Non-stack scalar merge receiving a field from a stack struct slot.
            if self.space(out) != "stack" {
                let want = self.ty(out)?;
                match self.holder_of(out)? {
                    Holder::Local(local) => {
                        let load_want = self.local_types.get(&local).cloned().or(want);
                        self.load(val, load_want.as_ref())?;
                        self.asm.stloc(local);
                    }
                    Holder::Arg(a) => {
                        let load_want = Some(self.sig.params[usize::from(a)].ty.ty.clone());
                        self.load(val, load_want.as_ref())?;
                        self.asm.starg(a);
                    }
                }
                continue;
            }
            // Scalar stack slot.
            let slot = self.f.vn(out).get_offset();
            match self.sem(val)? {
                Sem::Usage(Usage::String(index)) => {
                    let text = self
                        .rt
                        .metadata
                        .string_literal(index)
                        .ok_or("string literal")?
                        .to_string();
                    let token = self.e.user_string(&text);
                    let local = self.merge_local(out, Some(&Ty::Primitive(kind::STRING)))?;
                    self.asm.ldstr(token);
                    self.asm.stloc(local);
                }
                Sem::Uninit(_) => {
                    let holder = self.uninit_origin(val)?;
                    if self.constructed.contains(&holder) && !self.written_uninits.contains(&val) {
                        let want = self.stack_types.get(&slot).cloned().or(self.ty(holder)?);
                        let local = self.merge_local(out, want.as_ref())?;
                        let load_want = self.local_types.get(&local).cloned().or(want);
                        if self.holder_of(holder).ok() != Some(Holder::Local(local)) {
                            self.load(holder, load_want.as_ref())?;
                            self.asm.stloc(local);
                        }
                    }
                }
                Sem::Value | Sem::Packed => {
                    let want = self.stack_types.get(&slot).cloned().or(self.ty(val)?);
                    let local = self.merge_local(out, want.as_ref())?;
                    let load_want = self.local_types.get(&local).cloned().or(want);
                    if let Some(ref st) = load_want
                        && self.is_struct(st)
                    {
                        if self.is_zero(val) {
                            self.asm.ldloca(local);
                            let token = self.e.type_def_or_ref(st);
                            self.asm.initobj(token);
                        } else if self.holder_of(val).ok() != Some(Holder::Local(local)) {
                            self.build_struct(val, st)?;
                            self.asm.stloc(local);
                        }
                    } else if self.f.vn(val).is_constant()
                        || self.holder_of(val).ok() != Some(Holder::Local(local))
                    {
                        self.load(val, load_want.as_ref())?;
                        self.asm.stloc(local);
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }
}
