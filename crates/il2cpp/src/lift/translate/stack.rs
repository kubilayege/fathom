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
        // A single-field struct (like `TimeSpan`) and its field may share one
        // high variable across branches: prefer the struct type so loads of
        // the struct's field promote to whole-struct loads.
        if !self.is_struct(&ty)
            && let Some(ms) = self.members.get(&h).cloned()
        {
            let size = i64::from(self.f.vn(v).get_size());
            for m in ms {
                if m != v
                    && let Some(st) = self.ty(m)?
                    && self.is_struct(&st)
                    && self.size_of(&st) == size
                {
                    ty = st;
                    break;
                }
            }
        }
        // When a high variable holds references of different classes or
        // interfaces across branches, declare the local with their common
        // supertype so every branch stores cleanly and readers downcast.
        if is_ref(&ty)
            && let Some(ms) = self.members.get(&h).cloned()
        {
            for m in ms {
                if let Some(mt) = self.ty(m)?
                    && is_ref(&mt)
                    && mt != ty
                {
                    ty = self.common_ref_type(&ty, &mt);
                }
            }
        }
        let sig = self.sig_of(&ty);
        self.locals.push(sig);
        let l = (self.locals.len() - 1) as u16;
        self.local_of.insert(h, l);
        self.local_types.insert(l, ty);
        Ok(Holder::Local(l))
    }

    /// Pushes the value of `v`, as type `want` when known.
    pub(super) fn load(&mut self, v: VarnodeId, want: Option<&Ty>) -> R<()> {
        let v = self.resolve_alias(v);
        if !self.f.vn(v).is_input()
            && let Some(a) = self.byref_arg(v)?
        {
            self.asm.ldarg(a);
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
                // Zero of a type parameter: default(T). `initobj` works for
                // both reference and value types, whereas `ldnull; unbox.any T`
                // throws NullReferenceException when T is a value type.
                Some(t @ (Ty::Var(_) | Ty::MVar(_))) => {
                    if value != 0 {
                        fail!("a non-null constant of a type parameter");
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
            let rel = n.get_offset().wrapping_sub(start) as i64;
            let size = i64::from(n.get_size());
            if let Some(p) = self.leaf(
                Place::Slot {
                    start,
                    ty: ty.clone(),
                },
                &ty,
                rel,
                size,
            ) {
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
                fail!("a struct's bytes used as one value");
            }
            // A struct of one field used as that field.
            Sem::Value
                if want.is_none_or(|w| !self.is_struct(w) && !has_generic(w))
                    && self.struct_value(v)?.is_some() =>
            {
                let size = i64::from(n.get_size());
                let part = self.part(v, 0, size)?.ok_or("a struct used as a number")?;
                return self.emit_part(&part, want);
            }
            // A struct's only field read where the struct is wanted (a
            // struct of one field kept as that field): the struct.
            Sem::Value
                if let Some(w) = want
                    && self.is_struct(w)
                    && self.size_of(w) == i64::from(n.get_size())
                    && self
                        .ty(v)?
                        .is_some_and(|t| !self.is_struct(&t) && !is_ref(&t))
                    && self.struct_variable(v)?.as_ref() != Some(w) =>
            {
                return self.build_struct(v, w);
            }
            // A variable or parameter that keeps a struct read as a number: if
            // it is a single-field struct of the same size (e.g. `TimeSpan`),
            // read its field (or getter); otherwise C# has no such conversion.
            Sem::Value
                if want.is_some_and(|w| !self.is_struct(w) && !has_generic(w))
                    && match self.holder_of(v)? {
                        Holder::Local(l) => {
                            self.local_types.get(&l).is_some_and(|t| self.is_struct(t))
                        }
                        Holder::Arg(a) => {
                            let p = &self.sig.params[usize::from(a)].ty;
                            !p.by_ref && self.is_struct(&p.ty)
                        }
                    } =>
            {
                let place_and_ty = match self.holder_of(v)? {
                    Holder::Local(l) => self.local_types.get(&l).cloned().map(|st| {
                        (
                            Place::Local {
                                local: l,
                                ty: st.clone(),
                            },
                            st,
                        )
                    }),
                    Holder::Arg(a) => {
                        let st = self.sig.params[usize::from(a)].ty.ty.clone();
                        Some((
                            Place::Pointee {
                                arg: a,
                                ty: st.clone(),
                            },
                            st,
                        ))
                    }
                };
                if let Some((outer, st)) = place_and_ty
                    && self.size_of(&st) == i64::from(n.get_size())
                    && let Some(p) = self.leaf(outer, &st, 0, i64::from(n.get_size()))
                {
                    return self.emit_part(&p, want);
                }
                fail!("a struct variable read as a number")
            }
            Sem::Value => {}
            // A new object, once its constructor ran: in the variable the
            // constructor call stored it in.
            Sem::Uninit(_) => {
                let holder = self.uninit_holder(v)?;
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
            // The address of a struct, as the type a `ref` wants.
            s @ (Sem::Addr(_) | Sem::Statics(_))
                if let Some(Ty::Ptr(inner)) = want
                    && self.is_struct(inner) =>
            {
                let a = match s {
                    Sem::Addr(a) => a,
                    Sem::Statics(t) => Addr {
                        base: Base::Statics(t),
                        offset: 0,
                        index: None,
                    },
                    _ => unreachable!(),
                };
                let place = self
                    .place_at_any(a)?
                    .and_then(|p| self.place_of_type(p, inner))
                    .ok_or("the address of a struct of another type")?;
                return self.place_address(&place);
            }
            // The address of a field or element: a managed pointer.
            Sem::Addr(_) | Sem::Statics(_) => {
                return match self.place_of(v)? {
                    Some(Place::Stack(slot)) => {
                        let local = self.stack_local(slot, want)?;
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
                        self.load_addr_vn(object, Some(&owner_ty))?;
                        let token = self.field_token(owner, field, &owner_ty)?;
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
            Sem::Usage(Usage::String(index)) => {
                let text = self
                    .rt
                    .metadata
                    .string_literal(index)
                    .ok_or("string literal")?
                    .to_string();
                let token = self.e.builder.user_string(&text);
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
        match self.slot_of(v)? {
            Holder::Arg(a) => {
                self.asm.ldarg(a);
                let p = self.sig.params[usize::from(a)].ty.ty.clone();
                self.downcast_from(&p, want)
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
                    self.downcast_from(&lt, want)
                } else {
                    self.downcast(v, want)
                }
            }
        }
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
        if self.ty(v)? == Some(Ty::Primitive(kind::VOID)) {
            fail!("the result of a call that returns nothing used as a value");
        }
        if let (Some(d), Some(t)) = (declared, self.ty(v)?) {
            if is_ref(&d) && is_ref(&t) && !self.assignable_ref(&t, &d) {
                fail!("one variable for references of unrelated classes");
            }
            // Nor a reference and a number.
            let number = |t: &Ty| {
                matches!(t, Ty::Primitive(k) if (kind::BOOLEAN..=kind::R8).contains(k)
                    || matches!(*k, kind::I | kind::U))
            };
            if (is_ref(&d) && number(&t)) || (number(&d) && is_ref(&t)) {
                fail!("one variable for a reference and a number");
            }
            if (is_ref(&d) && self.is_struct(&t)) || (self.is_struct(&d) && is_ref(&t)) {
                fail!("one variable for a reference and a struct");
            }
            if (number(&d) && self.is_struct(&t)) || (self.is_struct(&d) && number(&t)) {
                fail!("one variable for a struct and a number");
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
        match self.checked_holder(v)? {
            Holder::Arg(a) => self.asm.starg(a),
            Holder::Local(l) => self.asm.stloc(l),
        }
        Ok(())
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
        let object = self.uninit_holder(receiver)?;
        self.store(object)?;
        self.constructed.insert(object);
        self.written_uninits.insert(object);
        let mut current = receiver;
        let mut seen_keys = HashSet::new();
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
}
