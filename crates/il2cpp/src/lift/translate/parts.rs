//! Structs in registers: the bytes of a value that holds several fields at
//! once (a struct passed or returned in registers, a load or store of
//! adjacent fields, a struct kept on the stack), taken apart into the
//! fields C# reads and writes.
//!
//! A value made of fields is *packed* ([`Sem::Packed`]): it has no C#
//! form, and only the ranges of its bytes that are one field each are
//! read, by following the shifts, masks, ors and pieces the code built it
//! with back to fields, scalars and constants ([`Part`]).

use super::*;

/// What some bytes of a value are.
#[derive(Clone, Debug, PartialEq)]
pub(super) enum Part {
    /// A whole scalar varnode.
    Value(VarnodeId),
    /// A scalar field in memory or in a struct variable.
    Place(Place),
    /// A field of a load of several, which the load copied out.
    Wide {
        load: VarnodeId,
        offset: i64,
        place: Place,
    },
    /// Constant bytes, of this size.
    Const(u64, i64),
}

/// Where a struct value comes from.
pub(super) enum StructOf {
    /// The varnode is the struct.
    Whole,
    /// A struct kept here.
    At(Place),
    /// Bytes put together, by field.
    Fields(Vec<Part>),
}

/// A multi-op write to a non-settable struct coalesced into one whole-struct
/// assignment (`default`, copy, or constructor fill).
#[derive(Clone, Debug)]
pub(super) struct CoalescedWrite {
    pub(super) place: Place,
    pub(super) ty: Ty,
    pub(super) kind: CoalescedKind,
}

#[derive(Clone, Debug)]
pub(super) enum CoalescedKind {
    Default,
    Copy(Place),
    Fields(Vec<Part>),
}

impl Translator<'_, '_, '_, '_> {
    /// Whether `v` carries a struct's bytes: packed, a load of several
    /// fields, or a whole struct value.
    pub(super) fn structy(&mut self, v: VarnodeId) -> R<bool> {
        if self.f.vn(v).is_constant() {
            return Ok(false);
        }
        Ok(match self.sem(v)? {
            // Packed bytes that are one field are that field's value.
            Sem::Packed => {
                let size = i64::from(self.f.vn(v).get_size());
                self.part(v, 0, size)?.is_none()
            }
            Sem::Wide(_) => true,
            // A struct of one field is that field; an empty struct has no
            // scalar bytes of its own (packing it with other fields is Packed).
            Sem::Value => {
                if self.ty(v)?.is_some_and(|t| self.is_empty_struct(&t)) {
                    true
                } else {
                    let size = i64::from(self.f.vn(v).get_size());
                    self.struct_value(v)?.is_some() && self.part(v, 0, size)?.is_none()
                }
            }
            _ => false,
        })
    }

    /// The struct type of a varnode holding a whole struct as a value: a
    /// parameter or a call's result passed in registers.
    pub(super) fn struct_value(&mut self, v: VarnodeId) -> R<Option<Ty>> {
        let n = self.f.vn(v);
        if n.is_constant() {
            return Ok(None);
        }
        let ty = if self.is_reg_input(v)
            || matches!(self.stack_param_of(v)?, Some(StackParam::Whole(_)))
        {
            match self.input_arg(v)? {
                Some(a) if !self.sig.params[usize::from(a)].ty.by_ref => {
                    Some(self.sig.params[usize::from(a)].ty.ty.clone())
                }
                _ => None,
            }
        } else {
            match self.def(v) {
                Some(d) if matches!(d.code(), OpCode::Call | OpCode::Callind) => self.ty(v)?,
                // A copy of one.
                Some(d)
                    if matches!(d.code(), OpCode::Copy | OpCode::Cast)
                        && self.f.vn(d.get_in(0)).get_size() == n.get_size()
                        && self.sem(v)? == Sem::Value =>
                {
                    self.struct_value(d.get_in(0))?
                }
                _ => None,
            }
        };
        Ok(ty.filter(|t| self.is_struct(t)))
    }

    /// The struct kept in the stack slot that covers `offset`: (its
    /// start, its type).
    pub(super) fn struct_slot_at(&self, offset: u64) -> Option<(u64, Ty)> {
        let (&start, ty) = self.struct_slots.range(..=offset).next_back()?;
        let size = self.size_of(ty) as u64;
        (offset.wrapping_sub(start) < size).then(|| (start, ty.clone()))
    }

    /// The local that a struct kept on the stack at `start` lives in.
    pub(super) fn struct_slot_local(&mut self, start: u64, ty: &Ty) -> u16 {
        let key = u32::MAX - (start as u32 & 0xffff);
        if let Some(&l) = self.local_of.get(&key) {
            return l;
        }
        let sig = self.sig_of(ty);
        self.locals.push(sig);
        let l = (self.locals.len() - 1) as u16;
        self.local_of.insert(key, l);
        self.local_types.insert(l, ty.clone());
        l
    }

    /// The scalar field `size` bytes long, `offset` bytes into a struct of
    /// type `ty` kept at `outer`.
    pub(super) fn leaf(&self, outer: Place, ty: &Ty, offset: i64, size: i64) -> Option<Part> {
        let p = self.inside(outer, ty, offset)?;
        let t = self.place_ty(&p)?;
        (self.size_of(&t) == size).then_some(Part::Place(p))
    }

    /// What bytes `offset..offset + size` of `v` are.
    pub(super) fn part(&mut self, v: VarnodeId, offset: i64, size: i64) -> R<Option<Part>> {
        let n = self.f.vn(v);
        let width = i64::from(n.get_size());
        if offset < 0 || size <= 0 || offset + size > width {
            return Ok(None);
        }
        if n.is_constant() {
            let value = n.get_offset();
            let bits = if offset >= 8 {
                0
            } else {
                value >> (8 * offset)
            };
            let mask = if size >= 8 {
                u64::MAX
            } else {
                (1u64 << (8 * size)) - 1
            };
            return Ok(Some(Part::Const(bits & mask, size)));
        }
        if self.is_zero(v) {
            return Ok(Some(Part::Const(0, size)));
        }
        if let Some(StackParam::Part { arg, rel }) = self.stack_param_of(v)? {
            let ty = self.sig.params[usize::from(arg)].ty.ty.clone();
            return Ok(self.leaf(
                Place::Pointee {
                    arg,
                    ty: ty.clone(),
                },
                &ty,
                rel as i64 + offset,
                size,
            ));
        }
        if self.space(v) == "stack"
            && let Some((start, ty)) = self.struct_slot_at(n.get_offset())
        {
            let rel = (n.get_offset().wrapping_sub(start)) as i64 + offset;
            return Ok(self.leaf(
                Place::Slot {
                    start,
                    ty: ty.clone(),
                },
                &ty,
                rel,
                size,
            ));
        }
        match self.sem(v)? {
            Sem::Wide(a) => {
                if let Some(&(local, ref st)) = self.wide_structs.get(&v) {
                    let st = st.clone();
                    return Ok(self.leaf(
                        Place::Local {
                            local,
                            ty: st.clone(),
                        },
                        &st,
                        offset,
                        size,
                    ));
                }
                let at = Addr {
                    offset: a.offset + offset,
                    ..a
                };
                return Ok(match self.place_at(at)? {
                    Some(p) if self.place_ty(&p).is_some_and(|t| self.size_of(&t) == size) => {
                        Some(Part::Wide {
                            load: v,
                            offset,
                            place: p,
                        })
                    }
                    _ => None,
                });
            }
            Sem::Value => {
                if let Some(t) = self.struct_value(v)? {
                    return Ok(self.leaf(Place::Value { v, ty: t.clone() }, &t, offset, size));
                }
                if self.ty(v)?.is_some_and(|t| self.is_empty_struct(&t)) {
                    return Ok(None);
                }
                if let Some(op) = self.def(v)
                    && op.code() == OpCode::Copy
                    && self.f.vn(op.get_in(0)).is_constant()
                {
                    return self.part(op.get_in(0), offset, size);
                }
                if offset == 0 && size == width {
                    return Ok(Some(Part::Value(v)));
                }
            }
            Sem::Packed => {}
            // A string literal, an address: whole, as it loads.
            _ => {
                return Ok((offset == 0 && size == width).then_some(Part::Value(v)));
            }
        }
        let Some(op) = self.def(v) else {
            return Ok(None);
        };
        self.part_of_op(op, offset, size)
    }

    /// What bytes `offset..offset + size` of what `op` computes are.
    fn part_of_op(&mut self, op: &PcodeOp, offset: i64, size: i64) -> R<Option<Part>> {
        let Some(out) = op.get_out() else {
            return Ok(None);
        };
        if offset < 0 || offset + size > i64::from(self.f.vn(out).get_size()) {
            return Ok(None);
        }
        let a = op.get_in(0);
        let shift = |t: &Self| -> Option<i64> {
            let c = t.constant(op.get_in(1))? as i64;
            (c % 8 == 0).then_some(c / 8)
        };
        let in_width = i64::from(self.f.vn(a).get_size());
        Ok(match op.code() {
            OpCode::Copy | OpCode::Cast => self.part(a, offset, size)?,
            OpCode::Indirect if !self.f.vn(a).is_constant() => self.part(a, offset, size)?,
            OpCode::Subpiece => match self.constant(op.get_in(1)) {
                Some(c) => self.part(a, offset + c as i64, size)?,
                None => None,
            },
            // (high, low)
            OpCode::Piece => {
                let low = op.get_in(1);
                let low_width = i64::from(self.f.vn(low).get_size());
                if offset + size <= low_width {
                    self.part(low, offset, size)?
                } else if offset >= low_width {
                    self.part(a, offset - low_width, size)?
                } else {
                    None
                }
            }
            OpCode::IntZext => {
                if offset + size <= in_width {
                    self.part(a, offset, size)?
                } else if offset >= in_width {
                    Some(Part::Const(0, size))
                } else {
                    None
                }
            }
            OpCode::IntRight => match shift(self) {
                Some(k) if offset + k + size <= in_width => self.part(a, offset + k, size)?,
                Some(k) if offset + k >= in_width => Some(Part::Const(0, size)),
                _ => None,
            },
            OpCode::IntLeft => match shift(self) {
                Some(k) if offset >= k => self.part(a, offset - k, size)?,
                Some(k) if offset + size <= k => Some(Part::Const(0, size)),
                _ => None,
            },
            // Pieces put together where the other side is zero.
            OpCode::IntOr | OpCode::IntXor | OpCode::IntAdd => {
                let x = self.part(a, offset, size)?;
                let y = self.part(op.get_in(1), offset, size)?;
                match (x, y) {
                    (Some(Part::Const(0, _)), y) => y,
                    (x, Some(Part::Const(0, _))) => x,
                    _ => None,
                }
            }
            // (op, value, lane size): every lane the value.
            OpCode::Callother
                if matches!(self.userop(op).as_str(), "NEON_fmov" | "NEON_dup")
                    && op.num_input() == 3 =>
            {
                match self.constant(op.get_in(2)) {
                    Some(lane) if lane as i64 == size && offset % size == 0 => {
                        self.part(op.get_in(1), 0, size)?
                    }
                    _ => None,
                }
            }
            OpCode::IntAnd => match self.constant(op.get_in(1)) {
                Some(mask) => {
                    let bytes = if offset >= 8 { 0 } else { mask >> (8 * offset) };
                    let want = if size >= 8 {
                        u64::MAX
                    } else {
                        (1u64 << (8 * size)) - 1
                    };
                    if bytes & want == want {
                        self.part(a, offset, size)?
                    } else if bytes & want == 0 {
                        Some(Part::Const(0, size))
                    } else {
                        None
                    }
                }
                None => None,
            },
            _ => None,
        })
    }

    /// The type of a part, when it has one.
    pub(super) fn part_ty(&mut self, part: &Part) -> R<Option<Ty>> {
        Ok(match part {
            Part::Value(v) => self.ty(*v)?,
            Part::Place(p) | Part::Wide { place: p, .. } => self.place_ty(p),
            Part::Const(..) => None,
        })
    }

    /// Pushes a part, as type `want` when known.
    pub(super) fn emit_part(&mut self, part: &Part, want: Option<&Ty>) -> R<()> {
        let float = |t: &Ty| matches!(t, Ty::Primitive(kind::R4 | kind::R8));
        // A value of no known type lives in an integer variable.
        let actual = match part {
            Part::Const(..) => None,
            Part::Value(v) => Some(match self.ty(*v)? {
                Some(t) => t,
                None => int_ty(self.f.vn(*v).get_size()),
            }),
            _ => self.part_ty(part)?,
        };
        if let (Some(w), Some(t)) = (want, actual)
            && float(w) != float(&t)
        {
            fail!("a float's bits read as an integer or the other way");
        }
        match part {
            Part::Value(v) => match self.snaps.get(v) {
                Some(&l) => self.asm.ldloc(l),
                None => self.load(*v, want)?,
            },
            Part::Wide {
                load,
                offset,
                place,
            } => match self.wide_temps.get(&(*load, *offset)) {
                Some(&l) => self.asm.ldloc(l),
                None => self.load_place(place)?,
            },
            Part::Place(p) => self.load_place(p)?,
            Part::Const(bits, size) => {
                let bits = *bits;
                match want {
                    Some(t) if is_ref(t) => {
                        if bits != 0 {
                            fail!("a non-null constant reference");
                        }
                        self.asm.ldnull();
                    }
                    Some(Ty::Primitive(kind::R4)) if *size == 4 => {
                        self.asm.ldc_r4(f32::from_bits(bits as u32))
                    }
                    Some(Ty::Primitive(kind::R8)) if *size == 8 => {
                        self.asm.ldc_r8(f64::from_bits(bits))
                    }
                    Some(Ty::Primitive(kind::R4 | kind::R8)) => fail!("a float of another size"),
                    _ if *size == 8 => self.asm.ldc_i8(bits as i64),
                    Some(Ty::Primitive(kind::I1)) => self.asm.ldc_i4(bits as u8 as i8 as i32),
                    Some(Ty::Primitive(kind::I2)) => self.asm.ldc_i4(bits as u16 as i16 as i32),
                    _ => self.asm.ldc_i4(bits as i32),
                }
            }
        }
        Ok(())
    }

    /// The scalar fields of a struct of type `ty` kept at `outer`, by
    /// offset.
    pub(super) fn leaves(&self, outer: Place, ty: &Ty) -> Option<Vec<(i64, Place, Ty)>> {
        let (def, fields) = self.struct_fields(ty)?;
        let mut out = Vec::new();
        for (i, start, fty) in fields {
            let here = Place::Inner {
                outer: Box::new(outer.clone()),
                owner: def,
                field: i,
                owner_ty: ty.clone(),
                ty: fty.clone(),
            };
            if self.is_struct(&fty) {
                for (o, p, t) in self.leaves(here, &fty)? {
                    out.push((start + o, p, t));
                }
            } else {
                out.push((start, here, fty));
            }
        }
        out.sort_by_key(|l| l.0);
        Some(out)
    }

    /// The outermost struct the scalar field `leaf` lies in: (where it is
    /// kept, its type, the field's offset in it).
    pub(super) fn outermost_struct(&self, leaf: &Place) -> Option<(Place, Ty, i64)> {
        let mut current = leaf;
        let mut outermost = None;
        while let Place::Inner { outer, .. } = current {
            if let Some(t) = self.place_ty(outer).filter(|t| self.is_struct(t)) {
                outermost = Some(((**outer).clone(), t));
            }
            current = outer;
        }
        let (outer, ty) = outermost?;
        let offset = self
            .leaves(outer.clone(), &ty)?
            .into_iter()
            .find(|(_, p, _)| p == leaf)?
            .0;
        Some((outer, ty, offset))
    }

    /// The struct `p` is a field of, at whatever depth has type `ty`.
    fn enclosing(&self, p: &Place, ty: &Ty) -> Option<Place> {
        let mut current = p;
        loop {
            match current {
                Place::Inner { outer, .. } => {
                    if self.place_ty(outer).as_ref() == Some(ty) {
                        return Some((**outer).clone());
                    }
                    current = outer;
                }
                _ => return None,
            }
        }
    }

    /// Pushes the struct of type `ty` whose bytes `v` holds: `v` itself
    /// when it is one, the struct its fields all come from, or a new one
    /// made of its parts.
    pub(super) fn build_struct(&mut self, v: VarnodeId, ty: &Ty) -> R<()> {
        match self.struct_of(v, ty)? {
            StructOf::Whole => self.load(v, Some(ty)),
            StructOf::At(p) => self.load_struct(&p, ty),
            StructOf::Fields(parts) => {
                let local = self.fill(ty, &parts)?;
                self.asm.ldloc(local);
                Ok(())
            }
        }
    }

    /// Where the struct of type `ty` whose bytes `v` holds comes from.
    pub(super) fn struct_of(&mut self, v: VarnodeId, ty: &Ty) -> R<StructOf> {
        if let Some(&(local, ref st)) = self.wide_structs.get(&v)
            && st == ty
        {
            return Ok(StructOf::At(Place::Local {
                local,
                ty: st.clone(),
            }));
        }
        if self.sem(v)? == Sem::Value {
            if self.struct_value(v)?.as_ref() == Some(ty) {
                return Ok(StructOf::Whole);
            }
            if self.struct_variable(v)?.as_ref() == Some(ty) {
                match self.holder_of(v)? {
                    Holder::Local(local) if self.local_types.get(&local) == Some(ty) => {
                        return Ok(StructOf::At(Place::Local {
                            local,
                            ty: ty.clone(),
                        }));
                    }
                    Holder::Arg(arg)
                        if !self.sig.params[usize::from(arg)].ty.by_ref
                            && &self.sig.params[usize::from(arg)].ty.ty == ty =>
                    {
                        return Ok(StructOf::At(Place::Pointee {
                            arg,
                            ty: ty.clone(),
                        }));
                    }
                    _ => {}
                }
            }
        }
        let probe = Place::Local {
            local: u16::MAX,
            ty: ty.clone(),
        };
        let leaves = self.leaves(probe, ty).ok_or("the fields of a struct")?;
        let mut parts = Vec::new();
        for (offset, _, leaf_ty) in &leaves {
            let part = self
                .part(v, *offset, self.size_of(leaf_ty))?
                .ok_or("a struct field not understood")?;
            parts.push(part);
        }
        // Every field from the same field of one struct: that struct.
        let first = match parts.first() {
            Some(Part::Place(p) | Part::Wide { place: p, .. }) => self.enclosing(p, ty),
            _ => None,
        };
        if let Some(whole) = first {
            let same = leaves.iter().zip(&parts).all(|((offset, _, t), part)| {
                let at = match part {
                    Part::Place(p) => p,
                    // Copied out at the load: the struct may have changed.
                    _ => return false,
                };
                self.inside(whole.clone(), ty, *offset).as_ref() == Some(at)
                    && self.place_ty(at).as_ref() == Some(t)
            });
            if same {
                return Ok(StructOf::At(whole));
            }
        }
        Ok(StructOf::Fields(parts))
    }

    /// Whether `ty` is a value type with no scalar leaf fields (e.g.
    /// `UniTaskVoid`, `ValueTuple`, or an empty event tag struct).
    pub(super) fn is_empty_struct(&self, ty: &Ty) -> bool {
        self.is_struct(ty)
            && self
                .leaves(
                    Place::Local {
                        local: u16::MAX,
                        ty: ty.clone(),
                    },
                    ty,
                )
                .is_some_and(|l| l.is_empty())
    }

    /// A new local of struct type `ty` with its fields set to `parts`.
    pub(super) fn fill(&mut self, ty: &Ty, parts: &[Part]) -> R<u16> {
        // An empty or all-zero struct is `default(T)`, even when its fields are
        // read-only or private to another assembly.
        if parts.is_empty() || parts.iter().all(|p| matches!(p, Part::Const(0, _))) {
            let local = self.temp(ty);
            self.asm.ldloca(local);
            let token = self.e.type_def_or_ref(ty);
            self.asm.initobj(token);
            return Ok(local);
        }
        let probe = Place::Local {
            local: u16::MAX,
            ty: ty.clone(),
        };
        let probe_leaves = self.leaves(probe, ty).ok_or("the fields of a struct")?;
        if !self.fields_settable(ty) {
            if let Some(local) = self.struct_ctor_call(ty, &probe_leaves, parts)? {
                return Ok(local);
            }
            let local = self.temp(ty);
            self.asm.ldloca(local);
            let token = self.e.type_def_or_ref(ty);
            self.asm.initobj(token);
            let holder = Place::Local {
                local,
                ty: ty.clone(),
            };
            let leaves = self.leaves(holder, ty).ok_or("the fields of a struct")?;
            for ((_, place, leaf_ty), part) in leaves.iter().zip(parts) {
                if matches!(part, Part::Const(0, _)) {
                    continue;
                }
                self.store_place(place, |t| t.emit_part(part, Some(leaf_ty)))?;
            }
            return Ok(local);
        }
        let local = self.temp(ty);
        let holder = Place::Local {
            local,
            ty: ty.clone(),
        };
        let leaves = self.leaves(holder, ty).ok_or("the fields of a struct")?;
        for ((_, place, leaf_ty), part) in leaves.iter().zip(parts) {
            let Place::Inner {
                outer,
                owner,
                field,
                owner_ty,
                ..
            } = place
            else {
                fail!("a struct field");
            };
            self.writable(place)?;
            self.place_address(outer)?;
            self.emit_part(part, Some(leaf_ty))?;
            let token = self.field_token(*owner, *field, owner_ty)?;
            self.asm.stfld(token);
        }
        Ok(local)
    }

    /// Tries to construct a non-settable struct `ty` via an accessible leaf
    /// constructor whose stores match `leaves` and `parts`.
    fn struct_ctor_call(
        &mut self,
        ty: &Ty,
        leaves: &[(i64, Place, Ty)],
        parts: &[Part],
    ) -> R<Option<u16>> {
        let (owner, class_args) = match ty {
            Ty::Def {
                def,
                value_type: true,
            } => (*def, Vec::new()),
            Ty::GenericInst {
                def,
                args,
                value_type: true,
            } => (*def, args.clone()),
            _ => return Ok(None),
        };
        let Some(d) = self.rt.metadata.type_def(owner) else {
            return Ok(None);
        };
        let mut ctors: Vec<(u32, Vec<Ty>)> = Vec::new();
        for mi in d.method_start..d.method_start + u32::from(d.method_count) {
            let Some(m) = self.rt.metadata.method(mi) else {
                continue;
            };
            if m.name != ".ctor"
                || m.flags & 0x10 != 0
                || m.parameter_count == 0
                || !self.accessible(owner, u32::from(m.flags & 7))
            {
                continue;
            }
            let mut param_tys = Vec::with_capacity(usize::from(m.parameter_count));
            let mut ok = true;
            for p in 0..u32::from(m.parameter_count) {
                let Some(param) = self.rt.metadata.parameter(m.parameter_start + p) else {
                    ok = false;
                    break;
                };
                if param.type_index == NONE {
                    ok = false;
                    break;
                }
                let raw = self.rt.registration.type_use(param.type_index);
                if raw.by_ref {
                    ok = false;
                    break;
                }
                param_tys.push(subst(&raw.ty, &class_args, &[]));
            }
            if ok {
                ctors.push((mi, param_tys));
            }
        }

        // First: match against any constructor whose ARM64 body is a leaf
        // store sequence into `*x0`.
        for (mi, param_tys) in &ctors {
            let Some(address) = self.code_of(*mi, &class_args) else {
                continue;
            };
            let Some(stores) =
                self.rt
                    .arch
                    .struct_ctor_stores(self.rt.image, address, self.rt.write_barrier)
            else {
                continue;
            };
            let mut reg_map: HashMap<(bool, u32), (usize, i64, i32)> = HashMap::new();
            let (mut ireg, mut freg) = (1u32, 0u32);
            let mut abi_ok = true;
            for (p, pty) in param_tys.iter().enumerate() {
                let psize = self.size_of(pty);
                match self.passes(pty) {
                    abi::Pass::Int => {
                        if ireg >= 8 {
                            abi_ok = false;
                            break;
                        }
                        reg_map.insert((false, ireg), (p, 0, psize as i32));
                        ireg += 1;
                    }
                    abi::Pass::Float => {
                        if freg >= 8 {
                            abi_ok = false;
                            break;
                        }
                        reg_map.insert((true, freg), (p, 0, psize as i32));
                        freg += 1;
                    }
                    abi::Pass::Floats(n) => {
                        if freg + n > 8 {
                            abi_ok = false;
                            break;
                        }
                        let member = (psize / i64::from(n)) as i32;
                        for k in 0..n {
                            reg_map.insert(
                                (true, freg + k),
                                (p, i64::from(k) * i64::from(member), member),
                            );
                        }
                        freg += n;
                    }
                    abi::Pass::Ints(n) => {
                        if ireg + n > 8 {
                            abi_ok = false;
                            break;
                        }
                        for k in 0..n {
                            let at = i64::from(k) * 8;
                            reg_map.insert((false, ireg + k), (p, at, (psize - at).min(8) as i32));
                        }
                        ireg += n;
                    }
                    abi::Pass::Indirect | abi::Pass::None => {
                        abi_ok = false;
                        break;
                    }
                }
            }
            if !abi_ok {
                continue;
            }
            let mut assigned: HashMap<(usize, i64), Part> = HashMap::new();
            let mut matched_stores = vec![false; stores.len()];
            let mut all_leaves_ok = true;
            for ((leaf_off, _, leaf_ty), part) in leaves.iter().zip(parts) {
                let leaf_size = self.size_of(leaf_ty) as i32;
                let Some((si, &(st_off, st_size, src))) =
                    stores.iter().enumerate().find(|&(_, &(so, ss, _))| {
                        so <= *leaf_off && *leaf_off + i64::from(leaf_size) <= so + i64::from(ss)
                    })
                else {
                    all_leaves_ok = false;
                    break;
                };
                matched_stores[si] = true;
                match src {
                    CtorSource::Const(c) => {
                        let shift = (*leaf_off - st_off) * 8;
                        let mask = if leaf_size >= 8 {
                            u64::MAX
                        } else {
                            (1u64 << (8 * leaf_size)) - 1
                        };
                        let expected = (c >> shift) & mask;
                        let fits = match part {
                            Part::Const(pc, _) => {
                                if *leaf_ty == Ty::Primitive(kind::BOOLEAN) {
                                    (*pc & 1) == (expected & 1)
                                } else {
                                    (*pc & mask) == expected
                                }
                            }
                            _ => false,
                        };
                        if !fits {
                            all_leaves_ok = false;
                            break;
                        }
                    }
                    CtorSource::Param(f, r) => {
                        let Some(&(p, p_off, p_size)) = reg_map.get(&(f, r)) else {
                            all_leaves_ok = false;
                            break;
                        };
                        let rel = *leaf_off - st_off;
                        if rel + i64::from(leaf_size) > i64::from(p_size)
                            || (st_size != leaf_size && !self.is_struct(&param_tys[p]))
                        {
                            all_leaves_ok = false;
                            break;
                        }
                        let key = (p, p_off + rel);
                        if let Some(prev) = assigned.get(&key) {
                            if prev != part {
                                all_leaves_ok = false;
                                break;
                            }
                        } else {
                            assigned.insert(key, part.clone());
                        }
                    }
                }
            }
            if !all_leaves_ok {
                continue;
            }
            // Reject if any parameter-sourced store didn't correspond to a leaf.
            if stores
                .iter()
                .enumerate()
                .any(|(i, s)| !matched_stores[i] && matches!(s.2, CtorSource::Param(..)))
            {
                continue;
            }
            // Verify every parameter has all of its leaves assigned.
            let mut param_args: Vec<(Ty, Vec<Part>)> = Vec::with_capacity(param_tys.len());
            let mut params_ok = true;
            for (p, pty) in param_tys.iter().enumerate() {
                if self.is_struct(pty) {
                    let probe = Place::Local {
                        local: u16::MAX,
                        ty: pty.clone(),
                    };
                    let Some(pleaves) = self.leaves(probe, pty) else {
                        params_ok = false;
                        break;
                    };
                    let mut pparts = Vec::with_capacity(pleaves.len());
                    for (poff, _, _) in &pleaves {
                        let Some(pp) = assigned.get(&(p, *poff)) else {
                            params_ok = false;
                            break;
                        };
                        pparts.push(pp.clone());
                    }
                    if !params_ok {
                        break;
                    }
                    param_args.push((pty.clone(), pparts));
                } else {
                    let Some(pp) = assigned.get(&(p, 0)) else {
                        params_ok = false;
                        break;
                    };
                    param_args.push((pty.clone(), vec![pp.clone()]));
                }
            }
            if !params_ok {
                continue;
            }
            return self
                .emit_struct_ctor(*mi, ty, &class_args, &param_args)
                .map(Some);
        }

        // Fallback for `System.Nullable<T>(T value)` when its constructor was
        // fully inlined or only compiled as fully-shared code.
        if d.namespace == "System" && d.name == "Nullable`1" && class_args.len() == 1 {
            if let Some((mi, param_tys)) = ctors.iter().find(|(_, ps)| ps.len() == 1) {
                let mut has_value_true = false;
                let mut val_parts = Vec::new();
                let mut other = false;
                for ((_, place, _), part) in leaves.iter().zip(parts) {
                    let fname = match place {
                        Place::Inner {
                            owner: o, field: f, ..
                        } if *o == owner => self
                            .rt
                            .metadata
                            .field(d.field_start + *f)
                            .map(|fld| fld.name),
                        Place::Inner { outer, .. } => {
                            let mut cur: &Place = outer;
                            let mut found = None;
                            while let Place::Inner {
                                owner: o,
                                field: f,
                                outer: next,
                                ..
                            } = cur
                            {
                                if *o == owner {
                                    found = self
                                        .rt
                                        .metadata
                                        .field(d.field_start + *f)
                                        .map(|fld| fld.name);
                                    break;
                                }
                                cur = next;
                            }
                            found
                        }
                        _ => None,
                    };
                    match fname {
                        Some("hasValue" | "has_value") => {
                            if matches!(part, Part::Const(c, _) if c & 1 == 1) {
                                has_value_true = true;
                            } else {
                                other = true;
                            }
                        }
                        Some("value") => val_parts.push(part.clone()),
                        _ => other = true,
                    }
                }
                if has_value_true && !other && !val_parts.is_empty() {
                    let expected = if self.is_struct(&param_tys[0]) {
                        let probe = Place::Local {
                            local: u16::MAX,
                            ty: param_tys[0].clone(),
                        };
                        self.leaves(probe, &param_tys[0]).map_or(0, |l| l.len())
                    } else {
                        1
                    };
                    if val_parts.len() == expected {
                        return self
                            .emit_struct_ctor(
                                *mi,
                                ty,
                                &class_args,
                                &[(param_tys[0].clone(), val_parts)],
                            )
                            .map(Some);
                    }
                }
            }
        }
        Ok(None)
    }

    fn emit_struct_ctor(
        &mut self,
        mi: u32,
        ty: &Ty,
        class_args: &[Ty],
        param_args: &[(Ty, Vec<Part>)],
    ) -> R<u16> {
        for (pty, pparts) in param_args {
            if self.is_struct(pty) {
                let pl = self.fill(pty, pparts)?;
                self.asm.ldloc(pl);
            } else {
                self.emit_part(&pparts[0], Some(pty))?;
            }
        }
        let spec = (!class_args.is_empty()).then(|| crate::registration::MethodSpec {
            method: mi,
            class_args: class_args.to_vec(),
            method_args: Vec::new(),
        });
        let token = self.method_token(mi, spec.as_ref());
        self.asm.newobj(token, param_args.len() as i32);
        let local = self.temp(ty);
        self.asm.stloc(local);
        Ok(local)
    }

    /// The struct type when `v` is a copy/cast of a whole struct kept in a
    /// stack slot.
    pub(super) fn whole_stack_struct(&self, mut v: VarnodeId) -> Option<Ty> {
        let size = i64::from(self.f.vn(v).get_size());
        for _ in 0..4 {
            if self.space(v) == "stack" {
                let off = self.f.vn(v).get_offset();
                if let Some((start, ty)) = self.struct_slot_at(off)
                    && start == off
                    && self.size_of(&ty) == size
                {
                    return Some(ty);
                }
                return None;
            }
            match self.def(v) {
                Some(op) if matches!(op.code(), OpCode::Copy | OpCode::Cast) => v = op.get_in(0),
                _ => return None,
            }
        }
        None
    }

    /// The struct type of the variable `v` belongs to, when it is a
    /// struct parameter's.
    pub(super) fn struct_variable(&mut self, v: VarnodeId) -> R<Option<Ty>> {
        let Some(h) = self.key(v) else {
            return Ok(None);
        };
        Ok(match self.arg_of_high.get(&h) {
            Some(&a) => {
                let p = &self.sig.params[usize::from(a)];
                (!p.ty.by_ref && self.is_struct(&p.ty.ty)).then(|| p.ty.ty.clone())
            }
            // A variable a struct result is kept in.
            None => {
                let members = self.members.get(&h).cloned().unwrap_or_default();
                let mut found = None;
                for m in members {
                    if m != v
                        && self.sem(m)? == Sem::Value
                        && let Some(t) = self.struct_value(m)?
                    {
                        found = Some(t);
                        break;
                    }
                    if let Some(t) = self.whole_stack_struct(m) {
                        found = Some(t);
                        break;
                    }
                }
                found
            }
        })
    }

    /// The local of the struct this method returns through `x8`.
    pub(super) fn result_local(&mut self, ty: &Ty) -> u16 {
        if let Some(l) = self.result_local {
            return l;
        }
        let l = self.temp(ty);
        self.result_local = Some(l);
        l
    }

    /// Pushes the struct of type `ty` that `ptr` points to.
    pub(super) fn struct_at(&mut self, ptr: VarnodeId, ty: &Ty) -> R<()> {
        let place = match self.addr_of(ptr)? {
            Some(a) => self.place_at_any(a)?,
            None => None,
        }
        .and_then(|p| self.place_of_type(p, ty))
        .ok_or("the address of a struct not understood")?;
        self.load_struct(&place, ty)
    }

    /// Stores the struct of type `ty` on the stack at `p`.
    pub(super) fn store_struct(&mut self, p: &Place, ty: &Ty) -> R<()> {
        match p {
            Place::Slot { .. } | Place::Local { .. } | Place::Result { .. } => {
                self.store_place(p, |_| Ok(()))
            }
            Place::Pointee { arg, .. } if !self.sig.params[usize::from(*arg)].ty.by_ref => {
                self.asm.starg(*arg);
                Ok(())
            }
            _ => {
                self.writable(p)?;
                let l = self.temp(ty);
                self.asm.stloc(l);
                self.place_address(p)?;
                self.asm.ldloc(l);
                let token = self.e.type_def_or_ref(ty);
                self.asm.stobj(token);
                Ok(())
            }
        }
    }

    /// A new local of type `ty`.
    pub(super) fn temp(&mut self, ty: &Ty) -> u16 {
        let sig = self.sig_of(ty);
        self.locals.push(sig);
        let l = (self.locals.len() - 1) as u16;
        self.local_types.insert(l, ty.clone());
        l
    }

    /// Pushes the struct kept at `p`.
    pub(super) fn load_struct(&mut self, p: &Place, ty: &Ty) -> R<()> {
        match p {
            Place::Value { v, .. } if !self.snaps.contains_key(v) => self.load(*v, Some(ty)),
            Place::Local { local, .. } => {
                self.asm.ldloc(*local);
                Ok(())
            }
            _ => {
                self.read_address(p)?;
                let token = self.e.type_def_or_ref(ty);
                self.asm.ldobj(token);
                Ok(())
            }
        }
    }

    /// Copies the scalar inputs of a packed value whose variables change
    /// before the packed value is read: a register reused, say.
    pub(super) fn snapshot_inputs(&mut self, op: &PcodeOp) -> R<()> {
        for i in 0..op.num_input() {
            let x = op.get_in(i);
            if self.f.vn(x).is_constant()
                || self.snaps.contains_key(&x)
                || self.sem(x)? != Sem::Value
                || !self.reassigned(x)
            {
                continue;
            }
            let ty = match self.ty(x)? {
                Some(t) => t,
                None => int_ty(self.f.vn(x).get_size()),
            };
            self.load(x, Some(&ty))?;
            let l = self.temp(&ty);
            self.asm.stloc(l);
            self.snaps.insert(x, l);
        }
        Ok(())
    }

    /// Whether the variable of `x` holds other values too.
    fn reassigned(&self, x: VarnodeId) -> bool {
        self.key(x).is_some_and(|h| {
            self.members
                .get(&h)
                .is_some_and(|m| m.iter().any(|&o| o != x))
        })
    }

    /// The byte ranges of `v` that are read, when only `Subpiece`s read
    /// it (through copies), or None when it is read whole somewhere.
    fn ranges_read(&self, v: VarnodeId) -> Option<Vec<(i64, i64)>> {
        let mut out = Vec::new();
        let mut work = vec![(v, 0i64)];
        let mut seen = HashSet::new();
        while let Some((x, base)) = work.pop() {
            if !seen.insert(x) {
                continue;
            }
            for &o in self.f.vn(x).descend() {
                let op = self.f.op(o);
                match op.code() {
                    OpCode::Copy | OpCode::Cast => work.push((op.get_out()?, base)),
                    OpCode::Subpiece => {
                        let k = self.constant(op.get_in(1))? as i64;
                        let out_vn = op.get_out()?;
                        out.push((base + k, i64::from(self.f.vn(out_vn).get_size())));
                    }
                    _ => return None,
                }
            }
        }
        Some(out)
    }

    /// Copies each field a load of several reads, at the load.
    pub(super) fn copy_wide(&mut self, v: VarnodeId, a: &Addr) -> R<()> {
        let size = i64::from(self.f.vn(v).get_size());
        // A whole non-settable struct (e.g. `Nullable<T>`, `Tween`, `UniTask`)
        // loaded in one register/pair: snapshot the whole struct into a local
        // rather than splitting out its private/read-only fields.
        if let Some((sp, sty)) = self.nonsettable_struct_at(a, size)? {
            self.load_struct(&sp, &sty)?;
            let l = self.temp(&sty);
            self.asm.stloc(l);
            self.wide_structs.insert(v, (l, sty));
            return Ok(());
        }
        let read = self.ranges_read(v);
        let mut offset = 0;
        while offset < size {
            let at = Addr {
                offset: a.offset + offset,
                ..a.clone()
            };
            let Some(p) = self.place_at(at)? else {
                // Padding.
                offset += 1;
                continue;
            };
            let ty = self.place_ty(&p).ok_or("a field of a wide load")?;
            let width = self.size_of(&ty);
            if offset + width > size {
                break;
            }
            // A field nothing reads.
            if read
                .as_ref()
                .is_some_and(|r| !r.iter().any(|&(o, w)| o < offset + width && offset < o + w))
            {
                offset += width;
                continue;
            }
            self.load_place(&p)?;
            let l = self.temp(&ty);
            self.asm.stloc(l);
            self.wide_temps.insert((v, offset), l);
            offset += width;
        }
        Ok(())
    }

    /// Stores the bytes of `value` at `a` field by field.
    pub(super) fn store_fields(&mut self, a: &Addr, value: VarnodeId) -> R<()> {
        self.store_fields_of(a, value, None)
    }

    /// Stores the bytes of `value` (what `op` computes, when given) at
    /// `a` field by field; a field given its own value stays.
    fn store_fields_of(&mut self, a: &Addr, value: VarnodeId, op: Option<&PcodeOp>) -> R<()> {
        let size = i64::from(self.f.vn(value).get_size());
        // A whole struct whose fields C# cannot set one by one (read-only or
        // private ones of another assembly): store as a struct value (zeroed,
        // copied, or constructed).
        if let Some((sp, sty)) = self.nonsettable_struct_at(a, size)? {
            let direct_src = match op {
                None => Some(value),
                Some(o) if matches!(o.code(), OpCode::Copy | OpCode::Cast | OpCode::Indirect) => {
                    Some(o.get_in(0))
                }
                _ => None,
            };
            if let Some(src) = direct_src {
                if self.is_zero(src) {
                    return self.store_default(&sp, &sty);
                }
                return self.store_place(&sp, |t| t.build_struct(src, &sty));
            }
            let probe = Place::Local {
                local: u16::MAX,
                ty: sty.clone(),
            };
            if let Some(leaves) = self.leaves(probe, &sty) {
                let mut parts = Vec::with_capacity(leaves.len());
                let mut ok = true;
                for (leaf_off, _, leaf_ty) in &leaves {
                    let width = self.size_of(leaf_ty);
                    match self.part_of_op(op.unwrap(), *leaf_off, width)? {
                        Some(part) => parts.push(part),
                        None => {
                            ok = false;
                            break;
                        }
                    }
                }
                if ok {
                    if !parts.is_empty() && parts.iter().all(|p| matches!(p, Part::Const(0, _))) {
                        return self.store_default(&sp, &sty);
                    }
                    let local = self.fill(&sty, &parts)?;
                    return self.store_place(&sp, |t| {
                        t.asm.ldloc(local);
                        Ok(())
                    });
                }
            }
        }
        let mut offset = 0;
        let mut stored = false;
        while offset < size {
            let at = Addr {
                offset: a.offset + offset,
                ..a.clone()
            };
            let Some(p) = self.place_at(at)? else {
                offset += 1;
                continue;
            };
            let ty = self.place_ty(&p).ok_or("a field of a wide store")?;
            let width = self.size_of(&ty);
            if offset + width > size {
                fail!("a store of part of a field");
            }
            let part = match op {
                Some(op) => self.part_of_op(op, offset, width)?,
                None => self.part(value, offset, width)?,
            }
            .ok_or("a store of several fields not understood")?;
            stored = true;
            if part == Part::Place(p.clone()) {
                offset += width;
                continue;
            }
            self.store_place(&p, |t| t.emit_part(&part, Some(&ty)))?;
            offset += width;
        }
        // Only padding (a struct zeroed whole, say): nothing C# writes.
        let _ = stored;
        Ok(())
    }

    /// Writes the bytes a stack varnode inside a struct kept on the stack
    /// gets from `op`: field by field.
    pub(super) fn store_slot_fields(&mut self, out: VarnodeId, op: &PcodeOp) -> R<()> {
        let n = self.f.vn(out);
        let (start, ty) = self
            .struct_slot_at(n.get_offset())
            .ok_or("a struct on the stack")?;
        let a = Addr {
            base: Base::Stack(start),
            offset: n.get_offset().wrapping_sub(start) as i64,
            index: None,
        };
        // A struct whose fields C# cannot set one by one (read-only or
        // private ones of another assembly) given all its bytes: a copy or
        // construction of a value of it.
        if a.offset == 0
            && i64::from(n.get_size()) == self.size_of(&ty)
            && matches!(op.code(), OpCode::Copy | OpCode::Cast | OpCode::Indirect)
            && !self.fields_settable(&ty)
        {
            let value = op.get_in(0);
            if self.is_zero(value) {
                return self.zero_slot(start);
            }
            return self.store_place(
                &Place::Slot {
                    start,
                    ty: ty.clone(),
                },
                |t| t.build_struct(value, &ty),
            );
        }
        match op.code() {
            OpCode::Copy | OpCode::Cast | OpCode::Indirect => self.store_fields(&a, op.get_in(0)),
            _ => self.store_fields_of(&a, out, Some(op)),
        }
    }

    /// The non-settable struct at address `a` whose size equals `size`,
    /// walking through first-field nested structs if needed.
    fn nonsettable_struct_at(&mut self, a: &Addr, size: i64) -> R<Option<(Place, Ty)>> {
        let Some(mut cur) = self.place_at_any(a.clone())? else {
            return Ok(None);
        };
        for _ in 0..8 {
            let Some(ty) = self.place_ty(&cur) else {
                return Ok(None);
            };
            if self.is_struct(&ty) && self.size_of(&ty) == size && !self.fields_settable(&ty) {
                return Ok(Some((cur, ty)));
            }
            let Some((def, fields)) = self.struct_fields(&ty) else {
                return Ok(None);
            };
            let Some((first, _, fty)) = fields.into_iter().find(|f| f.1 == 0) else {
                return Ok(None);
            };
            cur = Place::Inner {
                outer: Box::new(cur),
                owner: def,
                field: first,
                owner_ty: ty,
                ty: fty,
            };
        }
        Ok(None)
    }

    /// An enclosing non-settable struct that starts at `p` and has size
    /// `size` (a single-field read-only struct like `DateTime` or
    /// `CancellationToken`).
    pub(super) fn nonsettable_enclosing_struct(&self, p: &Place, size: i64) -> Option<(Place, Ty)> {
        let mut cur = p;
        let mut found = None;
        while let Place::Inner {
            outer,
            field,
            owner_ty,
            ..
        } = cur
        {
            let (_, fields) = self.struct_fields(owner_ty)?;
            let is_at_zero = fields.iter().any(|&(f, off, _)| f == *field && off == 0);
            if !is_at_zero {
                break;
            }
            if self.is_struct(owner_ty)
                && self.size_of(owner_ty) == size
                && !self.fields_settable(owner_ty)
            {
                found = Some(((**outer).clone(), owner_ty.clone()));
            }
            cur = outer;
        }
        found
    }

    /// Stores `default(ty)` into `p` using `initobj`.
    pub(super) fn store_default(&mut self, p: &Place, ty: &Ty) -> R<()> {
        if let Place::Slot { start, .. } = p {
            return self.zero_slot(*start);
        }
        self.store_place(p, |t| {
            let l = t.temp(ty);
            t.asm.ldloca(l);
            let token = t.e.type_def_or_ref(ty);
            t.asm.initobj(token);
            t.asm.ldloc(l);
            Ok(())
        })
    }

    /// Whether this assembly can set every field of struct `ty`.
    fn fields_settable(&self, ty: &Ty) -> bool {
        let probe = Place::Local {
            local: u16::MAX,
            ty: ty.clone(),
        };
        let Some(leaves) = self.leaves(probe, ty) else {
            return false;
        };
        leaves.iter().all(|(_, place, _)| {
            let mut current = place;
            while let Place::Inner {
                owner,
                field,
                outer,
                ..
            } = current
            {
                let index = self
                    .rt
                    .metadata
                    .type_def(*owner)
                    .map_or(0, |d| d.field_start)
                    + field;
                let read_only =
                    self.rt.metadata.field(index).is_none_or(|f| {
                        self.rt.registration.type_use(f.type_index).attrs & 0x20 != 0
                    });
                let own = self.e.layout.fields[index as usize].0 == self.e.image;
                if !self.field_visible(*owner, *field) || (read_only && !own) {
                    return false;
                }
                current = outer;
            }
            true
        })
    }

    /// Whether `[a, a + size)` lies purely within padding bytes of an object
    /// or struct (inside its layout, overlapping no field).
    pub(super) fn is_padding(&mut self, a: &Addr, size: i64) -> R<bool> {
        if a.index.is_some() || a.offset < 0 || size <= 0 {
            return Ok(false);
        }
        let (total_size, field_ranges): (i64, Vec<(i64, i64)>) = match &a.base {
            Base::Object(obj) => {
                let Some(ty) = self.ty(*obj)? else {
                    return Ok(false);
                };
                let Some(layout) = self.rt.layouts.of(&ty) else {
                    return Ok(false);
                };
                let mut ranges = Vec::new();
                for &(_, off, ref fty) in &layout.fields {
                    let base_off = i64::from(off);
                    if self.is_struct(fty) {
                        let probe = Place::Local {
                            local: u16::MAX,
                            ty: fty.clone(),
                        };
                        let Some(leaves) = self.leaves(probe, fty) else {
                            return Ok(false);
                        };
                        for (loff, _, lty) in leaves {
                            ranges.push((base_off + loff, self.size_of(&lty)));
                        }
                    } else {
                        ranges.push((base_off, self.size_of(fty)));
                    }
                }
                (i64::from(layout.size), ranges)
            }
            Base::Stack(slot) => {
                let Some((start, ty)) = self.struct_slot_at(*slot) else {
                    return Ok(false);
                };
                let rel_base = slot.wrapping_sub(start) as i64;
                let probe = Place::Local {
                    local: u16::MAX,
                    ty: ty.clone(),
                };
                let Some(leaves) = self.leaves(probe, &ty) else {
                    return Ok(false);
                };
                let ranges = leaves
                    .iter()
                    .map(|(off, _, fty)| (*off - rel_base, self.size_of(fty)))
                    .collect();
                (self.size_of(&ty) - rel_base, ranges)
            }
            Base::ArgPointee(arg) => {
                let ty = self.sig.params[usize::from(*arg)].ty.ty.clone();
                if !self.is_struct(&ty) {
                    return Ok(false);
                }
                let probe = Place::Local {
                    local: u16::MAX,
                    ty: ty.clone(),
                };
                let Some(leaves) = self.leaves(probe, &ty) else {
                    return Ok(false);
                };
                let ranges = leaves
                    .iter()
                    .map(|(off, _, fty)| (*off, self.size_of(fty)))
                    .collect();
                (self.size_of(&ty), ranges)
            }
            _ => return Ok(false),
        };
        if a.offset + size > total_size {
            return Ok(false);
        }
        Ok(!field_ranges
            .iter()
            .any(|&(fstart, fsize)| a.offset < fstart + fsize && fstart < a.offset + size))
    }

    /// Whether `v` is zero: a constant, or bytes put together from zeros.
    pub(super) fn is_zero(&self, v: VarnodeId) -> bool {
        let n = self.f.vn(v);
        if n.is_constant() {
            return n.get_offset() == 0;
        }
        match self.def(v) {
            Some(op) if matches!(op.code(), OpCode::Copy | OpCode::Cast | OpCode::IntZext) => {
                self.is_zero(op.get_in(0))
            }
            Some(op) if op.code() == OpCode::Piece => {
                self.is_zero(op.get_in(0)) && self.is_zero(op.get_in(1))
            }
            _ => false,
        }
    }

    /// Finds runs of writes in one block that zero every field of a struct
    /// kept on the stack with nothing reading it or calling out between
    /// them (C# `x = default`), for [`Self::zeroings`].
    pub(super) fn find_zeroings(
        &mut self,
        order: &[i32],
        by_block: &std::collections::BTreeMap<i32, Vec<OpId>>,
    ) {
        let slots: Vec<(u64, Ty)> = self
            .struct_slots
            .iter()
            .map(|(&s, t)| (s, t.clone()))
            .collect();
        for (start, ty) in slots {
            let probe = Place::Local {
                local: u16::MAX,
                ty: ty.clone(),
            };
            let Some(leaves) = self.leaves(probe, &ty) else {
                continue;
            };
            if leaves.is_empty() {
                continue;
            }
            let size = self.size_of(&ty) as u64;
            // Whether the stack bytes of `v` overlap the struct's.
            let inside = |t: &Self, v: VarnodeId| {
                let n = t.f.vn(v);
                let from = n.get_offset() as i64;
                let to = from.wrapping_add(i64::from(n.get_size()));
                let s = start as i64;
                let end = s.wrapping_add(size as i64);
                t.space(v) == "stack" && from < end && to > s
            };
            for &b in order {
                let mut run: Vec<OpId> = Vec::new();
                let mut covered = vec![false; size as usize];
                for &o in by_block.get(&b).map(Vec::as_slice).unwrap_or(&[]) {
                    let op = self.op(o);
                    let writes_here = op.get_out().filter(|&v| inside(self, v));
                    let zero = match (writes_here, op.code()) {
                        (Some(_), OpCode::Copy) => self.is_zero(op.get_in(0)),
                        (Some(_), OpCode::Piece) => {
                            self.is_zero(op.get_in(0)) && self.is_zero(op.get_in(1))
                        }
                        _ => false,
                    };
                    if let (Some(v), true) = (writes_here, zero) {
                        let n = self.f.vn(v);
                        let from = n.get_offset().wrapping_sub(start);
                        for k in 0..n.get_size() as u64 {
                            if let Some(c) = covered.get_mut((from + k) as usize) {
                                *c = true;
                            }
                        }
                        run.push(o);
                        let whole = leaves.iter().all(|(offset, _, t)| {
                            (0..self.size_of(t)).all(|k| covered[(offset + k) as usize])
                        });
                        if whole {
                            for (i, &r) in run.iter().enumerate() {
                                self.zeroings.insert(r, (i == 0).then_some(start));
                            }
                            run.clear();
                            covered.iter_mut().for_each(|c| *c = false);
                        }
                        continue;
                    }
                    // Anything that may read the struct ends a run.
                    let reads = (0..op.num_input()).any(|i| inside(self, op.get_in(i)));
                    let touches = writes_here.is_some()
                        || reads
                        || matches!(
                            op.code(),
                            OpCode::Call
                                | OpCode::Callind
                                | OpCode::Callother
                                | OpCode::Load
                                | OpCode::Store
                        );
                    if touches && !run.is_empty() {
                        run.clear();
                        covered.iter_mut().for_each(|c| *c = false);
                    }
                }
            }
        }
    }

    /// Whether `op` is a pure Ghidra SSA view slice or reassembly of the exact
    /// same stack bytes (`stack[a+c]:k = Subpiece stack[a]:n, #c` or
    /// `stack[a]:(n1+n2) = Piece stack[a+n2]:n1, stack[a]:n2`).
    pub(super) fn is_stack_self_view(&self, op: &PcodeOp) -> bool {
        let Some(out) = op.get_out() else {
            return false;
        };
        if self.space(out) != "stack" {
            return false;
        }
        let out_off = self.f.vn(out).get_offset();
        match op.code() {
            OpCode::Subpiece => {
                let src = op.get_in(0);
                self.space(src) == "stack"
                    && self
                        .constant(op.get_in(1))
                        .is_some_and(|c| out_off == self.f.vn(src).get_offset().wrapping_add(c))
            }
            OpCode::Piece => {
                let high = op.get_in(0);
                let low = op.get_in(1);
                self.space(high) == "stack"
                    && self.space(low) == "stack"
                    && self.f.vn(low).get_offset() == out_off
                    && self.f.vn(high).get_offset()
                        == out_off.wrapping_add(self.f.vn(low).get_size() as u64)
            }
            _ => false,
        }
    }

    /// Sets the struct kept on the stack at `start` to `default`.
    pub(super) fn zero_slot(&mut self, start: u64) -> R<()> {
        let ty = self
            .struct_slots
            .get(&start)
            .cloned()
            .ok_or("a struct on the stack")?;
        let l = self.struct_slot_local(start, &ty);
        self.asm.ldloca(l);
        let token = self.e.type_def_or_ref(&ty);
        self.asm.initobj(token);
        Ok(())
    }

    fn same_vn(&self, a: VarnodeId, b: VarnodeId) -> bool {
        self.root(a) == self.root(b) || (self.key(a).is_some() && self.key(a) == self.key(b))
    }

    fn same_place(&self, a: &Place, b: &Place) -> bool {
        match (a, b) {
            (Place::Stack(x), Place::Stack(y)) => x == y,
            (Place::Slot { start: s1, ty: t1 }, Place::Slot { start: s2, ty: t2 }) => {
                s1 == s2 && t1 == t2
            }
            (Place::Value { v: v1, ty: t1 }, Place::Value { v: v2, ty: t2 }) => {
                t1 == t2 && self.same_vn(*v1, *v2)
            }
            (Place::Local { local: l1, ty: t1 }, Place::Local { local: l2, ty: t2 }) => {
                l1 == l2 && t1 == t2
            }
            (Place::Result { ty: t1 }, Place::Result { ty: t2 }) => t1 == t2,
            (
                Place::Field {
                    owner: o1,
                    field: f1,
                    owner_ty: ot1,
                    ty: t1,
                    object: ob1,
                },
                Place::Field {
                    owner: o2,
                    field: f2,
                    owner_ty: ot2,
                    ty: t2,
                    object: ob2,
                },
            ) => o1 == o2 && f1 == f2 && ot1 == ot2 && t1 == t2 && self.same_vn(*ob1, *ob2),
            (
                Place::Static {
                    owner: o1,
                    field: f1,
                    owner_ty: ot1,
                    ty: t1,
                },
                Place::Static {
                    owner: o2,
                    field: f2,
                    owner_ty: ot2,
                    ty: t2,
                },
            ) => o1 == o2 && f1 == f2 && ot1 == ot2 && t1 == t2,
            (Place::Pointee { arg: a1, ty: t1 }, Place::Pointee { arg: a2, ty: t2 }) => {
                a1 == a2 && t1 == t2
            }
            (
                Place::Inner {
                    outer: out1,
                    owner: o1,
                    field: f1,
                    owner_ty: ot1,
                    ty: t1,
                },
                Place::Inner {
                    outer: out2,
                    owner: o2,
                    field: f2,
                    owner_ty: ot2,
                    ty: t2,
                },
            ) => o1 == o2 && f1 == f2 && ot1 == ot2 && t1 == t2 && self.same_place(out1, out2),
            (
                Place::Element {
                    array: a1,
                    index: i1,
                    constant: c1,
                    element: e1,
                },
                Place::Element {
                    array: a2,
                    index: i2,
                    constant: c2,
                    element: e2,
                },
            ) => {
                c1 == c2
                    && e1 == e2
                    && self.same_vn(*a1, *a2)
                    && match (i1, i2) {
                        (None, None) => true,
                        (Some(Index::Counter(x)), Some(Index::Counter(y))) => x == y,
                        (Some(Index::Value(x)), Some(Index::Value(y))) => self.same_vn(*x, *y),
                        _ => false,
                    }
            }
            _ => false,
        }
    }

    fn place_stack_range(&self, p: &Place) -> Option<(i64, i64)> {
        let mut cur = p;
        while let Place::Inner { outer, .. } = cur {
            cur = outer;
        }
        if let Place::Slot { start, ty } = cur {
            let s = *start as i64;
            return Some((s, s.wrapping_add(self.size_of(ty))));
        }
        None
    }

    /// Enclosing non-settable struct places covering `[addr, addr + size)`,
    /// ordered from outermost to innermost: `(place, struct_ty, rel_offset)`.
    fn nonsettable_struct_ancestors(&mut self, addr: &Addr, size: i64) -> R<Vec<(Place, Ty, i64)>> {
        if size <= 0 {
            return Ok(Vec::new());
        }
        let root: Option<(Place, Ty, i64)> = match &addr.base {
            Base::Stack(slot) if addr.index.is_none() => {
                let at = slot.wrapping_add(addr.offset as u64);
                if (at as i64) < 0 {
                    self.struct_slot_at(at).map(|(start, ty)| {
                        (
                            Place::Slot {
                                start,
                                ty: ty.clone(),
                            },
                            ty,
                            at.wrapping_sub(start) as i64,
                        )
                    })
                } else {
                    None
                }
            }
            Base::Result if addr.index.is_none() => {
                let ty = self.sig.ret.ty.clone();
                self.is_struct(&ty)
                    .then(|| (Place::Result { ty: ty.clone() }, ty, addr.offset))
            }
            Base::ArgPointee(a) if addr.index.is_none() => {
                let ty = self.sig.params[usize::from(*a)].ty.ty.clone();
                self.is_struct(&ty).then(|| {
                    (
                        Place::Pointee {
                            arg: *a,
                            ty: ty.clone(),
                        },
                        ty,
                        addr.offset,
                    )
                })
            }
            Base::Object(o) => {
                let Some(raw_ty) = self.ty(*o)? else {
                    return Ok(Vec::new());
                };
                let ty = self.generic_param_constraint(&raw_ty).unwrap_or(raw_ty);
                match &ty {
                    Ty::SzArray(element) if addr.offset >= 0x20 => {
                        let elem_size = self.element_size(element);
                        let (index, scale) = match addr.index {
                            Some((i, s)) => (Some(i), s),
                            None => (None, elem_size),
                        };
                        if scale == elem_size && self.is_struct(element) {
                            let rest = (addr.offset - 0x20) % elem_size;
                            let element = (**element).clone();
                            Some((
                                Place::Element {
                                    array: *o,
                                    index,
                                    constant: (addr.offset - 0x20) / elem_size,
                                    element: element.clone(),
                                },
                                element,
                                rest,
                            ))
                        } else {
                            None
                        }
                    }
                    _ if addr.index.is_none() => {
                        let found = self.containing_field(&ty, addr.offset).or_else(|| {
                            self.instance_field(&ty, addr.offset)
                                .map(|(ow, f, oty, fty)| (ow, f, oty, fty, addr.offset))
                        });
                        found.filter(|(_, _, _, fty, _)| self.is_struct(fty)).map(
                            |(owner, field, owner_ty, fty, start)| {
                                (
                                    Place::Field {
                                        owner,
                                        field,
                                        owner_ty,
                                        ty: fty.clone(),
                                        object: *o,
                                    },
                                    fty,
                                    addr.offset - start,
                                )
                            },
                        )
                    }
                    _ => None,
                }
            }
            Base::Statics(ty) if addr.index.is_none() => {
                let found = self.containing_static(ty, addr.offset).or_else(|| {
                    self.static_field(ty, addr.offset)
                        .map(|(ow, f, oty, fty)| (ow, f, oty, fty, addr.offset))
                });
                found.filter(|(_, _, _, fty, _)| self.is_struct(fty)).map(
                    |(owner, field, owner_ty, fty, start)| {
                        (
                            Place::Static {
                                owner,
                                field,
                                owner_ty,
                                ty: fty.clone(),
                            },
                            fty,
                            addr.offset - start,
                        )
                    },
                )
            }
            _ => None,
        };
        let Some((mut cur_place, mut cur_ty, mut cur_rel)) = root else {
            return Ok(Vec::new());
        };
        let mut out = Vec::new();
        for _ in 0..8 {
            if !self.is_struct(&cur_ty) {
                break;
            }
            let total = self.size_of(&cur_ty);
            if cur_rel < 0 || cur_rel + size > total {
                break;
            }
            if !self.fields_settable(&cur_ty) {
                out.push((cur_place.clone(), cur_ty.clone(), cur_rel));
            }
            let Some((def, fields)) = self.struct_fields(&cur_ty) else {
                break;
            };
            let next = fields.into_iter().find(|&(_, foff, ref fty)| {
                self.is_struct(fty) && foff <= cur_rel && cur_rel + size <= foff + self.size_of(fty)
            });
            let Some((field, foff, fty)) = next else {
                break;
            };
            cur_place = Place::Inner {
                outer: Box::new(cur_place),
                owner: def,
                field,
                owner_ty: cur_ty,
                ty: fty.clone(),
            };
            cur_ty = fty;
            cur_rel -= foff;
        }
        Ok(out)
    }

    fn has_accessible_ctor(&self, ty: &Ty) -> bool {
        let owner = match ty {
            Ty::Def {
                def,
                value_type: true,
            }
            | Ty::GenericInst {
                def,
                value_type: true,
                ..
            } => *def,
            _ => return false,
        };
        let Some(d) = self.rt.metadata.type_def(owner) else {
            return false;
        };
        if d.namespace == "System" && d.name == "Nullable`1" {
            return true;
        }
        for mi in d.method_start..d.method_start + u32::from(d.method_count) {
            if let Some(m) = self.rt.metadata.method(mi)
                && m.name == ".ctor"
                && m.flags & 0x10 == 0
                && m.parameter_count > 0
                && self.accessible(owner, u32::from(m.flags & 7))
            {
                return true;
            }
        }
        false
    }

    /// Byte range `(root_object_vn, start_offset, end_offset)` when `p` is an
    /// instance field (or inner struct inside one) of a heap object.
    fn place_object_range(&mut self, p: &Place) -> R<Option<(VarnodeId, i64, i64)>> {
        let mut cur = p;
        while let Place::Inner { outer, .. } = cur {
            cur = outer;
        }
        let Place::Field {
            owner,
            field,
            owner_ty,
            ty,
            object,
        } = cur
        else {
            return Ok(None);
        };
        let Some(l) = self.rt.layouts.of(owner_ty) else {
            return Ok(None);
        };
        let Some((_, off, _)) = l.fields.iter().find(|(f, _, _)| f == field) else {
            return Ok(None);
        };
        let _ = owner;
        let s = i64::from(*off);
        Ok(Some((*object, s, s + self.size_of(ty))))
    }

    /// Conservative alias test between a struct `Place` and a `Store` to
    /// `(store_addr, store_size)`. Returns `false` only when the two are
    /// provably disjoint (distinct memory regions, or non-overlapping fields
    /// of the exact same object).
    fn place_may_alias_store(
        &mut self,
        p: &Place,
        store_addr: Option<&Addr>,
        store_size: i64,
    ) -> R<bool> {
        let Some(sa) = store_addr else {
            return Ok(true);
        };
        if let Some((ps, pe)) = self.place_stack_range(p) {
            return Ok(match &sa.base {
                Base::Stack(slot) if sa.index.is_none() => {
                    let s = slot.wrapping_add(sa.offset as u64) as i64;
                    let e = s.wrapping_add(store_size);
                    s < pe && ps < e
                }
                Base::Object(_) | Base::Statics(_) => false,
                _ => true,
            });
        }
        let mut root = p;
        while let Place::Inner { outer, .. } = root {
            root = outer;
        }
        if let Place::Pointee { arg, .. } = root
            && !self.sig.params[usize::from(*arg)].ty.by_ref
        {
            // By-value indirect struct parameter lives in the caller's stack
            // copy; heap objects, statics, and our own stack slots cannot alias it.
            return Ok(!matches!(
                sa.base,
                Base::Object(_) | Base::Statics(_) | Base::Stack(_)
            ));
        }
        if let Some((obj, ps, pe)) = self.place_object_range(p)? {
            return Ok(match &sa.base {
                Base::Stack(_) | Base::Statics(_) => false,
                Base::Object(sobj) if sa.index.is_none() && self.same_vn(obj, *sobj) => {
                    sa.offset < pe && ps < sa.offset + store_size
                }
                _ => true,
            });
        }
        if let Place::Static {
            owner: o1,
            field: f1,
            ..
        } = root
        {
            return Ok(match &sa.base {
                Base::Stack(_) | Base::Object(_) => false,
                Base::Statics(sty) if sa.index.is_none() => {
                    let same_field = self
                        .containing_static(sty, sa.offset)
                        .or_else(|| {
                            self.static_field(sty, sa.offset)
                                .map(|(ow, f, ot, ft)| (ow, f, ot, ft, sa.offset))
                        })
                        .is_none_or(|(o2, f2, ..)| o2 == *o1 && f2 == *f1);
                    same_field
                }
                _ => true,
            });
        }
        Ok(true)
    }

    fn whole_source_of_parts(
        &mut self,
        target: &Place,
        ty: &Ty,
        leaves: &[(i64, Place, Ty)],
        parts: &[Part],
        op_pos: &HashMap<OpId, usize>,
        mem_writes: &[(usize, Option<(Addr, i64)>)],
        run_op_positions: &HashSet<usize>,
    ) -> R<Option<Place>> {
        let mut src_places: Vec<(Place, Option<usize>)> = Vec::with_capacity(parts.len());
        for part in parts {
            match part {
                Part::Place(p) => src_places.push((p.clone(), None)),
                Part::Wide { load, place, .. } => {
                    let Some(def) = self.f.vn(*load).get_def() else {
                        return Ok(None);
                    };
                    let Some(&pos) = op_pos.get(&def) else {
                        return Ok(None);
                    };
                    src_places.push((place.clone(), Some(pos)));
                }
                Part::Value(v) => {
                    let Some(def) = self.f.vn(*v).get_def() else {
                        return Ok(None);
                    };
                    let dop = self.op(def);
                    if dop.code() != OpCode::Load {
                        return Ok(None);
                    }
                    let Some(&pos) = op_pos.get(&def) else {
                        return Ok(None);
                    };
                    let Some(p) = self.place_of(dop.get_in(1))? else {
                        return Ok(None);
                    };
                    src_places.push((p, Some(pos)));
                }
                Part::Const(..) => return Ok(None),
            }
        }
        let Some((first_p, _)) = src_places.first() else {
            return Ok(None);
        };
        let Some(whole) = self.enclosing(first_p, ty) else {
            return Ok(None);
        };
        let earliest_load = src_places.iter().filter_map(|(_, pos)| *pos).min();
        if let Some(load_pos) = earliest_load {
            if self.same_place(&whole, target) {
                return Ok(None);
            }
            for (wpos, winfo) in mem_writes {
                if *wpos > load_pos && !run_op_positions.contains(wpos) {
                    let (sa, sz) = match winfo {
                        Some((a, s)) => (Some(a), *s),
                        None => (None, 0),
                    };
                    if self.place_may_alias_store(&whole, sa, sz)? {
                        return Ok(None);
                    }
                }
            }
        }
        let same = leaves
            .iter()
            .zip(&src_places)
            .all(|((offset, _, leaf_ty), (at, _))| {
                self.inside(whole.clone(), ty, *offset)
                    .is_some_and(|expected| self.same_place(&expected, at))
                    && self.place_ty(at).as_ref() == Some(leaf_ty)
            });
        Ok(same.then_some(whole))
    }

    /// Finds runs of partial writes (`Store`, stack `Copy`/`Cast`/`Piece`/
    /// `Subpiece`, or folded `Indirect`) in one basic block that cover every
    /// leaf field of a non-settable struct and coalesces them into a single
    /// whole-struct `default`, copy, or leaf-constructor assignment.
    pub(super) fn find_struct_writes(
        &mut self,
        order: &[i32],
        by_block: &std::collections::BTreeMap<i32, Vec<OpId>>,
    ) -> R<()> {
        struct Run {
            place: Place,
            ty: Ty,
            leaves: Vec<(i64, Place, Ty)>,
            ops: Vec<(OpId, i64, i64, VarnodeId, bool)>,
            covered: Vec<bool>,
            read_highs: HashSet<u32>,
            read_stack_ranges: Vec<(i64, i64)>,
            target_stack_range: Option<(i64, i64)>,
        }

        let collect_vn_reads = |t: &Self,
                                v: VarnodeId,
                                highs: &mut HashSet<u32>,
                                stack_ranges: &mut Vec<(i64, i64)>| {
            let n = t.f.vn(v);
            if n.is_constant() {
                return;
            }
            if t.space(v) == "stack" {
                let s = n.get_offset() as i64;
                stack_ranges.push((s, s.wrapping_add(i64::from(n.get_size()))));
            } else if let Some(h) = t.key(v) {
                highs.insert(h);
            }
        };

        for &b in order {
            let Some(ops) = by_block.get(&b) else {
                continue;
            };
            let op_pos: HashMap<OpId, usize> =
                ops.iter().enumerate().map(|(i, &o)| (o, i)).collect();
            let mut runs: Vec<Run> = Vec::new();
            let mut mem_writes: Vec<(usize, Option<(Addr, i64)>)> = Vec::new();

            for (pos, &o) in ops.iter().enumerate() {
                let op = self.op(o);
                let code = op.code();
                if self.dropped.contains(&o)
                    || self.zeroings.contains_key(&o)
                    || self.plans.contains_key(&o)
                    || self.base_plans.contains_key(&o)
                {
                    if matches!(code, OpCode::Call | OpCode::Callind) && !self.dropped.contains(&o)
                    {
                        runs.clear();
                        mem_writes.push((pos, None));
                    }
                    continue;
                }
                if code == OpCode::Multiequal
                    || (code == OpCode::Indirect && !self.folded_stack_store(op))
                    || self.is_stack_self_view(op)
                {
                    continue;
                }
                // GC write barriers do not mutate managed memory or registers.
                if code == OpCode::Call && self.upkeep(op)?.is_some() {
                    continue;
                }
                if matches!(code, OpCode::Call | OpCode::Callind | OpCode::Callother) {
                    runs.clear();
                    mem_writes.push((pos, None));
                    continue;
                }

                // Extract candidate partial write `(addr, wsize, val, use_op)`.
                let write_info: Option<(Addr, i64, VarnodeId, bool)> = if code == OpCode::Store {
                    let val = op.get_in(2);
                    let wsize = i64::from(self.f.vn(val).get_size());
                    self.addr_of(op.get_in(1))?
                        .map(|addr| (addr, wsize, val, false))
                } else if let Some(out) = op.get_out()
                    && self.space(out) == "stack"
                    && (matches!(
                        code,
                        OpCode::Copy | OpCode::Cast | OpCode::Piece | OpCode::Subpiece
                    ) || (code == OpCode::Indirect && self.folded_stack_store(op)))
                {
                    let slot = self.f.vn(out).get_offset();
                    let wsize = i64::from(self.f.vn(out).get_size());
                    let use_op = matches!(code, OpCode::Piece | OpCode::Subpiece);
                    let val = if use_op { out } else { op.get_in(0) };
                    Some((
                        Addr {
                            base: Base::Stack(slot),
                            offset: 0,
                            index: None,
                        },
                        wsize,
                        val,
                        use_op,
                    ))
                } else {
                    None
                };

                let ancestors = match &write_info {
                    Some((addr, wsize, _, _)) => self.nonsettable_struct_ancestors(addr, *wsize)?,
                    None => Vec::new(),
                };

                // Invalidate runs disturbed by `o`.
                if !runs.is_empty() {
                    let out_vn = op.get_out();
                    let out_high = out_vn.and_then(|v| self.key(v));
                    let out_stack = out_vn.filter(|&v| self.space(v) == "stack").map(|v| {
                        let n = self.f.vn(v);
                        let s = n.get_offset() as i64;
                        (s, s.wrapping_add(i64::from(n.get_size())))
                    });
                    let mut load_stack = None;
                    if code == OpCode::Load
                        && let Some(la) = self.addr_of(op.get_in(1))?
                        && let Base::Stack(slot) = la.base
                    {
                        let s = slot.wrapping_add(la.offset as u64) as i64;
                        let sz = out_vn.map_or(8, |v| i64::from(self.f.vn(v).get_size()));
                        load_stack = Some((s, s.wrapping_add(sz)));
                    }
                    let store_pair = (code == OpCode::Store)
                        .then(|| write_info.as_ref().map(|(a, s, _, _)| (a, *s)));

                    runs.retain(|run| {
                        let targets_this = ancestors
                            .iter()
                            .any(|(p, t, _)| t == &run.ty && self.same_place(p, &run.place));
                        // A memory Store to an address that may alias `run.place`
                        // ends the run; provably disjoint stores (e.g. another field
                        // of the same object) leave the run intact.
                        if let Some(sp) = store_pair
                            && !targets_this
                        {
                            let (sa, sz) = match sp {
                                Some((a, s)) => (Some(a), s),
                                None => (None, 0),
                            };
                            if self
                                .place_may_alias_store(&run.place, sa, sz)
                                .unwrap_or(true)
                            {
                                return false;
                            }
                        }
                        if !targets_this {
                            if let Some(h) = out_high
                                && run.read_highs.contains(&h)
                            {
                                return false;
                            }
                            if let Some((os, oe)) = out_stack {
                                if run
                                    .read_stack_ranges
                                    .iter()
                                    .any(|&(rs, re)| os < re && rs < oe)
                                {
                                    return false;
                                }
                                if let Some((ts, te)) = run.target_stack_range
                                    && os < te
                                    && ts < oe
                                {
                                    return false;
                                }
                            }
                        }
                        // Reading from the run's stack target ends the run.
                        if let Some((ts, te)) = run.target_stack_range {
                            for i in 0..op.num_input() {
                                let iv = op.get_in(i);
                                if self.space(iv) == "stack" {
                                    let n = self.f.vn(iv);
                                    let is = n.get_offset() as i64;
                                    let ie = is.wrapping_add(i64::from(n.get_size()));
                                    if is < te && ts < ie {
                                        return false;
                                    }
                                }
                            }
                            if let Some((ls, le)) = load_stack
                                && ls < te
                                && ts < le
                            {
                                return false;
                            }
                        } else if code == OpCode::Load && load_stack.is_none() {
                            if let Ok(Some(lp)) = self.place_of(op.get_in(1)) {
                                if self.same_place(&lp, &run.place)
                                    || self
                                        .enclosing(&lp, &run.ty)
                                        .is_some_and(|e| self.same_place(&e, &run.place))
                                {
                                    return false;
                                }
                            } else {
                                return false;
                            }
                        }
                        true
                    });
                }

                if ancestors.is_empty() {
                    if code == OpCode::Store {
                        let info = write_info.map(|(a, s, _, _)| (a, s));
                        mem_writes.push((pos, info));
                    }
                    continue;
                }

                let Some((store_addr_opt, wsize, val, use_op)) = write_info else {
                    continue;
                };

                for (target_place, target_ty, rel_off) in &ancestors {
                    let existing = runs
                        .iter_mut()
                        .find(|r| r.ty == *target_ty && self.same_place(&r.place, target_place));
                    let run = match existing {
                        Some(r) => r,
                        None => {
                            let size = self.size_of(target_ty);
                            if size <= 0 {
                                continue;
                            }
                            let probe = Place::Local {
                                local: u16::MAX,
                                ty: target_ty.clone(),
                            };
                            let Some(leaves) = self.leaves(probe, target_ty) else {
                                continue;
                            };
                            let target_stack_range = self.place_stack_range(target_place);
                            runs.push(Run {
                                place: target_place.clone(),
                                ty: target_ty.clone(),
                                leaves,
                                ops: Vec::new(),
                                covered: vec![false; size as usize],
                                read_highs: HashSet::new(),
                                read_stack_ranges: Vec::new(),
                                target_stack_range,
                            });
                            runs.last_mut().unwrap()
                        }
                    };
                    for k in 0..wsize {
                        if let Some(c) = run.covered.get_mut((*rel_off + k) as usize) {
                            *c = true;
                        }
                    }
                    run.ops.push((o, *rel_off, wsize, val, use_op));
                    if use_op {
                        for i in 0..op.num_input() {
                            collect_vn_reads(
                                self,
                                op.get_in(i),
                                &mut run.read_highs,
                                &mut run.read_stack_ranges,
                            );
                        }
                    } else {
                        collect_vn_reads(
                            self,
                            val,
                            &mut run.read_highs,
                            &mut run.read_stack_ranges,
                        );
                    }
                    if code == OpCode::Store {
                        collect_vn_reads(
                            self,
                            op.get_in(1),
                            &mut run.read_highs,
                            &mut run.read_stack_ranges,
                        );
                    }
                }

                // Check completed runs, preferring the outermost non-settable struct.
                let mut completed_idx: Option<(usize, CoalescedKind)> = None;
                for (ri, run) in runs.iter().enumerate() {
                    if run.ops.len() < 2 {
                        continue;
                    }
                    let whole = run.leaves.iter().all(|(off, _, t)| {
                        (0..self.size_of(t)).all(|k| {
                            run.covered
                                .get((*off + k) as usize)
                                .copied()
                                .unwrap_or(false)
                        })
                    });
                    if !whole {
                        continue;
                    }
                    if run
                        .ops
                        .iter()
                        .any(|(wop, ..)| self.struct_writes.contains_key(wop))
                    {
                        continue;
                    }
                    let mut parts = Vec::with_capacity(run.leaves.len());
                    let mut ok = true;
                    for (leaf_off, _, leaf_ty) in &run.leaves {
                        let w = self.size_of(leaf_ty);
                        let writer = run.ops.iter().rev().find(|&&(_, ro, ws, _, _)| {
                            ro <= *leaf_off && *leaf_off + w <= ro + ws
                        });
                        let Some(&(wop, ro, _, wval, w_use_op)) = writer else {
                            ok = false;
                            break;
                        };
                        let part = if w_use_op {
                            self.part_of_op(self.op(wop), *leaf_off - ro, w)?
                        } else {
                            self.part(wval, *leaf_off - ro, w)?
                        };
                        match part {
                            Some(p) => parts.push(p),
                            None => {
                                ok = false;
                                break;
                            }
                        }
                    }
                    if !ok {
                        continue;
                    }
                    let run_op_positions: HashSet<usize> = run
                        .ops
                        .iter()
                        .filter_map(|&(wop, ..)| op_pos.get(&wop).copied())
                        .collect();
                    let kind = if !parts.is_empty()
                        && parts.iter().all(|p| matches!(p, Part::Const(0, _)))
                    {
                        Some(CoalescedKind::Default)
                    } else if let Some(src) = self.whole_source_of_parts(
                        &run.place,
                        &run.ty,
                        &run.leaves,
                        &parts,
                        &op_pos,
                        &mem_writes,
                        &run_op_positions,
                    )? {
                        Some(CoalescedKind::Copy(src))
                    } else if self.has_accessible_ctor(&run.ty) {
                        Some(CoalescedKind::Fields(parts))
                    } else {
                        None
                    };
                    if let Some(k) = kind {
                        completed_idx = Some((ri, k));
                        break;
                    }
                }

                if let Some((ri, kind)) = completed_idx {
                    let run = runs.remove(ri);
                    let claimed: HashSet<OpId> = run.ops.iter().map(|&(wop, ..)| wop).collect();
                    let last = run.ops.last().unwrap().0;
                    for &(wop, ..) in &run.ops[..run.ops.len() - 1] {
                        self.struct_writes.insert(wop, None);
                    }
                    self.struct_writes.insert(
                        last,
                        Some(CoalescedWrite {
                            place: run.place,
                            ty: run.ty,
                            kind,
                        }),
                    );
                    runs.retain(|r| !r.ops.iter().any(|(wop, ..)| claimed.contains(wop)));
                }
                if code == OpCode::Store {
                    mem_writes.push((pos, Some((store_addr_opt, wsize))));
                }
            }
        }
        Ok(())
    }

    pub(super) fn coalesced_write_inputs(&self, w: &CoalescedWrite, work: &mut Vec<VarnodeId>) {
        fn push_place(p: &Place, work: &mut Vec<VarnodeId>) {
            match p {
                Place::Value { v, .. } | Place::Field { object: v, .. } | Place::Length(v) => {
                    work.push(*v);
                }
                Place::Element { array, index, .. } => {
                    work.push(*array);
                    if let Some(Index::Value(i)) = index {
                        work.push(*i);
                    }
                }
                Place::Inner { outer, .. } => push_place(outer, work),
                _ => {}
            }
        }
        push_place(&w.place, work);
        match &w.kind {
            CoalescedKind::Default => {}
            CoalescedKind::Copy(src) => push_place(src, work),
            CoalescedKind::Fields(parts) => {
                for part in parts {
                    match part {
                        Part::Value(v) => work.push(*v),
                        Part::Place(p) => push_place(p, work),
                        Part::Wide { load, place, .. } => {
                            work.push(*load);
                            push_place(place, work);
                        }
                        Part::Const(..) => {}
                    }
                }
            }
        }
    }

    pub(super) fn emit_coalesced_struct_write(&mut self, w: CoalescedWrite) -> R<()> {
        match w.kind {
            CoalescedKind::Default => self.store_default(&w.place, &w.ty),
            CoalescedKind::Copy(src) => {
                if self.same_place(&src, &w.place) {
                    return Ok(());
                }
                self.store_place(&w.place, |t| t.load_struct(&src, &w.ty))
            }
            CoalescedKind::Fields(parts) => {
                let local = self.fill(&w.ty, &parts)?;
                self.store_place(&w.place, |t| {
                    t.asm.ldloc(local);
                    Ok(())
                })
            }
        }
    }
}
