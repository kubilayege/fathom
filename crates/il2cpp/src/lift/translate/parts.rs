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
            // A struct of one field is that field.
            Sem::Value => {
                let size = i64::from(self.f.vn(v).get_size());
                self.struct_value(v)?.is_some() && self.part(v, 0, size)?.is_none()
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
        let ty = if self.is_reg_input(v) {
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
    fn leaf(&self, outer: Place, ty: &Ty, offset: i64, size: i64) -> Option<Part> {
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
        if self.sem(v)? == Sem::Value && self.struct_value(v)?.as_ref() == Some(ty) {
            return Ok(StructOf::Whole);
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

    /// A new local of struct type `ty` with its fields set to `parts`.
    pub(super) fn fill(&mut self, ty: &Ty, parts: &[Part]) -> R<u16> {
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
        // private ones of another assembly) given all its bytes: a copy of
        // a value of it.
        if a.offset == 0
            && i64::from(n.get_size()) == self.size_of(&ty)
            && matches!(op.code(), OpCode::Copy | OpCode::Indirect)
            && !self.fields_settable(&ty)
        {
            let value = op.get_in(0);
            return self.store_place(
                &Place::Slot {
                    start,
                    ty: ty.clone(),
                },
                |t| t.load(value, Some(&ty)),
            );
        }
        match op.code() {
            OpCode::Copy | OpCode::Indirect => self.store_fields(&a, op.get_in(0)),
            _ => self.store_fields_of(&a, out, Some(op)),
        }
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

    /// Whether `v` is zero: a constant, or bytes put together from zeros.
    fn is_zero(&self, v: VarnodeId) -> bool {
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
}
