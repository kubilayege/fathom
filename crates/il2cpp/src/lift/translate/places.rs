//! Places: fields, statics, array elements, stack slots and struct
//! variables an address stands for, and reading and writing them as C#
//! can (through getters, wider access or copies where it cannot name them).

use super::*;

impl<'x, 'e, 'a, 'r> Translator<'x, 'e, 'a, 'r> {
    /// The instance field of `ty` (or a base) at `offset`.
    pub(super) fn instance_field(&self, ty: &Ty, offset: i64) -> Option<(u32, u32, Ty, Ty)> {
        let mut current = match ty {
            Ty::Def { .. } | Ty::GenericInst { .. } | Ty::Primitive(kind::STRING) => ty.clone(),
            _ => return None,
        };
        for _ in 0..32 {
            let def = self.rt.layouts.def_of(&current)?;
            let l = self.rt.layouts.of(&current)?;
            if let Some((i, _, fty)) = l.fields.iter().find(|f| i64::from(f.1) == offset) {
                return Some((def, *i, current.clone(), fty.clone()));
            }
            current = self.rt.layouts.parent(&current)?;
        }
        None
    }

    /// The struct-typed instance field of `ty` whose value covers
    /// `offset` past its start: (owner, field, owner type, field type,
    /// field offset).
    pub(super) fn containing_field(&self, ty: &Ty, offset: i64) -> Option<(u32, u32, Ty, Ty, i64)> {
        let mut current = match ty {
            Ty::Def { .. } | Ty::GenericInst { .. } => ty.clone(),
            _ => return None,
        };
        for _ in 0..32 {
            let def = self.rt.layouts.def_of(&current)?;
            let l = self.rt.layouts.of(&current)?;
            for (i, start, fty) in &l.fields {
                let start = i64::from(*start);
                if self.is_struct(fty) && start < offset && offset < start + self.size_of(fty) {
                    return Some((def, *i, current.clone(), fty.clone(), start));
                }
            }
            current = self.rt.layouts.parent(&current)?;
        }
        None
    }

    /// The instance fields of value type `st`: (definition, field number,
    /// offset in a value, type).
    pub(super) fn struct_fields(&self, st: &Ty) -> Option<(u32, Vec<StructField>)> {
        if !self.is_struct(st) {
            return None;
        }
        let def = self.rt.layouts.def_of(st)?;
        let l = self.rt.layouts.of(st)?;
        let ranges: Vec<(u32, u32)> = l
            .fields
            .iter()
            .map(|(_, offset, ty)| (*offset, self.size_of(ty) as u32))
            .collect();
        // Another way to see fields this assembly can name: `Color32`'s
        // private `rgba` is its four channels.
        let hidden: Vec<u32> = crate::lift::separate_fields(&ranges)
            .filter(|kept| {
                kept.len() < ranges.len()
                    && kept.iter().all(|&k| self.field_visible(def, l.fields[k].0))
            })
            .map_or(Vec::new(), |kept| {
                (0..ranges.len())
                    .filter(|k| !kept.contains(k) && !self.field_visible(def, l.fields[*k].0))
                    .map(|k| l.fields[k].0)
                    .collect()
            });
        // Offsets of a value type's fields count the object header the
        // boxed value has.
        let fields = l
            .fields
            .iter()
            .filter(|f| !hidden.contains(&f.0))
            .map(|(i, offset, ty)| {
                (
                    *i,
                    i64::from(*offset) - self.layout.object_header,
                    ty.clone(),
                )
            })
            .collect();
        Some((def, fields))
    }

    /// The scalar field `offset` bytes into a struct of type `st` kept at
    /// `outer`, through nested structs.
    pub(super) fn inside(&self, outer: Place, st: &Ty, offset: i64) -> Option<Place> {
        let (def, fields) = self.struct_fields(st)?;
        for (i, start, fty) in fields {
            let here = Place::Inner {
                outer: Box::new(outer.clone()),
                owner: def,
                field: i,
                owner_ty: st.clone(),
                ty: fty.clone(),
            };
            if self.is_struct(&fty) {
                if start <= offset && offset < start + self.size_of(&fty) {
                    return self.inside(here, &fty, offset - start);
                }
            } else if start == offset {
                return Some(here);
            }
        }
        None
    }

    /// The outermost field `offset` bytes into a struct of type `st` kept at
    /// `outer`: a struct-typed field starting at `offset` is returned as
    /// itself, not followed to its first field.
    pub(super) fn inside_any(&self, outer: Place, st: &Ty, offset: i64) -> Option<Place> {
        let (def, fields) = self.struct_fields(st)?;
        for (i, start, fty) in fields {
            let here = Place::Inner {
                outer: Box::new(outer.clone()),
                owner: def,
                field: i,
                owner_ty: st.clone(),
                ty: fty.clone(),
            };
            if start == offset {
                return Some(here);
            }
            if self.is_struct(&fty) && start < offset && offset < start + self.size_of(&fty) {
                return self.inside_any(here, &fty, offset - start);
            }
        }
        None
    }

    /// Whether `p` names a field in an `[StructLayout(LayoutKind.Explicit)]`
    /// union where multiple fields share the same byte offset.
    pub(super) fn has_union_siblings(&self, p: &Place) -> bool {
        match p {
            Place::Inner {
                field, owner_ty, ..
            } => {
                let Some((_, fields)) = self.struct_fields(owner_ty) else {
                    return false;
                };
                let Some(off) = fields.iter().find(|f| f.0 == *field).map(|f| f.1) else {
                    return false;
                };
                fields.iter().filter(|f| f.1 == off).count() > 1
            }
            Place::Field {
                field, owner_ty, ..
            } => {
                let Some(l) = self.rt.layouts.of(owner_ty) else {
                    return false;
                };
                let Some(off) = l.fields.iter().find(|f| f.0 == *field).map(|f| f.1) else {
                    return false;
                };
                l.fields.iter().filter(|f| f.1 == off).count() > 1
            }
            _ => false,
        }
    }

    /// For a field in an explicit-layout union with multiple fields at the
    /// same offset, chooses the field matching `want` (by exact type, generic
    /// constraint, or unique assignable reference type) among those of the
    /// access's `size`.
    pub(super) fn disambiguate_union_place(&self, p: Place, want: Option<&Ty>, size: i64) -> Place {
        let own = self.place_ty(&p);
        let pick = |cands: &[(u32, Ty)]| -> Option<(u32, Ty)> {
            if cands.len() <= 1 {
                return None;
            }
            let sized: Vec<(u32, Ty)> = cands
                .iter()
                .filter(|(_, t)| self.size_of(t) == size)
                .cloned()
                .collect();
            let cands = if sized.is_empty() { cands } else { &sized };
            let is_float = |t: &Ty| matches!(t, Ty::Primitive(kind::R4 | kind::R8));
            // One of the right size when nothing says which: a number's.
            let any = || {
                let own_fits = own.as_ref().is_some_and(|t| self.size_of(t) == size);
                if own_fits || sized.is_empty() {
                    return None;
                }
                let float = want.is_some_and(&is_float);
                sized
                    .iter()
                    .find(|(_, t)| is_float(t) == float && !is_ref(t) && !self.is_struct(t))
                    .or(sized.first())
                    .cloned()
            };
            let Some(w) = want else {
                return any();
            };
            if let Some(m) = cands.iter().find(|(_, t)| t == w) {
                return Some(m.clone());
            }
            // Check explicit generic parameter constraints (including interface
            // constraints such as `where T : IRealmObjectBase`).
            if let Some((container, index)) = match *w {
                Ty::Var(n) => self
                    .rt
                    .metadata
                    .type_def(self.owner)
                    .map(|d| (d.generic_container, u32::from(n))),
                Ty::MVar(n) => self
                    .rt
                    .metadata
                    .method(self.method)
                    .map(|m| (m.generic_container, u32::from(n))),
                _ => None,
            } && container != NONE
                && let Some(gc) = self.rt.metadata.generic_container(container)
                && index < u32::from(gc.count)
                && let Some(gp) = self
                    .rt
                    .metadata
                    .generic_parameter(gc.parameter_start + index)
            {
                for c in 0..u32::from(gp.constraint_count) {
                    if let Some(ti) = self
                        .rt
                        .metadata
                        .generic_constraint(u32::from(gp.constraint_start) + c)
                    {
                        let cty = self.rt.registration.ty(ti);
                        if let Some(m) = cands.iter().find(|(_, t)| *t == cty) {
                            return Some(m.clone());
                        }
                    }
                }
            }
            let eff = self
                .generic_param_constraint(w)
                .unwrap_or_else(|| w.clone());
            if let Some(m) = cands.iter().find(|(_, t)| *t == eff) {
                return Some(m.clone());
            }
            if is_ref(&eff) && eff != Ty::Primitive(kind::OBJECT) {
                let mut matches = cands.iter().filter(|(_, t)| {
                    is_ref(t) && (self.assignable_ref(t, &eff) || self.assignable_ref(&eff, t))
                });
                if let Some(first) = matches.next()
                    && matches.next().is_none()
                {
                    return Some(first.clone());
                }
            }
            any()
        };
        match p {
            Place::Inner {
                outer,
                owner,
                field,
                owner_ty,
                ty,
            } => {
                if let Some((_, fields)) = self.struct_fields(&owner_ty)
                    && let Some(off) = fields.iter().find(|f| f.0 == field).map(|f| f.1)
                {
                    let cands: Vec<(u32, Ty)> = fields
                        .into_iter()
                        .filter(|f| f.1 == off)
                        .map(|f| (f.0, f.2))
                        .collect();
                    if let Some((fi, fty)) = pick(&cands) {
                        return Place::Inner {
                            outer,
                            owner,
                            field: fi,
                            owner_ty,
                            ty: fty,
                        };
                    }
                }
                Place::Inner {
                    outer,
                    owner,
                    field,
                    owner_ty,
                    ty,
                }
            }
            Place::Field {
                owner,
                field,
                owner_ty,
                ty,
                object,
            } => {
                if let Some(l) = self.rt.layouts.of(&owner_ty)
                    && let Some(off) = l.fields.iter().find(|f| f.0 == field).map(|f| f.1)
                {
                    let cands: Vec<(u32, Ty)> = l
                        .fields
                        .iter()
                        .filter(|f| f.1 == off)
                        .map(|f| (f.0, f.2.clone()))
                        .collect();
                    if let Some((fi, fty)) = pick(&cands) {
                        return Place::Field {
                            owner,
                            field: fi,
                            owner_ty,
                            ty: fty,
                            object,
                        };
                    }
                }
                Place::Field {
                    owner,
                    field,
                    owner_ty,
                    ty,
                    object,
                }
            }
            other => other,
        }
    }

    /// Where a value-type receiver lives, when it is a `ref` parameter or
    /// an address within an object, a static or an array (a stack slot is
    /// loaded as before).
    pub(super) fn receiver_place(&mut self, v: VarnodeId) -> R<Option<Place>> {
        if let Some(a) = self.byref_arg(v)? {
            let ty = self.sig.params[usize::from(a)].ty.ty.clone();
            return Ok(Some(Place::Pointee { arg: a, ty }));
        }
        Ok(match self.sem(v)? {
            Sem::Addr(a) => match self.place_at_any(a)? {
                Some(Place::Stack(_)) => None,
                p => p,
            },
            _ => None,
        })
    }

    /// `p`, or the field at its start (through nested structs), whose type
    /// is `want`.
    pub(super) fn place_of_type(&self, p: Place, want: &Ty) -> Option<Place> {
        let mut p = p;
        for _ in 0..8 {
            let ty = self.place_ty(&p)?;
            if ty == *want {
                return Some(p);
            }
            let (def, fields) = self.struct_fields(&ty)?;
            let (first, _, fty) = fields.into_iter().find(|f| f.1 == 0)?;
            p = Place::Inner {
                outer: Box::new(p),
                owner: def,
                field: first,
                owner_ty: ty.clone(),
                ty: fty,
            };
        }
        None
    }

    pub(super) fn place_ty(&self, p: &Place) -> Option<Ty> {
        match p {
            Place::Field { ty, .. }
            | Place::Static { ty, .. }
            | Place::Pointee { ty, .. }
            | Place::Inner { ty, .. }
            | Place::Slot { ty, .. }
            | Place::Value { ty, .. }
            | Place::Local { ty, .. }
            | Place::Result { ty }
            | Place::Element { element: ty, .. } => Some(ty.clone()),
            _ => None,
        }
    }

    /// Pushes the address of the struct kept at `p` to read from it: of a
    /// copy its getter returns when this assembly cannot name the field.
    pub(super) fn read_address(&mut self, p: &Place) -> R<()> {
        let (owner, field, owner_ty, ty) = match p {
            Place::Field {
                owner,
                field,
                owner_ty,
                ty,
                ..
            }
            | Place::Inner {
                owner,
                field,
                owner_ty,
                ty,
                ..
            } => (*owner, *field, owner_ty.clone(), ty.clone()),
            Place::Static {
                owner, field, ty, ..
            } => {
                if self.field_visible(*owner, *field) || !self.static_getter_call(*owner, *field) {
                    return self.place_address(p);
                }
                let copy = self.temp(ty);
                self.asm.stloc(copy);
                self.asm.ldloca(copy);
                return Ok(());
            }
            _ => return self.place_address(p),
        };
        let recv_ty = match p {
            Place::Field { object, .. } => self.ty(*object)?,
            _ => None,
        };
        let visible = match p {
            Place::Field { .. } => self.field_visible_on(owner, field, recv_ty.as_ref()),
            _ => self.field_visible(owner, field),
        };
        if visible || self.trivial_getter(owner, field, &owner_ty).is_none() {
            if let Place::Inner { outer, .. } = p {
                self.read_address(outer)?;
                let token = self.field_token(owner, field, &owner_ty)?;
                self.asm.ldflda(token);
                return Ok(());
            }
            return self.place_address(p);
        }
        match p {
            Place::Field { object, .. } => self.load_addr_vn(*object, Some(&owner_ty))?,
            Place::Inner { outer, .. } => self.read_address(outer)?,
            _ => unreachable!(),
        }
        match p {
            Place::Field { .. } => self.getter_call_on(owner, field, &owner_ty, recv_ty.as_ref()),
            _ => self.getter_call(owner, field, &owner_ty),
        };
        let copy = self.temp(&ty);
        self.asm.stloc(copy);
        self.asm.ldloca(copy);
        Ok(())
    }

    /// Pushes the address of a struct kept at `p`.
    pub(super) fn place_address(&mut self, p: &Place) -> R<()> {
        match p.clone() {
            Place::Field {
                owner,
                field,
                owner_ty,
                object,
                ..
            } => {
                let recv_ty = self.ty(object)?;
                self.load_addr_vn(object, Some(&owner_ty))?;
                let token = self.field_token_on(owner, field, &owner_ty, recv_ty.as_ref())?;
                self.asm.ldflda(token);
            }
            Place::Static {
                owner,
                field,
                owner_ty,
                ..
            } => {
                let token = self.field_token(owner, field, &owner_ty)?;
                self.asm.ldsflda(token);
            }
            Place::Element {
                array,
                index,
                constant,
                element,
            } => {
                self.load_addr_vn(array, None)?;
                self.element_index(index, constant)?;
                let token = self.e.type_def_or_ref(&element);
                self.asm.ldelema(token);
            }
            // A struct passed by value lives in the argument itself.
            Place::Pointee { arg, .. } if !self.sig.params[usize::from(arg)].ty.by_ref => {
                self.asm.ldarga(arg)
            }
            Place::Pointee { arg, .. } => self.asm.ldarg(arg),
            Place::Inner {
                outer,
                owner,
                field,
                owner_ty,
                ..
            } => {
                self.place_address(&outer)?;
                let token = self.field_token(owner, field, &owner_ty)?;
                self.asm.ldflda(token);
            }
            Place::Slot { start, ty } => {
                let l = self.struct_slot_local(start, &ty);
                self.asm.ldloca(l);
            }
            Place::Local { local, .. } => self.asm.ldloca(local),
            Place::Result { ty } => {
                let l = self.result_local(&ty);
                self.asm.ldloca(l);
            }
            Place::Value { v, .. } => match self.snaps.get(&v) {
                Some(&l) => self.asm.ldloca(l),
                None => match self.slot_of(v)? {
                    Holder::Arg(a) => self.asm.ldarga(a),
                    Holder::Local(l) => self.asm.ldloca(l),
                },
            },
            _ => fail!("the address of a struct not understood"),
        }
        Ok(())
    }

    /// The struct-typed field of a property (its backing field) that `p`
    /// lies within, below `p` itself.
    pub(super) fn backing_outer(&self, p: &Place) -> Option<Place> {
        let Place::Inner { outer, .. } = p else {
            return None;
        };
        let mut current: &Place = outer;
        loop {
            let (owner, field) = match current {
                Place::Field { owner, field, .. } | Place::Static { owner, field, .. } => {
                    (*owner, *field)
                }
                Place::Inner { owner, field, .. } => (*owner, *field),
                _ => return None,
            };
            if self.is_backing_field(owner, field) || self.only_by_accessors(current) {
                return Some(current.clone());
            }
            match current {
                Place::Inner { outer, .. } => current = outer,
                _ => return None,
            }
        }
    }

    /// Whether this assembly can neither name the instance field `p` is nor
    /// needs to: its type has a getter and a setter for it.
    fn only_by_accessors(&self, p: &Place) -> bool {
        let (Place::Field {
            owner,
            field,
            owner_ty,
            ..
        }
        | Place::Inner {
            owner,
            field,
            owner_ty,
            ..
        }) = p
        else {
            return false;
        };
        !self.field_visible(*owner, *field)
            && self.trivial_getter(*owner, *field, owner_ty).is_some()
            && self.trivial_setter(*owner, *field, owner_ty).is_some()
    }

    pub(super) fn is_backing_field(&self, owner: u32, field: u32) -> bool {
        self.rt
            .metadata
            .type_def(owner)
            .and_then(|d| self.rt.metadata.field(d.field_start + field))
            .is_some_and(|f| f.name.starts_with('<') && f.name.ends_with(">k__BackingField"))
    }

    /// Whether `load_addr_vn(object, ..)` emits `ldarg.0` (`this`).
    fn is_this_receiver(&mut self, object: VarnodeId) -> bool {
        if self.sig.is_static
            || self
                .current
                .is_some_and(|o| self.addr_snaps.contains_key(&(o, object)))
        {
            return false;
        }
        let v = self.resolve_alias(object);
        if self.is_reg_input(v) || matches!(self.stack_param_of(v), Ok(Some(StackParam::Whole(_))))
        {
            return matches!(self.input_arg(v), Ok(Some(0)));
        }
        !self.deferred_vn.contains_key(&v)
            && self.key(v).and_then(|h| self.arg_of_high.get(&h).copied()) == Some(0)
    }

    /// Lets code write the fields `p` goes through: a read-only one
    /// written outside its type's constructors (or on a non-`this` instance
    /// inside an instance constructor) loses `initonly` (C# would not take
    /// the write; IL does, and makes no copy).
    pub(super) fn writable(&mut self, p: &Place) -> R<()> {
        let mut current = p;
        loop {
            let (owner, field, is_static, on_this) = match current {
                Place::Field {
                    owner,
                    field,
                    object,
                    ..
                } => (*owner, *field, false, self.is_this_receiver(*object)),
                Place::Static { owner, field, .. } => (*owner, *field, true, false),
                Place::Inner {
                    owner,
                    field,
                    outer,
                    ..
                } => {
                    let on_this = !self.sig.is_static
                        && matches!(outer.as_ref(), Place::Pointee { arg: 0, .. });
                    self.writable_field(*owner, *field, false, on_this)?;
                    current = outer;
                    continue;
                }
                _ => return Ok(()),
            };
            return self.writable_field(owner, field, is_static, on_this);
        }
    }

    pub(super) fn writable_field(
        &mut self,
        owner: u32,
        field: u32,
        is_static: bool,
        on_this: bool,
    ) -> R<()> {
        let index = self
            .rt
            .metadata
            .type_def(owner)
            .map_or(0, |d| d.field_start)
            + field;
        let attrs = self
            .rt
            .metadata
            .field(index)
            .map_or(0, |f| self.rt.registration.type_use(f.type_index).attrs);
        if attrs & 0x20 == 0 {
            return Ok(());
        }
        let own_constructor = self.owner == owner
            && if is_static {
                self.sig.class_constructor
            } else {
                self.sig.constructor && on_this
            };
        if own_constructor {
            return Ok(());
        }
        let (image, rid) = self.e.layout.fields[index as usize];
        if image != self.e.image {
            if std::env::var_os("FATHOM_LIFT_DEBUG").is_some() {
                let d = self.rt.metadata.type_def(owner);
                let field = self.rt.metadata.field(index).map_or("?", |f| f.name);
                fail!(
                    "a write to a read-only field of another assembly: {}.{field}",
                    d.map_or("?", |d| d.name)
                );
            }
            fail!("a write to a read-only field of another assembly");
        }
        self.e.make_writable(rid);
        Ok(())
    }

    /// Pushes the value kept at `p`.
    pub(super) fn load_place(&mut self, p: &Place) -> R<()> {
        match p.clone() {
            Place::Field {
                owner,
                field,
                owner_ty,
                object,
                ..
            } => {
                let recv_ty = self.ty(object)?;
                self.load_addr_vn(object, Some(&owner_ty))?;
                if !self.getter_call_on(owner, field, &owner_ty, recv_ty.as_ref()) {
                    let token = self.field_token_on(owner, field, &owner_ty, recv_ty.as_ref())?;
                    self.asm.ldfld(token);
                }
            }
            Place::Static {
                owner,
                field,
                owner_ty,
                ..
            } => {
                if self.empty_array_call(owner, field, &owner_ty) {
                    return Ok(());
                }
                if !self.static_getter_call(owner, field) {
                    let token = self.field_token(owner, field, &owner_ty)?;
                    self.asm.ldsfld(token);
                }
            }
            Place::Length(array) => {
                let want = self.ty(array)?;
                self.load_addr_vn(array, want.as_ref())?;
                self.asm.ldlen();
                self.asm.unary(0x69); // conv.i4
            }
            Place::Stack(slot) => {
                let local = self.stack_local(slot, None)?;
                self.asm.ldloc(local);
            }
            Place::Element {
                array,
                index,
                constant,
                element,
            } => {
                self.load_addr_vn(array, None)?;
                self.element_index(index, constant)?;
                let token = self.e.type_def_or_ref(&element);
                self.asm.ldelem(token);
            }
            Place::Pointee { arg, .. } if !self.sig.params[usize::from(arg)].ty.by_ref => {
                self.asm.ldarg(arg)
            }
            Place::Pointee { arg, ty } => {
                self.asm.ldarg(arg);
                let token = self.e.type_def_or_ref(&ty);
                self.asm.ldobj(token);
            }
            Place::Inner {
                outer,
                owner,
                field,
                owner_ty,
                ..
            } => {
                self.read_address(&outer)?;
                if !self.getter_call(owner, field, &owner_ty) {
                    let token = self.field_token(owner, field, &owner_ty)?;
                    self.asm.ldfld(token);
                }
            }
            p @ (Place::Slot { .. }
            | Place::Local { .. }
            | Place::Result { .. }
            | Place::Value { .. }) => {
                let ty = self.place_ty(&p).ok_or("a struct")?;
                self.load_struct(&p, &ty)?;
            }
        }
        Ok(())
    }

    /// Stores what `value` pushes at `p`.
    pub(super) fn store_place(
        &mut self,
        p: &Place,
        value: impl FnOnce(&mut Self) -> R<()>,
    ) -> R<()> {
        let mut value = Some(value);
        self.store_place_dyn(p, &mut |t| match value.take() {
            Some(f) => f(t),
            None => Err("a value pushed twice".into()),
        })
    }

    pub(super) fn store_place_dyn(
        &mut self,
        p: &Place,
        value: &mut dyn FnMut(&mut Self) -> R<()>,
    ) -> R<()> {
        // Through a property's backing field, which C# names only as the
        // property: a copy changed and written back.
        if let Some(backing) = self.backing_outer(p) {
            let ty = self.place_ty(&backing).ok_or("a backing field")?;
            let tmp = self.temp(&ty);
            self.load_struct(&backing, &ty)?;
            self.asm.stloc(tmp);
            let inner = replace_outer(
                p,
                &backing,
                &Place::Local {
                    local: tmp,
                    ty: ty.clone(),
                },
            );
            self.store_place_dyn(&inner, value)?;
            return self.store_place_dyn(&backing, &mut |t| {
                t.asm.ldloc(tmp);
                Ok(())
            });
        }
        self.writable(p)?;
        match p.clone() {
            Place::Field {
                owner,
                field,
                owner_ty,
                object,
                ..
            } => {
                let recv_ty = self.ty(object)?;
                self.load_addr_vn(object, Some(&owner_ty))?;
                value(self)?;
                if !self.setter_call_on(owner, field, &owner_ty, recv_ty.as_ref()) {
                    let token = self.field_token_on(owner, field, &owner_ty, recv_ty.as_ref())?;
                    self.asm.stfld(token);
                }
            }
            Place::Static {
                owner,
                field,
                owner_ty,
                ..
            } => {
                value(self)?;
                let token = self.field_token(owner, field, &owner_ty)?;
                self.asm.stsfld(token);
            }
            Place::Element {
                array,
                index,
                constant,
                element,
            } => {
                self.load_addr_vn(array, None)?;
                self.element_index(index, constant)?;
                value(self)?;
                let token = self.e.type_def_or_ref(&element);
                self.asm.stelem(token);
            }
            Place::Pointee { arg, .. } if !self.sig.params[usize::from(arg)].ty.by_ref => {
                value(self)?;
                self.asm.starg(arg);
            }
            Place::Pointee { arg, ty } => {
                self.asm.ldarg(arg);
                value(self)?;
                let token = self.e.type_def_or_ref(&ty);
                self.asm.stobj(token);
            }
            Place::Inner {
                outer,
                owner,
                field,
                owner_ty,
                ..
            } => {
                self.place_address(&outer)?;
                value(self)?;
                // A method of an `out` parameter's struct cannot run
                // before the parameter is assigned.
                let mut root: &Place = &outer;
                while let Place::Inner { outer, .. } = root {
                    root = outer;
                }
                let out = matches!(root, Place::Pointee { arg, .. }
                    if self.sig.params[usize::from(*arg)].ty.attrs & 2 != 0);
                if out || !self.setter_call(owner, field, &owner_ty) {
                    let token = self.field_token(owner, field, &owner_ty)?;
                    self.asm.stfld(token);
                }
            }
            Place::Slot { start, ty } => {
                let l = self.struct_slot_local(start, &ty);
                value(self)?;
                self.asm.stloc(l);
            }
            Place::Local { local, .. } => {
                value(self)?;
                self.asm.stloc(local);
            }
            Place::Result { ty } => {
                let l = self.result_local(&ty);
                value(self)?;
                self.asm.stloc(l);
            }
            Place::Value { .. } | Place::Length(_) | Place::Stack(_) => {
                fail!("a store to a place not understood")
            }
        }
        Ok(())
    }

    /// The struct-typed static field of class `t` (Il2CppType index) whose
    /// value covers `offset` past its start: (owner, field, owner type,
    /// field type, field offset).
    pub(super) fn containing_static(
        &self,
        ty: &Ty,
        offset: i64,
    ) -> Option<(u32, u32, Ty, Ty, i64)> {
        let Ty::Def { def, .. } = *ty else {
            return None;
        };
        let d = self.rt.metadata.type_def(def)?;
        if d.generic_container != NONE {
            return None;
        }
        for i in 0..u32::from(d.field_count) {
            let field = self.rt.metadata.field(d.field_start + i)?;
            let use_ = self.rt.registration.type_use(field.type_index);
            if use_.attrs & 0x10 == 0 || use_.attrs & 0x40 != 0 || !self.is_struct(&use_.ty) {
                continue;
            }
            let start = i64::from(self.rt.registration.field_offset(def, i)?);
            if start < offset && offset < start + self.size_of(&use_.ty) {
                return Some((def, i, ty.clone(), use_.ty, start));
            }
        }
        None
    }

    pub(super) fn static_field(&self, ty: &Ty, offset: i64) -> Option<(u32, u32, Ty, Ty)> {
        let def_ty;
        let ty = match ty {
            Ty::Primitive(k) => {
                let name = match *k {
                    kind::STRING => "String",
                    kind::OBJECT => "Object",
                    kind::BOOLEAN => "Boolean",
                    kind::CHAR => "Char",
                    kind::I1 => "SByte",
                    kind::U1 => "Byte",
                    kind::I2 => "Int16",
                    kind::U2 => "UInt16",
                    kind::I4 => "Int32",
                    kind::U4 => "UInt32",
                    kind::I8 => "Int64",
                    kind::U8 => "UInt64",
                    kind::R4 => "Single",
                    kind::R8 => "Double",
                    kind::I => "IntPtr",
                    kind::U => "UIntPtr",
                    _ => return None,
                };
                let def = self.rt.library_type(name)?;
                def_ty = Ty::Def {
                    def,
                    value_type: !matches!(*k, kind::STRING | kind::OBJECT),
                };
                &def_ty
            }
            other => other,
        };
        match ty {
            Ty::Def { def, .. } => {
                let d = self.rt.metadata.type_def(*def)?;
                // The registration has no offsets for a generic type's statics.
                if d.generic_container != NONE {
                    return None;
                }
                for i in 0..u32::from(d.field_count) {
                    let field = self.rt.metadata.field(d.field_start + i)?;
                    let use_ = self.rt.registration.type_use(field.type_index);
                    if use_.attrs & 0x10 == 0 || use_.attrs & 0x40 != 0 {
                        continue;
                    }
                    if self.rt.registration.field_offset(*def, i) == Some(offset as i32) {
                        return Some((*def, i, ty.clone(), use_.ty));
                    }
                }
                None
            }
            Ty::GenericInst { def, args, .. } => {
                let d = self.rt.metadata.type_def(*def)?;
                let mut cur = 0i64;
                for i in 0..u32::from(d.field_count) {
                    let field = self.rt.metadata.field(d.field_start + i)?;
                    let use_ = self.rt.registration.type_use(field.type_index);
                    if use_.attrs & 0x10 == 0 || use_.attrs & 0x40 != 0 {
                        continue;
                    }
                    if self.rt.registration.field_offset(*def, i) == Some(-1) {
                        continue;
                    }
                    let fty = subst(&use_.ty, args, &[]);
                    let (size, align) = self.rt.layouts.size_align(&fty)?;
                    let align = i64::from(align.max(1));
                    cur = (cur + align - 1) & !(align - 1);
                    if cur == offset {
                        return Some((*def, i, ty.clone(), fty));
                    }
                    cur += i64::from(size);
                }
                None
            }
            _ => None,
        }
    }

    pub(super) fn place_of(&mut self, ptr: VarnodeId) -> R<Option<Place>> {
        match self.addr_of(ptr)? {
            Some(a) => self.place_at(a),
            None => Ok(None),
        }
    }

    /// The address a pointer value is.
    pub(super) fn addr_of(&mut self, ptr: VarnodeId) -> R<Option<Addr>> {
        let addr = match self.sem(ptr)? {
            Sem::Addr(a) => a,
            Sem::Statics(t) => Addr {
                base: Base::Statics(t),
                offset: 0,
                index: None,
            },
            Sem::Value | Sem::Packed => match self.base_of(ptr)? {
                Some(base @ (Base::Object(_) | Base::ArgPointee(_))) => Addr {
                    base,
                    offset: 0,
                    index: None,
                },
                _ => return Ok(None),
            },
            _ => return Ok(None),
        };
        Ok(Some(addr))
    }

    /// What address `addr` is; a struct-typed field or element is not
    /// followed yet.
    pub(super) fn place_at(&mut self, addr: Addr) -> R<Option<Place>> {
        let place = self.place_at_any(addr)?;
        // A struct's first field shares the struct's address.
        let place = match place {
            Some(
                p @ (Place::Field { .. }
                | Place::Static { .. }
                | Place::Element { .. }
                | Place::Slot { .. }
                | Place::Result { .. }
                | Place::Local { .. }
                | Place::Pointee { .. }
                | Place::Inner { .. }
                | Place::Value { .. }),
            ) if self.place_ty(&p).is_some_and(|t| self.is_struct(&t)) => {
                let t = self.place_ty(&p).unwrap();
                self.inside(p, &t, 0)
            }
            other => other,
        };
        if let Some(
            Place::Field { ty, .. }
            | Place::Static { ty, .. }
            | Place::Element { element: ty, .. }
            | Place::Inner { ty, .. },
        ) = &place
            && self.is_struct(ty)
        {
            fail!("a struct field or element");
        }
        Ok(place)
    }

    pub(super) fn place_at_any(&mut self, addr: Addr) -> R<Option<Place>> {
        Ok(match &addr.base {
            Base::Stack(slot) if addr.index.is_none() => {
                let at = slot.wrapping_add(addr.offset as u64);
                if (at as i64) >= 0 {
                    if let Some((arg, rel)) = self.stack_param_at(at) {
                        let p = &self.sig.params[usize::from(arg)];
                        if !p.ty.by_ref && self.rt.arch.pass(&p.slot) != abi::Pass::Indirect {
                            let ty = p.ty.ty.clone();
                            let base = Place::Pointee {
                                arg,
                                ty: ty.clone(),
                            };
                            return Ok(if rel == 0 {
                                Some(base)
                            } else {
                                self.inside_any(base, &ty, rel as i64)
                            });
                        }
                    }
                    return Ok(None);
                }
                match self.struct_slot_at(at) {
                    Some((start, ty)) if start == at => Some(Place::Slot { start, ty }),
                    Some((start, ty)) => self.inside_any(
                        Place::Slot {
                            start,
                            ty: ty.clone(),
                        },
                        &ty,
                        at.wrapping_sub(start) as i64,
                    ),
                    None if self.is_contested_stack_offset(at)
                        && !self.stack_types.contains_key(&at) =>
                    {
                        None
                    }
                    None => Some(Place::Stack(at)),
                }
            }
            Base::Result if addr.index.is_none() => {
                let ty = self.sig.ret.ty.clone();
                let at = Place::Result { ty: ty.clone() };
                if addr.offset == 0 {
                    Some(at)
                } else {
                    self.inside_any(at, &ty, addr.offset)
                }
            }
            Base::Object(o) => {
                let Some(raw_ty) = self.ty(*o)? else {
                    return Ok(None);
                };
                let ty = self.generic_param_constraint(&raw_ty).unwrap_or(raw_ty);
                match &ty {
                    Ty::SzArray(element) => {
                        let arr_len = self.layout.array_length;
                        let arr_elems = self.layout.array_elements;
                        if addr.offset == arr_len && addr.index.is_none() {
                            Some(Place::Length(*o))
                        } else if addr.offset < arr_elems
                            && let Some((i @ Index::Value(_), scale)) = addr.index
                            && scale == self.element_size(element)
                            && (arr_elems - addr.offset) % scale == 0
                        {
                            // Clang folds the array header into the index
                            // (`v` counting from `arr_elems / size`, say):
                            // `arr + offset + v * size` is element
                            // `v - (arr_elems - offset) / size`.
                            Some(Place::Element {
                                array: *o,
                                index: Some(i),
                                constant: (addr.offset - arr_elems) / scale,
                                element: (**element).clone(),
                            })
                        } else if addr.offset >= arr_elems
                            || matches!(addr.index, Some((Index::Counter(_), _)))
                        {
                            // A pointer stepped from before the element
                            // (from the array itself, say) counts from there.
                            let size = self.element_size(element);
                            let (index, scale) = match addr.index {
                                Some((i, s)) => (Some(i), s),
                                None => (None, size),
                            };
                            if scale != size || size <= 0 {
                                return Ok(None);
                            }
                            let element = (**element).clone();
                            let at = Place::Element {
                                array: *o,
                                index,
                                constant: (addr.offset - arr_elems).div_euclid(size),
                                element: element.clone(),
                            };
                            let rest = (addr.offset - arr_elems).rem_euclid(size);
                            if rest == 0 {
                                Some(at)
                            } else if self.is_struct(&element) {
                                self.inside_any(at, &element, rest)
                            } else {
                                None
                            }
                        } else {
                            None
                        }
                    }
                    _ if addr.index.is_none()
                        && let Some((owner, field, owner_ty, fty, start)) =
                            self.containing_field(&ty, addr.offset) =>
                    {
                        let at = Place::Field {
                            owner,
                            field,
                            owner_ty,
                            ty: fty.clone(),
                            object: *o,
                        };
                        self.inside_any(at, &fty, addr.offset - start)
                    }
                    _ if addr.index.is_none() => {
                        let mut found = self.instance_field(&ty, addr.offset);
                        // A field of a class the code tested the object
                        // for: the same field whichever it is.
                        if found.is_none() && is_ref(&ty) {
                            let mut seen = None;
                            for k in self.tested(*o) {
                                let f =
                                    self.instance_field(&self.rt.registration.ty(k), addr.offset);
                                match (&seen, f) {
                                    (_, None) => {
                                        seen = None;
                                        break;
                                    }
                                    (None, Some(f)) => seen = Some(f),
                                    (Some(s), Some(f)) if (s.0, s.1) == (f.0, f.1) => {}
                                    (Some(_), Some(_)) => {
                                        seen = None;
                                        break;
                                    }
                                }
                            }
                            found = seen;
                        }
                        found.map(|(owner, field, owner_ty, ty)| Place::Field {
                            owner,
                            field,
                            owner_ty,
                            ty,
                            object: *o,
                        })
                    }
                    _ => None,
                }
            }
            Base::ArgPointee(a) if addr.index.is_none() => {
                let ty = self.sig.params[usize::from(*a)].ty.ty.clone();
                let at = Place::Pointee {
                    arg: *a,
                    ty: ty.clone(),
                };
                if self.is_struct(&ty) && addr.offset == 0 {
                    Some(at)
                } else if self.is_struct(&ty) {
                    // A struct method's `this`, or a struct passed by
                    // reference: its fields.
                    self.inside_any(at, &ty, addr.offset)
                } else {
                    (addr.offset == 0).then_some(at)
                }
            }
            Base::Statics(ty) if addr.index.is_none() => {
                match self.static_field(ty, addr.offset) {
                    Some((owner, field, owner_ty, ty)) => Some(Place::Static {
                        owner,
                        field,
                        owner_ty,
                        ty,
                    }),
                    // Inside a static struct.
                    None => self.containing_static(ty, addr.offset).and_then(
                        |(owner, field, owner_ty, ty, start)| {
                            let at = Place::Static {
                                owner,
                                field,
                                owner_ty,
                                ty: ty.clone(),
                            };
                            self.inside_any(at, &ty, addr.offset - start)
                        },
                    ),
                }
            }
            _ => None,
        })
    }

    pub(super) fn element_size(&self, element: &Ty) -> i64 {
        self.size_of(element)
    }

    /// Emits `System.Array.Empty<T>()` when inlined code reads the internal
    /// `System.EmptyArray<T>.Value` backing field.
    fn empty_array_call(&mut self, owner: u32, field: u32, owner_ty: &Ty) -> bool {
        let Ty::GenericInst { args, .. } = owner_ty else {
            return false;
        };
        let [elem] = args.as_slice() else {
            return false;
        };
        let Some(d) = self.rt.metadata.type_def(owner) else {
            return false;
        };
        if d.namespace != "System" || d.name != "EmptyArray`1" {
            return false;
        }
        if !self
            .rt
            .metadata
            .field(d.field_start + field)
            .is_some_and(|f| f.name == "Value")
        {
            return false;
        }
        let Some(empty) = self.rt.library_method("Array", "Empty", &[]) else {
            return false;
        };
        let spec = crate::registration::MethodSpec {
            method: empty,
            class_args: Vec::new(),
            method_args: vec![elem.clone()],
        };
        let token = self.method_token(empty, Some(&spec));
        self.asm.call(token, false, 0, true);
        true
    }

    /// Whether type `def` (and every enclosing type) is visible from another
    /// assembly.
    fn type_visible_external(&self, mut def: u32) -> bool {
        for _ in 0..16 {
            let Some(d) = self.rt.metadata.type_def(def) else {
                return false;
            };
            let outer = self.e.layout.enclosing.get(def as usize).copied();
            match d.flags & 7 {
                1 => return true, // Public top-level
                2 => {}           // NestedPublic: check enclosing
                4 | 7 if outer.is_some_and(|o| o != NONE && self.derives_from(o)) => {}
                _ => return false,
            }
            match outer {
                Some(o) if o != NONE => def = o,
                _ => return false,
            }
        }
        false
    }

    /// Whether same-image type `def` (and all of its enclosing nested types)
    /// is accessible from `self.owner`.
    pub(super) fn type_accessible_same_image(&self, mut def: u32) -> bool {
        let mut self_chain = [NONE; 16];
        let mut len = 0;
        let mut cur = self.owner;
        while len < 16 {
            self_chain[len] = cur;
            len += 1;
            match self.e.layout.enclosing.get(cur as usize) {
                Some(&outer) if outer != NONE => cur = outer,
                _ => break,
            }
        }
        for _ in 0..16 {
            let outer = self
                .e
                .layout
                .enclosing
                .get(def as usize)
                .copied()
                .unwrap_or(NONE);
            if outer == NONE {
                return true;
            }
            if self_chain[..len].contains(&outer) {
                return true;
            }
            let (_, type_rid) = self.e.layout.types[def as usize];
            let flags = self
                .e
                .builder
                .get(Token::new(TableId::TypeDef, type_rid), 0)
                & 7;
            match flags {
                2 | 5 | 7 => {}
                4 if self.derives_from(outer) => {}
                _ => return false,
            }
            def = outer;
        }
        false
    }

    /// Whether code of the method's type may use a member of `owner` with
    /// access `access` (the low three bits of its flags).
    pub(super) fn accessible(&self, owner: u32, access: u32) -> bool {
        let mut current = self.owner;
        for _ in 0..16 {
            if current == owner {
                return true;
            }
            match self.e.layout.enclosing.get(current as usize) {
                Some(&outer) if outer != NONE => current = outer,
                _ => break,
            }
        }
        let same_image = self.e.layout.types[owner as usize].0 == self.e.image;
        if same_image {
            if !self.type_accessible_same_image(owner) {
                return false;
            }
        } else if !self.type_visible_external(owner) {
            return false;
        }
        match access {
            6 => true,
            3 | 5 => same_image || access == 5 && self.derives_from(owner),
            4 => self.derives_from(owner),
            _ => false,
        }
    }

    /// Whether `sub` derives from `base` (strictly).
    fn type_derives_from(&self, mut sub: u32, base: u32) -> bool {
        for _ in 0..64 {
            let Some(d) = self.rt.metadata.type_def(sub) else {
                break;
            };
            if d.parent == NONE {
                break;
            }
            match self.rt.registration.ty(d.parent) {
                Ty::Def { def, .. } | Ty::GenericInst { def, .. } => {
                    if def == base {
                        return true;
                    }
                    sub = def;
                }
                _ => break,
            }
        }
        false
    }

    pub(super) fn derives_from(&self, owner: u32) -> bool {
        let mut enclosing = self.owner;
        for _ in 0..16 {
            if self.type_derives_from(enclosing, owner) {
                return true;
            }
            match self.e.layout.enclosing.get(enclosing as usize) {
                Some(&outer) if outer != NONE => enclosing = outer,
                _ => break,
            }
        }
        false
    }

    /// Whether an instance member of `owner` with `access` may be named on a
    /// receiver of static type `receiver` (enforcing C# CS1540 for `protected`
    /// members: the receiver must be the accessing derived class or a subtype).
    pub(super) fn instance_accessible(
        &self,
        owner: u32,
        access: u32,
        receiver: Option<&Ty>,
    ) -> bool {
        if !self.accessible(owner, access) {
            return false;
        }
        let same_image = self.e.layout.types[owner as usize].0 == self.e.image;
        // CS1540 applies only when access depends on `protected` (`Family`,
        // `FamANDAssem`, or cross-assembly `FamORAssem`).
        let needs_family = access == 4 || access == 2 || (access == 5 && !same_image);
        if !needs_family {
            return true;
        }
        // Inside `owner` itself (or a type nested in `owner`), any receiver of
        // `owner` or a subtype is allowed.
        let mut cur = self.owner;
        for _ in 0..16 {
            if cur == owner {
                return true;
            }
            match self.e.layout.enclosing.get(cur as usize) {
                Some(&outer) if outer != NONE => cur = outer,
                _ => break,
            }
        }
        let recv_def = receiver.and_then(|t| {
            let eff = self
                .generic_param_constraint(t)
                .unwrap_or_else(|| t.clone());
            self.rt.layouts.def_of(&eff)
        });
        let Some(recv_def) = recv_def else {
            return false;
        };
        let mut enclosing = self.owner;
        for _ in 0..16 {
            if self.type_derives_from(enclosing, owner)
                && (recv_def == enclosing || self.type_derives_from(recv_def, enclosing))
            {
                return true;
            }
            match self.e.layout.enclosing.get(enclosing as usize) {
                Some(&outer) if outer != NONE => enclosing = outer,
                _ => break,
            }
        }
        false
    }

    /// Reads instance field `field` of `owner` through the getter that
    /// returns it, when this assembly cannot name the field (the object or
    /// the struct's address pushed): whether it did.
    pub(super) fn getter_call(&mut self, owner: u32, field: u32, owner_ty: &Ty) -> bool {
        self.getter_call_impl(owner, field, owner_ty, None, false)
    }

    pub(super) fn getter_call_on(
        &mut self,
        owner: u32,
        field: u32,
        owner_ty: &Ty,
        receiver: Option<&Ty>,
    ) -> bool {
        self.getter_call_impl(owner, field, owner_ty, receiver, true)
    }

    fn getter_call_impl(
        &mut self,
        owner: u32,
        field: u32,
        owner_ty: &Ty,
        receiver: Option<&Ty>,
        check_receiver: bool,
    ) -> bool {
        let visible = if check_receiver {
            self.field_visible_on(owner, field, receiver)
        } else {
            self.field_visible(owner, field)
        };
        if visible && !(owner != self.owner && self.is_backing_field(owner, field)) {
            return false;
        }
        let Some(getter) = self.trivial_getter(owner, field, owner_ty) else {
            return false;
        };
        let spec = match owner_ty {
            Ty::GenericInst { args, .. } => Some(crate::registration::MethodSpec {
                method: getter,
                class_args: args.clone(),
                method_args: Vec::new(),
            }),
            _ => None,
        };
        let token = self.method_token(getter, spec.as_ref());
        self.asm.call(token, false, 1, true);
        true
    }

    /// A getter of `owner` whose whole code returns instance field
    /// `field`, to read a field this assembly cannot name through: the
    /// code had the getter inlined. Only one no virtual call can replace.
    pub(super) fn trivial_getter(&self, owner: u32, field: u32, owner_ty: &Ty) -> Option<u32> {
        self.accessor(owner, field, owner_ty, false)
    }

    /// A setter of `owner` whose whole code stores its value in instance
    /// field `field`.
    pub(super) fn trivial_setter(&self, owner: u32, field: u32, owner_ty: &Ty) -> Option<u32> {
        self.accessor(owner, field, owner_ty, true)
    }

    /// The registers a value of `ty` kept `offset` into memory travels
    /// in, from the first argument register on: (float register, register
    /// number, offset, size) for each, sorted.
    fn value_registers(
        &self,
        ty: &Ty,
        offset: i64,
        first: u32,
    ) -> Option<Vec<(bool, u32, i64, i32)>> {
        let size = self.size_of(ty);
        let p = self.layout.ptr_size;
        let pass = if first == 0 {
            self.passes_ret(ty)
        } else {
            self.passes(ty)
        };
        let mut expected: Vec<(bool, u32, i64, i32)> = match pass {
            abi::Pass::Int => vec![(false, first, offset, size as i32)],
            abi::Pass::Float => vec![(true, 0, offset, size as i32)],
            abi::Pass::Floats(n) => {
                let member = size / i64::from(n);
                (0..n)
                    .map(|k| (true, k, offset + i64::from(k) * member, member as i32))
                    .collect()
            }
            abi::Pass::Ints(n) => (0..n)
                .map(|k| {
                    let at = i64::from(k) * p;
                    (false, first + k, offset + at, (size - at).min(p) as i32)
                })
                .collect(),
            abi::Pass::Indirect | abi::Pass::None => return None,
        };
        expected.sort_unstable();
        Some(expected)
    }

    /// The code of method `mi` of a class with type arguments `class` (a
    /// generic class's has code per instance, references sharing one).
    pub(super) fn code_of(&self, mi: u32, class: &[Ty]) -> Option<u64> {
        if class.is_empty() {
            return self.rt.method_addresses.get(&mi).copied();
        }
        self.rt.instance_method_code(mi, class)
    }

    /// A public non-virtual accessor of instance field `field` of `owner`
    /// whose whole code returns it, or with `setter` stores its value in
    /// it. Accessors whose code is the same do the same, so the first
    /// serves.
    fn accessor(&self, owner: u32, field: u32, owner_ty: &Ty, setter: bool) -> Option<u32> {
        let d = self.rt.metadata.type_def(owner)?;
        // A generic class's instance as itself when given as its definition.
        let instance = match owner_ty {
            Ty::GenericInst { def, .. } if *def == owner => owner_ty.clone(),
            _ => Ty::Def {
                def: owner,
                value_type: d.is_value_type(),
            },
        };
        let class = match &instance {
            Ty::GenericInst { args, .. } => args.clone(),
            _ => Vec::new(),
        };
        let (mut offset, field_ty) = self
            .rt
            .layouts
            .of(&instance)?
            .fields
            .iter()
            .find(|f| f.0 == field)
            .map(|(_, o, t)| (i64::from(*o), t.clone()))?;
        // A struct's method gets the address of the value, which has no
        // object header.
        if d.is_value_type() {
            offset -= self.layout.object_header;
        }
        let declared =
            self.rt
                .registration
                .ty(self.rt.metadata.field(d.field_start + field)?.type_index);
        // The value's registers: returned, or passed after the object.
        let expected = self.value_registers(&field_ty, offset, u32::from(setter));
        let is_wb = |target: u64| self.rt.helper(target) == Some(Helper::WriteBarrier);
        let void = Ty::Primitive(kind::VOID);
        // A large struct is copied to the caller's memory.
        if expected.is_none()
            && !setter
            && matches!(self.passes_ret(&field_ty), abi::Pass::Indirect)
        {
            let whole = (offset, self.size_of(&field_ty));
            for mi in d.method_start..d.method_start + u32::from(d.method_count) {
                let m = self.rt.metadata.method(mi)?;
                if m.flags & 0x10 == 0
                    && (m.flags & 0x40 == 0 || m.flags & 0x20 != 0)
                    && m.parameter_count == 0
                    && self.rt.registration.ty(m.return_type) == declared
                    && self.accessible(owner, u32::from(m.flags & 7))
                    && let Some(address) = self.code_of(mi, &class)
                    && self.rt.getter_copies(address) == Some(whole)
                {
                    return Some(mi);
                }
            }
        }
        if let Some(expected) = expected {
            for mi in d.method_start..d.method_start + u32::from(d.method_count) {
                let m = self.rt.metadata.method(mi)?;
                let shape = if setter {
                    m.parameter_count == 1
                        && self.rt.registration.ty(m.return_type) == void
                        && self
                            .rt
                            .metadata
                            .parameter(m.parameter_start)
                            .is_some_and(|p| self.rt.registration.ty(p.type_index) == declared)
                } else {
                    m.parameter_count == 0 && self.rt.registration.ty(m.return_type) == declared
                };
                if m.flags & 0x10 != 0
                    || (m.flags & 0x40 != 0 && m.flags & 0x20 == 0)
                    || !self.accessible(owner, u32::from(m.flags & 7))
                    || !shape
                {
                    continue;
                }
                if let Some(address) = self.code_of(mi, &class) {
                    let found = if setter {
                        self.rt.arch.setter_stores(self.rt.image, address, &is_wb)
                    } else {
                        self.rt.getter_loads(address)
                    };
                    if found.as_ref() == Some(&expected) {
                        return Some(mi);
                    }
                    continue;
                }
                // When this concrete instantiation of a generic class method was
                // inlined away (or only a fully-shared body exists, e.g.
                // `List<__Il2CppFullySharedGenericAny>.get_Count`), verify the
                // accessor against another compiled instantiation's layout.
                if !class.is_empty()
                    && let Some((rep_args, rep_addr)) = self.rt.generic_class_method_rep.get(&mi)
                {
                    let rep_declared = crate::lift::layout::subst(&declared, rep_args, &[]);
                    if self.rt.fully_shared.contains(rep_addr)
                        && self.rt.is_fully_shared_type(&rep_declared)
                    {
                        continue;
                    }
                    let rep_inst = Ty::GenericInst {
                        def: owner,
                        value_type: d.is_value_type(),
                        args: rep_args.clone(),
                    };
                    let Some((mut rep_offset, rep_field_ty)) = self
                        .rt
                        .layouts
                        .of(&rep_inst)
                        .and_then(|l| l.fields.iter().find(|f| f.0 == field).cloned())
                        .map(|(_, o, t)| (i64::from(o), t))
                    else {
                        continue;
                    };
                    if d.is_value_type() {
                        rep_offset -= self.layout.object_header;
                    }
                    let Some(rep_expected) =
                        self.value_registers(&rep_field_ty, rep_offset, u32::from(setter))
                    else {
                        continue;
                    };
                    let found = if setter {
                        self.rt.arch.setter_stores(self.rt.image, *rep_addr, &is_wb)
                    } else {
                        self.rt.getter_loads(*rep_addr)
                    };
                    if found.as_ref() == Some(&rep_expected) {
                        return Some(mi);
                    }
                }
            }
        }
        // Standard ECMA-335 BCL struct getters that are frequently fully
        // inlined, only compiled as fully-shared code, or return large (>16B)
        // generic value types via indirect sret.
        if !setter {
            let fname = self.rt.metadata.field(d.field_start + field)?.name;
            let enclosing = self
                .e
                .layout
                .enclosing
                .get(owner as usize)
                .copied()
                .filter(|&e| e != NONE)
                .and_then(|e| self.rt.metadata.type_def(e));
            let target_name = if d.namespace == "System" && d.name == "Nullable`1" {
                match fname {
                    "hasValue" | "has_value" => Some("get_HasValue"),
                    "value" => Some("GetValueOrDefault"),
                    _ => None,
                }
            } else if d.namespace == "System.Collections.Generic" && d.name == "KeyValuePair`2" {
                match fname {
                    "key" => Some("get_Key"),
                    "value" => Some("get_Value"),
                    _ => None,
                }
            } else if d.name == "Enumerator"
                && enclosing.is_some_and(|enc| {
                    enc.namespace == "System.Collections.Generic"
                        && matches!(enc.name, "List`1" | "Dictionary`2")
                })
            {
                match fname {
                    "_current" | "current" => Some("get_Current"),
                    _ => None,
                }
            } else {
                None
            };
            if let Some(target_name) = target_name {
                for mi in d.method_start..d.method_start + u32::from(d.method_count) {
                    let m = self.rt.metadata.method(mi)?;
                    if m.name == target_name
                        && m.flags & 0x10 == 0
                        && m.parameter_count == 0
                        && self.rt.registration.ty(m.return_type) == declared
                        && self.accessible(owner, u32::from(m.flags & 7))
                    {
                        return Some(mi);
                    }
                }
            }
        }
        None
    }

    /// A public static getter of `owner` whose whole code (but for
    /// initialising its metadata and the class) returns static field
    /// `field`, to read a field this assembly cannot name through.
    pub(super) fn static_getter(&self, owner: u32, field: u32) -> Option<u32> {
        let d = self.rt.metadata.type_def(owner)?;
        if d.generic_container != NONE {
            return None;
        }
        let declared =
            self.rt
                .registration
                .ty(self.rt.metadata.field(d.field_start + field)?.type_index);
        let offset = i64::from(self.rt.registration.field_offset(owner, field)?);
        let expected = self.value_registers(&declared, offset, 0);
        let whole = (offset, self.size_of(&declared));
        if expected.is_none() && !matches!(self.passes_ret(&declared), abi::Pass::Indirect) {
            return None;
        }
        let follow = |global: u64| {
            let target = self.rt.image.pointer(global)?;
            self.rt.usage(target).is_some().then_some(target)
        };
        for mi in d.method_start..d.method_start + u32::from(d.method_count) {
            let m = self.rt.metadata.method(mi)?;
            let ret_ty = self.rt.registration.ty(m.return_type);
            let compatible = ret_ty == declared
                || matches!(
                    (&declared, &ret_ty),
                    (
                        Ty::Def {
                            def: d_decl,
                            value_type: false,
                        },
                        Ty::Def {
                            def: d_ret,
                            value_type: false,
                        }
                    ) if self.derives(*d_decl, *d_ret)
                );
            if m.flags & 0x10 == 0
                || m.parameter_count != 0
                || !self.accessible(owner, u32::from(m.flags & 7))
                || !compatible
            {
                continue;
            }
            let Some(&address) = self.rt.method_addresses.get(&mi) else {
                continue;
            };
            let Some(getter) = self.rt.arch.static_getter(
                self.rt.image,
                address,
                self.layout.static_fields,
                &follow,
            ) else {
                continue;
            };
            let class_of = |var: u64| match self.rt.usage(var) {
                Some(Usage::Class(t)) => Some(self.rt.class_type(t)),
                _ => None,
            };
            let this_class =
                |var: u64| matches!(class_of(var), Some(Ty::Def { def, .. }) if def == owner);
            // Calls that initialise its metadata (given the variable's
            // address) or the class.
            let calls_fit = getter.calls.iter().all(|&(target, var, is_class)| {
                if is_class {
                    this_class(var) && self.rt.helper(target) == Some(Helper::ClassInit)
                } else {
                    matches!(
                        self.rt.helper(target),
                        None | Some(Helper::MetadataInit | Helper::MetadataInitInline)
                    ) && !self.rt.methods.contains_key(&target)
                }
            });
            let fits = match &expected {
                Some(e) => getter.copied.is_none() && getter.loads == *e,
                None => getter.copied == Some(whole),
            };
            if this_class(getter.class) && calls_fit && fits {
                return Some(mi);
            }
        }
        None
    }

    /// Reads static field `field` of `owner` through the getter that
    /// returns it, when this assembly cannot name the field: whether it
    /// did.
    pub(super) fn static_getter_call(&mut self, owner: u32, field: u32) -> bool {
        if self.field_visible(owner, field) {
            return false;
        }
        let Some(getter) = self.static_getter(owner, field) else {
            return false;
        };
        let token = self.method_token(getter, None);
        self.asm.call(token, false, 0, true);
        true
    }

    /// Writes instance field `field` of `owner` through the setter that
    /// stores it, when this assembly cannot name the field (the object or
    /// the struct's address and the value pushed): whether it did.
    pub(super) fn setter_call(&mut self, owner: u32, field: u32, owner_ty: &Ty) -> bool {
        self.setter_call_impl(owner, field, owner_ty, None, false)
    }

    pub(super) fn setter_call_on(
        &mut self,
        owner: u32,
        field: u32,
        owner_ty: &Ty,
        receiver: Option<&Ty>,
    ) -> bool {
        self.setter_call_impl(owner, field, owner_ty, receiver, true)
    }

    fn setter_call_impl(
        &mut self,
        owner: u32,
        field: u32,
        owner_ty: &Ty,
        receiver: Option<&Ty>,
        check_receiver: bool,
    ) -> bool {
        let visible = if check_receiver {
            self.field_visible_on(owner, field, receiver)
        } else {
            self.field_visible(owner, field)
        };
        if visible && !(owner != self.owner && self.is_backing_field(owner, field)) {
            return false;
        }
        let Some(setter) = self.trivial_setter(owner, field, owner_ty) else {
            return false;
        };
        let spec = match owner_ty {
            Ty::GenericInst { args, .. } => Some(crate::registration::MethodSpec {
                method: setter,
                class_args: args.clone(),
                method_args: Vec::new(),
            }),
            _ => None,
        };
        let token = self.method_token(setter, spec.as_ref());
        self.asm.call(token, false, 2, false);
        true
    }

    /// Whether this assembly can name instance field `field` of `owner`.
    pub(super) fn field_visible(&self, owner: u32, field: u32) -> bool {
        let index = self
            .rt
            .metadata
            .type_def(owner)
            .map_or(0, |d| d.field_start)
            + field;
        let access = self.rt.metadata.field(index).map_or(6, |f| {
            u32::from(self.rt.registration.type_use(f.type_index).attrs) & 7
        });
        self.accessible(owner, access) || self.e.layout.fields[index as usize].0 == self.e.image
    }

    pub(super) fn field_visible_on(&self, owner: u32, field: u32, receiver: Option<&Ty>) -> bool {
        let index = self
            .rt
            .metadata
            .type_def(owner)
            .map_or(0, |d| d.field_start)
            + field;
        let access = self.rt.metadata.field(index).map_or(6, |f| {
            u32::from(self.rt.registration.type_use(f.type_index).attrs) & 7
        });
        self.instance_accessible(owner, access, receiver)
            || self.e.layout.fields[index as usize].0 == self.e.image
    }

    pub(super) fn field_token(&mut self, owner: u32, field: u32, owner_ty: &Ty) -> R<Token> {
        self.field_token_impl(owner, field, owner_ty, None, false)
    }

    pub(super) fn field_token_on(
        &mut self,
        owner: u32,
        field: u32,
        owner_ty: &Ty,
        receiver: Option<&Ty>,
    ) -> R<Token> {
        self.field_token_impl(owner, field, owner_ty, receiver, true)
    }

    fn field_token_impl(
        &mut self,
        owner: u32,
        field: u32,
        owner_ty: &Ty,
        receiver: Option<&Ty>,
        check_receiver: bool,
    ) -> R<Token> {
        let index = self
            .rt
            .metadata
            .type_def(owner)
            .map_or(0, |d| d.field_start)
            + field;
        let access = self.rt.metadata.field(index).map_or(6, |f| {
            u32::from(self.rt.registration.type_use(f.type_index).attrs) & 7
        });
        let ok = if check_receiver {
            self.instance_accessible(owner, access, receiver)
        } else {
            self.accessible(owner, access)
        };
        if !ok {
            let (image, rid) = self.e.layout.fields[index as usize];
            if image != self.e.image {
                if std::env::var_os("FATHOM_LIFT_DEBUG").is_some() {
                    let d = self.rt.metadata.type_def(owner);
                    let field = self.rt.metadata.field(index).map_or("?", |f| f.name);
                    fail!(
                        "inlined code uses a private field of another assembly: {}.{field}",
                        d.map_or("?", |d| d.name)
                    );
                }
                fail!("inlined code uses a private field of another assembly");
            }
            self.widen_type(&Ty::Def {
                def: owner,
                value_type: false,
            });
            self.e.widen_field(rid);
            // The field's type must be as visible as the field now is.
            if let Some(field_ty) = self
                .rt
                .metadata
                .field(index)
                .map(|f| self.rt.registration.ty(f.type_index))
            {
                self.widen_type(&field_ty);
            }
            // A field-like event's field: C# names it as the event, so the
            // event's accessors widen too.
            if let Some(name) = self.rt.metadata.field(index).map(|f| f.name)
                && let Some(d) = self.rt.metadata.type_def(owner)
            {
                for e in d.event_start..d.event_start + u32::from(d.event_count) {
                    if let Some(event) = self.rt.metadata.event(e)
                        && event.name == name
                    {
                        for accessor in [event.add, event.remove] {
                            if accessor < u32::from(d.method_count) {
                                self.widen_method(d.method_start + accessor)?;
                            }
                        }
                    }
                }
            }
            // An auto-property's backing field: its accessors too, which
            // code naming the property uses once the field is folded away.
            if let Some(name) = self.rt.metadata.field(index).map(|f| f.name)
                && let Some(property) = name
                    .strip_prefix('<')
                    .and_then(|n| n.strip_suffix(">k__BackingField"))
                && let Some(d) = self.rt.metadata.type_def(owner)
            {
                for m in d.method_start..d.method_start + u32::from(d.method_count) {
                    let accessor = self.rt.metadata.method(m).is_some_and(|mm| {
                        mm.name
                            .strip_prefix("get_")
                            .or_else(|| mm.name.strip_prefix("set_"))
                            == Some(property)
                    });
                    if accessor {
                        self.widen_method(m)?;
                    }
                }
            }
        }
        let parent = match owner_ty {
            Ty::GenericInst { .. } => Some(self.e.type_def_or_ref(owner_ty)),
            _ => None,
        };
        Ok(self.e.field_ref(owner, index, parent))
    }

    /// Loads an address base or index varnode, using a pre-clobber snapshot
    /// planned for the current op when its high variable was overwritten
    /// between the address-building op and this consumer.
    pub(super) fn load_addr_vn(&mut self, v: VarnodeId, want: Option<&Ty>) -> R<()> {
        if let Some(&l) = self.current.and_then(|o| self.addr_snaps.get(&(o, v))) {
            self.asm.ldloc(l);
            if let Some(lt) = self.local_types.get(&l).cloned() {
                return self.downcast_from(&lt, want);
            }
            return self.downcast(v, want);
        }
        self.load(v, want)
    }

    /// Walks back from an address expression `addr_vn` through pure address /
    /// linear-index ops to find the active ops that directly read `target`.
    fn find_addr_src_ops(
        &self,
        addr_vn: VarnodeId,
        target: VarnodeId,
        op_loc: &HashMap<OpId, (i32, usize)>,
    ) -> Vec<OpId> {
        let mut out = Vec::new();
        let mut stack = vec![addr_vn];
        let mut seen = HashSet::default();
        while let Some(v) = stack.pop() {
            if v == target || !seen.insert(v) {
                continue;
            }
            let Some(def_id) = self.f.vn(v).get_def() else {
                continue;
            };
            let op = self.op(def_id);
            if !matches!(
                op.code(),
                OpCode::Ptrsub
                    | OpCode::Ptradd
                    | OpCode::IntAdd
                    | OpCode::IntOr
                    | OpCode::Copy
                    | OpCode::Cast
                    | OpCode::IntMult
                    | OpCode::IntLeft
                    | OpCode::IntSext
                    | OpCode::IntZext
            ) {
                continue;
            }
            for i in 0..op.num_input() {
                let inp = op.get_in(i);
                if inp == target {
                    if op_loc.contains_key(&def_id) && !out.contains(&def_id) {
                        out.push(def_id);
                    }
                } else if !self.f.vn(inp).is_constant() {
                    stack.push(inp);
                }
            }
        }
        out
    }

    /// Detects `Sem::Addr` inputs (`Base::Object(u)` or `Index::Value(u)`)
    /// whose high variable is overwritten between the address/scale op that
    /// read `u` and the load/store/call that consumes the address (e.g. Clang
    /// scheduling `i++` between `off = i * 4` and `arr[off] = v`), and plans
    /// pre-clobber snapshots into temp locals.
    pub(super) fn plan_addr_snapshots(
        &mut self,
        order: &[i32],
        by_block: &std::collections::BTreeMap<i32, Vec<OpId>>,
        successors: &HashMap<i32, Vec<i32>>,
    ) -> R<()> {
        let empty_ops: Vec<OpId> = Vec::new();
        let empty_blocks: Vec<i32> = Vec::new();
        let emitted: HashSet<i32> = order.iter().copied().collect();
        let mut block_ops: HashMap<i32, Vec<OpId>> = HashMap::default();
        let mut op_loc: HashMap<OpId, (i32, usize)> = HashMap::default();
        let mut preds: HashMap<i32, Vec<i32>> = HashMap::default();
        for &b in order {
            let mut active = Vec::new();
            for &o in by_block.get(&b).unwrap_or(&empty_ops) {
                if !self.dropped.contains(&o) {
                    op_loc.insert(o, (b, active.len()));
                    active.push(o);
                }
            }
            block_ops.insert(b, active);
            for &s in successors.get(&b).unwrap_or(&empty_blocks) {
                if emitted.contains(&s) {
                    preds.entry(s).or_default().push(b);
                }
            }
        }

        let is_clobber_op = |this: &Self, co: OpId, h: u32, u: VarnodeId| -> bool {
            let cop = this.op(co);
            let Some(w) = cop.get_out() else {
                return false;
            };
            if w == u {
                return false;
            }
            let same_var = this.key(w) == Some(h)
                || (this.space(u) == "stack"
                    && this.space(w) == "stack"
                    && this.f.vn(w).get_offset() == this.f.vn(u).get_offset());
            if !same_var {
                return false;
            }
            match cop.code() {
                OpCode::Indirect if !this.folded_stack_store(cop) => false,
                OpCode::Copy | OpCode::Cast if cop.get_in(0) == u => false,
                OpCode::Multiequal => true,
                OpCode::Call | OpCode::Callind => true,
                _ => {
                    this.space(w) == "stack"
                        || (!this.coalesced_dead.contains(&w) && this.is_needed(w))
                }
            }
        };

        let clobbered_between =
            |this: &Self, o_src: OpId, o_use: OpId, h: u32, u: VarnodeId| -> bool {
                let Some(&(b_src, pos_src)) = op_loc.get(&o_src) else {
                    return false;
                };
                let Some(&(b_use, pos_use)) = op_loc.get(&o_use) else {
                    return false;
                };
                let def_op = this.f.vn(u).get_def();
                let def_block = def_op.and_then(|d| op_loc.get(&d).map(|&(b, _)| b));
                if b_src == b_use && pos_src < pos_use {
                    let ops = &block_ops[&b_src];
                    for &co in &ops[pos_src + 1..pos_use] {
                        if Some(co) == def_op {
                            return false;
                        }
                        if is_clobber_op(this, co, h, u) {
                            return true;
                        }
                    }
                    return false;
                }
                // Cross-block: find blocks that can reach `b_use` without crossing
                // past `def_block`.
                let mut can_reach = HashSet::default();
                let mut bw = vec![b_use];
                can_reach.insert(b_use);
                while let Some(cur) = bw.pop() {
                    if Some(cur) == def_block && cur != b_use {
                        continue;
                    }
                    for &p in preds.get(&cur).unwrap_or(&empty_blocks) {
                        if can_reach.insert(p) {
                            bw.push(p);
                        }
                    }
                }
                // Check tail of `b_src` after `pos_src`.
                for &co in &block_ops[&b_src][pos_src + 1..] {
                    if Some(co) == def_op {
                        return false;
                    }
                    if is_clobber_op(this, co, h, u) {
                        return true;
                    }
                }
                let mut seen = HashSet::default();
                let mut fw = Vec::new();
                for &s in successors.get(&b_src).unwrap_or(&empty_blocks) {
                    if can_reach.contains(&s) && seen.insert(s) {
                        fw.push(s);
                    }
                }
                while let Some(cur) = fw.pop() {
                    let ops = &block_ops[&cur];
                    if cur == b_use {
                        for &co in &ops[..pos_use] {
                            if Some(co) == def_op {
                                break;
                            }
                            if is_clobber_op(this, co, h, u) {
                                return true;
                            }
                        }
                        continue;
                    }
                    let mut hit_def = false;
                    for &co in ops {
                        if Some(co) == def_op {
                            hit_def = true;
                            break;
                        }
                        if is_clobber_op(this, co, h, u) {
                            return true;
                        }
                    }
                    if !hit_def {
                        for &s in successors.get(&cur).unwrap_or(&empty_blocks) {
                            if can_reach.contains(&s) && seen.insert(s) {
                                fw.push(s);
                            }
                        }
                    }
                }
                false
            };

        let mut snap_local_for_vn: HashMap<VarnodeId, u16> = HashMap::default();
        for &b in order {
            let ops = block_ops.get(&b).cloned().unwrap_or_default();
            for o_use in ops {
                let op = self.op(o_use);
                let mut addr_inputs: Vec<VarnodeId> = Vec::new();
                if let Some((_, receiver)) = self.synthetic_calls.get(&o_use) {
                    addr_inputs.push(*receiver);
                } else if let Some(ec) = self.ext_calls.get(&o_use) {
                    self.ext_call_inputs(ec, &mut addr_inputs);
                } else if let Some(cw_opt) = self.struct_writes.get(&o_use) {
                    if cw_opt.is_some() && op.code() == OpCode::Store && op.num_input() >= 2 {
                        addr_inputs.push(op.get_in(1));
                    }
                } else if let Some((_, args)) =
                    self.plans.get(&o_use).or(self.base_plans.get(&o_use))
                {
                    addr_inputs.extend(args.iter().copied());
                } else {
                    match op.code() {
                        OpCode::Load if op.num_input() >= 2 => {
                            if op.get_out().is_some_and(|v| self.is_needed(v)) {
                                addr_inputs.push(op.get_in(1));
                            }
                        }
                        OpCode::Store if op.num_input() >= 2 => {
                            addr_inputs.push(op.get_in(1));
                        }
                        OpCode::Call => {
                            let helper = self.rt.helper(self.target(op));
                            if helper != Some(Helper::WriteBarrier)
                                && !self.is_metadata_init(op)?
                                && self.upkeep(op)?.is_none()
                            {
                                for i in 1..op.num_input() {
                                    if !self.dead_args.contains(&(o_use, i)) {
                                        addr_inputs.push(op.get_in(i));
                                    }
                                }
                            }
                        }
                        OpCode::Callind => {
                            for i in 1..op.num_input() {
                                if !self.dead_args.contains(&(o_use, i)) {
                                    addr_inputs.push(op.get_in(i));
                                }
                            }
                        }
                        _ => {}
                    }
                }

                for addr_vn in addr_inputs {
                    let Ok(Sem::Addr(ref a)) = self.sem(addr_vn) else {
                        continue;
                    };
                    let mut candidates: Vec<VarnodeId> = Vec::new();
                    if let Base::Object(u) = a.base {
                        candidates.push(u);
                    }
                    if let Some((Index::Value(u), _)) = a.index {
                        candidates.push(u);
                    }
                    for u in candidates {
                        if self.f.vn(u).is_constant()
                            || !self.reassigned(u)
                            || self.sem(u).ok() != Some(Sem::Value)
                        {
                            continue;
                        }
                        let Some(h) = self.key(u) else {
                            continue;
                        };
                        let src_ops = self.find_addr_src_ops(addr_vn, u, &op_loc);
                        if src_ops.is_empty() {
                            continue;
                        }
                        if !src_ops
                            .iter()
                            .any(|&o_src| clobbered_between(self, o_src, o_use, h, u))
                        {
                            continue;
                        }
                        let snap_l = if let Some(&l) = snap_local_for_vn.get(&u) {
                            l
                        } else {
                            let snap_ty = match self.holder_of(u)? {
                                Holder::Arg(a) => {
                                    let p = &self.sig.params[usize::from(a)];
                                    if !p.ty.by_ref {
                                        p.ty.ty.clone()
                                    } else {
                                        int_ty(self.f.vn(u).get_size())
                                    }
                                }
                                Holder::Local(l) => self
                                    .local_types
                                    .get(&l)
                                    .cloned()
                                    .unwrap_or_else(|| int_ty(self.f.vn(u).get_size())),
                            };
                            if self.is_struct(&snap_ty) {
                                continue;
                            }
                            let l = self.temp(&snap_ty);
                            snap_local_for_vn.insert(u, l);
                            l
                        };
                        self.addr_snaps.insert((o_use, u), snap_l);
                        self.addr_snap_vns.insert(u);
                        for o_src in src_ops {
                            let list = self.addr_snap_ops.entry(o_src).or_default();
                            if !list.contains(&(u, snap_l)) {
                                list.push((u, snap_l));
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }
}
