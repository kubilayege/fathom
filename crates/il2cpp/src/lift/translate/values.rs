//! What p-code values stand for: their meaning ([`Sem`]) and their C#
//! types, and the address arithmetic behind both.

use super::tables::RodataTable;
use super::*;

impl<'x, 'e, 'a, 'r> Translator<'x, 'e, 'a, 'r> {
    pub(super) fn sem(&mut self, v: VarnodeId) -> R<Sem> {
        if let Some(s) = self.sem_overrides.get(&v) {
            return Ok(s.clone());
        }
        if let Some(s) = self.sem_memo.get(&v) {
            return Ok(s.clone());
        }
        self.within_budget()?;
        if !self.in_progress.insert(v) {
            return Ok(Sem::Value);
        }
        let result = self.compute_sem(v);
        self.in_progress.remove(&v);
        let s = result?;
        self.sem_memo.insert(v, s.clone());
        Ok(s)
    }

    pub(super) fn compute_sem(&mut self, v: VarnodeId) -> R<Sem> {
        if self
            .eh
            .as_ref()
            .is_some_and(|eh| eh.catch_ex_loads.contains_key(&v))
        {
            return Ok(Sem::Value);
        }
        if self.eh.is_none() && !self.eh_sites.is_empty() && self.is_caught_exception(v) {
            return Ok(Sem::Value);
        }
        // A stepped pointer read after its step: the counter has stepped too.
        if let Some(h) = self.induction_step.get(&v)
            && let Some(ind) = self.inductions.get(h)
        {
            return Ok(Sem::Addr(Addr {
                base: ind.base.clone(),
                offset: ind.offset,
                index: Some((Index::Counter(*h), ind.step)),
            }));
        }
        let n = self.f.vn(v);
        if n.is_constant() {
            return Ok(Sem::Value);
        }
        if self.space(v) == "ram" {
            let address = n.get_offset();
            if let Some(u) = self.rt.usage(address) {
                return Ok(Sem::Usage(u));
            }
            // A GOT slot holding a usage variable's address.
            if i64::from(n.get_size()) == self.layout.ptr_size
                && let Some(target) = self.rt.image.pointer(address)
                && self.rt.usage(target).is_some()
            {
                return Ok(Sem::UsageAddr(target));
            }
            // A base library class the runtime keeps, read straight from
            // `il2cpp_defaults` (one linked image, as on iOS).
            if i64::from(n.get_size()) == self.layout.ptr_size
                && let Some(offset) = self.rt.defaults.and_then(|d| address.checked_sub(d))
                && let Some(d) = self
                    .rt
                    .default_class(offset as i64)
                    .and_then(|k| self.e.layout.primitives.get(&k))
                    .and_then(|&d| self.rt.metadata.type_def(d))
            {
                return Ok(Sem::Usage(Usage::Class(d.byval_type)));
            }
            return Ok(Sem::Global(address));
        }
        if let Some(sp) = self.stack_param_of(v)? {
            return Ok(match sp {
                StackParam::Part { .. } => Sem::Packed,
                StackParam::MethodInfo => Sem::MethodInfo,
                StackParam::Whole(a)
                    if !self.sig.params[usize::from(a)].ty.by_ref
                        && self.rt.arch.pass(&self.sig.params[usize::from(a)].slot)
                            == abi::Pass::Indirect =>
                {
                    Sem::Addr(Addr {
                        base: Base::ArgPointee(a),
                        offset: 0,
                        index: None,
                    })
                }
                StackParam::Whole(_) => Sem::Value,
            });
        }
        if self.space(v) == "stack" && self.struct_slot_for_vn(v).is_some() {
            return Ok(Sem::Packed);
        }
        if self.merged_results.contains_key(&v) {
            return Ok(Sem::Value);
        }
        if self.is_reg_input(v) {
            // The memory for a struct result, which the caller passes.
            if self.register(v).as_deref() == Some(self.rt.arch.result_address_register())
                && self.returns_indirect()
            {
                return Ok(Sem::Addr(Addr {
                    base: Base::Result,
                    offset: 0,
                    index: None,
                }));
            }
            return Ok(match self.input_arg(v)? {
                // A struct too big for registers: the address of the
                // caller's copy.
                Some(a)
                    if !self.sig.params[usize::from(a)].ty.by_ref
                        && self.rt.arch.pass(&self.sig.params[usize::from(a)].slot)
                            == abi::Pass::Indirect =>
                {
                    Sem::Addr(Addr {
                        base: Base::ArgPointee(a),
                        offset: 0,
                        index: None,
                    })
                }
                Some(_) => Sem::Value,
                None => Sem::MethodInfo,
            });
        }
        let Some(op) = self.def(v) else {
            return Ok(Sem::Value);
        };
        let input = |i: i32| op.get_in(i);
        // Bytes of a struct moved, shifted or put together in registers
        // (or Ghidra's entry-block Subpiece unpack of an incoming stack struct
        // parameter; local stack variables keep what they are given).
        let in_register = matches!(self.space(v).as_str(), "register" | "unique" | "join")
            || (op.code() == OpCode::Subpiece
                && self.space(v) == "stack"
                && (n.get_offset() as i64) >= 0);
        match op.code() {
            OpCode::Piece
                if self.space(v) == "stack"
                    && !self.stack_range_has_types(n.get_offset(), n.get_size()) =>
            {
                return Ok(Sem::Packed);
            }
            _ if !in_register => {}
            OpCode::Piece => return Ok(Sem::Packed),
            // A vector of one value in every lane.
            OpCode::Callother if matches!(self.userop(op).as_str(), "NEON_fmov" | "NEON_dup") => {
                return Ok(Sem::Packed);
            }
            OpCode::Copy
            | OpCode::Cast
            | OpCode::Subpiece
            | OpCode::IntZext
            | OpCode::IntRight
            | OpCode::IntSright
            | OpCode::IntLeft
            | OpCode::IntOr
            | OpCode::IntXor
            | OpCode::IntAnd
            | OpCode::Indirect => {
                // Wider than any number, or in several registers: a
                // struct's bytes.
                if op.code() != OpCode::Indirect && (n.get_size() > 8 || self.space(v) == "join") {
                    return Ok(Sem::Packed);
                }
                for i in 0..op.num_input() {
                    if op.code() == OpCode::Indirect && i > 0 {
                        break;
                    }
                    if self.structy(input(i))? {
                        return Ok(Sem::Packed);
                    }
                }
            }
            _ => {}
        }
        // A slot of an outlined `finally`'s frame, which holds the address of
        // a local for as long as the frame is used.
        if (self.splices.is_some_and(|s| !s.is_empty()) || !self.unread_records.is_empty())
            && matches!(
                op.code(),
                OpCode::Multiequal | OpCode::Indirect | OpCode::Subpiece
            )
            && self.space(v) == "stack"
            && i64::from(self.f.vn(v).get_size()) == self.layout.ptr_size
            && let Some(eh_parse::Invariant::StackAddr(at)) = self.invariant_behind(v)
        {
            return Ok(Sem::Addr(Addr {
                base: Base::Stack(at),
                offset: 0,
                index: None,
            }));
        }
        Ok(match op.code() {
            // A register a call clobbers holds nothing.
            OpCode::Indirect if self.f.vn(input(0)).is_constant() => Sem::Ignore,
            // A stack slot modified across a call (e.g. passed by `ref`) no
            // longer holds its previous compile-time constant or literal.
            OpCode::Indirect if self.space(v) == "stack" && !self.folded_stack_store(op) => {
                Sem::Value
            }
            OpCode::Copy | OpCode::Cast | OpCode::Indirect => match self.sem(input(0))? {
                Sem::Value => Sem::Value,
                // Nor does one written right before it (the runtime's own
                // functions, such as a write barrier, leave it alone).
                Sem::Usage(Usage::String(_))
                    if op.code() == OpCode::Indirect
                        && self.space(v) == "stack"
                        && self.passed_managed(op) =>
                {
                    Sem::Value
                }
                other => other,
            },
            OpCode::Multiequal => {
                let h = self.key(v);
                if let Some(ind) = h.and_then(|h| self.inductions.get(&h).cloned()) {
                    return Ok(Sem::Addr(Addr {
                        base: ind.base,
                        offset: ind.offset,
                        index: Some((Index::Counter(h.unwrap()), ind.step)),
                    }));
                }
                // Cold-throw tail merging: multiple branches each allocate
                // `object_new(T)` and merge into one block that runs `T..ctor`
                // and throws. When every non-self-loop input is an
                // unconstructed `Sem::Uninit(T)` of the same class (never
                // passed to a call before this merge), the merge itself is
                // `Sem::Uninit(T)`.
                if let Some(merge_op) = self.f.vn(v).get_def()
                    && op.num_input() > 0
                {
                    let mut uninit_ty: Option<Ty> = None;
                    let mut all_uninit = true;
                    for i in 0..op.num_input() {
                        let x = input(i);
                        let mut cur = x;
                        let mut self_loop = false;
                        for _ in 0..16 {
                            if cur == v {
                                self_loop = true;
                                break;
                            }
                            match self.def(cur) {
                                Some(d)
                                    if matches!(
                                        d.code(),
                                        OpCode::Copy | OpCode::Cast | OpCode::Indirect
                                    ) =>
                                {
                                    cur = d.get_in(0);
                                }
                                _ => break,
                            }
                        }
                        if self_loop {
                            continue;
                        }
                        match self.sem(x)? {
                            Sem::Uninit(ty) if self.uninit_input_unconstructed(x, merge_op) => {
                                match &uninit_ty {
                                    None => uninit_ty = Some(ty),
                                    Some(prev) if *prev == ty => {}
                                    Some(_) => {
                                        all_uninit = false;
                                        break;
                                    }
                                }
                            }
                            _ => {
                                all_uninit = false;
                                break;
                            }
                        }
                    }
                    if all_uninit && let Some(ty) = uninit_ty {
                        return Ok(Sem::Uninit(ty));
                    }
                }
                // Every path must bring the same kind of thing; a loop may
                // only carry it along unchanged.
                let mut kind: Option<Sem> = None;
                let mut plain = Vec::new();
                let mut all_string_addrs = op.num_input() > 0;
                let mut has_string_addr = false;
                let merge = self.f.vn(v).get_def();
                for i in 0..op.num_input() {
                    let x = input(i);
                    if merge.is_some_and(|m| self.dead_ways.contains(&(m, i))) {
                        continue;
                    }
                    let sx = self.sem(x)?;
                    let same_var =
                        self.space(x) != "ram" && self.def(x).is_some() && self.key(x) == h;
                    if same_var {
                        match &sx {
                            Sem::UsageAddr(at)
                                if matches!(self.rt.usage(*at), Some(Usage::String(_))) =>
                            {
                                has_string_addr = true;
                            }
                            Sem::StringAddr => {
                                has_string_addr = true;
                            }
                            _ => all_string_addrs = false,
                        }
                    } else {
                        all_string_addrs = false;
                    }
                    match sx {
                        Sem::Value => plain.push(x),
                        // A string literal, constructed object, or all-zero
                        // packed struct (`default(T)`) produced in a
                        // predecessor block for this merged variable merges
                        // with values of the same variable.
                        Sem::Usage(Usage::String(_)) | Sem::Uninit(_)
                            if self.space(x) != "ram"
                                && self.def(x).is_some()
                                && self.key(x) == h =>
                        {
                            plain.push(x)
                        }
                        Sem::Packed
                            if (self.is_zero(x)
                                || self.whole_stack_struct(x).is_some()
                                || ((self.space(x) != "stack"
                                    || self.struct_slot_for_vn(x).is_none())
                                    && self.is_scalar_packed(x)?)
                                || (self.space(x) == "stack"
                                    && self.struct_slot_for_vn(x).is_some()
                                    && self.struct_slot_for_vn(v).is_none()
                                    && self.is_visible_scalar_packed(x)?))
                                && self.space(x) != "ram"
                                && self.def(x).is_some()
                                && self.key(x) == h =>
                        {
                            plain.push(x)
                        }
                        s => match &kind {
                            None => kind = Some(s),
                            Some(Sem::Mixed(_)) => {}
                            Some(_) if matches!(s, Sem::Mixed(_)) => kind = Some(s),
                            Some(k) if *k == s => {}
                            // Registers holding nothing C# reads, whatever
                            // they held, merge into nothing.
                            Some(
                                Sem::MethodInfo
                                | Sem::Ignore
                                | Sem::Global(_)
                                | Sem::ClassField {
                                    of: ClassOf::Type(_),
                                    ..
                                },
                            ) if matches!(
                                s,
                                Sem::MethodInfo
                                    | Sem::Ignore
                                    | Sem::Global(_)
                                    | Sem::ClassField {
                                        of: ClassOf::Type(_),
                                        ..
                                    }
                            ) =>
                            {
                                kind = Some(Sem::Ignore)
                            }
                            Some(_) => {
                                kind = Some(Sem::Mixed(
                                    "a merge of different addresses or classes".into(),
                                ))
                            }
                        },
                    }
                }
                if all_string_addrs && has_string_addr {
                    return Ok(Sem::StringAddr);
                }
                match kind {
                    None => Sem::Value,
                    // Never read as values: a use as one fails on its own.
                    Some(k @ (Sem::MethodInfo | Sem::Ignore | Sem::Global(_) | Sem::Mixed(_))) => k,
                    Some(k) => {
                        for x in plain {
                            if !self.carries(x, v, &k)?
                                && !(k == Sem::Packed && self.sem(x)? == Sem::Packed)
                            {
                                return Ok(Sem::Mixed(format!("a merge of a value with {k:?}")));
                            }
                        }
                        k
                    }
                }
            }
            OpCode::IntOr if self.address(v)?.is_some() => Sem::Addr(self.address(v)?.unwrap()),
            OpCode::IntAdd | OpCode::Ptradd | OpCode::Ptrsub => match self.address(v)? {
                Some(a) => Sem::Addr(a),
                None if op.code() == OpCode::IntAdd
                    && (self.structy(input(0))? || self.structy(input(1))?) =>
                {
                    Sem::Packed
                }
                None => Sem::Value,
            },
            OpCode::Load => {
                let ptr = input(1);
                if let Some(c) = self.constant(ptr)
                    && let Some(u) = self.rt.usage(c)
                {
                    return Ok(Sem::Usage(u));
                }
                if matches!(self.rodata_table(op), Some(RodataTable::Strings { .. })) {
                    return Ok(Sem::StringAddr);
                }
                match self.sem(ptr)? {
                    Sem::UsageAddr(at) => Sem::Usage(self.rt.usage(at).ok_or("usage")?),
                    Sem::StringAddr | Sem::PlaceAddr(_) => Sem::Value,
                    Sem::Rgctx => self.rgctx_entry(0)?,
                    Sem::SpecRgctx(s) => self.spec_rgctx_entry(s, 0)?,
                    Sem::ClassRgctx => self.class_rgctx_entry(0)?,
                    Sem::SpecClassRgctx(ty) => self.spec_class_rgctx_entry(&ty, 0)?,
                    Sem::RgctxMethod(spec) => Sem::RgctxFn(spec),
                    Sem::Usage(Usage::MethodSpec(s)) => match self.rt.registration.method_spec(s) {
                        Some(spec) => Sem::RgctxFn(spec),
                        None => Sem::Ignore,
                    },
                    Sem::GenericVirtual {
                        object,
                        spec,
                        method: true,
                    } => Sem::GenericVirtual {
                        object,
                        spec,
                        method: false,
                    },
                    Sem::Value | Sem::Uninit(_) | Sem::Packed if self.is_object(ptr)? => {
                        Sem::Klass(ptr)
                    }
                    Sem::Value if self.byref_arg(ptr)?.is_some() => {
                        let a = Addr {
                            base: Base::ArgPointee(self.byref_arg(ptr)?.unwrap()),
                            offset: 0,
                            index: None,
                        };
                        if self.wider_than_field(&a, n.get_size())? {
                            Sem::Wide(a)
                        } else {
                            Sem::Value
                        }
                    }
                    Sem::Statics(t) => {
                        let a = Addr {
                            base: Base::Statics(t),
                            offset: 0,
                            index: None,
                        };
                        if self.wider_than_field(&a, n.get_size())? {
                            Sem::Wide(a)
                        } else {
                            Sem::Value
                        }
                    }
                    Sem::Addr(a) if self.wider_than_field(&a, n.get_size())? => Sem::Wide(a),
                    Sem::Addr(a)
                        if self.place_at(a.clone())?.is_none()
                            && self.is_padding(&a, i64::from(n.get_size()))? =>
                    {
                        Sem::Ignore
                    }
                    Sem::Addr(a)
                        if a.index.is_none()
                            && let Some(ty) = self.named_class(&a.base)
                            && a.offset == self.layout.class_fields() =>
                    {
                        Sem::ClassFields(ty)
                    }
                    Sem::Addr(a)
                        if a.index.is_none()
                            && let Some(ty) = self.named_class(&a.base)
                            && a.offset == self.layout.stack_slot_size() =>
                    {
                        Sem::TypeSize(ty)
                    }
                    Sem::Addr(a) => match (&a.base, a.index) {
                        (Base::Object(o), None) if a.offset == 0 => Sem::Klass(*o),
                        (Base::Klass(o), None) if a.offset >= self.layout.vtable => {
                            let delta = a.offset - self.layout.vtable;
                            Sem::VSlot {
                                object: *o,
                                slot: delta / self.layout.vtable_entry,
                                method: delta % self.layout.vtable_entry == self.layout.ptr_size,
                                interface: None,
                            }
                        }
                        // The invoke data the object's class has for an
                        // interface method.
                        (
                            Base::Interface {
                                object,
                                interface,
                                slot,
                            },
                            None,
                        ) if a.offset == 0 || a.offset == self.layout.ptr_size => Sem::VSlot {
                            object: *object,
                            slot: *slot,
                            method: a.offset == self.layout.ptr_size,
                            interface: Some(*interface),
                        },
                        (Base::Klass(o), None)
                            if a.offset == self.layout.static_fields + self.layout.ptr_size
                                && !self.class_rgctx.is_empty()
                                && !self.sig.is_static
                                && self.input_arg(self.root(*o)).ok().flatten() == Some(0) =>
                        {
                            Sem::ClassRgctx
                        }
                        (Base::Klass(o), None)
                            if a.offset == self.layout.static_fields + self.layout.ptr_size =>
                        {
                            if let Ok(Some(ty @ Ty::GenericInst { .. })) = self.ty(*o) {
                                Sem::SpecClassRgctx(ty)
                            } else {
                                Sem::ClassField {
                                    of: ClassOf::Object(*o),
                                    offset: a.offset,
                                }
                            }
                        }
                        (Base::Klass(o), None) => Sem::ClassField {
                            of: ClassOf::Object(*o),
                            offset: a.offset,
                        },
                        (Base::Class(t), None) if a.offset == self.layout.static_fields => {
                            Sem::Statics(self.rt.registration.ty(*t))
                        }
                        (Base::Class(t), None)
                            if a.offset == self.layout.static_fields + self.layout.ptr_size =>
                        {
                            let ty = self.rt.registration.ty(*t);
                            if matches!(ty, Ty::GenericInst { .. }) {
                                Sem::SpecClassRgctx(ty)
                            } else {
                                Sem::ClassField {
                                    of: ClassOf::Type(*t),
                                    offset: a.offset,
                                }
                            }
                        }
                        (Base::Class(t), None) => Sem::ClassField {
                            of: ClassOf::Type(*t),
                            offset: a.offset,
                        },
                        (Base::Class(_), _) => Sem::Ignore,
                        (Base::ClassTy(ty), None) if a.offset == self.layout.static_fields => {
                            Sem::Statics(ty.clone())
                        }
                        (Base::ClassTy(ty), None)
                            if a.offset == self.layout.static_fields + self.layout.ptr_size
                                && matches!(ty, Ty::GenericInst { .. }) =>
                        {
                            Sem::SpecClassRgctx(ty.clone())
                        }
                        (Base::ClassTy(_), _) => Sem::Ignore,
                        (Base::MethodClass(s), None) if a.offset == self.layout.static_fields => {
                            match self.method_spec_owner_ty(*s) {
                                Some(ty) => Sem::Statics(ty),
                                None => Sem::Ignore,
                            }
                        }
                        (Base::MethodClass(s), None)
                            if a.offset == self.layout.static_fields + self.layout.ptr_size =>
                        {
                            match self.method_spec_owner_ty(*s) {
                                Some(ty @ Ty::GenericInst { .. }) => Sem::SpecClassRgctx(ty),
                                _ => Sem::Ignore,
                            }
                        }
                        (Base::MethodClass(_), _) => Sem::Ignore,
                        (Base::MethodInfo, None) if a.offset == self.layout.method_klass => {
                            Sem::MethodOwnerClass
                        }
                        (Base::MethodInfo, None) if a.offset == self.layout.method_rgctx => {
                            Sem::Rgctx
                        }
                        (Base::MethodOwnerClass, None)
                            if a.offset == self.layout.static_fields + self.layout.ptr_size
                                && !self.class_rgctx.is_empty() =>
                        {
                            Sem::ClassRgctx
                        }
                        (Base::MethodOwnerClass, None) => Sem::Ignore,
                        (Base::MethodSpec(s), None)
                            if a.offset == 0
                                || (self.layout.has_virtual_method_pointer
                                    && a.offset == self.layout.ptr_size) =>
                        {
                            match self.rt.registration.method_spec(*s) {
                                Some(spec) => Sem::RgctxFn(spec),
                                None => Sem::Ignore,
                            }
                        }
                        (Base::MethodSpec(s), None) if a.offset == self.layout.method_klass => {
                            Sem::MethodClass(*s)
                        }
                        (Base::MethodSpec(s), None) if a.offset == self.layout.method_slot => {
                            Sem::MethodSlot(*s)
                        }
                        (Base::MethodSpec(s), None) if a.offset == self.layout.method_rgctx => {
                            Sem::SpecRgctx(*s)
                        }
                        (Base::MethodDef(m), None) if a.offset == self.layout.method_klass => {
                            match self
                                .e
                                .layout
                                .method_owner
                                .get(*m as usize)
                                .and_then(|&d| self.rt.metadata.type_def(d))
                            {
                                Some(d) => Sem::Usage(Usage::Class(d.byval_type)),
                                None => Sem::Ignore,
                            }
                        }
                        (Base::MethodDef(_), None) if a.offset == self.layout.method_rgctx => {
                            Sem::Ignore
                        }
                        (Base::GenericVirtual { object, spec }, None)
                            if a.offset == 0
                                || (self.layout.has_virtual_method_pointer
                                    && a.offset == self.layout.ptr_size) =>
                        {
                            Sem::GenericVirtual {
                                object: *object,
                                spec: *spec,
                                method: false,
                            }
                        }
                        // An entry of the runtime generic context: what
                        // the generic definition's code names by type
                        // parameter.
                        (Base::Rgctx, None)
                            if a.offset % self.layout.ptr_size == 0 && a.offset >= 0 =>
                        {
                            self.rgctx_entry((a.offset / self.layout.ptr_size) as usize)?
                        }
                        (Base::SpecRgctx(s), None)
                            if a.offset % self.layout.ptr_size == 0 && a.offset >= 0 =>
                        {
                            self.spec_rgctx_entry(*s, (a.offset / self.layout.ptr_size) as usize)?
                        }
                        (Base::ClassRgctx, None)
                            if a.offset % self.layout.ptr_size == 0 && a.offset >= 0 =>
                        {
                            self.class_rgctx_entry((a.offset / self.layout.ptr_size) as usize)?
                        }
                        (Base::SpecClassRgctx(ty), None)
                            if a.offset % self.layout.ptr_size == 0 && a.offset >= 0 =>
                        {
                            self.spec_class_rgctx_entry(
                                ty,
                                (a.offset / self.layout.ptr_size) as usize,
                            )?
                        }
                        (Base::RgctxMethod(spec), None)
                            if a.offset == 0
                                || (self.layout.has_virtual_method_pointer
                                    && a.offset == self.layout.ptr_size) =>
                        {
                            Sem::RgctxFn(spec.clone())
                        }
                        // A base library class the runtime keeps.
                        (Base::Defaults, None) => {
                            match self
                                .rt
                                .default_class(a.offset)
                                .and_then(|k| self.e.layout.primitives.get(&k))
                                .and_then(|&d| self.rt.metadata.type_def(d))
                            {
                                Some(d) => Sem::Usage(Usage::Class(d.byval_type)),
                                None => Sem::Ignore,
                            }
                        }
                        (Base::ClassTable(o, _), Some((Index::Value(x), scale)))
                            if scale == self.layout.ptr_size
                                && a.offset == -self.layout.ptr_size =>
                        {
                            match self.sem(x)? {
                                Sem::ClassField {
                                    of: ClassOf::Type(t),
                                    ..
                                } => Sem::Ancestor {
                                    object: *o,
                                    class: t,
                                },
                                _ => Sem::Value,
                            }
                        }
                        _ => Sem::Value,
                    },
                    Sem::Usage(Usage::Class(t)) => {
                        let _ = t;
                        Sem::Ignore
                    }
                    _ => Sem::Value,
                }
            }
            // A class's byte field or MethodInfo's 16-bit slot widened for indexing.
            OpCode::IntZext | OpCode::IntSext => match self.sem(input(0))? {
                s @ (Sem::ClassField { .. } | Sem::MethodSlot(_) | Sem::TypeSize(_)) => s,
                _ => Sem::Value,
            },
            OpCode::Call if matches!(self.upkeep(op)?, Some(Some(_))) => {
                let Some(Some(s)) = self.upkeep(op)? else {
                    unreachable!()
                };
                s
            }
            OpCode::Call => {
                let target = self.target(op);
                match self.rt.helper(target) {
                    Some(Helper::ObjectNew) => match self.class_ty_of(input(1))? {
                        Some(ty) => Sem::Uninit(ty),
                        None if self.is_pairip_usage_value(input(1)) => {
                            fail!("metadata usage encrypted by PairIP")
                        }
                        None => fail!("object_new of an unknown class"),
                    },
                    Some(Helper::MetadataInit | Helper::MetadataInitInline)
                        if op.num_input() >= 2 =>
                    {
                        let arg = input(1);
                        match self.sem(arg)? {
                            Sem::UsageAddr(g) => self.rt.usage(g).map_or(Sem::Ignore, Sem::Usage),
                            Sem::StringAddr
                                if self.rt.helper(target) == Some(Helper::MetadataInitInline) =>
                            {
                                Sem::Value
                            }
                            _ => self
                                .constant(arg)
                                .and_then(|g| self.rt.usage(g))
                                .map_or(Sem::Ignore, Sem::Usage),
                        }
                    }
                    // A test in a handler that is written with its dispatch.
                    Some(Helper::IsAssignableFrom) if self.eh.is_some() => Sem::Value,
                    Some(
                        Helper::CxaBeginCatch
                        | Helper::CxaAllocateException
                        | Helper::IsAssignableFrom,
                    ) => Sem::Ignore,
                    Some(Helper::MethodRgctxInit | Helper::ClassInitReturn)
                        if op.num_input() >= 2 =>
                    {
                        self.sem(input(1))?
                    }
                    Some(Helper::FieldAddress) if op.num_input() >= 3 => {
                        match self.field_address(input(1), input(2))? {
                            Some(a) => Sem::Addr(a),
                            None => fail!("the address of an unknown field"),
                        }
                    }
                    Some(Helper::GetGenericVirtualMethod) if op.num_input() >= 3 => {
                        match (self.sem(input(1))?, self.sem(input(2))?) {
                            (
                                Sem::VSlot {
                                    object,
                                    method: true,
                                    ..
                                },
                                Sem::Usage(Usage::MethodSpec(spec)),
                            ) => Sem::GenericVirtual {
                                object,
                                spec,
                                method: true,
                            },
                            _ => Sem::Value,
                        }
                    }
                    _ => Sem::Value,
                }
            }
            // Scaling a MethodInfo->slot index for vtable lookup is folded into
            // `address()` and produces no C# value of its own.
            OpCode::IntMult | OpCode::IntLeft => match self.sem(input(0))? {
                Sem::MethodSlot(_) => Sem::Ignore,
                _ => Sem::Value,
            },
            _ => Sem::Value,
        })
    }

    /// Whether `ty` is a struct (a value type that is neither a primitive
    /// nor an enum), which moves through memory and registers in ways the
    /// lifter does not follow yet.
    pub(super) fn is_struct(&self, ty: &Ty) -> bool {
        match ty {
            // Handles come from `ldtoken` whole.
            Ty::Def {
                def,
                value_type: true,
            } if self.rt.metadata.type_def(*def).is_some_and(|d| {
                d.namespace == "System"
                    && matches!(
                        d.name,
                        "RuntimeFieldHandle" | "RuntimeTypeHandle" | "RuntimeMethodHandle"
                    )
            }) =>
            {
                false
            }
            Ty::Def {
                def,
                value_type: true,
            }
            | Ty::GenericInst {
                def,
                value_type: true,
                ..
            } => self
                .rt
                .metadata
                .type_def(*def)
                .is_some_and(|d| !d.is_enum()),
            _ => false,
        }
    }

    /// Whether any known scalar `stack_types` entry overlaps `[start, start + size)`.
    pub(super) fn stack_range_has_types(&self, start: u64, size: i32) -> bool {
        let total = u64::from(size.max(0) as u32);
        self.stack_types.iter().any(|(&k, t)| {
            let sz = self.size_of(t).max(1) as u64;
            k.wrapping_sub(start) < total || start.wrapping_sub(k) < sz
        })
    }

    /// Whether a load of `size` bytes at `a` reads more than the field
    /// there, or spans padding plus one or more complete fields.
    pub(super) fn wider_than_field(&mut self, a: &Addr, size: i32) -> R<bool> {
        let size = i64::from(size);
        Ok(match self.place_at(a.clone())? {
            Some(
                Place::Field { ty, .. }
                | Place::Static { ty, .. }
                | Place::Pointee { ty, .. }
                | Place::Inner { ty, .. }
                | Place::Element { element: ty, .. },
            ) => self.size_of(&ty) < size,
            None if size > 1 => self.has_field_inside(a, size)?,
            _ => false,
        })
    }

    pub(super) fn size_of(&self, ty: &Ty) -> i64 {
        self.rt
            .layouts
            .size_align(ty)
            .map_or(8, |(size, _)| i64::from(size))
    }

    /// Whether `v` is a scalar `Sem::Packed` value whose underlying field
    /// place (if any) only accesses visible fields (never private fields of
    /// another assembly like `UniTask.Awaiter.task`).
    pub(super) fn is_visible_scalar_packed(&mut self, v: VarnodeId) -> R<bool> {
        let sz = i64::from(self.f.vn(v).get_size());
        let part = if let Some(p) = self.part(v, 0, sz)? {
            p
        } else if let Some((p, _, _)) = self.zero_extended_part(v)? {
            p
        } else if let Some((p, _, _)) = self.shifted_zero_extended_part(v)? {
            p
        } else if let Some((p, _)) = self.sign_extended_part(v)? {
            p
        } else {
            return Ok(false);
        };
        let mut cur = &part;
        while let super::parts::Part::Masked { inner, .. } = cur {
            cur = inner;
        }
        if let super::parts::Part::Place(pl) | super::parts::Part::Wide { place: pl, .. } = cur {
            return Ok(self.place_fields_visible(pl));
        }
        Ok(true)
    }

    /// Whether `v` (an input to `merge_op`) and its underlying `object_new`
    /// origin are only ever forwarded through pure copies/casts/indirects into
    /// `merge_op` (never passed to a call or stored before the merge, so no
    /// constructor has run on it yet).
    fn uninit_input_unconstructed(&self, v: VarnodeId, merge_op: OpId) -> bool {
        let mut origin = v;
        for _ in 0..16 {
            match self.def(origin) {
                Some(d) if matches!(d.code(), OpCode::Copy | OpCode::Cast | OpCode::Indirect) => {
                    origin = d.get_in(0);
                }
                _ => break,
            }
        }
        let mut work = vec![origin];
        let mut seen = HashSet::default();
        while let Some(cur) = work.pop() {
            if !seen.insert(cur) {
                continue;
            }
            for &u in self.f.vn(cur).descend() {
                if u == merge_op {
                    continue;
                }
                let uop = self.op(u);
                match uop.code() {
                    OpCode::Copy | OpCode::Cast | OpCode::Indirect => {
                        if let Some(out) = uop.get_out() {
                            work.push(out);
                        }
                    }
                    _ => return false,
                }
            }
        }
        true
    }

    /// Whether `x` brings the merge `v` nothing but `kind`: a loop carrying
    /// `v` along, or merges of what is `kind` itself.
    fn carries(&mut self, x: VarnodeId, v: VarnodeId, kind: &Sem) -> R<bool> {
        let mut seen = HashSet::default();
        let mut work = vec![x];
        while let Some(x) = work.pop() {
            if x == v || !seen.insert(x) {
                continue;
            }
            match self.def(x) {
                Some(op) if matches!(op.code(), OpCode::Copy | OpCode::Cast | OpCode::Indirect) => {
                    work.push(op.get_in(0));
                }
                Some(op) if op.code() == OpCode::Multiequal => {
                    work.extend((0..op.num_input()).map(|i| op.get_in(i)));
                }
                // A register nothing gave a value holds nothing to bring.
                None if !self.f.vn(x).is_constant()
                    && !matches!(self.input_arg(x), Ok(Some(_))) => {}
                _ if self.sem(x)? == *kind => {}
                _ => return Ok(false),
            }
        }
        Ok(true)
    }

    /// Follows copies back to the varnode a value is computed in.
    pub(super) fn root(&self, mut x: VarnodeId) -> VarnodeId {
        for _ in 0..16 {
            match self.def(x) {
                Some(op) if matches!(op.code(), OpCode::Copy | OpCode::Cast) => x = op.get_in(0),
                _ => break,
            }
        }
        x
    }

    /// The IL local counting a stepping pointer's steps.
    pub(super) fn counter(&mut self, h: u32) -> u16 {
        if let Some(&c) = self.counters.get(&h) {
            return c;
        }
        self.locals
            .push(TypeSig::Primitive(fathom_cil::sig::Primitive::I4));
        let c = (self.locals.len() - 1) as u16;
        self.counters.insert(h, c);
        c
    }

    /// If `ty` is a generic type parameter (`Ty::Var` / `Ty::MVar`), returns
    /// its base-class constraint when one exists, or `System.Object` otherwise
    /// (lifted generic bodies are always reference-type shared, never fully
    /// shared, so a dereferenced type parameter is an object reference).
    pub(super) fn generic_param_constraint(&self, ty: &Ty) -> Option<Ty> {
        let (container, index) = match *ty {
            Ty::Var(n) => (
                self.rt.metadata.type_def(self.owner)?.generic_container,
                u32::from(n),
            ),
            Ty::MVar(n) => (
                self.rt.metadata.method(self.method)?.generic_container,
                u32::from(n),
            ),
            _ => return None,
        };
        if container == NONE {
            return None;
        }
        let gc = self.rt.metadata.generic_container(container)?;
        if index >= u32::from(gc.count) {
            return None;
        }
        let gp = self
            .rt
            .metadata
            .generic_parameter(gc.parameter_start + index)?;
        // Reject explicit `where T : struct` (`NotNullableValueTypeConstraint = 0x08`).
        if gp.flags & 0x08 != 0 {
            return None;
        }
        for c in 0..u32::from(gp.constraint_count) {
            if let Some(ti) = self
                .rt
                .metadata
                .generic_constraint(u32::from(gp.constraint_start) + c)
            {
                let cty = self.rt.registration.ty(ti);
                if let Some(def) = self.rt.layouts.def_of(&cty)
                    && let Some(d) = self.rt.metadata.type_def(def)
                    && d.flags & 0x20 == 0
                    && !d.is_value_type()
                {
                    return Some(cty);
                }
            }
        }
        Some(Ty::Primitive(kind::OBJECT))
    }

    /// Whether `v` is an object reference.
    pub(super) fn is_object(&mut self, v: VarnodeId) -> R<bool> {
        Ok(self
            .ty(v)?
            .is_some_and(|t| is_ref(&t) || self.generic_param_constraint(&t).is_some()))
    }

    /// The address `v` computes, when its base is an object, a class or
    /// a class's statics.
    pub(super) fn address(&mut self, v: VarnodeId) -> R<Option<Addr>> {
        let Some(op) = self.def(v) else {
            return Ok(None);
        };
        let (base, mut offset, mut index, scaled_raw) = match op.code() {
            OpCode::Ptrsub
                if self.register(op.get_in(0)).as_deref() == Some(self.rt.arch.stack_pointer()) =>
            {
                return Ok(self.constant(op.get_in(1)).map(|c| Addr {
                    base: Base::Stack(c),
                    offset: 0,
                    index: None,
                }));
            }
            OpCode::Ptrsub => match self.constant(op.get_in(1)) {
                Some(c) => (op.get_in(0), c as i64, None, None),
                None => return Ok(None),
            },
            OpCode::Ptradd => {
                let scale = self.constant(op.get_in(2)).unwrap_or(1) as i64;
                match self.constant(op.get_in(1)) {
                    Some(c) => (op.get_in(0), c as i64 * scale, None, None),
                    None => {
                        let raw = op.get_in(1);
                        let (index, offset) = self.linear(raw);
                        (
                            op.get_in(0),
                            offset * scale,
                            index.map(|(i, s)| (Index::Value(i), s * scale)),
                            Some(raw),
                        )
                    }
                }
            }
            OpCode::IntAdd => {
                let (a, b) = (op.get_in(0), op.get_in(1));
                match (self.constant(a), self.constant(b)) {
                    (_, Some(c)) => (a, c as i64, None, None),
                    (Some(c), _) => (b, c as i64, None, None),
                    _ => {
                        // base + index * scale + offset
                        let (base, scaled) =
                            if matches!(self.sem(a)?, Sem::Addr(_)) || self.base_of(a)?.is_some() {
                                (a, b)
                            } else {
                                (b, a)
                            };
                        let (index, offset) = self.linear(scaled);
                        (
                            base,
                            offset,
                            index.map(|(i, s)| (Index::Value(i), s)),
                            Some(scaled),
                        )
                    }
                }
            }
            OpCode::Copy | OpCode::Cast => {
                return match self.sem(op.get_in(0))? {
                    Sem::Addr(a) => Ok(Some(a)),
                    _ => Ok(None),
                };
            }
            // An or into an address's low bits, which the stack's 16-byte
            // alignment keeps zero: an add.
            OpCode::IntOr => {
                let Some(c) = self.constant(op.get_in(1)) else {
                    return Ok(None);
                };
                return Ok(match self.sem(op.get_in(0))? {
                    Sem::Addr(Addr {
                        base: Base::Stack(slot),
                        offset,
                        index: None,
                    }) if c < 16 && (slot.wrapping_add(offset as u64) & c) == 0 => Some(Addr {
                        base: Base::Stack(slot),
                        offset: offset + c as i64,
                        index: None,
                    }),
                    _ => None,
                });
            }
            _ => return Ok(None),
        };
        // A generic virtual method's `MethodSpec->slot` is a known constant.
        if let Some((Index::Value(i), s)) = index
            && let Sem::MethodSlot(spec) = self.sem(i)?
            && let Some(slot) = self
                .rt
                .registration
                .method_spec(spec)
                .and_then(|sp| self.rt.metadata.method(sp.method))
                .map(|m| i64::from(m.slot))
        {
            offset += slot * s;
            index = None;
        }
        // A scaled integer byte-offset induction (`off = c; off += step`)
        // added to an `SzArray` base becomes `Index::Counter(ih)` with scale
        // `step * s`.
        if let Some((Index::Value(i), s)) = index
            && !scaled_raw.is_some_and(|raw| self.int_induction_step_vns.contains(&self.root(raw)))
            && let ir = self.root(i)
            && let Some(ih) = self.key(ir)
            && let Some(ind) = self.int_inductions.get(&ih).cloned()
            && ir == ind.merge
        {
            let arr_vn = match self.sem(base)? {
                Sem::Addr(Addr {
                    base: Base::Object(o),
                    index: None,
                    ..
                }) => Some(o),
                _ => match self.base_of(base)? {
                    Some(Base::Object(o)) => Some(o),
                    _ => None,
                },
            };
            if let Some(arr) = arr_vn
                && let Some(Ty::SzArray(elem)) = self.ty(arr)?
            {
                let elem_size = self.size_of(&elem);
                let new_scale = ind.step.wrapping_mul(s);
                if s != elem_size && new_scale == elem_size {
                    offset = offset.wrapping_add(ind.start.wrapping_mul(s));
                    index = Some((Index::Counter(ih), new_scale));
                }
            }
        }
        // Nested address arithmetic.
        if let Sem::Addr(inner) = self.sem(base)? {
            offset += inner.offset;
            if inner.index.is_some() {
                if index.is_some() {
                    return Ok(None);
                }
                index = inner.index;
            }
            return Ok(Some(Addr {
                base: inner.base,
                offset,
                index,
            }));
        }
        let Some(base) = self.base_of(base)? else {
            return Ok(None);
        };
        Ok(Some(Addr {
            base,
            offset,
            index,
        }))
    }

    /// The incoming value a stack slot was given and still holds at `v`,
    /// when it is given no other. Only for what no call can change through
    /// the slot's address: C# has no reference to a reference.
    fn kept_input(&self, v: VarnodeId) -> Option<VarnodeId> {
        let mut found = None;
        let mut seen: HashSet<VarnodeId> = HashSet::default();
        let mut work = vec![v];
        while let Some(x) = work.pop() {
            if !seen.insert(x) {
                continue;
            }
            if self.is_reg_input(x) {
                if *found.get_or_insert(x) != x {
                    return None;
                }
                continue;
            }
            if seen.len() > 512 {
                return None;
            }
            let op = self.def(x)?;
            match op.code() {
                OpCode::Copy | OpCode::Cast | OpCode::Indirect => work.push(op.get_in(0)),
                OpCode::Multiequal => work.extend((0..op.num_input()).map(|i| op.get_in(i))),
                _ => return None,
            }
        }
        found
    }

    /// The `ref` or `out` parameter `v` is, through copies and casts.
    pub(super) fn byref_arg(&mut self, v: VarnodeId) -> R<Option<u16>> {
        let mut r = self.root(v);
        if self.space(r) == "stack"
            && self.sig.params.iter().any(|p| p.ty.by_ref)
            && let Some(input) = self.kept_input(r)
        {
            r = input;
        }
        if (self.is_reg_input(r) || matches!(self.stack_param_of(r)?, Some(StackParam::Whole(_))))
            && let Some(a) = self.input_arg(r)?
            && self.sig.params[a as usize].ty.by_ref
        {
            return Ok(Some(a));
        }
        Ok(None)
    }

    /// The C# type represented by an `Il2CppClass*` varnode (either from a
    /// metadata usage or a substituted RGCTX entry).
    pub(super) fn class_ty_of(&mut self, v: VarnodeId) -> R<Option<Ty>> {
        Ok(match self.sem(v)? {
            Sem::Usage(Usage::Class(t)) => Some(self.rt.registration.ty(t)),
            Sem::ClassTy(ty) => Some(ty),
            _ => None,
        })
    }

    /// An address used to read a usage word, directly or through a relocated GOT entry.
    pub(super) fn is_pairip_usage_address(&mut self, ptr: VarnodeId) -> bool {
        let image = self.rt.image;
        let address = self.constant(ptr).or_else(|| match self.sem(ptr) {
            Ok(Sem::Global(g))
                if i64::from(self.f.vn(ptr).get_size()) == self.layout.ptr_size
                    && image.is_relocated(g) =>
            {
                image.pointer(g)
            }
            _ => None,
        });
        address.is_some_and(|address| image.is_pairip_encrypted_usage(address))
    }

    pub(super) fn is_pairip_usage_value(&mut self, v: VarnodeId) -> bool {
        if self.f.vn(v).get_size() != 8 {
            return false;
        }
        if let Ok(Sem::Global(g)) = self.sem(v) {
            return self.rt.image.is_pairip_encrypted_usage(g);
        }
        self.def(self.root(v)).is_some_and(|op| match op.code() {
            OpCode::Load => self.is_pairip_usage_address(op.get_in(1)),
            OpCode::Call => {
                matches!(
                    self.rt.helper(self.target(op)),
                    Some(Helper::MetadataInit | Helper::MetadataInitInline)
                ) && op.num_input() >= 2
                    && self.is_pairip_usage_address(op.get_in(1))
            }
            _ => false,
        })
    }

    /// Resolves the declaring type of a `MethodSpec` index, instantiating
    /// generic class arguments when present.
    pub(super) fn method_spec_owner_ty(&self, spec_idx: u32) -> Option<Ty> {
        let s = self.rt.registration.method_spec(spec_idx)?;
        let &owner = self.e.layout.method_owner.get(s.method as usize)?;
        self.owner_ty(owner, &s.class_args)
    }

    /// The type whose class `base` is, when the code names it.
    fn named_class(&self, base: &Base) -> Option<Ty> {
        match base {
            Base::Class(t) => Some(self.rt.registration.ty(*t)),
            Base::ClassTy(ty) => Some(ty.clone()),
            Base::MethodClass(s) => self.method_spec_owner_ty(*s),
            _ => None,
        }
    }

    /// Where in the object or struct at `instance` the field is whose
    /// `FieldInfo` `field` points to.
    fn field_address(&mut self, instance: VarnodeId, field: VarnodeId) -> R<Option<Addr>> {
        let (ty, at) = match self.sem(field)? {
            Sem::ClassFields(ty) => (ty, 0),
            Sem::Addr(Addr {
                base: Base::ClassFields(ty),
                offset,
                index: None,
            }) => (ty, offset),
            _ => return Ok(None),
        };
        // name, type, class, offset and token.
        let size = 4 * self.layout.ptr_size;
        let Some(index) = u32::try_from(at / size).ok().filter(|_| at % size == 0) else {
            return Ok(None);
        };
        let Some(offset) = self.rt.layouts.of(&ty).and_then(|l| {
            l.fields
                .iter()
                .find(|f| f.0 == index)
                .map(|f| i64::from(f.1))
        }) else {
            return Ok(None);
        };
        let header = if self.is_struct(&ty) {
            self.layout.object_header
        } else {
            0
        };
        let Some(a) = self.addr_of(instance)? else {
            return Ok(None);
        };
        // Writes to a stack slot of no known type may go elsewhere.
        if let Base::Stack(slot) = a.base
            && self.struct_slot_at(slot).is_none()
        {
            return Ok(None);
        }
        Ok(Some(Addr {
            offset: a.offset + offset - header,
            ..a
        }))
    }

    /// The type one of whose fields `field` describes.
    pub(super) fn fields_owner(&mut self, field: VarnodeId) -> Option<Ty> {
        match self.sem(field).ok()? {
            Sem::ClassFields(ty)
            | Sem::Addr(Addr {
                base: Base::ClassFields(ty),
                ..
            }) => Some(ty),
            _ => None,
        }
    }

    pub(super) fn base_of(&mut self, v: VarnodeId) -> R<Option<Base>> {
        if let Some(a) = self.byref_arg(v)? {
            return Ok(Some(Base::ArgPointee(a)));
        }
        Ok(match self.sem(v)? {
            // A reference among a struct's bytes (a field of a struct kept
            // on the stack, say) is read as that field.
            Sem::Value | Sem::Uninit(_) | Sem::Packed if self.is_object(v)? => {
                Some(Base::Object(v))
            }
            Sem::Statics(ty) => Some(Base::Statics(ty)),
            Sem::Klass(o) => Some(Base::Klass(o)),
            Sem::Usage(Usage::Class(t)) => Some(Base::Class(t)),
            Sem::ClassTy(ty) => Some(Base::ClassTy(ty)),
            Sem::Global(g)
                if self.rt.defaults.is_some() && self.rt.image.pointer(g) == self.rt.defaults =>
            {
                Some(Base::Defaults)
            }
            Sem::MethodInfo => Some(Base::MethodInfo),
            Sem::MethodOwnerClass => Some(Base::MethodOwnerClass),
            Sem::MethodClass(s) => Some(Base::MethodClass(s)),
            Sem::Usage(Usage::MethodSpec(s)) => Some(Base::MethodSpec(s)),
            Sem::Usage(Usage::Method(m)) => Some(Base::MethodDef(m)),
            Sem::GenericVirtual {
                object,
                spec,
                method: true,
            } => Some(Base::GenericVirtual { object, spec }),
            Sem::Rgctx => Some(Base::Rgctx),
            Sem::SpecRgctx(s) => Some(Base::SpecRgctx(s)),
            Sem::ClassRgctx => Some(Base::ClassRgctx),
            Sem::SpecClassRgctx(ty) => Some(Base::SpecClassRgctx(ty)),
            Sem::RgctxMethod(spec) => Some(Base::RgctxMethod(spec)),
            Sem::ClassFields(ty) => Some(Base::ClassFields(ty)),
            Sem::ClassField {
                of: ClassOf::Object(o),
                offset,
            } => Some(Base::ClassTable(o, offset)),
            _ => None,
        })
    }

    /// A type test `object is K` the code makes by comparing (as
    /// `IsInstClass` inlines it) the ancestor of the object's class at
    /// `K`'s depth with `K`, or, for a sealed `K`, the object's class
    /// itself: (object, Il2CppType index of `K`).
    pub(super) fn type_test(&mut self, op: &PcodeOp) -> R<Option<(VarnodeId, u32)>> {
        Ok(self
            .type_test_read(op)?
            .map(|(object, class)| (self.root(object), class)))
    }

    /// [`Self::type_test`] with the object as the test reads it, not the
    /// variable it is a copy of.
    pub(super) fn type_test_read(&mut self, op: &PcodeOp) -> R<Option<(VarnodeId, u32)>> {
        if !matches!(op.code(), OpCode::IntEqual | OpCode::IntNotequal) {
            return Ok(None);
        }
        for (x, y) in [(op.get_in(0), op.get_in(1)), (op.get_in(1), op.get_in(0))] {
            let Sem::Usage(Usage::Class(k)) = self.sem(y)? else {
                continue;
            };
            match self.sem(x)? {
                Sem::Ancestor { object, class } if class == k => {
                    return Ok(Some((object, k)));
                }
                Sem::Klass(object) => {
                    let sealed_class = match self.rt.registration.ty(k) {
                        Ty::Primitive(kind::STRING) => true,
                        Ty::Def {
                            def,
                            value_type: false,
                        } => self
                            .rt
                            .metadata
                            .type_def(def)
                            .is_some_and(|d| d.flags & 0x100 != 0 && d.flags & 0x20 == 0),
                        _ => false,
                    };
                    if sealed_class {
                        return Ok(Some((object, k)));
                    }
                }
                _ => {}
            }
        }
        Ok(None)
    }

    /// Whether a branch only compares the depth of an object's class in
    /// the type hierarchy with a class's, the guard of a type test:
    /// (object, class field offset).
    pub(super) fn depth_check(&mut self, cond: VarnodeId) -> R<Option<(VarnodeId, u32)>> {
        let Some(op) = self.def(cond) else {
            return Ok(None);
        };
        if !matches!(
            op.code(),
            OpCode::IntLess | OpCode::IntLessequal | OpCode::IntSless | OpCode::IntSlessequal
        ) {
            return Ok(None);
        }
        let (a, b) = (self.sem(op.get_in(0))?, self.sem(op.get_in(1))?);
        Ok(match (a, b) {
            (
                Sem::ClassField {
                    of: ClassOf::Object(o),
                    offset: d1,
                },
                Sem::ClassField {
                    of: ClassOf::Type(k),
                    offset: d2,
                },
            )
            | (
                Sem::ClassField {
                    of: ClassOf::Type(k),
                    offset: d2,
                },
                Sem::ClassField {
                    of: ClassOf::Object(o),
                    offset: d1,
                },
            ) if d1 == d2 => Some((o, k)),
            _ => None,
        })
    }

    /// The classes the code tests the variable of `v` for.
    ///
    /// Also propagates tests through `Multiequal` merges whose non-null arms
    /// share a tested class (e.g. ARM64 `csel` for `x as T`, which produces
    /// `Multiequal(0, x, 0)` where `x` was tested for `T`).
    pub(super) fn tested(&self, v: VarnodeId) -> Vec<u32> {
        let rv = self.root(v);
        let mut out = self
            .key(rv)
            .and_then(|h| self.tests.get(&h).cloned())
            .unwrap_or_default();
        if let Some(d) = self.def(rv)
            && d.code() == OpCode::Multiequal
        {
            let mut leaves: Vec<VarnodeId> = Vec::new();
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
                        OpCode::Indirect if !self.f.vn(op.get_in(0)).is_constant() => {
                            work.push(op.get_in(0));
                            continue;
                        }
                        _ => {}
                    }
                }
                leaves.push(r);
            }
            if let Some((&first, rest)) = leaves.split_first()
                && let Some(first_tests) = self.key(first).and_then(|h| self.tests.get(&h))
            {
                for &k in first_tests {
                    if !out.contains(&k)
                        && rest.iter().all(|&leaf| {
                            self.key(leaf)
                                .and_then(|h| self.tests.get(&h))
                                .is_some_and(|ts| ts.contains(&k))
                        })
                    {
                        out.push(k);
                    }
                }
            }
        }
        out
    }

    /// Whether class `want` is `have` or derives from it.
    pub(super) fn derives(&self, want: u32, have: u32) -> bool {
        let mut current = want;
        for _ in 0..64 {
            if current == have {
                return true;
            }
            let Some(d) = self.rt.metadata.type_def(current) else {
                return false;
            };
            if d.parent == NONE {
                return false;
            }
            match self.rt.registration.ty(d.parent) {
                Ty::Def { def, .. } | Ty::GenericInst { def, .. } => current = def,
                _ => return false,
            }
        }
        false
    }

    /// Whether `ty` is a reference interface type.
    pub(super) fn is_interface_ty(&self, ty: &Ty) -> bool {
        match ty {
            Ty::Def {
                def,
                value_type: false,
            }
            | Ty::GenericInst {
                def,
                value_type: false,
                ..
            } => self
                .rt
                .metadata
                .type_def(*def)
                .is_some_and(|d| d.flags & 0x20 != 0),
            _ => false,
        }
    }

    /// Canonicalizes `System.Object` and `System.String` defs to their primitive
    /// forms so hierarchy comparisons match both representations.
    fn canonical_ref(&self, ty: &Ty) -> Ty {
        if let Ty::Def {
            def,
            value_type: false,
        } = ty
            && let Some(d) = self.rt.metadata.type_def(*def)
            && d.namespace == "System"
        {
            if d.name == "Object" {
                return Ty::Primitive(kind::OBJECT);
            }
            if d.name == "String" {
                return Ty::Primitive(kind::STRING);
            }
        }
        ty.clone()
    }

    /// The instantiated class inheritance chain of reference type `ty`, starting
    /// at `ty` and ending at `System.Object`.
    fn base_chain(&self, ty: &Ty) -> Vec<Ty> {
        let mut chain = Vec::new();
        let mut cur = self.canonical_ref(ty);
        for _ in 0..64 {
            chain.push(cur.clone());
            let next = match &cur {
                Ty::Primitive(kind::OBJECT) => break,
                Ty::Primitive(kind::STRING) => Ty::Primitive(kind::OBJECT),
                Ty::SzArray(_) | Ty::Array(..) => match self.rt.library_type("Array") {
                    Some(def) => Ty::Def {
                        def,
                        value_type: false,
                    },
                    None => Ty::Primitive(kind::OBJECT),
                },
                Ty::Def {
                    def,
                    value_type: false,
                } => {
                    let Some(d) = self.rt.metadata.type_def(*def) else {
                        break;
                    };
                    if d.parent == NONE {
                        Ty::Primitive(kind::OBJECT)
                    } else {
                        self.canonical_ref(&self.rt.registration.ty(d.parent))
                    }
                }
                Ty::GenericInst {
                    def,
                    value_type: false,
                    args,
                } => {
                    let Some(d) = self.rt.metadata.type_def(*def) else {
                        break;
                    };
                    if d.parent == NONE {
                        Ty::Primitive(kind::OBJECT)
                    } else {
                        self.canonical_ref(&subst(&self.rt.registration.ty(d.parent), args, &[]))
                    }
                }
                _ => break,
            };
            if chain.contains(&next) {
                break;
            }
            cur = next;
        }
        if chain.last() != Some(&Ty::Primitive(kind::OBJECT)) {
            chain.push(Ty::Primitive(kind::OBJECT));
        }
        chain
    }

    /// Whether reference type `ty` implements interface `want`.
    fn implements_interface(&self, ty: &Ty, want: &Ty, depth: u8) -> bool {
        if depth > 8 {
            return false;
        }
        let ty = self.canonical_ref(ty);
        let want = self.canonical_ref(want);
        if ty == want {
            return true;
        }
        // Check array generic interfaces (`IList<T>`, `ICollection<T>`, `IEnumerable<T>`,
        // `IReadOnlyList<T>`, `IReadOnlyCollection<T>`).
        if let Ty::SzArray(elem) = &ty
            && let Ty::GenericInst {
                def,
                value_type: false,
                args,
            } = &want
            && args.len() == 1
            && self.canonical_ref(&args[0]) == self.canonical_ref(elem)
            && self.rt.metadata.type_def(*def).is_some_and(|d| {
                d.namespace == "System.Collections.Generic"
                    && matches!(
                        d.name,
                        "IList`1"
                            | "ICollection`1"
                            | "IEnumerable`1"
                            | "IReadOnlyList`1"
                            | "IReadOnlyCollection`1"
                    )
            })
        {
            return true;
        }
        let mut to_check = self.base_chain(&ty);
        if let Ty::Primitive(kind::STRING) = &ty
            && let Some(def) = self.rt.library_type("String")
        {
            to_check.push(Ty::Def {
                def,
                value_type: false,
            });
        }
        for c in to_check {
            let (def, class_args): (u32, &[Ty]) = match &c {
                Ty::Def {
                    def,
                    value_type: false,
                } => (*def, &[]),
                Ty::GenericInst {
                    def,
                    value_type: false,
                    args,
                } => (*def, args.as_slice()),
                _ => continue,
            };
            let Some(d) = self.rt.metadata.type_def(def) else {
                continue;
            };
            for i in 0..u32::from(d.interfaces_count) {
                let Some(idx) = self.rt.metadata.interface(d.interfaces_start + i) else {
                    continue;
                };
                let it = self.canonical_ref(&subst(&self.rt.registration.ty(idx), class_args, &[]));
                if it == want || self.implements_interface(&it, &want, depth + 1) {
                    return true;
                }
            }
        }
        false
    }

    /// Whether a reference of type `from` is implicitly assignable to `to`.
    pub(super) fn assignable_ref(&self, from: &Ty, to: &Ty) -> bool {
        let from = self.canonical_ref(from);
        let to = self.canonical_ref(to);
        if from == to || to == Ty::Primitive(kind::OBJECT) {
            return true;
        }
        if self.is_interface_ty(&to) {
            return self.implements_interface(&from, &to, 0);
        }
        self.base_chain(&from).contains(&to)
    }

    /// A common reference supertype to which both `a` and `b` are assignable.
    pub(super) fn common_ref_type(&self, a: &Ty, b: &Ty) -> Ty {
        let a = self.canonical_ref(a);
        let b = self.canonical_ref(b);
        if self.assignable_ref(&a, &b) {
            return b;
        }
        if self.assignable_ref(&b, &a) {
            return a;
        }
        let chain_a = self.base_chain(&a);
        let chain_b = self.base_chain(&b);
        for t in chain_a {
            if chain_b.contains(&t) {
                return t;
            }
        }
        Ty::Primitive(kind::OBJECT)
    }

    /// What a load of `size` bytes at a place of type `ty` gives when that is
    /// the low half of a 64-bit integer, and the opcode that takes it. What the
    /// machine computes from it wraps at 32 bits.
    pub(super) fn low_half(&self, ty: &Ty, size: i32) -> Option<(Ty, u8)> {
        match ty {
            _ if size != 4 => None,
            Ty::Primitive(kind::I8) => Some((Ty::Primitive(kind::I4), 0x69)), // conv.i4
            Ty::Primitive(kind::U8) => Some((Ty::Primitive(kind::U4), 0x6d)), // conv.u4
            _ => None,
        }
    }

    /// Pushes the value kept at `p` as a load of `size` bytes gives it.
    pub(super) fn load_place_as(&mut self, p: &Place, size: i32) -> R<()> {
        self.load_place(p)?;
        if let Some((_, conv)) = self.place_ty(p).and_then(|t| self.low_half(&t, size)) {
            self.asm.unary(conv);
        }
        Ok(())
    }

    /// Reinterprets the float or integer just pushed as the other kind
    /// ([`bit_cast`]). IL2CPP keeps the metadata of every method the IL
    /// calls, so code that used `BitConverter` has it; a cast by pointer or
    /// union without it fails.
    pub(super) fn bit_cast(&mut self, (name, param): (&'static str, Ty)) -> R<()> {
        let m = self
            .rt
            .library_method("BitConverter", name, &[param])
            .ok_or_else(|| {
                format!("a bit cast without System.BitConverter.{name} in the metadata")
            })?;
        let token = self.method_token(m, None);
        self.asm.call(token, false, 1, true);
        Ok(())
    }

    /// After pushing a value of static type `have`, casts it down to `want`
    /// when `have` is not implicitly assignable to `want` and the cast is a
    /// valid reference downcast or interface cast.
    pub(super) fn downcast_from(&mut self, have: &Ty, want: Option<&Ty>) -> R<()> {
        let Some(want) = want else {
            return Ok(());
        };
        if let Some(bits) = bit_cast(have, want) {
            return self.bit_cast(bits);
        }
        if !is_ref(have) || !is_ref(want) {
            return Ok(());
        }
        if self.assignable_ref(have, want) {
            return Ok(());
        }
        if self.assignable_ref(want, have)
            || self.is_interface_ty(have)
            || self.is_interface_ty(want)
            || matches!(have, Ty::Var(_) | Ty::MVar(_))
            || matches!(want, Ty::Var(_) | Ty::MVar(_))
            || matches!(
                (have, want),
                (Ty::SzArray(_), Ty::SzArray(_)) | (Ty::Array(..), Ty::Array(..))
            )
        {
            let token = self.e.type_def_or_ref(want);
            self.asm.castclass(token);
            return Ok(());
        }
        fail!("a reference of an unrelated class")
    }

    /// After pushing `v`, casts it down to `want` when `want` is a class
    /// deriving from the type `v` has: the code reached here only with
    /// such an object (it read a field or called a method of `want`
    /// through it), so the cast never fails.
    pub(super) fn downcast(&mut self, v: VarnodeId, want: Option<&Ty>) -> R<()> {
        match self.ty(v)? {
            Some(have) => self.downcast_held(v, &have, want),
            None => Ok(()),
        }
    }

    /// Pushes the receiver of a call of a method of `owner` (the C# casts it
    /// to that): `null` where a failed type test of it raises a null
    /// reference, `(x as C).M()`. A variable tested for several classes has
    /// the test of one: it counts only for the methods of that class.
    pub(super) fn load_receiver(&mut self, v: VarnodeId, owner: Option<&Ty>) -> R<()> {
        self.load(v, None)?;
        let v = self.root(v);
        let Some(&class) = self.key(v).and_then(|h| self.as_casts.get(&h)) else {
            return Ok(());
        };
        let class = self.rt.registration.ty(class);
        if let Some(have) = self.ty(v)?
            && let Some(owner) = owner
            && is_ref(&have)
            && !self.assignable_ref(&have, owner)
            && self.assignable_ref(&class, owner)
        {
            let token = self.e.type_def_or_ref(&class);
            self.asm.isinst(token);
        }
        Ok(())
    }

    /// [`Self::downcast`] of `v` from a variable of type `have`. Where a
    /// failed type test of `v` raises a null reference (`(x as C).M()`), the
    /// cast gives null, not an invalid cast.
    pub(super) fn downcast_held(&mut self, v: VarnodeId, have: &Ty, want: Option<&Ty>) -> R<()> {
        if let Some(want) = want
            && is_ref(have)
            && is_ref(want)
            && let Some(&class) = self.key(v).and_then(|h| self.as_casts.get(&h))
        {
            let class = self.rt.registration.ty(class);
            if !self.assignable_ref(have, want) && self.assignable_ref(&class, want) {
                let token = self.e.type_def_or_ref(&class);
                self.asm.isinst(token);
                return Ok(());
            }
        }
        self.downcast_from(have, want)
    }

    /// `i * s + c` (or with `i << k`) as ((i, s), c).
    pub(super) fn linear(&self, v: VarnodeId) -> (Option<(VarnodeId, i64)>, i64) {
        if let Some(op) = self.def(v)
            && op.code() == OpCode::IntAdd
        {
            if let Some(c) = self.constant(op.get_in(1)) {
                let (index, offset) = self.linear(op.get_in(0));
                return (index, offset + c as i64);
            }
            if let Some(c) = self.constant(op.get_in(0)) {
                let (index, offset) = self.linear(op.get_in(1));
                return (index, offset + c as i64);
            }
        }
        if let Some(c) = self.constant(v) {
            return (None, c as i64);
        }
        (Some(self.scaled(v)), 0)
    }

    /// `i * s` or `i << k` as (i, s).
    pub(super) fn scaled(&self, v: VarnodeId) -> (VarnodeId, i64) {
        if let Some(op) = self.def(v) {
            match op.code() {
                OpCode::IntMult => {
                    if let Some(c) = self.constant(op.get_in(1)) {
                        return (op.get_in(0), c as i64);
                    }
                }
                OpCode::IntLeft => {
                    if let Some(c) = self.constant(op.get_in(1)) {
                        return (op.get_in(0), 1 << c);
                    }
                }
                OpCode::IntSext | OpCode::IntZext | OpCode::Cast => {
                    return self.scaled(op.get_in(0));
                }
                _ => {}
            }
        }
        (v, 1)
    }

    /// Whether `ty` is an enum type.
    pub(super) fn is_enum(&self, ty: &Ty) -> bool {
        matches!(
            ty,
            Ty::Def {
                def,
                value_type: true,
            }
            | Ty::GenericInst {
                def,
                value_type: true,
                ..
            } if self.rt.metadata.type_def(*def).is_some_and(|d| d.is_enum())
        )
    }

    /// Whether `ty` is an integer or enum type distinct from `bool`.
    pub(super) fn is_non_bool_int_or_enum(&self, ty: &Ty) -> bool {
        match ty {
            Ty::Primitive(k) => matches!(
                *k,
                kind::CHAR
                    | kind::I1
                    | kind::U1
                    | kind::I2
                    | kind::U2
                    | kind::I4
                    | kind::U4
                    | kind::I8
                    | kind::U8
                    | kind::I
                    | kind::U
            ),
            _ => self.is_enum(ty),
        }
    }

    /// Whether `x` is a constant outside `{0, 1}` (directly or through
    /// copies/casts/extensions), which cannot be represented losslessly in a
    /// C# `bool` local.
    pub(super) fn is_non_bool_const(&self, mut x: VarnodeId) -> bool {
        for _ in 0..16 {
            if let Some(c) = self.constant(x) {
                return c > 1;
            }
            match self.def(x) {
                Some(op)
                    if matches!(
                        op.code(),
                        OpCode::Copy
                            | OpCode::Cast
                            | OpCode::Indirect
                            | OpCode::IntZext
                            | OpCode::IntSext
                    ) =>
                {
                    x = op.get_in(0);
                }
                _ => break,
            }
        }
        false
    }

    /// If high variable `h` cannot safely be typed `bool` — because some member
    /// (or input to a member `Multiequal`) holds a non-0/1 constant or a
    /// non-bool integer/enum value — returns the widened integer or enum type
    /// to use instead.
    pub(super) fn widened_bool_high_ty(&mut self, h: u32, size: i32) -> R<Option<Ty>> {
        let Some(members) = self.members.get(&h).cloned() else {
            return Ok(None);
        };
        let mut forbids_bool = false;
        let mut preferred: Option<Ty> = None;
        for m in members {
            if self.is_non_bool_const(m) {
                forbids_bool = true;
            }
            if let Some(op) = self.def(m)
                && op.code() == OpCode::Multiequal
            {
                for i in 0..op.num_input() {
                    let inp = op.get_in(i);
                    if self.is_non_bool_const(inp) {
                        forbids_bool = true;
                    }
                    if let Some(it) = self.ty(inp)?
                        && self.is_non_bool_int_or_enum(&it)
                    {
                        forbids_bool = true;
                        if preferred.as_ref().is_none_or(|prev| !self.is_enum(prev)) {
                            preferred = Some(it);
                        }
                    }
                }
            }
            if let Some(mt) = self.ty(m)?
                && self.is_non_bool_int_or_enum(&mt)
            {
                forbids_bool = true;
                if preferred.as_ref().is_none_or(|prev| !self.is_enum(prev)) {
                    preferred = Some(mt);
                }
            }
        }
        Ok(forbids_bool.then(|| preferred.unwrap_or_else(|| int_ty(size))))
    }

    pub(super) fn ty(&mut self, v: VarnodeId) -> R<Option<Ty>> {
        if let Some(t) = self.ty_memo.get(&v) {
            return Ok(t.clone());
        }
        self.within_budget()?;
        if !self.ty_progress.insert(v) {
            return Ok(None);
        }
        let result = self.compute_ty(v);
        self.ty_progress.remove(&v);
        let mut t = result?;
        // A merged variable takes the type its other members have, but never
        // narrows to `bool` if any member carries a non-0/1 constant or a
        // non-bool integer/enum value.
        if t.is_none()
            && let Some(h) = self.key(v)
            && self.ty_high_progress.insert(h)
        {
            if let Some(members) = self.members.get(&h).cloned() {
                let mut non_bool_const = self.is_non_bool_const(v);
                let mut non_bool_ty: Option<Ty> = None;
                let mut candidate: Option<Ty> = None;
                for m in members {
                    if self.is_non_bool_const(m) {
                        non_bool_const = true;
                    }
                    if m != v {
                        let found = if let Some(cached) = self.ty_memo.get(&m) {
                            cached.clone()
                        } else if !self.ty_progress.contains(&m) {
                            self.ty_progress.insert(v);
                            self.ty_progress.insert(m);
                            let other = self.compute_ty(m);
                            self.ty_progress.remove(&m);
                            self.ty_progress.remove(&v);
                            other.ok().flatten()
                        } else {
                            None
                        };
                        if let Some(found) = found {
                            if self.is_non_bool_int_or_enum(&found)
                                && non_bool_ty.as_ref().is_none_or(|prev| !self.is_enum(prev))
                            {
                                non_bool_ty = Some(found.clone());
                            }
                            if candidate.is_none() {
                                candidate = Some(found);
                            }
                        }
                    }
                }
                t = if candidate == Some(Ty::Primitive(kind::BOOLEAN))
                    && (non_bool_const || non_bool_ty.is_some())
                {
                    non_bool_ty.or_else(|| Some(int_ty(self.f.vn(v).get_size())))
                } else {
                    candidate
                };
            }
            self.ty_high_progress.remove(&h);
        }
        self.ty_memo.insert(v, t.clone());
        Ok(t)
    }

    pub(super) fn compute_ty(&mut self, v: VarnodeId) -> R<Option<Ty>> {
        let ty = self.compute_whole_ty(v)?;
        // A call whose 64-bit result the machine reads only the low half of.
        if self
            .def(v)
            .is_some_and(|op| matches!(op.code(), OpCode::Call | OpCode::Callind))
            && let Some((low, _)) = ty
                .as_ref()
                .and_then(|t| self.low_half(t, self.f.vn(v).get_size()))
        {
            return Ok(Some(low));
        }
        Ok(ty)
    }

    fn compute_whole_ty(&mut self, v: VarnodeId) -> R<Option<Ty>> {
        if let Some((ri, ai)) = self
            .eh
            .as_ref()
            .and_then(|eh| eh.catch_ex_loads.get(&v).copied())
            && let Some(eh::HandlerKind::Catches(arms)) =
                self.eh.as_ref().map(|eh| &eh.regions[ri].handler)
        {
            return Ok(Some(arms[ai].catch_ty.clone()));
        }
        if self.eh.is_none()
            && !self.eh_sites.is_empty()
            && self.is_caught_exception(v)
            && let Some(def) = self.rt.library_type("Exception")
        {
            return Ok(Some(Ty::Def {
                def,
                value_type: false,
            }));
        }
        // A parameter an outlined `finally` reads from its frame, round a
        // loop too.
        if self.splices.is_some_and(|s| !s.is_empty())
            && self.space(v) == "stack"
            && let Some(input) = self.kept_input(v)
        {
            return self.ty(input);
        }
        let n = self.f.vn(v);
        if !n.is_constant() {
            match self.sem(v)? {
                Sem::Usage(Usage::String(_)) | Sem::StringAddr => {
                    return Ok(Some(Ty::Primitive(kind::STRING)));
                }
                Sem::PlaceAddr(ty) => return Ok(Some(ty)),
                Sem::UsageAddr(at) if matches!(self.rt.usage(at), Some(Usage::String(_))) => {
                    return Ok(Some(Ty::Primitive(kind::STRING)));
                }
                Sem::Uninit(ty) => return Ok(Some(ty)),
                Sem::Packed | Sem::Wide(_) => {
                    if let Some(t) = self.whole_stack_struct(v) {
                        return Ok(Some(t));
                    }
                    let size = i64::from(n.get_size());
                    if let Some(p) = self.part(v, 0, size)? {
                        return self.part_ty(&p);
                    }
                    if self.sign_extended_part(v)?.is_some() {
                        return Ok(Some(int_ty(n.get_size())));
                    }
                    if let Some((p, src_size, _)) = self.zero_extended_part(v)? {
                        let pty = self.part_ty(&p)?;
                        return Ok(Some(if size == 8 {
                            Ty::Primitive(kind::U8)
                        } else if src_size == 1 && pty == Some(Ty::Primitive(kind::BOOLEAN)) {
                            Ty::Primitive(kind::BOOLEAN)
                        } else {
                            int_ty(n.get_size())
                        }));
                    }
                    if self.shifted_zero_extended_part(v)?.is_some() {
                        return Ok(Some(if size == 8 {
                            Ty::Primitive(kind::U8)
                        } else {
                            int_ty(n.get_size())
                        }));
                    }
                    return Ok(None);
                }
                _ => {}
            }
        }
        if self.space(v) == "stack"
            && let Some(t) = self.stack_types.get(&n.get_offset())
        {
            return Ok(Some(t.clone()));
        }
        let size = n.get_size();
        if n.is_constant() {
            return Ok(None);
        }
        if let Some(ty) = self.merged_results.get(&v) {
            let whole = self.size_of(ty) == i64::from(size);
            return Ok(Some(if whole { ty.clone() } else { int_ty(size) }));
        }
        if let Some(sp) = self.stack_param_of(v)? {
            return Ok(match sp {
                StackParam::Whole(i) => {
                    let p = &self.sig.params[i as usize].ty;
                    Some(if p.by_ref {
                        Ty::Ptr(Box::new(p.ty.clone()))
                    } else {
                        p.ty.clone()
                    })
                }
                StackParam::Part { arg, rel } => {
                    let ty = self.sig.params[usize::from(arg)].ty.ty.clone();
                    self.inside(
                        Place::Pointee {
                            arg,
                            ty: ty.clone(),
                        },
                        &ty,
                        rel as i64,
                    )
                    .and_then(|p| self.place_ty(&p))
                }
                StackParam::MethodInfo => None,
            });
        }
        if self.is_reg_input(v) {
            return Ok(match self.input_arg(v)? {
                Some(i) => {
                    let p = &self.sig.params[i as usize].ty;
                    Some(if p.by_ref {
                        Ty::Ptr(Box::new(p.ty.clone()))
                    } else {
                        p.ty.clone()
                    })
                }
                None => None,
            });
        }
        let Some(op) = self.def(v) else {
            return Ok(None);
        };
        let float = |s: i32| Some(Ty::Primitive(if s == 4 { kind::R4 } else { kind::R8 }));
        // A constant put in a floating-point register is a float.
        if op.code() == OpCode::Copy
            && self.f.vn(op.get_in(0)).is_constant()
            && matches!(size, 4 | 8)
            && self
                .register(v)
                .is_some_and(|r| self.rt.arch.is_float_register(&r))
        {
            return Ok(float(size));
        }
        // `b & 1` of a bool (as code keeps a bool's low bit): the bool.
        if op.code() == OpCode::IntAnd && self.masked_bool(op)?.is_some() {
            return Ok(Some(Ty::Primitive(kind::BOOLEAN)));
        }
        Ok(match op.code() {
            OpCode::Copy | OpCode::Cast | OpCode::Indirect => self.ty(op.get_in(0))?,
            OpCode::Multiequal => {
                let mut found: Option<Ty> = None;
                let mut non_bool_const = false;
                let mut non_bool_ty: Option<Ty> = None;
                let merge = self.f.vn(v).get_def();
                for i in 0..op.num_input() {
                    let inp = op.get_in(i);
                    if merge.is_some_and(|m| self.dead_ways.contains(&(m, i))) {
                        continue;
                    }
                    if self.is_non_bool_const(inp) {
                        non_bool_const = true;
                    }
                    let Some(t) = self.ty(inp)? else {
                        continue;
                    };
                    if self.is_non_bool_int_or_enum(&t)
                        && non_bool_ty.as_ref().is_none_or(|prev| !self.is_enum(prev))
                    {
                        non_bool_ty = Some(t.clone());
                    }
                    match &found {
                        None => found = Some(t),
                        Some(f) if is_ref(f) && is_ref(&t) && *f != t => {
                            found = Some(self.common_ref_type(f, &t));
                        }
                        Some(_) => {}
                    }
                }
                if found == Some(Ty::Primitive(kind::BOOLEAN))
                    && (non_bool_const || non_bool_ty.is_some())
                {
                    non_bool_ty.or_else(|| Some(int_ty(size)))
                } else {
                    found
                }
            }
            OpCode::IntEqual
            | OpCode::IntNotequal
            | OpCode::IntLess
            | OpCode::IntLessequal
            | OpCode::IntSless
            | OpCode::IntSlessequal
            | OpCode::FloatEqual
            | OpCode::FloatNotequal
            | OpCode::FloatLess
            | OpCode::FloatLessequal
            | OpCode::FloatNan
            | OpCode::BoolNegate
            | OpCode::BoolAnd
            | OpCode::BoolOr
            | OpCode::BoolXor => Some(Ty::Primitive(kind::BOOLEAN)),
            OpCode::FloatAdd
            | OpCode::FloatSub
            | OpCode::FloatMult
            | OpCode::FloatDiv
            | OpCode::FloatNeg
            | OpCode::FloatAbs
            | OpCode::FloatSqrt
            | OpCode::FloatCeil
            | OpCode::FloatFloor
            | OpCode::FloatRound
            | OpCode::FloatInt2float
            | OpCode::FloatFloat2float => float(size),
            OpCode::Callother
                if matches!(self.userop(op).as_str(), "NEON_fminnm" | "NEON_fmaxnm")
                    && op.num_input() == 3 =>
            {
                float(size)
            }
            OpCode::Load => match self.sem(op.get_in(1))? {
                Sem::StringAddr => Some(Ty::Primitive(kind::STRING)),
                Sem::PlaceAddr(ty) => Some(ty),
                _ => match self.place_of(op.get_in(1))? {
                    Some(Place::Length(_)) => Some(Ty::Primitive(kind::I4)),
                    // A local an outlined `finally` reads through its frame.
                    Some(Place::Stack(slot)) if self.splices.is_some_and(|s| !s.is_empty()) => {
                        match self.stack_types.get(&slot).cloned() {
                            Some(ty) => Some(ty),
                            None => {
                                let of_slot: Vec<VarnodeId> = (self.members.values().flatten())
                                    .copied()
                                    .filter(|&m| {
                                        self.space(m) == "stack"
                                            && self.f.vn(m).get_offset() == slot
                                            && self.f.vn(m).get_size() == size as i32
                                    })
                                    .collect();
                                let mut found = None;
                                for m in of_slot {
                                    found = self.ty(m)?;
                                    if found.is_some() {
                                        break;
                                    }
                                }
                                found
                            }
                        }
                    }
                    Some(p) => {
                        let p = if self.has_union_siblings(&p) {
                            let want = self.use_type(v, 0)?;
                            let size = i64::from(self.f.vn(v).get_size());
                            self.disambiguate_union_place(p, want.as_ref(), size)
                        } else {
                            p
                        };
                        if let Some((_, sty)) =
                            self.nonsettable_enclosing_struct(&p, i64::from(size), false)
                            && matches!(
                                &p,
                                Place::Inner {
                                    owner,
                                    field,
                                    owner_ty,
                                    ..
                                } if !self.field_visible(*owner, *field)
                                    && self.trivial_getter(*owner, *field, owner_ty).is_none()
                            )
                        {
                            return Ok(Some(sty));
                        }
                        if let Place::Static { owner, field, .. } = &p
                            && !self.field_visible(*owner, *field)
                            && let Some(mi) = self.static_getter(*owner, *field)
                            && let Some(gm) = self.rt.metadata.method(mi)
                        {
                            return Ok(Some(self.rt.registration.ty(gm.return_type)));
                        }
                        let ty = self.place_ty(&p);
                        match ty.as_ref().and_then(|t| self.low_half(t, size)) {
                            Some((low, _)) => Some(low),
                            None => ty,
                        }
                    }
                    None => self
                        .conditional_places(op.get_in(1), self.f.vn(v).get_size())?
                        .map(|(_, _, ty)| ty)
                        .or_else(|| {
                            let a = self.addr_of(op.get_in(1)).ok().flatten()?;
                            let ep = self.place_at_any(a).ok().flatten()?;
                            self.place_ty(&ep).filter(|t| self.is_empty_struct(t))
                        }),
                },
            },
            OpCode::Call => {
                let target = self.target(op);
                match self.callee(op)? {
                    Some(c) => Some(c.ret.clone()),
                    None => match self.rt.helper(target) {
                        Some(Helper::Box) => Some(Ty::Primitive(kind::OBJECT)),
                        Some(Helper::IsAssignableFrom) => Some(Ty::Primitive(kind::BOOLEAN)),
                        Some(Helper::MetadataInitInline)
                            if op.num_input() >= 2
                                && self.sem(op.get_in(1))? == Sem::StringAddr =>
                        {
                            Some(Ty::Primitive(kind::STRING))
                        }
                        Some(Helper::IsInst) => self.class_ty_of(op.get_in(2))?,
                        Some(Helper::ObjectNew | Helper::NewArray) => {
                            self.class_ty_of(op.get_in(1))?
                        }
                        Some(Helper::CompareExchange64) if op.num_input() > 3 => {
                            match self.place_of(op.get_in(1))? {
                                Some(Place::Stack(slot)) => self.stack_types.get(&slot).cloned(),
                                Some(p) => self.place_ty(&p),
                                None => None,
                            }
                            .or_else(|| self.ty(op.get_in(2)).ok().flatten())
                            .or_else(|| self.ty(op.get_in(3)).ok().flatten())
                        }
                        Some(Helper::Libm(m)) => match m {
                            MathFn::Rem { single }
                            | MathFn::Abs { single }
                            | MathFn::Unary { single, .. }
                            | MathFn::Binary { single, .. }
                            | MathFn::Modf { single } => {
                                Some(Ty::Primitive(if single { kind::R4 } else { kind::R8 }))
                            }
                            MathFn::Sincos { .. } => None,
                        },
                        _ => None,
                    },
                }
            }
            OpCode::Callind => {
                if let Some((overridden, _)) = self.callee_overrides.get(&op_key(op)) {
                    return Ok(Some(overridden.ret.clone()));
                }
                match self.sem(op.get_in(0))? {
                    Sem::VSlot {
                        object,
                        slot,
                        interface,
                        ..
                    } => self
                        .virtual_method(object, slot, interface)?
                        .map(|(m, owner)| self.return_type(m, &owner)),
                    Sem::GenericVirtual {
                        spec,
                        method: false,
                        ..
                    } => self.rt.registration.method_spec(spec).and_then(|s| {
                        let m = self.rt.metadata.method(s.method)?;
                        Some(subst(
                            &self.rt.registration.ty(m.return_type),
                            &s.class_args,
                            &s.method_args,
                        ))
                    }),
                    Sem::RgctxFn(spec) => self.rt.metadata.method(spec.method).map(|m| {
                        subst(
                            &self.rt.registration.ty(m.return_type),
                            &spec.class_args,
                            &spec.method_args,
                        )
                    }),
                    _ => match self.f.vn(v).get_def() {
                        Some(d) => match self.delegate_invoke(d).ok().flatten() {
                            Some((_, invoke, dty, _, _)) => {
                                let class = match &dty {
                                    Ty::GenericInst { args, .. } => args.clone(),
                                    _ => Vec::new(),
                                };
                                self.rt.metadata.method(invoke).map(|m| {
                                    subst(&self.rt.registration.ty(m.return_type), &class, &[])
                                })
                            }
                            None => None,
                        },
                        None => None,
                    },
                }
            }
            OpCode::FloatTrunc => {
                match self
                    .rt
                    .arch
                    .float_op(self.rt.image, self.code_address(op.get_addr().get_offset()))
                {
                    Some(FloatOp::FloatToFloat { single, .. }) => {
                        Some(Ty::Primitive(if single { kind::R4 } else { kind::R8 }))
                    }
                    Some(FloatOp::FloatToInt { unsigned, wide, .. }) => {
                        Some(Ty::Primitive(match (unsigned, wide) {
                            (false, false) => kind::I4,
                            (false, true) => kind::I8,
                            (true, false) => kind::U4,
                            (true, true) => kind::U8,
                        }))
                    }
                    None => Some(int_ty(size)),
                }
            }
            // The high half of a 128-bit product, which its variable keeps.
            OpCode::IntMult if size == 16 => self
                .wide_product(v)
                .map(|(signed, _, _)| Ty::Primitive(if signed { kind::I8 } else { kind::U8 })),
            // The low eight bytes of a reference returned with another
            // register (Ghidra's `x0:x1` for an indirect call): the reference.
            OpCode::Subpiece if self.reference_part(op)?.is_some() => self.reference_part(op)?,
            OpCode::IntZext | OpCode::IntSext | OpCode::Subpiece => Some(int_ty(size)),
            _ if size <= 8 => Some(int_ty(size)),
            _ => None,
        })
    }

    /// The reference type of `op`'s value when it is the low eight bytes
    /// of a reference-typed value wider than one register.
    pub(super) fn reference_part(&mut self, op: &PcodeOp) -> R<Option<Ty>> {
        if op.code() != OpCode::Subpiece
            || self.constant(op.get_in(1)) != Some(0)
            || op.get_out().is_none_or(|v| self.f.vn(v).get_size() != 8)
            || self.f.vn(op.get_in(0)).get_size() <= 8
        {
            return Ok(None);
        }
        Ok(self.ty(op.get_in(0))?.filter(is_ref))
    }

    /// The type a variable's uses want: what it is returned as, passed
    /// as, or stored into.
    pub(super) fn use_type(&mut self, v: VarnodeId, depth: u32) -> R<Option<Ty>> {
        if depth > 3 {
            return Ok(None);
        }
        let mut tested = None;
        let mut members = self
            .key(v)
            .and_then(|h| self.members.get(&h).cloned())
            .unwrap_or_default();
        members.push(v);
        for m in members {
            for &use_op in self.f.vn(m).descend() {
                let op = self.op(use_op);
                match op.code() {
                    OpCode::Return if op.num_input() > 1 && op.get_in(1) == m => {
                        return Ok(Some(self.sig.ret.ty.clone()));
                    }
                    OpCode::Call | OpCode::Callind => {
                        if op.code() == OpCode::Call
                            && self.rt.helper(self.target(op)) == Some(Helper::IsInst)
                            && op.num_input() >= 3
                            && op.get_in(1) == m
                            && let Some(t) = self.class_ty_of(op.get_in(2))?
                        {
                            if self.castclass.contains(&use_op) {
                                return Ok(Some(t));
                            }
                            // `x as T`: `x` may be anything.
                            tested = Some(Ty::Primitive(kind::OBJECT));
                            continue;
                        }
                        if let Some((method, types)) = self.call_params(op)?
                            && let Ok(slots) = self.arg_slots(use_op, &types)
                        {
                            let instance = self
                                .rt
                                .metadata
                                .method(method)
                                .is_some_and(|md| md.flags & 0x10 == 0);
                            let param_offset = usize::from(instance);
                            for (k, t) in types.iter().enumerate() {
                                let is_shared_ptr = op.code() == OpCode::Call
                                    && k >= param_offset
                                    && !is_ref(t)
                                    && self.rt.fully_shared_param(
                                        self.target(op),
                                        method,
                                        (k - param_offset) as u32,
                                    );
                                if slots[k] < op.num_input()
                                    && op.get_in(slots[k]) == m
                                    && !matches!(t, Ty::Ptr(_))
                                    && !is_shared_ptr
                                {
                                    return Ok(Some(t.clone()));
                                }
                            }
                        }
                    }
                    OpCode::Store if op.get_in(2) == m => {
                        if let Ok(Some(
                            Place::Field { ty, .. }
                            | Place::Static { ty, .. }
                            | Place::Pointee { ty, .. }
                            | Place::Inner { ty, .. }
                            | Place::Element { element: ty, .. },
                        )) = self.place_of(op.get_in(1))
                        {
                            return Ok(Some(ty));
                        }
                    }
                    OpCode::FloatAdd
                    | OpCode::FloatSub
                    | OpCode::FloatMult
                    | OpCode::FloatDiv
                    | OpCode::FloatNeg
                    | OpCode::FloatAbs
                    | OpCode::FloatSqrt
                    | OpCode::FloatEqual
                    | OpCode::FloatNotequal
                    | OpCode::FloatLess
                    | OpCode::FloatLessequal
                    | OpCode::FloatNan
                    | OpCode::FloatFloat2float
                    | OpCode::FloatTrunc
                    | OpCode::FloatCeil
                    | OpCode::FloatFloor
                    | OpCode::FloatRound => match self.f.vn(m).get_size() {
                        4 => return Ok(Some(Ty::Primitive(kind::R4))),
                        8 => return Ok(Some(Ty::Primitive(kind::R8))),
                        _ => {}
                    },
                    OpCode::Callother
                        if matches!(self.userop(op).as_str(), "NEON_fminnm" | "NEON_fmaxnm")
                            && op.num_input() == 3
                            && (op.get_in(1) == m || op.get_in(2) == m) =>
                    {
                        match self.f.vn(m).get_size() {
                            4 => return Ok(Some(Ty::Primitive(kind::R4))),
                            8 => return Ok(Some(Ty::Primitive(kind::R8))),
                            _ => {}
                        }
                    }
                    OpCode::Copy | OpCode::Cast | OpCode::Multiequal => {
                        if let Some(out) = op.get_out()
                            && self.key(out) != self.key(m)
                        {
                            if let Some(t) = self.ty(out)? {
                                return Ok(Some(t));
                            }
                            if let Some(t) = self.use_type(out, depth + 1)? {
                                return Ok(Some(t));
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        Ok(tested)
    }
}

/// A bit cast between a float and an integer of its size (`fmov w0, s0`,
/// or a float loaded from an integer's place): the `System.BitConverter`
/// method that keeps the bits, and its parameter's type. Pushing one where
/// the other is wanted is never a numeric conversion, which the code
/// makes with its own instructions (`scvtf`, `fcvtzs`).
pub(super) fn bit_cast(have: &Ty, want: &Ty) -> Option<(&'static str, Ty)> {
    let p = Ty::Primitive;
    Some(match (have, want) {
        (Ty::Primitive(kind::R4), Ty::Primitive(kind::I4 | kind::U4)) => {
            ("SingleToInt32Bits", p(kind::R4))
        }
        (Ty::Primitive(kind::I4 | kind::U4), Ty::Primitive(kind::R4)) => {
            ("Int32BitsToSingle", p(kind::I4))
        }
        (Ty::Primitive(kind::R8), Ty::Primitive(kind::I8 | kind::U8)) => {
            ("DoubleToInt64Bits", p(kind::R8))
        }
        (Ty::Primitive(kind::I8 | kind::U8), Ty::Primitive(kind::R8)) => {
            ("Int64BitsToDouble", p(kind::I8))
        }
        _ => return None,
    })
}
