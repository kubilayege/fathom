//! Per-op CIL emission (`emit`) and expression helpers.

use super::parts::StructOf;
use super::tables::RodataTable;
use super::*;

impl<'x, 'e, 'a, 'r> Translator<'x, 'e, 'a, 'r> {
    /// The cast an inlined hierarchy test makes (its failure raises
    /// InvalidCastException), checked where the test is: `_ = (K)object;`.
    /// Later uses still read the object as `K`; the code before them may
    /// have effects the failed cast must come first of.
    pub(super) fn emit_cast_check(&mut self, object: VarnodeId, class: u32) -> R<()> {
        let ty = self.rt.registration.ty(class);
        if !is_ref(&ty) {
            fail!("a cast check to a value type");
        }
        let at = self.asm.position();
        self.load(object, None)?;
        let token = self.e.type_def_or_ref(&ty);
        self.asm.castclass(token);
        self.asm.pop();
        self.asm.mark_cast_check(at);
        Ok(())
    }

    /// Emits one op; true when it ended the block.
    pub(super) fn emit(
        &mut self,
        o: OpId,
        block: i32,
        successors: &HashMap<i32, Vec<i32>>,
        forced: bool,
    ) -> R<bool> {
        let op = self.op(o);
        self.current = Some(o);
        let out = op.get_out();
        let code = op.code();
        if let Some(&x) = self.null_check_ops.get(&o) {
            self.emit_null_check(x)?;
        }
        if self.dropped.contains(&o) || self.inline_skip.contains(&o) {
            return Ok(false);
        }
        if let Some(snaps) = self.addr_snap_ops.get(&o).cloned() {
            self.spill();
            for (u, l) in snaps {
                let ty = self.local_types.get(&l).cloned();
                self.load(u, ty.as_ref())?;
                self.asm.stloc(l);
            }
        }
        if let Some((callee, receiver)) = self.synthetic_calls.get(&o).cloned() {
            self.widen_method(callee.method)?;
            self.load(receiver, None)?;
            let token = self.method_token(callee.method, callee.spec.as_ref());
            self.asm.call(token, true, 1, false);
            return Ok(false);
        }
        if let Some(ec) = self.ext_calls.get(&o).cloned() {
            return self.emit_ext_call(&ec, block, successors);
        }
        if let Some(cw) = self.struct_writes.get(&o).cloned() {
            if let Some(w) = cw {
                self.emit_coalesced_struct_write(w)?;
            }
            return Ok(false);
        }
        if let Some((ctor, args)) = self.base_plans.get(&o).cloned() {
            let m = self.rt.metadata.method(ctor).ok_or("constructor")?;
            self.asm.ldarg(0);
            for (p, &arg) in args.iter().enumerate() {
                let param = self
                    .rt
                    .metadata
                    .parameter(m.parameter_start + p as u32)
                    .ok_or("parameter")?;
                let ty = self.rt.registration.ty(param.type_index);
                self.load(arg, Some(&ty))?;
            }
            self.widen_method(ctor)?;
            let token = self.e.method_ref(ctor, None);
            self.asm.call(token, false, args.len() as i32 + 1, false);
            return Ok(false);
        }
        if let Some((ctor, args)) = self.plans.get(&o).cloned() {
            let m = self.rt.metadata.method(ctor).ok_or("constructor")?;
            for (p, &arg) in args.iter().enumerate() {
                let param = self
                    .rt
                    .metadata
                    .parameter(m.parameter_start + p as u32)
                    .ok_or("parameter")?;
                let ty = self.rt.registration.ty(param.type_index);
                self.load(arg, Some(&ty))?;
            }
            let token = self.e.method_ref(ctor, None);
            self.asm.newobj(token, args.len() as i32);
            self.finish_newobj(op.get_in(1))?;
            return Ok(false);
        }
        // A stepping pointer (or scaled array byte-offset induction) starts or
        // steps: its counter does.
        if let Some(v) = out {
            if let Some(&h) = self.induction_start.get(&v) {
                let c = self.counter(h);
                self.asm.ldc_i4(0);
                self.asm.stloc(c);
                if !self.int_induction_keep_value.contains(&h) {
                    return Ok(false);
                }
            }
            if let Some(&h) = self.induction_step.get(&v) {
                let c = self.counter(h);
                self.asm.ldloc(c);
                self.asm.ldc_i4(1);
                self.asm.binary(0x58);
                self.asm.stloc(c);
                if !self.int_induction_keep_value.contains(&h) {
                    return Ok(false);
                }
            }
        }
        if let Some(v) = out
            && self.merged_results.contains_key(&v)
        {
            if self.is_needed(v) && !self.coalesced_dead.contains(&v) {
                self.load(v, None)?;
                self.store(v)?;
            }
            return Ok(false);
        }
        // Values of skipped computations, and ones nothing reads, need no
        // code.
        if let Some(v) = out
            && !matches!(code, OpCode::Call | OpCode::Callind | OpCode::Store)
        {
            if self.space(v) == "ram" {
                return Ok(false);
            }
            // Reads of the copy read the slot itself, so liveness does not
            // show the copy is wanted.
            self.snapshot_slot_struct(v, op)?;
            // A stack slot may be read through its address, which the
            // varnodes do not show: its writes stay. Otherwise a value no
            // op reads, or whose variable nothing needs, is dead.
            if self.space(v) != "stack"
                && (self.coalesced_dead.contains(&v)
                    || self.f.vn(v).descend().is_empty()
                    || self.key(v).is_none_or(|h| !self.needed.contains(&h)))
            {
                return Ok(false);
            }
            // The bytes of a struct kept on the stack: its fields.
            if self.space(v) == "stack" {
                let off = self.f.vn(v).get_offset();
                if self.struct_slot_for_vn(v).is_some() {
                    if self.is_effective_stack_self_view(o, &mut super::parts::Views::default())? {
                        return Ok(false);
                    }
                    if let Some(zeroing) = self.current.and_then(|c| self.zeroings.get(&c)).cloned()
                    {
                        if let Some((start, ty)) = zeroing {
                            self.zero_slot(start, &ty)?;
                        }
                        return Ok(false);
                    }
                    match code {
                        OpCode::Indirect if self.folded_stack_store(op) => {
                            self.store_slot_fields(v, op)?
                        }
                        OpCode::Indirect | OpCode::Multiequal => {}
                        _ => self.store_slot_fields(v, op)?,
                    }
                    return Ok(false);
                }
                if self.is_stack_self_view(op)
                    && !self.packed_merge_stores.contains_key(&v)
                    && !self.stack_range_has_types(off, self.f.vn(v).get_size())
                {
                    return Ok(false);
                }
                if self.unread_records.contains(&v) {
                    return Ok(false);
                }
                if self.is_contested_stack_offset(off) && !self.contested_spills.contains(&v) {
                    match code {
                        OpCode::Indirect if !self.folded_stack_store(op) => return Ok(false),
                        OpCode::Multiequal => return Ok(false),
                        _ => fail!("a contested stack struct slot with no active type"),
                    }
                }
            }
            match self.sem(v)? {
                Sem::Value => {}
                Sem::Usage(Usage::String(index)) => {
                    if self.space(v) == "stack"
                        && code != OpCode::Multiequal
                        && (code != OpCode::Indirect || self.folded_stack_store(op))
                    {
                        let text = self
                            .rt
                            .metadata
                            .string_literal(index)
                            .ok_or("string literal")?
                            .to_string();
                        let token = self.e.user_string(&text);
                        let local = self.merge_local(v, Some(&Ty::Primitive(kind::STRING)))?;
                        self.asm.ldstr(token);
                        self.asm.stloc(local);
                    } else {
                        self.emit_merged_string(v, index)?;
                    }
                    return Ok(false);
                }
                Sem::UsageAddr(at) => {
                    if let Some(Usage::String(index)) = self.rt.usage(at)
                        && self.feeds_string_addr(v)?
                    {
                        let text = self
                            .rt
                            .metadata
                            .string_literal(index)
                            .ok_or("string literal")?
                            .to_string();
                        let token = self.e.user_string(&text);
                        self.asm.ldstr(token);
                        self.store_direct(v)?;
                    }
                    return Ok(false);
                }
                Sem::Statics(_) | Sem::Addr(_) => {
                    return Ok(false);
                }
                Sem::StringAddr => {
                    if code == OpCode::Load
                        && let Some(RodataTable::Strings { index, literals }) =
                            self.rodata_table(op)
                    {
                        self.emit_rodata_strings(v, index, &literals)?;
                    } else if matches!(code, OpCode::Copy | OpCode::Cast)
                        && self.key(v) != self.key(op.get_in(0))
                    {
                        match self.slot_of(op.get_in(0))? {
                            Holder::Arg(a) => self.asm.ldarg(a),
                            Holder::Local(l) => self.asm.ldloc(l),
                        }
                        self.store_direct(v)?;
                    }
                    return Ok(false);
                }
                Sem::PlaceAddr(_) => return Ok(false),
                Sem::Uninit(_) => {
                    let holder = self.uninit_origin(v)?;
                    if self.constructed.contains(&holder) {
                        if matches!(code, OpCode::Copy | OpCode::Cast)
                            && self.key(v) != self.key(holder)
                        {
                            if self.uninit_copy_needs_store(v)? {
                                if let Holder::Local(l) = self.holder_of(v)?
                                    && let Some(t) = self.local_types.get(&l).cloned()
                                    && self.is_struct(&t)
                                {
                                    self.build_struct(holder, &t)?;
                                    self.asm.stloc(l);
                                } else {
                                    self.load(holder, None)?;
                                    self.store_direct(v)?;
                                }
                            }
                            self.written_uninits.insert(v);
                        } else if code == OpCode::Indirect {
                            if self.folded_stack_store(op) {
                                let want = self.ty(v)?;
                                let local = self.merge_local(v, want.as_ref())?;
                                let of_struct = self
                                    .local_types
                                    .get(&local)
                                    .filter(|t| self.is_struct(t))
                                    .cloned();
                                if self.holder_of(holder).ok() == Some(Holder::Local(local)) {
                                } else if let Some(t) = of_struct {
                                    self.build_struct(holder, &t)?;
                                    self.asm.stloc(local);
                                } else {
                                    self.load(holder, want.as_ref())?;
                                    self.asm.stloc(local);
                                }
                                self.written_uninits.insert(v);
                            } else if self.key(v) == self.key(op.get_in(0))
                                && self.written_uninits.contains(&op.get_in(0))
                            {
                                self.written_uninits.insert(v);
                            }
                        } else if self.key(v) == self.key(holder) {
                            self.written_uninits.insert(v);
                        }
                    }
                    return Ok(false);
                }
                Sem::Mixed(msg) if self.space(v) == "stack" => fail!("{msg}"),
                // Read field by field where used; what it is made of is
                // kept as it is now.
                Sem::Packed => {
                    if self.space(v) == "stack"
                        && code == OpCode::Piece
                        && !self.stack_range_has_types(
                            self.f.vn(v).get_offset(),
                            self.f.vn(v).get_size(),
                        )
                    {
                        self.snapshot_inputs(op)?;
                        return Ok(false);
                    }
                    if self.space(v) == "stack"
                        && code != OpCode::Multiequal
                        && (code != OpCode::Indirect || self.folded_stack_store(op))
                    {
                        let src = if matches!(code, OpCode::Copy | OpCode::Cast | OpCode::Indirect)
                        {
                            op.get_in(0)
                        } else {
                            v
                        };
                        let slot = self.f.vn(v).get_offset();
                        let want = self.stack_types.get(&slot).cloned();
                        let local = self.merge_local(v, want.as_ref())?;
                        let self_struct = want.as_ref().is_some_and(|w| {
                            self.is_struct(w)
                                && matches!(
                                    self.struct_of(src, w),
                                    Ok(StructOf::At(Place::Local { local: l, .. })) if l == local
                                )
                        });
                        if !self_struct {
                            self.load(src, want.as_ref())?;
                            self.asm.stloc(local);
                        }
                        return Ok(false);
                    }
                    if self.is_needed(v) {
                        self.snapshot_inputs(op)?;
                        // A struct variable (a parameter, say) given new
                        // bytes.
                        if let Some(t) = self.struct_variable(v)? {
                            if code == OpCode::Multiequal
                                || (code == OpCode::Indirect
                                    && !self.folded_stack_store(op)
                                    && self.key(op.get_in(0)) == self.key(v))
                            {
                                return Ok(false);
                            }
                            let target = self.holder_of(v)?;
                            let self_copy = match self.struct_of(v, &t)? {
                                StructOf::At(Place::Local { local, .. }) => {
                                    target == Holder::Local(local)
                                }
                                StructOf::At(Place::Pointee { arg, .. }) => {
                                    target == Holder::Arg(arg)
                                }
                                _ => false,
                            };
                            if !self_copy {
                                match target {
                                    Holder::Local(l) if self.is_zero(v) => {
                                        self.asm.ldloca(l);
                                        let token = self.e.type_def_or_ref(&t);
                                        self.asm.initobj(token);
                                    }
                                    Holder::Local(l) => {
                                        self.build_struct(v, &t)?;
                                        self.asm.stloc(l);
                                    }
                                    Holder::Arg(a) => {
                                        self.build_struct(v, &t)?;
                                        self.asm.starg(a);
                                    }
                                }
                            }
                        } else if let Some(&merge_out) = self.packed_merge_stores.get(&v) {
                            let want = self.ty(merge_out)?;
                            self.load(v, want.as_ref())?;
                            self.store_direct(v)?;
                        } else {
                            self.maybe_snapshot_packed_slot_read(v, op)?;
                        }
                    }
                    return Ok(false);
                }
                Sem::Wide(a) => {
                    if self.is_needed(v) {
                        self.copy_wide(v, &a)?;
                        // One arm of a merge: the struct also goes to the
                        // variable the other arms are kept in.
                        if code != OpCode::Multiequal
                            && let Some(t) = self.struct_variable(v)?
                            && self.size_of(&t) == i64::from(self.f.vn(v).get_size())
                        {
                            let holder = self.holder_of(v)?;
                            self.build_struct(v, &t)?;
                            match holder {
                                Holder::Local(l) => self.asm.stloc(l),
                                Holder::Arg(a) => self.asm.starg(a),
                            }
                        }
                    }
                    return Ok(false);
                }
                _ => return Ok(false),
            }
        }
        match code {
            OpCode::Indirect if self.folded_stack_store(op) => {
                let v = out.unwrap();
                let value = op.get_in(0);
                let mut want = self.ty(value)?;
                let local = self.merge_local(v, want.as_ref())?;
                if want.is_none() {
                    want = self.local_types.get(&local).cloned();
                }
                // A float kept in an integer's slot, or the other way: its bits.
                if let (Some(have), Some(lt)) = (&want, self.local_types.get(&local))
                    && super::values::bit_cast(have, lt).is_some()
                {
                    want = Some(lt.clone());
                }
                // A value wider than the slot's variable (an 8-byte store
                // into a slot that holds an `int`): the variable keeps only
                // some of its bytes.
                if self
                    .stack_local_ty(local, self.f.vn(v).get_offset())
                    .is_some_and(|lt| {
                        !self.is_struct(&lt)
                            && self.size_of(&lt) < i64::from(self.f.vn(v).get_size())
                    })
                {
                    fail!("a store wider than its stack variable");
                }
                // A literal of the same variable is not in it: it is written
                // where it is used.
                if self.holder_of(value).ok() != Some(Holder::Local(local))
                    || matches!(self.sem(value)?, Sem::Usage(_))
                {
                    self.load(value, want.as_ref())?;
                    self.asm.stloc(local);
                }
            }
            OpCode::Indirect | OpCode::Multiequal => {}
            OpCode::Piece
                if out.is_some_and(|v| self.space(v) == "stack")
                    && self.emit_stack_piece(out.unwrap(), op)? => {}
            OpCode::IntLeft
                if out.is_some_and(|v| self.space(v) == "stack")
                    && self.emit_stack_shifted(out.unwrap(), op)? => {}
            OpCode::IntAnd
                if out.is_some_and(|v| self.space(v) == "stack")
                    && self.emit_stack_mask(out.unwrap(), op)? => {}
            OpCode::Copy
                if out.is_some_and(|v| self.space(v) == "stack")
                    && self.f.vn(op.get_in(0)).is_constant()
                    && self.emit_stack_zero(out.unwrap(), op)? => {}
            OpCode::Copy | OpCode::Cast => {
                let v = out.unwrap();
                let src = self.resolve_alias(op.get_in(0));
                // A `ref` parameter is read where it is used.
                if self.byref_arg(src)?.is_some() {
                    return Ok(false);
                }
                if !self.f.vn(src).is_constant()
                    && self.key(src) == self.key(v)
                    && !self.f.vn(src).is_input()
                {
                    return Ok(false);
                }
                let holder_ty = match self.holder_of(v).ok() {
                    Some(Holder::Local(l)) => self.local_types.get(&l).cloned(),
                    Some(Holder::Arg(a)) => {
                        let p = &self.sig.params[usize::from(a)].ty;
                        (!p.by_ref).then(|| p.ty.clone())
                    }
                    None => None,
                };
                let is_zero_const = self.constant(src) == Some(0);
                // When the destination variable/parameter holds a struct, the
                // store must receive that struct type (never a raw scalar from
                // downstream `use_type`, which would emit `(StructType)int`).
                let want = if let Some(ht) = holder_ty.as_ref()
                    && (self.is_struct(ht)
                        || ((is_zero_const || self.is_zero(src))
                            && (matches!(ht, Ty::Var(_) | Ty::MVar(_)) || is_ref(ht))))
                {
                    Some(ht.clone())
                } else {
                    match self.ty(v)? {
                        Some(t) => Some(t),
                        None => self.use_type(v, 0)?.or_else(|| holder_ty.clone()),
                    }
                };
                if !self.f.vn(src).is_constant()
                    && !self.deferred_vn.contains_key(&src)
                    && self.sem(src)? == Sem::Value
                    && self.holder_of(src).ok() == self.holder_of(v).ok()
                    && self.holder_of(v).is_ok()
                {
                    return Ok(false);
                }
                // Null, by way of a zeroed struct with one reference.
                if !is_zero_const
                    && self.is_zero(src)
                    && holder_ty.as_ref().is_some_and(is_ref)
                    && self.inline_targets.last() != Some(&v)
                    && let Holder::Local(l) = self.holder_of(v)?
                {
                    self.asm.ldnull();
                    self.asm.stloc(l);
                    return Ok(false);
                }
                let built_holder_struct = holder_ty
                    .as_ref()
                    .is_some_and(|ht| self.is_struct(ht) && want.as_ref() == Some(ht));
                match want {
                    // A struct variable given the bytes of a struct (zero
                    // constants go through `load`, which emits `initobj`;
                    // non-zero constants still go through `build_struct` for
                    // single-field wrapper structs).
                    Some(t)
                        if !is_zero_const
                            && self.is_struct(&t)
                            && self.struct_value(src)?.as_ref() != Some(&t) =>
                    {
                        let target = self.holder_of(v)?;
                        let self_copy = match self.struct_of(src, &t)? {
                            StructOf::At(Place::Local { local, .. }) => {
                                target == Holder::Local(local)
                            }
                            StructOf::At(Place::Pointee { arg, .. }) => target == Holder::Arg(arg),
                            _ => false,
                        };
                        if self_copy {
                            return Ok(false);
                        }
                        self.build_struct(src, &t)?;
                    }
                    _ => self.load(src, want.as_ref())?,
                }
                if built_holder_struct {
                    if self.inline_targets.last() != Some(&v) {
                        match self.holder_of(v)? {
                            Holder::Arg(a) => self.asm.starg(a),
                            Holder::Local(l) => self.asm.stloc(l),
                        }
                    }
                } else {
                    self.store(v)?;
                }
            }
            OpCode::Load => {
                let v = out.unwrap();
                if let Some((ri, ai)) = self
                    .eh
                    .as_ref()
                    .and_then(|eh| eh.catch_ex_loads.get(&v).copied())
                {
                    if let Some(eh::HandlerKind::Catches(arms)) =
                        self.eh.as_ref().map(|eh| &eh.regions[ri].handler)
                        && let Some(l) = arms[ai].ex_local
                    {
                        self.asm.ldloc(l);
                        self.store(v)?;
                    }
                    return Ok(false);
                }
                if self.sem(op.get_in(1))? == Sem::StringAddr {
                    match self.slot_of(op.get_in(1))? {
                        Holder::Arg(a) => self.asm.ldarg(a),
                        Holder::Local(l) => self.asm.ldloc(l),
                    }
                    self.store(v)?;
                    return Ok(false);
                }
                if matches!(self.sem(op.get_in(1))?, Sem::PlaceAddr(_)) {
                    let l = self.place_addr_local(op.get_in(1))?;
                    self.asm.ldloc(l);
                    self.store(v)?;
                    return Ok(false);
                }
                match self.place_of(op.get_in(1))? {
                    Some(Place::Stack(slot)) => {
                        let want = self.ty(v)?;
                        let local = self.stack_local(slot, want.as_ref())?;
                        // A load wider than the slot's variable reads bytes
                        // the variable does not have.
                        if self
                            .stack_local_ty(local, self.f.vn(v).get_offset())
                            .is_some_and(|lt| {
                                !self.is_struct(&lt)
                                    && self.size_of(&lt) < i64::from(self.f.vn(v).get_size())
                            })
                        {
                            fail!("a load wider than its stack variable");
                        }
                        self.asm.ldloc(local);
                    }
                    Some(p) => {
                        let p = if self.has_union_siblings(&p) {
                            let want = self.use_type(v, 0)?;
                            let size = i64::from(self.f.vn(v).get_size());
                            self.disambiguate_union_place(p, want.as_ref(), size)
                        } else {
                            p
                        };
                        // The first field of a struct, loaded into the
                        // variable of that struct (one field the size of the
                        // struct): the struct.
                        let wanted = match self.holder_of(v)? {
                            Holder::Local(l) => self.local_types.get(&l).cloned(),
                            Holder::Arg(_) => None,
                        };
                        let whole = wanted.filter(|w| self.is_struct(w)).and_then(|w| {
                            if self.size_of(&w) != i64::from(self.f.vn(v).get_size()) {
                                return None;
                            }
                            let outer = self.enclosing(&p, &w)?;
                            (self.inside(outer.clone(), &w, 0).as_ref() == Some(&p))
                                .then_some((outer, w))
                        });
                        match whole {
                            Some((outer, ty)) => {
                                self.load_struct(&outer, &ty)?;
                                if let Holder::Local(l) = self.holder_of(v)? {
                                    self.asm.stloc(l);
                                    return Ok(false);
                                }
                            }
                            None => self.load_place_as(&p, self.f.vn(v).get_size())?,
                        }
                    }
                    None => {
                        if let Some((idx, cases, ty)) =
                            self.conditional_places(op.get_in(1), self.f.vn(v).get_size())?
                        {
                            self.emit_conditional_load(idx, &cases, &ty)?;
                        } else if let Some(RodataTable::Scalars {
                            index,
                            size,
                            values,
                        }) = self.rodata_table(op)
                        {
                            self.emit_rodata_scalars(v, index, size, &values)?;
                        } else if let Some(a) = self.addr_of(op.get_in(1))?
                            && let Some(ep) = self.place_at_any(a)?
                            && let Some(ety) = self.place_ty(&ep)
                            && self.is_empty_struct(&ety)
                        {
                            let local = self.fill(&ety, &[])?;
                            self.asm.ldloc(local);
                        } else if self.f.vn(v).get_size() == 8
                            && self.is_pairip_usage_address(op.get_in(1))
                        {
                            fail!("metadata usage encrypted by PairIP");
                        } else {
                            fail!("a load from an address not understood");
                        }
                    }
                }
                self.store(v)?;
            }
            OpCode::Store => {
                let value = op.get_in(2);
                let mut place = self.place_of(op.get_in(1))?;
                if let Some(p) = place.take_if(|p| self.has_union_siblings(p)) {
                    let want = self.ty(value)?;
                    let size = i64::from(self.f.vn(value).get_size());
                    place = Some(self.disambiguate_union_place(p, want.as_ref(), size));
                }
                // Several fields at once, or a struct's bytes.
                let wide = match &place {
                    Some(Place::Stack(_)) | None => false,
                    Some(p) => self
                        .place_ty(p)
                        .is_some_and(|t| i64::from(self.f.vn(value).get_size()) > self.size_of(&t)),
                };
                if wide || (place.is_some() && self.structy(value)?) {
                    let a = self
                        .addr_of(op.get_in(1))?
                        .ok_or("a store of several fields")?;
                    return self.store_fields(&a, value).map(|_| false);
                }
                match place {
                    Some(Place::Stack(slot)) => {
                        let mut want = self.ty(value)?;
                        let local = self.stack_local(slot, want.as_ref())?;
                        if want.is_none() {
                            want = self.local_types.get(&local).cloned();
                        }
                        self.load(value, want.as_ref())?;
                        self.asm.stloc(local);
                    }
                    Some(p) => {
                        let store_size = i64::from(self.f.vn(value).get_size());
                        let is_zero = self.is_zero(value);
                        if let Some((outer, sty)) =
                            self.nonsettable_enclosing_struct(&p, store_size, !is_zero)
                        {
                            if is_zero {
                                self.store_default(&outer, &sty)?;
                            } else {
                                self.store_place(&outer, |t| t.build_struct(value, &sty))?;
                            }
                        } else {
                            let ty = self.place_ty(&p);
                            self.store_place(&p, |t| t.load(value, ty.as_ref()))?;
                        }
                    }
                    None => {
                        let store_size = i64::from(self.f.vn(value).get_size());
                        if let Some((idx, cases, ty)) =
                            self.conditional_places(op.get_in(1), store_size as i32)?
                        {
                            if self.is_struct(&ty) {
                                fail!("a struct stored to one of several places");
                            }
                            self.emit_conditional_store(idx, &cases, value)?;
                            return Ok(false);
                        }
                        if let Some(a) = self.addr_of(op.get_in(1))? {
                            if let Some(ep) = self.place_at_any(a.clone())?
                                && let Some(ety) = self.place_ty(&ep)
                                && self.is_empty_struct(&ety)
                            {
                                self.store_default(&ep, &ety)?;
                                return Ok(false);
                            }
                            if self.is_padding(&a, store_size)? && self.is_padding_value(value)? {
                                return Ok(false);
                            }
                            if store_size > 1 && self.has_field_inside(&a, store_size)? {
                                return self.store_fields(&a, value).map(|_| false);
                            }
                        }
                        fail!("a store to an address not understood")
                    }
                }
            }
            OpCode::Call => {
                if self
                    .eh
                    .as_ref()
                    .is_some_and(|eh| eh.rethrow_calls.contains(&o))
                {
                    self.asm.rethrow();
                    return Ok(true);
                }
                let is_raise = matches!(
                    self.rt.helper(self.target(op)),
                    Some(Helper::Raise | Helper::RaiseNamed(_))
                );
                self.call(op)?;
                return Ok(is_raise);
            }
            OpCode::Callind => return self.call_indirect(op).map(|_| false),
            OpCode::Branch => {
                if self.has_edge_place_loads(block)
                    || self.has_edge_stack_stores(block)
                    || self.block_end_counter_steps.contains_key(&block)
                {
                    self.spill();
                }
                self.emit_block_end_counter_steps(block);
                let next = *successors
                    .get(&block)
                    .and_then(|s| s.first())
                    .ok_or("branch")?;
                self.emit_jump(block, next)?;
                return Ok(true);
            }
            OpCode::Cbranch => {
                if self
                    .eh
                    .as_ref()
                    .is_some_and(|eh| eh.endfinally_ops.contains(&o))
                {
                    self.asm.endfinally();
                    return Ok(true);
                }
                if self.has_edge_place_loads(block)
                    || self.has_edge_stack_stores(block)
                    || self.block_end_counter_steps.contains_key(&block)
                {
                    self.spill();
                }
                self.emit_block_end_counter_steps(block);
                let outs = successors.get(&block).cloned().unwrap_or_default();
                if forced || outs.len() == 1 {
                    if !self.checks_after.contains_key(&block) {
                        self.emit_block_checks(block)?;
                    }
                    if let Some(&(object, class)) = self.cast_checks.get(&block) {
                        self.emit_cast_check(object, class)?;
                    }
                    self.emit_jump(block, outs[0])?;
                    return Ok(true);
                }
                let (false_out, true_out) = (outs[0], outs[1]);
                let flip = if let Some(f) =
                    self.emit_shifted_packed_branch(op.get_in(1), op.is_boolean_flip())?
                {
                    f
                } else {
                    self.emit_branch_condition(op, op.get_in(1), op.is_boolean_flip())?
                };
                let mut trampolines = Vec::new();
                let t = self.branch_label(block, true_out, &mut trampolines);
                if flip {
                    self.asm.brfalse(t);
                } else {
                    self.asm.brtrue(t);
                }
                self.emit_jump(block, false_out)?;
                self.emit_trampolines(&trampolines)?;
                return Ok(true);
            }
            OpCode::Branchind => {
                self.emit_branchind(o, block, successors, forced)?;
                return Ok(true);
            }
            OpCode::Return => {
                if op.get_halt_type() != 0 {
                    // After a method that never returns: C# still wants the
                    // body to end.
                    let in_eh = self.eh.as_ref().is_some_and(|eh| eh.in_region(block));
                    if !in_eh && !self.sig.ret.by_ref {
                        let ret = self.sig.ret.ty.clone();
                        let has_val = ret != Ty::Primitive(kind::VOID);
                        if has_val {
                            self.load_default(&ret);
                        }
                        self.asm.ret(has_val);
                        return Ok(true);
                    }
                    self.asm.ldnull();
                    self.asm.throw();
                    return Ok(true);
                }
                let in_eh = self.eh.as_ref().is_some_and(|eh| eh.in_region(block));
                let ret = self.sig.ret.ty.clone();
                let has_val = if self.returns_indirect() {
                    let l = self.result_local(&ret);
                    self.asm.ldloc(l);
                    true
                } else if self.sig.ret.by_ref && op.num_input() > 1 {
                    self.load(op.get_in(1), Some(&Ty::Ptr(Box::new(ret.clone()))))?;
                    true
                } else if self.is_struct(&ret) && self.is_empty_struct(&ret) {
                    let l = self.fill(&ret, &[])?;
                    self.asm.ldloc(l);
                    true
                } else if op.num_input() > 1 && self.is_struct(&ret) {
                    self.build_struct(op.get_in(1), &ret)?;
                    true
                } else if op.num_input() > 1 {
                    self.load(op.get_in(1), Some(&ret))?;
                    true
                } else {
                    false
                };
                if in_eh {
                    let (ret_label, ret_local) =
                        match self.eh.as_ref().and_then(|eh| eh.ret_trampoline) {
                            Some(pair) => pair,
                            None => {
                                let lbl = self.asm.label();
                                let loc = has_val.then(|| self.temp(&ret));
                                if let Some(eh) = self.eh.as_mut() {
                                    eh.ret_trampoline = Some((lbl, loc));
                                }
                                (lbl, loc)
                            }
                        };
                    if let Some(l) = ret_local {
                        self.asm.stloc(l);
                    }
                    self.asm.leave(ret_label);
                } else {
                    self.asm.ret(has_val);
                }
                return Ok(true);
            }
            OpCode::IntEqual | OpCode::IntNotequal if self.emit_shifted_packed_zero_cmp(op)? => {}
            OpCode::IntSless | OpCode::IntSlessequal if self.emit_packed_sign_bit_cmp(op)? => {}
            _ => self.arithmetic(op)?,
        }
        Ok(false)
    }

    /// Snapshots a non-stack `Sem::Packed` scalar read from a stack struct slot
    /// (e.g. `unique = Copy stack[slot_field]`) into a temp local when the
    /// underlying struct slot is overwritten before a later use of `v`.
    fn maybe_snapshot_packed_slot_read(&mut self, v: VarnodeId, op: &PcodeOp) -> R<()> {
        if !matches!(op.code(), OpCode::Copy | OpCode::Cast | OpCode::Subpiece)
            || self.snaps.contains_key(&v)
        {
            return Ok(());
        }
        let sz = i64::from(self.f.vn(v).get_size());
        let Some(part) = self.part(v, 0, sz)? else {
            return Ok(());
        };
        let Some(pl) = (match &part {
            super::parts::Part::Place(pl) | super::parts::Part::Wide { place: pl, .. } => Some(pl),
            _ => None,
        }) else {
            return Ok(());
        };
        if !self.place_fields_visible(pl) {
            return Ok(());
        }
        let Some(pty) = self.part_ty(&part)? else {
            return Ok(());
        };
        if self.is_struct(&pty) {
            return Ok(());
        }
        let uses = self.live_uses(v);
        if uses.is_empty()
            || !uses
                .iter()
                .any(|&u| !matches!(self.op(u).code(), OpCode::Piece | OpCode::Multiequal))
        {
            return Ok(());
        }
        let saved = self.current;
        let mut clobbered = false;
        for u in uses {
            self.current = Some(u);
            match self.part(v, 0, sz) {
                Ok(None) => {
                    clobbered = true;
                    break;
                }
                Ok(Some(_)) => {}
                Err(e) => {
                    self.current = saved;
                    return Err(e);
                }
            }
        }
        self.current = saved;
        if clobbered {
            self.emit_part(&part, Some(&pty))?;
            let l = self.temp(&pty);
            self.asm.stloc(l);
            self.snaps.insert(v, l);
        }
        Ok(())
    }

    /// The ops that read `v`, through copies and values computed where used.
    fn live_uses(&self, v: VarnodeId) -> Vec<OpId> {
        let mut uses: Vec<OpId> = Vec::new();
        let mut work = vec![v];
        let mut seen = HashSet::default();
        while let Some(cur) = work.pop() {
            if !seen.insert(cur) || seen.len() > 64 {
                continue;
            }
            for &u in self.f.vn(cur).descend() {
                if self.dropped.contains(&u) {
                    continue;
                }
                let uop = self.op(u);
                if matches!(uop.code(), OpCode::Copy | OpCode::Cast) {
                    if let Some(out) = uop.get_out() {
                        work.push(out);
                    }
                    continue;
                }
                uses.push(u);
                if let Some(out) = uop.get_out()
                    && self.deferred_vn.get(&out) == Some(&u)
                {
                    work.push(out);
                }
            }
        }
        uses
    }

    /// Copies a whole struct read from its stack slot into a local of its own
    /// when the slot is written again before a use of the copy (a slot the
    /// compiler reuses for the next `out` argument, say).
    fn snapshot_slot_struct(&mut self, v: VarnodeId, op: &PcodeOp) -> R<()> {
        if !matches!(op.code(), OpCode::Copy | OpCode::Cast) || self.space(v) == "stack" {
            return Ok(());
        }
        let src = op.get_in(0);
        if self.space(src) != "stack" {
            return Ok(());
        }
        let Some((start, ty)) = self.struct_slot_for_vn(src) else {
            return Ok(());
        };
        let size = i64::from(self.f.vn(v).get_size());
        if self.f.vn(src).get_offset() != start || self.size_of(&ty) != size {
            return Ok(());
        }
        let lo = start as i64;
        let saved = self.current;
        let mut clobbered = false;
        for u in self.live_uses(v) {
            let uop = self.op(u);
            // What a merge takes is written to its variable by the copy.
            if uop.code() == OpCode::Multiequal {
                continue;
            }
            if matches!(uop.code(), OpCode::Call | OpCode::Callind)
                && (1..uop.num_input())
                    .all(|i| self.root(uop.get_in(i)) != src || self.dead_args.contains(&(u, i)))
            {
                continue;
            }
            self.current = Some(u);
            let holds = self.slot_range_still_holds(
                src,
                lo,
                lo.wrapping_add(size),
                &mut super::parts::Views::default(),
            );
            self.current = saved;
            if !holds? {
                clobbered = true;
                break;
            }
        }
        if clobbered {
            let place = Place::Slot {
                start,
                ty: ty.clone(),
            };
            self.load_struct(&place, &ty)?;
            let l = self.temp(&ty);
            self.asm.stloc(l);
            self.wide_structs.insert(v, (l, ty));
        }
        Ok(())
    }

    /// The local a struct `v` is a copy of was kept in, if any.
    pub(super) fn kept_struct(&self, mut v: VarnodeId) -> Option<(u16, Ty)> {
        for _ in 0..16 {
            if let Some(kept) = self.wide_structs.get(&v) {
                return Some(kept.clone());
            }
            match self.def(v) {
                Some(d) if matches!(d.code(), OpCode::Copy | OpCode::Cast) => v = d.get_in(0),
                _ => return None,
            }
        }
        None
    }

    /// Whether every field referenced along `p` is directly visible (not a
    /// private field of another assembly), so eagerly reading `p` will
    /// never fail on an inaccessible field.
    pub(super) fn place_fields_visible(&self, p: &Place) -> bool {
        match p {
            Place::Inner {
                outer,
                owner,
                field,
                ..
            } => self.field_visible(*owner, *field) && self.place_fields_visible(outer),
            Place::Field { owner, field, .. } | Place::Static { owner, field, .. } => {
                self.field_visible(*owner, *field)
            }
            _ => true,
        }
    }

    /// When `v` is a `Sem::Packed` multi-field struct whose top byte range
    /// `[width - w, width)` holds a signed/32-bit integer or enum field,
    /// returns that field part so `v < 0` (`tbnz reg, #63`) lowers to `field < 0`.
    fn packed_sign_bit_part(&mut self, v: VarnodeId) -> R<Option<(super::parts::Part, Ty)>> {
        if self.sem(v)? != Sem::Packed {
            return Ok(None);
        }
        let width = i64::from(self.f.vn(v).get_size());
        if self.part(v, 0, width)?.is_some() {
            return Ok(None);
        }
        for w in [4i64, 2, 1] {
            if w >= width {
                continue;
            }
            if let Some(part) = self.part(v, width - w, w)?
                && let Some(pty) = self.part_ty(&part)?
            {
                let ok = matches!(
                    (w, &pty),
                    (4, Ty::Primitive(kind::I4))
                        | (2, Ty::Primitive(kind::I2))
                        | (1, Ty::Primitive(kind::I1))
                );
                if ok {
                    return Ok(Some((part, pty)));
                }
            }
        }
        Ok(None)
    }

    /// Lowers `IntSless(packed, 0)` / `IntSlessequal(0, packed)` testing the
    /// sign bit of a packed struct's top integer field (e.g. `tbnz x20, #63`).
    fn emit_packed_sign_bit_cmp(&mut self, op: &PcodeOp) -> R<bool> {
        let (a, b) = (op.get_in(0), op.get_in(1));
        let (packed, negate) = match op.code() {
            OpCode::IntSless if self.constant(b) == Some(0) => (a, false),
            OpCode::IntSlessequal if self.constant(a) == Some(0) => (b, true),
            _ => return Ok(false),
        };
        let Some((part, pty)) = self.packed_sign_bit_part(packed)? else {
            return Ok(false);
        };
        self.emit_part(&part, Some(&pty))?;
        self.asm.ldc_i4(0);
        self.asm.compare(4); // clt
        if negate {
            self.asm.ldc_i4(0);
            self.asm.compare(1); // ceq (invert)
        }
        self.store(op.get_out().unwrap())?;
        Ok(true)
    }

    /// Lowers `IntEqual(x, 0)` / `IntNotequal(x, 0)` where `x` is a
    /// `Sem::Packed` masked/shifted single scalar field (e.g. `tst x1,
    /// #0xff00000000` testing a struct's `bool` field at offset 4) directly to
    /// an unshifted comparison on that field.
    fn emit_shifted_packed_zero_cmp(&mut self, op: &PcodeOp) -> R<bool> {
        if self.type_test(op)?.is_some() {
            return Ok(false);
        }
        let (a, b) = (op.get_in(0), op.get_in(1));
        let packed = if self.constant(b) == Some(0) {
            a
        } else if self.constant(a) == Some(0) {
            b
        } else {
            return Ok(false);
        };
        if self.sem(packed)? != Sem::Packed {
            return Ok(false);
        }
        let Some((part, _, src_size)) = self.shifted_zero_extended_part(packed)? else {
            return Ok(false);
        };
        let pty = self.part_ty(&part)?;
        if src_size == 1 && pty == Some(Ty::Primitive(kind::BOOLEAN)) {
            self.emit_part(&part, Some(&Ty::Primitive(kind::BOOLEAN)))?;
            if op.code() == OpCode::IntEqual {
                self.asm.ldc_i4(0);
                self.asm.compare(1);
            }
        } else {
            self.emit_part(&part, None)?;
            if src_size == 8 {
                self.asm.ldc_i8(0);
            } else {
                self.asm.ldc_i4(0);
            }
            if op.code() == OpCode::IntEqual {
                self.asm.compare(1); // ceq
            } else {
                self.asm.compare(3); // cgt.un (nonzero)
            }
        }
        self.store(op.get_out().unwrap())?;
        Ok(true)
    }

    /// Fast-path for a `Cbranch` whose deferred condition is `IntEqual`/`IntNotequal`
    /// of a shifted packed scalar field against zero (e.g. `tst x19, #0xff00000000; b.eq`).
    fn emit_shifted_packed_branch(&mut self, v: VarnodeId, flip: bool) -> R<Option<bool>> {
        let mut cur = v;
        let mut flip = flip;
        let mut negates: Vec<OpId> = Vec::new();
        for _ in 0..4 {
            cur = self.resolve_alias(cur);
            let Some(&def) = self.deferred_vn.get(&cur) else {
                return Ok(None);
            };
            if self.deferred_emitted.contains(&def) {
                return Ok(None);
            }
            let op = self.op(def);
            match op.code() {
                OpCode::BoolNegate => {
                    negates.push(def);
                    flip = !flip;
                    cur = op.get_in(0);
                    continue;
                }
                OpCode::IntEqual | OpCode::IntNotequal if self.type_test(op)?.is_none() => {
                    let (a, b) = (op.get_in(0), op.get_in(1));
                    let packed = if self.constant(b) == Some(0) {
                        a
                    } else if self.constant(a) == Some(0) {
                        b
                    } else {
                        return Ok(None);
                    };
                    if self.sem(packed)? != Sem::Packed {
                        return Ok(None);
                    }
                    let Some((part, _, src_size)) = self.shifted_zero_extended_part(packed)? else {
                        return Ok(None);
                    };
                    for n in negates {
                        self.deferred_emitted.insert(n);
                    }
                    self.deferred_emitted.insert(def);
                    let prev = self.current;
                    self.current = Some(def);
                    let pty = self.part_ty(&part)?;
                    if src_size == 1 && pty == Some(Ty::Primitive(kind::BOOLEAN)) {
                        self.emit_part(&part, Some(&Ty::Primitive(kind::BOOLEAN)))?;
                    } else {
                        self.emit_part(&part, None)?;
                    }
                    self.current = prev;
                    let is_eq = op.code() == OpCode::IntEqual;
                    return Ok(Some(if is_eq { !flip } else { flip }));
                }
                OpCode::IntSless | OpCode::IntSlessequal => {
                    let (a, b) = (op.get_in(0), op.get_in(1));
                    let (packed, invert) = match op.code() {
                        OpCode::IntSless if self.constant(b) == Some(0) => (a, false),
                        OpCode::IntSlessequal if self.constant(a) == Some(0) => (b, true),
                        _ => return Ok(None),
                    };
                    let prev = self.current;
                    self.current = Some(def);
                    let found = self.packed_sign_bit_part(packed);
                    self.current = prev;
                    let Some((part, pty)) = found? else {
                        return Ok(None);
                    };
                    for n in negates {
                        self.deferred_emitted.insert(n);
                    }
                    self.deferred_emitted.insert(def);
                    let prev = self.current;
                    self.current = Some(def);
                    self.emit_part(&part, Some(&pty))?;
                    self.current = prev;
                    self.asm.ldc_i4(0);
                    self.asm.compare(4); // clt: 1 iff field < 0
                    return Ok(Some(if invert { !flip } else { flip }));
                }
                _ => return Ok(None),
            }
        }
        Ok(None)
    }

    pub(super) fn element_index(&mut self, index: Option<Index>, constant: i64) -> R<()> {
        match index {
            Some(Index::Counter(h)) => {
                let counter = self.counter(h);
                self.asm.ldloc(counter);
                self.add_index_constant(constant);
            }
            Some(Index::Value(i)) => {
                if let Some(&l) = self.current.and_then(|o| self.addr_snaps.get(&(o, i))) {
                    self.asm.ldloc(l);
                    if self
                        .local_types
                        .get(&l)
                        .is_some_and(|t| self.size_of(t) == 8)
                    {
                        self.asm.unary(0x69);
                    }
                } else {
                    self.load(i, Some(&Ty::Primitive(kind::I4)))?;
                    if self.f.vn(i).get_size() == 8 {
                        self.asm.unary(0x69);
                    }
                }
                self.add_index_constant(constant);
            }
            None => self.asm.ldc_i4(constant as i32),
        }
        Ok(())
    }

    /// Adds a constant to the index on the stack; a negative one (a header
    /// Clang folded into the index) as a subtraction.
    pub(super) fn add_index_constant(&mut self, constant: i64) {
        match constant {
            0 => {}
            c if c < 0 => {
                self.asm.ldc_i4(c.unsigned_abs() as i32);
                self.asm.binary(0x59);
            }
            c => {
                self.asm.ldc_i4(c as i32);
                self.asm.binary(0x58);
            }
        }
    }

    /// Pushes a branch condition as 0 or 1.
    pub(super) fn condition(&mut self, v: VarnodeId) -> R<()> {
        self.load(v, Some(&Ty::Primitive(kind::BOOLEAN)))
    }

    /// The bool that `op`, an and with 1, keeps the low bit of (widened
    /// first or not): a value C# has as that bool. Only a bool whose
    /// variable keeps it (one assignment) is taken past the widening.
    pub(super) fn masked_bool(&mut self, op: &PcodeOp) -> R<Option<VarnodeId>> {
        if op.code() != OpCode::IntAnd {
            return Ok(None);
        }
        let bool_ty = Some(Ty::Primitive(kind::BOOLEAN));
        for (x, mask) in [(op.get_in(0), op.get_in(1)), (op.get_in(1), op.get_in(0))] {
            if self.constant(mask) != Some(1) {
                continue;
            }
            if self.ty(x)? == bool_ty {
                return Ok(Some(x));
            }
            let mut inner = x;
            for _ in 0..4 {
                match self.def(inner) {
                    Some(d)
                        if matches!(d.code(), OpCode::IntZext | OpCode::Cast | OpCode::Copy) =>
                    {
                        inner = d.get_in(0)
                    }
                    _ => break,
                }
            }
            let single = self.f.vn(inner).is_input()
                || self
                    .key(inner)
                    .is_some_and(|h| self.members.get(&h).is_none_or(|m| m.len() == 1));
            if inner != x && single && self.ty(inner)? == bool_ty && self.sem(inner)? == Sem::Value
            {
                return Ok(Some(inner));
            }
        }
        Ok(None)
    }

    pub(super) fn is_needed(&self, v: VarnodeId) -> bool {
        self.space(v) != "ram" && self.key(v).is_some_and(|h| self.needed.contains(&h))
    }
}
