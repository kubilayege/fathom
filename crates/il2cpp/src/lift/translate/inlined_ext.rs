//! General matcher and rewriter for inlined external assembly methods.
//!
//! Matches caller SSA p-code subgraphs (after `find_dispatches`, `skippable`,
//! `recover_list_adds`, and `recover_list_clears`, and before `plan_eh`)
//! against canonical `ExtTemplate`s extracted automatically from `libil2cpp.so`
//! by `crate::lift::ext_templates`. Every match must account for all observable
//! effects (stores, calls, branches, exception paths); partial or ambiguous
//! matches fail closed.

use super::same_code::Code;
use super::shared_dispatch::LiveFlow;
use super::*;
use crate::lift::ext_templates::{
    ClampCmpKind, ExtBody, ExtParamTransform, ExtTemplate, FieldPath, float_struct_lane_count,
    resolve_iface_def,
};
use std::collections::BTreeMap;

#[derive(Clone)]
pub(super) enum ExtArg {
    Vn(VarnodeId),
    ConstF32(u32),
    /// Load a struct value from a memory address (stack slot, field, pointee).
    StructAt(VarnodeId, Ty),
    /// Build an HFA/register-packed struct value from a varnode.
    BuildStruct(VarnodeId, Ty),
    /// Construct a pure-float value type (e.g. `Vector3`) field-by-field from ordered 4-byte lanes.
    FloatStruct {
        ty: Ty,
        lanes: Vec<ExtArg>,
    },
}

#[derive(Clone)]
pub(super) struct ExtCall {
    pub method: u32,
    /// Concrete generic owner type (`Ty::GenericInst`) when `method` belongs to
    /// a generic external value type (e.g. `AsyncUniTaskMethodBuilder<T>`, `UniTask<T>+Awaiter`).
    pub parent_ty: Option<Ty>,
    pub receiver: Option<Place>,
    pub args: Vec<ExtArg>,
    pub returns: bool,
    pub out_vn: Option<VarnodeId>,
    /// When true, store `out_vn` directly into its local (`stloc`) rather than
    /// allowing `self.store` to defer it across a forced block boundary.
    pub store_to_local: bool,
    /// When true, the rewritten call never returns (e.g. a noreturn `ThrowGuard`
    /// block ending in a halt `Return`); emit `ldnull; throw` and end the block.
    pub noreturn_throw: bool,
    /// When `Some((true_dst, false_dst))`, `ExtCall` replaces a `Cbranch` by
    /// emitting the `bool`-returning call and branching directly on its result
    /// (`brtrue true_dst; br false_dst`), ending the block.
    pub branch_on_ret: Option<(i32, i32)>,
    /// Values that are what the call returns: the caller read them from the
    /// receiver, as the inlined method would.
    pub results: Vec<VarnodeId>,
}

/// Inverts `c = orig * k` for finite `f32` constants, failing closed unless
/// round-tripping matches `c_bits` within 2 ULPs.
fn invert_f32_scale(c_bits: u32, k_bits: u32) -> Option<u32> {
    let cf = f32::from_bits(c_bits);
    let kf = f32::from_bits(k_bits);
    if !cf.is_finite() || !kf.is_finite() || kf == 0.0 {
        return None;
    }
    if cf == 0.0 {
        // Preserve -0.0f vs +0.0f sign if needed; both round-trip to 0.0f * k = 0.0f.
        return Some(0.0f32.to_bits());
    }
    let orig = cf / kf;
    if !orig.is_finite() {
        return None;
    }
    // Prefer exact integer (e.g. 90.0f, 180.0f, -90.0f) when round-trip matches within 2 ULPs.
    let rounded = orig.round();
    if (rounded - orig).abs() < 1e-4 {
        let rt = rounded * kf;
        if (rt.to_bits() as i64 - c_bits as i64).abs() <= 2 {
            return Some(rounded.to_bits());
        }
    }
    let rt = orig * kf;
    if (rt.to_bits() as i64 - c_bits as i64).abs() <= 2 {
        Some(orig.to_bits())
    } else {
        None
    }
}

/// Where a matched template lane reads its receiver bytes: a `Load` op, or
/// an SSA version of a Ghidra-promoted `stack` varnode.
#[derive(Clone, Copy)]
pub(super) enum LaneSrc {
    Load(OpId),
    Stack(VarnodeId),
}

impl LaneSrc {
    pub(super) fn load(self) -> Option<OpId> {
        match self {
            LaneSrc::Load(o) => Some(o),
            LaneSrc::Stack(_) => None,
        }
    }
}

#[derive(Clone, Copy)]
enum RawLane {
    Vn(VarnodeId),
    ConstBits(u32),
}

impl<'x, 'e, 'a, 'r> Translator<'x, 'e, 'a, 'r> {
    pub(super) fn ext_call_receiver_stack_range(&self, ec: &ExtCall) -> Option<(i64, i64)> {
        let mut cur = ec.receiver.as_ref()?;
        loop {
            match cur {
                Place::Inner { outer, .. } => cur = outer,
                Place::Slot { start, ty } => {
                    let s = *start as i64;
                    let sz = self.size_of(ty).max(1);
                    return Some((s, s + sz));
                }
                Place::Stack(offset) => {
                    let s = *offset as i64;
                    let sz = self
                        .stack_types
                        .get(offset)
                        .map_or(8, |t| self.size_of(t).max(1));
                    return Some((s, s + sz));
                }
                _ => return None,
            }
        }
    }

    /// Resolves a varnode representing a loaded private field of an external value type
    /// into `(place, optional_load_op_id)`, supporting both explicit `Load(ptr)` ops and
    /// Ghidra-promoted `stack`-space varnodes (e.g. `UniTask.Awaiter` stack locals,
    /// including masked sub-word reads like `IntAnd(stack[-0x58], 0xffff)` for `short token`).
    pub(super) fn place_of_field_vn(
        &mut self,
        v: VarnodeId,
        allow_mask: bool,
    ) -> Option<(Place, LaneSrc)> {
        let mut cur = self.peel_copy_cast(v);
        // How many low bytes a shift right cut off.
        let mut cut = 0u64;
        if allow_mask {
            for _ in 0..4 {
                let Some(d) = self.f.vn(cur).get_def() else {
                    break;
                };
                let op = self.op(d);
                match op.code() {
                    OpCode::Copy | OpCode::Cast | OpCode::IntZext | OpCode::IntSext => {
                        cur = op.get_in(0);
                    }
                    OpCode::Subpiece if self.constant(op.get_in(1)) == Some(0) => {
                        cur = op.get_in(0);
                    }
                    OpCode::IntAnd
                        if matches!(
                            self.constant(op.get_in(1)),
                            Some(0xff | 0xffff | 0xffff_ffff)
                        ) =>
                    {
                        cur = op.get_in(0);
                    }
                    // The field at the upper end of a packed register.
                    OpCode::IntRight
                        if let Some(k @ (8 | 16 | 32 | 48)) = self.constant(op.get_in(1)) =>
                    {
                        cur = op.get_in(0);
                        cut = k / 8;
                        break;
                    }
                    _ => break,
                }
            }
        }
        cur = self.peel_copy_cast(cur);
        if cut == 0
            && let Some(load_id) = self.f.vn(cur).get_def()
            && self.op(load_id).code() == OpCode::Load
            && let Ok(Some(p)) = self.place_of(self.op(load_id).get_in(1))
        {
            return Some((p, LaneSrc::Load(load_id)));
        }
        if self.space(cur) == "stack" {
            let off = self.f.vn(cur).get_offset().wrapping_add(cut);
            if let Ok(Some(p)) = self.place_at(Addr {
                base: Base::Stack(off),
                offset: 0,
                index: None,
            }) {
                return Some((p, LaneSrc::Stack(cur)));
            }
        }
        if cut == 0
            && let Some(sp_id) = self.f.vn(cur).get_def()
            && self.op(sp_id).code() == OpCode::Subpiece
            && let Some(sub_off) = self.constant(self.op(sp_id).get_in(1))
        {
            let inner = self.peel_copy_cast(self.op(sp_id).get_in(0));
            if self.space(inner) == "stack" {
                let off = self.f.vn(inner).get_offset().wrapping_add(sub_off);
                if let Ok(Some(p)) = self.place_at(Addr {
                    base: Base::Stack(off),
                    offset: 0,
                    index: None,
                }) {
                    return Some((p, LaneSrc::Stack(inner)));
                }
            }
        }
        None
    }

    pub(super) fn ext_call_inputs(&self, ec: &ExtCall, work: &mut Vec<VarnodeId>) {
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
                Place::Static { .. }
                | Place::Stack(_)
                | Place::Slot { .. }
                | Place::Local { .. }
                | Place::Result { .. }
                | Place::Pointee { .. } => {}
            }
        }
        fn push_arg(a: &ExtArg, work: &mut Vec<VarnodeId>) {
            match a {
                ExtArg::Vn(v) | ExtArg::StructAt(v, _) | ExtArg::BuildStruct(v, _) => {
                    work.push(*v);
                }
                ExtArg::ConstF32(_) => {}
                ExtArg::FloatStruct { lanes, .. } => {
                    for l in lanes {
                        push_arg(l, work);
                    }
                }
            }
        }
        if let Some(r) = &ec.receiver {
            push_place(r, work);
        }
        for a in &ec.args {
            push_arg(a, work);
        }
    }

    fn emit_float_struct_local(&mut self, ty: &Ty, lanes: &[ExtArg]) -> R<u16> {
        let Ty::Def {
            def,
            value_type: true,
        } = *ty
        else {
            fail!("expected value type for FloatStruct ext arg");
        };
        let td = self.rt.metadata.type_def(def).ok_or("type def")?;
        let mut field_by_off: HashMap<i64, u32> = HashMap::default();
        for fi in 0..u32::from(td.field_count) {
            let f = self.rt.metadata.field(td.field_start + fi).ok_or("field")?;
            let tu = self.rt.registration.type_use(f.type_index);
            if tu.attrs & 0x10 != 0 {
                continue;
            }
            let off = i64::from(
                self.rt
                    .registration
                    .field_offset(def, fi)
                    .ok_or("field offset")?,
            ) - self.layout.object_header;
            field_by_off.insert(off, td.field_start + fi);
        }
        let local = self.temp(ty);
        let r4 = Ty::Primitive(kind::R4);
        for (i, lane) in lanes.iter().enumerate() {
            let field_idx = *field_by_off
                .get(&((i as i64) * 4))
                .ok_or("float struct field at lane offset")?;
            let ftok = self.e.field_ref(def, field_idx, None);
            self.asm.ldloca(local);
            match lane {
                ExtArg::Vn(v) => self.load(*v, Some(&r4))?,
                ExtArg::ConstF32(bits) => self.asm.ldc_r4(f32::from_bits(*bits)),
                _ => fail!("nested struct inside FloatStruct lane"),
            }
            self.asm.stfld(ftok);
        }
        Ok(local)
    }

    pub(super) fn emit_ext_call(
        &mut self,
        ec: &ExtCall,
        block: i32,
        _successors: &HashMap<i32, Vec<i32>>,
    ) -> R<bool> {
        let m = self.rt.metadata.method(ec.method).ok_or("ext method")?;
        self.widen_method(ec.method)?;
        self.spill();
        let class_args: &[Ty] = match &ec.parent_ty {
            Some(Ty::GenericInst { args, .. }) => args.as_slice(),
            _ => &[],
        };
        // Pre-materialize any `FloatStruct` arguments into temp locals so the
        // evaluation stack stays strictly clean while building call arguments.
        let mut prepared_locals: Vec<Option<u16>> = Vec::with_capacity(ec.args.len());
        for a in &ec.args {
            if let ExtArg::FloatStruct { ty, lanes } = a {
                prepared_locals.push(Some(self.emit_float_struct_local(ty, lanes)?));
            } else {
                prepared_locals.push(None);
            }
        }
        let mut argc = 0i32;
        if let Some(recv) = &ec.receiver {
            self.writable(recv)?;
            self.place_address(recv)?;
            argc += 1;
        }
        for (idx, a) in ec.args.iter().enumerate() {
            let want = self
                .rt
                .metadata
                .parameter(m.parameter_start + idx as u32)
                .map(|p| subst(&self.rt.registration.ty(p.type_index), class_args, &[]));
            if let Some(loc) = prepared_locals[idx] {
                self.asm.ldloc(loc);
            } else {
                match a {
                    ExtArg::Vn(v) => self.load(*v, want.as_ref())?,
                    ExtArg::ConstF32(bits) => self.asm.ldc_r4(f32::from_bits(*bits)),
                    ExtArg::StructAt(ptr, ty) => self.struct_at(*ptr, ty)?,
                    ExtArg::BuildStruct(v, ty) => self.build_struct(*v, ty)?,
                    ExtArg::FloatStruct { .. } => unreachable!(),
                }
            }
            argc += 1;
        }
        let parent = match &ec.parent_ty {
            Some(ty @ Ty::GenericInst { .. }) => Some(self.e.type_def_or_ref(ty)),
            _ => None,
        };
        let token = self.e.method_ref(ec.method, parent);
        self.asm.call(token, false, argc, ec.returns);
        if let Some((true_dst, false_dst)) = ec.branch_on_ret {
            let ret_ty = subst(&self.rt.registration.ty(m.return_type), class_args, &[]);
            let ret_is_bool = ret_ty == Ty::Primitive(kind::BOOLEAN);
            if !ret_is_bool {
                if is_ref(&ret_ty) {
                    self.asm.ldnull();
                } else {
                    self.asm.ldc_i4(0);
                }
                self.asm.compare(1);
            }
            if self.block_end_counter_steps.contains_key(&block) {
                let tmp = self.temp(&Ty::Primitive(kind::BOOLEAN));
                self.asm.stloc(tmp);
                self.emit_block_end_counter_steps(block);
                self.asm.ldloc(tmp);
            }
            let mut trampolines = Vec::new();
            let t = self.branch_label(block, true_dst, &mut trampolines);
            if ret_is_bool {
                self.asm.brtrue(t);
            } else {
                self.asm.brfalse(t);
            }
            self.emit_jump(block, false_dst)?;
            self.emit_trampolines(&trampolines)?;
            return Ok(true);
        }
        if !ec.results.is_empty() {
            let ty = subst(&self.rt.registration.ty(m.return_type), class_args, &[]);
            let l = self.temp(&ty);
            self.asm.stloc(l);
            for &v in &ec.results {
                self.ext_results.insert(v, l);
            }
        } else if ec.returns {
            match ec.out_vn {
                Some(v) if self.is_needed(v) => {
                    self.store(v)?;
                    if ec.store_to_local {
                        self.spill();
                    }
                }
                _ => self.asm.pop(),
            }
        }
        if ec.noreturn_throw {
            self.asm.ldnull();
            self.asm.throw();
            return Ok(true);
        }
        Ok(false)
    }

    /// Whether the bytes lane source `src` read still hold the same value at
    /// the anchor (the final `Cbranch` of `head`), where the rewritten call
    /// reads `whole`.
    ///
    /// A read before the anchor must be in `head` or in a block dominating
    /// `head`, with no op on any path from the read to the anchor that may
    /// overwrite them. A read after the anchor must sit in `after` (a
    /// single-entry chain that starts at a successor of `head`), with no such
    /// op before it in the chain.
    ///
    /// A `Load` lane checks all of `whole` with `op_may_clobber_place`. A
    /// `stack` lane is an SSA version and checks its own bytes (each lane the
    /// template reads is checked, so together they cover what the call
    /// reads): no real write may define them again, no `Store` may alias
    /// them, and no call may receive a stack pointer that reaches them, so
    /// the lane's version is the one that reaches the anchor. `Multiequal`s
    /// in the lane's own block run in parallel with a `Multiequal` lane and
    /// are skipped.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn lane_unclobbered_to_anchor(
        &mut self,
        whole: &Place,
        src: LaneSrc,
        head: i32,
        after: &[i32],
        by_block: &BTreeMap<i32, Vec<OpId>>,
        preds: &HashMap<i32, Vec<i32>>,
    ) -> R<bool> {
        let (read_op, stack_range) = match src {
            LaneSrc::Load(o) => (o, None),
            LaneSrc::Stack(v) => {
                let Some(d) = self.f.vn(v).get_def() else {
                    return Ok(false);
                };
                let s = self.f.vn(v).get_offset() as i64;
                (
                    d,
                    Some((s, s.wrapping_add(i64::from(self.f.vn(v).get_size())))),
                )
            }
        };
        let read_is_phi = self.op(read_op).code() == OpCode::Multiequal;
        let Some(rp) = self.op(read_op).get_parent() else {
            return Ok(false);
        };
        let rb = self.block_index(rp);
        let empty = Vec::new();
        let pos_in = |b: i32| {
            by_block
                .get(&b)
                .and_then(|ops| ops.iter().position(|&o| o == read_op))
        };
        let head_ops = by_block.get(&head).unwrap_or(&empty);
        let Some(&anchor) = head_ops.last() else {
            return Ok(false);
        };
        let anchor_pos = head_ops.len() - 1;

        // Read after the anchor, inside the chain `after`.
        if let Some(ci) = after.iter().position(|&b| b == rb) {
            let Some(pos) = pos_in(rb) else {
                return Ok(false);
            };
            for (k, &b) in after[..=ci].iter().enumerate() {
                let ops = by_block.get(&b).unwrap_or(&empty);
                let end = if k == ci { pos } else { ops.len() };
                for &mo in &ops[..end] {
                    if self.lane_op_clobbers(mo, whole, stack_range, true)? {
                        return Ok(false);
                    }
                }
            }
            return Ok(true);
        }

        // Read before the anchor.
        let Some(pos) = pos_in(rb) else {
            return Ok(false);
        };
        let mut span: Vec<OpId> = Vec::new();
        let rops = by_block.get(&rb).unwrap_or(&empty);
        // Ghidra lists a call's `Indirect` annotations before the call, but
        // they hold the state after it: a lane read through one already
        // includes that call's effect.
        let read_is_indirect = self.op(read_op).code() == OpCode::Indirect;
        let read_addr = self.op(read_op).get_addr().get_offset();
        let same_block_tail: Vec<OpId> = rops[pos + 1..]
            .iter()
            .copied()
            .filter(|&o| {
                let op = self.op(o);
                !(read_is_phi && op.code() == OpCode::Multiequal)
                    && !(read_is_indirect
                        && matches!(op.code(), OpCode::Call | OpCode::Callind | OpCode::Indirect)
                        && op.get_addr().get_offset() == read_addr)
            })
            .collect();
        if rb == head {
            if pos >= anchor_pos {
                return Ok(false);
            }
            span.extend(same_block_tail.into_iter().filter(|&o| o != anchor));
        } else {
            let Some(mid) = Self::blocks_between(rb, head, preds) else {
                return Ok(false);
            };
            span.extend(same_block_tail);
            for b in mid {
                span.extend_from_slice(by_block.get(&b).unwrap_or(&empty));
            }
            span.extend_from_slice(&head_ops[..anchor_pos]);
        }
        for mo in span {
            if mo != anchor && self.lane_op_clobbers(mo, whole, stack_range, false)? {
                if std::env::var_os("FATHOM_LIFT_DEBUG").is_some() {
                    eprintln!(
                        "lane clobber: read {:#x} b{rb} stack={} by {:?} @{:#x} in b{:?}",
                        self.op(read_op).get_addr().get_offset(),
                        stack_range.is_some(),
                        self.op(mo).code(),
                        self.op(mo).get_addr().get_offset(),
                        self.op(mo).get_parent().map(|p| self.block_index(p))
                    );
                }
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether `mo` may change the bytes a lane read: all of `whole` for a
    /// `Load` lane, or the stack bytes `stack_range` for a `stack` lane.
    /// After the anchor, the dispatch and runtime-init helpers that
    /// `arm_clean` admits write no managed memory.
    fn lane_op_clobbers(
        &mut self,
        mo: OpId,
        whole: &Place,
        stack_range: Option<(i64, i64)>,
        after_anchor: bool,
    ) -> R<bool> {
        if self.dropped.contains(&mo) {
            return Ok(false);
        }
        let op = self.op(mo);
        if after_anchor && op.code() == OpCode::Call {
            let tgt = self.target(op);
            let h = self.rt.helper(tgt);
            let is_unnamed_slow = h.is_none()
                && !self.rt.methods.contains_key(&tgt)
                && !self.rt.specs.contains_key(&tgt)
                && op.num_input() == 4
                && op.get_out().is_some();
            if self.is_pure_runtime_init_call(op)
                || h == Some(Helper::InterfaceInvokeSlowPath)
                || is_unnamed_slow
            {
                return Ok(false);
            }
        }
        let Some((ls, le)) = stack_range else {
            return self.op_may_clobber_place(mo, whole);
        };
        let code = op.code();
        if let Some(out) = op.get_out()
            && self.space(out) == "stack"
        {
            let s = self.f.vn(out).get_offset() as i64;
            let e = s.wrapping_add(i64::from(self.f.vn(out).get_size()));
            if s < le && ls < e {
                // Every path from the lane's definition to the anchor runs
                // only through the span, so the lane's bytes change only by
                // a real write here. SSA plumbing (merges, self-views of the
                // same bytes, a call's may-modify annotation, whose call is
                // checked below) carries the same bytes.
                let passthrough = code == OpCode::Multiequal
                    || self.is_stack_self_view(op)
                    || (code == OpCode::Indirect && !self.folded_stack_store(op));
                return Ok(!passthrough);
            }
        }
        match code {
            OpCode::Store => {
                let saved = self.current;
                self.current = Some(mo);
                let wsize = i64::from(self.f.vn(op.get_in(2)).get_size());
                let sa = self.addr_of(op.get_in(1));
                self.current = saved;
                Ok(match sa.ok().flatten() {
                    Some(Addr {
                        base: Base::Stack(slot),
                        offset,
                        index: None,
                    }) => {
                        let s = slot.wrapping_add(offset as u64) as i64;
                        s < le && ls < s.wrapping_add(wsize)
                    }
                    Some(Addr {
                        base: Base::Object(_) | Base::Statics(_),
                        ..
                    }) => false,
                    _ => true,
                })
            }
            OpCode::Call | OpCode::Callind | OpCode::Callother => {
                // Managed code reaches a stack local only through a pointer
                // to it (`ref`/`out`/`in`, or a struct `this`), which covers
                // the bytes from that pointer up. Any stack pointer argument
                // starting below the lane's end may reach the lane.
                if code == OpCode::Call && self.upkeep(op)?.is_some() {
                    return Ok(false);
                }
                let saved = self.current;
                self.current = Some(mo);
                let mut hit = false;
                for i in 1..op.num_input() {
                    let v = op.get_in(i);
                    if self.f.vn(v).is_constant() || self.f.vn(v).get_size() != 8 {
                        continue;
                    }
                    match self.addr_of(v) {
                        Ok(Some(Addr {
                            base: Base::Stack(slot),
                            offset,
                            ..
                        })) => {
                            let s = slot.wrapping_add(offset as u64) as i64;
                            if s < le {
                                hit = true;
                                break;
                            }
                        }
                        Ok(_) => {}
                        Err(_) => {
                            hit = true;
                            break;
                        }
                    }
                }
                self.current = saved;
                Ok(hit)
            }
            _ => Ok(false),
        }
    }

    fn is_pure_return_except(
        &mut self,
        blk: i32,
        live_succs: &HashMap<i32, Vec<i32>>,
        by_block: &BTreeMap<i32, Vec<OpId>>,
        extra_ignored: &HashSet<OpId>,
    ) -> bool {
        if !live_succs.get(&blk).is_none_or(Vec::is_empty) {
            return false;
        }
        let Some(ops) = by_block.get(&blk) else {
            return false;
        };
        if !ops.last().is_some_and(|&last| {
            self.op(last).code() == OpCode::Return && self.op(last).get_halt_type() == 0
        }) {
            return false;
        }
        for &o in ops {
            if self.dropped.contains(&o) || extra_ignored.contains(&o) {
                continue;
            }
            match self.op(o).code() {
                OpCode::Callind | OpCode::Store | OpCode::Branchind => return false,
                OpCode::Call => {
                    if !self.is_pure_runtime_init_call(self.op(o)) {
                        return false;
                    }
                }
                _ => {}
            }
        }
        true
    }

    fn same_return_val(&self, b1: i32, b2: i32, by_block: &BTreeMap<i32, Vec<OpId>>) -> bool {
        let r1 = by_block.get(&b1).and_then(|ops| ops.last()).copied();
        let r2 = by_block.get(&b2).and_then(|ops| ops.last()).copied();
        match (r1, r2) {
            (Some(o1), Some(o2)) => {
                let op1 = self.op(o1);
                let op2 = self.op(o2);
                if op1.code() != OpCode::Return || op2.code() != OpCode::Return {
                    return false;
                }
                if self.sig.ret.ty == Ty::Primitive(kind::VOID) {
                    return true;
                }
                if op1.num_input() < 2 || op2.num_input() < 2 {
                    return op1.num_input() == op2.num_input();
                }
                self.same_vn(
                    self.peel_copy_cast(op1.get_in(1)),
                    self.peel_copy_cast(op2.get_in(1)),
                )
            }
            _ => false,
        }
    }

    /// Walks up a `Place::Inner` chain returning `(enclosing_place, owner_def, owner_ty, field_path)`
    /// for every external-assembly value-type ancestor, innermost-first.
    pub(super) fn external_struct_ancestors(&self, p: &Place) -> Vec<(Place, u32, Ty, FieldPath)> {
        let mut out = Vec::new();
        let mut path_rev: Vec<(u32, u32)> = Vec::new();
        let mut cur = p;
        while let Place::Inner {
            outer,
            owner,
            field,
            owner_ty,
            ..
        } = cur
        {
            path_rev.push((*owner, *field));
            let (img, _) = self.e.layout.types[*owner as usize];
            if img != self.e.image {
                let mut field_path = path_rev.clone();
                field_path.reverse();
                out.push(((**outer).clone(), *owner, owner_ty.clone(), field_path));
            }
            cur = outer;
        }
        out
    }

    /// Decomposes a packed multiple-of-4-byte varnode (constant, `Piece`,
    /// `IntZext`, `IntLeft`/`IntRight` by 32-bit multiples, disjoint `IntOr`,
    /// or aligned `Subpiece`) into ordered 4-byte `RawLane`s.
    fn split_raw_float_lanes(&self, v: VarnodeId) -> Option<Vec<RawLane>> {
        self.split_raw_float_lanes_rec(v, 0)
    }

    fn split_raw_float_lanes_rec(&self, v: VarnodeId, depth: usize) -> Option<Vec<RawLane>> {
        if depth > 16 {
            return None;
        }
        let rv = self.root(v);
        let sz = self.f.vn(rv).get_size();
        if sz <= 0 || sz % 4 != 0 || sz > 16 {
            return None;
        }
        let nlanes = (sz / 4) as usize;
        if let Some(c) = self.constant(rv) {
            return Some(
                (0..nlanes)
                    .map(|k| {
                        let bits = if k < 2 { (c >> (k * 32)) as u32 } else { 0 };
                        RawLane::ConstBits(bits)
                    })
                    .collect(),
            );
        }
        if sz == 4 {
            return Some(vec![RawLane::Vn(rv)]);
        }
        let d = self.def(rv)?;
        match d.code() {
            OpCode::Piece => {
                let mut out = self.split_raw_float_lanes_rec(d.get_in(1), depth + 1)?;
                out.extend(self.split_raw_float_lanes_rec(d.get_in(0), depth + 1)?);
                (out.len() == nlanes).then_some(out)
            }
            OpCode::IntZext => {
                let mut out = self.split_raw_float_lanes_rec(d.get_in(0), depth + 1)?;
                if out.len() > nlanes {
                    return None;
                }
                out.resize(nlanes, RawLane::ConstBits(0));
                Some(out)
            }
            OpCode::IntLeft => {
                let shift_bits = self.constant(d.get_in(1))?;
                if shift_bits % 32 != 0 {
                    return None;
                }
                let shift_lanes = (shift_bits / 32) as usize;
                let inner = self.split_raw_float_lanes_rec(d.get_in(0), depth + 1)?;
                let out = (0..nlanes)
                    .map(|i| {
                        if i < shift_lanes {
                            RawLane::ConstBits(0)
                        } else {
                            inner
                                .get(i - shift_lanes)
                                .copied()
                                .unwrap_or(RawLane::ConstBits(0))
                        }
                    })
                    .collect();
                Some(out)
            }
            OpCode::IntRight => {
                let shift_bits = self.constant(d.get_in(1))?;
                if shift_bits % 32 != 0 {
                    return None;
                }
                let shift_lanes = (shift_bits / 32) as usize;
                let inner = self.split_raw_float_lanes_rec(d.get_in(0), depth + 1)?;
                let out = (0..nlanes)
                    .map(|i| {
                        inner
                            .get(i + shift_lanes)
                            .copied()
                            .unwrap_or(RawLane::ConstBits(0))
                    })
                    .collect();
                Some(out)
            }
            OpCode::IntOr => {
                let a = self.split_raw_float_lanes_rec(d.get_in(0), depth + 1)?;
                let b = self.split_raw_float_lanes_rec(d.get_in(1), depth + 1)?;
                if a.len() != nlanes || b.len() != nlanes {
                    return None;
                }
                let mut out = Vec::with_capacity(nlanes);
                for (la, lb) in a.into_iter().zip(b.into_iter()) {
                    match (la, lb) {
                        (RawLane::ConstBits(0), other) | (other, RawLane::ConstBits(0)) => {
                            out.push(other)
                        }
                        _ => return None,
                    }
                }
                Some(out)
            }
            OpCode::Subpiece => {
                let off = self.constant(d.get_in(1))?;
                if off % 4 != 0 {
                    return None;
                }
                let start = (off / 4) as usize;
                let inner = self.split_raw_float_lanes_rec(d.get_in(0), depth + 1)?;
                if start + nlanes <= inner.len() {
                    Some(inner[start..start + nlanes].to_vec())
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    /// Extracts `want` ordered 4-byte float lanes from an HFA/register/`Piece`/`join` argument.
    fn unpack_hfa_float_lanes(
        &self,
        v: VarnodeId,
        block_ops: &[OpId],
        call_op: OpId,
        want: usize,
    ) -> Option<Vec<RawLane>> {
        let rv = self.root(v);
        if let Some(lanes) = self.split_raw_float_lanes(rv) {
            if lanes.len() == want {
                return Some(lanes);
            }
        }
        if self.space(rv) == "join" && self.f.vn(rv).get_size() == (want as i32) * 4 {
            let mut by_reg: HashMap<usize, VarnodeId> = HashMap::default();
            for &bo in block_ops {
                if bo == call_op {
                    break;
                }
                if let Some(out) = self.op(bo).get_out()
                    && let Some(rname) = self.register(out)
                    && let Some(rest) = rname.strip_prefix('s')
                    && let Ok(idx) = rest.parse::<usize>()
                    && idx < want
                {
                    by_reg.insert(idx, out);
                }
            }
            if (0..want).all(|k| by_reg.contains_key(&k)) {
                return Some((0..want).map(|k| RawLane::Vn(by_reg[&k])).collect());
            }
        }
        None
    }

    /// Extracts `want` ordered 4-byte float lanes from a stack-pointer argument
    /// (`by_ref` in Unity 6 / IL2CPP v39) via the `Indirect` ops attached to `call_op`,
    /// also returning any dead stack-prep ops (`Copy` into those stack bytes) whose
    /// sole consumers are those `Indirect`s.
    fn unpack_stack_float_lanes(
        &mut self,
        ptr: VarnodeId,
        want: usize,
        block_ops: &[OpId],
        call_op: OpId,
    ) -> Option<(Vec<RawLane>, Vec<OpId>)> {
        let Ok(Some(Addr {
            base: Base::Stack(base_off),
            offset,
            index: None,
        })) = self.addr_of(ptr)
        else {
            return None;
        };
        let start = base_off.wrapping_add(offset as u64);
        let total = (want as u64) * 4;
        let call_addr = self.op(call_op).get_addr().get_offset();
        let mut by_off: BTreeMap<u64, RawLane> = BTreeMap::new();
        let mut ind_ops: HashSet<OpId> = HashSet::default();
        let mut candidate_prep_ops: Vec<OpId> = Vec::new();

        for &bo in block_ops {
            if bo == call_op {
                break;
            }
            let op = self.op(bo);
            if op.code() != OpCode::Indirect
                || op.num_input() < 2
                || op.get_addr().get_offset() != call_addr
            {
                continue;
            }
            let Some(out) = op.get_out() else { continue };
            if self.space(out) != "stack" {
                continue;
            }
            let off = self.f.vn(out).get_offset();
            let rel = off.wrapping_sub(start);
            let sz = self.f.vn(out).get_size() as u64;
            if rel < total && rel + sz <= total && rel % 4 == 0 {
                let src = op.get_in(0);
                let parts = self.split_raw_float_lanes(src)?;
                if parts.len() * 4 != sz as usize {
                    return None;
                }
                ind_ops.insert(bo);
                // If `src` was a direct `stack[off] = Copy #const` or `Piece` solely
                // feeding this `Indirect`, mark it as a candidate dead prep op.
                if let Some(sdef) = self.f.vn(src).get_def()
                    && matches!(self.op(sdef).code(), OpCode::Copy | OpCode::Piece)
                {
                    candidate_prep_ops.push(sdef);
                }
                for (k, lane) in parts.into_iter().enumerate() {
                    by_off.insert(rel + (k as u64) * 4, lane);
                }
            }
        }
        if by_off.len() != want || !(0..want).all(|i| by_off.contains_key(&((i as u64) * 4))) {
            return None;
        }
        // Only drop prep ops whose output is used exclusively by the consumed Indirects
        // (and never by any post-call stack read).
        let mut dead_preps = Vec::new();
        for prep in candidate_prep_ops {
            let Some(pout) = self.op(prep).get_out() else {
                continue;
            };
            if self
                .f
                .vn(pout)
                .descend()
                .iter()
                .all(|u| ind_ops.contains(u))
            {
                dead_preps.push(prep);
            }
        }
        let lanes = (0..want).map(|i| by_off[&((i as u64) * 4)]).collect();
        Some((lanes, dead_preps))
    }

    /// Evaluates whether a `Cbranch` condition tests `max < min` (the invalid-range
    /// guard of `Math.Clamp`), returning `Some((true_out_is_throw, cond_ops))` when exact.
    fn match_minmax_guard_branch(
        &self,
        cond_vn: VarnodeId,
        mut flip: bool,
        min_vn: VarnodeId,
        max_vn: VarnodeId,
        cmp_kind: ClampCmpKind,
        allowed_block: i32,
    ) -> Option<(bool, Vec<OpId>)> {
        let mut cur = cond_vn;
        let mut ops = Vec::new();
        let min_c = self.constant(self.peel_int(min_vn));
        let max_c = self.constant(self.peel_int(max_vn));
        for _ in 0..6 {
            let def_id = self.f.vn(cur).get_def()?;
            if self.op(def_id).get_parent().map(|b| self.block_index(b)) != Some(allowed_block) {
                return None;
            }
            let op = self.op(def_id);
            match op.code() {
                OpCode::Copy | OpCode::Cast => {
                    ops.push(def_id);
                    cur = op.get_in(0);
                }
                OpCode::BoolNegate => {
                    ops.push(def_id);
                    flip = !flip;
                    cur = op.get_in(0);
                }
                OpCode::IntSless if cmp_kind == ClampCmpKind::Signed => {
                    let a = self.peel_int(op.get_in(0));
                    let b = self.peel_int(op.get_in(1));
                    let same_a_max = self.same_vn(a, self.peel_int(max_vn))
                        || (max_c.is_some() && self.constant(a) == max_c);
                    let same_b_min = self.same_vn(b, self.peel_int(min_vn))
                        || (min_c.is_some() && self.constant(b) == min_c);
                    if same_a_max && same_b_min {
                        // `max <s min`: true iff invalid.
                        ops.push(def_id);
                        return Some((!flip, ops));
                    }
                    // `min - 1 <s max` iff `min <=s max` iff !(max <s min).
                    if let Some(mc) = min_c {
                        let bits = self.f.vn(a).get_size() * 8;
                        let mc_signed = if bits == 32 {
                            (mc as i32) as i64
                        } else {
                            mc as i64
                        };
                        let prev = mc_signed.wrapping_sub(1);
                        let prev_u = if bits == 32 {
                            (prev as u32) as u64
                        } else {
                            prev as u64
                        };
                        if self.constant(a) == Some(prev_u)
                            && self.same_vn(b, self.peel_int(max_vn))
                            && (bits == 32 && mc_signed > i32::MIN as i64
                                || bits == 64 && mc_signed > i64::MIN)
                        {
                            ops.push(def_id);
                            return Some((flip, ops));
                        }
                    }
                    return None;
                }
                OpCode::IntSlessequal if cmp_kind == ClampCmpKind::Signed => {
                    let a = self.peel_int(op.get_in(0));
                    let b = self.peel_int(op.get_in(1));
                    let same_a_min = self.same_vn(a, self.peel_int(min_vn))
                        || (min_c.is_some() && self.constant(a) == min_c);
                    let same_b_max = self.same_vn(b, self.peel_int(max_vn))
                        || (max_c.is_some() && self.constant(b) == max_c);
                    if same_a_min && same_b_max {
                        // `min <=s max`: false iff invalid.
                        ops.push(def_id);
                        return Some((flip, ops));
                    }
                    // `max <=s min - 1` iff `max <s min`.
                    if let Some(mc) = min_c {
                        let bits = self.f.vn(b).get_size() * 8;
                        let mc_signed = if bits == 32 {
                            (mc as i32) as i64
                        } else {
                            mc as i64
                        };
                        let prev = mc_signed.wrapping_sub(1);
                        let prev_u = if bits == 32 {
                            (prev as u32) as u64
                        } else {
                            prev as u64
                        };
                        if self.same_vn(a, self.peel_int(max_vn))
                            && self.constant(b) == Some(prev_u)
                            && (bits == 32 && mc_signed > i32::MIN as i64
                                || bits == 64 && mc_signed > i64::MIN)
                        {
                            ops.push(def_id);
                            return Some((!flip, ops));
                        }
                    }
                    return None;
                }
                OpCode::IntLess if cmp_kind == ClampCmpKind::Unsigned => {
                    let a = self.peel_int(op.get_in(0));
                    let b = self.peel_int(op.get_in(1));
                    let same_a_max = self.same_vn(a, self.peel_int(max_vn))
                        || (max_c.is_some() && self.constant(a) == max_c);
                    let same_b_min = self.same_vn(b, self.peel_int(min_vn))
                        || (min_c.is_some() && self.constant(b) == min_c);
                    if same_a_max && same_b_min {
                        ops.push(def_id);
                        return Some((!flip, ops));
                    }
                    return None;
                }
                OpCode::IntLessequal if cmp_kind == ClampCmpKind::Unsigned => {
                    let a = self.peel_int(op.get_in(0));
                    let b = self.peel_int(op.get_in(1));
                    let same_a_min = self.same_vn(a, self.peel_int(min_vn))
                        || (min_c.is_some() && self.constant(a) == min_c);
                    let same_b_max = self.same_vn(b, self.peel_int(max_vn))
                        || (max_c.is_some() && self.constant(b) == max_c);
                    if same_a_min && same_b_max {
                        ops.push(def_id);
                        return Some((flip, ops));
                    }
                    return None;
                }
                OpCode::FloatLess if cmp_kind == ClampCmpKind::Float => {
                    let a = self.root(op.get_in(0));
                    let b = self.root(op.get_in(1));
                    let same_a_max = self.same_vn(a, self.root(max_vn))
                        || (max_c.is_some() && self.constant(a) == max_c);
                    let same_b_min = self.same_vn(b, self.root(min_vn))
                        || (min_c.is_some() && self.constant(b) == min_c);
                    if same_a_max && same_b_min {
                        ops.push(def_id);
                        return Some((!flip, ops));
                    }
                    return None;
                }
                OpCode::FloatLessequal if cmp_kind == ClampCmpKind::Float => {
                    let a = self.root(op.get_in(0));
                    let b = self.root(op.get_in(1));
                    let same_a_min = self.same_vn(a, self.root(min_vn))
                        || (min_c.is_some() && self.constant(a) == min_c);
                    let same_b_max = self.same_vn(b, self.root(max_vn))
                        || (max_c.is_some() && self.constant(b) == max_c);
                    if same_a_min && same_b_max {
                        ops.push(def_id);
                        return Some((flip, ops));
                    }
                    return None;
                }
                _ => return None,
            }
        }
        None
    }

    /// Resolves an inlined interface dispatch `Callind` that `find_dispatches` did
    /// not rewrite (for example when the interface `Il2CppClass*` was loaded via an
    /// inlined generic struct's `Usage::MethodSpec -> klass -> rgctx_data[idx]`).
    ///
    /// Returns `(object_vn, iface_def, slot, vtable_entry_ptr)` when the call target
    /// is proven to come from `Load(vtable_entry_ptr)` where `vtable_entry_ptr`
    /// merges a fast-path vtable lookup on `object` with `InterfaceInvokeSlowPath`.
    fn resolve_rgctx_iface_dispatch(
        &self,
        ci_op: &PcodeOp,
    ) -> Option<(VarnodeId, u32, i64, VarnodeId)> {
        let fn_load_id = self.f.vn(self.peel_copy_cast(ci_op.get_in(0))).get_def()?;
        let fn_load = self.op(fn_load_id);
        if fn_load.code() != OpCode::Load {
            return None;
        }
        let vtable_ptr = self.peel_copy_cast(fn_load.get_in(1));
        let vtable_def = self.f.vn(vtable_ptr).get_def()?;
        let vtable_op = self.op(vtable_def);

        let is_slow_call = |v: VarnodeId| -> Option<OpId> {
            let r = self.peel_copy_cast(v);
            let d = self.f.vn(r).get_def()?;
            let op = self.op(d);
            if op.code() != OpCode::Call || op.num_input() != 4 || op.get_out().is_none() {
                return None;
            }
            let tgt = self.target(op);
            let h = self.rt.helper(tgt);
            let ok = h == Some(Helper::InterfaceInvokeSlowPath)
                || (h.is_none()
                    && !self.rt.methods.contains_key(&tgt)
                    && !self.rt.specs.contains_key(&tgt));
            ok.then_some(d)
        };

        let mut slow_call_id = None;
        let mut fast_inputs = Vec::new();
        if vtable_op.code() == OpCode::Multiequal {
            for i in 0..vtable_op.num_input() {
                let inp = vtable_op.get_in(i);
                if let Some(sc) = is_slow_call(inp) {
                    if slow_call_id.is_some() {
                        return None;
                    }
                    slow_call_id = Some(sc);
                } else {
                    fast_inputs.push(inp);
                }
            }
        } else if let Some(sc) = is_slow_call(vtable_ptr) {
            slow_call_id = Some(sc);
        } else {
            return None;
        }
        let slow_call = self.op(slow_call_id?);
        let object = slow_call.get_in(1);
        let iface_vn = slow_call.get_in(2);
        let slot = self.constant(self.peel_copy_cast(slow_call.get_in(3)))? as i64;
        let iface_def = resolve_iface_def(
            self.f,
            self.rt,
            iface_vn,
            self.class_rgctx,
            self.layout.static_fields,
        )?;

        // Verify every fast-path arm in the merge is a vtable address derived from
        // `Load(object)` (its `Il2CppClass*`).
        for fast in fast_inputs {
            let mut cur = self.peel_copy_cast(fast);
            let mut ok_fast = false;
            for _ in 0..6 {
                let Some(d) = self.f.vn(cur).get_def() else {
                    break;
                };
                let dop = self.op(d);
                match dop.code() {
                    OpCode::Copy | OpCode::Cast => cur = dop.get_in(0),
                    OpCode::IntAdd | OpCode::Ptradd => {
                        let a = self.peel_copy_cast(dop.get_in(0));
                        let b = self.peel_copy_cast(dop.get_in(1));
                        let is_klass_load = |v: VarnodeId| -> bool {
                            self.f.vn(v).get_def().is_some_and(|ld| {
                                let lop = self.op(ld);
                                lop.code() == OpCode::Load
                                    && self.same_vn(
                                        self.peel_copy_cast(lop.get_in(1)),
                                        self.peel_copy_cast(object),
                                    )
                            })
                        };
                        if is_klass_load(a) || is_klass_load(b) {
                            ok_fast = true;
                            break;
                        }
                        cur = a;
                    }
                    _ => break,
                }
            }
            if !ok_fast {
                return None;
            }
        }
        Some((object, iface_def, slot, vtable_ptr))
    }

    /// Checks whether block `p` ends with a non-forced `Cbranch` testing `obj_root == 0` / `!= 0`
    /// whose non-null branch enters `expected_nonnull`.
    fn match_null_head_block(
        &self,
        p: i32,
        expected_nonnull: i32,
        obj_root: VarnodeId,
        by_block: &BTreeMap<i32, Vec<OpId>>,
        live_succs: &HashMap<i32, Vec<i32>>,
        forced: &HashMap<i32, i32>,
        branch_overrides: &HashMap<i32, Vec<i32>>,
    ) -> Option<(i32, OpId, OpId, i32, i32)> {
        let p_succs = live_succs.get(&p).map(Vec::as_slice).unwrap_or(&[]);
        if p_succs.len() != 2 || forced.contains_key(&p) || branch_overrides.contains_key(&p) {
            return None;
        }
        let &cb_op = by_block.get(&p)?.last()?;
        if self.op(cb_op).code() != OpCode::Cbranch || self.ext_calls.contains_key(&cb_op) {
            return None;
        }
        let cond_vn = self.peel_copy_cast(self.op(cb_op).get_in(1));
        let cmp_id = self.f.vn(cond_vn).get_def()?;
        let cmp_op = self.op(cmp_id);
        let is_eq = match cmp_op.code() {
            OpCode::IntEqual => true,
            OpCode::IntNotequal => false,
            _ => return None,
        };
        let lhs = self.peel_copy_cast(cmp_op.get_in(0));
        let rhs = self.peel_copy_cast(cmp_op.get_in(1));
        let tests_obj = (self.same_vn(lhs, obj_root) && self.constant(rhs) == Some(0))
            || (self.same_vn(rhs, obj_root) && self.constant(lhs) == Some(0));
        if !tests_obj {
            return None;
        }
        let taken_is_null = is_eq ^ self.op(cb_op).is_boolean_flip();
        let (null_out, nonnull_out) = if taken_is_null {
            (p_succs[1], p_succs[0])
        } else {
            (p_succs[0], p_succs[1])
        };
        (nonnull_out == expected_nonnull).then_some((p, cb_op, cmp_id, null_out, nonnull_out))
    }

    /// Whether every op in `ab` (except `ci_op_id`) is pure dispatch/init boilerplate.
    pub(super) fn is_clean_iface_arm_block(
        &mut self,
        ab: i32,
        ci_op_id: OpId,
        by_block: &BTreeMap<i32, Vec<OpId>>,
    ) -> bool {
        let Some(ops) = by_block.get(&ab) else {
            return true;
        };
        for &ao in ops {
            // What follows the call is the code after the inlined method.
            if ao == ci_op_id {
                break;
            }
            if self.dropped.contains(&ao) {
                continue;
            }
            let aop = self.op(ao);
            let ok = match aop.code() {
                OpCode::Callind | OpCode::Store | OpCode::Branchind => false,
                OpCode::Call => {
                    let tgt = self.target(aop);
                    let h = self.rt.helper(tgt);
                    self.is_pure_runtime_init_call(aop)
                        || h == Some(Helper::InterfaceInvokeSlowPath)
                        || (h.is_none()
                            && !self.rt.methods.contains_key(&tgt)
                            && !self.rt.specs.contains_key(&tgt)
                            && aop.num_input() == 4
                            && aop.get_out().is_some())
                }
                _ => true,
            };
            if !ok {
                return false;
            }
        }
        true
    }

    /// Walks backward from `ci_blk` to find the unique dominating null-check `head`
    /// and the closed single-entry, single-exit pure dispatch region `arm_chain`
    /// (`nonnull_out` first, `ci_blk` last). Handles both linear forced chains and
    /// un-forced `ClassInitReturn` / interface-lookup hammocks.
    #[allow(clippy::too_many_arguments)]
    fn find_guarded_iface_region(
        &mut self,
        ci_blk: i32,
        ci_op_id: OpId,
        obj_root: VarnodeId,
        by_block: &BTreeMap<i32, Vec<OpId>>,
        live_succs: &HashMap<i32, Vec<i32>>,
        live_preds: &HashMap<i32, Vec<i32>>,
        reached: &HashSet<i32>,
        bypassed_blocks: &HashSet<i32>,
        forced: &HashMap<i32, i32>,
        branch_overrides: &HashMap<i32, Vec<i32>>,
    ) -> Option<((i32, OpId, OpId, i32, i32), Vec<i32>)> {
        if !self.is_clean_iface_arm_block(ci_blk, ci_op_id, by_block) {
            return None;
        }
        // Fast path: linear single-predecessor chain.
        let mut arm_rev = vec![ci_blk];
        let mut cur = ci_blk;
        for _ in 0..12 {
            let Some(preds) = live_preds.get(&cur) else {
                break;
            };
            if preds.len() != 1 {
                break;
            }
            let p = preds[0];
            if arm_rev.contains(&p) || !reached.contains(&p) || bypassed_blocks.contains(&p) {
                break;
            }
            if let Some(h) = self.match_null_head_block(
                p,
                cur,
                obj_root,
                by_block,
                live_succs,
                forced,
                branch_overrides,
            ) {
                arm_rev.reverse();
                return Some((h, arm_rev));
            }
            let p_succs = live_succs.get(&p).map(Vec::as_slice).unwrap_or(&[]);
            if p_succs == [cur] && self.is_clean_iface_arm_block(p, ci_op_id, by_block) {
                arm_rev.push(p);
                cur = p;
            } else {
                break;
            }
        }

        // General path: closed single-entry, single-exit pure dispatch/ClassInit hammock.
        let mut region: HashSet<i32> = HashSet::default();
        region.insert(ci_blk);
        let mut work = vec![ci_blk];
        let mut head_cand: Option<(i32, OpId, OpId, i32, i32)> = None;
        while let Some(u) = work.pop() {
            let preds = live_preds.get(&u)?;
            if preds.is_empty() {
                return None;
            }
            for &p in preds {
                if region.contains(&p) {
                    continue;
                }
                if !reached.contains(&p) || bypassed_blocks.contains(&p) {
                    return None;
                }
                if let Some(h) = self.match_null_head_block(
                    p,
                    u,
                    obj_root,
                    by_block,
                    live_succs,
                    forced,
                    branch_overrides,
                ) {
                    match head_cand {
                        None => head_cand = Some(h),
                        Some(prev) if prev.0 == h.0 && prev.4 == h.4 => {}
                        Some(_) => return None,
                    }
                    continue;
                }
                if !self.is_clean_iface_arm_block(p, ci_op_id, by_block) {
                    return None;
                }
                if region.insert(p) {
                    if region.len() > 24 {
                        return None;
                    }
                    work.push(p);
                }
            }
        }
        let h = head_cand?;
        let (head, _, _, _, nonnull_out) = h;
        if region.contains(&head) || !region.contains(&nonnull_out) {
            return None;
        }
        // Closed-region verification:
        // 1. No block in `region \ {ci_blk}` may exit `region`.
        // 2. No block in `region \ {nonnull_out}` may be entered from outside `region`.
        // 3. `nonnull_out`'s only external predecessor is `head`.
        for &rb in &region {
            if rb != ci_blk {
                let ss = live_succs.get(&rb).map(Vec::as_slice).unwrap_or(&[]);
                if ss.is_empty() || ss.iter().any(|s| !region.contains(s)) {
                    return None;
                }
            }
            let ps = live_preds.get(&rb).map(Vec::as_slice).unwrap_or(&[]);
            for &p in ps {
                if !region.contains(&p) && !(rb == nonnull_out && p == head) {
                    return None;
                }
            }
        }
        let mut ordered: Vec<i32> = region
            .iter()
            .copied()
            .filter(|&rb| rb != nonnull_out && rb != ci_blk)
            .collect();
        ordered.sort_unstable();
        let mut arm_chain = Vec::with_capacity(region.len());
        arm_chain.push(nonnull_out);
        arm_chain.extend(ordered);
        if ci_blk != nonnull_out {
            arm_chain.push(ci_blk);
        }
        Some((h, arm_chain))
    }

    /// Whether `v` only flows into `Multiequal` / `Indirect` bookkeeping ops
    /// or an unused trailing `MethodInfo*` input of a non-generic managed `Call`
    /// (never consumed by any real operation, return, managed call arg, store, or branch).
    pub(super) fn is_dead_phi_value(&mut self, v: VarnodeId) -> bool {
        let mut work = vec![v];
        let mut seen: HashSet<VarnodeId> = HashSet::default();
        while let Some(cur) = work.pop() {
            if !seen.insert(cur) {
                continue;
            }
            let uses: Vec<OpId> = self.f.vn(cur).descend().to_vec();
            for u in uses {
                if self.dropped.contains(&u) {
                    continue;
                }
                let uop = self.op(u);
                match uop.code() {
                    OpCode::Indirect => {
                        if let Some(out) = uop.get_out() {
                            if self.space(out) == "stack" {
                                return false;
                            }
                            work.push(out);
                        }
                    }
                    OpCode::Multiequal | OpCode::Copy | OpCode::Cast => {
                        if let Some(out) = uop.get_out() {
                            work.push(out);
                        }
                    }
                    OpCode::Call => {
                        // A trailing `MethodInfo*` register on a non-generic managed
                        // call is never emitted by CIL translation.
                        let num_in = uop.num_input();
                        let last = num_in - 1;
                        let is_only_last = num_in >= 2
                            && (1..last).all(|k| uop.get_in(k) != cur)
                            && uop.get_in(last) == cur;
                        let is_unused_mi = is_only_last
                            && self.callee(uop).ok().flatten().is_some_and(|c| {
                                c.spec.is_none()
                                    && self.rt.metadata.method(c.method).is_some_and(|m| {
                                        let expected = usize::from(m.parameter_count)
                                            + usize::from(!c.is_static);
                                        (num_in as usize) > expected + 1
                                    })
                            });
                        if !is_unused_mi {
                            return false;
                        }
                    }
                    _ => return false,
                }
            }
        }
        true
    }

    /// Whether a `"unique"` `Piece` combining two stack-space `Indirect` slices
    /// (e.g. Ghidra's 16-byte stack bookkeeping merge across an `InterfaceInvokeSlowPath`)
    /// is never consumed by any real operation anywhere in the function.
    fn is_dead_stack_piece(&self, piece_out: VarnodeId) -> bool {
        let mut work = vec![piece_out];
        let mut seen: HashSet<VarnodeId> = HashSet::default();
        while let Some(cur) = work.pop() {
            if !seen.insert(cur) {
                continue;
            }
            for &u in self.f.vn(cur).descend() {
                if self.dropped.contains(&u) {
                    continue;
                }
                let uop = self.op(u);
                match uop.code() {
                    OpCode::Multiequal
                    | OpCode::Indirect
                    | OpCode::Subpiece
                    | OpCode::Copy
                    | OpCode::Cast => {
                        if let Some(out) = uop.get_out() {
                            if !matches!(
                                uop.code(),
                                OpCode::Multiequal | OpCode::Indirect | OpCode::Subpiece
                            ) && self.space(out) == "stack"
                            {
                                return false;
                            }
                            work.push(out);
                        }
                    }
                    _ => return false,
                }
            }
        }
        true
    }

    /// Whether `iv` (an input to `jop` from inside `arm_set`) merely carries
    /// one of `jop`'s outside-`arm_set` inputs unchanged through `Indirect` /
    /// `Multiequal` / `Copy` / `Cast` plumbing inside `arm_set`.
    fn arm_phi_is_passthrough(&self, iv: VarnodeId, jop: &PcodeOp, arm_set: &HashSet<i32>) -> bool {
        // Collect `jop`'s inputs that originate outside `arm_set`.
        let mut outside_inputs: Vec<VarnodeId> = Vec::new();
        for i in 0..jop.num_input() {
            let x = self.peel_copy_cast(jop.get_in(i));
            let in_arm = self.f.vn(x).get_def().is_some_and(|d| {
                self.op(d)
                    .get_parent()
                    .is_some_and(|p| arm_set.contains(&self.block_index(p)))
            });
            if !in_arm {
                outside_inputs.push(x);
            }
        }
        if outside_inputs.is_empty() {
            return false;
        }
        let mut work = vec![iv];
        let mut seen: HashSet<VarnodeId> = HashSet::default();
        while let Some(cur) = work.pop() {
            let c = self.peel_copy_cast(cur);
            if !seen.insert(c) {
                continue;
            }
            let Some(d) = self.f.vn(c).get_def() else {
                if !outside_inputs.iter().any(|&o| self.same_vn(c, o)) {
                    return false;
                }
                continue;
            };
            let dop = self.op(d);
            let in_arm = dop
                .get_parent()
                .is_some_and(|p| arm_set.contains(&self.block_index(p)));
            if !in_arm {
                if !outside_inputs.iter().any(|&o| self.same_vn(c, o)) {
                    return false;
                }
                continue;
            }
            match dop.code() {
                OpCode::Copy | OpCode::Cast => work.push(dop.get_in(0)),
                OpCode::Indirect => {
                    // Any non-constant Indirect in a clean `arm_set` (which has zero
                    // stores and zero managed calls) preserves the input value.
                    if self.f.vn(dop.get_in(0)).is_constant() {
                        return false;
                    }
                    work.push(dop.get_in(0));
                }
                OpCode::Multiequal => {
                    for k in 0..dop.num_input() {
                        work.push(dop.get_in(k));
                    }
                }
                _ => return false,
            }
        }
        true
    }

    /// `v` before copies, casts and cuts to its low bytes.
    fn low_part_of(&self, v: VarnodeId) -> VarnodeId {
        let mut v = self.peel_copy_cast(v);
        while let Some(d) = self.def(v).filter(|d| {
            d.code() == OpCode::Subpiece
                && self.constant(d.get_in(1)) == Some(0)
                && self.f.vn(v).get_size() >= 4
        }) {
            v = self.peel_copy_cast(d.get_in(0));
        }
        v
    }

    /// Whether nothing but `reader` reads `v`, itself or through a copy or its
    /// low bytes. A merge nothing reads does not count.
    fn only_read_by(&mut self, v: VarnodeId, reader: OpId, depth: u32) -> bool {
        self.f.vn(v).descend().iter().all(|&u| {
            if u == reader || self.dropped.contains(&u) {
                return true;
            }
            let op = self.op(u);
            let Some(out) = op.get_out() else {
                return false;
            };
            match op.code() {
                OpCode::Multiequal => self.is_dead_phi_value(out),
                OpCode::Copy | OpCode::Cast | OpCode::Subpiece => {
                    depth > 0 && self.only_read_by(out, reader, depth - 1)
                }
                _ => false,
            }
        })
    }

    /// Whether every op that reads `v`, itself or through copies and merges,
    /// is `gone` or dropped, and there is one.
    pub(super) fn only_read_by_gone(&self, v: VarnodeId, gone: impl Fn(OpId) -> bool) -> bool {
        let mut work = vec![v];
        let mut seen: HashSet<VarnodeId> = HashSet::default();
        let mut read = false;
        while let Some(cur) = work.pop() {
            if !seen.insert(cur) {
                continue;
            }
            let given = self.ext_calls.values().any(|c| {
                c.out_vn == Some(cur)
                    || c.results.contains(&cur)
                    || c.args
                        .iter()
                        .any(|a| !matches!(a, ExtArg::Vn(x) if *x != cur))
            });
            if given {
                return false;
            }
            for &u in self.f.vn(cur).descend() {
                let op = self.op(u);
                if self.dropped.contains(&u) || gone(u) {
                    read = true;
                    continue;
                }
                if op.code() == OpCode::Multiequal
                    && (0..op.num_input())
                        .all(|i| op.get_in(i) != cur || self.dead_ways.contains(&(u, i)))
                {
                    read = true;
                    continue;
                }
                match (op.code(), op.get_out()) {
                    (OpCode::Multiequal | OpCode::Copy | OpCode::Cast, Some(out))
                        if self.space(out) != "stack" =>
                    {
                        work.push(out);
                    }
                    _ => return false,
                }
            }
        }
        read
    }

    /// Finds the inputs of merges that come on ways which were open in `before`
    /// and are not in `now`, from the blocks control enters at.
    fn find_dead_ways(
        &mut self,
        blocks: &[BlockId],
        by_block: &BTreeMap<i32, Vec<OpId>>,
        (before, now): (&HashMap<i32, Vec<i32>>, &HashMap<i32, Vec<i32>>),
        entered: &[i32],
    ) {
        let reach = |flow: &HashMap<i32, Vec<i32>>| {
            let mut found: HashSet<i32> = HashSet::default();
            let mut work = entered.to_vec();
            while let Some(b) = work.pop() {
                if found.insert(b) {
                    work.extend(flow.get(&b).into_iter().flatten());
                }
            }
            found
        };
        let (was, is) = (reach(before), reach(now));
        let open = |flow: &HashMap<i32, Vec<i32>>, reached: &HashSet<i32>, from: i32, to: i32| {
            reached.contains(&from) && flow.get(&from).is_some_and(|ways| ways.contains(&to))
        };
        for &b in blocks {
            let at = self.block_index(b);
            let ways: Vec<i32> = (0..self.f.block(b).size_in())
                .map(|i| self.block_index(self.f.block(b).get_in(i)))
                .collect();
            if !ways.iter().any(|&from| open(now, &is, from, at)) {
                continue;
            }
            for &o in by_block.get(&at).into_iter().flatten() {
                if self.op(o).code() != OpCode::Multiequal {
                    continue;
                }
                for (i, &from) in ways.iter().enumerate() {
                    if open(before, &was, from, at) && !open(now, &is, from, at) {
                        self.dead_ways.insert((o, i as i32));
                    }
                }
            }
        }
    }

    /// Whether a merge takes `v`, which a register holds.
    fn is_merged(&self, v: VarnodeId) -> bool {
        self.space(v) != "stack"
            && (self.f.vn(v).descend().iter())
                .any(|&u| self.op(u).code() == OpCode::Multiequal && !self.dropped.contains(&u))
    }

    /// Notes the results of recovered calls that merges take.
    fn find_merged_results(&mut self) {
        let mut found = Vec::new();
        for call in self.ext_calls.values() {
            let class_args: &[Ty] = match &call.parent_ty {
                Some(Ty::GenericInst { args, .. }) => args.as_slice(),
                _ => &[],
            };
            let Some(m) = self.rt.metadata.method(call.method) else {
                continue;
            };
            let ty = subst(&self.rt.registration.ty(m.return_type), class_args, &[]);
            for &v in call.results.iter().filter(|&&v| self.is_merged(v)) {
                found.push((v, ty.clone()));
            }
        }
        self.merged_results.extend(found);
    }

    /// The ops that read `results` from where the inlined method had them, not
    /// one made before (a merge the call's receiver has too).
    pub(super) fn made_by_reads(&self, results: &[VarnodeId]) -> Vec<OpId> {
        (results.iter())
            .filter(|&&v| !self.is_merged(v))
            .filter_map(|&v| self.f.vn(v).get_def())
            .filter(|&d| {
                matches!(
                    self.op(d).code(),
                    OpCode::Load | OpCode::Subpiece | OpCode::IntAnd
                )
            })
            .collect()
    }

    /// The values the code after an inlined method reads from field
    /// `returned.2` of its receiver, as the method itself would return it:
    /// `head` ends in the test for the call, `null_out` is where there is
    /// none. `None` when one of them is not surely what the method returns.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn inlined_results(
        &mut self,
        returned: (&Place, u32, &FieldPath),
        ret_ty: &Ty,
        (head, null_out): (i32, i32),
        arm: &[i32],
        by_block: &BTreeMap<i32, Vec<OpId>>,
        (succs, preds): (&HashMap<i32, Vec<i32>>, &HashMap<i32, Vec<i32>>),
        reached: &HashSet<i32>,
    ) -> R<Option<Vec<VarnodeId>>> {
        if self.is_struct(ret_ty) || matches!(ret_ty, Ty::Var(_) | Ty::MVar(_)) {
            return Ok(None);
        }
        let (receiver, owner, path) = returned;
        let size = self.size_of(ret_ty);
        // The blocks control reaches without passing `head`.
        let mut without: HashSet<i32> = HashSet::default();
        let mut work: Vec<i32> = (reached.iter().copied())
            .filter(|b| preds.get(b).is_none_or(Vec::is_empty))
            .chain(by_block.keys().next().copied())
            .collect();
        while let Some(b) = work.pop() {
            if b != head && without.insert(b) {
                work.extend(succs.get(&b).into_iter().flatten());
            }
        }
        let is_result = |t: &mut Self, v: VarnodeId| -> Option<LaneSrc> {
            let (p, src) = t.place_of_field_vn(v, false)?;
            (i64::from(t.f.vn(v).get_size()) == size
                && t.external_struct_ancestors(&p)
                    .iter()
                    .any(|(p, od, _, fp)| *od == owner && fp == path && t.same_place(p, receiver)))
            .then_some(src)
        };
        let mut found: Vec<(VarnodeId, LaneSrc)> = Vec::new();
        for (&b, ops) in by_block {
            if without.contains(&b) || arm.contains(&b) || !reached.contains(&b) {
                continue;
            }
            for &o in ops {
                let op = self.op(o);
                if self.dropped.contains(&o) || op.code() == OpCode::Indirect {
                    continue;
                }
                if matches!(op.code(), OpCode::Load | OpCode::Subpiece)
                    && let Some(out) = op.get_out()
                {
                    if let Some(src) = is_result(self, out) {
                        found.push((out, src));
                    }
                    continue;
                }
                // The field cut out of a wider register.
                if op.code() == OpCode::IntAnd
                    && size < 8
                    && self.constant(op.get_in(1)) == Some((1 << (8 * size)) - 1)
                    && let (Some(out), wide) = (op.get_out(), op.get_in(0))
                    && let Some((p, src)) = self.place_of_field_vn(wide, false)
                    && (self.external_struct_ancestors(&p).iter()).any(|(p, od, _, fp)| {
                        *od == owner && fp == path && self.same_place(p, receiver)
                    })
                {
                    found.push((out, src));
                    continue;
                }
                if op.code() == OpCode::Multiequal && b != null_out {
                    continue;
                }
                for v in (0..op.num_input()).map(|i| op.get_in(i)) {
                    if self.space(v) == "stack"
                        && op.get_out().is_none_or(|out| self.space(out) != "stack")
                        && let Some(src) = is_result(self, v)
                    {
                        // What a merge takes is the copy.
                        let copy = (op.get_out()).filter(|&out| {
                            matches!(op.code(), OpCode::Copy | OpCode::Cast) && self.is_merged(out)
                        });
                        found.push((copy.unwrap_or(v), src));
                    }
                }
            }
        }
        let mut values: Vec<VarnodeId> = Vec::new();
        for (v, src) in found {
            if values.contains(&v) {
                continue;
            }
            if !self.lane_unclobbered_to_anchor(
                receiver,
                src,
                head,
                &[null_out],
                by_block,
                preds,
            )? {
                // The slot holds something else by then (the next `await` of
                // the same type uses it again). It stays the read it is.
                continue;
            }
            // Read only where the call has been made.
            for &u in self.f.vn(v).descend() {
                let op = self.op(u);
                let Some(parent) = op.get_parent() else {
                    continue;
                };
                let at = self.block_index(parent);
                if self.dropped.contains(&u) || !reached.contains(&at) || arm.contains(&at) {
                    continue;
                }
                let early = if op.code() == OpCode::Multiequal {
                    (0..op.num_input()).any(|i| {
                        let pred = self.block_index(self.f.block(parent).get_in(i as _));
                        op.get_in(i) == v && without.contains(&pred) && reached.contains(&pred)
                    })
                } else {
                    // `head` itself comes before the call.
                    without.contains(&at) || at == head
                };
                if early {
                    return Ok(None);
                }
            }
            values.push(v);
        }
        Ok(Some(values))
    }

    /// Whether a merge at the start of `join` that something reads takes a
    /// value from the blocks `arm` it does not also get from elsewhere.
    /// `result`: what the call in `arm` returns, and the values that are the
    /// same on the other way.
    pub(super) fn arm_value_needed(
        &mut self,
        join: i32,
        arm: &HashSet<i32>,
        result: Option<(VarnodeId, &[VarnodeId])>,
        by_block: &BTreeMap<i32, Vec<OpId>>,
    ) -> bool {
        for &jo in by_block.get(&join).into_iter().flatten() {
            let jop = self.op(jo);
            if jop.code() != OpCode::Multiequal {
                continue;
            }
            let Some(jout) = jop.get_out() else {
                continue;
            };
            if self.space(jout) == "ram"
                || self.f.vn(jout).descend().is_empty()
                || self.is_dead_phi_value(jout)
            {
                continue;
            }
            let jop = self.op(jo);
            let is_stack_phi = self.space(jout) == "stack";
            let needed = (0..jop.num_input()).any(|i| {
                let iv = self.peel_copy_cast(jop.get_in(i));
                let Some(dop) = self.def(iv) else {
                    return false;
                };
                if dop.code() == OpCode::Indirect
                    && ((is_stack_phi || self.space(iv) == "stack")
                        && !self.folded_stack_store(dop)
                        // What a call left in a register nothing reads.
                        || self.constant(dop.get_in(0)) == Some(0))
                {
                    return false;
                }
                if let Some((returned, same)) = result
                    && self.same_vn(iv, returned)
                    && (0..jop.num_input()).any(|k| {
                        let other = jop.get_in(k);
                        same.contains(&other) || same.contains(&self.peel_copy_cast(other))
                    })
                {
                    return false;
                }
                dop.get_parent()
                    .is_some_and(|p| arm.contains(&self.block_index(p)))
                    && !self.arm_phi_is_passthrough(iv, jop, arm)
            });
            if needed {
                return true;
            }
        }
        false
    }

    /// Whether every non-dropped use of `v` flows solely (through optional
    /// `Copy`/`Cast` chains) into `target_op`.
    fn sole_consumer_through_copies(&self, v: VarnodeId, target_op: OpId, depth: usize) -> bool {
        if depth > 6 {
            return false;
        }
        for &u in self.f.vn(v).descend() {
            if u == target_op || self.dropped.contains(&u) {
                continue;
            }
            let uop = self.op(u);
            if matches!(uop.code(), OpCode::Copy | OpCode::Cast)
                && let Some(out) = uop.get_out()
                && self.sole_consumer_through_copies(out, target_op, depth + 1)
            {
                continue;
            }
            return false;
        }
        true
    }

    /// Whether a stack-space zero-fill `out = Copy #0` at `[off, off + sz)` is
    /// provably dead across all reachable code (its SSA closure only reaches
    /// `Multiequal`s, unreachable blocks, or `Indirect`s of calls whose stack
    /// pointer arguments cannot overlap `[off, off + sz)`, and no rewritten
    /// `ext_calls` reads `[off, off + sz)`).
    fn is_dead_stack_write(
        &mut self,
        out: VarnodeId,
        by_block: &BTreeMap<i32, Vec<OpId>>,
        reached: &HashSet<i32>,
        bypassed_blocks: &HashSet<i32>,
    ) -> bool {
        let ls = self.f.vn(out).get_offset() as i64;
        let le = ls.wrapping_add(i64::from(self.f.vn(out).get_size()));
        // Never treat a stack slot as dead if any rewritten `ExtCall` in a
        // reachable block takes its address/value.
        let ext_ops: Vec<(OpId, Option<Place>, Vec<ExtArg>)> = self
            .ext_calls
            .iter()
            .map(|(&op_id, ec)| (op_id, ec.receiver.clone(), ec.args.clone()))
            .collect();
        for (op_id, recv, args) in ext_ops {
            let Some(pb) = self.op(op_id).get_parent() else {
                continue;
            };
            let ub = self.block_index(pb);
            if !reached.contains(&ub) || bypassed_blocks.contains(&ub) {
                continue;
            }
            if let Some(ref p) = recv
                && let Some((rs, re)) = self.place_stack_range(p)
                && rs < le
                && re > ls
            {
                return false;
            }
            let saved = self.current;
            self.current = Some(op_id);
            let mut arg_overlaps = false;
            for a in &args {
                if let ExtArg::StructAt(v, ty) = a {
                    match self.addr_of(*v) {
                        Ok(Some(Addr {
                            base: Base::Stack(slot),
                            offset,
                            ..
                        })) => {
                            let s = slot.wrapping_add(offset as u64) as i64;
                            let e = s.wrapping_add(self.size_of(ty).max(1));
                            if s < le && e > ls {
                                arg_overlaps = true;
                                break;
                            }
                        }
                        Ok(_) => {}
                        Err(_) => {
                            arg_overlaps = true;
                            break;
                        }
                    }
                }
            }
            self.current = saved;
            if arg_overlaps {
                return false;
            }
        }
        let mut work = vec![out];
        let mut seen: HashSet<VarnodeId> = HashSet::default();
        while let Some(cur) = work.pop() {
            if !seen.insert(cur) {
                continue;
            }
            for &u in self.f.vn(cur).descend() {
                if self.dropped.contains(&u) {
                    continue;
                }
                let uop = self.op(u);
                let Some(pb) = uop.get_parent() else {
                    return false;
                };
                let ub = self.block_index(pb);
                if !reached.contains(&ub) || bypassed_blocks.contains(&ub) {
                    continue;
                }
                match uop.code() {
                    OpCode::Multiequal => {
                        let Some(mo) = uop.get_out() else {
                            return false;
                        };
                        work.push(mo);
                    }
                    OpCode::Indirect => {
                        let Some(io) = uop.get_out() else {
                            return false;
                        };
                        // Find the Call/Callind/Store at the same address in `ub` and
                        // ensure it cannot read `[ls, le)` via a stack pointer.
                        let iaddr = uop.get_addr().get_offset();
                        let ops = by_block.get(&ub).map(Vec::as_slice).unwrap_or(&[]);
                        for &co in ops {
                            if self.dropped.contains(&co) {
                                continue;
                            }
                            let cop = self.op(co);
                            if cop.get_addr().get_offset() != iaddr {
                                continue;
                            }
                            match cop.code() {
                                OpCode::Call | OpCode::Callind | OpCode::Callother => {
                                    if cop.code() == OpCode::Call
                                        && matches!(self.upkeep(cop), Ok(Some(_)))
                                    {
                                        continue;
                                    }
                                    let saved = self.current;
                                    self.current = Some(co);
                                    let mut may_read = false;
                                    for k in 1..cop.num_input() {
                                        let arg = cop.get_in(k);
                                        if self.f.vn(arg).is_constant()
                                            || self.f.vn(arg).get_size()
                                                != self.layout.ptr_size as i32
                                        {
                                            continue;
                                        }
                                        match self.addr_of(arg) {
                                            Ok(Some(Addr {
                                                base: Base::Stack(slot),
                                                offset,
                                                ..
                                            })) => {
                                                let s = slot.wrapping_add(offset as u64) as i64;
                                                if s < le {
                                                    // Check if a known stack slot or scalar at `s` ends before `ls`.
                                                    let known_end = self
                                                        .stack_types
                                                        .get(&(s as u64))
                                                        .map(|ty| {
                                                            s.wrapping_add(self.size_of(ty).max(1))
                                                        })
                                                        .or_else(|| {
                                                            let p = self
                                                                .place_at(Addr {
                                                                    base: Base::Stack(s as u64),
                                                                    offset: 0,
                                                                    index: None,
                                                                })
                                                                .ok()??;
                                                            let mut root = &p;
                                                            while let Place::Inner {
                                                                outer, ..
                                                            } = root
                                                            {
                                                                root = outer;
                                                            }
                                                            self.place_stack_range(root)
                                                                .map(|(_, e)| e)
                                                        });
                                                    if known_end.is_none_or(|e| e > ls) {
                                                        may_read = true;
                                                        break;
                                                    }
                                                }
                                            }
                                            Ok(_) => {}
                                            Err(_) => {
                                                may_read = true;
                                                break;
                                            }
                                        }
                                    }
                                    self.current = saved;
                                    if may_read {
                                        return false;
                                    }
                                }
                                OpCode::Store => return false,
                                _ => {}
                            }
                        }
                        work.push(io);
                    }
                    _ => return false,
                }
            }
        }
        true
    }

    /// Runs before `plan_eh` (after `find_dispatches`, `skippable`, `recover_list_adds`,
    /// and `recover_list_clears`) to rewrite inlined external assembly methods into
    /// exact CIL calls to their canonical public API methods.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn recover_inlined_externals(
        &mut self,
        blocks: &[BlockId],
        by_block: &BTreeMap<i32, Vec<OpId>>,
        by_index: &HashMap<i32, BlockId>,
        forced: &mut HashMap<i32, i32>,
        branch_overrides: &mut HashMap<i32, Vec<i32>>,
        eh_seed_lps: Option<&HashMap<i32, i32>>,
        transferred_eh_seeds: &mut HashMap<i32, i32>,
    ) -> R<()> {
        let empty = Vec::new();

        // Build current live CFG edges.
        let mut live_succs: HashMap<i32, Vec<i32>> = HashMap::default();
        for &b in blocks {
            let idx = self.block_index(b);
            let succs: Vec<i32> = if let Some(&k) = forced.get(&idx) {
                vec![k]
            } else {
                let fb = self.f.block(b);
                (0..fb.size_out())
                    .map(|i| self.block_index(fb.get_out(i)))
                    .collect()
            };
            live_succs.insert(idx, succs);
        }

        let flow_before = live_succs.clone();

        // Compute currently reachable blocks from entry so we never request templates
        // for dead init/unreachable code, and build `live_preds` strictly from
        // reachable predecessors (excluding dead forced-off ClassInit/MetadataInit arms).
        let mut reached: HashSet<i32> = HashSet::default();
        if let Some(&entry_b) = blocks.first() {
            let mut stack = vec![self.block_index(entry_b)];
            // `SetException` is inlined into the `catch` of an async method.
            stack.extend(eh_seed_lps.into_iter().flat_map(|lps| lps.values()));
            while let Some(b) = stack.pop() {
                if reached.insert(b)
                    && let Some(ss) = live_succs.get(&b)
                {
                    stack.extend(ss.iter().copied());
                }
            }
        }
        let mut live_preds: HashMap<i32, Vec<i32>> = HashMap::default();
        for (&src, ss) in &live_succs {
            if !reached.contains(&src) {
                continue;
            }
            for &dst in ss {
                live_preds.entry(dst).or_default().push(src);
            }
        }

        // ------------------------------------------------------------------
        // Pass 1: WrapperCall (e.g. Quaternion.Euler, Quaternion.LookRotation)
        // ------------------------------------------------------------------
        for &b in blocks {
            let bidx = self.block_index(b);
            if !reached.contains(&bidx) {
                continue;
            }
            let bops = by_block.get(&bidx).unwrap_or(&empty);
            for &o in bops {
                if self.dropped.contains(&o)
                    || self.synthetic_calls.contains_key(&o)
                    || self.ext_calls.contains_key(&o)
                {
                    continue;
                }
                let op = self.op(o);
                if op.code() != OpCode::Call {
                    continue;
                }
                let Ok(Some(c)) = self.callee(op) else {
                    continue;
                };
                if !c.is_static {
                    continue;
                }
                let owner = self.e.layout.method_owner[c.method as usize];
                let flags = self
                    .rt
                    .metadata
                    .method(c.method)
                    .map_or(6, |mm| u32::from(mm.flags) & 7);
                if self.accessible(owner, flags) {
                    continue;
                }
                let (img, _) = self.e.layout.methods[c.method as usize];
                if img == self.e.image {
                    continue;
                }
                let Some(tmpls) = self.ext_templates.get(&owner) else {
                    self.wanted_templates.push(owner);
                    continue;
                };
                let mut candidates: Vec<&ExtTemplate> = tmpls
                    .iter()
                    .filter(|t| matches!(t.body, ExtBody::WrapperCall { callee, .. } if callee == c.method))
                    .collect();
                // Prefer scalar-parameter overloads (e.g. `Euler(float, float, float)` over `Euler(Vector3)`).
                candidates.sort_by_key(|t| match &t.body {
                    ExtBody::WrapperCall { args, .. } => !args.iter().all(|a| {
                        matches!(
                            a,
                            ExtParamTransform::ScaledFloatLanes {
                                scalar_params: true,
                                ..
                            }
                        )
                    }),
                    _ => true,
                });

                let cm = match self.rt.metadata.method(c.method) {
                    Some(cm) => cm,
                    None => continue,
                };
                // Raw call inputs excluding trailing MethodInfo* (if present).
                let mut raw_inputs: Vec<VarnodeId> =
                    (1..op.num_input()).map(|i| op.get_in(i)).collect();
                if raw_inputs.len() > usize::from(cm.parameter_count) {
                    raw_inputs.pop();
                }

                for tmpl in candidates {
                    let ExtBody::WrapperCall { args, .. } = &tmpl.body else {
                        continue;
                    };
                    let mut pub_args: Vec<(usize, ExtArg)> = Vec::new();
                    let mut drop_ops: Vec<OpId> = Vec::new();
                    let mut cursor = 0usize;
                    let mut ok = true;

                    for transform in args {
                        match transform {
                            ExtParamTransform::ScaledFloatLanes {
                                param_idx,
                                scales,
                                scalar_params,
                                ty,
                                callee_by_ref,
                            } => {
                                let nlanes = scales.len();
                                let extracted = if *callee_by_ref {
                                    let Some(&arg) = raw_inputs.get(cursor) else {
                                        ok = false;
                                        break;
                                    };
                                    cursor += 1;
                                    self.unpack_stack_float_lanes(arg, nlanes, bops, o)
                                } else if cursor < raw_inputs.len()
                                    && let Some(l) = self.unpack_hfa_float_lanes(
                                        raw_inputs[cursor],
                                        bops,
                                        o,
                                        nlanes,
                                    )
                                {
                                    cursor += 1;
                                    Some((l, Vec::new()))
                                } else if cursor + nlanes <= raw_inputs.len()
                                    && raw_inputs[cursor..cursor + nlanes]
                                        .iter()
                                        .all(|&v| self.f.vn(self.root(v)).get_size() == 4)
                                {
                                    let l = raw_inputs[cursor..cursor + nlanes]
                                        .iter()
                                        .map(|&v| {
                                            let rv = self.root(v);
                                            if let Some(cv) = self.constant(rv) {
                                                RawLane::ConstBits(cv as u32)
                                            } else {
                                                RawLane::Vn(rv)
                                            }
                                        })
                                        .collect();
                                    cursor += nlanes;
                                    Some((l, Vec::new()))
                                } else {
                                    None
                                };

                                let Some((lanes, prep_drops)) = extracted else {
                                    ok = false;
                                    break;
                                };
                                drop_ops.extend(prep_drops);

                                let mut resolved_lanes: Vec<ExtArg> = Vec::with_capacity(nlanes);
                                for (&lane, &scale_opt) in lanes.iter().zip(scales.iter()) {
                                    match (lane, scale_opt) {
                                        (RawLane::ConstBits(cbits), Some(kbits)) => {
                                            let Some(inv) = invert_f32_scale(cbits, kbits) else {
                                                ok = false;
                                                break;
                                            };
                                            resolved_lanes.push(ExtArg::ConstF32(inv));
                                        }
                                        (RawLane::ConstBits(cbits), None) => {
                                            resolved_lanes.push(ExtArg::ConstF32(cbits));
                                        }
                                        (RawLane::Vn(v), Some(kbits)) => {
                                            let rv = self.root(v);
                                            if let Some(d_id) = self.f.vn(rv).get_def()
                                                && self.op(d_id).code() == OpCode::FloatMult
                                            {
                                                let dop = self.op(d_id);
                                                if self.constant(dop.get_in(1))
                                                    == Some(u64::from(kbits))
                                                {
                                                    resolved_lanes.push(ExtArg::Vn(dop.get_in(0)));
                                                    if self.f.vn(rv).descend().len() <= 1 {
                                                        drop_ops.push(d_id);
                                                    }
                                                    continue;
                                                }
                                                if self.constant(dop.get_in(0))
                                                    == Some(u64::from(kbits))
                                                {
                                                    resolved_lanes.push(ExtArg::Vn(dop.get_in(1)));
                                                    if self.f.vn(rv).descend().len() <= 1 {
                                                        drop_ops.push(d_id);
                                                    }
                                                    continue;
                                                }
                                            }
                                            if let Some(cbits) = self.constant(rv)
                                                && let Some(inv) =
                                                    invert_f32_scale(cbits as u32, kbits)
                                            {
                                                resolved_lanes.push(ExtArg::ConstF32(inv));
                                                continue;
                                            }
                                            ok = false;
                                            break;
                                        }
                                        (RawLane::Vn(v), None) => {
                                            resolved_lanes.push(ExtArg::Vn(self.root(v)));
                                        }
                                    }
                                }
                                if !ok {
                                    break;
                                }
                                if *scalar_params {
                                    for (i, la) in resolved_lanes.into_iter().enumerate() {
                                        pub_args.push((*param_idx + i, la));
                                    }
                                } else {
                                    pub_args.push((
                                        *param_idx,
                                        ExtArg::FloatStruct {
                                            ty: ty.clone(),
                                            lanes: resolved_lanes,
                                        },
                                    ));
                                }
                            }
                            ExtParamTransform::PassThrough {
                                param_idx,
                                ty,
                                callee_by_ref,
                            } => {
                                let Some(&arg) = raw_inputs.get(cursor) else {
                                    ok = false;
                                    break;
                                };
                                cursor += 1;
                                if *callee_by_ref {
                                    if let Some(nlanes) = float_struct_lane_count(self.rt, ty)
                                        && let Some((lanes, prep_drops)) =
                                            self.unpack_stack_float_lanes(arg, nlanes, bops, o)
                                    {
                                        drop_ops.extend(prep_drops);
                                        let ext_lanes = lanes
                                            .into_iter()
                                            .map(|l| match l {
                                                RawLane::Vn(v) => ExtArg::Vn(v),
                                                RawLane::ConstBits(c) => ExtArg::ConstF32(c),
                                            })
                                            .collect();
                                        pub_args.push((
                                            *param_idx,
                                            ExtArg::FloatStruct {
                                                ty: ty.clone(),
                                                lanes: ext_lanes,
                                            },
                                        ));
                                    } else if matches!(self.addr_of(arg), Ok(Some(_))) {
                                        pub_args
                                            .push((*param_idx, ExtArg::StructAt(arg, ty.clone())));
                                    } else {
                                        ok = false;
                                        break;
                                    }
                                } else if self.is_struct(ty) {
                                    pub_args
                                        .push((*param_idx, ExtArg::BuildStruct(arg, ty.clone())));
                                } else {
                                    pub_args.push((*param_idx, ExtArg::Vn(arg)));
                                }
                            }
                        }
                    }

                    if !ok || cursor != raw_inputs.len() {
                        continue;
                    }
                    let pm = match self.rt.metadata.method(tmpl.method) {
                        Some(pm) => pm,
                        None => continue,
                    };
                    if pub_args.len() != usize::from(pm.parameter_count) {
                        continue;
                    }
                    pub_args.sort_by_key(|(idx, _)| *idx);
                    if !pub_args.iter().enumerate().all(|(i, (idx, _))| i == *idx) {
                        continue;
                    }
                    let ordered_args: Vec<ExtArg> = pub_args.into_iter().map(|(_, a)| a).collect();
                    for d_id in drop_ops {
                        self.dropped.insert(d_id);
                    }
                    let returns =
                        self.rt.registration.ty(pm.return_type) != Ty::Primitive(kind::VOID);
                    self.ext_calls.insert(
                        o,
                        ExtCall {
                            method: tmpl.method,
                            parent_ty: None,
                            receiver: None,
                            args: ordered_args,
                            returns,
                            out_vn: op.get_out(),
                            store_to_local: false,
                            noreturn_throw: false,
                            branch_on_ret: None,
                            results: Vec::new(),
                        },
                    );
                    break;
                }
            }
        }

        // ------------------------------------------------------------------
        // Pass 2: ThrowGuard (e.g. System.Math.Clamp)
        // ------------------------------------------------------------------
        for &b in blocks {
            let throw_blk = self.block_index(b);
            if !reached.contains(&throw_blk) {
                continue;
            }
            let eh_lp = eh_seed_lps.and_then(|m| m.get(&throw_blk).copied());
            let throw_succs = live_succs.get(&throw_blk).cloned().unwrap_or_default();
            let normal_succs: Vec<i32> = throw_succs
                .iter()
                .copied()
                .filter(|&s| Some(s) != eh_lp)
                .collect();
            if normal_succs.len() > 1 {
                continue;
            }
            let bops = by_block.get(&throw_blk).unwrap_or(&empty);
            let is_direct_noreturn = eh_lp.is_none()
                && normal_succs.is_empty()
                && bops
                    .last()
                    .is_some_and(|&last| self.op(last).code() == OpCode::Return);
            let is_eh_halt_fallthrough = eh_lp.is_some()
                && normal_succs.len() == 1
                && live_succs.get(&normal_succs[0]).is_some_and(Vec::is_empty)
                && by_block.get(&normal_succs[0]).is_some_and(|hops| {
                    hops.last().is_some_and(|&last| {
                        let lop = self.op(last);
                        lop.code() == OpCode::Return && lop.get_halt_type() != 0
                    }) && hops.iter().all(|&ho| {
                        self.dropped.contains(&ho)
                            || matches!(
                                self.op(ho).code(),
                                OpCode::Copy
                                    | OpCode::Cast
                                    | OpCode::Indirect
                                    | OpCode::Multiequal
                                    | OpCode::Return
                            )
                    })
                });
            if normal_succs.is_empty() && !is_direct_noreturn {
                continue;
            }
            // Verify `throw_blk` has exactly 1 non-init Call and 0 Stores / Callinds
            // (and at most its synthetic EH Cbranch when inside a try region).
            let last_op = bops.last().copied();
            let mut single_call: Option<OpId> = None;
            let mut throw_blk_ok = true;
            for &o in bops {
                if self.dropped.contains(&o) {
                    continue;
                }
                let op = self.op(o);
                match op.code() {
                    OpCode::Store | OpCode::Callind | OpCode::Branchind => {
                        throw_blk_ok = false;
                        break;
                    }
                    OpCode::Cbranch => {
                        if eh_lp.is_none() || Some(o) != last_op {
                            throw_blk_ok = false;
                            break;
                        }
                    }
                    OpCode::Call => {
                        if self.is_pure_runtime_init_call(op) {
                            continue;
                        }
                        if single_call.is_some() {
                            throw_blk_ok = false;
                            break;
                        }
                        single_call = Some(o);
                    }
                    _ => {}
                }
            }
            if !throw_blk_ok {
                continue;
            }
            let Some(throw_call_id) = single_call else {
                continue;
            };
            if self.synthetic_calls.contains_key(&throw_call_id)
                || self.ext_calls.contains_key(&throw_call_id)
            {
                continue;
            }
            let throw_op = self.op(throw_call_id);
            let Ok(Some(c)) = self.callee(throw_op) else {
                continue;
            };
            if !c.is_static || throw_op.num_input() < 3 {
                continue;
            }
            let owner = self.e.layout.method_owner[c.method as usize];
            let flags = self
                .rt
                .metadata
                .method(c.method)
                .map_or(6, |mm| u32::from(mm.flags) & 7);
            if self.accessible(owner, flags) {
                continue;
            }
            let (img, _) = self.e.layout.methods[c.method as usize];
            if img == self.e.image {
                continue;
            }
            let Some(tmpls) = self.ext_templates.get(&owner) else {
                self.wanted_templates.push(owner);
                continue;
            };
            // Determine the instantiated element type of `throw_callee`.
            let call_elem_ty = if let Some(sp) = &c.spec
                && sp.method_args.len() == 1
            {
                Some(sp.method_args[0].clone())
            } else {
                self.rt
                    .metadata
                    .method(c.method)
                    .and_then(|mm| self.rt.metadata.parameter(mm.parameter_start))
                    .map(|p| self.rt.registration.ty(p.type_index))
            };
            let Some(call_elem_ty) = call_elem_ty else {
                continue;
            };
            let matched_tmpl = tmpls.iter().find_map(|t| match &t.body {
                ExtBody::ThrowGuard {
                    throw_callee,
                    elem_ty,
                    cmp_kind,
                } if *throw_callee == c.method && *elem_ty == call_elem_ty => {
                    Some((t.method, *cmp_kind))
                }
                _ => None,
            });
            let Some((public_method, cmp_kind)) = matched_tmpl else {
                continue;
            };

            let min_vn = throw_op.get_in(1);
            let max_vn = throw_op.get_in(2);

            // Walk backward up any single-predecessor pure/init chain from `throw_blk`
            // to find the `Cbranch` block `guard_blk` that tests `max < min`.
            let mut cur_blk = throw_blk;
            let mut guard_blk = None;
            let mut chain_ok = true;
            for _ in 0..4 {
                let Some(preds) = live_preds.get(&cur_blk) else {
                    chain_ok = false;
                    break;
                };
                if preds.len() != 1 {
                    chain_ok = false;
                    break;
                }
                let p = preds[0];
                let p_succs = live_succs.get(&p).map(Vec::as_slice).unwrap_or(&[]);
                if p_succs.len() == 2 && !forced.contains_key(&p) {
                    guard_blk = Some((p, cur_blk));
                    break;
                }
                if p_succs == [cur_blk] {
                    // Intervening block (e.g. forced ClassInit check): must have zero side effects.
                    let p_ops = by_block.get(&p).unwrap_or(&empty);
                    let pure = p_ops.iter().all(|&po| {
                        self.dropped.contains(&po)
                            || match self.op(po).code() {
                                OpCode::Store | OpCode::Callind | OpCode::Branchind => false,
                                OpCode::Call => self.is_pure_runtime_init_call(self.op(po)),
                                _ => true,
                            }
                    });
                    if !pure {
                        chain_ok = false;
                        break;
                    }
                    cur_blk = p;
                } else {
                    chain_ok = false;
                    break;
                }
            }
            if !chain_ok {
                continue;
            }
            let Some((guard_b, throw_entry)) = guard_blk else {
                continue;
            };
            let g_ops = by_block.get(&guard_b).unwrap_or(&empty);
            let Some(&g_cb) = g_ops.last() else {
                continue;
            };
            if self.op(g_cb).code() != OpCode::Cbranch {
                continue;
            }
            let Some(&guard_bid) = by_index.get(&guard_b) else {
                continue;
            };
            let g_fb = self.f.block(guard_bid);
            if g_fb.size_out() != 2 {
                continue;
            }
            let g_false = self.block_index(g_fb.get_out(0));
            let g_true = self.block_index(g_fb.get_out(1));
            let Some((true_is_throw, _cond_ops)) = self.match_minmax_guard_branch(
                self.op(g_cb).get_in(1),
                self.op(g_cb).is_boolean_flip(),
                min_vn,
                max_vn,
                cmp_kind,
                guard_b,
            ) else {
                continue;
            };
            let (expected_throw_entry, ok_blk) = if true_is_throw {
                (g_true, g_false)
            } else {
                (g_false, g_true)
            };
            if expected_throw_entry != throw_entry {
                continue;
            }
            if !is_direct_noreturn && !is_eh_halt_fallthrough && normal_succs != [ok_blk] {
                continue;
            }

            // Proven: `throw_blk` is ONLY entered when `max < min`, and ONLY calls
            // `throw_callee(min, max)` before either halting or rejoining `ok_blk`.
            // Rewriting `throw_call_id` to `public_method(min, min, max)` (discarding
            // its unreachable return) preserves 100% identical runtime behavior (same
            // exception type, message, and values) even when Clang fused surrounding
            // caller arithmetic into the post-guard select!
            self.ext_calls.insert(
                throw_call_id,
                ExtCall {
                    method: public_method,
                    parent_ty: None,
                    receiver: None,
                    args: vec![ExtArg::Vn(min_vn), ExtArg::Vn(min_vn), ExtArg::Vn(max_vn)],
                    returns: true,
                    out_vn: None,
                    store_to_local: false,
                    noreturn_throw: is_direct_noreturn,
                    branch_on_ret: None,
                    results: Vec::new(),
                },
            );
        }

        // ------------------------------------------------------------------
        // Pass 3: Memory-backed GuardedIface
        // (e.g. AsyncUniTaskMethodBuilder[.SetResult/.SetException],
        //       AsyncUniTaskMethodBuilder<T>[.SetResult/.SetException],
        //       UniTask+Awaiter[.get_IsCompleted/.GetResult],
        //       UniTask<T>+Awaiter[.get_IsCompleted/.GetResult])
        // ------------------------------------------------------------------
        let mut bypassed_blocks: HashSet<i32> = HashSet::default();
        let mut candidate_load_drops: Vec<OpId> = Vec::new();
        for &b in blocks {
            let ci_blk = self.block_index(b);
            if !reached.contains(&ci_blk) || bypassed_blocks.contains(&ci_blk) {
                continue;
            }
            let bops = by_block.get(&ci_blk).unwrap_or(&empty);
            for &ci_op_id in bops {
                if self.dropped.contains(&ci_op_id)
                    || self.synthetic_calls.contains_key(&ci_op_id)
                    || self.ext_calls.contains_key(&ci_op_id)
                {
                    continue;
                }
                let ci_op = self.op(ci_op_id);
                if ci_op.code() != OpCode::Callind {
                    continue;
                }
                let sem0 = self.sem(ci_op.get_in(0));
                let (object, iface_def, slot, rgctx_vtable_ptr) = match sem0 {
                    Ok(Sem::VSlot {
                        object,
                        slot,
                        method: false,
                        interface: Some(iface_ref),
                    }) => {
                        let iface_def = match iface_ref {
                            InterfaceRef::Type(t) => match self.rt.registration.ty(t) {
                                Ty::Def { def, .. } | Ty::GenericInst { def, .. } => def,
                                _ => continue,
                            },
                            InterfaceRef::Spec(s) => {
                                let Some(sp) = self.rt.registration.method_spec(s) else {
                                    continue;
                                };
                                let Some(mm) = self.rt.metadata.method(sp.method) else {
                                    continue;
                                };
                                mm.declaring_type
                            }
                        };
                        (object, iface_def, slot, None)
                    }
                    _ => {
                        let Some((object, iface_def, slot, vtable_ptr)) =
                            self.resolve_rgctx_iface_dispatch(ci_op)
                        else {
                            continue;
                        };
                        (object, iface_def, slot, Some(vtable_ptr))
                    }
                };

                // Require `object` to come from a private field of an external value type
                // (either `Load(ptr)` or a Ghidra-promoted `stack`-space struct field).
                let obj_root = self.peel_copy_cast(object);
                let Some((obj_place, obj_src)) = self.place_of_field_vn(obj_root, false) else {
                    continue;
                };
                let load_id_opt = obj_src.load();
                let ancestors = self.external_struct_ancestors(&obj_place);
                if ancestors.is_empty() {
                    continue;
                }
                let missing: Vec<u32> = ancestors
                    .iter()
                    .map(|&(_, owner_def, _, _)| owner_def)
                    .filter(|owner_def| !self.ext_templates.contains_key(owner_def))
                    .collect();
                if !missing.is_empty() {
                    self.wanted_templates.extend(missing);
                    continue;
                }

                // Walk backward from `ci_blk` (supporting both linear forced chains and
                // un-forced ClassInit / interface-lookup hammocks) to find the unique
                // dominating null-check block `head` testing `obj_root == 0` / `!= 0`.
                let Some(((head, cb_op, cmp_id, null_out, _nonnull_out), arm_chain)) = self
                    .find_guarded_iface_region(
                        ci_blk,
                        ci_op_id,
                        obj_root,
                        by_block,
                        &live_succs,
                        &live_preds,
                        &reached,
                        &bypassed_blocks,
                        forced,
                        branch_overrides,
                    )
                else {
                    continue;
                };

                let ci_succs = live_succs.get(&ci_blk).cloned().unwrap_or_default();
                let no_ignored = HashSet::default();
                let ci_ends_in_return = by_block
                    .get(&ci_blk)
                    .and_then(|ops| ops.last())
                    .is_some_and(|&last| {
                        self.op(last).code() == OpCode::Return && self.op(last).get_halt_type() == 0
                    });

                // Whether nothing but computing follows the call in its block.
                let tail_clean = bops
                    .iter()
                    .skip_while(|&&o| o != ci_op_id)
                    .skip(1)
                    .all(|&o| {
                        self.dropped.contains(&o)
                            || match self.op(o).code() {
                                OpCode::Callind | OpCode::Store | OpCode::Branchind => false,
                                OpCode::Call => self.is_pure_runtime_init_call(self.op(o)),
                                _ => true,
                            }
                    });
                // Match against loaded templates on each external ancestor (outermost first).
                let mut matched = false;
                // A method that returns a field when there is nothing to call: the
                // arm that reads it is all of the code after the inlined method,
                // whatever became of the other one.
                let mut fallback: Option<(ExtCall, Vec<OpId>)> = None;
                for (recv_place, owner_def, owner_ty, field_path) in ancestors.iter().rev() {
                    let Some(tmpls) = self.ext_templates.get(owner_def) else {
                        continue;
                    };
                    for tmpl in tmpls {
                        let ExtBody::GuardedIface {
                            field_path: t_fpath,
                            iface_def: t_iface,
                            slot: t_slot,
                            extra_field_paths,
                            extra_param_count,
                            null_store,
                            returns_bool_ne_zero,
                            null_ret_const,
                            null_ret_field_path,
                        } = &tmpl.body
                        else {
                            continue;
                        };
                        if t_fpath != field_path || *t_iface != iface_def || *t_slot != slot {
                            continue;
                        }
                        let want_extra = extra_field_paths.len() + *extra_param_count;
                        let ci_raw_count = if ci_op.num_input() >= 2 {
                            (ci_op.num_input() - 2) as usize
                        } else {
                            0
                        };
                        let count_ok = if ci_raw_count == want_extra + 1 {
                            let last = ci_op.get_in(ci_op.num_input() - 1);
                            let is_vslot_mi =
                                matches!(self.sem(last), Ok(Sem::VSlot { method: true, .. }));
                            let is_rgctx_mi = rgctx_vtable_ptr.is_some_and(|vp| {
                                let r = self.peel_copy_cast(last);
                                self.f.vn(r).get_def().is_some_and(|d| {
                                    let lop = self.op(d);
                                    if lop.code() != OpCode::Load {
                                        return false;
                                    }
                                    let p = self.peel_copy_cast(lop.get_in(1));
                                    self.f.vn(p).get_def().is_some_and(|pd| {
                                        let pop = self.op(pd);
                                        match pop.code() {
                                            OpCode::Ptradd => {
                                                self.same_vn(self.peel_copy_cast(pop.get_in(0)), vp)
                                                    && self
                                                        .constant(pop.get_in(1))
                                                        .zip(self.constant(pop.get_in(2)))
                                                        .is_some_and(|(c, s)| {
                                                            (c as i64).wrapping_mul(s as i64)
                                                                == self.layout.ptr_size
                                                        })
                                            }
                                            OpCode::IntAdd => {
                                                self.same_vn(self.peel_copy_cast(pop.get_in(0)), vp)
                                                    && self.constant(pop.get_in(1))
                                                        == Some(self.layout.ptr_size as u64)
                                            }
                                            _ => false,
                                        }
                                    })
                                })
                            });
                            is_vslot_mi || is_rgctx_mi
                        } else {
                            ci_raw_count == want_extra
                        };
                        if !count_ok {
                            continue;
                        }

                        // Match extra private fields loaded from the same `recv_place`.
                        let mut extra_drop: Vec<OpId> = Vec::new();
                        let mut lane_srcs: Vec<LaneSrc> = vec![obj_src];
                        let mut args_ok = true;
                        for (k, efpath) in extra_field_paths.iter().enumerate() {
                            let Some((ap, ad_src)) =
                                self.place_of_field_vn(ci_op.get_in(2 + k as i32), true)
                            else {
                                args_ok = false;
                                break;
                            };
                            let matches_field =
                                self.external_struct_ancestors(&ap)
                                    .iter()
                                    .any(|(p, od, _, fp)| {
                                        *od == *owner_def
                                            && fp == efpath
                                            && self.same_place(p, recv_place)
                                    });
                            if !matches_field {
                                args_ok = false;
                                break;
                            }
                            extra_drop.extend(ad_src.load());
                            lane_srcs.push(ad_src);
                        }
                        if !args_ok {
                            continue;
                        }
                        // The rewritten call reads `recv_place` at the anchor `cb_op`.
                        // Native code read the lanes earlier, so `recv_place` must
                        // hold the same bytes from every lane read to the anchor
                        // (e.g. not `awaiter = this.<>u__1; this.<>u__1 = default;`
                        // followed by a dispatch on the saved registers).
                        let mut lanes_ok = true;
                        for &src in &lane_srcs {
                            if !self.lane_unclobbered_to_anchor(
                                recv_place,
                                src,
                                head,
                                &arm_chain,
                                by_block,
                                &live_preds,
                            )? {
                                lanes_ok = false;
                                break;
                            }
                        }
                        if !lanes_ok {
                            continue;
                        }
                        let mut param_vns: Vec<VarnodeId> = Vec::with_capacity(*extra_param_count);
                        for k in 0..*extra_param_count {
                            param_vns.push(ci_op.get_in(2 + (extra_field_paths.len() + k) as i32));
                        }
                        let parent_ty =
                            matches!(owner_ty, Ty::GenericInst { .. }).then(|| owner_ty.clone());
                        let call_args: Vec<ExtArg> =
                            param_vns.iter().map(|&v| ExtArg::Vn(v)).collect();

                        // Classify by template return/null-branch kind.
                        let pm = match self.rt.metadata.method(tmpl.method) {
                            Some(pm) => pm,
                            None => continue,
                        };
                        let ret_is_void =
                            self.rt.registration.ty(pm.return_type) == Ty::Primitive(kind::VOID);

                        if ret_is_void && null_store.is_none() {
                            // Case 1: Void GuardedIface with no null-branch store
                            // (e.g. AsyncUniTaskMethodBuilder.SetResult, UniTask+Awaiter.GetResult).
                            if ci_op
                                .get_out()
                                .is_some_and(|o| !self.f.vn(o).descend().is_empty())
                            {
                                continue;
                            }
                            // The arm that calls and the one that does not both go on
                            // with the code after the inlined method, but they need not
                            // meet again: each may have a copy of its own.
                            let join = null_out;
                            let code = Code {
                                by_block,
                                succs: &live_succs,
                            };
                            if !self.null_arm_goes_on_alike(ci_op_id, join, &[], &code) {
                                continue;
                            }
                            // Guard against live non-ram `Multiequal` values at `join` depending on `arm_chain`.
                            let arm_set: HashSet<i32> = arm_chain.iter().copied().collect();
                            if self.arm_value_needed(join, &arm_set, None, by_block) {
                                continue;
                            }

                            self.dropped.insert(cmp_id);
                            self.dropped.insert(ci_op_id);
                            candidate_load_drops.extend(load_id_opt);
                            candidate_load_drops.extend(extra_drop);
                            forced.insert(head, join);
                            live_succs.insert(head, vec![join]);
                            bypassed_blocks.extend(arm_chain.iter().copied());
                            if let Some(seeds) = eh_seed_lps {
                                for &ab in &arm_chain {
                                    if let Some(&lp) = seeds.get(&ab) {
                                        transferred_eh_seeds.insert(head, lp);
                                    }
                                }
                            }
                            self.ext_calls.insert(
                                cb_op,
                                ExtCall {
                                    method: tmpl.method,
                                    parent_ty,
                                    receiver: Some(recv_place.clone()),
                                    args: call_args,
                                    returns: false,
                                    out_vn: None,
                                    store_to_local: false,
                                    noreturn_throw: false,
                                    branch_on_ret: None,
                                    results: Vec::new(),
                                },
                            );
                            matched = true;
                            break;
                        }
                        if fallback.is_none()
                            && !ret_is_void
                            && !*returns_bool_ne_zero
                            && null_store.is_none()
                            && let Some(ret_path) = null_ret_field_path
                        {
                            let class_args: &[Ty] = match owner_ty {
                                Ty::GenericInst { args, .. } => args.as_slice(),
                                _ => &[],
                            };
                            let ret_ty =
                                subst(&self.rt.registration.ty(pm.return_type), class_args, &[]);
                            let results = self.inlined_results(
                                (recv_place, *owner_def, ret_path),
                                &ret_ty,
                                (head, null_out),
                                &arm_chain,
                                by_block,
                                (&live_succs, &live_preds),
                                &reached,
                            )?;
                            let arm_set: HashSet<i32> = arm_chain.iter().copied().collect();
                            if let Some(results) = results
                                && !self.arm_value_needed(
                                    null_out,
                                    &arm_set,
                                    ci_op.get_out().map(|v| (v, &results[..])),
                                    by_block,
                                )
                            {
                                let mut loads: Vec<OpId> = load_id_opt.into_iter().collect();
                                loads.extend(extra_drop.iter().copied());
                                let call = ExtCall {
                                    method: tmpl.method,
                                    parent_ty: parent_ty.clone(),
                                    receiver: Some(recv_place.clone()),
                                    args: call_args.clone(),
                                    returns: true,
                                    out_vn: None,
                                    store_to_local: false,
                                    noreturn_throw: false,
                                    branch_on_ret: None,
                                    results,
                                };
                                fallback = Some((call, loads));
                            }
                        }
                        if !tail_clean {
                            continue;
                        }
                        if ret_is_void && let Some((store_path, p_idx)) = null_store {
                            // Case 2: Void GuardedIface with null-branch store
                            // (e.g. AsyncUniTaskMethodBuilder.SetException,
                            //       AsyncUniTaskMethodBuilder<T>.SetResult / SetException).
                            if ci_op
                                .get_out()
                                .is_some_and(|o| !self.f.vn(o).descend().is_empty())
                            {
                                continue;
                            }
                            if live_preds.get(&null_out).map(Vec::as_slice) != Some(&[head]) {
                                continue;
                            }
                            let Some(&expected_param) = param_vns.get(*p_idx) else {
                                continue;
                            };
                            // Follow single-pred chain from `null_out`, stopping before a merge with `ci_succs`.
                            let mut null_chain = vec![null_out];
                            let mut ncur = null_out;
                            let mut null_chain_ok = true;
                            for _ in 0..4 {
                                let ns = live_succs.get(&ncur).map(Vec::as_slice).unwrap_or(&[]);
                                if ns.is_empty() {
                                    break;
                                }
                                if ns.len() != 1 {
                                    null_chain_ok = false;
                                    break;
                                }
                                let nxt = ns[0];
                                if ci_succs == vec![nxt] {
                                    break;
                                }
                                if null_chain.contains(&nxt)
                                    || live_preds.get(&nxt).map(Vec::as_slice) != Some(&[ncur])
                                {
                                    null_chain_ok = false;
                                    break;
                                }
                                ncur = nxt;
                                null_chain.push(ncur);
                            }
                            if !null_chain_ok {
                                continue;
                            }
                            let mut null_stores: Vec<OpId> = Vec::new();
                            let mut null_wb_calls: Vec<OpId> = Vec::new();
                            let mut null_clean = true;
                            for &nb in &null_chain {
                                for &no in by_block.get(&nb).unwrap_or(&empty) {
                                    if self.dropped.contains(&no) {
                                        continue;
                                    }
                                    let nop = self.op(no);
                                    match nop.code() {
                                        OpCode::Store => null_stores.push(no),
                                        OpCode::Call => {
                                            let h = self.rt.helper(self.target(nop));
                                            if h == Some(Helper::WriteBarrier) {
                                                null_wb_calls.push(no);
                                            } else if !self.is_pure_runtime_init_call(nop) {
                                                null_clean = false;
                                                break;
                                            }
                                        }
                                        OpCode::Callind | OpCode::Branchind => {
                                            null_clean = false;
                                            break;
                                        }
                                        _ => {}
                                    }
                                }
                                if !null_clean {
                                    break;
                                }
                            }
                            if !null_clean || null_stores.len() != 1 {
                                continue;
                            }
                            let ns_op_id = null_stores[0];
                            let ns_op = self.op(ns_op_id);
                            let Ok(Some(ns_place)) = self.place_of(ns_op.get_in(1)) else {
                                continue;
                            };
                            let matches_store_place = self
                                .external_struct_ancestors(&ns_place)
                                .iter()
                                .any(|(p, od, _, fp)| {
                                    *od == *owner_def
                                        && fp == store_path
                                        && self.same_place(p, recv_place)
                                });
                            if !matches_store_place {
                                continue;
                            }
                            let stored = ns_op.get_in(2);
                            let mut call_args = call_args;
                            if !self.same_vn(
                                self.peel_copy_cast(stored),
                                self.peel_copy_cast(expected_param),
                            ) {
                                let gone =
                                    |b: i32| arm_chain.contains(&b) || null_chain.contains(&b);
                                if !self.same_when_stored(stored, expected_param, gone) {
                                    continue;
                                }
                                call_args[*p_idx] = ExtArg::Vn(stored);
                            }
                            let null_end = *null_chain.last().unwrap();
                            let null_end_succs =
                                live_succs.get(&null_end).cloned().unwrap_or_default();
                            let mut null_ignored: HashSet<OpId> = HashSet::default();
                            null_ignored.insert(ns_op_id);
                            null_ignored.extend(null_wb_calls.iter().copied());
                            let target_join =
                                if null_end_succs.len() == 1 && ci_succs == null_end_succs {
                                    Some((null_end_succs[0], true))
                                } else {
                                    let ci_ret_blk = if ci_succs.is_empty() && ci_ends_in_return {
                                        Some(ci_blk)
                                    } else if ci_succs.len() == 1
                                        && self.is_pure_return_except(
                                            ci_succs[0],
                                            &live_succs,
                                            by_block,
                                            &no_ignored,
                                        )
                                    {
                                        Some(ci_succs[0])
                                    } else {
                                        None
                                    };
                                    if self.is_pure_return_except(
                                        null_end,
                                        &live_succs,
                                        by_block,
                                        &null_ignored,
                                    ) && ci_ret_blk.is_some_and(|rb| {
                                        self.same_return_val(null_end, rb, by_block)
                                    }) {
                                        Some((null_end, false))
                                    } else {
                                        None
                                    }
                                };
                            let Some((join, bypass_null_chain)) = target_join else {
                                continue;
                            };

                            self.dropped.insert(cmp_id);
                            self.dropped.insert(ci_op_id);
                            self.dropped.insert(ns_op_id);
                            for wb in null_wb_calls {
                                self.dropped.insert(wb);
                            }
                            candidate_load_drops.extend(load_id_opt);
                            candidate_load_drops.extend(extra_drop);
                            forced.insert(head, join);
                            live_succs.insert(head, vec![join]);
                            bypassed_blocks.extend(arm_chain.iter().copied());
                            if bypass_null_chain {
                                bypassed_blocks.extend(null_chain.iter().copied());
                            }
                            if let Some(seeds) = eh_seed_lps {
                                for &ab in arm_chain.iter().chain(null_chain.iter()) {
                                    if let Some(&lp) = seeds.get(&ab) {
                                        transferred_eh_seeds.insert(head, lp);
                                    }
                                }
                            }
                            self.ext_calls.insert(
                                cb_op,
                                ExtCall {
                                    method: tmpl.method,
                                    parent_ty,
                                    receiver: Some(recv_place.clone()),
                                    args: call_args,
                                    returns: false,
                                    out_vn: None,
                                    store_to_local: false,
                                    noreturn_throw: false,
                                    branch_on_ret: None,
                                    results: Vec::new(),
                                },
                            );
                            matched = true;
                            break;
                        } else if !ret_is_void
                            && let Some(nc) = *null_ret_const
                            && (*returns_bool_ne_zero || {
                                let rty = self.rt.registration.ty(pm.return_type);
                                matches!(
                                    rty,
                                    Ty::Primitive(
                                        kind::BOOLEAN
                                            | kind::I1
                                            | kind::U1
                                            | kind::I2
                                            | kind::U2
                                            | kind::I4
                                            | kind::U4
                                    )
                                ) || self
                                    .rt
                                    .layouts
                                    .def_of(&rty)
                                    .and_then(|d| self.rt.metadata.type_def(d))
                                    .is_some_and(|d| d.is_enum())
                            })
                        {
                            // Case 3: bool- or enum/int-returning GuardedIface with constant
                            // null-branch return (e.g. `UniTask+Awaiter.get_IsCompleted()`,
                            // `UniTask.get_Status()`, `UniTask<T>.get_Status()`).
                            let Some(ci_out) = ci_op.get_out() else {
                                continue;
                            };
                            // When `Callind` sits inside a `try` region, Ghidra ends `ci_blk` with
                            // a forced synthetic EH `Cbranch` into a single-pred pure successor
                            // `post_ci_blk` holding the `ci_out == 0` / `!= 0` check.
                            let (post_ci_blk, post_ci_succs, extra_bypass_blk) =
                                if ci_succs.len() == 1
                                    && forced.contains_key(&ci_blk)
                                    && live_preds.get(&ci_succs[0]).map(Vec::as_slice)
                                        == Some(&[ci_blk])
                                    && by_block.get(&ci_succs[0]).unwrap_or(&empty).iter().all(
                                        |&po| {
                                            self.dropped.contains(&po)
                                                || match self.op(po).code() {
                                                    OpCode::Callind
                                                    | OpCode::Store
                                                    | OpCode::Branchind => false,
                                                    OpCode::Call => {
                                                        self.is_pure_runtime_init_call(self.op(po))
                                                    }
                                                    _ => true,
                                                }
                                        },
                                    )
                                {
                                    let pb = ci_succs[0];
                                    (
                                        pb,
                                        live_succs.get(&pb).cloned().unwrap_or_default(),
                                        Some(pb),
                                    )
                                } else {
                                    (ci_blk, ci_succs.clone(), None)
                                };
                            // Subcase 3a: Control-flow-folded `if (!awaiter.IsCompleted)` /
                            // `if (task.Status == 0)`.
                            if post_ci_succs.len() == 2
                                && !forced.contains_key(&post_ci_blk)
                                && let Some(&ci_cb) =
                                    by_block.get(&post_ci_blk).and_then(|ops| ops.last())
                                && self.op(ci_cb).code() == OpCode::Cbranch
                            {
                                let ccond = self.peel_copy_cast(self.op(ci_cb).get_in(1));
                                if let Some(ci_cmp_id) = self.f.vn(ccond).get_def() {
                                    let ccop = self.op(ci_cmp_id);
                                    let is_eq = match ccop.code() {
                                        OpCode::IntEqual => Some(true),
                                        OpCode::IntNotequal => Some(false),
                                        _ => None,
                                    };
                                    if let Some(is_eq) = is_eq {
                                        let l = self.low_part_of(ccop.get_in(0));
                                        let r = self.low_part_of(ccop.get_in(1));
                                        let tests_ci = (self.same_vn(l, ci_out)
                                            && self.constant(r) == Some(0))
                                            || (self.same_vn(r, ci_out)
                                                && self.constant(l) == Some(0));
                                        let ci_out_sole_use =
                                            self.only_read_by(ci_out, ci_cmp_id, 4);
                                        if tests_ci && ci_out_sole_use {
                                            let taken_is_zero =
                                                is_eq ^ self.op(ci_cb).is_boolean_flip();
                                            let (ci_zero_dst, ci_nonzero_dst) = if taken_is_zero {
                                                (post_ci_succs[1], post_ci_succs[0])
                                            } else {
                                                (post_ci_succs[0], post_ci_succs[1])
                                            };
                                            let expected_null_dst =
                                                if nc != 0 { ci_nonzero_dst } else { ci_zero_dst };
                                            let mut arm: HashSet<i32> =
                                                arm_chain.iter().copied().collect();
                                            arm.insert(post_ci_blk);
                                            let hop = self.op(cb_op);
                                            let tested = self
                                                .null_test(hop.get_in(1), hop.is_boolean_flip());
                                            if null_out == expected_null_dst
                                                || tested.is_some_and(|(object, _)| {
                                                    self.tests_null_again(
                                                        expected_null_dst,
                                                        (head, post_ci_blk, null_out),
                                                        object,
                                                        &arm,
                                                        by_block,
                                                        by_index,
                                                    )
                                                })
                                            {
                                                let (true_dst, false_dst) =
                                                    (ci_nonzero_dst, ci_zero_dst);
                                                self.dropped.insert(cmp_id);
                                                self.dropped.insert(ci_op_id);
                                                self.dropped.insert(ci_cmp_id);
                                                candidate_load_drops.extend(load_id_opt);
                                                candidate_load_drops.extend(extra_drop);
                                                branch_overrides
                                                    .insert(head, vec![false_dst, true_dst]);
                                                live_succs.insert(head, vec![false_dst, true_dst]);
                                                bypassed_blocks.extend(arm_chain.iter().copied());
                                                if let Some(pb) = extra_bypass_blk {
                                                    bypassed_blocks.insert(pb);
                                                }
                                                if let Some(seeds) = eh_seed_lps {
                                                    for &ab in &arm_chain {
                                                        if let Some(&lp) = seeds.get(&ab) {
                                                            transferred_eh_seeds.insert(head, lp);
                                                        }
                                                    }
                                                }
                                                self.ext_calls.insert(
                                                    cb_op,
                                                    ExtCall {
                                                        method: tmpl.method,
                                                        parent_ty,
                                                        receiver: Some(recv_place.clone()),
                                                        args: call_args,
                                                        returns: true,
                                                        out_vn: None,
                                                        store_to_local: false,
                                                        noreturn_throw: false,
                                                        branch_on_ret: Some((true_dst, false_dst)),
                                                        results: Vec::new(),
                                                    },
                                                );
                                                matched = true;
                                                break;
                                            }
                                        }
                                    }
                                }
                            }
                            // Subcase 3b: Value-producing `Multiequal` merge at `join`.
                            if post_ci_succs.len() == 1 {
                                let join = post_ci_succs[0];
                                let (arm_val, ne_drop): (VarnodeId, Option<OpId>) =
                                    if *returns_bool_ne_zero {
                                        // Find `ne_op = IntNotequal(ci_out, 0)` in `post_ci_blk` (or `ci_blk`).
                                        let ne_op = by_block
                                            .get(&post_ci_blk)
                                            .unwrap_or(&empty)
                                            .iter()
                                            .chain(by_block.get(&ci_blk).unwrap_or(&empty).iter())
                                            .copied()
                                            .find(|&o| {
                                                let op = self.op(o);
                                                op.code() == OpCode::IntNotequal
                                                    && ((self.same_vn(
                                                        self.peel_copy_cast(op.get_in(0)),
                                                        ci_out,
                                                    ) && self.constant(op.get_in(1))
                                                        == Some(0))
                                                        || (self.same_vn(
                                                            self.peel_copy_cast(op.get_in(1)),
                                                            ci_out,
                                                        ) && self.constant(op.get_in(0))
                                                            == Some(0)))
                                            });
                                        let Some(ne_op_id) = ne_op else {
                                            continue;
                                        };
                                        let Some(ne_out) = self.op(ne_op_id).get_out() else {
                                            continue;
                                        };
                                        (ne_out, Some(ne_op_id))
                                    } else {
                                        (ci_out, None)
                                    };
                                let null_pure_to_join = null_out == join
                                    || (live_preds.get(&null_out).map(Vec::as_slice)
                                        == Some(&[head])
                                        && live_succs.get(&null_out).map(Vec::as_slice)
                                            == Some(&[join])
                                        && by_block.get(&null_out).unwrap_or(&empty).iter().all(
                                            |&no| {
                                                self.dropped.contains(&no)
                                                    || !matches!(
                                                        self.op(no).code(),
                                                        OpCode::Call
                                                            | OpCode::Callind
                                                            | OpCode::Store
                                                            | OpCode::Branchind
                                                    )
                                            },
                                        ));
                                if !null_pure_to_join {
                                    continue;
                                }
                                let phi_match = by_block
                                    .get(&join)
                                    .unwrap_or(&empty)
                                    .iter()
                                    .copied()
                                    .find(|&jo| {
                                        let jop = self.op(jo);
                                        if jop.code() != OpCode::Multiequal || jop.num_input() != 2
                                        {
                                            return false;
                                        }
                                        let a = self.peel_copy_cast(jop.get_in(0));
                                        let b = self.peel_copy_cast(jop.get_in(1));
                                        (self.same_vn(a, arm_val) && self.constant(b) == Some(nc))
                                            || (self.same_vn(b, arm_val)
                                                && self.constant(a) == Some(nc))
                                    });
                                let Some(phi_op_id) = phi_match else {
                                    continue;
                                };
                                let Some(phi_out) = self.op(phi_op_id).get_out() else {
                                    continue;
                                };
                                if !self
                                    .f
                                    .vn(arm_val)
                                    .descend()
                                    .iter()
                                    .all(|&u| u == phi_op_id || self.dropped.contains(&u))
                                {
                                    continue;
                                }
                                self.dropped.insert(cmp_id);
                                self.dropped.insert(ci_op_id);
                                if let Some(nid) = ne_drop {
                                    self.dropped.insert(nid);
                                }
                                self.dropped.insert(phi_op_id);
                                candidate_load_drops.extend(load_id_opt);
                                candidate_load_drops.extend(extra_drop);
                                forced.insert(head, join);
                                live_succs.insert(head, vec![join]);
                                bypassed_blocks.extend(arm_chain.iter().copied());
                                if let Some(pb) = extra_bypass_blk {
                                    bypassed_blocks.insert(pb);
                                }
                                if null_out != join {
                                    bypassed_blocks.insert(null_out);
                                }
                                if let Some(seeds) = eh_seed_lps {
                                    for &ab in &arm_chain {
                                        if let Some(&lp) = seeds.get(&ab) {
                                            transferred_eh_seeds.insert(head, lp);
                                        }
                                    }
                                }
                                self.ext_calls.insert(
                                    cb_op,
                                    ExtCall {
                                        method: tmpl.method,
                                        parent_ty,
                                        receiver: Some(recv_place.clone()),
                                        args: call_args,
                                        returns: true,
                                        out_vn: Some(phi_out),
                                        store_to_local: true,
                                        noreturn_throw: false,
                                        branch_on_ret: None,
                                        results: Vec::new(),
                                    },
                                );
                                matched = true;
                                break;
                            }
                        } else if !ret_is_void
                            && !*returns_bool_ne_zero
                            && let Some(ret_path) = null_ret_field_path
                        {
                            // Case 4: Value-returning GuardedIface with null-branch field read
                            // (e.g. `UniTask<T>+Awaiter.GetResult()` returning `task.result`).
                            let Some(ci_out) = ci_op.get_out() else {
                                continue;
                            };
                            let class_args: &[Ty] = match owner_ty {
                                Ty::GenericInst { args, .. } => args.as_slice(),
                                _ => &[],
                            };
                            let concrete_ret_ty =
                                subst(&self.rt.registration.ty(pm.return_type), class_args, &[]);
                            let concrete_ret_is_bool =
                                concrete_ret_ty == Ty::Primitive(kind::BOOLEAN);
                            // When `Callind` sits inside a `try` region, Ghidra ends `ci_blk` with
                            // a forced synthetic EH `Cbranch` into a single-pred pure successor
                            // `post_ci_blk` holding the follow-up test/branch.
                            let (post_ci_blk, post_ci_succs, extra_bypass_blk) =
                                if ci_succs.len() == 1
                                    && forced.contains_key(&ci_blk)
                                    && live_preds.get(&ci_succs[0]).map(Vec::as_slice)
                                        == Some(&[ci_blk])
                                    && by_block.get(&ci_succs[0]).unwrap_or(&empty).iter().all(
                                        |&po| {
                                            self.dropped.contains(&po)
                                                || match self.op(po).code() {
                                                    OpCode::Callind
                                                    | OpCode::Store
                                                    | OpCode::Branchind => false,
                                                    OpCode::Call => {
                                                        self.is_pure_runtime_init_call(self.op(po))
                                                    }
                                                    _ => true,
                                                }
                                        },
                                    )
                                {
                                    let pb = ci_succs[0];
                                    (
                                        pb,
                                        live_succs.get(&pb).cloned().unwrap_or_default(),
                                        Some(pb),
                                    )
                                } else {
                                    (ci_blk, ci_succs.clone(), None)
                                };
                            let null_ops = by_block.get(&null_out).unwrap_or(&empty);
                            let null_clean = null_ops.iter().all(|&no| {
                                self.dropped.contains(&no)
                                    || match self.op(no).code() {
                                        OpCode::Callind | OpCode::Store | OpCode::Branchind => {
                                            false
                                        }
                                        OpCode::Call => self.is_pure_runtime_init_call(self.op(no)),
                                        _ => true,
                                    }
                            });
                            let extract_zero_cbranch = |t: &Self,
                                                        blk: i32,
                                                        succs: &[i32]|
                             -> Option<(
                                VarnodeId,
                                i32,
                                i32,
                                Vec<OpId>,
                            )> {
                                if succs.len() != 2 || forced.contains_key(&blk) {
                                    return None;
                                }
                                let cb = *by_block.get(&blk)?.last()?;
                                if t.op(cb).code() != OpCode::Cbranch {
                                    return None;
                                }
                                let cond = t.peel_copy_cast(t.op(cb).get_in(1));
                                let cmp_id = t.f.vn(cond).get_def()?;
                                let cop = t.op(cmp_id);
                                let is_eq = match cop.code() {
                                    OpCode::IntEqual => true,
                                    OpCode::IntNotequal => false,
                                    _ => return None,
                                };
                                let l = t.peel_copy_cast(cop.get_in(0));
                                let r = t.peel_copy_cast(cop.get_in(1));
                                let mut tested = if t.constant(r) == Some(0) {
                                    l
                                } else if t.constant(l) == Some(0) {
                                    r
                                } else {
                                    return None;
                                };
                                let mut drop_ops = vec![cmp_id];
                                if concrete_ret_is_bool
                                    && let Some(ad) = t.f.vn(tested).get_def()
                                    && t.op(ad).code() == OpCode::IntAnd
                                {
                                    let al = t.peel_copy_cast(t.op(ad).get_in(0));
                                    let ar = t.peel_copy_cast(t.op(ad).get_in(1));
                                    if t.constant(ar) == Some(1) {
                                        drop_ops.push(ad);
                                        tested = al;
                                    } else if t.constant(al) == Some(1) {
                                        drop_ops.push(ad);
                                        tested = ar;
                                    }
                                }
                                let taken_is_zero = is_eq ^ t.op(cb).is_boolean_flip();
                                let (zero_dst, nonzero_dst) = if taken_is_zero {
                                    (succs[1], succs[0])
                                } else {
                                    (succs[0], succs[1])
                                };
                                Some((tested, zero_dst, nonzero_dst, drop_ops))
                            };
                            // Subcase 4a: Control-flow-folded `if (await task)` /
                            // `if (await task != null)` where both `post_ci_blk` and `null_out`
                            // branch on `result == 0` / `!= 0` to the same targets.
                            let branch_ret_ok = concrete_ret_is_bool
                                || is_ref(&concrete_ret_ty)
                                || matches!(
                                    concrete_ret_ty,
                                    Ty::Primitive(
                                        kind::I1
                                            | kind::U1
                                            | kind::I2
                                            | kind::U2
                                            | kind::I4
                                            | kind::U4
                                    )
                                )
                                || self
                                    .rt
                                    .layouts
                                    .def_of(&concrete_ret_ty)
                                    .and_then(|d| self.rt.metadata.type_def(d))
                                    .is_some_and(|d| d.is_enum());
                            let null_succs = live_succs.get(&null_out).cloned().unwrap_or_default();
                            if branch_ret_ok
                                && live_preds.get(&null_out).map(Vec::as_slice) == Some(&[head])
                                && null_clean
                                && let Some((ci_tested, ci_zero_dst, ci_nonzero_dst, ci_drops)) =
                                    extract_zero_cbranch(self, post_ci_blk, &post_ci_succs)
                                && self.same_vn(ci_tested, ci_out)
                                && self.f.vn(ci_out).descend().iter().all(|&u| {
                                    ci_drops.contains(&u)
                                        || self.dropped.contains(&u)
                                        || matches!(self.op(u).code(), OpCode::Copy | OpCode::Cast)
                                            && self.op(u).get_out().is_some_and(|co| {
                                                self.f.vn(co).descend().iter().all(|&cu| {
                                                    ci_drops.contains(&cu)
                                                        || self.dropped.contains(&cu)
                                                })
                                            })
                                })
                                && let Some((
                                    null_tested,
                                    null_zero_dst,
                                    null_nonzero_dst,
                                    null_drops,
                                )) = extract_zero_cbranch(self, null_out, &null_succs)
                                && null_zero_dst == ci_zero_dst
                                && null_nonzero_dst == ci_nonzero_dst
                                && let Some((np, nsrc)) = self.place_of_field_vn(null_tested, true)
                                && self.external_struct_ancestors(&np).iter().any(
                                    |(p, od, _, fp)| {
                                        *od == *owner_def
                                            && fp == ret_path
                                            && self.same_place(p, recv_place)
                                    },
                                )
                                && self.lane_unclobbered_to_anchor(
                                    recv_place,
                                    nsrc,
                                    head,
                                    &[null_out],
                                    by_block,
                                    &live_preds,
                                )?
                            {
                                let (true_dst, false_dst) = (ci_nonzero_dst, ci_zero_dst);
                                self.dropped.insert(cmp_id);
                                self.dropped.insert(ci_op_id);
                                for d in ci_drops {
                                    self.dropped.insert(d);
                                }
                                for d in null_drops {
                                    self.dropped.insert(d);
                                }
                                candidate_load_drops.extend(load_id_opt);
                                candidate_load_drops.extend(extra_drop);
                                candidate_load_drops.extend(nsrc.load());
                                branch_overrides.insert(head, vec![false_dst, true_dst]);
                                live_succs.insert(head, vec![false_dst, true_dst]);
                                bypassed_blocks.extend(arm_chain.iter().copied());
                                if let Some(pb) = extra_bypass_blk {
                                    bypassed_blocks.insert(pb);
                                }
                                bypassed_blocks.insert(null_out);
                                if let Some(seeds) = eh_seed_lps {
                                    for &ab in &arm_chain {
                                        if let Some(&lp) = seeds.get(&ab) {
                                            transferred_eh_seeds.insert(head, lp);
                                        }
                                    }
                                }
                                self.ext_calls.insert(
                                    cb_op,
                                    ExtCall {
                                        method: tmpl.method,
                                        parent_ty,
                                        receiver: Some(recv_place.clone()),
                                        args: call_args,
                                        returns: true,
                                        out_vn: None,
                                        store_to_local: false,
                                        noreturn_throw: false,
                                        branch_on_ret: Some((true_dst, false_dst)),
                                        results: Vec::new(),
                                    },
                                );
                                matched = true;
                                break;
                            }
                            // Subcase 4b: Value-producing `Multiequal` merge at `join`.
                            if post_ci_succs.len() != 1 {
                                continue;
                            }
                            let join = post_ci_succs[0];
                            let null_is_join = null_out == join;
                            if !null_is_join
                                && (live_preds.get(&null_out).map(Vec::as_slice) != Some(&[head])
                                    || live_succs.get(&null_out).map(Vec::as_slice)
                                        != Some(&[join])
                                    || !null_clean)
                            {
                                continue;
                            }
                            let null_after: &[i32] = if null_is_join { &[] } else { &[null_out] };
                            let mut found_phi: Option<(OpId, VarnodeId, LaneSrc, Vec<OpId>)> = None;
                            for &jo in by_block.get(&join).unwrap_or(&empty) {
                                let jop = self.op(jo);
                                if jop.code() != OpCode::Multiequal || jop.num_input() != 2 {
                                    continue;
                                }
                                let Some(jout) = jop.get_out() else {
                                    continue;
                                };
                                if self.space(jout) == "ram" {
                                    continue;
                                }
                                let a = self.peel_copy_cast(jop.get_in(0));
                                let b = self.peel_copy_cast(jop.get_in(1));
                                let (_ci_arm, null_arm) = if self.same_vn(a, ci_out) {
                                    (a, b)
                                } else if self.same_vn(b, ci_out) {
                                    (b, a)
                                } else {
                                    continue;
                                };
                                // Unwrap optional bool normalization on `null_arm`
                                // (e.g. `cset w20, ne` -> `IntNotequal(result, 0)`).
                                let mut raw_null = null_arm;
                                let mut norm_drops: Vec<OpId> = Vec::new();
                                if concrete_ret_is_bool
                                    && let Some(nd) = self.f.vn(raw_null).get_def()
                                {
                                    let nop = self.op(nd);
                                    if nop.code() == OpCode::IntNotequal {
                                        let nl = self.peel_copy_cast(nop.get_in(0));
                                        let nr = self.peel_copy_cast(nop.get_in(1));
                                        if self.constant(nr) == Some(0) {
                                            norm_drops.push(nd);
                                            raw_null = nl;
                                        } else if self.constant(nl) == Some(0) {
                                            norm_drops.push(nd);
                                            raw_null = nr;
                                        }
                                    } else if nop.code() == OpCode::IntAnd {
                                        let nl = self.peel_copy_cast(nop.get_in(0));
                                        let nr = self.peel_copy_cast(nop.get_in(1));
                                        if self.constant(nr) == Some(1) {
                                            norm_drops.push(nd);
                                            raw_null = nl;
                                        } else if self.constant(nl) == Some(1) {
                                            norm_drops.push(nd);
                                            raw_null = nr;
                                        }
                                    }
                                }
                                let Some((np, nsrc)) = self.place_of_field_vn(raw_null, true)
                                else {
                                    continue;
                                };
                                let matches_ret = self.external_struct_ancestors(&np).iter().any(
                                    |(p, od, _, fp)| {
                                        *od == *owner_def
                                            && fp == ret_path
                                            && self.same_place(p, recv_place)
                                    },
                                );
                                if !matches_ret {
                                    continue;
                                }
                                if !self.lane_unclobbered_to_anchor(
                                    recv_place,
                                    nsrc,
                                    head,
                                    null_after,
                                    by_block,
                                    &live_preds,
                                )? {
                                    continue;
                                }
                                let ci_sole = self.sole_consumer_through_copies(ci_out, jo, 0);
                                let null_sole = match nsrc {
                                    LaneSrc::Load(ld) => {
                                        let ld_out = self.op(ld).get_out();
                                        ld_out.is_some_and(|lo| {
                                            self.f.vn(lo).descend().iter().all(|&u| {
                                                u == jo
                                                    || norm_drops.contains(&u)
                                                    || self.dropped.contains(&u)
                                            })
                                        }) && self.sole_consumer_through_copies(null_arm, jo, 0)
                                    }
                                    LaneSrc::Stack(_) => {
                                        norm_drops.is_empty()
                                            || self.sole_consumer_through_copies(null_arm, jo, 0)
                                    }
                                };
                                if !ci_sole || !null_sole {
                                    continue;
                                }
                                found_phi = Some((jo, jout, nsrc, norm_drops));
                                break;
                            }
                            let Some((phi_op_id, phi_out, nsrc, norm_drops)) = found_phi else {
                                continue;
                            };

                            self.dropped.insert(cmp_id);
                            self.dropped.insert(ci_op_id);
                            for d in norm_drops {
                                self.dropped.insert(d);
                            }
                            self.dropped.insert(phi_op_id);
                            candidate_load_drops.extend(load_id_opt);
                            candidate_load_drops.extend(extra_drop);
                            candidate_load_drops.extend(nsrc.load());
                            forced.insert(head, join);
                            live_succs.insert(head, vec![join]);
                            bypassed_blocks.extend(arm_chain.iter().copied());
                            if let Some(pb) = extra_bypass_blk {
                                bypassed_blocks.insert(pb);
                            }
                            if !null_is_join {
                                bypassed_blocks.insert(null_out);
                            }
                            if let Some(seeds) = eh_seed_lps {
                                for &ab in &arm_chain {
                                    if let Some(&lp) = seeds.get(&ab) {
                                        transferred_eh_seeds.insert(head, lp);
                                    }
                                }
                            }
                            self.ext_calls.insert(
                                cb_op,
                                ExtCall {
                                    method: tmpl.method,
                                    parent_ty,
                                    receiver: Some(recv_place.clone()),
                                    args: call_args,
                                    returns: true,
                                    out_vn: Some(phi_out),
                                    store_to_local: true,
                                    noreturn_throw: false,
                                    branch_on_ret: None,
                                    results: Vec::new(),
                                },
                            );
                            matched = true;
                            break;
                        }
                    }
                    if matched {
                        break;
                    }
                }
                let code = Code {
                    by_block,
                    succs: &live_succs,
                };
                if let Some((call, loads)) = fallback.filter(|_| !matched)
                    && self.null_arm_goes_on_alike(ci_op_id, null_out, &[], &code)
                {
                    self.dropped.insert(cmp_id);
                    self.dropped.insert(ci_op_id);
                    let reads = self.made_by_reads(&call.results);
                    self.dropped.extend(reads);
                    candidate_load_drops.extend(loads);
                    forced.insert(head, null_out);
                    live_succs.insert(head, vec![null_out]);
                    bypassed_blocks.extend(arm_chain.iter().copied());
                    if let Some(seeds) = eh_seed_lps {
                        for &ab in &arm_chain {
                            if let Some(&lp) = seeds.get(&ab) {
                                transferred_eh_seeds.insert(head, lp);
                            }
                        }
                    }
                    self.ext_calls.insert(cb_op, call);
                }
            }
        }

        // Pass 3b: the same from the null test, where several share one
        // dispatch, or where the ones before settled which way control goes.
        let mut again = true;
        while std::mem::take(&mut again) {
            let mut left: HashSet<i32> = HashSet::default();
            let mut work: Vec<i32> = (blocks.first().map(|&b| self.block_index(b)).into_iter())
                .chain(
                    eh_seed_lps
                        .into_iter()
                        .flat_map(|lps| lps.values().copied()),
                )
                .collect();
            while let Some(b) = work.pop() {
                if left.insert(b) {
                    work.extend(live_succs.get(&b).into_iter().flatten());
                }
            }
            // Blocks no way leads to any more.
            bypassed_blocks.extend(reached.difference(&left));
            reached = left;
            live_preds.clear();
            for &src in &reached {
                for &dst in live_succs.get(&src).into_iter().flatten() {
                    live_preds.entry(dst).or_default().push(src);
                }
            }
            for &b in blocks {
                let head = self.block_index(b);
                if !reached.contains(&head)
                    || forced.contains_key(&head)
                    || branch_overrides.contains_key(&head)
                {
                    continue;
                }
                let flow = LiveFlow {
                    by_block,
                    succs: &live_succs,
                    preds: &live_preds,
                    reached: &reached,
                };
                let Some(found) = self.shared_dispatch(head, &flow)? else {
                    continue;
                };
                self.dropped.extend(found.dropped);
                candidate_load_drops.extend(found.loads);
                forced.insert(head, found.to);
                live_succs.insert(head, vec![found.to]);
                for lp in (found.region.iter())
                    .filter_map(|b| eh_seed_lps.and_then(|lps| lps.get(b)))
                    .copied()
                {
                    transferred_eh_seeds.insert(head, lp);
                }
                self.ext_calls.insert(found.branch, found.call);
                again = true;
                break;
            }
        }

        // Drop matched private-field loads whose outputs have no remaining live
        // consumers outside bypassed blocks and dropped ops.
        for ld_id in candidate_load_drops {
            if let Some(out) = self.op(ld_id).get_out() {
                let all_dead = self.f.vn(out).descend().iter().all(|&u| {
                    self.dropped.contains(&u)
                        || self
                            .op(u)
                            .get_parent()
                            .is_some_and(|p| bypassed_blocks.contains(&self.block_index(p)))
                });
                if all_dead {
                    self.dropped.insert(ld_id);
                }
            }
        }

        if !self.ext_calls.is_empty() {
            self.find_merged_results();
            self.find_dead_ways(blocks, by_block, (&flow_before, &live_succs), &{
                let mut entered: Vec<i32> =
                    eh_seed_lps.map_or(Vec::new(), |lps| lps.values().copied().collect());
                entered.extend(blocks.first().map(|&b| self.block_index(b)));
                entered
            });
        }

        // Copies of a struct's private bytes made for a lookup that is gone.
        if !self.ext_calls.is_empty() {
            for &b in blocks {
                let at = self.block_index(b);
                if !reached.contains(&at) || bypassed_blocks.contains(&at) {
                    continue;
                }
                for &o in by_block.get(&at).unwrap_or(&empty) {
                    let op = self.op(o);
                    if matches!(op.code(), OpCode::Copy | OpCode::Cast)
                        && !self.dropped.contains(&o)
                        && let Some(out) = op.get_out()
                        && self.space(out) != "stack"
                        && self.struct_slot_for_vn(op.get_in(0)).is_some()
                        && self.only_read_by_gone(out, |u| {
                            let at = self.op(u).get_parent();
                            at.is_some_and(|p| bypassed_blocks.contains(&self.block_index(p)))
                        })
                    {
                        self.dropped.insert(o);
                    }
                }
            }
        }

        // ------------------------------------------------------------------
        // Pass 4: Dead stack writes to private/readonly external struct fields
        // (e.g. Clang zeroing a dead sret `UniTask<T>` temp before `GetAwaiter`,
        // or reusing a dead `List<T>.Enumerator` sret slot for an EH guard).
        // Dropping provably-dead writes before `find_struct_writes` lets
        // whole-struct copy coalescing succeed cleanly.
        // ------------------------------------------------------------------
        for &b in blocks {
            let bidx = self.block_index(b);
            if !reached.contains(&bidx) || bypassed_blocks.contains(&bidx) {
                continue;
            }
            let bops = by_block.get(&bidx).unwrap_or(&empty);
            for &o in bops {
                if self.dropped.contains(&o)
                    || self.ext_calls.contains_key(&o)
                    || self.synthetic_calls.contains_key(&o)
                {
                    continue;
                }
                let op = self.op(o);
                if op.code() == OpCode::Piece
                    && let Some(out) = op.get_out()
                    && self.space(out) == "unique"
                {
                    let is_stack_indirect_half = |v: VarnodeId| -> Option<OpId> {
                        let r = self.peel_copy_cast(v);
                        if self.space(r) == "stack"
                            && self
                                .f
                                .vn(r)
                                .get_def()
                                .is_some_and(|d| self.op(d).code() == OpCode::Indirect)
                        {
                            // Return the Copy op feeding `Piece` if any (so we can drop it too).
                            let copy_id = self.f.vn(v).get_def().filter(|&d| {
                                matches!(self.op(d).code(), OpCode::Copy | OpCode::Cast)
                            });
                            return Some(copy_id.unwrap_or(o));
                        }
                        None
                    };
                    if let (Some(c0), Some(c1)) = (
                        is_stack_indirect_half(op.get_in(0)),
                        is_stack_indirect_half(op.get_in(1)),
                    ) && self.is_dead_stack_piece(out)
                    {
                        self.dropped.insert(o);
                        for cid in [c0, c1] {
                            if cid != o
                                && let Some(cout) = self.op(cid).get_out()
                                && self
                                    .f
                                    .vn(cout)
                                    .descend()
                                    .iter()
                                    .all(|&u| u == o || self.dropped.contains(&u))
                            {
                                self.dropped.insert(cid);
                            }
                        }
                    }
                    continue;
                }
                if op.code() != OpCode::Copy || self.constant(op.get_in(0)) != Some(0) {
                    continue;
                }
                let Some(out) = op.get_out() else {
                    continue;
                };
                if self.space(out) != "stack" {
                    continue;
                }
                let off = self.f.vn(out).get_offset();
                let Some((rs, re)) = (match self.place_at(Addr {
                    base: Base::Stack(off),
                    offset: 0,
                    index: None,
                }) {
                    Ok(Some(place)) => {
                        let is_ext_nonwritable_field = match &place {
                            Place::Inner { owner, field, .. } => {
                                let (img, _) = self.e.layout.types[*owner as usize];
                                if img == self.e.image {
                                    false
                                } else {
                                    let idx = self
                                        .rt
                                        .metadata
                                        .type_def(*owner)
                                        .map_or(0, |d| d.field_start)
                                        + *field;
                                    let attrs = self.rt.metadata.field(idx).map_or(0, |f| {
                                        self.rt.registration.type_use(f.type_index).attrs
                                    });
                                    let is_readonly = (attrs & 0x20) != 0;
                                    !self.field_visible(*owner, *field) || is_readonly
                                }
                            }
                            Place::Slot { ty, .. } => {
                                self.is_struct(ty)
                                    && i64::from(self.f.vn(out).get_size()) < self.size_of(ty)
                                    && !self.fields_settable(ty)
                            }
                            _ => false,
                        };
                        if !is_ext_nonwritable_field {
                            continue;
                        }
                        let mut root = &place;
                        while let Place::Inner { outer, .. } = root {
                            root = outer;
                        }
                        self.place_stack_range(root)
                    }
                    _ => continue,
                }) else {
                    continue;
                };
                // Only drop *partial* dead zero-fills of multi-field external structs;
                // whole-struct `default(T)` writes (e.g. single-field `TaskAwaiter`)
                // are handled cleanly via `initobj` and must not be elided.
                if i64::from(self.f.vn(out).get_size()) >= re - rs {
                    continue;
                }
                if !self.is_dead_stack_write(out, by_block, &reached, &bypassed_blocks) {
                    continue;
                }
                // Do not break a live whole-struct `default(T)` zero-fill: if
                // another zero-fill to the same struct slot in this block is live,
                // keep this half too so `find_struct_writes` can coalesce them.
                let mut sibling_alive = false;
                for &so in bops {
                    if so == o || self.dropped.contains(&so) {
                        continue;
                    }
                    let sop = self.op(so);
                    if sop.code() != OpCode::Copy || self.constant(sop.get_in(0)) != Some(0) {
                        continue;
                    }
                    let Some(sout) = sop.get_out() else {
                        continue;
                    };
                    if self.space(sout) != "stack" {
                        continue;
                    }
                    let ss = self.f.vn(sout).get_offset() as i64;
                    let se = ss.wrapping_add(i64::from(self.f.vn(sout).get_size()));
                    if ss < re
                        && se > rs
                        && !self.is_dead_stack_write(sout, by_block, &reached, &bypassed_blocks)
                    {
                        sibling_alive = true;
                        break;
                    }
                }
                if !sibling_alive {
                    self.dropped.insert(o);
                }
            }
        }

        Ok(())
    }
}
