//! General matcher and rewriter for inlined external assembly methods.
//!
//! Matches caller SSA p-code subgraphs (after `find_dispatches`, `skippable`,
//! `recover_list_adds`, and `recover_list_clears`, and before `plan_eh`)
//! against canonical `ExtTemplate`s extracted automatically from `libil2cpp.so`
//! by `crate::lift::ext_templates`. Every match must account for all observable
//! effects (stores, calls, branches, exception paths); partial or ambiguous
//! matches fail closed.

use super::*;
use crate::lift::ext_templates::{
    ClampCmpKind, ExtBody, ExtParamTransform, ExtTemplate, FieldPath, float_struct_lane_count,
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
enum LaneSrc {
    Load(OpId),
    Stack(VarnodeId),
}

impl LaneSrc {
    fn load(self) -> Option<OpId> {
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
    fn place_of_field_vn(&mut self, v: VarnodeId, allow_mask: bool) -> Option<(Place, LaneSrc)> {
        let mut cur = self.peel_copy_cast(v);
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
                    _ => break,
                }
            }
        }
        cur = self.peel_copy_cast(cur);
        if let Some(load_id) = self.f.vn(cur).get_def()
            && self.op(load_id).code() == OpCode::Load
            && let Ok(Some(p)) = self.place_of(self.op(load_id).get_in(1))
        {
            return Some((p, LaneSrc::Load(load_id)));
        }
        if self.space(cur) == "stack" {
            let off = self.f.vn(cur).get_offset();
            if let Ok(Some(p)) = self.place_at(Addr {
                base: Base::Stack(off),
                offset: 0,
                index: None,
            }) {
                return Some((p, LaneSrc::Stack(cur)));
            }
        }
        if let Some(sp_id) = self.f.vn(cur).get_def()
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
        if ec.returns {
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
    fn lane_unclobbered_to_anchor(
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
            if self.is_pure_runtime_init_call(op) || h == Some(Helper::InterfaceInvokeSlowPath) {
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
    fn external_struct_ancestors(&self, p: &Place) -> Vec<(Place, u32, Ty, FieldPath)> {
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

    /// Decomposes a 4-byte or 8-byte varnode (constant or `Piece`) into ordered 4-byte `RawLane`s.
    fn split_raw_float_lanes(&self, v: VarnodeId) -> Option<Vec<RawLane>> {
        let rv = self.root(v);
        let sz = self.f.vn(rv).get_size();
        if let Some(c) = self.constant(rv) {
            return match sz {
                4 => Some(vec![RawLane::ConstBits(c as u32)]),
                8 => Some(vec![
                    RawLane::ConstBits(c as u32),
                    RawLane::ConstBits((c >> 32) as u32),
                ]),
                _ => None,
            };
        }
        if sz == 4 {
            return Some(vec![RawLane::Vn(rv)]);
        }
        if let Some(d) = self.def(rv)
            && d.code() == OpCode::Piece
        {
            let mut out = self.split_raw_float_lanes(d.get_in(1))?;
            out.extend(self.split_raw_float_lanes(d.get_in(0))?);
            return Some(out);
        }
        None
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
        let _ = by_index;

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

        // Compute currently reachable blocks from entry so we never request templates
        // for dead init/unreachable code, and build `live_preds` strictly from
        // reachable predecessors (excluding dead forced-off ClassInit/MetadataInit arms).
        let mut reached: HashSet<i32> = HashSet::default();
        if let Some(&entry_b) = blocks.first() {
            let mut stack = vec![self.block_index(entry_b)];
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
                    fail!("NEEDEXT:{owner}");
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
                fail!("NEEDEXT:{owner}");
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
                let Ok(Sem::VSlot {
                    object,
                    slot,
                    method: false,
                    interface: Some(iface_ref),
                }) = self.sem(ci_op.get_in(0))
                else {
                    continue;
                };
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
                for &(_, owner_def, _, _) in &ancestors {
                    if !self.ext_templates.contains_key(&owner_def) {
                        fail!("NEEDEXT:{owner_def}");
                    }
                }

                // Walk backward from `ci_blk` along single-predecessor blocks to build
                // `arm_chain = [nonnull_out, ..., ci_blk]` and locate the 2-successor
                // dominating null-check block `head` testing `obj_root == 0` / `!= 0`.
                let mut arm_rev = vec![ci_blk];
                let mut cur = ci_blk;
                let mut head_found: Option<(i32, OpId, OpId, i32, i32)> = None;
                for _ in 0..12 {
                    let Some(preds) = live_preds.get(&cur) else {
                        break;
                    };
                    if preds.len() != 1 {
                        break;
                    }
                    let p = preds[0];
                    if arm_rev.contains(&p) || !reached.contains(&p) || bypassed_blocks.contains(&p)
                    {
                        break;
                    }
                    let p_succs = live_succs.get(&p).map(Vec::as_slice).unwrap_or(&[]);
                    if p_succs.len() == 2
                        && !forced.contains_key(&p)
                        && !branch_overrides.contains_key(&p)
                        && let Some(&cb_op) = by_block.get(&p).and_then(|ops| ops.last())
                        && self.op(cb_op).code() == OpCode::Cbranch
                        && !self.ext_calls.contains_key(&cb_op)
                    {
                        let cond_vn = self.peel_copy_cast(self.op(cb_op).get_in(1));
                        if let Some(cmp_id) = self.f.vn(cond_vn).get_def() {
                            let cmp_op = self.op(cmp_id);
                            let is_eq = match cmp_op.code() {
                                OpCode::IntEqual => Some(true),
                                OpCode::IntNotequal => Some(false),
                                _ => None,
                            };
                            if let Some(is_eq) = is_eq {
                                let lhs = self.peel_copy_cast(cmp_op.get_in(0));
                                let rhs = self.peel_copy_cast(cmp_op.get_in(1));
                                let tests_obj = (self.same_vn(lhs, obj_root)
                                    && self.constant(rhs) == Some(0))
                                    || (self.same_vn(rhs, obj_root)
                                        && self.constant(lhs) == Some(0));
                                if tests_obj {
                                    let taken_is_null = is_eq ^ self.op(cb_op).is_boolean_flip();
                                    let (null_out, nonnull_out) = if taken_is_null {
                                        (p_succs[1], p_succs[0])
                                    } else {
                                        (p_succs[0], p_succs[1])
                                    };
                                    if nonnull_out == cur {
                                        head_found =
                                            Some((p, cb_op, cmp_id, null_out, nonnull_out));
                                    }
                                    break;
                                }
                            }
                        }
                        break;
                    }
                    if p_succs == [cur] {
                        arm_rev.push(p);
                        cur = p;
                    } else {
                        break;
                    }
                }
                let Some((head, cb_op, cmp_id, null_out, _nonnull_out)) = head_found else {
                    continue;
                };
                arm_rev.reverse();
                let arm_chain = arm_rev;

                // Exactness: `arm_chain` must contain NO other observable effects besides `ci_op_id`
                // and the runtime dispatch/init helpers feeding it.
                let arm_clean = arm_chain.iter().all(|&ab| {
                    by_block.get(&ab).unwrap_or(&empty).iter().all(|&ao| {
                        ao == ci_op_id
                            || self.dropped.contains(&ao)
                            || match self.op(ao).code() {
                                OpCode::Callind | OpCode::Store | OpCode::Branchind => false,
                                OpCode::Call => {
                                    let aop = self.op(ao);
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
                            }
                    })
                });
                if !arm_clean {
                    continue;
                }

                let ci_succs = live_succs.get(&ci_blk).cloned().unwrap_or_default();
                let no_ignored = HashSet::default();
                let ci_ends_in_return = by_block
                    .get(&ci_blk)
                    .and_then(|ops| ops.last())
                    .is_some_and(|&last| {
                        self.op(last).code() == OpCode::Return && self.op(last).get_halt_type() == 0
                    });

                // Match against loaded templates on each external ancestor (outermost first).
                let mut matched = false;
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
                        let ci_extra_count = if ci_op.num_input() >= 3 {
                            (ci_op.num_input() - 3) as usize
                        } else {
                            0
                        };
                        if ci_extra_count != extra_field_paths.len() + *extra_param_count {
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
                            let join = null_out;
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
                            let tail_return_match = self.is_pure_return_except(
                                join,
                                &live_succs,
                                by_block,
                                &no_ignored,
                            ) && ci_ret_blk
                                .is_some_and(|rb| self.same_return_val(join, rb, by_block));
                            if ci_succs != vec![join] && !tail_return_match {
                                continue;
                            }
                            // Guard against live non-ram `Multiequal` values at `join` depending on `arm_chain`.
                            if ci_succs == vec![join] {
                                let arm_set: HashSet<i32> = arm_chain.iter().copied().collect();
                                let has_live_arm_phi =
                                    by_block.get(&join).unwrap_or(&empty).iter().any(|&jo| {
                                        let jop = self.op(jo);
                                        if jop.code() != OpCode::Multiequal {
                                            return false;
                                        }
                                        let Some(jout) = jop.get_out() else {
                                            return false;
                                        };
                                        if self.space(jout) == "ram"
                                            || self.f.vn(jout).descend().is_empty()
                                        {
                                            return false;
                                        }
                                        let is_stack_phi = self.space(jout) == "stack";
                                        (0..jop.num_input()).any(|i| {
                                            let iv = self.peel_copy_cast(jop.get_in(i));
                                            self.f.vn(iv).get_def().is_some_and(|d| {
                                                let dop = self.op(d);
                                                if is_stack_phi
                                                    && dop.code() == OpCode::Indirect
                                                    && !self.folded_stack_store(dop)
                                                {
                                                    return false;
                                                }
                                                dop.get_parent().is_some_and(|p| {
                                                    arm_set.contains(&self.block_index(p))
                                                })
                                            })
                                        })
                                    });
                                if has_live_arm_phi {
                                    continue;
                                }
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
                                },
                            );
                            matched = true;
                            break;
                        } else if ret_is_void && let Some((store_path, p_idx)) = null_store {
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
                            if !self.same_vn(
                                self.peel_copy_cast(ns_op.get_in(2)),
                                self.peel_copy_cast(expected_param),
                            ) {
                                continue;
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
                                        let l = self.peel_copy_cast(ccop.get_in(0));
                                        let r = self.peel_copy_cast(ccop.get_in(1));
                                        let tests_ci = (self.same_vn(l, ci_out)
                                            && self.constant(r) == Some(0))
                                            || (self.same_vn(r, ci_out)
                                                && self.constant(l) == Some(0));
                                        let ci_out_sole_use =
                                            self.f.vn(ci_out).descend().iter().all(|&u| {
                                                u == ci_cmp_id || self.dropped.contains(&u)
                                            });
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
                                            if null_out == expected_null_dst {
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
                                let (ci_arm, null_arm) = if self.same_vn(a, ci_out) {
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
                                let ci_sole =
                                    self.f.vn(ci_out).descend().iter().all(|&u| {
                                        u == jo
                                            || self.dropped.contains(&u)
                                            || (self.op(u).get_out() == Some(ci_arm)
                                                && self.f.vn(ci_arm).descend().iter().all(|&cu| {
                                                    cu == jo || self.dropped.contains(&cu)
                                                }))
                                    });
                                let null_sole = match nsrc {
                                    LaneSrc::Load(ld) => {
                                        let ld_out = self.op(ld).get_out();
                                        ld_out.is_some_and(|lo| {
                                            self.f.vn(lo).descend().iter().all(|&u| {
                                                u == jo
                                                    || norm_drops.contains(&u)
                                                    || self.dropped.contains(&u)
                                            })
                                        }) && self
                                            .f
                                            .vn(null_arm)
                                            .descend()
                                            .iter()
                                            .all(|&u| u == jo || self.dropped.contains(&u))
                                    }
                                    LaneSrc::Stack(_) => {
                                        norm_drops.is_empty()
                                            || self
                                                .f
                                                .vn(null_arm)
                                                .descend()
                                                .iter()
                                                .all(|&u| u == jo || self.dropped.contains(&u))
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

        Ok(())
    }
}
