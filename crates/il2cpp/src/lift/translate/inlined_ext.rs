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
    ClampCmpKind, ExtBody, ExtParamTransform, ExtTemplate, float_struct_lane_count,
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

#[derive(Clone, Copy)]
enum RawLane {
    Vn(VarnodeId),
    ConstBits(u32),
}

impl<'x, 'e, 'a, 'r> Translator<'x, 'e, 'a, 'r> {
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
        let mut field_by_off: HashMap<i64, u32> = HashMap::new();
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
            ) - 0x10;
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

    pub(super) fn emit_ext_call(&mut self, ec: &ExtCall) -> R<bool> {
        let m = self.rt.metadata.method(ec.method).ok_or("ext method")?;
        self.widen_method(ec.method)?;
        self.spill();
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
                .map(|p| self.rt.registration.ty(p.type_index));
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
        let token = self.e.method_ref(ec.method, None);
        self.asm.call(token, false, argc, ec.returns);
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
            let mut by_reg: HashMap<usize, VarnodeId> = HashMap::new();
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
        let mut ind_ops: HashSet<OpId> = HashSet::new();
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
    pub(super) fn recover_inlined_externals(
        &mut self,
        blocks: &[BlockId],
        by_block: &BTreeMap<i32, Vec<OpId>>,
        by_index: &HashMap<i32, BlockId>,
        forced: &mut HashMap<i32, i32>,
        eh_seed_lps: Option<&HashMap<i32, i32>>,
        _transferred_eh_seeds: &mut HashMap<i32, i32>,
    ) -> R<()> {
        let empty = Vec::new();
        let _ = by_index;

        // Build current live CFG edges.
        let mut live_succs: HashMap<i32, Vec<i32>> = HashMap::new();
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
        let mut reached: HashSet<i32> = HashSet::new();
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
        let mut live_preds: HashMap<i32, Vec<i32>> = HashMap::new();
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
                            receiver: None,
                            args: ordered_args,
                            returns,
                            out_vn: op.get_out(),
                            store_to_local: false,
                            noreturn_throw: false,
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
                    receiver: None,
                    args: vec![ExtArg::Vn(min_vn), ExtArg::Vn(min_vn), ExtArg::Vn(max_vn)],
                    returns: true,
                    out_vn: None,
                    store_to_local: false,
                    noreturn_throw: is_direct_noreturn,
                },
            );
        }

        Ok(())
    }
}
