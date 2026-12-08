//! Canonical external method templates extracted automatically from `libil2cpp.so`.
//!
//! Generalizes `ctors.rs` beyond constructors: when game code contains an inlined
//! call to an external assembly's public method that touches private fields or
//! calls private helpers (e.g. `Quaternion.Euler`, `Quaternion.LookRotation`,
//! `System.Math.Clamp`, `AsyncUniTaskMethodBuilder.SetResult`,
//! `UniTask+Awaiter.get_IsCompleted`/`GetResult`), the canonical method body is
//! compiled into the same `libil2cpp.so`. We extract a compact normalized
//! semantic template once per declaring type (on demand via `NEEDEXT:<type_def>`)
//! and match inlined subgraphs in callers strictly on observable effects.

use super::dump::ops_by_block;
use super::layout::subst;
use super::runtime::{Helper, Runtime, Usage};
use crate::registration::{Ty, kind};
use fathom_cil::det::{HashMap, HashSet};
use ghidra_decompiler::architecture::Architecture;
use ghidra_decompiler::funcdata::Funcdata;
use ghidra_decompiler::op::{OpId, PcodeOp};
use ghidra_decompiler::opcodes::OpCode;
use ghidra_decompiler::varnode::VarnodeId;
use std::collections::BTreeMap;

#[derive(Clone, Debug)]
pub struct ExtTemplate {
    /// Accessible external `MethodDef` index to emit a call to.
    pub method: u32,
    pub body: ExtBody,
}

#[derive(Clone, Debug)]
pub enum ExtParamTransform {
    /// Parameter passed through unchanged (scalar, ref, HFA struct, or stack-pointer struct).
    PassThrough {
        /// 0-based public parameter index (excluding `this`).
        param_idx: usize,
        /// Declared type of the public parameter.
        ty: Ty,
        /// Whether the private callee expects this argument by stack pointer (`by_ref` in IL2CPP v39).
        callee_by_ref: bool,
    },
    /// Float-lane argument where each 4-byte float lane `i` is either
    /// `FloatMult(public_lane, k_bits)` (`Some(k_bits)`) or pass-through (`None`).
    ScaledFloatLanes {
        /// First 0-based public parameter index supplying these lanes.
        /// When `scalar_params == true`, occupies `param_idx .. param_idx + scales.len()` (all `f32`).
        /// When `scalar_params == false`, occupies the single pure-float struct param at `param_idx`.
        param_idx: usize,
        scales: Vec<Option<u32>>,
        scalar_params: bool,
        /// Declared type of the public parameter (for `scalar_params == false`, the struct type;
        /// for `scalar_params == true`, `Ty::Primitive(kind::R4)`).
        ty: Ty,
        /// Whether the private callee passes this float struct by stack pointer (`by_ref`).
        callee_by_ref: bool,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClampCmpKind {
    Signed,
    Unsigned,
    Float,
}

/// Nested struct field path from outermost external value type to leaf field:
/// each element is `(owner_type_def, field_index_within_owner)`.
///
/// Using field indices instead of raw byte offsets makes `GuardedIface` templates
/// invariant across generic instantiations of any `T` size (e.g. `UniTask<int>`,
/// `UniTask<object>`, `UniTask<BigStruct>`).
pub type FieldPath = Vec<(u32, u32)>;

#[derive(Clone, Debug)]
pub enum ExtBody {
    /// Single-block (or `MetadataInit`/`ClassInit`-guarded) accessible static wrapper
    /// making exactly one call to a private static method `callee` of the same
    /// declaring type, with zero other observable side effects and direct return.
    WrapperCall {
        callee: u32,
        /// Per logical callee argument (excluding trailing `MethodInfo*`).
        args: Vec<ExtParamTransform>,
    },
    /// Throw-guarded 3-parameter value-selecting static helper (e.g. `System.Math.Clamp`):
    /// checks `max < min` -> calls private static `throw_callee(min, max)` and never returns;
    /// otherwise performs a pure clamp/select on `(value, min, max)`.
    ThrowGuard {
        throw_callee: u32,
        elem_ty: Ty,
        cmp_kind: ClampCmpKind,
    },
    /// Guarded interface dispatch on a private object field of a value type:
    /// `obj = Load(this.<field_path>);`
    /// `if (obj != null) IfaceCall(obj, (iface_def, slot), [obj, extra_fields..., params...])`
    /// `else { [optional store of param to this.<null_store>]; [optional return const/field] }`
    GuardedIface {
        /// Field path within `this` of the guarded interface reference.
        field_path: FieldPath,
        /// Resolved `TypeDef` index of the dispatched interface (MUST match strictly alongside `slot`).
        iface_def: u32,
        /// Interface method slot index.
        slot: i64,
        /// Extra private fields of `this` loaded and passed to the interface call in order.
        extra_field_paths: Vec<FieldPath>,
        /// Number of public method parameters forwarded to the interface call after `extra_field_paths`.
        extra_param_count: usize,
        /// Optional side effect on the `obj == null` branch: `(store_field_path, param_idx)`.
        null_store: Option<(FieldPath, usize)>,
        /// Whether the interface call's return value is normalized to `bool` via `!= 0`.
        returns_bool_ne_zero: bool,
        /// Constant returned on the `obj == null` branch (e.g. `Some(1)` for `get_IsCompleted`).
        null_ret_const: Option<u64>,
        /// Field path within `this` loaded and returned on the `obj == null` branch
        /// (e.g. `UniTask<T>+Awaiter.GetResult()` returning `task.result`).
        null_ret_field_path: Option<FieldPath>,
    },
}

fn root(f: &Funcdata, mut v: VarnodeId) -> VarnodeId {
    for _ in 0..12 {
        match f.vn(v).get_def().map(|d| f.op(d)) {
            Some(op)
                if matches!(
                    op.code(),
                    OpCode::Copy | OpCode::Cast | OpCode::IntZext | OpCode::IntSext
                ) =>
            {
                v = op.get_in(0)
            }
            _ => break,
        }
    }
    v
}

fn target_of(f: &Funcdata, op: &PcodeOp) -> u64 {
    let v = f.vn(op.get_in(0));
    if v.get_space().is_some_and(|s| s.get_name() == "fspec") {
        let id = ghidra_decompiler::fspec::FuncCallSpecs::get_fspec_from_const(v.get_addr());
        return f.call_spec(id).get_entry_address().get_offset();
    }
    v.get_offset()
}

fn reg_name(f: &Funcdata, arch: &Architecture, v: VarnodeId) -> Option<String> {
    let n = f.vn(v);
    let space = n.get_space()?;
    if space.get_name() != "register" {
        return None;
    }
    Some(
        arch.translate
            .as_ref()?
            .get_register_name(space, n.get_offset(), n.get_size()),
    )
}

fn is_pure_init_call(f: &Funcdata, rt: &Runtime, op: &PcodeOp) -> bool {
    if op.code() != OpCode::Call {
        return false;
    }
    matches!(
        rt.helper(target_of(f, op)),
        Some(
            Helper::MetadataInit
                | Helper::MetadataInitInline
                | Helper::ClassInit
                | Helper::ClassInitReturn
                | Helper::MethodRgctxInit
        )
    )
}

/// Resolves a pointer varnode to a stack offset relative to incoming `sp`, if it is one.
fn stack_ptr_offset(f: &Funcdata, arch: &Architecture, ptr: VarnodeId) -> Option<u64> {
    let mut cur = ptr;
    let mut delta: i64 = 0;
    for _ in 0..10 {
        let vn = f.vn(cur);
        if vn.is_input() && reg_name(f, arch, cur).as_deref() == Some("sp") {
            return Some(delta as u64);
        }
        let def = vn.get_def()?;
        let op = f.op(def);
        match op.code() {
            OpCode::Copy | OpCode::Cast => cur = op.get_in(0),
            OpCode::Ptrsub | OpCode::IntAdd => {
                let c = f.vn(op.get_in(1));
                if !c.is_constant() {
                    return None;
                }
                delta = delta.wrapping_add(c.get_offset() as i64);
                cur = op.get_in(0);
            }
            OpCode::Ptradd => {
                let c = f.vn(op.get_in(1));
                let s = f.vn(op.get_in(2));
                if !c.is_constant() || !s.is_constant() {
                    return None;
                }
                delta =
                    delta.wrapping_add((c.get_offset() as i64).wrapping_mul(s.get_offset() as i64));
                cur = op.get_in(0);
            }
            _ => return None,
        }
    }
    None
}

/// Number of contiguous 4-byte `f32` fields if `ty` is a pure-float struct (e.g. `Vector2`/`Vector3`/`Quaternion`).
pub fn float_struct_lane_count(rt: &Runtime, ty: &Ty) -> Option<usize> {
    let Ty::Def {
        def,
        value_type: true,
    } = *ty
    else {
        return None;
    };
    let td = rt.metadata.type_def(def)?;
    if td.is_enum() {
        return None;
    }
    let mut lanes: Vec<i64> = Vec::new();
    for fi in 0..u32::from(td.field_count) {
        let field = rt.metadata.field(td.field_start + fi)?;
        let tu = rt.registration.type_use(field.type_index);
        if tu.attrs & 0x10 != 0 {
            continue; // static field
        }
        if tu.ty != Ty::Primitive(kind::R4) {
            return None;
        }
        let off =
            i64::from(rt.registration.field_offset(def, fi)?) - i64::from(rt.layouts.header_size());
        lanes.push(off);
    }
    lanes.sort_unstable();
    if lanes.is_empty() || lanes.len() > 4 {
        return None;
    }
    for (i, &off) in lanes.iter().enumerate() {
        if off != (i as i64) * 4 {
            return None;
        }
    }
    Some(lanes.len())
}

/// Decomposes an 8-byte or 4-byte varnode into ordered 4-byte float-lane varnodes.
fn split_packed_4b(f: &Funcdata, v: VarnodeId) -> Option<Vec<VarnodeId>> {
    let rv = root(f, v);
    let sz = f.vn(rv).get_size();
    if sz == 4 {
        return Some(vec![rv]);
    }
    if let Some(def) = f.vn(rv).get_def() {
        let dop = f.op(def);
        if dop.code() == OpCode::Piece {
            let mut out = split_packed_4b(f, dop.get_in(1))?;
            out.extend(split_packed_4b(f, dop.get_in(0))?);
            return Some(out);
        }
    }
    None
}

/// Extracts `want` ordered 4-byte float lanes from either an HFA/register/Piece arg
/// OR a stack-pointer arg whose fields are fed via `Indirect`s attached to `call_op_id`.
fn extract_call_float_lanes(
    f: &Funcdata,
    arch: &Architecture,
    arg_vn: VarnodeId,
    callee_by_ref: bool,
    want: usize,
    ops: &[OpId],
    call_op_id: OpId,
) -> Option<Vec<VarnodeId>> {
    if callee_by_ref {
        let base_off = stack_ptr_offset(f, arch, arg_vn)?;
        let call_addr = f.op(call_op_id).get_addr().get_offset();
        let mut by_off: BTreeMap<u64, VarnodeId> = BTreeMap::new();
        for &o in ops {
            if o == call_op_id {
                break;
            }
            let op = f.op(o);
            if op.code() != OpCode::Indirect
                || op.num_input() < 2
                || op.get_addr().get_offset() != call_addr
            {
                continue;
            }
            let Some(out) = op.get_out() else { continue };
            let out_vn = f.vn(out);
            if out_vn.get_space().is_none_or(|s| s.get_name() != "stack") {
                continue;
            }
            let off = out_vn.get_offset();
            let rel = off.wrapping_sub(base_off);
            let sz = out_vn.get_size() as u64;
            if rel < (want as u64) * 4 && rel + sz <= (want as u64) * 4 && rel % 4 == 0 {
                let parts = split_packed_4b(f, op.get_in(0))?;
                if parts.len() * 4 != sz as usize {
                    return None;
                }
                for (k, pv) in parts.into_iter().enumerate() {
                    by_off.insert(rel + (k as u64) * 4, pv);
                }
            }
        }
        if by_off.len() == want && (0..want).all(|i| by_off.contains_key(&((i as u64) * 4))) {
            return Some((0..want).map(|i| by_off[&((i as u64) * 4)]).collect());
        }
        return None;
    }

    let rv = root(f, arg_vn);
    if let Some(parts) = split_packed_4b(f, rv) {
        if parts.len() == want {
            return Some(parts);
        }
    }
    let sz = f.vn(rv).get_size();
    if f.vn(rv).get_space().is_some_and(|s| s.get_name() == "join") && sz == (want as i32) * 4 {
        let mut by_reg = HashMap::default();
        for &bo in ops {
            if bo == call_op_id {
                break;
            }
            if let Some(out) = f.op(bo).get_out()
                && let Some(rname) = reg_name(f, arch, out)
                && let Some(rest) = rname.strip_prefix('s')
                && let Ok(idx) = rest.parse::<usize>()
                && idx < want
            {
                by_reg.insert(idx, out);
            }
        }
        if (0..want).all(|k| by_reg.contains_key(&k)) {
            return Some((0..want).map(|k| by_reg[&k]).collect());
        }
    }
    None
}

/// Identifies which public float input lane `(param_idx, lane_within_param)` a canonical
/// varnode comes from, given the public method's float parameter register map.
fn match_public_float_input(
    f: &Funcdata,
    arch: &Architecture,
    v: VarnodeId,
    s_reg_map: &HashMap<usize, (usize, usize)>,
) -> Option<(usize, usize)> {
    let rv = root(f, v);
    if f.vn(rv).is_input() {
        let rname = reg_name(f, arch, rv)?;
        let idx = rname.strip_prefix('s')?.parse::<usize>().ok()?;
        return s_reg_map.get(&idx).copied();
    }
    let def = f.vn(rv).get_def()?;
    let op = f.op(def);
    if op.code() == OpCode::Subpiece {
        let parent = root(f, op.get_in(0));
        let off = f.vn(op.get_in(1));
        if f.vn(parent).is_input()
            && f.vn(parent)
                .get_space()
                .is_some_and(|s| s.get_name() == "join")
            && off.is_constant()
            && off.get_offset() % 4 == 0
        {
            // Ghidra puts HFA struct input in a `join` varnode and unpacks it with
            // `Subpiece(join, 0/4/8)` into `sK`! Check which `s` register received `rv`.
            if let Some(rname) = reg_name(f, arch, rv)
                && let Some(idx) = rname
                    .strip_prefix('s')
                    .and_then(|s| s.parse::<usize>().ok())
            {
                return s_reg_map.get(&idx).copied();
            }
        }
    }
    None
}

/// Identifies `(public_param_idx, lane_idx, optional_f32_scale_bits)` for a canonical float lane.
fn classify_float_lane(
    f: &Funcdata,
    arch: &Architecture,
    lane: VarnodeId,
    s_reg_map: &HashMap<usize, (usize, usize)>,
) -> Option<(usize, usize, Option<u32>)> {
    let rl = root(f, lane);
    if let Some((p, l)) = match_public_float_input(f, arch, rl, s_reg_map) {
        return Some((p, l, None));
    }
    let def = f.vn(rl).get_def()?;
    let dop = f.op(def);
    if dop.code() == OpCode::FloatMult {
        let in0 = dop.get_in(0);
        let in1 = dop.get_in(1);
        let c0 = f.vn(in0);
        let c1 = f.vn(in1);
        if c1.is_constant() && c1.get_size() == 4 {
            let (p, l) = match_public_float_input(f, arch, in0, s_reg_map)?;
            return Some((p, l, Some(c1.get_offset() as u32)));
        }
        if c0.is_constant() && c0.get_size() == 4 {
            let (p, l) = match_public_float_input(f, arch, in1, s_reg_map)?;
            return Some((p, l, Some(c0.get_offset() as u32)));
        }
    }
    None
}

/// Checks whether a block contains only pure `MetadataInit`/`ClassInit` ops and flag updates.
fn is_init_only_block(f: &Funcdata, rt: &Runtime, ops: &[OpId]) -> bool {
    let mut has_init = false;
    for &o in ops {
        let op = f.op(o);
        match op.code() {
            OpCode::Indirect | OpCode::Multiequal | OpCode::Cast | OpCode::Branch => {}
            OpCode::Copy => {
                if let Some(out) = op.get_out()
                    && f.vn(out).get_space().is_some_and(|s| s.get_name() == "ram")
                {
                    if !(f.vn(op.get_in(0)).is_constant() && f.vn(op.get_in(0)).get_offset() == 1) {
                        return false;
                    }
                }
            }
            OpCode::Call => {
                if is_pure_init_call(f, rt, op) {
                    has_init = true;
                } else {
                    return false;
                }
            }
            _ => return false,
        }
    }
    has_init
}

/// Resolves a `Call` to a single private static `MethodDef` on `owner_def` (allowing generic specs).
fn private_static_callee_on_owner(
    f: &Funcdata,
    rt: &Runtime,
    op: &PcodeOp,
    owner_def: u32,
) -> Option<u32> {
    let tgt = target_of(f, op);
    if let Some(ms) = rt.methods.get(&tgt) {
        let mut found = None;
        for &cm in ms {
            if let Some(cmm) = rt.metadata.method(cm)
                && cmm.declaring_type == owner_def
                && (cmm.flags & 0x10 != 0)
                && (cmm.flags & 7) < 6
            {
                if found.is_some() {
                    return None;
                }
                found = Some(cm);
            }
        }
        if found.is_some() {
            return found;
        }
    }
    if let Some(specs) = rt.specs.get(&tgt) {
        let mut found_method = None;
        for &sp_idx in specs {
            if let Some(sp) = rt.registration.method_spec(sp_idx)
                && let Some(cmm) = rt.metadata.method(sp.method)
                && cmm.declaring_type == owner_def
                && (cmm.flags & 0x10 != 0)
                && (cmm.flags & 7) < 6
            {
                match found_method {
                    None => found_method = Some(sp.method),
                    Some(prev) if prev == sp.method => {}
                    Some(_) => return None,
                }
            }
        }
        if found_method.is_some() {
            return found_method;
        }
    }
    None
}

/// Extracts a `WrapperCall` template from a canonical static public method on `owner_def`.
fn extract_wrapper_call(
    f: &Funcdata,
    arch: &Architecture,
    rt: &Runtime,
    owner_def: u32,
    method: u32,
) -> Option<ExtTemplate> {
    let m = rt.metadata.method(method)?;
    if m.flags & 0x10 == 0 || m.parameter_count == 0 {
        return None;
    }
    let ret_ty = rt.registration.ty(m.return_type);
    if ret_ty == Ty::Primitive(kind::VOID) {
        return None;
    }

    // Must be a single effective block (optionally preceded by pure init guard diamonds).
    let by_block = ops_by_block(f);
    let mut body_block: Option<i32> = None;
    for (&bidx, ops) in &by_block {
        let has_non_init_call = ops
            .iter()
            .any(|&o| f.op(o).code() == OpCode::Call && !is_pure_init_call(f, rt, f.op(o)));
        if has_non_init_call {
            if body_block.is_some() {
                return None;
            }
            body_block = Some(bidx);
        }
    }
    let body_idx = body_block?;
    // Verify all other blocks are strictly pure init guards or pure entry/metadata blocks.
    for (&bidx, ops) in &by_block {
        if bidx == body_idx {
            continue;
        }
        if is_init_only_block(f, rt, ops) {
            continue;
        }
        // Entry block branching on init flag: allow only pure flag-check Cbranch + param Subpieces.
        let ok_guard = ops.iter().all(|&o| {
            matches!(
                f.op(o).code(),
                OpCode::Copy
                    | OpCode::Cast
                    | OpCode::Subpiece
                    | OpCode::IntAnd
                    | OpCode::IntEqual
                    | OpCode::IntNotequal
                    | OpCode::Cbranch
                    | OpCode::Ptrsub
                    | OpCode::Indirect
                    | OpCode::Multiequal
            )
        });
        if !ok_guard {
            return None;
        }
    }

    let ops = by_block.get(&body_idx)?;
    // Exactness check on body block:
    // - exactly 1 non-init Call
    // - 0 Callind, 0 Store (heap/global stores), 0 Cbranch, 0 Branchind
    let mut priv_call: Option<(OpId, u32)> = None;
    let mut has_return = false;
    for &o in ops {
        let op = f.op(o);
        match op.code() {
            OpCode::Callind | OpCode::Store | OpCode::Cbranch | OpCode::Branchind => return None,
            OpCode::Call => {
                if is_pure_init_call(f, rt, op) {
                    continue;
                }
                if priv_call.is_some() {
                    return None;
                }
                let cm = private_static_callee_on_owner(f, rt, op, owner_def)?;
                priv_call = Some((o, cm));
            }
            OpCode::Return => has_return = true,
            _ => {}
        }
    }
    let (call_op_id, callee) = priv_call?;
    if !has_return {
        return None;
    }
    let cm = rt.metadata.method(callee)?;
    let callee_ret_ty = rt.registration.ty(cm.return_type);
    if callee_ret_ty != ret_ty {
        return None;
    }

    // Build public parameter float-register map `s_idx -> (param_idx, lane_idx)` for AAPCS64 HFA/f32 params.
    let mut pub_params: Vec<(Ty, Option<usize>)> = Vec::new();
    let mut s_reg_map: HashMap<usize, (usize, usize)> = HashMap::default();
    let mut next_s = 0usize;
    let mut next_x = 0usize;
    let mut x_reg_map: HashMap<usize, usize> = HashMap::default();
    for pi in 0..u32::from(m.parameter_count) {
        let param = rt.metadata.parameter(m.parameter_start + pi)?;
        let tu = rt.registration.type_use(param.type_index);
        if tu.by_ref {
            return None;
        }
        if tu.ty == Ty::Primitive(kind::R4) {
            if next_s >= 8 {
                return None;
            }
            s_reg_map.insert(next_s, (pi as usize, 0));
            next_s += 1;
            pub_params.push((tu.ty, Some(1)));
        } else if let Some(nlanes) = float_struct_lane_count(rt, &tu.ty) {
            if next_s + nlanes > 8 {
                return None;
            }
            for l in 0..nlanes {
                s_reg_map.insert(next_s + l, (pi as usize, l));
            }
            next_s += nlanes;
            pub_params.push((tu.ty, Some(nlanes)));
        } else {
            if next_x >= 8 {
                return None;
            }
            x_reg_map.insert(next_x, pi as usize);
            next_x += 1;
            pub_params.push((tu.ty, None));
        }
    }

    // Inspect every logical parameter of `callee`.
    let call_op = f.op(call_op_id);
    // Collect call inputs excluding trailing MethodInfo* (if present).
    let mut raw_inputs: Vec<VarnodeId> = (1..call_op.num_input())
        .map(|i| call_op.get_in(i))
        .collect();
    if raw_inputs.len() > usize::from(cm.parameter_count) {
        // Drop trailing MethodInfo* input (always the last input on IL2CPP calls).
        raw_inputs.pop();
    }
    let mut transforms: Vec<ExtParamTransform> = Vec::new();
    let mut used_pub_params: HashSet<usize> = HashSet::default();

    // Case A: callee takes `cm.parameter_count` logical parameters.
    // Note: in v31, an HFA `Vector3` param may appear as 3 scalar `s0, s1, s2` inputs OR 1 `join:12` input!
    let mut input_cursor = 0usize;
    for ci in 0..u32::from(cm.parameter_count) {
        let cparam = rt.metadata.parameter(cm.parameter_start + ci)?;
        let ctu = rt.registration.type_use(cparam.type_index);

        if let Some(nlanes) = float_struct_lane_count(rt, &ctu.ty) {
            // Try extracting `nlanes` float lanes for this callee parameter.
            let lanes = if ctu.by_ref {
                let arg = *raw_inputs.get(input_cursor)?;
                input_cursor += 1;
                extract_call_float_lanes(f, arch, arg, true, nlanes, ops, call_op_id)?
            } else if input_cursor < raw_inputs.len()
                && let Some(l) = extract_call_float_lanes(
                    f,
                    arch,
                    raw_inputs[input_cursor],
                    false,
                    nlanes,
                    ops,
                    call_op_id,
                )
            {
                input_cursor += 1;
                l
            } else if input_cursor + nlanes <= raw_inputs.len()
                && raw_inputs[input_cursor..input_cursor + nlanes]
                    .iter()
                    .all(|&v| f.vn(root(f, v)).get_size() == 4)
            {
                let l = raw_inputs[input_cursor..input_cursor + nlanes].to_vec();
                input_cursor += nlanes;
                l
            } else {
                return None;
            };

            let mut classified = Vec::with_capacity(nlanes);
            for lane in lanes {
                classified.push(classify_float_lane(f, arch, lane, &s_reg_map)?);
            }
            let any_scale = classified.iter().any(|(_, _, s)| s.is_some());
            // Either all `nlanes` come from ONE struct public param `(p, 0..nlanes)`,
            // OR from `nlanes` consecutive scalar `f32` public params `(p0+0, 0), (p0+1, 0), ...`.
            let first_p = classified[0].0;
            let single_struct = classified
                .iter()
                .enumerate()
                .all(|(i, &(p, l, _))| p == first_p && l == i)
                && pub_params.get(first_p).is_some_and(|(t, _)| *t == ctu.ty);
            let consec_scalars = classified.iter().enumerate().all(|(i, &(p, l, _))| {
                p == first_p + i
                    && l == 0
                    && pub_params
                        .get(p)
                        .is_some_and(|(t, _)| *t == Ty::Primitive(kind::R4))
            });
            if single_struct {
                if !used_pub_params.insert(first_p) {
                    return None;
                }
                if any_scale {
                    transforms.push(ExtParamTransform::ScaledFloatLanes {
                        param_idx: first_p,
                        scales: classified.iter().map(|&(_, _, s)| s).collect(),
                        scalar_params: false,
                        ty: ctu.ty.clone(),
                        callee_by_ref: ctu.by_ref,
                    });
                } else {
                    transforms.push(ExtParamTransform::PassThrough {
                        param_idx: first_p,
                        ty: ctu.ty.clone(),
                        callee_by_ref: ctu.by_ref,
                    });
                }
            } else if consec_scalars {
                for i in 0..nlanes {
                    if !used_pub_params.insert(first_p + i) {
                        return None;
                    }
                }
                if !any_scale {
                    // Only allow scalar-to-struct unpacking when scaling is present (avoid
                    // colliding with unrelated constructors/packers unless actually scaling).
                    return None;
                }
                transforms.push(ExtParamTransform::ScaledFloatLanes {
                    param_idx: first_p,
                    scales: classified.iter().map(|&(_, _, s)| s).collect(),
                    scalar_params: true,
                    ty: Ty::Primitive(kind::R4),
                    callee_by_ref: ctu.by_ref,
                });
            } else {
                return None;
            }
        } else if ctu.ty == Ty::Primitive(kind::R4) && !ctu.by_ref {
            let arg = *raw_inputs.get(input_cursor)?;
            input_cursor += 1;
            let (p, l, scale) = classify_float_lane(f, arch, arg, &s_reg_map)?;
            if l != 0 || pub_params.get(p).is_none_or(|(t, _)| *t != ctu.ty) {
                return None;
            }
            if !used_pub_params.insert(p) {
                return None;
            }
            if scale.is_some() {
                transforms.push(ExtParamTransform::ScaledFloatLanes {
                    param_idx: p,
                    scales: vec![scale],
                    scalar_params: true,
                    ty: ctu.ty.clone(),
                    callee_by_ref: false,
                });
            } else {
                transforms.push(ExtParamTransform::PassThrough {
                    param_idx: p,
                    ty: ctu.ty.clone(),
                    callee_by_ref: false,
                });
            }
        } else if !ctu.by_ref {
            let arg = root(f, *raw_inputs.get(input_cursor)?);
            input_cursor += 1;
            if !f.vn(arg).is_input() {
                return None;
            }
            let rname = reg_name(f, arch, arg)?;
            let idx = rname
                .strip_prefix('x')
                .or_else(|| rname.strip_prefix('w'))?
                .parse::<usize>()
                .ok()?;
            let &p = x_reg_map.get(&idx)?;
            if pub_params.get(p).is_none_or(|(t, _)| *t != ctu.ty) {
                return None;
            }
            if !used_pub_params.insert(p) {
                return None;
            }
            transforms.push(ExtParamTransform::PassThrough {
                param_idx: p,
                ty: ctu.ty.clone(),
                callee_by_ref: false,
            });
        } else {
            return None;
        }
    }

    // Exactness: every raw call input and every public parameter must be accounted for!
    if input_cursor != raw_inputs.len() || used_pub_params.len() != usize::from(m.parameter_count) {
        return None;
    }
    // Must have at least one transform (either a float scale OR a by_ref wrapper like LookRotation).
    let meaningful = transforms.iter().any(|t| {
        matches!(
            t,
            ExtParamTransform::ScaledFloatLanes { .. }
                | ExtParamTransform::PassThrough {
                    callee_by_ref: true,
                    ..
                }
        )
    });
    if !meaningful {
        return None;
    }

    Some(ExtTemplate {
        method,
        body: ExtBody::WrapperCall {
            callee,
            args: transforms,
        },
    })
}

/// Extracts a `ThrowGuard` template (e.g. `System.Math.Clamp(v, min, max)`) from a
/// canonical 3-arg static public method on `owner_def`.
fn extract_throw_guard(
    f: &Funcdata,
    arch: &Architecture,
    rt: &Runtime,
    owner_def: u32,
    method: u32,
) -> Option<ExtTemplate> {
    let m = rt.metadata.method(method)?;
    if m.flags & 0x10 == 0 || m.parameter_count != 3 {
        return None;
    }
    let elem_ty = rt.registration.ty(m.return_type);
    let cmp_kind = match elem_ty {
        Ty::Primitive(kind::I1 | kind::I2 | kind::I4 | kind::I8 | kind::I) => ClampCmpKind::Signed,
        Ty::Primitive(kind::U1 | kind::U2 | kind::U4 | kind::U8 | kind::U) => {
            ClampCmpKind::Unsigned
        }
        Ty::Primitive(kind::R4 | kind::R8) => ClampCmpKind::Float,
        _ => return None,
    };
    for pi in 0..3u32 {
        let p = rt.metadata.parameter(m.parameter_start + pi)?;
        let tu = rt.registration.type_use(p.type_index);
        if tu.by_ref || tu.ty != elem_ty {
            return None;
        }
    }

    let by_block = ops_by_block(f);
    // Find the single non-init Call across the entire function, verify zero Stores/Callinds.
    let mut non_init_calls: Vec<(i32, OpId, u32)> = Vec::new();
    for (&bidx, ops) in &by_block {
        for &o in ops {
            let op = f.op(o);
            match op.code() {
                OpCode::Store | OpCode::Callind | OpCode::Branchind => return None,
                OpCode::Call => {
                    if is_pure_init_call(f, rt, op) {
                        continue;
                    }
                    let cm = private_static_callee_on_owner(f, rt, op, owner_def)?;
                    non_init_calls.push((bidx, o, cm));
                }
                _ => {}
            }
        }
    }
    if non_init_calls.len() != 1 {
        return None;
    }
    let (throw_blk, throw_op_id, throw_callee) = non_init_calls[0];
    let throw_op = f.op(throw_op_id);
    let tcm = rt.metadata.method(throw_callee)?;
    if tcm.parameter_count != 2 || rt.registration.ty(tcm.return_type) != Ty::Primitive(kind::VOID)
    {
        return None;
    }
    // Verify `throw_op` takes `(param 1 [min], param 2 [max])`!
    if throw_op.num_input() < 3 {
        return None;
    }
    let is_param_reg = |v: VarnodeId, idx: usize| -> bool {
        let rv = root(f, v);
        if !f.vn(rv).is_input() {
            return false;
        }
        let Some(rn) = reg_name(f, arch, rv) else {
            return false;
        };
        let want = match cmp_kind {
            ClampCmpKind::Float => [format!("s{idx}"), format!("d{idx}")],
            _ => [format!("w{idx}"), format!("x{idx}")],
        };
        rn == want[0] || rn == want[1]
    };
    if !is_param_reg(throw_op.get_in(1), 1) || !is_param_reg(throw_op.get_in(2), 2) {
        return None;
    }
    // Verify `throw_blk` terminates with a `Return` (noreturn throw).
    if !by_block.get(&throw_blk).is_some_and(|ops| {
        ops.last()
            .is_some_and(|&o| f.op(o).code() == OpCode::Return)
    }) {
        return None;
    }
    // Verify there is a `Cbranch` testing `max < min` (or `!(min <= max)`).
    let (expected_lt, expected_le) = match cmp_kind {
        ClampCmpKind::Signed => (OpCode::IntSless, OpCode::IntSlessequal),
        ClampCmpKind::Unsigned => (OpCode::IntLess, OpCode::IntLessequal),
        ClampCmpKind::Float => (OpCode::FloatLess, OpCode::FloatLessequal),
    };
    let has_minmax_guard = by_block.values().any(|ops| {
        ops.last().is_some_and(|&last| {
            let cb = f.op(last);
            if cb.code() != OpCode::Cbranch {
                return false;
            }
            let mut cond = root(f, cb.get_in(1));
            for _ in 0..2 {
                let Some(cdef) = f.vn(cond).get_def() else {
                    return false;
                };
                let cop = f.op(cdef);
                if cop.code() == OpCode::BoolNegate {
                    cond = root(f, cop.get_in(0));
                    continue;
                }
                return (cop.code() == expected_lt
                    && is_param_reg(cop.get_in(0), 2)
                    && is_param_reg(cop.get_in(1), 1))
                    || (cop.code() == expected_le
                        && is_param_reg(cop.get_in(0), 1)
                        && is_param_reg(cop.get_in(1), 2));
            }
            false
        })
    });
    if !has_minmax_guard {
        return None;
    }

    Some(ExtTemplate {
        method,
        body: ExtBody::ThrowGuard {
            throw_callee,
            elem_ty,
            cmp_kind,
        },
    })
}

/// Resolves a pointer varnode to a byte offset relative to incoming `x0` (`this`), if it is one.
fn x0_offset(f: &Funcdata, arch: &Architecture, ptr: VarnodeId) -> Option<i64> {
    let mut cur = ptr;
    let mut delta: i64 = 0;
    for _ in 0..10 {
        let r = root(f, cur);
        if f.vn(r).is_input() && matches!(reg_name(f, arch, r).as_deref(), Some("x0" | "r0")) {
            return Some(delta);
        }
        let def = f.vn(r).get_def()?;
        let op = f.op(def);
        match op.code() {
            OpCode::Copy | OpCode::Cast => cur = op.get_in(0),
            OpCode::Ptradd => {
                let c = f.vn(op.get_in(1));
                let s = f.vn(op.get_in(2));
                if !c.is_constant() || !s.is_constant() {
                    return None;
                }
                delta =
                    delta.wrapping_add((c.get_offset() as i64).wrapping_mul(s.get_offset() as i64));
                cur = op.get_in(0);
            }
            OpCode::IntAdd => {
                let c = f.vn(op.get_in(1));
                if !c.is_constant() {
                    return None;
                }
                delta = delta.wrapping_add(c.get_offset() as i64);
                cur = op.get_in(0);
            }
            _ => return None,
        }
    }
    None
}

/// Maps a byte offset within a canonical value type `owner_ty` to its nested
/// `(owner_def, field_idx)` path. When `want_ty` is `Some(t)` and a field at
/// `offset` already has type `t`, stops at that field rather than descending
/// into nested struct fields (handling struct-valued generic parameters `T`).
fn field_path_at(
    rt: &Runtime,
    owner_ty: &Ty,
    offset: i64,
    want_ty: Option<&Ty>,
) -> Option<FieldPath> {
    let def = rt.layouts.def_of(owner_ty)?;
    let l = rt.layouts.of(owner_ty)?;
    let header = i64::from(rt.layouts.header_size());
    for (fi, raw_off, fty) in &l.fields {
        let start = i64::from(*raw_off) - header;
        if start == offset && want_ty.is_some_and(|w| w == fty) {
            return Some(vec![(def, *fi)]);
        }
        let is_vt = matches!(
            fty,
            Ty::Def {
                value_type: true,
                ..
            } | Ty::GenericInst {
                value_type: true,
                ..
            }
        );
        if is_vt {
            if let Some(fl) = rt.layouts.of(fty) {
                let sz = i64::from(fl.size);
                if start <= offset && offset < start + sz {
                    let mut rest = field_path_at(rt, fty, offset - start, want_ty)?;
                    let mut path = Vec::with_capacity(1 + rest.len());
                    path.push((def, *fi));
                    path.append(&mut rest);
                    return Some(path);
                }
            }
        } else if start == offset {
            return Some(vec![(def, *fi)]);
        }
    }
    None
}

/// Peels `Copy`/`Cast`/`Indirect` and `ClassInitReturn` `Multiequal` guards.
fn peel_class_init(f: &Funcdata, rt: &Runtime, mut v: VarnodeId) -> VarnodeId {
    for _ in 0..12 {
        let r = root(f, v);
        let Some(def) = f.vn(r).get_def() else {
            return r;
        };
        let op = f.op(def);
        match op.code() {
            OpCode::Indirect if !f.vn(op.get_in(0)).is_constant() => v = op.get_in(0),
            OpCode::Multiequal if op.num_input() >= 2 => {
                // Keep the non-`ClassInitReturn` branch (since `ClassInitReturn(x)` returns `x`).
                let mut non_init = Vec::new();
                for i in 0..op.num_input() {
                    let inp = root(f, op.get_in(i));
                    let is_cir = f.vn(inp).get_def().is_some_and(|d| {
                        let dop = f.op(d);
                        dop.code() == OpCode::Call
                            && rt.helper(target_of(f, dop)) == Some(Helper::ClassInitReturn)
                    });
                    if !is_cir {
                        non_init.push(inp);
                    }
                }
                if non_init.len() == 1 {
                    v = non_init[0];
                } else {
                    return r;
                }
            }
            _ => return r,
        }
    }
    root(f, v)
}

/// Decomposes `ptr` into `(base_vn, byte_offset)` across `IntAdd`/`Ptradd`/`Copy`/`Cast`.
fn split_ptr_offset(f: &Funcdata, ptr: VarnodeId) -> (VarnodeId, i64) {
    let mut cur = ptr;
    let mut delta: i64 = 0;
    for _ in 0..8 {
        let r = root(f, cur);
        let Some(def) = f.vn(r).get_def() else {
            return (r, delta);
        };
        let op = f.op(def);
        match op.code() {
            OpCode::IntAdd if f.vn(op.get_in(1)).is_constant() => {
                delta = delta.wrapping_add(f.vn(op.get_in(1)).get_offset() as i64);
                cur = op.get_in(0);
            }
            OpCode::Ptradd
                if f.vn(op.get_in(1)).is_constant() && f.vn(op.get_in(2)).is_constant() =>
            {
                delta = delta.wrapping_add(
                    (f.vn(op.get_in(1)).get_offset() as i64)
                        .wrapping_mul(f.vn(op.get_in(2)).get_offset() as i64),
                );
                cur = op.get_in(0);
            }
            _ => return (r, delta),
        }
    }
    (root(f, cur), delta)
}

/// Looks up the class RGCTX table for a given `TypeDef` index across metadata images.
fn rgctx_for_type_def(rt: &Runtime, type_def: u32) -> Option<Vec<(i32, u32)>> {
    let td = rt.metadata.type_def(type_def)?;
    let img = (0..rt.metadata.image_count())
        .filter_map(|i| rt.metadata.image(i))
        .find(|im| (im.type_start..im.type_start + im.type_count).contains(&type_def))?;
    Some(rt.registration.rgctx(img.name, td.token))
}

/// Extracts the metadata `Usage` behind a `ram` / constant / `Load(ram)` varnode.
fn usage_from_vn(f: &Funcdata, rt: &Runtime, v: VarnodeId) -> Option<Usage> {
    let usage_at = |addr: u64| -> Option<Usage> {
        rt.usage(addr)
            .or_else(|| rt.image.pointer(addr).and_then(|t| rt.usage(t)))
    };
    let rv = peel_class_init(f, rt, v);
    if f.vn(rv).get_space().is_some_and(|s| s.get_name() == "ram")
        && let Some(u) = usage_at(f.vn(rv).get_offset())
    {
        return Some(u);
    }
    if f.vn(rv).is_constant()
        && let Some(u) = usage_at(f.vn(rv).get_offset())
    {
        return Some(u);
    }
    let dop = f.op(f.vn(rv).get_def()?);
    if dop.code() != OpCode::Load {
        return None;
    }
    let addr_vn = root(f, dop.get_in(1));
    let ua = if f
        .vn(addr_vn)
        .get_space()
        .is_some_and(|s| s.get_name() == "ram")
        || f.vn(addr_vn).is_constant()
    {
        f.vn(addr_vn).get_offset()
    } else {
        return None;
    };
    usage_at(ua)
}

/// Resolves an RGCTX entry `(kind, data)` from `Load(rgctx_ptr + idx*ptr_size)`, supporting
/// `MethodInfo -> Il2CppClass -> rgctx`, direct `Il2CppClass -> rgctx`, `Usage::MethodSpec` /
/// `Usage::Method` / `Usage::Class` roots, and chained RGCTX lookups used by nested generic
/// structs like `UniTask<T>+Awaiter`.
fn resolve_rgctx_entry(
    f: &Funcdata,
    rt: &Runtime,
    v: VarnodeId,
    class_rgctx: &[(i32, u32)],
    static_fields_off: i64,
    depth: usize,
) -> Option<(i32, u32)> {
    if depth > 3 {
        return None;
    }
    let rv = peel_class_init(f, rt, v);
    let load_op = f.op(f.vn(rv).get_def()?);
    if load_op.code() != OpCode::Load {
        return None;
    }
    let ptr_size = rt.image.pointer_size() as i64;
    let (rgctx_base, byte_off) = split_ptr_offset(f, load_op.get_in(1));
    if byte_off < 0 || byte_off % ptr_size != 0 {
        return None;
    }
    let idx = (byte_off / ptr_size) as usize;
    let rgctx_load = f.op(f.vn(peel_class_init(f, rt, rgctx_base)).get_def()?);
    if rgctx_load.code() != OpCode::Load {
        return None;
    }
    let (klass_vn, klass_off) = split_ptr_offset(f, rgctx_load.get_in(1));
    if klass_off != static_fields_off + ptr_size {
        return None;
    }
    let klass_root = peel_class_init(f, rt, klass_vn);
    // Direct `Usage::Class(t) -> rgctx_data[idx]`.
    if let Some(Usage::Class(t)) = usage_from_vn(f, rt, klass_root) {
        let owner = match rt.registration.ty(t) {
            Ty::Def { def, .. } | Ty::GenericInst { def, .. } => def,
            _ => return None,
        };
        let owner_rgctx = rgctx_for_type_def(rt, owner)?;
        return owner_rgctx.get(idx).copied();
    }
    let klass_def = f.op(f.vn(klass_root).get_def()?);
    if klass_def.code() != OpCode::Load {
        return None;
    }
    let (mi_vn, mi_off) = split_ptr_offset(f, klass_def.get_in(1));
    let expected_klass = if rt.image.is_32bit() {
        if rt.metadata.version >= 29 {
            0x10
        } else {
            0x0c
        }
    } else if rt.metadata.version >= 29 {
        0x20
    } else {
        0x18
    };
    if mi_off != expected_klass {
        return None;
    }
    let mi_root = peel_class_init(f, rt, mi_vn);
    if f.vn(mi_root).is_input() {
        return class_rgctx.get(idx).copied();
    }
    // Global `Usage::MethodSpec` / `Usage::Method` root (inlined generic struct method).
    match usage_from_vn(f, rt, mi_root) {
        Some(Usage::MethodSpec(spec_idx)) => {
            let sp = rt.registration.method_spec(spec_idx)?;
            let owner = rt.metadata.method(sp.method)?.declaring_type;
            let owner_rgctx = rgctx_for_type_def(rt, owner)?;
            return owner_rgctx.get(idx).copied();
        }
        Some(Usage::Method(m_idx)) => {
            let owner = rt.metadata.method(m_idx)?.declaring_type;
            let owner_rgctx = rgctx_for_type_def(rt, owner)?;
            return owner_rgctx.get(idx).copied();
        }
        _ => {}
    }
    // Chained RGCTX: `mi_root` itself is a `MethodSpec` loaded from an enclosing RGCTX.
    let (3, spec_idx) =
        resolve_rgctx_entry(f, rt, mi_root, class_rgctx, static_fields_off, depth + 1)?
    else {
        return None;
    };
    let sp = rt.registration.method_spec(spec_idx)?;
    let owner = rt.metadata.method(sp.method)?.declaring_type;
    let owner_rgctx = rgctx_for_type_def(rt, owner)?;
    owner_rgctx.get(idx).copied()
}

/// Resolves an interface `Il2CppClass*` varnode passed to `InterfaceInvokeSlowPath`
/// into its metadata `TypeDef` index, handling direct `Usage::Class` globals,
/// generic class RGCTX entries, and inlined `Usage::MethodSpec -> klass -> rgctx` lookups.
pub(crate) fn resolve_iface_def(
    f: &Funcdata,
    rt: &Runtime,
    iface_vn: VarnodeId,
    class_rgctx: &[(i32, u32)],
    static_fields_off: i64,
) -> Option<u32> {
    if let Some(Usage::Class(t)) = usage_from_vn(f, rt, iface_vn) {
        return match rt.registration.ty(t) {
            Ty::Def { def, .. } | Ty::GenericInst { def, .. } => Some(def),
            _ => None,
        };
    }
    // Path B: generic class RGCTX entry `(2, type_index)` -> `Usage::Class(t)`.
    if let Some((2, t)) = resolve_rgctx_entry(f, rt, iface_vn, class_rgctx, static_fields_off, 0) {
        return match rt.registration.ty(t) {
            Ty::Def { def, .. } | Ty::GenericInst { def, .. } => Some(def),
            _ => None,
        };
    }
    None
}

/// Extracts a `GuardedIface` template from an instance method on a value type.
fn extract_guarded_iface(
    f: &Funcdata,
    arch: &Architecture,
    rt: &Runtime,
    owner_def: u32,
    owner_ty: &Ty,
    method: u32,
    class_rgctx: &[(i32, u32)],
    static_fields_off: i64,
) -> Option<ExtTemplate> {
    let m = rt.metadata.method(method)?;
    if m.flags & 0x10 != 0 || !rt.metadata.type_def(owner_def)?.is_value_type() {
        return None;
    }
    let class_args: &[Ty] = match owner_ty {
        Ty::GenericInst { args, .. } => args.as_slice(),
        _ => &[],
    };
    let by_block = ops_by_block(f);

    // Build basic-block successor map.
    let graph = f.block(f.get_basic_blocks());
    let mut succs: HashMap<i32, Vec<i32>> = HashMap::default();
    for i in 0..graph.get_size() {
        let bid = graph.get_block(i);
        let fb = f.block(bid);
        let bidx = fb.get_index();
        let outs: Vec<i32> = (0..fb.size_out())
            .map(|j| f.block(fb.get_out(j)).get_index())
            .collect();
        succs.insert(bidx, outs);
    }

    // Exactness pre-scan across all blocks:
    // - exactly 1 interface-invoke slow-path call (either `Helper::InterfaceInvokeSlowPath`
    //   or an unnamed 3-arg runtime lookup `(obj, iface_klass, const_slot)` matching `dispatch.rs`)
    // - exactly 1 `Callind`
    // - 0 other non-init / non-WriteBarrier `Call`s
    let mut slow_calls = Vec::new();
    let mut callinds = Vec::new();
    let mut all_stores: Vec<(i32, OpId)> = Vec::new();
    for (&b, ops) in &by_block {
        for &o in ops {
            let op = f.op(o);
            match op.code() {
                OpCode::Call => {
                    let tgt = target_of(f, op);
                    let h = rt.helper(tgt);
                    let is_slow_path = h == Some(Helper::InterfaceInvokeSlowPath)
                        || (h.is_none()
                            && !rt.methods.contains_key(&tgt)
                            && !rt.specs.contains_key(&tgt)
                            && op.num_input() == 4
                            && op.get_out().is_some()
                            && f.vn(root(f, op.get_in(3))).is_constant()
                            && resolve_iface_def(
                                f,
                                rt,
                                op.get_in(2),
                                class_rgctx,
                                static_fields_off,
                            )
                            .is_some());
                    if is_slow_path {
                        slow_calls.push((b, o));
                    } else if is_pure_init_call(f, rt, op) || h == Some(Helper::WriteBarrier) {
                        // Allowed pure init or GC write barrier.
                    } else {
                        return None;
                    }
                }
                OpCode::Callind => callinds.push((b, o)),
                OpCode::Store => all_stores.push((b, o)),
                OpCode::Branchind => return None,
                _ => {}
            }
        }
    }
    if slow_calls.len() != 1 || callinds.len() != 1 {
        return None;
    }
    let (_, slow_op_id) = slow_calls[0];
    let (ci_blk, ci_op_id) = callinds[0];
    let slow_op = f.op(slow_op_id);
    if slow_op.num_input() < 4 {
        return None;
    }
    let obj_vn = root(f, slow_op.get_in(1));
    let iface_vn = slow_op.get_in(2);
    let slot_vn = root(f, slow_op.get_in(3));
    if !f.vn(slot_vn).is_constant() {
        return None;
    }
    let slot = f.vn(slot_vn).get_offset() as i64;
    let iface_def = resolve_iface_def(f, rt, iface_vn, class_rgctx, static_fields_off)?;

    // Verify `obj_vn = Load(x0 + field_off)` -> `field_path`.
    let obj_def = f.op(f.vn(obj_vn).get_def()?);
    if obj_def.code() != OpCode::Load {
        return None;
    }
    let field_off = x0_offset(f, arch, obj_def.get_in(1))?;
    let field_path = field_path_at(rt, owner_ty, field_off, None)?;

    // Find the unique null-check `Cbranch` testing `obj_vn == 0` / `obj_vn != 0`.
    let mut null_checks = Vec::new();
    for (&b, ops) in &by_block {
        let Some(&last) = ops.last() else { continue };
        let cb = f.op(last);
        if cb.code() != OpCode::Cbranch {
            continue;
        }
        let cond = root(f, cb.get_in(1));
        let Some(cdef) = f.vn(cond).get_def() else {
            continue;
        };
        let cop = f.op(cdef);
        let is_eq = match cop.code() {
            OpCode::IntEqual => true,
            OpCode::IntNotequal => false,
            _ => continue,
        };
        let l = root(f, cop.get_in(0));
        let r = root(f, cop.get_in(1));
        let tests_obj = (l == obj_vn && f.vn(r).is_constant() && f.vn(r).get_offset() == 0)
            || (r == obj_vn && f.vn(l).is_constant() && f.vn(l).get_offset() == 0);
        if tests_obj {
            null_checks.push((b, is_eq ^ cb.is_boolean_flip()));
        }
    }
    if null_checks.len() != 1 {
        return None;
    }
    let (head_blk, taken_is_null) = null_checks[0];
    let head_succs = succs.get(&head_blk)?;
    if head_succs.len() != 2 {
        return None;
    }
    let (null_blk, nonnull_blk) = if taken_is_null {
        (head_succs[1], head_succs[0])
    } else {
        (head_succs[0], head_succs[1])
    };

    // Map public method parameters (0-based, excluding `this` in `x0`) to incoming registers.
    let mut param_tys: Vec<Ty> = Vec::new();
    let mut reg_to_param: HashMap<String, usize> = HashMap::default();
    let mut next_x = 1usize; // x0 is `this`
    let mut next_s = 0usize;
    for pi in 0..u32::from(m.parameter_count) {
        let p = rt.metadata.parameter(m.parameter_start + pi)?;
        let ptu = rt.registration.type_use(p.type_index);
        if ptu.by_ref {
            return None;
        }
        let pty = subst(&ptu.ty, class_args, &[]);
        match pty {
            Ty::Primitive(kind::R4) => {
                if next_s >= 8 {
                    return None;
                }
                reg_to_param.insert(format!("s{next_s}"), pi as usize);
                next_s += 1;
            }
            Ty::Primitive(kind::R8) => {
                if next_s >= 8 {
                    return None;
                }
                reg_to_param.insert(format!("d{next_s}"), pi as usize);
                next_s += 1;
            }
            _ => {
                if next_x >= 8 {
                    return None;
                }
                reg_to_param.insert(format!("x{next_x}"), pi as usize);
                reg_to_param.insert(format!("w{next_x}"), pi as usize);
                next_x += 1;
            }
        }
        param_tys.push(pty);
    }
    let param_idx_of = |v: VarnodeId| -> Option<usize> {
        let r = root(f, v);
        if !f.vn(r).is_input() {
            return None;
        }
        let rn = reg_name(f, arch, r)?;
        reg_to_param.get(&rn).copied()
    };

    // Compute blocks reachable from `ci_blk` (to distinguish post-merge `join` from `null_blk`).
    let mut from_ci: HashSet<i32> = HashSet::default();
    {
        let mut st = vec![ci_blk];
        while let Some(cur) = st.pop() {
            if from_ci.insert(cur)
                && let Some(outs) = succs.get(&cur)
            {
                st.extend(outs.iter().copied());
            }
        }
    }
    // Verify `nonnull_blk` reaches `ci_blk` cleanly.
    {
        let mut seen = HashSet::default();
        let mut st = vec![nonnull_blk];
        let mut reached_ci = false;
        while let Some(cur) = st.pop() {
            if cur == ci_blk {
                reached_ci = true;
                continue;
            }
            if seen.insert(cur)
                && let Some(outs) = succs.get(&cur)
            {
                st.extend(outs.iter().copied());
            }
        }
        if !reached_ci {
            return None;
        }
    }

    // Collect the `null_blk` exclusive branch blocks (stopping if we reach a `from_ci` join block).
    let mut null_branch_blocks: Vec<i32> = Vec::new();
    let mut null_join: Option<i32> = None;
    {
        let mut cur = null_blk;
        for _ in 0..6 {
            if from_ci.contains(&cur) {
                null_join = Some(cur);
                break;
            }
            if null_branch_blocks.contains(&cur) {
                return None;
            }
            null_branch_blocks.push(cur);
            let outs = succs.get(&cur).map(Vec::as_slice).unwrap_or(&[]);
            match outs {
                [] => break,
                [next] => cur = *next,
                _ => return None,
            }
        }
    }
    let null_set: HashSet<i32> = null_branch_blocks.iter().copied().collect();

    // Every `Store` in the function MUST lie exclusively inside `null_branch_blocks`
    // and there may be at most 1 store (e.g. `this.ex = exception` or `this.result = result`).
    if all_stores.len() > 1 {
        return None;
    }
    let mut null_store: Option<(FieldPath, usize)> = None;
    for &(sb, so) in &all_stores {
        if !null_set.contains(&sb) {
            return None;
        }
        let sop = f.op(so);
        let s_off = x0_offset(f, arch, sop.get_in(1))?;
        let p_idx = param_idx_of(sop.get_in(2))?;
        let s_path = field_path_at(rt, owner_ty, s_off, param_tys.get(p_idx))?;
        null_store = Some((s_path, p_idx));
    }

    // Inspect `Callind` arguments between `obj` (input 1) and trailing `MethodInfo*` (last).
    let ci_op = f.op(ci_op_id);
    if ci_op.num_input() < 3 {
        return None;
    }
    if root(f, ci_op.get_in(1)) != obj_vn {
        return None;
    }
    let mut extra_field_paths: Vec<FieldPath> = Vec::new();
    let mut extra_param_count = 0usize;
    for idx in 2..ci_op.num_input() - 1 {
        let av = root(f, ci_op.get_in(idx));
        if let Some(adef) = f.vn(av).get_def()
            && f.op(adef).code() == OpCode::Load
            && let Some(eoff) = x0_offset(f, arch, f.op(adef).get_in(1))
        {
            if extra_param_count != 0 {
                return None;
            }
            extra_field_paths.push(field_path_at(rt, owner_ty, eoff, None)?);
        } else if let Some(p_idx) = param_idx_of(av) {
            if p_idx != extra_param_count {
                return None;
            }
            extra_param_count += 1;
        } else {
            return None;
        }
    }
    if extra_param_count != usize::from(m.parameter_count) {
        return None;
    }

    // Classify return behavior.
    let ret_ty = subst(&rt.registration.ty(m.return_type), class_args, &[]);
    let mut returns_bool_ne_zero = false;
    let mut null_ret_const: Option<u64> = None;
    let mut null_ret_field_path: Option<FieldPath> = None;

    let mut handled_bool_ne_zero = false;
    if ret_ty == Ty::Primitive(kind::VOID) {
        if ci_op
            .get_out()
            .is_some_and(|o| !f.vn(o).descend().is_empty())
        {
            return None;
        }
    } else {
        if null_store.is_some() {
            return None;
        }
        let ci_out = ci_op.get_out()?;
        if ret_ty == Ty::Primitive(kind::BOOLEAN) {
            for &o in by_block.get(&ci_blk).map(Vec::as_slice).unwrap_or(&[]) {
                let op = f.op(o);
                if op.code() == OpCode::IntNotequal
                    && ((root(f, op.get_in(0)) == ci_out
                        && f.vn(root(f, op.get_in(1))).is_constant()
                        && f.vn(root(f, op.get_in(1))).get_offset() == 0)
                        || (root(f, op.get_in(1)) == ci_out
                            && f.vn(root(f, op.get_in(0))).is_constant()
                            && f.vn(root(f, op.get_in(0))).get_offset() == 0))
                {
                    returns_bool_ne_zero = true;
                }
            }
        }
        if returns_bool_ne_zero {
            handled_bool_ne_zero = true;
            // Locate the constant returned on the `null_branch_blocks` path.
            for &nb in &null_branch_blocks {
                for &o in by_block.get(&nb).map(Vec::as_slice).unwrap_or(&[]) {
                    let op = f.op(o);
                    if op.code() == OpCode::Copy
                        && let Some(out) = op.get_out()
                        && matches!(reg_name(f, arch, out).as_deref(), Some("w0" | "x0" | "r0"))
                        && f.vn(op.get_in(0)).is_constant()
                    {
                        null_ret_const = Some(f.vn(op.get_in(0)).get_offset());
                    } else if op.code() == OpCode::Return
                        && op.num_input() >= 2
                        && f.vn(root(f, op.get_in(1))).is_constant()
                    {
                        null_ret_const = Some(f.vn(root(f, op.get_in(1))).get_offset());
                    }
                }
            }
            if null_ret_const.is_none()
                && let Some(jb) = null_join
            {
                for &o in by_block.get(&jb).map(Vec::as_slice).unwrap_or(&[]) {
                    let op = f.op(o);
                    if op.code() == OpCode::Return && op.num_input() >= 2 {
                        let rv = root(f, op.get_in(1));
                        if let Some(d) = f.vn(rv).get_def()
                            && f.op(d).code() == OpCode::Multiequal
                        {
                            let mop = f.op(d);
                            for i in 0..mop.num_input() {
                                let inp = root(f, mop.get_in(i));
                                if f.vn(inp).is_constant() {
                                    null_ret_const = Some(f.vn(inp).get_offset());
                                }
                            }
                        }
                    }
                }
            }
            null_ret_const?;
        }
    }
    if ret_ty != Ty::Primitive(kind::VOID) && !handled_bool_ne_zero {
        // Non-void return (e.g. `UniTask<T>+Awaiter.GetResult()`, `UniTask.get_Status()`).
        let ci_out = ci_op.get_out()?;
        // Find the value returned on the `null_branch_blocks` path.
        let mut null_ret_vn: Option<VarnodeId> = None;
        if let Some(jb) = null_join {
            for &o in by_block.get(&jb).map(Vec::as_slice).unwrap_or(&[]) {
                let op = f.op(o);
                if op.code() == OpCode::Return && op.num_input() >= 2 {
                    let rv = root(f, op.get_in(1));
                    if let Some(d) = f.vn(rv).get_def()
                        && f.op(d).code() == OpCode::Multiequal
                    {
                        let mop = f.op(d);
                        let mut has_ci = false;
                        for i in 0..mop.num_input() {
                            let inp = root(f, mop.get_in(i));
                            if inp == root(f, ci_out) {
                                has_ci = true;
                            } else {
                                null_ret_vn = Some(inp);
                            }
                        }
                        if !has_ci {
                            return None;
                        }
                    }
                }
            }
        } else {
            for &nb in &null_branch_blocks {
                for &o in by_block.get(&nb).map(Vec::as_slice).unwrap_or(&[]) {
                    let op = f.op(o);
                    if op.code() == OpCode::Return && op.num_input() >= 2 {
                        null_ret_vn = Some(root(f, op.get_in(1)));
                    }
                }
            }
        }
        let nrv = null_ret_vn?;
        if f.vn(nrv).is_constant() {
            null_ret_const = Some(f.vn(nrv).get_offset());
        } else if let Some(d) = f.vn(nrv).get_def()
            && f.op(d).code() == OpCode::Load
            && let Some(roff) = x0_offset(f, arch, f.op(d).get_in(1))
        {
            null_ret_field_path = Some(field_path_at(rt, owner_ty, roff, Some(&ret_ty))?);
        } else {
            return None;
        }
    }

    Some(ExtTemplate {
        method,
        body: ExtBody::GuardedIface {
            field_path,
            iface_def,
            slot,
            extra_field_paths,
            extra_param_count,
            null_store,
            returns_bool_ne_zero,
            null_ret_const,
            null_ret_field_path,
        },
    })
}

/// Extracts an `ExtTemplate` from one canonical external method's Ghidra p-code.
#[allow(clippy::too_many_arguments)]
pub fn extract(
    f: &Funcdata,
    arch: &Architecture,
    rt: &Runtime,
    owner_def: u32,
    owner_ty: &Ty,
    method: u32,
    class_rgctx: &[(i32, u32)],
    static_fields_off: i64,
) -> Option<ExtTemplate> {
    if let Some(t) = extract_wrapper_call(f, arch, rt, owner_def, method) {
        return Some(t);
    }
    if let Some(t) = extract_throw_guard(f, arch, rt, owner_def, method) {
        return Some(t);
    }
    extract_guarded_iface(
        f,
        arch,
        rt,
        owner_def,
        owner_ty,
        method,
        class_rgctx,
        static_fields_off,
    )
}
