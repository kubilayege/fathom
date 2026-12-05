//! Tier-2 matching of outlined copies of managed methods.
//!
//! `inline_copies.rs` matches an outlined `IL2CPP_MANAGED_FORCE_INLINE` copy
//! to its canonical body by comparing normalized instruction words. That
//! fails when the copy was register-allocated or scheduled differently, or
//! reaches its metadata through `adrp + add` instead of the GOT: Bee Colony's
//! and Gift Sort's copies of `AsyncUniTaskVoidMethodBuilder.SetException` and
//! Cube Blast's copy of `AsyncUniTaskMethodBuilder.get_Task`.
//!
//! Here both functions are analysed by Ghidra under the canonical method's
//! prototype and reduced to a semantic signature: the CFG numbered in a
//! layout-independent order (successors ordered by the normalized branch
//! condition, not by address or Clang's branch polarity), and per block the
//! ordered side effects (calls, indirect calls, stores, returns, global
//! writes) with each input hashed as an expression tree. Expression hashing
//! is invariant to register names, instruction order between side effects,
//! GOT indirection (`*GOT == &usage`), and per-TU lazy-init flags (branches
//! on those flags are skipped as one shape). Loads are tied to the block and
//! the number of side effects before them, so a read cannot move across a
//! call or store without changing the signature. Only equal signatures
//! match; any shape the signature cannot express (switches, unreachable
//! layouts) makes no signature, failing closed.

use super::runtime::{Helper, Runtime};
use fathom_cil::det::{HashMap, HashSet};
use ghidra_decompiler::funcdata::Funcdata;
use ghidra_decompiler::op::{OpId, PcodeOp};
use ghidra_decompiler::opcodes::OpCode;
use ghidra_decompiler::varnode::VarnodeId;
use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};

fn h<T: Hash>(t: T) -> u64 {
    let mut s = DefaultHasher::new();
    t.hash(&mut s);
    s.finish()
}

/// Where an op sits: its block's layout-independent number and how many
/// side effects of that block come before it.
#[derive(Clone, Copy)]
struct Pos {
    block: usize,
    effects_before: usize,
}

struct Signer<'a> {
    f: &'a Funcdata,
    rt: &'a Runtime<'a>,
    pos: HashMap<OpId, Pos>,
    memo: HashMap<VarnodeId, u64>,
    active: HashSet<VarnodeId>,
}

fn space_name(f: &Funcdata, v: VarnodeId) -> String {
    f.vn(v)
        .get_space()
        .map_or(String::new(), |s| s.get_name().to_string())
}

fn target_of(f: &Funcdata, op: &PcodeOp) -> Option<u64> {
    let v = f.vn(op.get_in(0));
    if v.get_space().is_some_and(|s| s.get_name() == "fspec") {
        let id = ghidra_decompiler::fspec::FuncCallSpecs::get_fspec_from_const(v.get_addr());
        return Some(f.call_spec(id).get_entry_address().get_offset());
    }
    None
}

fn commutative(code: OpCode) -> bool {
    matches!(
        code,
        OpCode::IntAdd
            | OpCode::IntMult
            | OpCode::IntAnd
            | OpCode::IntOr
            | OpCode::IntXor
            | OpCode::IntEqual
            | OpCode::IntNotequal
            | OpCode::BoolAnd
            | OpCode::BoolOr
            | OpCode::BoolXor
            | OpCode::FloatAdd
            | OpCode::FloatMult
            | OpCode::FloatEqual
            | OpCode::FloatNotequal
    )
}

impl Signer<'_> {
    /// A constant: a metadata usage variable's address stands for the usage
    /// (the GOT and `adrp + add` both reach it), anything else for itself.
    fn constant(&self, c: u64, size: i32) -> u64 {
        match self.rt.usage(c) {
            Some(u) => h(("usage", u)),
            None => h(("const", c, size)),
        }
    }

    /// Whether `v` is computed only from one-byte globals and constants (a
    /// per-translation-unit `s_Il2CppMethodInitialized` flag test).
    fn flag_only(&self, v: VarnodeId, depth: u32, saw_flag: &mut bool) -> bool {
        if depth > 16 {
            return false;
        }
        let n = self.f.vn(v);
        if n.is_constant() {
            return true;
        }
        match n.get_def().map(|d| self.f.op(d)) {
            None => {
                let flag = space_name(self.f, v) == "ram" && n.get_size() == 1;
                *saw_flag |= flag;
                flag
            }
            Some(op) => match op.code() {
                OpCode::Indirect => self.flag_only(op.get_in(0), depth + 1, saw_flag),
                OpCode::Copy
                | OpCode::Cast
                | OpCode::IntZext
                | OpCode::IntAnd
                | OpCode::IntEqual
                | OpCode::IntNotequal
                | OpCode::BoolNegate
                | OpCode::Multiequal => {
                    (0..op.num_input()).all(|i| self.flag_only(op.get_in(i), depth + 1, saw_flag))
                }
                _ => false,
            },
        }
    }

    /// The address a free 8-byte global read holds when the global is a
    /// pointer fixed at load time (a GOT entry), not a metadata usage
    /// variable the runtime fills in.
    fn got_entry(&self, v: VarnodeId) -> Option<u64> {
        let n = self.f.vn(v);
        if space_name(self.f, v) != "ram"
            || n.get_size() != 8
            || self.rt.usage(n.get_offset()).is_some()
        {
            return None;
        }
        self.rt.image.pointer(n.get_offset())
    }

    /// The fixed address `v` holds: a constant, or a GOT entry's target.
    fn static_address(&self, v: VarnodeId, depth: u32) -> Option<u64> {
        if depth > 16 {
            return None;
        }
        let n = self.f.vn(v);
        if n.is_constant() {
            return Some(n.get_offset());
        }
        match n.get_def().map(|d| self.f.op(d)) {
            None => self.got_entry(v),
            Some(op) => match op.code() {
                OpCode::Copy | OpCode::Cast | OpCode::Indirect => {
                    self.static_address(op.get_in(0), depth + 1)
                }
                OpCode::Multiequal => {
                    let first = self.static_address(op.get_in(0), depth + 1)?;
                    (1..op.num_input())
                        .all(|i| self.static_address(op.get_in(i), depth + 1) == Some(first))
                        .then_some(first)
                }
                _ => None,
            },
        }
    }

    fn value(&mut self, v: VarnodeId, depth: u32) -> u64 {
        if let Some(&x) = self.memo.get(&v) {
            return x;
        }
        let size = self.f.vn(v).get_size();
        if depth > 48 {
            return h(("deep", size));
        }
        if !self.active.insert(v) {
            return h(("cycle", size));
        }
        let r = self.compute(v, depth);
        self.active.remove(&v);
        self.memo.insert(v, r);
        r
    }

    fn compute(&mut self, v: VarnodeId, depth: u32) -> u64 {
        let f = self.f;
        let n = f.vn(v);
        let size = n.get_size();
        if n.is_constant() {
            return self.constant(n.get_offset(), size);
        }
        let Some(def) = n.get_def() else {
            let space = space_name(f, v);
            let at = n.get_offset();
            if space == "ram" {
                // A GOT entry holds the address it points at.
                if let Some(p) = self.got_entry(v) {
                    return self.constant(p, 8);
                }
                return h(("mem", self.constant(at, 8), size));
            }
            return h(("in", space, at, size));
        };
        let op = f.op(def);
        match op.code() {
            OpCode::Copy | OpCode::Cast | OpCode::Indirect => self.value(op.get_in(0), depth + 1),
            OpCode::Multiequal => {
                let mut ins: Vec<u64> = (0..op.num_input())
                    .map(|i| self.value(op.get_in(i), depth + 1))
                    .collect();
                ins.sort_unstable();
                ins.dedup();
                if ins.len() == 1 {
                    return ins[0];
                }
                let block = self.pos.get(&def).map_or(usize::MAX, |p| p.block);
                h(("phi", size, block, ins))
            }
            OpCode::Load => {
                // A read of a fixed global reads the same thing as Ghidra's
                // direct `ram` varnode for it (copies reach the global by
                // `adrp + add`, canonical code through the GOT).
                if let Some(at) = self.static_address(op.get_in(1), 0) {
                    return h(("mem", self.constant(at, 8), size));
                }
                let ptr = self.value(op.get_in(1), depth + 1);
                let p = self.pos.get(&def).copied();
                h(("load", size, ptr, p.map(|p| (p.block, p.effects_before))))
            }
            OpCode::Call | OpCode::Callind | OpCode::Callother => {
                let p = self.pos.get(&def).copied();
                h(("result", size, p.map(|p| (p.block, p.effects_before))))
            }
            code => {
                let mut ins: Vec<u64> = (0..op.num_input())
                    .map(|i| self.value(op.get_in(i), depth + 1))
                    .collect();
                if commutative(code) {
                    ins.sort_unstable();
                }
                h(("op", code, size, ins))
            }
        }
    }

    /// The hash of an effect op, or `None` when it is not an effect.
    fn effect(&mut self, o: OpId) -> Option<u64> {
        let f = self.f;
        let op = f.op(o);
        match op.code() {
            OpCode::Call => {
                let target = target_of(f, op)?;
                // Lazy metadata initialization has no managed meaning and
                // differs between copies.
                if matches!(
                    self.rt.helper(target),
                    Some(Helper::MetadataInit | Helper::MetadataInitInline)
                ) {
                    return None;
                }
                // The trailing MethodInfo of a managed callee: copies pass
                // null where the canonical body passes whatever x1 holds.
                // Not of shared generic code, which the MethodInfo tells
                // which instance it runs as.
                let managed =
                    self.rt.methods.contains_key(&target) && !self.rt.specs.contains_key(&target);
                let end = if managed {
                    op.num_input().saturating_sub(1).max(1)
                } else {
                    op.num_input()
                };
                let ins: Vec<u64> = (1..end).map(|i| self.value(op.get_in(i), 0)).collect();
                Some(h(("call", target, ins)))
            }
            OpCode::Callind => {
                let ins: Vec<u64> = (0..op.num_input())
                    .map(|i| self.value(op.get_in(i), 0))
                    .collect();
                Some(h(("callind", ins)))
            }
            OpCode::Callother => {
                if op.get_out().is_some() {
                    return None;
                }
                let ins: Vec<u64> = (0..op.num_input())
                    .map(|i| self.value(op.get_in(i), 0))
                    .collect();
                Some(h(("callother", ins)))
            }
            OpCode::Store => {
                let ptr = self.value(op.get_in(1), 0);
                let val = self.value(op.get_in(2), 0);
                Some(h(("store", f.vn(op.get_in(2)).get_size(), ptr, val)))
            }
            OpCode::Return => {
                let ins: Vec<u64> = (1..op.num_input())
                    .map(|i| self.value(op.get_in(i), 0))
                    .collect();
                Some(h(("return", ins)))
            }
            OpCode::Indirect | OpCode::Multiequal => None,
            _ => {
                // A direct write of a global (not a lazy-init flag, not the
                // copy back of a global's own value at a return).
                let out = op.get_out()?;
                let ov = f.vn(out);
                if space_name(f, out) != "ram" || ov.get_size() == 1 {
                    return None;
                }
                if op.code() == OpCode::Copy {
                    let iv = f.vn(op.get_in(0));
                    if !iv.is_constant()
                        && space_name(f, op.get_in(0)) == "ram"
                        && iv.get_offset() == ov.get_offset()
                        && iv.get_size() == ov.get_size()
                    {
                        return None;
                    }
                }
                let val = self.value(op.get_in(0), 0);
                Some(h((
                    "global",
                    self.constant(ov.get_offset(), 8),
                    ov.get_size(),
                    op.code(),
                    val,
                )))
            }
        }
    }

    /// The normalized condition of a `Cbranch` and whether the branch's
    /// out(1) edge is taken when the normalized condition holds.
    fn condition(&mut self, cb: &PcodeOp) -> (u64, bool) {
        let f = self.f;
        // out(1) is taken when the raw condition XOR the flip holds.
        let mut out1_when_true = !cb.is_boolean_flip();
        let mut c = cb.get_in(1);
        loop {
            match f.vn(c).get_def().map(|d| f.op(d)) {
                Some(op) if op.code() == OpCode::BoolNegate => {
                    out1_when_true = !out1_when_true;
                    c = op.get_in(0);
                }
                Some(op) if matches!(op.code(), OpCode::Copy | OpCode::Cast) => c = op.get_in(0),
                _ => break,
            }
        }
        let mut saw_flag = false;
        if self.flag_only(c, 0, &mut saw_flag) && saw_flag {
            // Lazy-init flag tests differ in form between copies
            // (`tbnz w, #0` vs `cbnz w`); both skip the init when the flag
            // is set. Normalize to "flag clear" by the zero comparison.
            if let Some(op) = f.vn(c).get_def().map(|d| f.op(d))
                && matches!(op.code(), OpCode::IntEqual | OpCode::IntNotequal)
            {
                let ne = op.code() == OpCode::IntNotequal;
                return (h("initflag"), out1_when_true ^ ne);
            }
            return (h(("initflag-raw", self.value(c, 0))), out1_when_true);
        }
        if let Some(op) = f.vn(c).get_def().map(|d| f.op(d))
            && op.code() == OpCode::IntNotequal
        {
            let mut ins = [self.value(op.get_in(0), 0), self.value(op.get_in(1), 0)];
            ins.sort_unstable();
            return (h(("op", OpCode::IntEqual, ins)), !out1_when_true);
        }
        (self.value(c, 0), out1_when_true)
    }
}

/// The semantic signature of an analysed function, or `None` when it has a
/// shape the signature does not express.
pub fn signature(f: &Funcdata, rt: &Runtime) -> Option<Vec<u64>> {
    let graph = f.block(f.get_basic_blocks());
    let count = graph.get_size();
    if count == 0 || count > 64 {
        return None;
    }
    let blocks: Vec<_> = (0..count).map(|i| graph.get_block(i)).collect();
    let index_of: HashMap<i32, usize> = blocks
        .iter()
        .enumerate()
        .map(|(i, &b)| (f.block(b).get_index(), i))
        .collect();
    let by_block = super::dump::ops_by_block(f);
    let ops_of = |i: usize| -> Vec<OpId> {
        by_block
            .get(&f.block(blocks[i]).get_index())
            .cloned()
            .unwrap_or_default()
    };
    let mut signer = Signer {
        f,
        rt,
        pos: HashMap::default(),
        memo: HashMap::default(),
        active: HashSet::default(),
    };

    // Successors of each block in raw order, and for a two-way branch
    // whether out(1) is taken when its normalized condition holds (the
    // polarity depends only on the branch's own form, not on positions).
    let mut succs: Vec<Vec<usize>> = Vec::with_capacity(count as usize);
    let mut polarity: Vec<Option<bool>> = Vec::with_capacity(count as usize);
    for i in 0..count as usize {
        let fb = f.block(blocks[i]);
        let outs: Vec<usize> = (0..fb.size_out())
            .map(|j| index_of.get(&f.block(fb.get_out(j)).get_index()).copied())
            .collect::<Option<_>>()?;
        match outs.len() {
            0 | 1 => polarity.push(None),
            2 => {
                let cb = ops_of(i)
                    .last()
                    .map(|&o| f.op(o))
                    .filter(|o| o.code() == OpCode::Cbranch)?;
                polarity.push(Some(signer.condition(cb).1));
            }
            _ => return None,
        }
        succs.push(outs);
    }
    signer.memo.clear();
    // Successors with the condition-holds one first.
    let ordered = |i: usize| -> Vec<usize> {
        match polarity[i] {
            Some(true) => vec![succs[i][1], succs[i][0]],
            _ => succs[i].clone(),
        }
    };
    // Number blocks depth-first from the entry, condition-holds first.
    let entry = 0usize;
    let mut number = vec![usize::MAX; count as usize];
    let mut order = Vec::new();
    let mut stack = vec![entry];
    while let Some(b) = stack.pop() {
        if number[b] != usize::MAX {
            continue;
        }
        number[b] = order.len();
        order.push(b);
        for s in ordered(b).into_iter().rev() {
            if number[s] == usize::MAX {
                stack.push(s);
            }
        }
    }
    if order.len() != count as usize {
        return None;
    }

    // Positions of every op.
    for &b in &order {
        let mut effects = 0;
        for o in ops_of(b) {
            signer.pos.insert(
                o,
                Pos {
                    block: number[b],
                    effects_before: effects,
                },
            );
            if is_effect_shape(f, rt, f.op(o)) {
                effects += 1;
            }
        }
    }

    let mut out = Vec::with_capacity(order.len());
    for &b in &order {
        let succ_numbers: Vec<usize> = ordered(b).into_iter().map(|s| number[s]).collect();
        let cond = if polarity[b].is_some() {
            let cb = f.op(*ops_of(b).last()?);
            Some(signer.condition(cb).0)
        } else {
            None
        };
        let mut effects = Vec::new();
        for o in ops_of(b) {
            if let Some(e) = signer.effect(o) {
                effects.push(e);
            }
        }
        out.push(h(("block", succ_numbers, cond, effects)));
    }
    Some(out)
}

/// Whether an op counts as a side effect for load positions (the same ops
/// `Signer::effect` hashes, without hashing them).
fn is_effect_shape(f: &Funcdata, rt: &Runtime, op: &PcodeOp) -> bool {
    match op.code() {
        OpCode::Call => target_of(f, op).is_some_and(|t| {
            !matches!(
                rt.helper(t),
                Some(Helper::MetadataInit | Helper::MetadataInitInline)
            )
        }),
        OpCode::Callind | OpCode::Store | OpCode::Return => true,
        OpCode::Callother => op.get_out().is_none(),
        _ => false,
    }
}
