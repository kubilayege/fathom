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

/// The function's alive ops by block, in order, where each op is, and each
/// block's predecessors.
pub(super) struct BlockOps {
    pub(super) by_block: std::collections::BTreeMap<i32, Vec<OpId>>,
    at: HashMap<OpId, (i32, usize)>,
    preds: HashMap<i32, Vec<i32>>,
    entry: i32,
    /// `Translator::ops_between`, by the two blocks.
    between: std::cell::RefCell<HashMap<(i32, i32), Option<std::rc::Rc<[OpId]>>>>,
}

impl BlockOps {
    /// The block and position of op `o`.
    pub(super) fn at(&self, o: OpId) -> Option<(i32, usize)> {
        self.at.get(&o).copied()
    }
}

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
    /// Masked integer/bool bytes (`inner & mask`), of this byte width.
    Masked {
        inner: Box<Part>,
        mask: u64,
        size: i64,
    },
    /// A byte sub-range (`(value >> (8 * offset)) & mask`) extracted from a
    /// `Sem::Value` integer varnode (e.g. a `csel`-packed small struct).
    Slice {
        value: VarnodeId,
        offset: i64,
        size: i64,
    },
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

/// The ops one query has asked [`Translator::is_effective_stack_self_view`]
/// about, with the answers. An answer depends on the ops between a copy and
/// its use, so without them the work doubles with every view on the way.
#[derive(Default)]
pub(super) struct Views(HashMap<OpId, bool>);

impl Views {
    /// The answer about `o`, which `find` works out the first time. Asked
    /// again while it does, `o` is not known to be a view.
    fn ask(&mut self, o: OpId, find: impl FnOnce(&mut Self) -> R<bool>) -> R<bool> {
        if let Some(&known) = self.0.get(&o) {
            return Ok(known);
        }
        self.0.insert(o, false);
        let found = find(self)?;
        self.0.insert(o, found);
        Ok(found)
    }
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
                Some(d) if matches!(d.code(), OpCode::Call | OpCode::Callind | OpCode::Load) => {
                    self.ty(v)?
                }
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

    /// Whether signed stack offset `offset` lies inside a contested stack byte
    /// range reused by incompatible struct types across lifetimes.
    pub(super) fn is_contested_stack_offset(&self, offset: u64) -> bool {
        let off = offset as i64;
        self.contested_ranges
            .iter()
            .any(|&(s, e)| off >= s && off < e)
    }

    /// The struct kept in `map` that covers `offset`: (its start, its type).
    pub(super) fn slot_in_map(
        &self,
        map: &std::collections::BTreeMap<u64, Ty>,
        offset: u64,
    ) -> Option<(u64, Ty)> {
        let (&start, ty) = map.range(..=offset).next_back()?;
        let size = self.size_of(ty) as u64;
        (offset.wrapping_sub(start) < size).then(|| (start, ty.clone()))
    }

    /// The struct kept in the stack slot that covers `offset` at the current
    /// op: (its start, its type).
    pub(super) fn struct_slot_at(&self, offset: u64) -> Option<(u64, Ty)> {
        if let Some(op) = self.current
            && let Some(map) = self.op_struct_slots.get(&op)
            && let Some(found) = self.slot_in_map(map, offset)
        {
            return Some(found);
        }
        if self.is_contested_stack_offset(offset) {
            return None;
        }
        self.slot_in_map(&self.struct_slots, offset)
    }

    /// The struct kept in the stack slot that covers stack varnode `v`: (its
    /// start, its type), honoring per-lifetime typing for contested slots.
    pub(super) fn struct_slot_for_vn(&self, v: VarnodeId) -> Option<(u64, Ty)> {
        if let Some(found) = self.vn_struct_slots.get(&v) {
            return Some(found.clone());
        }
        let off = self.f.vn(v).get_offset();
        if self.is_contested_stack_offset(off) {
            return None;
        }
        self.slot_in_map(&self.struct_slots, off)
    }

    /// The local that a struct of type `ty` kept on the stack at `start` lives
    /// in. Keyed by `(start, ty)` so reused stack slots get distinct locals.
    pub(super) fn struct_slot_local(&mut self, start: u64, ty: &Ty) -> u16 {
        let key = (start, ty.clone());
        if let Some(&l) = self.struct_slot_locals.get(&key) {
            return l;
        }
        let sig = self.sig_of(ty);
        self.locals.push(sig);
        let l = (self.locals.len() - 1) as u16;
        self.struct_slot_locals.insert(key, l);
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
        let mut memo = HashMap::default();
        let mut hit_cycle = false;
        self.part_rec(v, offset, size, &mut memo, &mut hit_cycle)
    }

    fn part_rec(
        &mut self,
        v: VarnodeId,
        offset: i64,
        size: i64,
        memo: &mut HashMap<(VarnodeId, i64, i64), Option<Part>>,
        hit_cycle: &mut bool,
    ) -> R<Option<Part>> {
        let key = (v, offset, size);
        if let Some(cached) = memo.get(&key) {
            return Ok(cached.clone());
        }
        self.within_budget()?;
        let mut sub_cycle = false;
        let result = self.part_inner(v, offset, size, memo, &mut sub_cycle)?;
        if !sub_cycle {
            memo.insert(key, result.clone());
        } else {
            *hit_cycle = true;
        }
        Ok(result)
    }

    fn part_inner(
        &mut self,
        v: VarnodeId,
        offset: i64,
        size: i64,
        memo: &mut HashMap<(VarnodeId, i64, i64), Option<Part>>,
        hit_cycle: &mut bool,
    ) -> R<Option<Part>> {
        let n = self.f.vn(v);
        let width = i64::from(n.get_size());
        if offset < 0 || size <= 0 || offset + size > width {
            return Ok(None);
        }
        if offset == 0 && size == width && self.snaps.contains_key(&v) {
            return Ok(Some(Part::Value(v)));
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
            && let Some((start, ty)) = self.struct_slot_for_vn(v)
        {
            // The slot's bytes are read where the current op is: they must
            // still be the ones `v` was when a copy of them is what is used.
            let read_lo = n.get_offset().wrapping_add(offset as u64) as i64;
            let read_hi = read_lo.wrapping_add(size);
            if !self.slot_range_still_holds(v, read_lo, read_hi, &mut Views::default())? {
                return Ok(None);
            }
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
        if let Some((local, st)) = self.kept_struct(v)
            && !matches!(self.sem(v)?, Sem::Wide(_))
        {
            let ty = st.clone();
            return Ok(self.leaf(Place::Local { local, ty }, &st, offset, size));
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
                    return self.part_rec(op.get_in(0), offset, size, memo, hit_cycle);
                }
                {
                    let mut inner = v;
                    for _ in 0..4 {
                        let Some(op) = self.def(inner) else { break };
                        if matches!(op.code(), OpCode::Copy | OpCode::Cast) {
                            inner = op.get_in(0);
                        } else {
                            break;
                        }
                    }
                    if inner != v
                        && self.space(inner) == "stack"
                        && self.f.vn(inner).get_size() == n.get_size()
                        && self.struct_slot_for_vn(inner).is_some()
                        && let Some(p) = self.part_rec(inner, offset, size, memo, hit_cycle)?
                    {
                        return Ok(Some(p));
                    }
                }
                if offset == 0 && size == width {
                    return Ok(Some(Part::Value(v)));
                }
                if offset == 0
                    && let Some(op) = self.def(v)
                    && op.code() == OpCode::Load
                    && let Sem::PlaceAddr(t) = self.sem(op.get_in(1))?
                    && size == self.size_of(&t)
                {
                    return Ok(Some(Part::Value(v)));
                }
            }
            Sem::Packed => {}
            Sem::Ignore => return Ok(None),
            // A string literal, an address: whole, as it loads.
            _ => {
                return Ok((offset == 0 && size == width).then_some(Part::Value(v)));
            }
        }
        let Some(op) = self.def(v) else {
            return self.scalar_slice_part(v, offset, size);
        };
        if let Some(p) = self.part_of_op_rec(op, offset, size, memo, hit_cycle)? {
            return Ok(Some(p));
        }
        self.scalar_slice_part(v, offset, size)
    }

    /// Fallback byte-slice extraction from a plain integer `Sem::Value` (such
    /// as a small struct of bools/enums packed via `csel`/`csinc` into `w0`).
    fn scalar_slice_part(&mut self, v: VarnodeId, offset: i64, size: i64) -> R<Option<Part>> {
        let width = i64::from(self.f.vn(v).get_size());
        if !matches!(width, 2 | 4 | 8)
            || !matches!(size, 1 | 2 | 4)
            || offset < 0
            || offset + size > width
            || (offset == 0 && size == width)
            || self.sem(v)? != Sem::Value
            || self.struct_value(v)?.is_some()
        {
            return Ok(None);
        }
        let vty = self.ty(v)?;
        if !self.is_zero_extendable_scalar(&vty) {
            return Ok(None);
        }
        Ok(Some(Part::Slice {
            value: v,
            offset,
            size,
        }))
    }

    pub(super) fn block_ops(&self) -> std::rc::Rc<BlockOps> {
        self.block_ops
            .get_or_init(|| {
                let by_block = crate::lift::dump::ops_by_block(self.f);
                let mut at = HashMap::default();
                for (&b, ops) in &by_block {
                    for (i, &o) in ops.iter().enumerate() {
                        at.insert(o, (b, i));
                    }
                }
                let mut preds: HashMap<i32, Vec<i32>> = HashMap::default();
                let graph = self.f.block(self.f.get_basic_blocks());
                let entry = self.f.block(graph.get_block(0)).get_index();
                for idx in 0..graph.get_size() {
                    let fb = self.f.block(graph.get_block(idx));
                    let bi = fb.get_index();
                    preds.entry(bi).or_default();
                    for k in 0..fb.size_out() {
                        let si = self.f.block(fb.get_out(k)).get_index();
                        let ps = preds.entry(si).or_default();
                        if !ps.contains(&bi) {
                            ps.push(bi);
                        }
                    }
                }
                std::rc::Rc::new(BlockOps {
                    by_block,
                    at,
                    preds,
                    entry,
                    between: Default::default(),
                })
            })
            .clone()
    }

    /// The ops that may write memory in the blocks on the paths from `db` to
    /// `cb` (neither included), or None if a path from the entry misses `db`.
    fn ops_between(&self, index: &BlockOps, db: i32, cb: i32) -> Option<std::rc::Rc<[OpId]>> {
        if let Some(known) = index.between.borrow().get(&(db, cb)) {
            return known.clone();
        }
        let find = || {
            let mut between: HashSet<i32> = HashSet::default();
            let mut work = vec![cb];
            while let Some(b) = work.pop() {
                if b == index.entry {
                    return None;
                }
                // A block nothing enters (a landing pad Ghidra did not
                // connect) is on no path from the entry.
                let Some(ps) = index.preds.get(&b).filter(|ps| !ps.is_empty()) else {
                    continue;
                };
                for &p in ps {
                    if p != db && p != cb && between.insert(p) {
                        if between.len() > 4096 {
                            return None;
                        }
                        work.push(p);
                    }
                }
            }
            let ops = between.iter().filter_map(|b| index.by_block.get(b));
            // What only sets a register or a temporary writes no memory.
            Some(
                ops.flatten()
                    .copied()
                    .filter(|&o| {
                        let op = self.op(o);
                        matches!(
                            op.code(),
                            OpCode::Store
                                | OpCode::Call
                                | OpCode::Callind
                                | OpCode::Callother
                                | OpCode::Indirect
                        ) || op.get_out().is_none_or(|v| self.space(v) == "stack")
                    })
                    .collect(),
            )
        };
        let found = find();
        index.between.borrow_mut().insert((db, cb), found.clone());
        found
    }

    /// Whether bytes `lo..hi` of stack varnode `v` are still what the slot
    /// holds at the current op. The current op reading `v` itself reads the
    /// slot's latest bytes (SSA); a copy of `v` used later (a register the
    /// code loaded the struct into, then stored) is the slot only when
    /// nothing on the way may have written those bytes since `v`: a write of
    /// them, or a call given their address.
    pub(super) fn slot_range_still_holds(
        &mut self,
        v: VarnodeId,
        lo: i64,
        hi: i64,
        seen: &mut Views,
    ) -> R<bool> {
        let Some(cur) = self.current else {
            return Ok(true);
        };
        let cur_op = self.op(cur);
        if (0..cur_op.num_input()).any(|i| cur_op.get_in(i) == v) {
            return Ok(true);
        }
        let index = self.block_ops();
        let Some(&(cb, cpos)) = index.at.get(&cur) else {
            return Ok(false);
        };
        let (db, from) = match self.f.vn(v).get_def() {
            Some(d) => {
                // What a call left in the slot is there from after the call,
                // which Ghidra orders after the pass-through.
                let mut d = d;
                let dop = self.f.op(d);
                if dop.code() == OpCode::Indirect && self.space(dop.get_in(1)) == "iop" {
                    let call = PcodeOp::get_op_from_const(self.f.vn(dop.get_in(1)).get_addr());
                    if index.at.get(&call).map(|c| c.0) == index.at.get(&d).map(|c| c.0) {
                        d = call;
                    }
                }
                let Some(&(db, dpos)) = index.at.get(&d) else {
                    return Ok(false);
                };
                (db, dpos + 1)
            }
            // The bytes the method was entered with.
            None => match index.by_block.keys().next() {
                Some(&entry) => (entry, 0),
                None => return Ok(false),
            },
        };
        let mut window: Vec<OpId> = Vec::new();
        let ops = |b: i32| index.by_block.get(&b).map(Vec::as_slice).unwrap_or(&[]);
        if db == cb {
            if from > cpos {
                return Ok(false);
            }
            window.extend_from_slice(&ops(cb)[from..cpos]);
        } else {
            let Some(between) = self.ops_between(&index, db, cb) else {
                return Ok(false);
            };
            window.extend_from_slice(ops(db).get(from..).unwrap_or(&[]));
            window.extend_from_slice(&between);
            window.extend_from_slice(&ops(cb)[..cpos]);
        }
        let saved = self.current;
        let mut holds = true;
        let mut open = Vec::new();
        for o in window {
            if self.open_run_ops.contains(&o) {
                open.push(o);
                continue;
            }
            if self.may_write_stack(o, lo, hi, seen)? {
                holds = false;
                break;
            }
        }
        self.current = saved;
        if holds {
            for o in open {
                if self.may_write_stack(o, lo, hi, seen)? {
                    self.open_run_reads.push((o, cur));
                }
            }
            self.current = saved;
        }
        Ok(holds)
    }

    /// Whether `o` is either a direct Ghidra stack self-view
    /// ([`Self::is_stack_self_view`]) or a `Subpiece`/`Copy`/`Cast` slicing a
    /// `unique` copy of the exact same unchanged stack bytes (how Ghidra
    /// re-slices SIMD register copies of a stack struct back onto its slot).
    pub(super) fn is_effective_stack_self_view(&mut self, o: OpId, seen: &mut Views) -> R<bool> {
        let op = self.op(o);
        if self.is_stack_self_view(op) {
            return Ok(true);
        }
        let Some(out) = op.get_out() else {
            return Ok(false);
        };
        if self.space(out) != "stack" {
            return Ok(false);
        }
        let (src, shift) = match op.code() {
            OpCode::Subpiece => match self.constant(op.get_in(1)) {
                Some(c) => (op.get_in(0), c),
                None => return Ok(false),
            },
            OpCode::Copy | OpCode::Cast => (op.get_in(0), 0),
            _ => return Ok(false),
        };
        if self.space(src) == "stack" {
            return Ok(false);
        }
        let mut base = src;
        for _ in 0..4 {
            match self.def(base) {
                Some(d) if matches!(d.code(), OpCode::Copy | OpCode::Cast) => {
                    base = d.get_in(0);
                }
                _ => break,
            }
        }
        if self.space(base) != "stack" {
            return Ok(false);
        }
        let out_off = self.f.vn(out).get_offset();
        let out_sz = i64::from(self.f.vn(out).get_size());
        if out_off != self.f.vn(base).get_offset().wrapping_add(shift)
            || shift as i64 + out_sz > i64::from(self.f.vn(base).get_size())
        {
            return Ok(false);
        }
        seen.ask(o, |seen| {
            let saved = self.current;
            self.current = Some(o);
            let lo = out_off as i64;
            let holds = self.slot_range_still_holds(base, lo, lo.wrapping_add(out_sz), seen);
            self.current = saved;
            holds
        })
    }

    /// Whether op `o` may write stack bytes `lo..hi`: its output is some of
    /// them (a merge is not a write, nor a call's pass-through unless the
    /// call may be what writes), it stores to them, or it is a call given
    /// their address.
    pub(super) fn may_write_stack(
        &mut self,
        o: OpId,
        lo: i64,
        hi: i64,
        seen: &mut Views,
    ) -> R<bool> {
        self.within_budget()?;
        let op = self.op(o);
        let code = op.code();
        let overlaps = |s: i64, e: i64| s < hi && lo < e;
        // Ghidra's views of the same bytes change none of them.
        if self.is_effective_stack_self_view(o, seen)? {
            return Ok(false);
        }
        // Where the IL writes: not at all for a dropped op, at a coalesced
        // write's last op (the whole struct), at a zeroing's first.
        if self.dropped.contains(&o) {
            return Ok(false);
        }
        if let Some(w) = self.struct_writes.get(&o) {
            let Some(w) = w else {
                return Ok(false);
            };
            if let Some((s, e)) = self.place_stack_range(&w.place) {
                return Ok(overlaps(s, e));
            }
            let mut root = &w.place;
            while let Place::Inner { outer, .. } = root {
                root = outer;
            }
            return Ok(matches!(root, Place::Slot { .. } | Place::Stack(_)));
        }
        if let Some(z) = self.zeroings.get(&o) {
            return Ok(match z {
                None => false,
                Some((start, ty)) => {
                    let s = *start as i64;
                    overlaps(s, s.wrapping_add(self.size_of(ty)))
                }
            });
        }
        if code == OpCode::Multiequal {
            return Ok(false);
        }
        if let Some(out) = op.get_out()
            && self.space(out) == "stack"
            && code != OpCode::Indirect
        {
            let s = self.f.vn(out).get_offset() as i64;
            if overlaps(s, s.wrapping_add(i64::from(self.f.vn(out).get_size()))) {
                return Ok(true);
            }
        }
        if code == OpCode::Indirect {
            // A store Ghidra folded into the pass-through is a write; the
            // call itself is judged where it is.
            if let Some(out) = op.get_out()
                && self.space(out) == "stack"
                && self.folded_stack_store(op)
            {
                let s = self.f.vn(out).get_offset() as i64;
                return Ok(overlaps(
                    s,
                    s.wrapping_add(i64::from(self.f.vn(out).get_size())),
                ));
            }
            return Ok(false);
        }
        self.current = Some(o);
        if code == OpCode::Store {
            let size = i64::from(self.f.vn(op.get_in(2)).get_size());
            return Ok(match self.addr_of(op.get_in(1))? {
                Some(Addr {
                    base: Base::Stack(slot),
                    offset,
                    index: None,
                }) => {
                    let s = slot.wrapping_add(offset as u64) as i64;
                    overlaps(s, s.wrapping_add(size))
                }
                Some(Addr {
                    base: Base::Stack(_),
                    ..
                }) => true,
                // An object, a static, what a `ref` parameter points to (the
                // caller's memory) or runtime data: not this frame.
                Some(_) => false,
                None => true,
            });
        }
        // A callee whose code only returns writes nothing (an empty
        // `Dispose` of a struct enumerator).
        if code == OpCode::Call
            && self.rt.image.u32_at(self.rt.unwrap(self.target(op))) == Some(0xd65f_03c0)
        {
            return Ok(false);
        }
        if matches!(code, OpCode::Call | OpCode::Callind) {
            for i in 1..op.num_input() {
                if let Some(a) = self.addr_of(op.get_in(i))?
                    && let Base::Stack(slot) = a.base
                {
                    if a.index.is_some() {
                        return Ok(true);
                    }
                    // The callee gets a `ref` to what is kept there: the
                    // struct the address is in, or the value of the type
                    // kept at it, and writes only that.
                    let at = slot.wrapping_add(a.offset as u64);
                    let (s, e) = match self.struct_slot_at(at) {
                        Some((start, ty)) => {
                            let s = start as i64;
                            (s, s.wrapping_add(self.size_of(&ty)))
                        }
                        None => {
                            let s = at as i64;
                            let size = self.stack_types.get(&at).map_or(1, |t| self.size_of(t));
                            (s, s.wrapping_add(size.max(1)))
                        }
                    };
                    if overlaps(s, e) {
                        return Ok(true);
                    }
                }
            }
        }
        Ok(false)
    }

    /// The field of a struct on the stack that ends in `low` and goes on in
    /// `high`, the bytes right after it.
    fn split_field(
        &mut self,
        low: VarnodeId,
        high: VarnodeId,
        offset: i64,
        size: i64,
    ) -> R<Option<Part>> {
        let at = self.f.vn(low).get_offset();
        let next = at.wrapping_add(self.f.vn(low).get_size() as u64);
        if self.space(low) != "stack"
            || self.space(high) != "stack"
            || self.f.vn(high).get_offset() != next
        {
            return Ok(None);
        }
        let slot = self.struct_slot_for_vn(low);
        let Some((start, ty)) = slot.filter(|s| self.struct_slot_for_vn(high).as_ref() == Some(s))
        else {
            return Ok(None);
        };
        let from = at as i64 + offset;
        let views = &mut Views::default();
        if !self.slot_range_still_holds(low, from, next as i64, views)?
            || !self.slot_range_still_holds(high, next as i64, from + size, views)?
        {
            return Ok(None);
        }
        let rel = at.wrapping_sub(start) as i64 + offset;
        let outer = Place::Slot {
            start,
            ty: ty.clone(),
        };
        Ok(self.leaf(outer, &ty, rel, size))
    }

    /// What bytes `offset..offset + size` of what `op` computes are.
    pub(super) fn part_of_op(&mut self, op: &PcodeOp, offset: i64, size: i64) -> R<Option<Part>> {
        let mut memo = HashMap::default();
        let mut hit_cycle = false;
        self.part_of_op_rec(op, offset, size, &mut memo, &mut hit_cycle)
    }

    fn part_of_op_rec(
        &mut self,
        op: &PcodeOp,
        offset: i64,
        size: i64,
        memo: &mut HashMap<(VarnodeId, i64, i64), Option<Part>>,
        hit_cycle: &mut bool,
    ) -> R<Option<Part>> {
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
            OpCode::Copy | OpCode::Cast => self.part_rec(a, offset, size, memo, hit_cycle)?,
            OpCode::Indirect if !self.f.vn(a).is_constant() => {
                self.part_rec(a, offset, size, memo, hit_cycle)?
            }
            OpCode::Subpiece => match self.constant(op.get_in(1)) {
                Some(c) => self.part_rec(a, offset + c as i64, size, memo, hit_cycle)?,
                None => None,
            },
            // (high, low)
            OpCode::Piece => {
                let low = op.get_in(1);
                let low_width = i64::from(self.f.vn(low).get_size());
                if offset + size <= low_width {
                    self.part_rec(low, offset, size, memo, hit_cycle)?
                } else if offset >= low_width {
                    self.part_rec(a, offset - low_width, size, memo, hit_cycle)?
                } else {
                    self.split_field(low, a, offset, size)?
                }
            }
            OpCode::IntZext => {
                if offset + size <= in_width {
                    self.part_rec(a, offset, size, memo, hit_cycle)?
                } else if offset >= in_width {
                    Some(Part::Const(0, size))
                } else {
                    None
                }
            }
            OpCode::IntRight => match shift(self) {
                Some(k) if offset + k + size <= in_width => {
                    self.part_rec(a, offset + k, size, memo, hit_cycle)?
                }
                Some(k) if offset + k >= in_width => Some(Part::Const(0, size)),
                _ => None,
            },
            // The bytes an arithmetic shift moves down; the ones it fills
            // with the sign are no field ([`Self::sign_extended_part`]).
            OpCode::IntSright => match shift(self) {
                Some(k) if offset + k + size <= in_width => {
                    self.part_rec(a, offset + k, size, memo, hit_cycle)?
                }
                _ => None,
            },
            OpCode::IntLeft => match shift(self) {
                Some(k) if offset >= k => self.part_rec(a, offset - k, size, memo, hit_cycle)?,
                Some(k) if offset + size <= k => Some(Part::Const(0, size)),
                _ => None,
            },
            // Pieces put together where the other side is zero.
            OpCode::IntOr | OpCode::IntXor | OpCode::IntAdd => {
                let Some(x) = self.part_rec(a, offset, size, memo, hit_cycle)? else {
                    return Ok(None);
                };
                let Some(y) = self.part_rec(op.get_in(1), offset, size, memo, hit_cycle)? else {
                    return Ok(None);
                };
                match (x, y) {
                    (Part::Const(0, _), y) => Some(y),
                    (x, Part::Const(0, _)) => Some(x),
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
                        self.part_rec(op.get_in(1), 0, size, memo, hit_cycle)?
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
                    let eff = bytes & want;
                    if eff == want {
                        self.part_rec(a, offset, size, memo, hit_cycle)?
                    } else if eff == 0 {
                        Some(Part::Const(0, size))
                    } else if let Some(inner) = self.part_rec(a, offset, size, memo, hit_cycle)? {
                        match inner {
                            Part::Const(c, s) => Some(Part::Const(c & eff, s)),
                            Part::Masked {
                                inner: inner2,
                                mask: m2,
                                size: s2,
                            } => {
                                let combined = m2 & eff;
                                if combined == 0 {
                                    Some(Part::Const(0, s2))
                                } else {
                                    Some(Part::Masked {
                                        inner: inner2,
                                        mask: combined,
                                        size: s2,
                                    })
                                }
                            }
                            other => {
                                let pty = self.part_ty(&other)?;
                                if self.is_zero_extendable_scalar(&pty) {
                                    if eff == 1
                                        && size == 1
                                        && pty == Some(Ty::Primitive(kind::BOOLEAN))
                                    {
                                        Some(other)
                                    } else {
                                        Some(Part::Masked {
                                            inner: Box::new(other),
                                            mask: eff,
                                            size,
                                        })
                                    }
                                } else {
                                    None
                                }
                            }
                        }
                    } else {
                        None
                    }
                }
                None => None,
            },
            OpCode::Multiequal if op.num_input() > 0 => {
                if !self.in_progress.insert(out) {
                    *hit_cycle = true;
                    return Ok(None);
                }
                let mut agreed: Option<Part> = None;
                let mut ok = true;
                for i in 0..op.num_input() {
                    let inp = op.get_in(i);
                    let p = match self.part_rec(inp, offset, size, memo, hit_cycle) {
                        Ok(p) => p,
                        Err(e) => {
                            self.in_progress.remove(&out);
                            return Err(e);
                        }
                    };
                    // A constant, or bytes a struct on the stack still has
                    // at the current op, whichever way control came.
                    let same = p.filter(|p| match p {
                        Part::Const(..) => true,
                        Part::Place(at) => {
                            self.current.is_some() && self.place_stack_range(at).is_some()
                        }
                        _ => false,
                    });
                    match (&agreed, same) {
                        (None, Some(p)) => agreed = Some(p),
                        (Some(prev), Some(p)) if *prev == p => {}
                        _ => {
                            ok = false;
                            break;
                        }
                    }
                }
                self.in_progress.remove(&out);
                if let Some(p) = ok.then_some(agreed).flatten() {
                    Some(p)
                } else if let Some(h) = self.key(out)
                    && let Some(&local) = self.local_of.get(&h)
                    && let Some(ty) = self.local_types.get(&local).cloned()
                    && self.is_struct(&ty)
                    && self.size_of(&ty) == i64::from(self.f.vn(out).get_size())
                {
                    self.leaf(
                        Place::Local {
                            local,
                            ty: ty.clone(),
                        },
                        &ty,
                        offset,
                        size,
                    )
                } else {
                    None
                }
            }
            _ => None,
        })
    }

    /// Whether every byte in `start..start + len` of `v` is provably zero.
    fn all_zero_bytes(&mut self, v: VarnodeId, start: i64, len: i64) -> R<bool> {
        for off in start..start + len {
            if !matches!(self.part(v, off, 1)?, Some(Part::Const(0, 1))) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether `ty` is an integer, bool, char, or enum scalar (not float,
    /// reference, or struct), safe to zero-extend as raw integer bytes.
    pub(super) fn is_zero_extendable_scalar(&self, ty: &Option<Ty>) -> bool {
        match ty {
            None => true,
            Some(Ty::Primitive(
                kind::BOOLEAN
                | kind::CHAR
                | kind::I1
                | kind::U1
                | kind::I2
                | kind::U2
                | kind::I4
                | kind::U4
                | kind::I8
                | kind::U8,
            )) => true,
            Some(Ty::Def { def, .. } | Ty::GenericInst { def, .. }) => {
                self.rt.metadata.type_def(*def).is_some_and(|d| d.is_enum())
            }
            _ => false,
        }
    }

    fn part_uses_in_progress(&self, p: &Part) -> bool {
        match p {
            Part::Value(u) | Part::Slice { value: u, .. } => self.in_progress.contains(u),
            Part::Masked { inner, .. } => self.part_uses_in_progress(inner),
            _ => false,
        }
    }

    /// A smaller scalar integer/bool field at byte offset 0 of `v` whose upper
    /// bytes are all zero (e.g. `IntAnd(packed, 0xff)` reading `Nullable.hasValue`
    /// or `IntRight(packed, 32)` reading the high 4-byte int of an 8-byte struct).
    /// Returns `(part, src_size, mask_bit0)`.
    pub(super) fn zero_extended_part(&mut self, v: VarnodeId) -> R<Option<(Part, i64, bool)>> {
        let width = i64::from(self.f.vn(v).get_size());
        if !matches!(width, 2 | 4 | 8) {
            return Ok(None);
        }
        for s in [4i64, 2, 1] {
            if s >= width {
                continue;
            }
            if !self.all_zero_bytes(v, s, width - s)? {
                continue;
            }
            if let Some(p) = self.part(v, 0, s)? {
                if self.part_uses_in_progress(&p) {
                    continue;
                }
                let pty = self.part_ty(&p)?;
                if self.is_zero_extendable_scalar(&pty) {
                    return Ok(Some((p, s, false)));
                }
            }
        }
        // `packed & 1`: low bit of a 1-byte bool/integer field at offset 0.
        if let Some(op) = self.def(v)
            && op.code() == OpCode::IntAnd
            && self.constant(op.get_in(1)) == Some(1)
            && let Some(p) = self.part(op.get_in(0), 0, 1)?
            && !self.part_uses_in_progress(&p)
        {
            let pty = self.part_ty(&p)?;
            if self.is_zero_extendable_scalar(&pty) {
                return Ok(Some((p, 1, true)));
            }
        }
        Ok(None)
    }

    /// A smaller scalar integer/bool/enum field at a non-zero byte offset
    /// `off > 0` inside `v` whose surrounding bytes (`0..off` and
    /// `off + s..width`) are all zero (e.g. `tst x1, #0xff00000000` testing a
    /// bool field at offset 4, or `and x9, x23, #0xff00` testing
    /// `Nullable<bool>.value` at offset 1). Returns `(part, offset, size)`.
    pub(super) fn shifted_zero_extended_part(
        &mut self,
        v: VarnodeId,
    ) -> R<Option<(Part, i64, i64)>> {
        let width = i64::from(self.f.vn(v).get_size());
        if !matches!(width, 2 | 4 | 8) {
            return Ok(None);
        }
        for s in [4i64, 2, 1] {
            if s >= width {
                continue;
            }
            for off in 1..=(width - s) {
                if !self.all_zero_bytes(v, 0, off)?
                    || !self.all_zero_bytes(v, off + s, width - off - s)?
                {
                    continue;
                }
                if let Some(p) = self.part(v, off, s)? {
                    if self.part_uses_in_progress(&p) {
                        continue;
                    }
                    let pty = self.part_ty(&p)?;
                    if self.is_zero_extendable_scalar(&pty) {
                        return Ok(Some((p, off, s)));
                    }
                }
            }
        }
        Ok(None)
    }

    /// A signed field in the top bytes of struct bytes shifted down by an
    /// arithmetic shift (`x >> 32` of a `Nullable<int>`'s register reads
    /// its value, sign-extended): the field and its size.
    pub(super) fn sign_extended_part(&mut self, v: VarnodeId) -> R<Option<(Part, i64)>> {
        let Some(op) = self.def(v) else {
            return Ok(None);
        };
        if op.code() != OpCode::IntSright {
            return Ok(None);
        }
        let a = op.get_in(0);
        let width = i64::from(self.f.vn(v).get_size());
        let Some(bits) = self.constant(op.get_in(1)) else {
            return Ok(None);
        };
        if bits % 8 != 0 || i64::from(self.f.vn(a).get_size()) != width {
            return Ok(None);
        }
        let k = bits as i64 / 8;
        let s = width - k;
        if !matches!(s, 1 | 2 | 4) {
            return Ok(None);
        }
        let Some(p) = self.part(a, k, s)? else {
            return Ok(None);
        };
        if self.part_uses_in_progress(&p) {
            return Ok(None);
        }
        Ok(self.sign_extendable(&p, s)?.then_some((p, s)))
    }

    /// Whether `p`, `s` bytes wide, pushed and widened with `conv.i8`, is
    /// its bytes sign-extended: a field the IL stack keeps sign-extended,
    /// or of its full width.
    pub(super) fn sign_extendable(&mut self, p: &Part, s: i64) -> R<bool> {
        Ok(matches!(
            (s, self.part_ty(p)?),
            (1, Some(Ty::Primitive(kind::I1)))
                | (2, Some(Ty::Primitive(kind::I2)))
                | (4, Some(Ty::Primitive(kind::I4 | kind::U4)))
        ))
    }

    /// Bytes `offset..offset + size` of a struct kept whole in a variable
    /// (a local or a by-value parameter of the struct's type) as a field
    /// of that variable.
    pub(super) fn struct_var_part(
        &mut self,
        v: VarnodeId,
        offset: i64,
        size: i64,
    ) -> R<Option<Part>> {
        let st = match self.ty(v)? {
            Some(t) if self.is_struct(&t) => t,
            _ => return Ok(None),
        };
        if self.size_of(&st) != i64::from(self.f.vn(v).get_size()) {
            return Ok(None);
        }
        let outer = match self.holder_of(v)? {
            Holder::Local(l) if self.local_types.get(&l) == Some(&st) => Place::Local {
                local: l,
                ty: st.clone(),
            },
            Holder::Arg(a)
                if !self.sig.params[usize::from(a)].ty.by_ref
                    && self.sig.params[usize::from(a)].ty.ty == st =>
            {
                Place::Pointee {
                    arg: a,
                    ty: st.clone(),
                }
            }
            _ => return Ok(None),
        };
        Ok(self.leaf(outer, &st, offset, size))
    }

    /// Whether a `Sem::Packed` varnode resolves cleanly to a single scalar
    /// field (full width or zero-extended), without referencing any varnode
    /// currently in `self.in_progress`.
    pub(super) fn is_scalar_packed(&mut self, v: VarnodeId) -> R<bool> {
        let size = i64::from(self.f.vn(v).get_size());
        if !matches!(size, 1 | 2 | 4 | 8) {
            return Ok(false);
        }
        if let Some(p) = self.part(v, 0, size)? {
            if self.part_uses_in_progress(&p) {
                return Ok(false);
            }
            return Ok(true);
        }
        Ok(self.zero_extended_part(v)?.is_some()
            || self.shifted_zero_extended_part(v)?.is_some()
            || self.sign_extended_part(v)?.is_some())
    }

    /// Emits a zero-extended packed scalar field returned by `zero_extended_part`.
    pub(super) fn emit_zero_extended_part(
        &mut self,
        part: &Part,
        src_size: i64,
        mask_bit0: bool,
        dst_size: i64,
        want: Option<&Ty>,
    ) -> R<()> {
        let pty = self.part_ty(part)?;
        if dst_size <= 4
            && pty == Some(Ty::Primitive(kind::BOOLEAN))
            && want == Some(&Ty::Primitive(kind::BOOLEAN))
        {
            return self.emit_part(part, want);
        }
        self.emit_part(part, None)?;
        if mask_bit0 {
            if pty != Some(Ty::Primitive(kind::BOOLEAN)) {
                self.asm.ldc_i4(1);
                self.asm.binary(0x5f); // and
            }
        } else {
            if src_size == 1 && pty == Some(Ty::Primitive(kind::I1)) {
                self.asm.unary(0xd2); // conv.u1
            } else if src_size == 2 && pty == Some(Ty::Primitive(kind::I2)) {
                self.asm.unary(0xd1); // conv.u2
            }
        }
        if dst_size == 8 {
            self.asm.unary(0x6e); // conv.u8
        }
        Ok(())
    }

    /// Plans direct stores for every `Sem::Packed` scalar varnode feeding a
    /// `Sem::Value` `Multiequal` of the same high variable, failing closed if
    /// any packed branch cannot be emitted cleanly into the merged local.
    pub(super) fn plan_packed_merge_stores(
        &mut self,
        order: &[i32],
        by_block: &std::collections::BTreeMap<i32, Vec<OpId>>,
    ) -> R<()> {
        let mut live_ops = HashSet::default();
        let mut multiequals = Vec::new();
        for &b in order {
            for &o in by_block.get(&b).map(Vec::as_slice).unwrap_or(&[]) {
                live_ops.insert(o);
                if self.op(o).code() == OpCode::Multiequal {
                    multiequals.push(o);
                }
            }
        }
        for mo in multiequals {
            let op = self.op(mo);
            let Some(m) = op.get_out() else { continue };
            if !self.is_needed(m)
                || self.sem(m)? != Sem::Value
                || self.struct_variable(m)?.is_some()
            {
                continue;
            }
            // Its variable may hold more, but this value is read by nothing.
            if self.only_read_by_gone(m, |u| !live_ops.contains(&u)) {
                continue;
            }
            let Some(h) = self.key(m) else { continue };
            let mut work: Vec<VarnodeId> = (0..op.num_input())
                .filter(|&i| !self.dead_ways.contains(&(mo, i)))
                .map(|i| op.get_in(i))
                .collect();
            let mut seen: HashSet<VarnodeId> = HashSet::default();
            while let Some(x) = work.pop() {
                if !seen.insert(x) || self.key(x) != Some(h) {
                    continue;
                }
                // Part of a struct the caller passes on the stack, read
                // where it lies: the merged variable is given it all the
                // same.
                if self.space(x) == "stack"
                    && (self.f.vn(x).get_offset() as i64) >= 0
                    && self.struct_slot_for_vn(x).is_none()
                    && self.def(x).is_some_and(|d| self.is_stack_self_view(d))
                    && matches!(self.sem(x)?, Sem::Value | Sem::Packed)
                {
                    self.coalesced_dead.remove(&x);
                    self.packed_merge_stores.insert(x, m);
                    continue;
                }
                if self.sem(x)? != Sem::Packed
                    || self.is_zero(x)
                    || self.whole_stack_struct(x).is_some()
                {
                    continue;
                }
                if self.space(x) == "stack" {
                    if self.struct_slot_for_vn(x).is_some() && !self.is_visible_scalar_packed(x)? {
                        fail!("a merge of a value with Packed");
                    }
                    continue;
                }
                let Some(def_id) = self.f.vn(x).get_def() else {
                    fail!("a merge of a value with Packed");
                };
                let dop = self.op(def_id);
                match dop.code() {
                    OpCode::Multiequal => {
                        for i in 0..dop.num_input() {
                            if !self.dead_ways.contains(&(def_id, i)) {
                                work.push(dop.get_in(i));
                            }
                        }
                    }
                    OpCode::Indirect => {
                        let in0 = dop.get_in(0);
                        if self.key(in0) == Some(h)
                            && self.def(in0).is_some()
                            && matches!(self.sem(in0)?, Sem::Value | Sem::Packed)
                        {
                            if self.sem(in0)? == Sem::Packed {
                                work.push(in0);
                            }
                        } else {
                            if !live_ops.contains(&def_id)
                                || self.dropped.contains(&def_id)
                                || self.inline_skip.contains(&def_id)
                                || self.struct_writes.contains_key(&def_id)
                            {
                                fail!("a merge of a value with Packed");
                            }
                            self.coalesced_dead.remove(&x);
                            self.packed_merge_stores.insert(x, m);
                        }
                    }
                    _ => {
                        if !live_ops.contains(&def_id)
                            || self.dropped.contains(&def_id)
                            || self.inline_skip.contains(&def_id)
                            || self.struct_writes.contains_key(&def_id)
                        {
                            fail!("a merge of a value with Packed");
                        }
                        self.coalesced_dead.remove(&x);
                        self.packed_merge_stores.insert(x, m);
                    }
                }
            }
        }
        Ok(())
    }

    /// The type of a part, when it has one.
    pub(super) fn part_ty(&mut self, part: &Part) -> R<Option<Ty>> {
        Ok(match part {
            Part::Value(v) => match self.snaps.get(v) {
                Some(&l) => self.local_types.get(&l).cloned(),
                None => self.ty(*v)?,
            },
            Part::Place(p) | Part::Wide { place: p, .. } => self.place_ty(p),
            Part::Masked { inner, .. } => self.part_ty(inner)?,
            Part::Slice { size, .. } => Some(int_ty(*size as i32)),
            Part::Const(..) => None,
        })
    }

    /// Pushes a part, as type `want` when known.
    pub(super) fn emit_part(&mut self, part: &Part, want: Option<&Ty>) -> R<()> {
        let float = |t: &Ty| matches!(t, Ty::Primitive(kind::R4 | kind::R8));
        // A value of no known type lives in an integer variable.
        let actual = match part {
            Part::Const(..) => None,
            Part::Value(v) => Some(
                match self
                    .snaps
                    .get(v)
                    .and_then(|l| self.local_types.get(l).cloned())
                {
                    Some(t) => t,
                    None => match self.ty(*v)? {
                        Some(t) => t,
                        None => int_ty(self.f.vn(*v).get_size()),
                    },
                },
            ),
            Part::Masked { size, .. } => Some(match self.part_ty(part)? {
                Some(t) => t,
                None => int_ty(*size as i32),
            }),
            _ => self.part_ty(part)?,
        };
        if let (Some(w), Some(t)) = (want, actual)
            && float(w) != float(&t)
        {
            // A field of one kind of number read as the other: its bits.
            if let Some(bits) = super::values::bit_cast(&t, w) {
                self.emit_part(part, Some(&t))?;
                return self.bit_cast(bits);
            }
            fail!("a float's bits read as an integer or the other way");
        }
        match part {
            Part::Value(v) => match self.snaps.get(v) {
                Some(&l) => {
                    self.asm.ldloc(l);
                    if let Some(t) = self.local_types.get(&l).cloned()
                        && is_ref(&t)
                    {
                        self.downcast_from(&t, want)?;
                    }
                }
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
            Part::Masked { inner, mask, size } => {
                let pty = self.part_ty(inner)?;
                if !self.is_zero_extendable_scalar(&pty) {
                    fail!("a masked non-integer field");
                }
                if let Some(w) = want {
                    if !self.is_zero_extendable_scalar(&Some(w.clone())) {
                        fail!("a masked value stored as non-integer");
                    }
                    if *w == Ty::Primitive(kind::BOOLEAN) && *mask != 1 {
                        fail!("a non-boolean mask stored as bool");
                    }
                }
                if *mask == 1 && *size == 1 && pty == Some(Ty::Primitive(kind::BOOLEAN)) {
                    self.emit_part(inner, want)?;
                } else {
                    let is_i64 = match &pty {
                        Some(t) => self.size_of(t) == 8,
                        None => *size == 8,
                    };
                    if is_i64 && *size != 8 || !is_i64 && *size > 4 {
                        fail!("a masked field of mismatched width");
                    }
                    self.emit_part(inner, None)?;
                    if is_i64 {
                        self.asm.ldc_i8(*mask as i64);
                    } else {
                        self.asm.ldc_i4(*mask as i32);
                    }
                    self.asm.binary(0x5f); // and
                }
            }
            Part::Slice {
                value,
                offset,
                size,
            } => {
                if let Some(w) = want
                    && !self.is_zero_extendable_scalar(&Some(w.clone()))
                {
                    fail!("a sliced integer stored as non-integer");
                }
                match self.snaps.get(value) {
                    Some(&l) => self.asm.ldloc(l),
                    None => self.load(*value, None)?,
                }
                let vw = i64::from(self.f.vn(*value).get_size());
                if *offset > 0 {
                    self.asm.ldc_i4((*offset * 8) as i32);
                    self.asm.binary(0x64); // shr.un
                }
                if vw == 8 {
                    self.asm.unary(0x69); // conv.i4
                }
                if want == Some(&Ty::Primitive(kind::BOOLEAN)) {
                    if *size == 1 {
                        self.asm.ldc_i4(0xff);
                        self.asm.binary(0x5f); // and
                    } else if *size == 2 {
                        self.asm.ldc_i4(0xffff);
                        self.asm.binary(0x5f); // and
                    }
                    self.asm.ldc_i4(0);
                    self.asm.compare(3); // cgt.un -> bool (val != 0)
                } else {
                    match (*size, want) {
                        (1, Some(Ty::Primitive(kind::I1))) => self.asm.unary(0x67), // conv.i1
                        (1, _) => self.asm.unary(0xd2),                             // conv.u1
                        (2, Some(Ty::Primitive(kind::I2))) => self.asm.unary(0x68), // conv.i2
                        (2, _) => self.asm.unary(0xd1),                             // conv.u2
                        _ => {}
                    }
                }
            }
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
    pub(super) fn enclosing(&self, p: &Place, ty: &Ty) -> Option<Place> {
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
        if let Some((local, st)) = self.kept_struct(v)
            && &st == ty
        {
            return Ok(StructOf::At(Place::Local { local, ty: st }));
        }
        let sem_v = self.sem(v)?;
        if sem_v == Sem::Value {
            if self.struct_value(v)?.as_ref() == Some(ty) {
                return Ok(StructOf::Whole);
            }
            let rv = self.root(v);
            let var_vn = if self.struct_variable(v)?.as_ref() == Some(ty) {
                Some(v)
            } else if rv != v
                && self.f.vn(rv).get_size() == self.f.vn(v).get_size()
                && self.sem(rv)? == Sem::Value
                && self.struct_variable(rv)?.as_ref() == Some(ty)
            {
                Some(rv)
            } else {
                None
            };
            if let Some(vn) = var_vn {
                match self.holder_of(vn)? {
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
        } else if sem_v == Sem::Packed {
            let rv = self.root(v);
            if self.f.vn(rv).get_size() == self.f.vn(v).get_size()
                && self.def(rv).is_some_and(|d| {
                    d.code() == OpCode::Multiequal
                        || (d.code() == OpCode::Indirect && !self.folded_stack_store(d))
                })
                && self.struct_variable(rv)?.as_ref() == Some(ty)
                && let Holder::Local(local) = self.holder_of(rv)?
                && self.local_types.get(&local) == Some(ty)
            {
                return Ok(StructOf::At(Place::Local {
                    local,
                    ty: ty.clone(),
                }));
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
        // Single-leaf wrapper struct (e.g. `LayerMask` with private `m_Mask`
        // and public `get_value`) loaded directly from a place of type `ty`
        // in the same block with no intervening writes or calls: read `whole`
        // directly rather than going through its field getter + wrapper conversion.
        if leaves.len() == 1
            && leaves[0].0 == 0
            && self.size_of(ty) == self.size_of(&leaves[0].2)
            && let [Part::Value(u)] = parts.as_slice()
            && let Some(cur_id) = self.current
            && let Some(cur_blk) = self.op(cur_id).get_parent()
        {
            let mut cur_v = *u;
            let mut load_id = None;
            for _ in 0..6 {
                let Some(d) = self.f.vn(cur_v).get_def() else {
                    break;
                };
                match self.op(d).code() {
                    OpCode::Load => {
                        load_id = Some(d);
                        break;
                    }
                    OpCode::Copy | OpCode::Cast => cur_v = self.op(d).get_in(0),
                    _ => break,
                }
            }
            if let Some(lid) = load_id
                && self.op(lid).get_parent() == Some(cur_blk)
                && let Some(p) = self.place_of(self.op(lid).get_in(1))?
                && let Some(whole) = self.enclosing(&p, ty)
                && self.inside(whole.clone(), ty, 0).as_ref() == Some(&p)
                && self.place_ty(&p).as_ref() == Some(&leaves[0].2)
            {
                let mut safe = true;
                let mut scan = self.f.obank.next_in_list(lid, PcodeOp::BASIC_LIST);
                while let Some(mo) = scan {
                    if mo == cur_id {
                        break;
                    }
                    scan = self.f.obank.next_in_list(mo, PcodeOp::BASIC_LIST);
                    if self.dropped.contains(&mo) {
                        continue;
                    }
                    if matches!(
                        self.op(mo).code(),
                        OpCode::Store | OpCode::Call | OpCode::Callind | OpCode::Callother
                    ) {
                        safe = false;
                        break;
                    }
                }
                if safe {
                    return Ok(StructOf::At(whole));
                }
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
        // Every part from the same existing struct of type `ty`: copy it whole
        // without reading private fields or calling a constructor.
        if let Some(whole) = match parts.first() {
            Some(Part::Place(p)) => self.enclosing(p, ty),
            _ => None,
        } && probe_leaves
            .iter()
            .zip(parts)
            .all(|((offset, _, t), part)| {
                matches!(
                    part,
                    Part::Place(at)
                        if self.inside(whole.clone(), ty, *offset).as_ref() == Some(at)
                            && self.place_ty(at).as_ref() == Some(t)
                )
            })
        {
            let local = self.temp(ty);
            self.load_struct(&whole, ty)?;
            self.asm.stloc(local);
            return Ok(local);
        }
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
            // Check direct struct-typed fields first so private struct fields
            // with public property setters (e.g. `Bounds.set_center` /
            // `Bounds.set_extents`, `Ray.set_origin`) are filled as sub-structs
            // and stored through their setters rather than flattened to private
            // scalar leaves.
            if let Some((def, mut fields)) = self.struct_fields(ty) {
                fields.sort_by_key(|f| f.1);
                let mut handled_any_struct_field = false;
                for &(fi, _, ref fty) in &fields {
                    if self.is_struct(fty)
                        && ((!self.field_visible(def, fi)
                            && self.trivial_setter(def, fi, ty).is_some())
                            || (self.field_visible(def, fi) && !self.fields_settable(fty)))
                    {
                        handled_any_struct_field = true;
                        break;
                    }
                }
                if handled_any_struct_field {
                    let leaves = self
                        .leaves(holder.clone(), ty)
                        .ok_or("the fields of a struct")?;
                    for (fi, foff, fty) in fields {
                        let fend = foff + self.size_of(&fty);
                        let sub_indices: Vec<usize> = leaves
                            .iter()
                            .enumerate()
                            .filter(|&(_, &(loff, _, _))| loff >= foff && loff < fend)
                            .map(|(idx, _)| idx)
                            .collect();
                        if sub_indices
                            .iter()
                            .all(|&idx| matches!(parts[idx], Part::Const(0, _)))
                        {
                            continue;
                        }
                        let field_place = Place::Inner {
                            outer: Box::new(holder.clone()),
                            owner: def,
                            field: fi,
                            owner_ty: ty.clone(),
                            ty: fty.clone(),
                        };
                        if self.is_struct(&fty)
                            && ((!self.field_visible(def, fi)
                                && self.trivial_setter(def, fi, ty).is_some())
                                || (self.field_visible(def, fi) && !self.fields_settable(&fty)))
                        {
                            let sub_parts: Vec<Part> =
                                sub_indices.iter().map(|&idx| parts[idx].clone()).collect();
                            let sub_local = self.fill(&fty, &sub_parts)?;
                            self.store_place(&field_place, |t| {
                                t.asm.ldloc(sub_local);
                                Ok(())
                            })?;
                        } else {
                            for idx in sub_indices {
                                if matches!(parts[idx], Part::Const(0, _)) {
                                    continue;
                                }
                                let (_, ref place, ref leaf_ty) = leaves[idx];
                                self.store_place(place, |t| {
                                    t.emit_part(&parts[idx], Some(leaf_ty))
                                })?;
                            }
                        }
                    }
                    return Ok(local);
                }
            }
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
        if self.fill_stack.contains(ty) {
            return Ok(None);
        }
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
        let mut ctors: Vec<(u32, Vec<(Ty, Ty, bool)>)> = Vec::new();
        for mi in d.method_start..d.method_start + u32::from(d.method_count) {
            let Some(m) = self.rt.metadata.method(mi) else {
                continue;
            };
            if mi == self.method
                || m.name != ".ctor"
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
                // Reject pure `out` parameters; allow `in`/`ref` because
                // `struct_ctor_stores` proves the constructor never writes
                // through a parameter pointer.
                if raw.by_ref && raw.attrs & 0x02 != 0 && raw.attrs & 0x01 == 0 {
                    ok = false;
                    break;
                }
                let pty = subst(&raw.ty, &class_args, &[]);
                // Never recurse through a copy constructor `S(S)` / `S(in S)`
                // or a mutual constructor cycle.
                if &pty == ty || self.fill_stack.contains(&pty) {
                    ok = false;
                    break;
                }
                param_tys.push((pty, raw.ty.clone(), raw.by_ref));
            }
            if ok {
                ctors.push((mi, param_tys));
            }
        }

        // First: match against any constructor whose ARM64 body is a leaf
        // store sequence into `*x0`.
        for (mi, param_tys) in &ctors {
            let address = if let Some(addr) = self.code_of(*mi, &class_args) {
                addr
            } else if !class_args.is_empty()
                && let Some((rep_args, rep_addr)) = self.rt.generic_class_method_rep.get(mi)
                && !self.rt.fully_shared.contains(rep_addr)
            {
                let rep_ty = Ty::GenericInst {
                    def: owner,
                    value_type: true,
                    args: rep_args.clone(),
                };
                let rep_probe = Place::Local {
                    local: u16::MAX,
                    ty: rep_ty.clone(),
                };
                let Some(rep_leaves) = self.leaves(rep_probe, &rep_ty) else {
                    continue;
                };
                let layout_same = rep_leaves.len() == leaves.len()
                    && rep_leaves
                        .iter()
                        .zip(leaves)
                        .all(|((ro, _, rt), (lo, _, lt))| {
                            ro == lo && self.size_of(rt) == self.size_of(lt)
                        })
                    && param_tys.iter().all(|(pty, raw_ty, by_ref)| {
                        let rty = subst(raw_ty, rep_args, &[]);
                        self.size_of(&rty) == self.size_of(pty)
                            && (*by_ref || self.passes(&rty) == self.passes(pty))
                    });
                if !layout_same {
                    continue;
                }
                *rep_addr
            } else {
                continue;
            };
            let Some(stores) = self
                .rt
                .arch
                .struct_ctor_stores(self.rt.image, address, &|t| {
                    self.rt.helper(t) == Some(Helper::WriteBarrier)
                })
            else {
                continue;
            };
            let mut reg_map: HashMap<(bool, u32), (usize, i64, i32)> = HashMap::default();
            let mut byref_reg_map: HashMap<u32, (usize, i32)> = HashMap::default();
            let (mut ireg, mut freg) = (1u32, 0u32);
            let mut abi_ok = true;
            for (p, (pty, _, by_ref)) in param_tys.iter().enumerate() {
                let psize = self.size_of(pty);
                if *by_ref {
                    if ireg >= 8 {
                        abi_ok = false;
                        break;
                    }
                    byref_reg_map.insert(ireg, (p, psize as i32));
                    ireg += 1;
                    continue;
                }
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
                        let pwidth = self.layout.ptr_size;
                        let max_regs = if pwidth == 4 { 4 } else { 8 };
                        if ireg + n > max_regs {
                            abi_ok = false;
                            break;
                        }
                        for k in 0..n {
                            let at = i64::from(k) * pwidth;
                            reg_map.insert(
                                (false, ireg + k),
                                (p, at, (psize - at).min(pwidth) as i32),
                            );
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
            let mut assigned: HashMap<(usize, i64), Part> = HashMap::default();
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
                            || (st_size != leaf_size && !self.is_struct(&param_tys[p].0))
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
                    CtorSource::ParamDeref(r, deref_off) => {
                        let Some(&(p, p_size)) = byref_reg_map.get(&r) else {
                            all_leaves_ok = false;
                            break;
                        };
                        let rel = *leaf_off - st_off;
                        let p_at = deref_off + rel;
                        if p_at < 0
                            || p_at + i64::from(leaf_size) > i64::from(p_size)
                            || (st_size != leaf_size && !self.is_struct(&param_tys[p].0))
                        {
                            all_leaves_ok = false;
                            break;
                        }
                        let key = (p, p_at);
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
            if stores.iter().enumerate().any(|(i, s)| {
                !matched_stores[i]
                    && matches!(s.2, CtorSource::Param(..) | CtorSource::ParamDeref(..))
            }) {
                continue;
            }
            // Verify every parameter has all of its leaves assigned.
            let mut param_args: Vec<(Ty, bool, Vec<Part>)> = Vec::with_capacity(param_tys.len());
            let mut params_ok = true;
            for (p, (pty, _, by_ref)) in param_tys.iter().enumerate() {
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
                    param_args.push((pty.clone(), *by_ref, pparts));
                } else {
                    let Some(pp) = assigned.get(&(p, 0)) else {
                        params_ok = false;
                        break;
                    };
                    param_args.push((pty.clone(), *by_ref, vec![pp.clone()]));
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
            if let Some((mi, param_tys)) = ctors.iter().find(|(_, ps)| ps.len() == 1 && !ps[0].2) {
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
                    let expected = if self.is_struct(&param_tys[0].0) {
                        let probe = Place::Local {
                            local: u16::MAX,
                            ty: param_tys[0].0.clone(),
                        };
                        self.leaves(probe, &param_tys[0].0).map_or(0, |l| l.len())
                    } else {
                        1
                    };
                    if val_parts.len() == expected {
                        return self
                            .emit_struct_ctor(
                                *mi,
                                ty,
                                &class_args,
                                &[(param_tys[0].0.clone(), false, val_parts)],
                            )
                            .map(Some);
                    }
                }
            }
        }
        // Single-field wrapper struct with an accessible identity conversion
        // operator (`static S op_Implicit(T)` / `op_Explicit(T)` whose compiled
        // code returns its argument unchanged, e.g. `UnityEngine.LayerMask`).
        if leaves.len() == 1
            && parts.len() == 1
            && leaves[0].0 == 0
            && self.size_of(ty) == self.size_of(&leaves[0].2)
        {
            let leaf_ty = &leaves[0].2;
            for mi in d.method_start..d.method_start + u32::from(d.method_count) {
                let Some(m) = self.rt.metadata.method(mi) else {
                    continue;
                };
                if mi == self.method
                    || !matches!(m.name, "op_Implicit" | "op_Explicit")
                    || m.flags & 0x10 == 0
                    || m.parameter_count != 1
                    || !self.accessible(owner, u32::from(m.flags & 7))
                {
                    continue;
                }
                let ret_ty = subst(&self.rt.registration.ty(m.return_type), &class_args, &[]);
                if &ret_ty != ty {
                    continue;
                }
                let Some(param) = self.rt.metadata.parameter(m.parameter_start) else {
                    continue;
                };
                if param.type_index == NONE {
                    continue;
                }
                let raw = self.rt.registration.type_use(param.type_index);
                if raw.by_ref || subst(&raw.ty, &class_args, &[]) != *leaf_ty {
                    continue;
                }
                let Some(addr) = self.code_of(mi, &class_args) else {
                    continue;
                };
                if !self.rt.arch.is_identity_ret(self.rt.image, addr) {
                    continue;
                }
                self.fill_stack.push(ty.clone());
                let res = (|| -> R<u16> {
                    self.emit_part(&parts[0], Some(leaf_ty))?;
                    let spec = (!class_args.is_empty()).then(|| crate::registration::MethodSpec {
                        method: mi,
                        class_args: class_args.clone(),
                        method_args: Vec::new(),
                    });
                    let token = self.method_token(mi, spec.as_ref());
                    self.asm.call(token, false, 1, true);
                    let local = self.temp(ty);
                    self.asm.stloc(local);
                    Ok(local)
                })();
                self.fill_stack.pop();
                return res.map(Some);
            }
        }
        Ok(None)
    }

    fn emit_struct_ctor(
        &mut self,
        mi: u32,
        ty: &Ty,
        class_args: &[Ty],
        param_args: &[(Ty, bool, Vec<Part>)],
    ) -> R<u16> {
        self.fill_stack.push(ty.clone());
        let res = (|| -> R<u16> {
            for (pty, by_ref, pparts) in param_args {
                if *by_ref {
                    let pl = if self.is_struct(pty) {
                        self.fill(pty, pparts)?
                    } else {
                        let pl = self.temp(pty);
                        self.emit_part(&pparts[0], Some(pty))?;
                        self.asm.stloc(pl);
                        pl
                    };
                    self.asm.ldloca(pl);
                } else if self.is_struct(pty) {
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
        })();
        self.fill_stack.pop();
        res
    }

    /// The struct type when `v` is a copy/cast of a whole struct kept in a
    /// stack slot.
    pub(super) fn whole_stack_struct(&self, mut v: VarnodeId) -> Option<Ty> {
        let size = i64::from(self.f.vn(v).get_size());
        for _ in 0..4 {
            if self.space(v) == "stack" {
                let off = self.f.vn(v).get_offset();
                if let Some((start, ty)) = self.struct_slot_for_vn(v)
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
                for &m in &members {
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
                if found.is_none()
                    && self.space(v) != "stack"
                    && self.space(v) != "ram"
                    && members
                        .iter()
                        .any(|&m| self.def(m).is_some_and(|d| d.code() == OpCode::Multiequal))
                {
                    let sz = i64::from(self.f.vn(v).get_size());
                    let all_ok = members.iter().all(|&m| {
                        self.space(m) != "stack"
                            && self.space(m) != "ram"
                            && i64::from(self.f.vn(m).get_size()) == sz
                    });
                    if all_ok {
                        let mut all_packed = true;
                        for &m in &members {
                            if self.sem(m)? != Sem::Packed {
                                all_packed = false;
                                break;
                            }
                        }
                        if all_packed {
                            // Walk Copy/Cast/Multiequal uses directly to Return/Store/Call
                            // without re-entering `ty()`/`part()`.
                            let mut work: Vec<VarnodeId> = members.clone();
                            let mut seen: HashSet<VarnodeId> = HashSet::default();
                            'search: while let Some(cur) = work.pop() {
                                if !seen.insert(cur) || seen.len() > 32 {
                                    continue;
                                }
                                for &u in self.f.vn(cur).descend() {
                                    let uop = self.op(u);
                                    match uop.code() {
                                        OpCode::Return
                                            if uop.num_input() > 1 && uop.get_in(1) == cur =>
                                        {
                                            let rt = self.sig.ret.ty.clone();
                                            if self.is_struct(&rt) && self.size_of(&rt) == sz {
                                                found = Some(rt);
                                                break 'search;
                                            }
                                        }
                                        OpCode::Copy | OpCode::Cast | OpCode::Multiequal => {
                                            if let Some(out) = uop.get_out()
                                                && i64::from(self.f.vn(out).get_size()) == sz
                                            {
                                                work.push(out);
                                            }
                                        }
                                        _ => {}
                                    }
                                }
                            }
                        }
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
    pub(super) fn reassigned(&self, x: VarnodeId) -> bool {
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
        let mut seen = HashSet::default();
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
        if let Some((mut sp, mut sty)) = self.nonsettable_struct_at(a, size)? {
            let direct_src = match op {
                None => Some(value),
                Some(o) if matches!(o.code(), OpCode::Copy | OpCode::Cast | OpCode::Indirect) => {
                    Some(o.get_in(0))
                }
                _ => None,
            };
            let mut use_nonsettable = true;
            if self.is_ctor_this(&sp, &sty) {
                // Inside `T..ctor`, `this = default` and `this = other` are
                // valid whole-struct writes, but building a temporary local
                // copy of `T` and assigning its `readonly` fields triggers
                // CS0191. Descend to `this`'s inner non-settable field (e.g.
                // `this.DisplayPoints` of type `int?`) or fall through to
                // field-by-field writes on `this`.
                if let Some(src) = direct_src {
                    if self.is_zero(src) {
                        return self.store_default(&sp, &sty);
                    }
                    if let Ok(StructOf::Whole | StructOf::At(_)) = self.struct_of(src, &sty) {
                        return self.store_place(&sp, |t| t.build_struct(src, &sty));
                    }
                }
                if let Some((inner_sp, inner_sty)) =
                    self.nonsettable_struct_at_inner(a, size, true)?
                {
                    sp = inner_sp;
                    sty = inner_sty;
                } else {
                    use_nonsettable = false;
                }
            }
            if use_nonsettable {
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
                        if !parts.is_empty() && parts.iter().all(|p| matches!(p, Part::Const(0, _)))
                        {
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
        }
        let mut offset = 0;
        let mut stored = false;
        while offset < size {
            let at = Addr {
                offset: a.offset + offset,
                ..a.clone()
            };
            let Some(mut p) = self.place_at(at)? else {
                offset += 1;
                continue;
            };
            // Of fields that share their bytes, the widest one written.
            if self.has_union_siblings(&p) {
                for w in [8, 4, 2, 1] {
                    let wider = self.disambiguate_union_place(p.clone(), None, w);
                    if offset + w <= size
                        && self.place_ty(&wider).is_some_and(|t| self.size_of(&t) == w)
                    {
                        p = wider;
                        break;
                    }
                }
            }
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
            .struct_slot_for_vn(out)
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
                return self.zero_slot(start, &ty);
            }
            return self.store_place(
                &Place::Slot {
                    start,
                    ty: ty.clone(),
                },
                |t| t.build_struct(value, &ty),
            );
        }
        // A struct with no fields (`UniTaskVoid`) given a value that is a
        // call's result, a parameter or a variable (a merge of results):
        // that value, not its no fields. Its dummy byte means nothing, but
        // the code passes on that value (to `Forget`).
        if a.offset == 0
            && matches!(op.code(), OpCode::Copy | OpCode::Cast | OpCode::Indirect)
            && self.is_empty_struct(&ty)
            && !self.f.vn(op.get_in(0)).is_constant()
            && self.ty(op.get_in(0))?.as_ref() == Some(&ty)
            && !matches!(self.struct_of(op.get_in(0), &ty)?, StructOf::Fields(_))
        {
            let value = op.get_in(0);
            return self.store_place(
                &Place::Slot {
                    start,
                    ty: ty.clone(),
                },
                |t| t.build_struct(value, &ty),
            );
        }
        // When Clang/Ghidra splits a whole-struct stack copy (e.g. `var s = h.Opt;
        // if (!s.HasValue)`) into a single non-writable leaf write like
        // `stack[-0x30]:1 = Subpiece(Load(h.Opt), 0)` before a branch, promote it
        // back to the whole-struct copy `stack[-0x30] = h.Opt` when the source
        // load is in the same block with no intervening calls or stores.
        let size = i64::from(n.get_size());
        let slot_place = Place::Slot {
            start,
            ty: ty.clone(),
        };
        if size < self.size_of(&ty)
            && !self.fields_settable(&ty)
            && matches!(
                op.code(),
                OpCode::Subpiece | OpCode::Copy | OpCode::Cast | OpCode::Indirect
            )
            && let Some(Part::Place(dst_leaf)) = self.leaf(slot_place.clone(), &ty, a.offset, size)
            && self.writable(&dst_leaf).is_err()
        {
            let shift = if op.code() == OpCode::Subpiece {
                self.constant(op.get_in(1)).map(|c| c as i64)
            } else {
                Some(0)
            };
            if let Some(shift) = shift
                && let Some(
                    Part::Place(src_leaf)
                    | Part::Wide {
                        place: src_leaf, ..
                    },
                ) = self.part(op.get_in(0), shift, size)?
                && let Some(whole) = self.enclosing(&src_leaf, &ty)
                && !self.same_place(&whole, &slot_place)
                && self
                    .inside(whole.clone(), &ty, a.offset)
                    .is_some_and(|exp| self.same_place(&exp, &src_leaf))
                && let Some(cur_id) = self.current
                && let Some(cur_blk) = self.op(cur_id).get_parent()
            {
                let mut cur_v = op.get_in(0);
                let mut load_id = None;
                for _ in 0..6 {
                    let Some(d) = self.f.vn(cur_v).get_def() else {
                        break;
                    };
                    match self.op(d).code() {
                        OpCode::Load => {
                            load_id = Some(d);
                            break;
                        }
                        OpCode::Copy | OpCode::Cast | OpCode::Subpiece => {
                            cur_v = self.op(d).get_in(0);
                        }
                        _ => break,
                    }
                }
                if let Some(lid) = load_id
                    && self.op(lid).get_parent() == Some(cur_blk)
                {
                    let mut safe = true;
                    let mut scan = self.f.obank.next_in_list(lid, PcodeOp::BASIC_LIST);
                    while let Some(mo) = scan {
                        if mo == cur_id {
                            break;
                        }
                        scan = self.f.obank.next_in_list(mo, PcodeOp::BASIC_LIST);
                        if self.dropped.contains(&mo) {
                            continue;
                        }
                        if matches!(
                            self.op(mo).code(),
                            OpCode::Store | OpCode::Call | OpCode::Callind | OpCode::Callother
                        ) {
                            safe = false;
                            break;
                        }
                    }
                    if safe {
                        return self.store_place(&slot_place, |t| t.load_struct(&whole, &ty));
                    }
                }
            }
        }
        match op.code() {
            OpCode::Copy | OpCode::Cast | OpCode::Indirect => self.store_fields(&a, op.get_in(0)),
            _ => self.store_fields_of(&a, out, Some(op)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Copies of one stack range, one after the other: whether each is a
    /// view depends on every copy before it.
    fn is_view(op: u32, seen: &mut Views, asked: &mut u32) -> R<bool> {
        seen.ask(OpId(op), |seen| {
            *asked += 1;
            for earlier in 0..op {
                if !is_view(earlier, seen, asked)? {
                    return Ok(false);
                }
            }
            Ok(true)
        })
    }

    #[test]
    fn copies_that_depend_on_each_other_are_worked_out_once() {
        let mut asked = 0;
        assert_eq!(is_view(200, &mut Views::default(), &mut asked), Ok(true));
        assert_eq!(asked, 201);
    }

    #[test]
    fn a_copy_that_depends_on_itself_is_no_view() {
        let mut seen = Views::default();
        let op = OpId(1);
        assert_eq!(seen.ask(op, |seen| seen.ask(op, |_| Ok(true))), Ok(false));
        assert_eq!(seen.ask(op, |_| Ok(true)), Ok(false));
    }
}
