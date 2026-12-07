//! Dead local-frame stack write elimination and spilled stack-address propagation.
//!
//! In IL2CPP `foreach` loops (`try { MoveNext() } finally { Dispose() }`), Clang
//! commonly reuses the dead indirect-return buffer of `GetEnumerator()` for:
//! - a dead `active_ex = 0` (`stack[S] = Copy #0`) and dead `__cxa_end_catch`
//!   folded indirects; and
//! - a spilled `&enum_local` (`stack[S+8]`) read by `Dispose()` in the `finally`
//!   landing pad across non-folded `Indirect` ops.

use super::*;
use std::collections::BTreeMap;

impl<'x, 'e, 'a, 'r> Translator<'x, 'e, 'a, 'r> {
    /// Drops provably dead local-frame stack writes (`Copy`/`Cast`/`Subpiece`/`Piece`
    /// and folded `Indirect` into negative stack offsets) whose SSA output has zero
    /// live non-SSA readers and whose byte range `[wa, wb)` is not read through any
    /// stack address or overlapping partial stack varnode at or reachable after the
    /// write.
    pub(super) fn drop_dead_stack_writes(
        &mut self,
        order: &[i32],
        by_block: &BTreeMap<i32, Vec<OpId>>,
        by_index: &HashMap<i32, BlockId>,
        successors: &HashMap<i32, Vec<i32>>,
    ) -> R<()> {
        let empty_ops: Vec<OpId> = Vec::new();
        let mut active_blocks: HashSet<BlockId> = HashSet::default();
        for &b in order {
            if let Some(&bid) = by_index.get(&b) {
                active_blocks.insert(bid);
            }
        }

        // Collect every stack byte interval `(start, end)` (signed frame offsets;
        // `end = 0` means unbounded up to frame top) potentially READ through an
        // address at each `(block, op_pos)`, plus direct stack-varnode reads
        // (to guard against partial/overlapping stack varnode reads that bypass
        // exact-slot SSA `descend()`).
        // Write-only indirect return buffers (`x8` / fully-shared return pointer)
        // of `Call` ops are excluded because the callee overwrites them without
        // reading their prior bytes.
        let mut reads_by_block: HashMap<i32, Vec<(usize, i64, i64)>> = HashMap::default();
        let mut direct_reads_by_block: HashMap<i32, Vec<(usize, i64, i64)>> = HashMap::default();

        for &b in order {
            let ops = by_block.get(&b).unwrap_or(&empty_ops).clone();
            for (pos, &o) in ops.iter().enumerate() {
                if self.dropped.contains(&o) {
                    continue;
                }
                let op = self.op(o);
                let is_ssa_pass = op.code() == OpCode::Multiequal
                    || (op.code() == OpCode::Indirect && !self.folded_stack_store(op));
                if !is_ssa_pass {
                    for i in 0..op.num_input() {
                        let iv = op.get_in(i);
                        if self.space(iv) == "stack" {
                            let ra = self.f.vn(iv).get_offset() as i64;
                            if ra < 0 {
                                let rb = ra.saturating_add(i64::from(self.f.vn(iv).get_size()));
                                direct_reads_by_block
                                    .entry(b)
                                    .or_default()
                                    .push((pos, ra, rb));
                            }
                        }
                    }
                }
                if let Some((_, args)) = self.plans.get(&o).or(self.base_plans.get(&o)).cloned() {
                    for arg in args {
                        let mut out = Vec::new();
                        self.collect_stack_addr_ranges(o, arg, None, &mut out)?;
                        for (a, e) in out {
                            reads_by_block.entry(b).or_default().push((pos, a, e));
                        }
                    }
                    continue;
                }
                if let Some(receiver) = self.synthetic_calls.get(&o).map(|(_, r)| *r) {
                    let mut out = Vec::new();
                    self.collect_stack_addr_ranges(o, receiver, None, &mut out)?;
                    for (a, e) in out {
                        reads_by_block.entry(b).or_default().push((pos, a, e));
                    }
                    continue;
                }
                if let Some(ec) = self.ext_calls.get(&o).cloned() {
                    let mut args = Vec::new();
                    self.ext_call_inputs(&ec, &mut args);
                    for arg in args {
                        let mut out = Vec::new();
                        self.collect_stack_addr_ranges(o, arg, None, &mut out)?;
                        for (a, e) in out {
                            reads_by_block.entry(b).or_default().push((pos, a, e));
                        }
                    }
                    if let Some((a, e)) = self.ext_call_receiver_stack_range(&ec) {
                        reads_by_block.entry(b).or_default().push((pos, a, e));
                    }
                    continue;
                }
                let op = self.op(o);
                match op.code() {
                    OpCode::Load if op.num_input() >= 2 => {
                        let sz = op
                            .get_out()
                            .map_or(8, |v| i64::from(self.f.vn(v).get_size()));
                        let mut out = Vec::new();
                        self.collect_stack_addr_ranges(o, op.get_in(1), Some(sz), &mut out)?;
                        for (a, e) in out {
                            reads_by_block.entry(b).or_default().push((pos, a, e));
                        }
                    }
                    OpCode::Store if op.num_input() >= 3 => {
                        // Storing a stack address into memory escapes it; storing *to*
                        // a stack address only writes.
                        let mut out = Vec::new();
                        self.collect_stack_addr_ranges(o, op.get_in(2), None, &mut out)?;
                        for (a, e) in out {
                            reads_by_block.entry(b).or_default().push((pos, a, e));
                        }
                    }
                    OpCode::Call => {
                        let (skip_ret_slot, shared_ret_slot, end, _) = self.call_ret_slots(op);
                        for i in 1..end {
                            if Some(i) == skip_ret_slot
                                || Some(i) == shared_ret_slot
                                || self.dead_args.contains(&(o, i))
                            {
                                continue;
                            }
                            let mut out = Vec::new();
                            self.collect_stack_addr_ranges(o, op.get_in(i), None, &mut out)?;
                            for (a, e) in out {
                                reads_by_block.entry(b).or_default().push((pos, a, e));
                            }
                        }
                    }
                    OpCode::Callind => {
                        for i in 0..op.num_input() {
                            if self.dead_args.contains(&(o, i)) {
                                continue;
                            }
                            let mut out = Vec::new();
                            self.collect_stack_addr_ranges(o, op.get_in(i), None, &mut out)?;
                            for (a, e) in out {
                                reads_by_block.entry(b).or_default().push((pos, a, e));
                            }
                        }
                    }
                    OpCode::Return => {
                        for i in 1..op.num_input() {
                            let mut out = Vec::new();
                            self.collect_stack_addr_ranges(o, op.get_in(i), None, &mut out)?;
                            for (a, e) in out {
                                reads_by_block.entry(b).or_default().push((pos, a, e));
                            }
                        }
                    }
                    _ => {}
                }
            }
        }

        // Reachability helper: blocks reachable from `b`'s outgoing edges.
        let mut reachable_after: HashMap<i32, HashSet<i32>> = HashMap::default();
        for &b in order {
            let mut seen = HashSet::default();
            let mut work = successors.get(&b).cloned().unwrap_or_default();
            while let Some(cur) = work.pop() {
                if seen.insert(cur)
                    && let Some(nexts) = successors.get(&cur)
                {
                    work.extend(nexts.iter().copied());
                }
            }
            reachable_after.insert(b, seen);
        }

        // Fixed-point: dropping a dead stack write can make an earlier dead
        // stack write dead too (if one fed only the other via Copy).
        loop {
            let mut dropped_any = false;
            for &b in order {
                let ops = by_block.get(&b).unwrap_or(&empty_ops);
                let after_blocks = &reachable_after[&b];
                for (pos, &o) in ops.iter().enumerate() {
                    if self.dropped.contains(&o)
                        || self.synthetic_calls.contains_key(&o)
                        || self.ext_calls.contains_key(&o)
                        || self.plans.contains_key(&o)
                        || self.base_plans.contains_key(&o)
                    {
                        continue;
                    }
                    let op = self.op(o);
                    let is_stack_write = matches!(
                        op.code(),
                        OpCode::Copy | OpCode::Cast | OpCode::Subpiece | OpCode::Piece
                    ) || (op.code() == OpCode::Indirect
                        && self.folded_stack_store(op));
                    if !is_stack_write {
                        continue;
                    }
                    let Some(out) = op.get_out() else { continue };
                    if self.space(out) != "stack" {
                        continue;
                    }
                    let wa = self.f.vn(out).get_offset() as i64;
                    if wa >= 0 {
                        continue;
                    }
                    let wb = wa.saturating_add(i64::from(self.f.vn(out).get_size()));

                    // Condition 1: zero live non-SSA readers of `out` (transitively
                    // through `Multiequal` and non-folded `Indirect`).
                    let mut work = vec![out];
                    let mut seen = HashSet::default();
                    let mut has_ssa_reader = false;
                    while let Some(cur) = work.pop() {
                        if !seen.insert(cur) {
                            continue;
                        }
                        for &u in self.f.vn(cur).descend() {
                            if self.dropped.contains(&u) {
                                continue;
                            }
                            let uop = self.op(u);
                            if uop.get_parent().is_none_or(|p| !active_blocks.contains(&p)) {
                                continue;
                            }
                            match uop.code() {
                                OpCode::Multiequal => {
                                    if let Some(mo) = uop.get_out() {
                                        work.push(mo);
                                    }
                                }
                                OpCode::Indirect if !self.folded_stack_store(uop) => {
                                    if let Some(io) = uop.get_out() {
                                        work.push(io);
                                    }
                                }
                                _ => {
                                    has_ssa_reader = true;
                                    break;
                                }
                            }
                        }
                        if has_ssa_reader {
                            break;
                        }
                    }
                    if has_ssa_reader {
                        continue;
                    }

                    // Condition 2: no reachable address-taken read overlapping `[wa, wb)`
                    // and no reachable direct read of an overlapping stack varnode with a
                    // different `(offset, size)` (which would bypass exact-slot SSA `descend()`).
                    let overlaps_same_block =
                        reads_by_block.get(&b).is_some_and(|rs| {
                            rs.iter()
                                .any(|&(rpos, ra, rb)| rpos >= pos && ra < wb && wa < rb)
                        }) || direct_reads_by_block.get(&b).is_some_and(|rs| {
                            rs.iter().any(|&(rpos, ra, rb)| {
                                rpos > pos && (ra != wa || rb != wb) && ra < wb && wa < rb
                            })
                        });
                    if overlaps_same_block {
                        continue;
                    }
                    let overlaps_later_block = after_blocks.iter().any(|rb_blk| {
                        reads_by_block
                            .get(rb_blk)
                            .is_some_and(|rs| rs.iter().any(|&(_, ra, rb)| ra < wb && wa < rb))
                            || direct_reads_by_block.get(rb_blk).is_some_and(|rs| {
                                rs.iter().any(|&(_, ra, rb)| {
                                    (ra != wa || rb != wb) && ra < wb && wa < rb
                                })
                            })
                    });
                    if overlaps_later_block {
                        continue;
                    }

                    self.dropped.insert(o);
                    dropped_any = true;
                }
            }
            if !dropped_any {
                break;
            }
        }
        // Do not leak `sem_memo`/`ty_memo` entries populated before `find_zeroings`,
        // `find_struct_writes`, and `self.tests` (`is`/`as` narrowing) run.
        self.sem_memo.clear();
        self.ty_memo.clear();
        Ok(())
    }

    fn call_ret_slots(&mut self, op: &PcodeOp) -> (Option<i32>, Option<i32>, i32, Option<i64>) {
        let target = self.target(op);
        match self.callee(op) {
            Ok(Some(c)) => {
                let abi_method = self
                    .callee_overrides
                    .get(&op_key(op))
                    .map_or(c.method, |(_, orig)| *orig);
                let shared_ret = self.rt.fully_shared_ret(target, abi_method);
                let hidden = !shared_ret && self.passes_ret(&c.ret) == abi::Pass::Indirect;
                let end = if op.num_input() > 1 {
                    op.num_input() - 1
                } else {
                    op.num_input()
                };
                let shared_slot = if shared_ret && end > 1 {
                    Some(end - 1)
                } else {
                    None
                };
                let ret_size = (hidden || shared_slot.is_some())
                    .then(|| self.size_of(&c.ret))
                    .filter(|&sz| sz > 0);
                (hidden.then_some(1i32), shared_slot, end, ret_size)
            }
            _ => (None, None, op.num_input(), None),
        }
    }

    /// Whether argument `arg_idx` of `Call` `op` could cause a stack pointer
    /// passed in that slot to escape beyond the call's return (so that a later
    /// unrelated call could mutate that stack slot).
    fn call_arg_may_escape_stack(
        &mut self,
        op: &PcodeOp,
        arg_idx: i32,
        skip_ret_slot: Option<i32>,
        shared_ret_slot: Option<i32>,
    ) -> bool {
        if Some(arg_idx) == skip_ret_slot || Some(arg_idx) == shared_ret_slot {
            return false;
        }
        let Ok(Some(c)) = self.callee(op) else {
            return true;
        };
        let Some(m) = self.rt.metadata.method(c.method) else {
            return true;
        };
        if self.rt.registration.type_use(m.return_type).by_ref
            || matches!(
                c.ret,
                Ty::Ptr(_) | Ty::FnPtr | Ty::Primitive(kind::I | kind::U)
            )
        {
            return true;
        }
        let first_arg = if skip_ret_slot.is_some() { 2 } else { 1 };
        let logical = arg_idx - first_arg;
        if logical < 0 {
            return true;
        }
        if !c.is_static && logical == 0 {
            // Struct `this` receiver of a non-ByRef/Ptr-returning method cannot
            // be retained past return in safe C# (barring ref-struct/unsafe).
            let is_non_ref_struct = self
                .rt
                .metadata
                .type_def(m.declaring_type)
                .is_some_and(|d| d.is_value_type() && !self.is_byref_like_def(m.declaring_type));
            return !is_non_ref_struct;
        }
        let p_idx = (logical - i32::from(!c.is_static)) as u32;
        if p_idx >= u32::from(m.parameter_count) {
            return true;
        }
        let Some(param) = self.rt.metadata.parameter(m.parameter_start + p_idx) else {
            return true;
        };
        if self.rt.registration.type_use(param.type_index).by_ref {
            return true;
        }
        let (class, generic) = c.spec.as_ref().map_or((Vec::new(), Vec::new()), |s| {
            (s.class_args.clone(), s.method_args.clone())
        });
        let pty = subst(&self.rt.registration.ty(param.type_index), &class, &generic);
        // A by-value struct passed indirectly by AArch64 ABI (or by `void*`
        // under full generic sharing) is a value copy; the callee cannot retain
        // a pointer to the caller's stack slot.
        let target = self.target(op);
        let abi_method = self
            .callee_overrides
            .get(&op_key(op))
            .map_or(c.method, |(_, orig)| *orig);
        let shared = self.rt.fully_shared_param(target, abi_method, p_idx);
        if !matches!(pty, Ty::Ptr(_) | Ty::FnPtr)
            && self.is_struct(&pty)
            && (shared || self.passes(&pty) == abi::Pass::Indirect)
        {
            return false;
        }
        true
    }

    fn is_byref_like_def(&self, td: u32) -> bool {
        let Some(d) = self.rt.metadata.type_def(td) else {
            return true;
        };
        d.namespace == "System"
            && (d.name.starts_with("Span`") || d.name.starts_with("ReadOnlySpan`"))
    }

    fn collect_stack_addr_ranges(
        &mut self,
        o: OpId,
        v: VarnodeId,
        access_size: Option<i64>,
        out: &mut Vec<(i64, i64)>,
    ) -> R<bool> {
        if self.f.vn(v).is_constant() {
            return Ok(false);
        }
        let mut saw_unknown = false;
        let mut work = vec![v];
        let mut seen = HashSet::default();
        while let Some(cur) = work.pop() {
            if !seen.insert(cur) || self.f.vn(cur).is_constant() {
                continue;
            }
            if let Some(d) = self.def(cur) {
                match d.code() {
                    OpCode::Multiequal => {
                        for i in 0..d.num_input() {
                            work.push(d.get_in(i));
                        }
                        continue;
                    }
                    OpCode::Copy | OpCode::Cast | OpCode::Indirect => {
                        work.push(d.get_in(0));
                        continue;
                    }
                    OpCode::Subpiece if self.constant(d.get_in(1)) == Some(0) => {
                        work.push(d.get_in(0));
                        continue;
                    }
                    _ => {}
                }
            }
            let addr = match self.addr_of(cur) {
                Ok(Some(a)) => a,
                _ => {
                    saw_unknown = true;
                    continue;
                }
            };
            let Base::Stack(slot) = addr.base else {
                continue;
            };
            let base_i = slot as i64;
            if base_i >= 0 {
                continue;
            }
            let (a, e) = if addr.index.is_some() {
                (base_i.saturating_add(addr.offset), 0i64)
            } else if let Some(sz) = access_size {
                let start = base_i.saturating_add(addr.offset);
                (start, start.saturating_add(sz.max(1)))
            } else {
                let start = base_i.saturating_add(addr.offset);
                let lookup = start as u64;
                let slot_span = self
                    .op_struct_slots
                    .get(&o)
                    .and_then(|m| self.slot_in_map(m, lookup))
                    .or_else(|| self.slot_in_map(&self.struct_slots, lookup));
                if let Some((ss, st)) = slot_span {
                    let s = ss as i64;
                    (s, s.saturating_add(self.size_of(&st).max(8)))
                } else if let Some(st) = self.stack_types.get(&lookup) {
                    (start, start.saturating_add(self.size_of(st).max(8)))
                } else {
                    (start, 0i64)
                }
            };
            out.push((a, e));
        }
        Ok(saw_unknown)
    }

    /// Propagates spilled local-stack addresses (`&stack[target]`) across
    /// non-clobbering `Indirect` and `Multiequal` ops on an 8-byte stack slot.
    pub(super) fn propagate_spilled_stack_addrs(
        &mut self,
        by_block: &BTreeMap<i32, Vec<OpId>>,
    ) -> R<()> {
        let empty_ops: Vec<OpId> = Vec::new();
        let all_blocks: Vec<i32> = by_block.keys().copied().collect();
        let mut escaped_stack_ranges: Vec<(i64, i64)> = Vec::new();
        let mut indirect_owner: HashMap<OpId, OpId> = HashMap::default();
        // `None` means the op may write any stack address (unknown Store destination).
        let mut owner_writes: HashMap<OpId, Option<Vec<(i64, i64)>>> = HashMap::default();

        for &b in &all_blocks {
            let ops = by_block.get(&b).unwrap_or(&empty_ops).clone();
            for (idx, &o) in ops.iter().enumerate() {
                let op = self.op(o);
                if matches!(op.code(), OpCode::Call | OpCode::Callind | OpCode::Store) {
                    let addr = op.get_addr();
                    let mut j = idx;
                    while j > 0 {
                        j -= 1;
                        let po = ops[j];
                        let pop = self.op(po);
                        if pop.code() == OpCode::Indirect && pop.get_addr() == addr {
                            indirect_owner.insert(po, o);
                        } else {
                            break;
                        }
                    }
                }

                if self.dropped.contains(&o)
                    && !self.plans.contains_key(&o)
                    && !self.base_plans.contains_key(&o)
                    && !self.synthetic_calls.contains_key(&o)
                    && !self.ext_calls.contains_key(&o)
                {
                    if matches!(op.code(), OpCode::Call | OpCode::Callind | OpCode::Store) {
                        owner_writes.insert(o, Some(Vec::new()));
                    }
                    continue;
                }

                if let Some((_, args)) = self.plans.get(&o).or(self.base_plans.get(&o)).cloned() {
                    let mut writes = Vec::new();
                    for arg in args {
                        self.collect_stack_addr_ranges(o, arg, None, &mut writes)?;
                    }
                    escaped_stack_ranges.extend(writes.iter().copied());
                    owner_writes.insert(o, Some(writes));
                    continue;
                }
                if let Some(receiver) = self.synthetic_calls.get(&o).map(|(_, r)| *r) {
                    let mut writes = Vec::new();
                    self.collect_stack_addr_ranges(o, receiver, None, &mut writes)?;
                    escaped_stack_ranges.extend(writes.iter().copied());
                    owner_writes.insert(o, Some(writes));
                    continue;
                }
                if let Some(ec) = self.ext_calls.get(&o).cloned() {
                    let mut args = Vec::new();
                    self.ext_call_inputs(&ec, &mut args);
                    let mut writes = Vec::new();
                    for arg in args {
                        self.collect_stack_addr_ranges(o, arg, None, &mut writes)?;
                    }
                    if let Some(r) = self.ext_call_receiver_stack_range(&ec) {
                        writes.push(r);
                    }
                    escaped_stack_ranges.extend(writes.iter().copied());
                    owner_writes.insert(o, Some(writes));
                    continue;
                }

                let op = self.op(o);
                match op.code() {
                    OpCode::Store if op.num_input() >= 3 => {
                        self.collect_stack_addr_ranges(
                            o,
                            op.get_in(2),
                            None,
                            &mut escaped_stack_ranges,
                        )?;
                        let sz = i64::from(self.f.vn(op.get_in(2)).get_size());
                        let mut writes = Vec::new();
                        let unknown =
                            self.collect_stack_addr_ranges(o, op.get_in(1), Some(sz), &mut writes)?;
                        owner_writes.insert(o, (!unknown).then_some(writes));
                    }
                    OpCode::Call => {
                        let (skip_ret_slot, shared_ret_slot, end, _) = self.call_ret_slots(op);
                        let mut writes = Vec::new();
                        for i in 1..end {
                            if self.dead_args.contains(&(o, i)) {
                                continue;
                            }
                            let mut ranges = Vec::new();
                            self.collect_stack_addr_ranges(o, op.get_in(i), None, &mut ranges)?;
                            if self.call_arg_may_escape_stack(op, i, skip_ret_slot, shared_ret_slot)
                            {
                                escaped_stack_ranges.extend(ranges.iter().copied());
                            }
                            writes.extend(ranges);
                        }
                        owner_writes.insert(o, Some(writes));
                    }
                    OpCode::Callind => {
                        let mut writes = Vec::new();
                        for i in 0..op.num_input() {
                            if self.dead_args.contains(&(o, i)) {
                                continue;
                            }
                            self.collect_stack_addr_ranges(o, op.get_in(i), None, &mut writes)?;
                        }
                        escaped_stack_ranges.extend(writes.iter().copied());
                        owner_writes.insert(o, Some(writes));
                    }
                    OpCode::Return => {
                        for i in 1..op.num_input() {
                            self.collect_stack_addr_ranges(
                                o,
                                op.get_in(i),
                                None,
                                &mut escaped_stack_ranges,
                            )?;
                        }
                    }
                    _ => {}
                }
            }
        }

        // Group candidate `Multiequal` and non-clobbering non-folded `Indirect`
        // ops by 8-byte negative stack slot.
        let mut by_slot: HashMap<u64, Vec<(OpId, VarnodeId)>> = HashMap::default();
        for &b in &all_blocks {
            for &o in by_block.get(&b).unwrap_or(&empty_ops) {
                if self.dropped.contains(&o) {
                    continue;
                }
                let op = self.op(o);
                let is_cand = op.code() == OpCode::Multiequal
                    || (op.code() == OpCode::Indirect && !self.folded_stack_store(op));
                if !is_cand {
                    continue;
                }
                let Some(out) = op.get_out() else { continue };
                if self.space(out) != "stack" || self.f.vn(out).get_size() != 8 {
                    continue;
                }
                let off = self.f.vn(out).get_offset();
                let wa = off as i64;
                if wa >= 0 {
                    continue;
                }
                let wb = wa.saturating_add(8);
                if escaped_stack_ranges
                    .iter()
                    .any(|&(ea, eb)| ea < wb && wa < eb)
                {
                    continue;
                }
                if op.code() == OpCode::Indirect {
                    let Some(&owner) = indirect_owner.get(&o) else {
                        continue;
                    };
                    let Some(Some(ws)) = owner_writes.get(&owner) else {
                        continue;
                    };
                    if ws.iter().any(|&(sa, sb)| sa < wb && wa < sb) {
                        continue;
                    }
                }
                by_slot.entry(off).or_default().push((o, out));
            }
        }

        #[derive(Clone, PartialEq)]
        enum Lat {
            Top,
            Addr(Addr),
            Bot,
        }

        for (off, cands) in by_slot {
            let mut state: HashMap<VarnodeId, Lat> =
                cands.iter().map(|&(_, v)| (v, Lat::Top)).collect();
            let mut ext_cache: HashMap<VarnodeId, Lat> = HashMap::default();
            let resolve_input = |this: &mut Self,
                                 mut x: VarnodeId,
                                 state: &HashMap<VarnodeId, Lat>,
                                 ext_cache: &mut HashMap<VarnodeId, Lat>|
             -> Lat {
                for _ in 0..8 {
                    if let Some(st) = state.get(&x) {
                        return st.clone();
                    }
                    if let Some(d) = this.def(x)
                        && matches!(d.code(), OpCode::Copy | OpCode::Cast)
                    {
                        x = d.get_in(0);
                        continue;
                    }
                    break;
                }
                if let Some(cached) = ext_cache.get(&x) {
                    return cached.clone();
                }
                let lat = match this.addr_of(x) {
                    Ok(Some(a))
                        if matches!(a.base, Base::Stack(t) if t != off)
                            && a.offset == 0
                            && a.index.is_none() =>
                    {
                        Lat::Addr(a)
                    }
                    _ => Lat::Bot,
                };
                ext_cache.insert(x, lat.clone());
                lat
            };

            loop {
                let mut changed = false;
                for &(o, out) in &cands {
                    let op = self.op(o);
                    let mut acc = state[&out].clone();
                    if acc == Lat::Bot {
                        continue;
                    }
                    let n_in = if op.code() == OpCode::Indirect {
                        1
                    } else {
                        op.num_input()
                    };
                    for i in 0..n_in {
                        let in_lat = resolve_input(self, op.get_in(i), &state, &mut ext_cache);
                        acc = match (acc, in_lat) {
                            (Lat::Bot, _) | (_, Lat::Bot) => Lat::Bot,
                            (Lat::Top, other) | (other, Lat::Top) => other,
                            (Lat::Addr(a), Lat::Addr(b)) if a == b => Lat::Addr(a),
                            _ => Lat::Bot,
                        };
                        if acc == Lat::Bot {
                            break;
                        }
                    }
                    if acc != state[&out] {
                        state.insert(out, acc);
                        changed = true;
                    }
                }
                if !changed {
                    break;
                }
            }

            for (_, out) in cands {
                if let Some(Lat::Addr(a)) = state.remove(&out) {
                    self.sem_overrides.insert(out, Sem::Addr(a));
                }
            }
        }

        // Always clear memos populated during address scanning before `self.tests`
        // (`is`/`as` narrowing) and later passes run.
        self.sem_memo.clear();
        self.ty_memo.clear();
        Ok(())
    }
}
