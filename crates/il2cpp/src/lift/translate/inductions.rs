//! Array induction variable recovery: stepping pointers (`p = arr + off; p += step`)
//! and scaled integer byte-offset inductions (`off = c; off += step` added to an
//! `SzArray` base).

use super::*;

impl<'x, 'e, 'a, 'r> Translator<'x, 'e, 'a, 'r> {
    /// Finds pointers stepped through arrays: a merge of an address with
    /// itself plus a constant.
    pub(super) fn find_inductions(&mut self, merges: &[OpId], lenient: bool) -> R<()> {
        for &o in merges {
            let op = self.op(o);
            let Some(m) = op.get_out() else { continue };
            let Some(h) = self.key(m) else { continue };
            if self.inductions.contains_key(&h) {
                continue;
            }
            let mut steps = Vec::new();
            let mut starts = Vec::new();
            for i in 0..op.num_input() {
                let x = op.get_in(i);
                let r = self.root(x);
                let from_self = |v: VarnodeId| self.key(v) == Some(h);
                let step = self.def(r).and_then(|d| match d.code() {
                    OpCode::Ptradd if from_self(d.get_in(0)) => Some(
                        self.constant(d.get_in(1))? as i64 * self.constant(d.get_in(2))? as i64,
                    ),
                    OpCode::IntAdd if from_self(d.get_in(0)) => {
                        self.constant(d.get_in(1)).map(|c| c as i64)
                    }
                    OpCode::IntAdd if from_self(d.get_in(1)) => {
                        self.constant(d.get_in(0)).map(|c| c as i64)
                    }
                    _ => None,
                });
                match step {
                    Some(s) => steps.push((x, s)),
                    None => starts.push(x),
                }
            }
            if steps.is_empty()
                || starts.is_empty()
                || steps.iter().any(|&(_, s)| s != steps[0].1 || s <= 0)
            {
                continue;
            }
            let mut start: Option<Addr> = None;
            let mut ok = true;
            for &x in &starts {
                if self.f.vn(x).get_def().is_none() {
                    ok = false;
                    break;
                }
                let sem = match self.sem(x) {
                    Ok(sem) => sem,
                    // Not known yet (an object an interface call not yet
                    // found returns, say).
                    Err(_) if lenient => {
                        ok = false;
                        break;
                    }
                    Err(e) => return Err(e),
                };
                match sem {
                    Sem::Addr(a) if a.index.is_none() && start.as_ref().is_none_or(|s| *s == a) => {
                        start = Some(a)
                    }
                    // From the array itself: the pointer is behind its
                    // element by what the accesses add.
                    Sem::Value if matches!(self.ty(x), Ok(Some(Ty::SzArray(_)))) => {
                        let a = Addr {
                            base: Base::Object(self.root(x)),
                            offset: 0,
                            index: None,
                        };
                        if start.as_ref().is_some_and(|s| *s != a) {
                            ok = false;
                            break;
                        }
                        start = Some(a);
                    }
                    _ => {
                        ok = false;
                        break;
                    }
                }
            }
            let (true, Some(start)) = (ok, start) else {
                continue;
            };
            self.inductions.insert(
                h,
                Induction {
                    base: start.base,
                    offset: start.offset,
                    step: steps[0].1,
                },
            );
            for &x in &starts {
                self.induction_start.insert(x, h);
            }
            for &(x, _) in &steps {
                self.induction_step.insert(x, h);
            }
        }
        Ok(())
    }

    /// Finds scaled integer byte-offset inductions (`off = c; off += step`
    /// with `step >= 2`) that Clang uses to step through struct/element arrays
    /// via `arr + off + 0x20`.
    pub(super) fn find_int_inductions(
        &mut self,
        merges: &[OpId],
        by_block: &std::collections::BTreeMap<i32, Vec<OpId>>,
    ) {
        let mut op_block: HashMap<OpId, i32> = HashMap::default();
        for (&b, ops) in by_block {
            for &o in ops {
                op_block.insert(o, b);
            }
        }
        for &o in merges {
            let op = self.op(o);
            let Some(m) = op.get_out() else { continue };
            if matches!(self.space(m).as_str(), "ram" | "stack") {
                continue;
            }
            let Some(h) = self.key(m) else { continue };
            if self.inductions.contains_key(&h)
                || self.int_inductions.contains_key(&h)
                || self.arg_of_high.contains_key(&h)
            {
                continue;
            }
            let mut starts: Vec<(VarnodeId, i64)> = Vec::new();
            let mut steps: Vec<(VarnodeId, i64)> = Vec::new();
            let mut ok = true;
            let from_self = |v: VarnodeId| self.key(v) == Some(h);
            for i in 0..op.num_input() {
                let x = op.get_in(i);
                if self.f.vn(x).get_def().is_none() {
                    ok = false;
                    break;
                }
                let r = self.root(x);
                if let Some(c) = self.constant(r) {
                    let val = c as i64;
                    if !(0..=4096).contains(&val) {
                        ok = false;
                        break;
                    }
                    starts.push((x, val));
                    continue;
                }
                let step = self.def(r).and_then(|d| match d.code() {
                    OpCode::IntAdd if from_self(d.get_in(0)) => {
                        self.constant(d.get_in(1)).map(|c| c as i64)
                    }
                    OpCode::IntAdd if from_self(d.get_in(1)) => {
                        self.constant(d.get_in(0)).map(|c| c as i64)
                    }
                    _ => None,
                });
                if let Some(s) = step
                    && (2..=4096).contains(&s)
                {
                    steps.push((x, s));
                } else {
                    ok = false;
                    break;
                }
            }
            if !ok
                || starts.is_empty()
                || steps.is_empty()
                || starts.iter().any(|&(_, c)| c != starts[0].1)
                || steps.iter().any(|&(_, s)| s != steps[0].1)
            {
                continue;
            }
            let start_vns: Vec<VarnodeId> = starts.iter().map(|&(v, _)| v).collect();
            let step_vns: Vec<VarnodeId> = steps.iter().map(|&(v, _)| v).collect();
            // Every non-merge, non-pass-through-Indirect write in `h` must be
            // one of `starts` or `steps`, and all merges in `h` must draw only
            // from `h` (so `h` is never modified anywhere else).
            if let Some(ms) = self.members.get(&h) {
                let clean = ms.iter().all(|&w| {
                    if w == m || start_vns.contains(&w) || step_vns.contains(&w) {
                        return true;
                    }
                    let Some(d) = self.def(w) else {
                        return false;
                    };
                    match d.code() {
                        OpCode::Indirect if !self.folded_stack_store(d) => true,
                        OpCode::Multiequal => {
                            (0..d.num_input()).all(|i| self.key(d.get_in(i)) == Some(h))
                        }
                        _ => false,
                    }
                });
                if !clean {
                    continue;
                }
            }
            // No op after a `step` op in the same block may still read `m` (or
            // any pre-step member of `h`), since `counter++` runs at `step`.
            let step_safe = step_vns.iter().all(|&sv| {
                let Some(sop) = self.f.vn(sv).get_def() else {
                    return false;
                };
                let Some(&sb) = op_block.get(&sop) else {
                    return false;
                };
                let Some(ops) = by_block.get(&sb) else {
                    return false;
                };
                let Some(pos) = ops.iter().position(|&x| x == sop) else {
                    return false;
                };
                ops[pos + 1..].iter().all(|&after| {
                    let aop = self.op(after);
                    (0..aop.num_input()).all(|k| {
                        let inp = aop.get_in(k);
                        inp == sv || self.key(inp) != Some(h)
                    })
                })
            });
            if !step_safe {
                continue;
            }
            for &sv in &step_vns {
                self.int_induction_step_vns.insert(sv);
                self.int_induction_step_vns.insert(self.root(sv));
            }
            self.int_inductions.insert(
                h,
                IntInduction {
                    merge: m,
                    start: starts[0].1,
                    step: steps[0].1,
                    starts: start_vns,
                    steps: step_vns,
                },
            );
        }
    }

    pub(super) fn emit_block_end_counter_steps(&mut self, block: i32) {
        let Some(hs) = self.block_end_counter_steps.get(&block).cloned() else {
            return;
        };
        for h in hs {
            let c = self.counter(h);
            self.asm.ldloc(c);
            self.asm.ldc_i4(1);
            self.asm.binary(0x58);
            self.asm.stloc(c);
        }
    }

    /// Activates only those `int_inductions` actually referenced as
    /// `Index::Counter(h)` in live address-consuming ops, verifies step-vs-use
    /// ordering across the final CFG (deferring `counter++` to block exit when
    /// a load/store in the step's block runs after the step op), and decides
    /// whether the underlying byte-offset integer must still be emitted
    /// alongside `counter(h)`.
    pub(super) fn activate_int_inductions(
        &mut self,
        order: &[i32],
        by_block: &std::collections::BTreeMap<i32, Vec<OpId>>,
        successors: &HashMap<i32, Vec<i32>>,
    ) -> R<()> {
        if self.int_inductions.is_empty() {
            return Ok(());
        }
        let empty_ops: Vec<OpId> = Vec::new();
        let empty_blocks: Vec<i32> = Vec::new();
        let emitted: HashSet<i32> = order.iter().copied().collect();
        let mut active_ops: HashSet<OpId> = HashSet::default();
        let mut op_block: HashMap<OpId, i32> = HashMap::default();
        for &b in order {
            for &o in by_block.get(&b).unwrap_or(&empty_ops) {
                if !self.dropped.contains(&o) {
                    active_ops.insert(o);
                    op_block.insert(o, b);
                }
            }
        }
        // Collect `int_inductions` actually used as `Index::Counter(h)` in live
        // address-consuming ops (ignoring dead GC write barriers / metadata init).
        let mut used_blocks: HashMap<u32, HashSet<i32>> = HashMap::default();
        let mut used_ops: HashMap<u32, HashSet<OpId>> = HashMap::default();
        let mut edge_use_blocks: HashMap<u32, HashSet<i32>> = HashMap::default();
        for &b in order {
            for &o in by_block.get(&b).unwrap_or(&empty_ops) {
                if self.dropped.contains(&o) {
                    continue;
                }
                if let Some(cw_opt) = self.struct_writes.get(&o) {
                    if let Some(cw) = cw_opt {
                        let mut places: Vec<&Place> = vec![&cw.place];
                        if let coalesce::CoalescedKind::Copy(ref src) = cw.kind {
                            places.push(src);
                        }
                        for mut cur in places {
                            loop {
                                match cur {
                                    Place::Element {
                                        index: Some(Index::Counter(h)),
                                        ..
                                    } if self.int_inductions.contains_key(h) => {
                                        used_blocks.entry(*h).or_default().insert(b);
                                        used_ops.entry(*h).or_default().insert(o);
                                        break;
                                    }
                                    Place::Inner { outer, .. } => cur = outer,
                                    _ => break,
                                }
                            }
                        }
                    }
                    continue;
                }
                let op = self.op(o);
                let addr_inputs: Vec<VarnodeId> = match op.code() {
                    OpCode::Load | OpCode::Store if op.num_input() >= 2 => {
                        if op.code() == OpCode::Load
                            && op.get_out().is_none_or(|v| !self.is_needed(v))
                        {
                            Vec::new()
                        } else {
                            vec![op.get_in(1)]
                        }
                    }
                    OpCode::Call => {
                        let helper = self.rt.helper(self.target(op));
                        if helper == Some(Helper::WriteBarrier)
                            || self.is_metadata_init(op)?
                            || self.upkeep(op)?.is_some()
                        {
                            Vec::new()
                        } else {
                            (1..op.num_input()).map(|i| op.get_in(i)).collect()
                        }
                    }
                    OpCode::Callind => (1..op.num_input()).map(|i| op.get_in(i)).collect(),
                    _ => Vec::new(),
                };
                for inp in addr_inputs {
                    if let Ok(Sem::Addr(ref a)) = self.sem(inp)
                        && let Some((Index::Counter(h), _)) = a.index
                        && self.int_inductions.contains_key(&h)
                    {
                        used_blocks.entry(h).or_default().insert(b);
                        used_ops.entry(h).or_default().insert(o);
                    }
                }
            }
        }
        for (&(src, _), loads) in &self.edge_place_loads {
            for item in loads {
                if !self.is_needed(item.target) {
                    continue;
                }
                if let merged_places::EdgePlaceSource::Place(ref p)
                | merged_places::EdgePlaceSource::WholeStruct(ref p, _) = item.source
                {
                    let mut cur = p;
                    loop {
                        match cur {
                            Place::Element {
                                index: Some(Index::Counter(h)),
                                ..
                            } if self.int_inductions.contains_key(h) => {
                                used_blocks.entry(*h).or_default().insert(src);
                                edge_use_blocks.entry(*h).or_default().insert(src);
                                break;
                            }
                            Place::Inner { outer, .. } => cur = outer,
                            _ => break,
                        }
                    }
                }
            }
        }
        if used_blocks.is_empty() {
            return Ok(());
        }

        let mut used_hs: Vec<u32> = used_blocks.keys().copied().collect();
        used_hs.sort_unstable();
        for h in used_hs {
            let ind = self.int_inductions[&h].clone();
            let Some(m_op) = self.f.vn(ind.merge).get_def() else {
                fail!("scaled induction merge has no definition");
            };
            let Some(&m_block) = op_block.get(&m_op) else {
                continue;
            };
            // Verify no live `Index::Counter(h)` use is reachable from a step
            // op's block without passing back through `m_block` (loop exit
            // reading the pre-step value after `counter++`).
            let use_bs = &used_blocks[&h];
            let my_use_ops = used_ops.get(&h);
            let mut deferred_steps: HashSet<VarnodeId> = HashSet::default();
            for &sv in &ind.steps {
                let Some(sop) = self.f.vn(sv).get_def() else {
                    continue;
                };
                let Some(&sb) = op_block.get(&sop) else {
                    continue;
                };
                if edge_use_blocks.get(&h).is_some_and(|s| s.contains(&sb)) {
                    fail!("scaled induction used on outgoing edge after step");
                }
                let ops = by_block.get(&sb).unwrap_or(&empty_ops);
                if let Some(pos) = ops.iter().position(|&x| x == sop)
                    && my_use_ops
                        .is_some_and(|uops| ops[pos + 1..].iter().any(|o| uops.contains(o)))
                {
                    deferred_steps.insert(sv);
                    let list = self.block_end_counter_steps.entry(sb).or_default();
                    if !list.contains(&h) {
                        list.push(h);
                    }
                }
                let mut seen: HashSet<i32> = HashSet::default();
                let mut stack: Vec<i32> = successors
                    .get(&sb)
                    .unwrap_or(&empty_blocks)
                    .iter()
                    .copied()
                    .filter(|&s| s != m_block && emitted.contains(&s))
                    .collect();
                while let Some(cur) = stack.pop() {
                    if !seen.insert(cur) {
                        continue;
                    }
                    if use_bs.contains(&cur) {
                        fail!("scaled induction used after step outside loop");
                    }
                    for &s in successors.get(&cur).unwrap_or(&empty_blocks) {
                        if s != m_block && emitted.contains(&s) {
                            stack.push(s);
                        }
                    }
                }
            }
            // Determine whether any active op reads `h` as an integer value
            // (other than its own step and `Sem::Addr` address arithmetic).
            let mut needs_value = false;
            let mut members = self.members.get(&h).cloned().unwrap_or_default();
            if !members.contains(&ind.merge) {
                members.push(ind.merge);
            }
            'outer: for v in members {
                let mut visited: HashSet<VarnodeId> = HashSet::default();
                let mut q: Vec<VarnodeId> = vec![v];
                while let Some(cur) = q.pop() {
                    if !visited.insert(cur) {
                        continue;
                    }
                    for &u in self.f.vn(cur).descend() {
                        if !active_ops.contains(&u) {
                            continue;
                        }
                        let uop = self.op(u);
                        if matches!(uop.code(), OpCode::Multiequal | OpCode::Indirect) {
                            continue;
                        }
                        if let Some(out) = uop.get_out() {
                            if ind.steps.contains(&out) {
                                continue;
                            }
                            if matches!(self.sem(out), Ok(Sem::Addr(_))) {
                                continue;
                            }
                            if matches!(
                                uop.code(),
                                OpCode::Copy | OpCode::Cast | OpCode::IntZext | OpCode::IntSext
                            ) {
                                q.push(out);
                                continue;
                            }
                        }
                        needs_value = true;
                        break 'outer;
                    }
                }
            }
            self.needed.insert(h);
            for &x in &ind.starts {
                self.induction_start.insert(x, h);
            }
            for &x in &ind.steps {
                if deferred_steps.contains(&x) {
                    if !needs_value && let Some(sop) = self.f.vn(x).get_def() {
                        self.dropped.insert(sop);
                    }
                } else {
                    self.induction_step.insert(x, h);
                }
            }
            if needs_value {
                self.int_induction_keep_value.insert(h);
            }
        }
        Ok(())
    }
}
