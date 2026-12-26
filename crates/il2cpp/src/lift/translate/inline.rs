//! Pre-emission SSA cleanup: copy propagation and single-use expression
//! inlining on Ghidra p-code before CIL is emitted.
//!
//! Leaving single-use expressions deferred until the exact operand slot of
//! their user eliminates temporary locals across multi-operand instructions
//! (`this.field = expr`, `obj.Method(expr)`, `a + b * c`, `a.b.c`) while
//! strictly preserving machine evaluation order around side effects, memory
//! reads, and variable writes.

use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Effect {
    Pure,
    ReadsMem,
    SideEffect,
}

fn is_narrow(ty: &Ty) -> bool {
    matches!(
        ty,
        Ty::Primitive(kind::I1 | kind::U1 | kind::I2 | kind::U2 | kind::CHAR)
    )
}

impl<'x, 'e, 'a, 'r> Translator<'x, 'e, 'a, 'r> {
    /// Resolves SSA copy-propagation aliases for `v`.
    pub(super) fn resolve_alias(&self, mut v: VarnodeId) -> VarnodeId {
        for _ in 0..16 {
            match self.copy_alias.get(&v) {
                Some(&next) if next != v => v = next,
                _ => break,
            }
        }
        v
    }

    /// Runs SSA copy propagation and single-use deferred inlining over the
    /// emitted blocks `order` after liveness (`self.needed`) is known.
    pub(super) fn plan_inlines(
        &mut self,
        order: &[i32],
        by_block: &std::collections::BTreeMap<i32, Vec<OpId>>,
        successors: &HashMap<i32, Vec<i32>>,
        forced: &HashMap<i32, i32>,
    ) -> R<()> {
        let empty = Vec::new();
        let mut active_ops: HashSet<OpId> = HashSet::default();
        let mut op_block: HashMap<OpId, i32> = HashMap::default();
        for &b in order {
            for &o in by_block.get(&b).unwrap_or(&empty) {
                if !self.dropped.contains(&o) {
                    active_ops.insert(o);
                    op_block.insert(o, b);
                }
            }
        }

        // Group straight-line block chains (`b1 -> b2` where `b1`'s sole
        // emitted successor is `b2`, `b2`'s sole emitted predecessor is `b1`,
        // neither is separated by an EH region boundary, and `b2` has no
        // `Multiequal`) into linear superblocks. `forced` branches (dropped
        // `ClassInit`, `NullCheck`, and bounds checks) emit no control flow, so
        // such chains execute strictly linearly.
        let order_idx: HashMap<i32, usize> =
            order.iter().enumerate().map(|(idx, &b)| (b, idx)).collect();
        let entry_block = order.first().copied();
        let mut emitted_succs: HashMap<i32, Vec<i32>> = HashMap::default();
        for &b in order {
            let succs: Vec<i32> = if let Some(&f) = forced.get(&b) {
                vec![f]
            } else {
                successors
                    .get(&b)
                    .map(|s| {
                        s.iter()
                            .copied()
                            .filter(|t| order_idx.contains_key(t))
                            .collect()
                    })
                    .unwrap_or_default()
            };
            emitted_succs.insert(b, succs);
        }
        // Only count reachable blocks as predecessors so skipped `ClassInit` /
        // `NullCheck` blocks (bypassed via `forced`) do not prevent merging.
        let mut reachable: HashSet<i32> = HashSet::default();
        let mut bfs: Vec<i32> = Vec::new();
        if let Some(entry) = entry_block {
            reachable.insert(entry);
            bfs.push(entry);
        }
        if let Some(ref eh) = self.eh {
            for &idx in eh.boundary_before.keys() {
                if let Some(&b) = order.get(idx)
                    && reachable.insert(b)
                {
                    bfs.push(b);
                }
            }
        }
        while let Some(b) = bfs.pop() {
            if let Some(succs) = emitted_succs.get(&b) {
                for &s in succs {
                    if reachable.insert(s) {
                        bfs.push(s);
                    }
                }
            }
        }
        let mut emitted_preds: HashMap<i32, Vec<i32>> = HashMap::default();
        for &b in order {
            if !reachable.contains(&b) {
                continue;
            }
            if let Some(succs) = emitted_succs.get(&b) {
                for &s in succs {
                    emitted_preds.entry(s).or_default().push(b);
                }
            }
        }
        // Where a variable a handler reads changes: what may throw before it
        // must be done by then, not wait for its use after it.
        let mut handler_sets: HashSet<i32> = HashSet::default();
        for h in self.eh.iter().flat_map(|eh| &eh.handler_values) {
            if h.local.is_some() {
                handler_sets.extend(h.at_start.keys());
                handler_sets.extend(h.after.keys().filter_map(|o| op_block.get(o)));
            }
        }
        let can_merge = |cur: i32, next: i32| -> bool {
            if handler_sets.contains(&next) {
                return false;
            }
            if Some(next) == entry_block || cur == next || !reachable.contains(&cur) {
                return false;
            }
            if emitted_succs.get(&cur).map(Vec::as_slice) != Some(&[next]) {
                return false;
            }
            if emitted_preds.get(&next).map(Vec::as_slice) != Some(&[cur]) {
                return false;
            }
            let (Some(&ci), Some(&ni)) = (order_idx.get(&cur), order_idx.get(&next)) else {
                return false;
            };
            if self.eh.as_ref().is_some_and(|eh| {
                eh.enclosing.get(&cur) != eh.enclosing.get(&next)
                    || eh.boundary_after.contains_key(&ci)
                    || eh.boundary_before.contains_key(&ni)
                    || eh.finally_redirects.contains_key(&(cur, next))
            }) {
                return false;
            }
            if self.edge_place_loads.contains_key(&(cur, next))
                || self.edge_stack_stores.contains_key(&(cur, next))
                || self.block_end_counter_steps.contains_key(&cur)
            {
                return false;
            }
            !by_block.get(&next).is_some_and(|os| {
                os.iter().any(|&o| {
                    let op = self.op(o);
                    op.code() == OpCode::Multiequal
                        && op.get_out().is_some_and(|v| self.space(v) != "ram")
                })
            })
        };
        let mut merged_into_pred: HashSet<i32> = HashSet::default();
        for &b in order {
            if let Some([next]) = emitted_succs.get(&b).map(Vec::as_slice)
                && can_merge(b, *next)
            {
                merged_into_pred.insert(*next);
            }
        }
        let mut visited_blocks: HashSet<i32> = HashSet::default();
        let mut superblocks: Vec<Vec<OpId>> = Vec::new();
        let mut op_sb: HashMap<OpId, (usize, usize)> = HashMap::default();
        let mut push_chain = |start: i32, visited: &mut HashSet<i32>| {
            let mut sb_ops = Vec::new();
            let sb_idx = superblocks.len();
            let mut cur = start;
            loop {
                if !visited.insert(cur) {
                    break;
                }
                for &o in by_block.get(&cur).unwrap_or(&empty) {
                    if !self.dropped.contains(&o) {
                        op_sb.insert(o, (sb_idx, sb_ops.len()));
                        sb_ops.push(o);
                    }
                }
                if let Some([next]) = emitted_succs.get(&cur).map(Vec::as_slice)
                    && can_merge(cur, *next)
                    && !visited.contains(next)
                {
                    cur = *next;
                } else {
                    break;
                }
            }
            superblocks.push(sb_ops);
        };
        for &b in order {
            if !merged_into_pred.contains(&b) && !visited_blocks.contains(&b) {
                push_chain(b, &mut visited_blocks);
            }
        }
        // Fallback for any isolated cycle of single-pred/single-succ blocks.
        for &b in order {
            if !visited_blocks.contains(&b) {
                push_chain(b, &mut visited_blocks);
            }
        }

        // Count definitions per high variable and identify variables pinned to
        // arguments, stack slots, snapshots, inductions, or EH reloads.
        let mut def_count: HashMap<u32, usize> = HashMap::default();
        let mut pinned_highs: HashSet<u32> = HashSet::default();
        let mut multiequal_highs: HashSet<u32> = HashSet::default();
        for &h in self.arg_of_high.keys() {
            pinned_highs.insert(h);
        }
        for &h in self.inductions.keys().chain(self.induction_start.values()) {
            pinned_highs.insert(h);
        }
        for (&h, ms) in &self.members {
            if ms.iter().any(|&m| self.space(m) == "stack") {
                pinned_highs.insert(h);
            }
        }
        for &v in self.snaps.keys().chain(self.addr_snap_vns.iter()) {
            if let Some(h) = self.key(v) {
                pinned_highs.insert(h);
            }
        }
        if let Some(ref eh) = self.eh {
            for &v in eh.catch_ex_loads.keys() {
                if let Some(h) = self.key(v) {
                    pinned_highs.insert(h);
                }
            }
            for h in &eh.handler_values {
                let set = h.at_start.values().chain(h.after.values());
                pinned_highs.extend(set.chain([&h.out]).filter_map(|&v| self.key(v)));
            }
            for reloads in eh.finally_reloads.values() {
                for &(out, ptr) in reloads {
                    if let Some(h) = self.key(out) {
                        pinned_highs.insert(h);
                    }
                    if let Some(h) = self.key(ptr) {
                        pinned_highs.insert(h);
                    }
                }
            }
        }
        for loads in self.edge_place_loads.values() {
            for item in loads {
                if let Some(h) = self.key(item.target) {
                    pinned_highs.insert(h);
                }
                for u in item.source.varnodes() {
                    if let Some(h) = self.key(u) {
                        pinned_highs.insert(h);
                    }
                }
            }
        }
        for stores in self.edge_stack_stores.values() {
            for &(out, val) in stores {
                if let Some(h) = self.key(out) {
                    pinned_highs.insert(h);
                }
                if let Some(h) = self.key(val) {
                    pinned_highs.insert(h);
                }
            }
        }
        for &b in order {
            for &o in by_block.get(&b).unwrap_or(&empty) {
                if self.dropped.contains(&o) {
                    continue;
                }
                let op = self.op(o);
                if op.code() == OpCode::Multiequal {
                    if let Some(out) = op.get_out() {
                        // Match `emit`'s block-order `sem` evaluation on phi
                        // nodes before copy propagation inspects later ops.
                        let _ = self.sem(out);
                        if let Some(h) = self.key(out) {
                            multiequal_highs.insert(h);
                        }
                    }
                    continue;
                }
                if op.code() == OpCode::Indirect {
                    if self.folded_stack_store(op)
                        && let Some(out) = op.get_out()
                        && let Some(h) = self.key(out)
                    {
                        *def_count.entry(h).or_insert(0) += 1;
                    }
                    continue;
                }
                if let Some(out) = op.get_out()
                    && self.space(out) != "ram"
                    && let Some(h) = self.key(out)
                {
                    *def_count.entry(h).or_insert(0) += 1;
                }
            }
        }

        // Phase 1: SSA copy propagation for `Copy`/`Cast` ops whose source
        // variable is never overwritten while the copy is live.
        self.plan_copy_aliases(
            &superblocks,
            &active_ops,
            &op_sb,
            &def_count,
            &pinned_highs,
            &multiequal_highs,
        )?;

        // Phase 2: SSA deferred single-use expression inlining within each
        // linear superblock.
        self.plan_deferred_exprs(
            order,
            by_block,
            &superblocks,
            successors,
            forced,
            &active_ops,
            &op_block,
            &op_sb,
            &pinned_highs,
        )?;
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn plan_copy_aliases(
        &mut self,
        superblocks: &[Vec<OpId>],
        active_ops: &HashSet<OpId>,
        op_sb: &HashMap<OpId, (usize, usize)>,
        def_count: &HashMap<u32, usize>,
        pinned_highs: &HashSet<u32>,
        multiequal_highs: &HashSet<u32>,
    ) -> R<()> {
        for (sb_idx, ops) in superblocks.iter().enumerate() {
            for (i, &o) in ops.iter().enumerate() {
                if self.dropped.contains(&o)
                    || self.struct_writes.contains_key(&o)
                    || self.synthetic_calls.contains_key(&o)
                    || self.ext_calls.contains_key(&o)
                    || self.plans.contains_key(&o)
                    || self.base_plans.contains_key(&o)
                    || self.addr_snap_ops.contains_key(&o)
                {
                    continue;
                }
                let op = self.op(o);
                if !matches!(op.code(), OpCode::Copy | OpCode::Cast) {
                    continue;
                }
                let Some(v) = op.get_out() else { continue };
                if !matches!(self.space(v).as_str(), "register" | "unique" | "join")
                    || !self.is_needed(v)
                    || self.induction_start.contains_key(&v)
                    || self.induction_step.contains_key(&v)
                {
                    continue;
                }
                let Some(h_v) = self.key(v) else { continue };
                if pinned_highs.contains(&h_v) {
                    continue;
                }
                // Never alias a varnode that feeds a `Multiequal` (directly or
                // through `Indirect`): `edge_copies` skips copying when an
                // input shares the merge's high variable.
                if self.feeds_multiequal(v, active_ops) {
                    continue;
                }
                let raw_src = op.get_in(0);
                let src = self.resolve_alias(raw_src);
                if src == v || self.f.vn(src).is_constant() {
                    continue;
                }
                if self.space(src) == "stack" || self.space(src) == "ram" {
                    continue;
                }
                if self.byref_arg(v).ok().flatten().is_some()
                    || self.byref_arg(src).ok().flatten().is_some()
                {
                    continue;
                }
                if self.sem(v).ok() != Some(Sem::Value) || self.sem(src).ok() != Some(Sem::Value) {
                    continue;
                }
                if self.snaps.contains_key(&v)
                    || self.snaps.contains_key(&src)
                    || self.addr_snap_vns.contains(&v)
                    || self.addr_snap_vns.contains(&src)
                {
                    continue;
                }
                // Keep exact same managed type, non-narrow, non-struct so
                // downcasts, truncations, and struct copies never change.
                let (Ok(Some(tv)), Ok(Some(ts))) = (self.ty(v), self.ty(src)) else {
                    continue;
                };
                if tv != ts || is_narrow(&tv) || self.is_struct(&tv) {
                    continue;
                }
                // Check that `src` cannot be overwritten while `v` is live.
                let src_immutable = if let Some(h_src) = self.key(src) {
                    let dc = def_count.get(&h_src).copied().unwrap_or(0);
                    if self.arg_of_high.contains_key(&h_src) {
                        dc == 0 && !multiequal_highs.contains(&h_src)
                    } else {
                        !pinned_highs.contains(&h_src)
                            && !multiequal_highs.contains(&h_src)
                            && dc <= 1
                    }
                } else {
                    self.f.vn(src).is_input()
                };
                if !src_immutable {
                    let Some(h_src) = self.key(src) else {
                        continue;
                    };
                    // Allow same-superblock copy propagation when every use of
                    // `v` is in this superblock after `i` with no intervening
                    // write to `h_src`.
                    let mut max_use: Option<usize> = None;
                    let mut all_local = true;
                    for &u in self.f.vn(v).descend() {
                        if self.dropped.contains(&u) || self.struct_writes.contains_key(&u) {
                            all_local = false;
                            break;
                        }
                        if !active_ops.contains(&u) {
                            continue;
                        }
                        let Some(&(usb, up)) = op_sb.get(&u) else {
                            all_local = false;
                            break;
                        };
                        if usb != sb_idx || up <= i || self.op(u).code() == OpCode::Multiequal {
                            all_local = false;
                            break;
                        }
                        max_use = Some(max_use.map_or(up, |m| m.max(up)));
                    }
                    if !all_local {
                        continue;
                    }
                    let Some(last) = max_use else {
                        continue;
                    };
                    let clobbered = ops[i + 1..=last].iter().any(|&mid| {
                        if self.dropped.contains(&mid) || self.inline_skip.contains(&mid) {
                            return false;
                        }
                        let mop = self.op(mid);
                        if mop.code() == OpCode::Indirect && !self.folded_stack_store(mop) {
                            return false;
                        }
                        mop.get_out().and_then(|o| self.key(o)) == Some(h_src)
                    });
                    if clobbered {
                        continue;
                    }
                }
                self.copy_alias.insert(v, src);
                self.inline_skip.insert(o);
            }
        }
        Ok(())
    }

    fn feeds_multiequal(&self, root: VarnodeId, active_ops: &HashSet<OpId>) -> bool {
        let mut work = vec![root];
        let mut seen = HashSet::default();
        while let Some(v) = work.pop() {
            if !seen.insert(v) {
                continue;
            }
            for &u in self.f.vn(v).descend() {
                if !active_ops.contains(&u) {
                    continue;
                }
                let uop = self.op(u);
                if uop.code() == OpCode::Multiequal {
                    return true;
                }
                if uop.code() == OpCode::Indirect
                    && !self.folded_stack_store(uop)
                    && let Some(out) = uop.get_out()
                {
                    work.push(out);
                }
            }
        }
        false
    }

    #[allow(clippy::too_many_arguments)]
    fn plan_deferred_exprs(
        &mut self,
        order: &[i32],
        by_block: &std::collections::BTreeMap<i32, Vec<OpId>>,
        superblocks: &[Vec<OpId>],
        successors: &HashMap<i32, Vec<i32>>,
        forced: &HashMap<i32, i32>,
        active_ops: &HashSet<OpId>,
        op_block: &HashMap<OpId, i32>,
        op_sb: &HashMap<OpId, (usize, usize)>,
        pinned_highs: &HashSet<u32>,
    ) -> R<()> {
        let empty = Vec::new();
        // Reverse map: root -> all varnodes aliased to `root` (including `root`).
        let mut alias_group: HashMap<VarnodeId, Vec<VarnodeId>> = HashMap::default();
        for &v in self.copy_alias.keys() {
            let root = self.resolve_alias(v);
            alias_group.entry(root).or_default().push(v);
        }

        // Any varnode referenced as a `finally_reload` pointer must stay materialized.
        let mut reload_ptrs: HashSet<VarnodeId> = HashSet::default();
        if let Some(ref eh) = self.eh {
            for h in &eh.handler_values {
                for &v in h.at_start.values().chain(h.after.values()) {
                    reload_ptrs.insert(self.resolve_alias(v));
                }
            }
            for reloads in eh.finally_reloads.values() {
                for &(_, ptr) in reloads {
                    reload_ptrs.insert(self.resolve_alias(ptr));
                }
            }
        }
        // Pre-scan synthetic operand readers (`plans`, `base_plans`,
        // `struct_writes`, `delegate_invoke`, `receivers`) whose runtime reads
        // are not listed in the op's raw P-code inputs (e.g. `plans` reads
        // arguments from `self.dropped` field stores that follow the call).
        let mut extra_users: HashMap<VarnodeId, Vec<OpId>> = HashMap::default();
        // A cast or null check at the end of a block reads its object, and
        // a null check kept at an outlined `NullCheck` call reads its value.
        let block_checks: Vec<(i32, VarnodeId)> = self
            .cast_checks
            .iter()
            .map(|(&b, &(object, _))| (b, object))
            .chain(self.null_checks.iter().map(|(&b, &x)| (b, x)))
            .chain(
                self.bounds_checks
                    .iter()
                    .flat_map(|(&b, &(array, at, _))| [(b, array), (b, at)]),
            )
            .collect();
        for (b, object) in block_checks {
            let user = match self.checks_after.get(&b) {
                Some(to) => by_block.get(to).and_then(|ops| ops.first()),
                None => by_block.get(&b).and_then(|ops| ops.last()),
            };
            if let Some(&last) = user {
                extra_users
                    .entry(self.resolve_alias(object))
                    .or_default()
                    .push(last);
            }
        }
        for (&o, &x) in &self.null_check_ops {
            extra_users
                .entry(self.resolve_alias(x))
                .or_default()
                .push(o);
        }
        for &b in order {
            for &o in by_block.get(&b).unwrap_or(&empty) {
                if self.dropped.contains(&o) || self.inline_skip.contains(&o) {
                    continue;
                }
                if let Some((_, receiver)) = self.synthetic_calls.get(&o) {
                    extra_users
                        .entry(self.resolve_alias(*receiver))
                        .or_default()
                        .push(o);
                    continue;
                }
                if let Some(ec) = self.ext_calls.get(&o) {
                    let mut tmp = Vec::new();
                    self.ext_call_inputs(ec, &mut tmp);
                    for a in tmp {
                        extra_users
                            .entry(self.resolve_alias(a))
                            .or_default()
                            .push(o);
                    }
                    continue;
                }
                if let Some((_, args)) = self.plans.get(&o).or(self.base_plans.get(&o)) {
                    let args = args.clone();
                    for a in args {
                        extra_users
                            .entry(self.resolve_alias(a))
                            .or_default()
                            .push(o);
                    }
                    continue;
                }
                if let Some(Some(cw)) = self.struct_writes.get(&o) {
                    let mut tmp = Vec::new();
                    self.coalesced_write_inputs(cw, &mut tmp);
                    for a in tmp {
                        extra_users
                            .entry(self.resolve_alias(a))
                            .or_default()
                            .push(o);
                    }
                    continue;
                }
                let uop = self.op(o);
                if uop.code() == OpCode::Callind
                    && let Ok(Some((d, _, _, args, result))) = self.delegate_invoke(o)
                {
                    extra_users
                        .entry(self.resolve_alias(d))
                        .or_default()
                        .push(o);
                    for a in args.into_iter().chain(result) {
                        extra_users
                            .entry(self.resolve_alias(a))
                            .or_default()
                            .push(o);
                    }
                    continue;
                }
                if let Some(&(_, val, _)) = self.fake_boxes.get(&o) {
                    extra_users
                        .entry(self.resolve_alias(val))
                        .or_default()
                        .push(o);
                }
                if let Some(&recv) = self.receivers.get(&o) {
                    let in_inputs = (1..uop.num_input()).any(|k| {
                        uop.get_in(k) == recv
                            && !self.dead_args.contains(&(o, k))
                            && !matches!(
                                self.sem(uop.get_in(k)).ok(),
                                Some(Sem::VSlot { .. } | Sem::GenericVirtual { .. })
                            )
                    });
                    if !in_inputs {
                        extra_users
                            .entry(self.resolve_alias(recv))
                            .or_default()
                            .push(o);
                    }
                }
            }
        }

        // Pre-compute each op's intrinsic effect level and written high variable.
        let mut op_effect: HashMap<OpId, Effect> = HashMap::default();
        let mut op_writes: HashMap<OpId, Option<u32>> = HashMap::default();
        for &b in order {
            for &o in by_block.get(&b).unwrap_or(&empty) {
                if self.dropped.contains(&o) || self.inline_skip.contains(&o) {
                    continue;
                }
                let mut eff = self.intrinsic_effect(o).unwrap_or(Effect::SideEffect);
                // A check that can raise: no call may move past it.
                let checks = self.null_check_ops.contains_key(&o)
                    || (self.op(o).code() == OpCode::Cbranch
                        && (self.cast_checks.contains_key(&b)
                            || self.null_checks.contains_key(&b)
                            || self.bounds_checks.contains_key(&b)));
                if checks && eff == Effect::Pure {
                    eff = Effect::ReadsMem;
                }
                op_effect.insert(o, eff);
                let op = self.op(o);
                let w = if op.code() == OpCode::Indirect {
                    if self.folded_stack_store(op) {
                        op.get_out().and_then(|v| self.key(v))
                    } else {
                        None
                    }
                } else if matches!(op.code(), OpCode::Multiequal | OpCode::Store) {
                    None
                } else {
                    op.get_out()
                        .filter(|&v| self.space(v) != "ram")
                        .and_then(|v| self.key(v))
                };
                op_writes.insert(o, w);
            }
        }

        // Walk each linear superblock forward so any deferred child op's effect
        // level and read-set automatically propagate into its parent op before
        // the parent itself is considered for deferral.
        let mut tree_effect: HashMap<OpId, Effect> = HashMap::default();
        let mut tree_reads: HashMap<OpId, (HashSet<u32>, bool)> = HashMap::default();

        for (sb_idx, ops) in superblocks.iter().enumerate() {
            for (i, &def) in ops.iter().enumerate() {
                if self.dropped.contains(&def)
                    || self.inline_skip.contains(&def)
                    || self.struct_writes.contains_key(&def)
                    || self.synthetic_calls.contains_key(&def)
                    || self.ext_calls.contains_key(&def)
                    || self.plans.contains_key(&def)
                    || self.base_plans.contains_key(&def)
                    || self.addr_snap_ops.contains_key(&def)
                {
                    continue;
                }
                let op = self.op(def);
                let Some(v) = op.get_out() else { continue };
                if !matches!(self.space(v).as_str(), "register" | "unique" | "join")
                    || !self.is_needed(v)
                    || self.coalesced_dead.contains(&v)
                    || self.induction_start.contains_key(&v)
                    || self.induction_step.contains_key(&v)
                    || reload_ptrs.contains(&v)
                {
                    continue;
                }
                let Some(h_v) = self.key(v) else { continue };
                if pinned_highs.contains(&h_v) {
                    continue;
                }
                if self.sem(v).ok() != Some(Sem::Value) {
                    continue;
                }
                let Ok(Some(tv)) = self.ty(v) else { continue };
                if is_narrow(&tv) || self.is_struct(&tv) || tv == Ty::Primitive(kind::VOID) {
                    continue;
                }
                let Ok(Some(own_eff)) = self.deferrable_op_effect(def, v) else {
                    continue;
                };

                // Find all effective emitting users of `v` (including through
                // copy aliases and transparent non-emitting `Sem::Addr`/`Klass`
                // chains).
                let Ok(Some(users)) = self.effective_users(
                    v,
                    &alias_group,
                    &extra_users,
                    active_ops,
                    op_block,
                    successors,
                    forced,
                ) else {
                    continue;
                };
                if users.len() != 1 {
                    continue;
                }
                let user = users[0];
                let Some(&(usb, j)) = op_sb.get(&user) else {
                    continue;
                };
                if usb != sb_idx || j <= i {
                    continue;
                }
                let Some(&user_blk) = op_block.get(&user) else {
                    continue;
                };

                // Compute transitive effect & reads of `def` (including any
                // already-deferred children whose user is `def`).
                let mut eff = own_eff;
                let mut reads_highs: HashSet<u32> = HashSet::default();
                let mut reads_stack = false;
                if self
                    .collect_op_reads(
                        def,
                        &tree_effect,
                        &tree_reads,
                        &mut eff,
                        &mut reads_highs,
                        &mut reads_stack,
                    )
                    .is_err()
                {
                    continue;
                }

                if !self
                    .valid_defer_target(user, user_blk, eff, successors, forced)
                    .unwrap_or(false)
                {
                    continue;
                }

                // Verify every intervening op `ops[i+1..j]` is compatible with
                // moving `def` (with transitive effect `eff`) to `user`.
                let mut ok = true;
                for &mid in &ops[i + 1..j] {
                    if self.dropped.contains(&mid)
                        || matches!(self.struct_writes.get(&mid), Some(None))
                        || matches!(self.zeroings.get(&mid), Some(None))
                    {
                        continue;
                    }
                    // Copy-aliased ops emit nothing; deferred ops STILL execute
                    // inside their user, so check their effect!
                    if self.inline_skip.contains(&mid) && !self.deferred_ops.contains(&mid) {
                        continue;
                    }
                    if self.is_noop_op(mid) {
                        continue;
                    }
                    let mid_eff = tree_effect
                        .get(&mid)
                        .copied()
                        .or_else(|| op_effect.get(&mid).copied())
                        .unwrap_or(Effect::SideEffect);
                    // A local stack-struct `initobj` zeroing never modifies heap
                    // memory or throws, so a pure heap `ReadsMem` op that does
                    // not read stack/byref can safely cross it.
                    let is_local_zeroing = matches!(self.zeroings.get(&mid), Some(Some(_)));
                    match eff {
                        Effect::Pure => {
                            if reads_stack && mid_eff == Effect::SideEffect {
                                ok = false;
                                break;
                            }
                        }
                        Effect::ReadsMem => {
                            if mid_eff == Effect::SideEffect && !(is_local_zeroing && !reads_stack)
                            {
                                ok = false;
                                break;
                            }
                        }
                        Effect::SideEffect => {
                            if mid_eff != Effect::Pure {
                                ok = false;
                                break;
                            }
                        }
                    }
                    if let Some(Some(wh)) = op_writes.get(&mid)
                        && reads_highs.contains(wh)
                    {
                        ok = false;
                        break;
                    }
                }
                if !ok {
                    continue;
                }

                // Defer `def`!
                tree_effect.insert(def, eff);
                tree_reads.insert(def, (reads_highs, reads_stack));
                self.deferred_ops.insert(def);
                self.deferred_vn.insert(v, def);
                self.inline_skip.insert(def);
            }
        }
        Ok(())
    }

    fn is_noop_op(&mut self, o: OpId) -> bool {
        if self.addr_snap_ops.contains_key(&o) {
            return false;
        }
        let op = self.op(o);
        if matches!(
            op.code(),
            OpCode::Call
                | OpCode::Callind
                | OpCode::Store
                | OpCode::Return
                | OpCode::Branch
                | OpCode::Cbranch
                | OpCode::Branchind
                | OpCode::Multiequal
                | OpCode::Indirect
        ) {
            return false;
        }
        let Some(out) = op.get_out() else {
            return false;
        };
        if self.space(out) == "stack" || self.space(out) == "ram" {
            return false;
        }
        if !self.is_needed(out) || self.coalesced_dead.contains(&out) {
            return true;
        }
        !self.induction_start.contains_key(&out)
            && !self.induction_step.contains_key(&out)
            && matches!(
                self.sem(out).ok(),
                Some(
                    Sem::Addr(_)
                        | Sem::Statics(_)
                        | Sem::Klass(_)
                        | Sem::VSlot { .. }
                        | Sem::GenericVirtual { .. }
                        | Sem::ClassField { .. }
                        | Sem::ClassTy(_)
                        | Sem::TypeTy(_)
                        | Sem::MethodClass(_)
                        | Sem::MethodSlot(_)
                        | Sem::SpecClassRgctx(_)
                        | Sem::RgctxMethod(_)
                        | Sem::RgctxFn(_)
                        | Sem::Ignore
                )
            )
    }

    fn intrinsic_effect(&mut self, o: OpId) -> R<Effect> {
        if self.addr_snap_ops.contains_key(&o) {
            return Ok(Effect::SideEffect);
        }
        if matches!(self.struct_writes.get(&o), Some(None))
            || matches!(self.zeroings.get(&o), Some(None))
        {
            return Ok(Effect::Pure);
        }
        if self.struct_writes.contains_key(&o)
            || self.synthetic_calls.contains_key(&o)
            || self.ext_calls.contains_key(&o)
            || self.plans.contains_key(&o)
            || self.base_plans.contains_key(&o)
        {
            return Ok(Effect::SideEffect);
        }
        let op = self.op(o);
        Ok(match op.code() {
            OpCode::Store | OpCode::Callind | OpCode::Return | OpCode::Branchind => {
                Effect::SideEffect
            }
            OpCode::Call => {
                if self.is_metadata_init(op)? || self.upkeep(op)?.is_some() {
                    Effect::Pure
                } else if matches!(
                    self.rt.helper(self.target(op)),
                    Some(
                        Helper::ClassInit
                            | Helper::ObjectNew
                            | Helper::WriteBarrier
                            | Helper::NullCheck
                            | Helper::MemoryBarrier
                            | Helper::MethodRgctxInit
                            | Helper::ClassInitReturn
                            | Helper::GetGenericVirtualMethod
                            | Helper::CxaEndCatch
                    )
                ) {
                    Effect::Pure
                } else {
                    Effect::SideEffect
                }
            }
            OpCode::Indirect => {
                if self.folded_stack_store(op) {
                    Effect::SideEffect
                } else {
                    Effect::Pure
                }
            }
            OpCode::Load => {
                // A load of several fields copies them out where it is.
                if let Some(out) = op.get_out()
                    && !matches!(self.sem(out)?, Sem::Value | Sem::Wide(_))
                {
                    Effect::Pure
                } else {
                    Effect::ReadsMem
                }
            }
            // Integer division/remainder can throw DivideByZeroException.
            OpCode::IntDiv | OpCode::IntSdiv | OpCode::IntRem | OpCode::IntSrem => {
                Effect::SideEffect
            }
            OpCode::Multiequal => Effect::Pure,
            _ => {
                if op.get_out().is_some_and(|out| self.space(out) == "stack") {
                    Effect::SideEffect
                } else {
                    let mut reads_stack = false;
                    for i in 0..op.num_input() {
                        let inp = op.get_in(i);
                        if self.space(inp) == "stack" || self.byref_arg(inp)?.is_some() {
                            reads_stack = true;
                            break;
                        }
                    }
                    if reads_stack {
                        Effect::ReadsMem
                    } else {
                        Effect::Pure
                    }
                }
            }
        })
    }

    /// Returns `Some(effect)` if `def` is a branch-free value-producing op that
    /// can be emitted on demand inside `load(v, want)`.
    fn deferrable_op_effect(&mut self, def: OpId, v: VarnodeId) -> R<Option<Effect>> {
        let op = self.op(def);
        match op.code() {
            OpCode::Copy | OpCode::Cast => {
                let src = op.get_in(0);
                if self.byref_arg(src)?.is_some() {
                    return Ok(None);
                }
                Ok(Some(Effect::Pure))
            }
            OpCode::IntAdd
            | OpCode::IntSub
            | OpCode::IntMult
            | OpCode::IntAnd
            | OpCode::IntOr
            | OpCode::IntXor
            | OpCode::IntLeft
            | OpCode::IntRight
            | OpCode::IntSright
            | OpCode::IntNegate
            | OpCode::Int2comp
            | OpCode::BoolNegate
            | OpCode::BoolAnd
            | OpCode::BoolOr
            | OpCode::BoolXor
            | OpCode::IntEqual
            | OpCode::IntNotequal
            | OpCode::IntLess
            | OpCode::IntSless
            | OpCode::IntLessequal
            | OpCode::IntSlessequal
            | OpCode::IntZext
            | OpCode::IntSext
            | OpCode::FloatAdd
            | OpCode::FloatSub
            | OpCode::FloatMult
            | OpCode::FloatDiv
            | OpCode::FloatNeg
            | OpCode::FloatAbs
            | OpCode::FloatSqrt
            | OpCode::FloatCeil
            | OpCode::FloatFloor
            | OpCode::FloatRound
            | OpCode::FloatTrunc
            | OpCode::FloatInt2float
            | OpCode::FloatFloat2float
            | OpCode::FloatEqual
            | OpCode::FloatNotequal
            | OpCode::FloatLess
            | OpCode::FloatLessequal
            | OpCode::FloatNan => Ok(Some(Effect::Pure)),
            OpCode::IntDiv | OpCode::IntSdiv | OpCode::IntRem | OpCode::IntSrem => {
                Ok(Some(Effect::SideEffect))
            }
            OpCode::Subpiece => {
                // Skip Subpiece of a multi-variable stack slot (handled specially).
                if self.space(op.get_in(0)) == "stack" {
                    return Ok(None);
                }
                Ok(Some(Effect::Pure))
            }
            OpCode::Load => {
                if self
                    .eh
                    .as_ref()
                    .is_some_and(|eh| eh.catch_ex_loads.contains_key(&v))
                {
                    return Ok(None);
                }
                let addr = op.get_in(1);
                if self.sem(addr)? == Sem::StringAddr {
                    return Ok(Some(Effect::Pure));
                }
                if let Sem::PlaceAddr(ty) = self.sem(addr)? {
                    if i64::from(self.f.vn(v).get_size()) == self.size_of(&ty) {
                        return Ok(Some(Effect::Pure));
                    }
                    return Ok(None);
                }
                let Some(place) = self.place_of(addr)? else {
                    // Reject conditional_places / rodata_table (they emit branches).
                    return Ok(None);
                };
                if matches!(place, Place::Stack(_)) {
                    return Ok(Some(Effect::ReadsMem));
                }
                // Check whole-struct promotion doesn't apply (already `!is_struct(tv)`).
                Ok(Some(Effect::ReadsMem))
            }
            OpCode::Call => {
                if self.is_metadata_init(op)? || self.upkeep(op)?.is_some() {
                    return Ok(None);
                }
                if self
                    .eh
                    .as_ref()
                    .is_some_and(|eh| eh.rethrow_calls.contains(&def))
                {
                    return Ok(None);
                }
                if let Some(h) = self.rt.helper(self.target(op)) {
                    match h {
                        Helper::Box | Helper::Unbox | Helper::NewArray | Helper::IsInst => {
                            return Ok(Some(Effect::SideEffect));
                        }
                        Helper::Libm(m) if !matches!(m, MathFn::Sincos { .. }) => {
                            return Ok(Some(Effect::SideEffect));
                        }
                        _ => return Ok(None),
                    }
                }
                let Some(c) = self.callee(op)? else {
                    return Ok(None);
                };
                if c.ret == Ty::Primitive(kind::VOID) || self.is_struct(&c.ret) {
                    return Ok(None);
                }
                Ok(Some(Effect::SideEffect))
            }
            OpCode::Callind => {
                // Only defer non-struct, non-void virtual/delegate calls.
                Ok(Some(Effect::SideEffect))
            }
            _ => Ok(None),
        }
    }

    fn valid_defer_target(
        &mut self,
        user: OpId,
        block: i32,
        eff: Effect,
        successors: &HashMap<i32, Vec<i32>>,
        forced: &HashMap<i32, i32>,
    ) -> R<bool> {
        let op = self.op(user);
        match op.code() {
            OpCode::Multiequal
            | OpCode::Indirect
            | OpCode::Branch
            | OpCode::FloatNan
            | OpCode::Copy
            | OpCode::Cast => {
                return Ok(false);
            }
            OpCode::Cbranch => {
                if forced.contains_key(&block)
                    || successors.get(&block).is_none_or(|s| s.len() <= 1)
                    || self
                        .eh
                        .as_ref()
                        .is_some_and(|eh| eh.endfinally_ops.contains(&user))
                {
                    return Ok(false);
                }
            }
            OpCode::Return => {
                let ret = self.sig.ret.ty.clone();
                if self.returns_indirect()
                    || ret == Ty::Primitive(kind::VOID)
                    || self.is_empty_struct(&ret)
                {
                    return Ok(false);
                }
            }
            OpCode::Store => {
                if eff == Effect::SideEffect {
                    let place = self.place_of(op.get_in(1))?;
                    if place.is_none() {
                        return Ok(false);
                    }
                }
            }
            OpCode::Call => {
                if eff == Effect::SideEffect
                    && (self.is_metadata_init(op)?
                        || self.upkeep(op)?.is_some()
                        || matches!(
                            self.rt.helper(self.target(op)),
                            Some(
                                Helper::ClassInit
                                    | Helper::ObjectNew
                                    | Helper::WriteBarrier
                                    | Helper::NullCheck
                                    | Helper::MemoryBarrier
                                    | Helper::MethodRgctxInit
                                    | Helper::ClassInitReturn
                                    | Helper::GetGenericVirtualMethod
                                    | Helper::CxaEndCatch
                            )
                        ))
                {
                    return Ok(false);
                }
            }
            _ => {}
        }
        if eff == Effect::SideEffect
            && (self.struct_writes.contains_key(&user)
                || self.synthetic_calls.contains_key(&user)
                || self.ext_calls.contains_key(&user)
                || self.plans.contains_key(&user)
                || self.base_plans.contains_key(&user))
        {
            return Ok(false);
        }
        Ok(true)
    }

    /// Collects every effective emitting user of `root` (and its copy aliases),
    /// tracing transparently through non-emitting `Sem::Addr` / `Sem::VSlot` /
    /// `Sem::GenericVirtual` / `Sem::ClassField` chains. Returns `None` if a
    /// chain is too deep or encounters an ambiguous/non-inlinable use.
    fn effective_users(
        &mut self,
        root: VarnodeId,
        alias_group: &HashMap<VarnodeId, Vec<VarnodeId>>,
        extra_users: &HashMap<VarnodeId, Vec<OpId>>,
        active_ops: &HashSet<OpId>,
        op_block: &HashMap<OpId, i32>,
        successors: &HashMap<i32, Vec<i32>>,
        forced: &HashMap<i32, i32>,
    ) -> R<Option<Vec<OpId>>> {
        let mut work: Vec<VarnodeId> = vec![root];
        if let Some(aliases) = alias_group.get(&root) {
            work.extend(aliases.iter().copied());
        }
        let mut seen_vns: HashSet<VarnodeId> = HashSet::default();
        let mut users: Vec<OpId> = Vec::new();
        while let Some(v) = work.pop() {
            if !seen_vns.insert(v) {
                continue;
            }
            if let Some(eops) = extra_users.get(&v) {
                users.extend(eops.iter().copied());
            }
            let descend: Vec<OpId> = self.f.vn(v).descend().to_vec();
            for u in descend {
                if !active_ops.contains(&u) {
                    continue;
                }
                if self.inline_skip.contains(&u) && !self.deferred_ops.contains(&u) {
                    // Copy-propagated op: its output is already in `alias_group`.
                    continue;
                }
                if let Some(None) = self.struct_writes.get(&u) {
                    // Consumed sub-op of a coalesced struct write.
                    continue;
                }
                let uop = self.op(u);
                if uop.code() == OpCode::Cbranch {
                    let ublk = op_block[&u];
                    if forced.contains_key(&ublk)
                        || successors.get(&ublk).is_none_or(|s| s.len() <= 1)
                        || self
                            .eh
                            .as_ref()
                            .is_some_and(|eh| eh.endfinally_ops.contains(&u))
                    {
                        continue;
                    }
                }
                if uop.code() == OpCode::Indirect && !self.folded_stack_store(uop) {
                    if let Some(out) = uop.get_out() {
                        work.push(out);
                    }
                    continue;
                }
                if uop.code() == OpCode::Call {
                    if matches!(
                        self.rt.helper(self.target(uop)),
                        Some(
                            Helper::NullCheck
                                | Helper::MemoryBarrier
                                | Helper::WriteBarrier
                                | Helper::ClassInit,
                        )
                    ) {
                        continue;
                    }
                    // Transparent runtime dispatch lookups (interface/generic
                    // virtual method lookup) emit no C# code of their own.
                    if let Some(out) = uop.get_out()
                        && (self.upkeep(uop).ok().flatten().is_some()
                            || self.rt.helper(self.target(uop))
                                == Some(Helper::GetGenericVirtualMethod))
                        && matches!(
                            self.sem(out).ok(),
                            Some(
                                Sem::VSlot { .. }
                                    | Sem::GenericVirtual { .. }
                                    | Sem::Klass(_)
                                    | Sem::ClassField { .. }
                                    | Sem::Ignore
                            )
                        )
                    {
                        work.push(out);
                        continue;
                    }
                }
                // Check if `u` is a transparent non-emitting address/vslot op,
                // or a dead op with no downstream active uses.
                if !matches!(
                    uop.code(),
                    OpCode::Call
                        | OpCode::Callind
                        | OpCode::Store
                        | OpCode::Return
                        | OpCode::Cbranch
                        | OpCode::Branch
                        | OpCode::Branchind
                        | OpCode::Multiequal
                        | OpCode::Indirect
                ) && let Some(out) = uop.get_out()
                {
                    let sem_out = self.sem(out).ok();
                    // `Sem::Packed` / `Sem::Wide` / `Sem::Uninit` ops may read
                    // their inputs multiple times (once per struct field).
                    if matches!(sem_out, Some(Sem::Packed | Sem::Wide(_) | Sem::Uninit(_))) {
                        return Ok(None);
                    }
                    let is_transparent = !self.induction_start.contains_key(&out)
                        && !self.induction_step.contains_key(&out)
                        && matches!(
                            sem_out,
                            Some(
                                Sem::Addr(_)
                                    | Sem::Statics(_)
                                    | Sem::Klass(_)
                                    | Sem::VSlot { .. }
                                    | Sem::GenericVirtual { .. }
                                    | Sem::ClassField { .. }
                                    | Sem::ClassTy(_)
                                    | Sem::TypeTy(_)
                                    | Sem::MethodClass(_)
                                    | Sem::MethodSlot(_)
                                    | Sem::SpecClassRgctx(_)
                                    | Sem::RgctxMethod(_)
                                    | Sem::RgctxFn(_)
                                    | Sem::Ignore
                            )
                        );
                    if is_transparent {
                        let count = (0..uop.num_input()).filter(|&k| uop.get_in(k) == v).count();
                        if count > 1 {
                            return Ok(None);
                        }
                        work.push(out);
                        continue;
                    }
                    if self.space(out) != "stack"
                        && self.space(out) != "ram"
                        && (!self.is_needed(out) || self.coalesced_dead.contains(&out))
                    {
                        // Even when `out` itself is not in `self.needed` (e.g.
                        // `IntMult(idx, 8)` consumed via `Index::Value` or a
                        // `Load` consumed via `type_test`), still follow `out`
                        // to discover any downstream active users!
                        let count = (0..uop.num_input()).filter(|&k| uop.get_in(k) == v).count();
                        if count > 1 {
                            return Ok(None);
                        }
                        work.push(out);
                        continue;
                    }
                    // Even when `u` IS emitted (`is_needed(out)`), `linear()` /
                    // `scaled()` / `unwrap_index()`, `part_of_op()`, or
                    // `masked_bool()` can strip `u` and reload `v` a second
                    // time. Check each stripping family precisely so plain
                    // arithmetic before a scalar `Callind` is not rejected.
                    let stripped_addr = matches!(
                        uop.code(),
                        OpCode::IntMult
                            | OpCode::IntLeft
                            | OpCode::IntAdd
                            | OpCode::IntZext
                            | OpCode::IntSext
                            | OpCode::Copy
                            | OpCode::Cast
                    ) && self.feeds_addr(out, active_ops);
                    let stripped_packed = matches!(
                        uop.code(),
                        OpCode::IntLeft
                            | OpCode::IntRight
                            | OpCode::IntOr
                            | OpCode::IntAnd
                            | OpCode::IntZext
                            | OpCode::IntSext
                            | OpCode::Piece
                            | OpCode::Subpiece
                            | OpCode::Copy
                            | OpCode::Cast
                    ) && self.feeds_packed(out, active_ops);
                    let stripped_bool =
                        matches!(uop.code(), OpCode::IntZext | OpCode::Copy | OpCode::Cast)
                            && self.feeds_masked_bool(out, active_ops);
                    if stripped_addr || stripped_packed || stripped_bool {
                        return Ok(None);
                    }
                }
                if uop.code() == OpCode::Store {
                    // Wide/struct stores (`store_fields`) and conditional
                    // stores may evaluate both their address (base/index) and
                    // their value operand multiple times (once per field/arm).
                    let value = uop.get_in(2);
                    if self.structy(value).unwrap_or(true)
                        || self.place_of(uop.get_in(1)).ok().flatten().is_none_or(|p| {
                            !matches!(p, Place::Stack(_))
                                && self.place_ty(&p).is_some_and(|t| {
                                    i64::from(self.f.vn(value).get_size()) > self.size_of(&t)
                                })
                        })
                    {
                        return Ok(None);
                    }
                }
                // Count how many active operand slots of `u` read `v`.
                // `plans`, `base_plans`, `struct_writes`, and `delegate_invoke`
                // are already counted precisely via `extra_users`.
                let count = if self.plans.contains_key(&u)
                    || self.base_plans.contains_key(&u)
                    || self.struct_writes.contains_key(&u)
                    || self.synthetic_calls.contains_key(&u)
                    || self.ext_calls.contains_key(&u)
                {
                    0
                } else if uop.code() == OpCode::Callind {
                    if self.delegate_invoke(u).ok().flatten().is_some() {
                        0
                    } else {
                        // For virtual/interface calls, input 0 (the vtable
                        // function pointer) and any VSlot/GenericVirtual
                        // MethodInfo input are dispatch metadata, not extra
                        // runtime loads of the receiver.
                        let mut c = 0usize;
                        for k in 1..uop.num_input() {
                            let inv = uop.get_in(k);
                            if inv == v
                                && !self.dead_args.contains(&(u, k))
                                && !matches!(
                                    self.sem(inv).ok(),
                                    Some(Sem::VSlot { .. } | Sem::GenericVirtual { .. })
                                )
                            {
                                c += 1;
                            }
                        }
                        c
                    }
                } else if uop.code() == OpCode::Call {
                    let fake_recv = self.fake_boxes.get(&u).map(|fb| fb.2);
                    let mut c = 0usize;
                    for k in 1..uop.num_input() {
                        if uop.get_in(k) == v
                            && !self.dead_args.contains(&(u, k))
                            && fake_recv != Some(k)
                        {
                            c += 1;
                        }
                    }
                    c
                } else {
                    (0..uop.num_input()).filter(|&k| uop.get_in(k) == v).count()
                };
                for _ in 0..count {
                    users.push(u);
                }
            }
        }
        Ok(Some(users))
    }

    /// Returns true if `root` flows into a `Sem::Addr` or a `Load`/`Store`
    /// address operand where `linear()` / `scaled()` / `unwrap_index()` may
    /// strip the op and reload its input directly.
    fn feeds_addr(&mut self, root: VarnodeId, active_ops: &HashSet<OpId>) -> bool {
        let mut work = vec![(root, 0usize)];
        let mut seen = HashSet::default();
        while let Some((v, depth)) = work.pop() {
            if depth > 6 || !seen.insert(v) {
                continue;
            }
            let descend: Vec<OpId> = self.f.vn(v).descend().to_vec();
            for u in descend {
                if !active_ops.contains(&u) {
                    continue;
                }
                let uop = self.op(u);
                if matches!(uop.code(), OpCode::Load | OpCode::Store) && uop.get_in(1) == v {
                    return true;
                }
                if let Some(out) = uop.get_out() {
                    if matches!(self.sem(out).ok(), Some(Sem::Addr(_))) {
                        return true;
                    }
                    if matches!(
                        uop.code(),
                        OpCode::IntMult
                            | OpCode::IntLeft
                            | OpCode::IntAdd
                            | OpCode::Ptradd
                            | OpCode::Ptrsub
                            | OpCode::IntZext
                            | OpCode::IntSext
                            | OpCode::Copy
                            | OpCode::Cast
                    ) {
                        work.push((out, depth + 1));
                    }
                }
            }
        }
        false
    }

    /// Returns true if `root` flows (through bit-packing / extension ops) into
    /// a `Sem::Packed`, wide/struct `Store`, or struct-taking `Call`/`Return`
    /// where `part_of_op()` may strip the op and reload its input directly.
    fn feeds_packed(&mut self, root: VarnodeId, active_ops: &HashSet<OpId>) -> bool {
        let mut work = vec![(root, 0usize)];
        let mut seen = HashSet::default();
        while let Some((v, depth)) = work.pop() {
            if depth > 6 || !seen.insert(v) {
                continue;
            }
            let descend: Vec<OpId> = self.f.vn(v).descend().to_vec();
            for u in descend {
                if !active_ops.contains(&u) {
                    continue;
                }
                let uop = self.op(u);
                if uop.code() == OpCode::Store
                    && uop.get_in(2) == v
                    && self.structy(v).unwrap_or(true)
                {
                    return true;
                }
                if uop.code() == OpCode::Return && self.is_struct(&self.sig.ret.ty) {
                    return true;
                }
                if uop.code() == OpCode::Call
                    && let Ok(Some(c)) = self.callee(uop)
                    && let Some(m) = self.rt.metadata.method(c.method)
                {
                    let (ca, ma) = c.spec.as_ref().map_or((&[][..], &[][..]), |s| {
                        (s.class_args.as_slice(), s.method_args.as_slice())
                    });
                    if (m.parameter_start..m.parameter_start + u32::from(m.parameter_count))
                        .filter_map(|i| self.rt.metadata.parameter(i))
                        .any(|p| {
                            let ty = super::subst(&self.rt.registration.ty(p.type_index), ca, ma);
                            self.is_struct(&ty)
                        })
                    {
                        return true;
                    }
                }
                if uop.code() == OpCode::Callind {
                    return true;
                }
                if let Some(out) = uop.get_out() {
                    if matches!(
                        self.sem(out).ok(),
                        Some(Sem::Packed | Sem::Wide(_) | Sem::Uninit(_))
                    ) {
                        return true;
                    }
                    if matches!(
                        uop.code(),
                        OpCode::IntLeft
                            | OpCode::IntRight
                            | OpCode::IntOr
                            | OpCode::IntAnd
                            | OpCode::IntZext
                            | OpCode::IntSext
                            | OpCode::Piece
                            | OpCode::Subpiece
                            | OpCode::Copy
                            | OpCode::Cast
                    ) {
                        work.push((out, depth + 1));
                    }
                }
            }
        }
        false
    }

    /// Returns true if `root` flows into a `masked_bool()` `IntAnd` that may
    /// strip `IntZext`/`Copy`/`Cast` and reload its input directly.
    fn feeds_masked_bool(&mut self, root: VarnodeId, active_ops: &HashSet<OpId>) -> bool {
        let mut work = vec![(root, 0usize)];
        let mut seen = HashSet::default();
        while let Some((v, depth)) = work.pop() {
            if depth > 4 || !seen.insert(v) {
                continue;
            }
            let descend: Vec<OpId> = self.f.vn(v).descend().to_vec();
            for u in descend {
                if !active_ops.contains(&u) {
                    continue;
                }
                let uop = self.op(u);
                if uop.code() == OpCode::IntAnd && self.masked_bool(uop).ok().flatten().is_some() {
                    return true;
                }
                if matches!(uop.code(), OpCode::IntZext | OpCode::Copy | OpCode::Cast)
                    && let Some(out) = uop.get_out()
                {
                    work.push((out, depth + 1));
                }
            }
        }
        false
    }

    /// Collects the transitive read-set (high variables and whether any stack
    /// slot / `byref` arg is read) and transitive effect level of `op`,
    /// recursively following transparent `Sem::Addr`/`Klass` ops and
    /// already-deferred child ops.
    fn collect_op_reads(
        &mut self,
        root: OpId,
        tree_effect: &HashMap<OpId, Effect>,
        tree_reads: &HashMap<OpId, (HashSet<u32>, bool)>,
        eff: &mut Effect,
        reads_highs: &mut HashSet<u32>,
        reads_stack: &mut bool,
    ) -> R<()> {
        let mut work_ops = vec![root];
        let mut seen_ops: HashSet<OpId> = HashSet::default();
        while let Some(o) = work_ops.pop() {
            if !seen_ops.insert(o) {
                continue;
            }
            let op = self.op(o);
            let start = i32::from(matches!(
                op.code(),
                OpCode::Call | OpCode::Load | OpCode::Store
            ));
            for k in start..op.num_input() {
                if matches!(op.code(), OpCode::Call | OpCode::Callind)
                    && (self.dead_args.contains(&(o, k))
                        || self.fake_boxes.get(&o).is_some_and(|fb| fb.2 == k))
                {
                    continue;
                }
                let raw = op.get_in(k);
                let v = self.resolve_alias(raw);
                if self.f.vn(v).is_constant() {
                    continue;
                }
                if self.space(v) == "stack" || self.byref_arg(v).ok().flatten().is_some() {
                    *reads_stack = true;
                }
                // An element's index is read itself, not what was scaled and
                // added up from it for the address.
                if let Some(Sem::Addr(Addr {
                    index: Some((Index::Value(i), _)),
                    ..
                })) = self.sem(v).ok()
                {
                    let i = self.resolve_alias(i);
                    if let Some((ch, cs)) = self.deferred_vn.get(&i).and_then(|d| tree_reads.get(d))
                    {
                        reads_highs.extend(ch.iter().copied());
                        *reads_stack |= *cs;
                    }
                    reads_highs.extend(self.key(i));
                }
                if let Some(&child_def) = self.deferred_vn.get(&v) {
                    if let Some(&ceff) = tree_effect.get(&child_def) {
                        *eff = (*eff).max(ceff);
                    }
                    if let Some((ch, cs)) = tree_reads.get(&child_def) {
                        reads_highs.extend(ch.iter().copied());
                        *reads_stack |= *cs;
                    }
                    continue;
                }
                if let Some(d) = self.f.vn(v).get_def()
                    && matches!(
                        self.sem(v).ok(),
                        Some(
                            Sem::Addr(_)
                                | Sem::Statics(_)
                                | Sem::Klass(_)
                                | Sem::VSlot { .. }
                                | Sem::GenericVirtual { .. }
                                | Sem::ClassField { .. }
                                | Sem::ClassTy(_)
                                | Sem::TypeTy(_)
                                | Sem::MethodClass(_)
                                | Sem::MethodSlot(_)
                                | Sem::SpecClassRgctx(_)
                                | Sem::RgctxMethod(_)
                                | Sem::RgctxFn(_)
                        )
                    )
                {
                    // A pointer stepped through an array is read as the
                    // index counted along with it.
                    if let Some(h) = self.key(v)
                        && self.inductions.contains_key(&h)
                    {
                        reads_highs.insert(h);
                    }
                    work_ops.push(d);
                    continue;
                }
                // A struct put together from scalars is read as those.
                if let Some(d) = self.f.vn(v).get_def()
                    && self.sem(v).ok() == Some(Sem::Packed)
                    && !matches!(
                        self.op(d).code(),
                        OpCode::Call
                            | OpCode::Callind
                            | OpCode::Load
                            | OpCode::Multiequal
                            | OpCode::Indirect
                    )
                {
                    work_ops.push(d);
                }
                if let Some(h) = self.key(v) {
                    reads_highs.insert(h);
                }
            }
        }
        Ok(())
    }

    /// Emits a deferred single-use expression `def` (which computes `v`) inline
    /// on the IL evaluation stack inside `load(v, want)`.
    pub(super) fn emit_deferred(&mut self, def: OpId, v: VarnodeId) -> R<()> {
        if !self.deferred_emitted.insert(def) {
            fail!("deferred op emitted more than once");
        }
        let prev_current = self.current;
        self.current = Some(def);
        self.inline_targets.push(v);
        let res = self.emit_deferred_body(def);
        self.inline_targets.pop();
        self.current = prev_current;
        res
    }

    fn emit_deferred_body(&mut self, o: OpId) -> R<()> {
        let op = self.op(o);
        let code = op.code();
        match code {
            OpCode::Copy | OpCode::Cast => {
                let v = op.get_out().unwrap();
                let src = op.get_in(0);
                let want = match self.ty(v)? {
                    Some(t) => Some(t),
                    None => self.use_type(v, 0)?,
                };
                self.load(src, want.as_ref())?;
                self.store(v)?;
                Ok(())
            }
            OpCode::Load => {
                let v = op.get_out().unwrap();
                if self.sem(op.get_in(1))? == Sem::StringAddr {
                    match self.slot_of(op.get_in(1))? {
                        Holder::Arg(a) => self.asm.ldarg(a),
                        Holder::Local(l) => self.asm.ldloc(l),
                    }
                    return self.store(v);
                }
                if matches!(self.sem(op.get_in(1))?, Sem::PlaceAddr(_)) {
                    let l = self.place_addr_local(op.get_in(1))?;
                    self.asm.ldloc(l);
                    return self.store(v);
                }
                match self.place_of(op.get_in(1))? {
                    Some(Place::Stack(slot)) => {
                        let want = self.ty(v)?;
                        let local = self.stack_local(slot, want.as_ref())?;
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
                        let whole = self.ty(v)?.filter(|w| self.is_struct(w)).and_then(|w| {
                            if self.size_of(&w) != i64::from(self.f.vn(v).get_size()) {
                                return None;
                            }
                            let outer = self.enclosing(&p, &w)?;
                            (self.inside(outer.clone(), &w, 0).as_ref() == Some(&p))
                                .then_some((outer, w))
                        });
                        match whole {
                            Some((outer, ty)) => self.load_struct(&outer, &ty)?,
                            None => self.load_place_as(&p, self.f.vn(v).get_size())?,
                        }
                    }
                    None => fail!("deferred load without place"),
                }
                self.store(v)
            }
            OpCode::Call => self.call(op),
            OpCode::Callind => self.call_indirect(op),
            _ => self.arithmetic(op),
        }
    }

    /// Emits a `Cbranch` condition, folding deferred `BoolNegate`, boolean
    /// `== 0`/`!= 0`, `masked_bool`, and negated comparisons (`!=`, `<=`) into
    /// the branch sense (`brtrue` vs `brfalse`) instead of emitting redundant
    /// `ldc.i4.0; ceq` inversions. For floating-point comparisons, derives the
    /// exact ordered/unordered CIL opcode from the machine condition code so
    /// NaN semantics are preserved. Returns the final `flip` sense.
    pub(super) fn emit_branch_condition(
        &mut self,
        cbranch_op: &PcodeOp,
        mut v: VarnodeId,
        mut flip: bool,
    ) -> R<bool> {
        let bool_ty = Some(Ty::Primitive(kind::BOOLEAN));
        for _ in 0..8 {
            v = self.resolve_alias(v);
            let Some(&def) = self.deferred_vn.get(&v) else {
                break;
            };
            let op = self.op(def);
            match op.code() {
                OpCode::BoolNegate => {
                    if !self.deferred_emitted.insert(def) {
                        break;
                    }
                    flip = !flip;
                    v = op.get_in(0);
                    continue;
                }
                OpCode::IntAnd if self.masked_bool(op)?.is_some() => {
                    let b = self.masked_bool(op)?.unwrap();
                    if !self.deferred_emitted.insert(def) {
                        break;
                    }
                    v = b;
                    continue;
                }
                OpCode::IntEqual | OpCode::IntNotequal if self.type_test(op)?.is_none() => {
                    let (a, b) = (op.get_in(0), op.get_in(1));
                    let bool_operand = if self.constant(b) == Some(0) && self.ty(a)? == bool_ty {
                        Some(a)
                    } else if self.constant(a) == Some(0) && self.ty(b)? == bool_ty {
                        Some(b)
                    } else {
                        None
                    };
                    if let Some(inner) = bool_operand {
                        if !self.deferred_emitted.insert(def) {
                            break;
                        }
                        if op.code() == OpCode::IntEqual {
                            flip = !flip;
                        }
                        v = inner;
                        continue;
                    }
                    if op.code() == OpCode::IntNotequal {
                        if !self.deferred_emitted.insert(def) {
                            break;
                        }
                        let prev = self.current;
                        self.current = Some(def);
                        self.emit_unnegated_compare(op, 1)?;
                        self.current = prev;
                        return Ok(!flip);
                    }
                }
                OpCode::IntSlessequal | OpCode::IntLessequal => {
                    if !self.deferred_emitted.insert(def) {
                        break;
                    }
                    let il = if op.code() == OpCode::IntSlessequal {
                        2
                    } else {
                        3
                    };
                    let prev = self.current;
                    self.current = Some(def);
                    self.emit_unnegated_compare(op, il)?;
                    self.current = prev;
                    return Ok(!flip);
                }
                OpCode::FloatLess
                | OpCode::FloatLessequal
                | OpCode::FloatEqual
                | OpCode::FloatNotequal => {
                    if !self.deferred_emitted.insert(def) {
                        break;
                    }
                    let jump_on_nan = self
                        .cbranch_float_jump_on_nan(cbranch_op, op, flip)
                        .or_else(|| {
                            self.float_compare_cset_nan(op)
                                .or_else(|| self.float_compare_flags_nan(op))
                                .map(|n| n ^ flip)
                        });
                    let (il, negate) = Self::float_compare_il(op.code(), flip, jump_on_nan);
                    let prev = self.current;
                    self.current = Some(def);
                    self.emit_unnegated_compare(op, il)?;
                    self.current = prev;
                    return Ok(negate);
                }
                _ => {}
            }
            break;
        }
        // If `v` is a non-deferred float comparison reused across multiple
        // `Cbranch`es with different ARM64 condition codes (e.g. one `fcmp`
        // feeding `csel mi`, `csel ge`, `csel pl`, `csel lt`), its stored
        // boolean may have the wrong NaN truth value for this branch. Re-emit
        // the comparison directly with this branch's exact ordered/unordered
        // CIL opcode when its operands are safely reloadable.
        {
            let mut cur = self.resolve_alias(v);
            let mut extra_flip = false;
            for _ in 0..4 {
                let Some(def_op) = self.def(cur) else {
                    break;
                };
                match def_op.code() {
                    OpCode::Copy | OpCode::Cast => cur = self.resolve_alias(def_op.get_in(0)),
                    OpCode::BoolNegate => {
                        extra_flip = !extra_flip;
                        cur = self.resolve_alias(def_op.get_in(0));
                    }
                    OpCode::FloatLess
                    | OpCode::FloatLessequal
                    | OpCode::FloatEqual
                    | OpCode::FloatNotequal => {
                        let total_flip = flip ^ extra_flip;
                        if let Some(&stored_nan) = self.float_cmp_nan.get(&cur)
                            && let Some(want_jump) =
                                self.cbranch_float_jump_on_nan(cbranch_op, def_op, total_flip)
                            && (stored_nan ^ total_flip) != want_jump
                            && self.can_reload_float_operand(def_op.get_in(0))
                            && self.can_reload_float_operand(def_op.get_in(1))
                        {
                            let (il, negate) =
                                Self::float_compare_il(def_op.code(), total_flip, Some(want_jump));
                            self.emit_unnegated_compare(def_op, il)?;
                            return Ok(negate);
                        }
                        break;
                    }
                    _ => break,
                }
            }
        }
        self.condition(v)?;
        Ok(flip)
    }

    fn emit_unnegated_compare(&mut self, op: &PcodeOp, il: u8) -> R<()> {
        let mut ty = None;
        for i in 0..op.num_input() {
            if let Some(t) = self.ty(op.get_in(i))?
                && !self.is_struct(&t)
            {
                ty = Some(t);
                break;
            }
        }
        // `0 < x` of numbers: the constant says nothing of its type.
        if matches!(
            op.code(),
            OpCode::FloatLess | OpCode::FloatLessequal | OpCode::FloatEqual | OpCode::FloatNotequal
        ) && !matches!(ty, Some(Ty::Primitive(kind::R4 | kind::R8)))
        {
            ty = match self.f.vn(op.get_in(0)).get_size() {
                4 => Some(Ty::Primitive(kind::R4)),
                8 => Some(Ty::Primitive(kind::R8)),
                _ => ty,
            };
        }
        let ty = self.compared_as(op, ty)?;
        let (x, y) = (op.get_in(0), op.get_in(1));
        if matches!(op.code(), OpCode::IntEqual | OpCode::IntNotequal)
            && let Some(ref tp @ (Ty::Var(_) | Ty::MVar(_))) = ty
        {
            let token = self.e.type_def_or_ref(tp);
            for v in [x, y] {
                if self.f.vn(v).is_constant() {
                    if self.f.vn(v).get_offset() != 0 {
                        fail!("a non-null constant of a type parameter");
                    }
                    self.asm.ldnull();
                } else {
                    self.load(v, Some(tp))?;
                    self.asm.box_(token);
                }
            }
        } else {
            self.load(x, ty.as_ref())?;
            self.load(y, ty.as_ref())?;
        }
        self.asm.compare(il);
        Ok(())
    }
}
