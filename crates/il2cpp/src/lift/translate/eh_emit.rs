//! Region-tree block ordering and CIL emission helpers for exception handling.

use super::eh::{HandlerKind, RegionSlot, TryRegion};
use super::*;
use crate::lift::il::ClauseLabels;

pub(super) struct EhOrder {
    pub enclosing: HashMap<i32, Vec<RegionSlot>>,
    pub order: Vec<i32>,
    pub boundary_before: HashMap<usize, Vec<RegionSlot>>,
    pub boundary_after: HashMap<usize, Vec<RegionSlot>>,
}

/// Builds the region containment tree and emits blocks in contracted-DAG
/// Reverse Post-Order (RPO) at every level so every `try` and handler region
/// occupies a contiguous range, pre-`try` blocks precede `try`/handlers,
/// `try`/handlers precede post-`try` blocks, and each region starts at its
/// true entry block.
#[allow(clippy::too_many_arguments)]
pub(super) fn compute_eh_order(
    entry: i32,
    regions: &[TryRegion],
    try_entries: &HashMap<usize, i32>,
    all_slots: &[(RegionSlot, HashSet<i32>)],
    live_blocks: &HashSet<i32>,
    successors: &HashMap<i32, Vec<i32>>,
    finally_redirects: &HashMap<(i32, i32), i32>,
) -> Option<EhOrder> {
    // Larger size = outer; for equal size (e.g. `try` inside `try` of
    // `try/catch/finally`), higher region_idx is outer since `regions` is
    // sorted innermost-first.
    let slot_rank = |slot: RegionSlot, size: usize| -> (usize, usize, u8) {
        (size, slot.0, u8::from(slot.1.is_some()))
    };
    let mut slot_parent: HashMap<RegionSlot, Option<RegionSlot>> = HashMap::default();
    for &(slot, ref bs) in all_slots {
        let my_rank = slot_rank(slot, bs.len());
        let parent = all_slots
            .iter()
            .filter(|&&(os, ref obs)| {
                os != slot && bs.is_subset(obs) && slot_rank(os, obs.len()) > my_rank
            })
            .min_by_key(|&&(os, ref obs)| slot_rank(os, obs.len()))
            .map(|&(os, _)| os);
        slot_parent.insert(slot, parent);
    }

    let mut enclosing: HashMap<i32, Vec<RegionSlot>> = HashMap::default();
    let mut direct_owner: HashMap<i32, Option<RegionSlot>> = HashMap::default();
    for &b in live_blocks {
        let mut inner: Option<(RegionSlot, (usize, usize, u8))> = None;
        for &(slot, ref bs) in all_slots {
            if bs.contains(&b) {
                let rk = slot_rank(slot, bs.len());
                if inner.is_none_or(|(_, best)| rk < best) {
                    inner = Some((slot, rk));
                }
            }
        }
        let innermost = inner.map(|(s, _)| s);
        direct_owner.insert(b, innermost);
        let mut chain = Vec::new();
        let mut cur = innermost;
        while let Some(s) = cur {
            chain.push(s);
            cur = slot_parent.get(&s).copied().flatten();
        }
        chain.reverse();
        enclosing.insert(b, chain);
    }

    let mut order: Vec<i32> = Vec::with_capacity(live_blocks.len());
    let mut boundary_before: HashMap<usize, Vec<RegionSlot>> = HashMap::default();
    let mut boundary_after: HashMap<usize, Vec<RegionSlot>> = HashMap::default();

    #[derive(Clone, Copy, PartialEq, Eq, Hash)]
    enum TreeItem {
        Block(i32),
        /// A `try` slot paired with any sibling handler slots belonging to the
        /// same `TryRegion` under the same `parent_slot`.
        RegionGroup(usize),
        /// A standalone slot (e.g. a handler whose `try` sits deeper or vice
        /// versa).
        Slot(RegionSlot),
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_slot_tree_rpo(
        parent_slot: Option<RegionSlot>,
        entry: i32,
        regions: &[TryRegion],
        try_entries: &HashMap<usize, i32>,
        all_slots: &[(RegionSlot, HashSet<i32>)],
        live_blocks: &HashSet<i32>,
        direct_owner: &HashMap<i32, Option<RegionSlot>>,
        slot_parent: &HashMap<RegionSlot, Option<RegionSlot>>,
        successors: &HashMap<i32, Vec<i32>>,
        finally_redirects: &HashMap<(i32, i32), i32>,
        order: &mut Vec<i32>,
        boundary_before: &mut HashMap<usize, Vec<RegionSlot>>,
        boundary_after: &mut HashMap<usize, Vec<RegionSlot>>,
    ) {
        let mut own: Vec<i32> = live_blocks
            .iter()
            .copied()
            .filter(|b| direct_owner.get(b).copied().flatten() == parent_slot)
            .collect();
        own.sort_unstable();
        let mut child_slots: Vec<RegionSlot> = slot_parent
            .iter()
            .filter(|&(_, &p)| p == parent_slot)
            .map(|(&s, _)| s)
            .collect();
        child_slots.sort_by_key(|&(ri, arm)| (ri, arm.map_or(0, |a| a + 1)));

        let mut grouped_regions: HashMap<usize, Vec<RegionSlot>> = HashMap::default();
        for &cs in &child_slots {
            grouped_regions.entry(cs.0).or_default().push(cs);
        }
        let mut items: Vec<TreeItem> = own.iter().map(|&b| TreeItem::Block(b)).collect();
        let mut seen_r = HashSet::default();
        for &cs in &child_slots {
            if seen_r.insert(cs.0) {
                if grouped_regions[&cs.0].len() > 1 {
                    items.push(TreeItem::RegionGroup(cs.0));
                } else {
                    items.push(TreeItem::Slot(cs));
                }
            }
        }
        let slot_blocks = |s: RegionSlot| -> &HashSet<i32> {
            &all_slots.iter().find(|(sl, _)| *sl == s).unwrap().1
        };
        let mut block_to_item: HashMap<i32, usize> = HashMap::default();
        let mut item_blocks: Vec<Vec<i32>> = Vec::with_capacity(items.len());
        for (idx, &it) in items.iter().enumerate() {
            let mut bs = Vec::new();
            match it {
                TreeItem::Block(b) => bs.push(b),
                TreeItem::RegionGroup(ri) => {
                    for &cs in &grouped_regions[&ri] {
                        bs.extend(slot_blocks(cs).iter().copied());
                    }
                }
                TreeItem::Slot(cs) => {
                    bs.extend(slot_blocks(cs).iter().copied());
                }
            }
            bs.sort_unstable();
            bs.dedup();
            for &b in &bs {
                block_to_item.insert(b, idx);
            }
            item_blocks.push(bs);
        }
        let mut adj: Vec<Vec<usize>> = vec![Vec::new(); items.len()];
        for (idx, bs) in item_blocks.iter().enumerate() {
            for &b in bs {
                for &raw_s in successors.get(&b).map(Vec::as_slice).unwrap_or(&[]) {
                    let s = finally_redirects.get(&(b, raw_s)).copied().unwrap_or(raw_s);
                    if let Some(&to) = block_to_item.get(&s)
                        && to != idx
                        && !adj[idx].contains(&to)
                    {
                        adj[idx].push(to);
                    }
                }
            }
            adj[idx].sort_by_key(|&to| item_blocks[to].first().copied().unwrap_or(i32::MAX));
        }
        let start_block = match parent_slot {
            None => Some(entry),
            Some((ri, Some(ai))) => match &regions[ri].handler {
                HandlerKind::Catches(arms) => Some(arms[ai].entry),
                HandlerKind::Finally(fin) => Some(fin.entry),
            },
            Some((ri, None)) => try_entries.get(&ri).copied().or_else(|| {
                item_blocks
                    .iter()
                    .filter_map(|bs| bs.first().copied())
                    .min()
            }),
        };
        let start_item = start_block.and_then(|b| block_to_item.get(&b).copied());

        let mut visited = vec![false; items.len()];
        let mut post: Vec<usize> = Vec::with_capacity(items.len());
        fn dfs(u: usize, adj: &[Vec<usize>], visited: &mut [bool], post: &mut Vec<usize>) {
            visited[u] = true;
            for &v in &adj[u] {
                if !visited[v] {
                    dfs(v, adj, visited, post);
                }
            }
            post.push(u);
        }
        if let Some(st) = start_item {
            dfs(st, &adj, &mut visited, &mut post);
        }
        let mut rem: Vec<usize> = (0..items.len()).filter(|&i| !visited[i]).collect();
        rem.sort_by_key(|&i| item_blocks[i].first().copied().unwrap_or(i32::MAX));
        for i in rem {
            if !visited[i] {
                dfs(i, &adj, &mut visited, &mut post);
            }
        }
        post.reverse();

        for idx in post {
            match items[idx] {
                TreeItem::Block(b) => order.push(b),
                TreeItem::Slot(cs) => {
                    let start_pos = order.len();
                    emit_slot_tree_rpo(
                        Some(cs),
                        entry,
                        regions,
                        try_entries,
                        all_slots,
                        live_blocks,
                        direct_owner,
                        slot_parent,
                        successors,
                        finally_redirects,
                        order,
                        boundary_before,
                        boundary_after,
                    );
                    let end_pos = order.len();
                    if end_pos > start_pos {
                        boundary_before.entry(start_pos).or_default().push(cs);
                        boundary_after.entry(end_pos - 1).or_default().push(cs);
                    }
                }
                TreeItem::RegionGroup(ri) => {
                    let mut slots = grouped_regions[&ri].clone();
                    slots.sort_by_key(|&(_, arm)| arm.map_or(0, |a| a + 1));
                    for cs in slots {
                        let start_pos = order.len();
                        emit_slot_tree_rpo(
                            Some(cs),
                            entry,
                            regions,
                            try_entries,
                            all_slots,
                            live_blocks,
                            direct_owner,
                            slot_parent,
                            successors,
                            finally_redirects,
                            order,
                            boundary_before,
                            boundary_after,
                        );
                        let end_pos = order.len();
                        if end_pos > start_pos {
                            boundary_before.entry(start_pos).or_default().push(cs);
                            boundary_after.entry(end_pos - 1).or_default().push(cs);
                        }
                    }
                }
            }
        }
    }

    emit_slot_tree_rpo(
        None,
        entry,
        regions,
        try_entries,
        all_slots,
        live_blocks,
        &direct_owner,
        &slot_parent,
        successors,
        finally_redirects,
        &mut order,
        &mut boundary_before,
        &mut boundary_after,
    );

    if order.len() != live_blocks.len() || order.first() != Some(&entry) {
        return None;
    }
    Some(EhOrder {
        enclosing,
        order,
        boundary_before,
        boundary_after,
    })
}

/// A deferred branch trampoline carrying edge place loads and/or a `leave`
/// exit out of an enclosing EH region.
#[derive(Clone, Copy)]
pub(super) struct EdgeTrampoline {
    pub label: usize,
    pub src: i32,
    pub dst: i32,
    pub target: usize,
    pub leave: bool,
    /// `(local, index)` to set before jumping to a `try` entry dispatcher.
    pub entry: Option<(u16, usize)>,
}

impl<'x, 'e, 'a, 'r> Translator<'x, 'e, 'a, 'r> {
    /// Emits a branch (or `leave`) from `src` to `dst`, applying edge place
    /// loads, `finally` redirects, and region-exit rules.
    /// When a jump from `src` to `actual` enters a dispatched multi-entry
    /// `try` region from outside, the `(dispatcher, local, index)` to go
    /// through instead.
    fn entry_redirect(&self, src: i32, actual: i32) -> Option<(i32, u16, usize)> {
        let eh = self.eh.as_ref()?;
        let &(d, idx) = eh.entry_of.get(&actual)?;
        let try_slot = *eh.enclosing.get(&d)?.last()?;
        if eh
            .enclosing
            .get(&src)
            .is_some_and(|st| st.contains(&try_slot))
        {
            return None;
        }
        let local = eh.entry_dispatch.get(&d)?.1?;
        Some((d, local, idx))
    }

    /// Emits a dispatched `try` region's synthetic entry: `switch` on the
    /// entry local to the selected entry block.
    pub(super) fn emit_entry_dispatch(&mut self, d: i32) -> R<bool> {
        let Some((entries, Some(local))) = self
            .eh
            .as_ref()
            .and_then(|eh| eh.entry_dispatch.get(&d).cloned())
        else {
            return Ok(false);
        };
        let labels: Vec<usize> = entries.iter().map(|e| self.labels[e]).collect();
        self.asm.ldloc(local);
        self.asm.switch(&labels);
        self.asm.br(labels[0]);
        Ok(true)
    }

    pub(super) fn emit_jump(&mut self, src: i32, dst: i32) -> R<()> {
        self.emit_edge_stack_stores(src, dst)?;
        self.emit_edge_place_loads(src, dst)?;
        let mut actual = self
            .eh
            .as_ref()
            .and_then(|eh| eh.finally_redirects.get(&(src, dst)).copied())
            .unwrap_or(dst);
        if let Some((d, local, idx)) = self.entry_redirect(src, actual) {
            self.asm.ldc_i4(idx as i32);
            self.asm.stloc(local);
            actual = d;
        }
        let Some(&label) = self.labels.get(&actual) else {
            fail!("a jump to a block never written");
        };
        if self
            .eh
            .as_ref()
            .is_some_and(|eh| eh.exits_region(src, actual))
        {
            self.asm.leave(label);
        } else {
            self.asm.br(label);
        }
        Ok(())
    }

    /// Returns a label reachable via a conditional branch or `switch` inside
    /// `src` that transfers control to `dst`. When the edge carries place loads
    /// or exits an enclosing `try`/`catch` region, allocates a trampoline label
    /// to be placed immediately after the branch (still inside `src`'s region).
    pub(super) fn branch_label(
        &mut self,
        src: i32,
        dst: i32,
        trampolines: &mut Vec<EdgeTrampoline>,
    ) -> usize {
        let mut actual = self
            .eh
            .as_ref()
            .and_then(|eh| eh.finally_redirects.get(&(src, dst)).copied())
            .unwrap_or(dst);
        let entry = self.entry_redirect(src, actual).map(|(d, local, idx)| {
            actual = d;
            (local, idx)
        });
        let target = self.labels[&actual];
        let leave = self
            .eh
            .as_ref()
            .is_some_and(|eh| eh.exits_region(src, actual));
        let has_loads = self.edge_place_loads.contains_key(&(src, dst))
            || self.edge_stack_stores.contains_key(&(src, dst));
        if leave || has_loads || entry.is_some() {
            if let Some(existing) = trampolines.iter().find(|t| {
                t.src == src
                    && t.dst == dst
                    && t.target == target
                    && t.leave == leave
                    && t.entry == entry
            }) {
                return existing.label;
            }
            let label = self.asm.label();
            trampolines.push(EdgeTrampoline {
                label,
                src,
                dst,
                target,
                leave,
                entry,
            });
            label
        } else {
            target
        }
    }

    /// Emits any deferred edge trampolines allocated by [`Self::branch_label`].
    pub(super) fn emit_trampolines(&mut self, trampolines: &[EdgeTrampoline]) -> R<()> {
        for &t in trampolines {
            self.asm.place(t.label);
            self.emit_edge_stack_stores(t.src, t.dst)?;
            self.emit_edge_place_loads(t.src, t.dst)?;
            if let Some((local, idx)) = t.entry {
                self.asm.ldc_i4(idx as i32);
                self.asm.stloc(local);
            }
            if t.leave {
                self.asm.leave(t.target);
            } else {
                self.asm.br(t.target);
            }
        }
        Ok(())
    }

    /// Resolves `EhPlan` region boundary labels into `Asm::add_clause` entries.
    pub(super) fn register_eh_clauses(
        &mut self,
        slot_start_labels: &HashMap<RegionSlot, usize>,
        slot_end_labels: &HashMap<RegionSlot, usize>,
    ) -> R<()> {
        let Some(eh) = self.eh.take() else {
            return Ok(());
        };
        for (ri, region) in eh.regions.iter().enumerate() {
            let try_start = *slot_start_labels
                .get(&(ri, None))
                .ok_or("missing try start label")?;
            let try_end = *slot_end_labels
                .get(&(ri, None))
                .ok_or("missing try end label")?;
            match &region.handler {
                HandlerKind::Catches(arms) => {
                    for (ai, arm) in arms.iter().enumerate() {
                        let handler_start = *slot_start_labels
                            .get(&(ri, Some(ai)))
                            .ok_or("missing catch start label")?;
                        let handler_end = *slot_end_labels
                            .get(&(ri, Some(ai)))
                            .ok_or("missing catch end label")?;
                        let class_tok = self.e.type_def_or_ref(&arm.catch_ty).0;
                        self.asm.add_clause(ClauseLabels {
                            flags: 0,
                            try_start,
                            try_end,
                            handler_start,
                            handler_end,
                            class_or_filter: class_tok,
                        });
                    }
                }
                HandlerKind::Finally(_) => {
                    let handler_start = *slot_start_labels
                        .get(&(ri, Some(0)))
                        .ok_or("missing finally start label")?;
                    let handler_end = *slot_end_labels
                        .get(&(ri, Some(0)))
                        .ok_or("missing finally end label")?;
                    self.asm.add_clause(ClauseLabels {
                        flags: 2,
                        try_start,
                        try_end,
                        handler_start,
                        handler_end,
                        class_or_filter: 0,
                    });
                }
            }
        }
        self.eh = Some(eh);
        Ok(())
    }
}
