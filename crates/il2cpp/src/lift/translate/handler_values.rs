//! Values a `catch` reads that differ by the call that threw.
//!
//! A register that holds a different value at each call of a `try` reaches
//! the handler as a merge over the exception edges, set in landing pads that
//! are not emitted. Each such merge gets a variable of its own, which the
//! `try` keeps equal to the value the handler expects at every call that
//! throws to it, and which the handler copies into the merge when it starts.

use super::*;
use std::collections::{BTreeMap, BTreeSet};

/// One merge over exception edges, and where the `try` sets its variable.
pub(super) struct HandlerValue {
    /// The merge the handler reads.
    pub out: VarnodeId,
    /// The index of the `try`'s region.
    pub region: usize,
    /// The variable, once it is known to be needed.
    pub local: Option<u16>,
    /// What the variable gets when a block starts.
    pub at_start: BTreeMap<i32, VarnodeId>,
    /// What the variable gets right after an op.
    pub after: HashMap<OpId, VarnodeId>,
}

/// What a point of the `try` needs the variable to hold.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Need<V> {
    /// Nothing reads it before it is set again.
    Nothing,
    Value(V),
    /// Different values on different ways on from here.
    Several,
}

impl<V: Copy + Eq> Need<V> {
    fn and(self, other: Need<V>) -> Need<V> {
        match (self, other) {
            (Need::Nothing, x) | (x, Need::Nothing) => x,
            (a, b) if a == b => a,
            _ => Need::Several,
        }
    }
}

/// Where a variable has to be set so that it holds the right value at every
/// throwing block.
#[derive(Debug, PartialEq, Eq)]
struct Sets<V> {
    /// When these blocks start.
    at_start: BTreeMap<i32, V>,
    /// In these blocks, right after the value is computed.
    computed: BTreeMap<i32, V>,
}

/// The blocks `place_sets` works on.
struct Ways<V> {
    blocks: BTreeSet<i32>,
    /// Those not written: what they do is part of a statement of the block
    /// before them, so nothing can be set in them.
    folded: BTreeSet<i32>,
    /// Those entered from outside the `try`.
    entered: BTreeSet<i32>,
    /// The value each throwing block needs at the call that ends it.
    throws: BTreeMap<i32, V>,
    /// Each block's successors in the native code when nothing throws.
    next: BTreeMap<i32, Vec<i32>>,
    /// The successors in the code written.
    jumps: BTreeMap<i32, Vec<i32>>,
}

/// Places the sets. `computed_in` gives the block that computes a value: it
/// is never needed before that. `None` when a folded block would have to set
/// the variable before it throws.
fn place_sets<V: Copy + Eq>(
    w: &Ways<V>,
    computed_in: impl Fn(V) -> Option<i32>,
) -> Option<Sets<V>> {
    // Folded blocks that leave the variable to the blocks after them.
    let mut leave: BTreeSet<i32> = BTreeSet::new();
    loop {
        let end = |b: i32, start: &BTreeMap<i32, Need<V>>| match w.throws.get(&b) {
            // The variable is not set between the call and the block's end.
            Some(&v) => Need::Value(v),
            None if leave.contains(&b) => Need::Several,
            None => w
                .next
                .get(&b)
                .into_iter()
                .flatten()
                .filter_map(|s| start.get(s))
                .fold(Need::Nothing, |a, &s| a.and(s)),
        };
        let mut start: BTreeMap<i32, Need<V>> =
            w.blocks.iter().map(|&b| (b, Need::Nothing)).collect();
        loop {
            let mut changed = false;
            for &b in w.blocks.iter().rev().filter(|b| !leave.contains(b)) {
                let at = match end(b, &start) {
                    Need::Value(v) if computed_in(v) == Some(b) => Need::Nothing,
                    need => need,
                };
                // Only ever towards `Several`, so this ends.
                let at = at.and(start[&b]);
                if start[&b] != at {
                    start.insert(b, at);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        let mut sets = Sets {
            at_start: BTreeMap::new(),
            computed: BTreeMap::new(),
        };
        for &b in &w.blocks {
            if let Need::Value(v) = end(b, &start)
                && computed_in(v) == Some(b)
            {
                sets.computed.insert(b, v);
            }
            if let Need::Value(v) = start[&b] {
                let mut before = w
                    .blocks
                    .iter()
                    .filter(|p| {
                        [&w.next, &w.jumps]
                            .iter()
                            .any(|n| n.get(p).is_some_and(|n| n.contains(&b)))
                    })
                    .peekable();
                // The caller sees to folded blocks entered from outside.
                let first =
                    !w.folded.contains(&b) && (w.entered.contains(&b) || before.peek().is_none());
                if first || before.any(|&p| end(p, &start) != Need::Value(v)) {
                    sets.at_start.insert(b, v);
                }
            }
        }
        let folded: Vec<i32> = sets
            .at_start
            .keys()
            .chain(sets.computed.keys())
            .filter(|b| w.folded.contains(b))
            .copied()
            .collect();
        if folded.is_empty() {
            return Some(sets);
        }
        for b in folded {
            if w.throws.contains_key(&b) || !leave.insert(b) {
                return None;
            }
        }
    }
}

impl<'x, 'e, 'a, 'r> Translator<'x, 'e, 'a, 'r> {
    /// Plans the variable for `merge`, the op of block `b` that merges what
    /// a register held at each call throwing to the handler of `region`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn plan_handler_value(
        &self,
        merge: &PcodeOp,
        b: i32,
        region: usize,
        try_blocks: &HashSet<i32>,
        written: &HashSet<i32>,
        landing: &HashSet<i32>,
        eh_branches: &HashSet<OpId>,
        by_block: &BTreeMap<i32, Vec<OpId>>,
        by_index: &HashMap<i32, BlockId>,
        successors: &HashMap<i32, Vec<i32>>,
    ) -> Result<HandlerValue, &'static str> {
        let out = merge.get_out().ok_or("a merge without a value")?;
        let next_of = |b: i32| -> Vec<i32> {
            let all = successors.get(&b).cloned().unwrap_or_default();
            let throws = by_block
                .get(&b)
                .and_then(|ops| ops.last())
                .is_some_and(|o| eh_branches.contains(o));
            if throws {
                all.into_iter().take(1).collect()
            } else {
                all
            }
        };
        let before = |b: i32| -> Vec<i32> {
            let Some(&bid) = by_index.get(&b) else {
                return Vec::new();
            };
            let fb = self.f.block(bid);
            (0..fb.size_in())
                .map(|i| self.block_index(fb.get_in(i)))
                .collect()
        };
        // The value at each throwing call, back through the landing pads.
        let mut throws: BTreeMap<i32, VarnodeId> = BTreeMap::new();
        let mut constants: Vec<VarnodeId> = Vec::new();
        let inputs = |op: &PcodeOp, b: i32| -> Vec<(VarnodeId, i32)> {
            (0..op.num_input())
                .zip(before(b))
                .map(|(i, p)| (op.get_in(i), p))
                .collect()
        };
        let mut work: Vec<(VarnodeId, i32, i32)> = inputs(merge, b)
            .into_iter()
            .map(|(v, p)| (v, p, b))
            .collect();
        let mut seen: HashSet<(VarnodeId, i32)> = HashSet::default();
        while let Some((mut v, p, to)) = work.pop() {
            if !landing.contains(&p) {
                if next_of(p).contains(&to) {
                    return Err("reached without an exception too");
                }
                // Behind the copies Ghidra makes for each call.
                while let Some(d) = self.f.vn(v).get_def() {
                    let op = self.op(d);
                    if op.code() != OpCode::Copy
                        || !(self.f.vn(op.get_in(0)).is_constant()
                            || matches!(self.space(op.get_in(0)).as_str(), "register" | "unique"))
                    {
                        break;
                    }
                    v = op.get_in(0);
                }
                if self.f.vn(v).is_constant() {
                    let (n, size) = (self.f.vn(v).get_offset(), self.f.vn(v).get_size());
                    match constants.iter().find(|&&c| {
                        self.f.vn(c).get_offset() == n && self.f.vn(c).get_size() == size
                    }) {
                        Some(&c) => v = c,
                        None => constants.push(v),
                    }
                }
                if *throws.entry(p).or_insert(v) != v {
                    return Err("two values at one call");
                }
                continue;
            }
            if !seen.insert((v, p)) {
                continue;
            }
            // What the landing pad does to it.
            let mut merged = false;
            while let Some(d) = self.f.vn(v).get_def() {
                let op = self.op(d);
                if op.get_parent().map(|x| self.block_index(x)) != Some(p) {
                    break;
                }
                match op.code() {
                    OpCode::Copy | OpCode::Cast => v = op.get_in(0),
                    OpCode::Multiequal => {
                        work.extend(inputs(op, p).into_iter().map(|(v, q)| (v, q, p)));
                        merged = true;
                        break;
                    }
                    _ => return Err("computed in a landing pad"),
                }
            }
            if !merged {
                work.extend(before(p).into_iter().map(|q| (v, q, p)));
            }
        }
        if throws.is_empty() {
            return Err("no call throws to it");
        }
        // Where a null check raises, the value checked is a constant to the
        // compiler: it is still that value.
        let values: Vec<VarnodeId> = throws.values().copied().collect();
        for (&p, v) in &mut throws {
            if written.contains(&p) {
                continue;
            }
            let [q] = before(p)[..] else { continue };
            let Some(checked) = by_block
                .get(&q)
                .and_then(|ops| ops.last())
                .map(|&o| self.op(o))
                .filter(|op| op.code() == OpCode::Cbranch)
                .and_then(|op| self.null_tested(op.get_in(1)))
            else {
                continue;
            };
            let same = match self.constant(*v) {
                Some(0) => {
                    let x = self.root(checked);
                    values.iter().find(|&&held| self.root(held) == x)
                }
                _ => None,
            };
            let first = || {
                values
                    .iter()
                    .find(|&&held| self.first_when_null(held, *v, checked, p, q, by_index))
            };
            if let Some(&held) = same.or_else(first) {
                *v = held;
            }
        }
        // The `try`, with the blocks folded into it that throw to the handler
        // (the C# makes those throws where the block was).
        let mut blocks: BTreeSet<i32> = try_blocks.iter().copied().collect();
        let mut work: Vec<i32> = throws.keys().copied().collect();
        // Blocks before the `try` whose check throws to its handler: the
        // check is made by the first statement of the `try`.
        let mut checked_first: Vec<(i32, VarnodeId)> = Vec::new();
        while let Some(p) = work.pop() {
            if blocks.contains(&p) {
                continue;
            }
            if written.contains(&p) {
                return Err("a call outside the `try` throws to it");
            }
            blocks.insert(p);
            for q in before(p) {
                if !written.contains(&q) || try_blocks.contains(&q) {
                    work.push(q);
                } else if let Some(&v) = throws.get(&p) {
                    checked_first.push((q, v));
                } else {
                    return Err("a way into the `try` through a folded block");
                }
            }
        }
        let ways = Ways {
            next: blocks
                .iter()
                .map(|&b| {
                    let to = by_index.get(&b).map(|&bid| {
                        let fb = self.f.block(bid);
                        (0..fb.size_out())
                            .map(|i| self.block_index(fb.get_out(i)))
                            .filter(|t| !landing.contains(t))
                            .collect()
                    });
                    (b, to.unwrap_or_else(|| next_of(b)))
                })
                .collect(),
            jumps: blocks.iter().map(|&b| (b, next_of(b))).collect(),
            folded: blocks
                .iter()
                .copied()
                .filter(|b| !try_blocks.contains(b))
                .collect(),
            entered: successors
                .keys()
                .filter(|b| !blocks.contains(b))
                .flat_map(|&b| next_of(b))
                .filter(|b| blocks.contains(b))
                .collect(),
            blocks,
            throws,
        };
        let block_of = |v: VarnodeId| {
            let parent = self.op(self.f.vn(v).get_def()?).get_parent()?;
            Some(self.block_index(parent))
        };
        let mut sets = place_sets(&ways, block_of)
            .ok_or("a raise needs another value than the check before it")?;
        for (q, v) in checked_first {
            for s in next_of(q) {
                if try_blocks.contains(&s) && *sets.at_start.entry(s).or_insert(v) != v {
                    return Err("a check before the `try` needs another value");
                }
            }
        }
        let mut after = HashMap::default();
        for (&b, &v) in &sets.computed {
            let d = self.f.vn(v).get_def().ok_or("a value without an op")?;
            if ways.throws.contains_key(&b) {
                let ops = by_block.get(&b).map(Vec::as_slice).unwrap_or(&[]);
                let call = ops
                    .iter()
                    .rposition(|&o| matches!(self.op(o).code(), OpCode::Call | OpCode::Callind));
                if ops.iter().position(|&o| o == d) >= call {
                    return Err("computed after the call that throws");
                }
            }
            after.insert(d, v);
        }
        Ok(HandlerValue {
            out,
            region,
            local: None,
            at_start: sets.at_start,
            after,
        })
    }

    /// Whether something reads what `merge` holds at the start of block
    /// `from`, in a `catch` or on a way on from it. The ways are followed
    /// with what is known there of the merges: after a `finally` clang shares
    /// between both ways into it, code that runs only when nothing was thrown
    /// does not read what the `catch` left.
    pub(super) fn read_after_catch(
        &self,
        merge: VarnodeId,
        from: i32,
        by_block: &BTreeMap<i32, Vec<OpId>>,
        by_index: &HashMap<i32, BlockId>,
        dropped: &HashSet<OpId>,
    ) -> bool {
        const MOST: usize = 4000;
        // Holding the merge's value, and known to be zero or not.
        type Held = BTreeSet<VarnodeId>;
        type Known = BTreeMap<VarnodeId, bool>;
        let is_zero = |mut v: VarnodeId, known: &Known| -> Option<bool> {
            for _ in 0..8 {
                if let Some(&z) = known.get(&v) {
                    return Some(z);
                }
                if let Some(n) = self.constant(v) {
                    return Some(n == 0);
                }
                if self.is_caught_exception(v) {
                    return Some(false);
                }
                match self.def(v) {
                    Some(d) if matches!(d.code(), OpCode::Copy | OpCode::Cast) => v = d.get_in(0),
                    _ => return None,
                }
            }
            None
        };
        let holds = |mut condition: VarnodeId, known: &Known| -> Option<bool> {
            let mut negated = false;
            while let Some(d) = self
                .def(condition)
                .filter(|d| d.code() == OpCode::BoolNegate)
            {
                condition = d.get_in(0);
                negated = !negated;
            }
            let zero = is_zero(self.null_tested(condition)?, known)?;
            match self.def(condition)?.code() {
                OpCode::IntEqual => Some(zero != negated),
                OpCode::IntNotequal => Some(zero == negated),
                _ => None,
            }
        };
        let mut seen: HashSet<(i32, Held, Known)> = HashSet::default();
        let mut work = vec![(from, Held::from([merge]), Known::new())];
        while let Some((b, mut held, known)) = work.pop() {
            if !seen.insert((b, held.clone(), known.clone())) {
                continue;
            }
            if seen.len() > MOST {
                return true;
            }
            let ops = by_block.get(&b).map(Vec::as_slice).unwrap_or(&[]);
            for &o in ops {
                let op = self.op(o);
                if op.code() == OpCode::Multiequal || dropped.contains(&o) {
                    continue;
                }
                let read: Vec<VarnodeId> = (0..op.num_input())
                    .map(|i| op.get_in(i))
                    .filter(|v| held.contains(v))
                    .collect();
                if read.is_empty() {
                    if let Some(out) = op.get_out() {
                        held.remove(&out);
                    }
                    continue;
                }
                match op.code() {
                    OpCode::Copy | OpCode::Cast | OpCode::Indirect => held.extend(op.get_out()),
                    OpCode::Call | OpCode::Callind
                        if read.iter().all(|&v| self.only_past_arguments(op, v)) => {}
                    _ => return true,
                }
            }
            let Some(fb) = by_index.get(&b).map(|&id| self.f.block(id)) else {
                continue;
            };
            let taken = ops
                .last()
                .map(|&o| self.op(o))
                .filter(|op| op.code() == OpCode::Cbranch && fb.size_out() == 2)
                .and_then(|op| Some(holds(op.get_in(1), &known)? != op.is_boolean_flip()));
            for i in 0..fb.size_out() {
                if taken.is_some_and(|t| t != (i == 1)) {
                    continue;
                }
                let to = fb.get_out(i);
                let next = self.f.block(to);
                let Some(edge) = (0..next.size_in()).find(|&e| next.get_in(e) == by_index[&b])
                else {
                    continue;
                };
                let (mut held_there, mut known_there) = (held.clone(), known.clone());
                let to = self.block_index(to);
                for &o in by_block.get(&to).map(Vec::as_slice).unwrap_or(&[]) {
                    let op = self.op(o);
                    if op.code() != OpCode::Multiequal || edge >= op.num_input() {
                        continue;
                    }
                    let Some(out) = op.get_out() else { continue };
                    let v = op.get_in(edge);
                    if held.contains(&v) {
                        held_there.insert(out);
                    } else {
                        held_there.remove(&out);
                    }
                    match is_zero(v, &known) {
                        Some(z) => known_there.insert(out, z),
                        None => known_there.remove(&out),
                    };
                }
                if !held_there.is_empty() {
                    work.push((to, held_there, known_there));
                }
            }
        }
        false
    }

    /// Whether `held`, a merge at the head of a loop, is `value` wherever the
    /// check at the end of block `q` finds `checked` null and goes to `raise`:
    /// every way round the loop has seen `checked` not null, and it is set
    /// before the loop, so only the first round can raise.
    fn first_when_null(
        &self,
        held: VarnodeId,
        value: VarnodeId,
        checked: VarnodeId,
        raise: i32,
        q: i32,
        by_index: &HashMap<i32, BlockId>,
    ) -> bool {
        let Some(merge) = self.def(held).filter(|d| d.code() == OpCode::Multiequal) else {
            return false;
        };
        let block_of = |op: &PcodeOp| op.get_parent().map(|b| self.block_index(b));
        let checked = self.root(checked);
        let (Some(head), Some(&at)) = (block_of(merge), by_index.get(&q)) else {
            return false;
        };
        let Some(fb) = by_index.get(&head).map(|&b| self.f.block(b)) else {
            return false;
        };
        let after = self.f.block(at);
        let others: Vec<i32> = (0..after.size_out())
            .map(|i| self.block_index(after.get_out(i)))
            .filter(|&s| s != raise)
            .collect();
        let [seen] = others[..] else { return false };
        let ways: HashMap<i32, Vec<i32>> = by_index
            .iter()
            .map(|(&b, &id)| {
                let b_out = self.f.block(id);
                let to = (0..b_out.size_out()).map(|i| self.block_index(b_out.get_out(i)));
                (b, to.collect())
            })
            .collect();
        let start = self.block_index(self.f.block(self.f.get_basic_blocks()).get_block(0));
        let without = |skip: &dyn Fn(i32, i32) -> bool| -> HashSet<i32> {
            let mut reached: HashSet<i32> = HashSet::default();
            let mut work = vec![start];
            while let Some(b) = work.pop() {
                if reached.insert(b) {
                    work.extend(ways[&b].iter().copied().filter(|&s| !skip(b, s)));
                }
            }
            reached
        };
        if let Some(d) = self.def(checked) {
            let Some(set) = block_of(d) else { return false };
            if set == head || set != start && without(&|_, s| s == set).contains(&head) {
                return false;
            }
        }
        let unseen = without(&|b, s| b == q && s == seen);
        let value = self.root(value);
        let mut first = false;
        for i in 0..merge.num_input().min(fb.size_in()) {
            if self.root(merge.get_in(i)) == value {
                first = true;
            } else if unseen.contains(&self.block_index(fb.get_in(i))) {
                return false;
            }
        }
        // The loop is the one the check is in.
        first && head != start && !without(&|_, s| s == head).contains(&q)
    }

    /// Puts the copies a handler reads before the call that throws to it.
    /// Ghidra writes a variable a value known before the call right after it,
    /// which is the same to it when the call returns only.
    pub(super) fn copy_before_throwing(&self, ops: &mut Vec<OpId>, landing: &HashSet<i32>) {
        let Some(&last) = ops.last() else { return };
        if self.op(last).code() != OpCode::Cbranch
            || self.eh_cond_sources(self.op(last).get_in(1)).is_none()
        {
            return;
        }
        let Some(call) = ops
            .iter()
            .rposition(|&o| matches!(self.op(o).code(), OpCode::Call | OpCode::Callind))
        else {
            return;
        };
        let local = |v: VarnodeId| {
            self.f.vn(v).is_constant()
                || matches!(self.space(v).as_str(), "register" | "unique") && self.key(v).is_some()
        };
        // Copies of what was there before the call, into variables merged
        // in a landing pad.
        let mut moved: Vec<OpId> = Vec::new();
        for &o in &ops[call + 1..] {
            let op = self.op(o);
            if op.code() != OpCode::Copy || !local(op.get_in(0)) {
                continue;
            }
            let known = self.f.vn(op.get_in(0)).get_def().is_none_or(|d| {
                moved.contains(&d)
                    || self.op(d).code() != OpCode::Indirect && !ops[call..].contains(&d)
            });
            if known && op.get_out().is_some_and(local) {
                moved.push(o);
            }
        }
        let mut merged: Vec<OpId> = Vec::new();
        for &o in moved.iter().rev() {
            let Some(out) = self.op(o).get_out() else {
                continue;
            };
            if self.f.vn(out).descend().iter().any(|u| {
                merged.contains(u)
                    || self.op(*u).code() == OpCode::Multiequal
                        && self
                            .op(*u)
                            .get_parent()
                            .is_some_and(|b| landing.contains(&self.block_index(b)))
            }) {
                merged.push(o);
            }
        }
        merged.reverse();
        // Not when the call, or anything written before the copy, reads what
        // the variable held.
        let written: HashSet<u32> = merged
            .iter()
            .filter_map(|&o| self.key(self.op(o).get_out()?))
            .collect();
        let mut seen: HashSet<VarnodeId> = HashSet::default();
        let mut work: Vec<VarnodeId> = ops[call..]
            .iter()
            .filter(|o| !merged.contains(o))
            .flat_map(|&o| (0..self.op(o).num_input()).map(move |i| self.op(o).get_in(i)))
            .collect();
        while let Some(v) = work.pop() {
            if !seen.insert(v) {
                continue;
            }
            if seen.len() > 256 || self.key(v).is_some_and(|k| written.contains(&k)) {
                return;
            }
            if let Some(d) = self.def(v)
                && !matches!(d.code(), OpCode::Multiequal | OpCode::Indirect)
            {
                work.extend((0..d.num_input()).map(|i| d.get_in(i)));
            }
        }
        ops.retain(|o| !merged.contains(o));
        ops.splice(call..call, merged);
    }

    /// Sets the variables of the handler values that change here: when block
    /// `b` starts (`after` is empty), or after the last op of `after`.
    pub(super) fn set_handler_values(&mut self, b: i32, after: &[OpId]) -> R<()> {
        let Some(eh) = self.eh.as_ref() else {
            return Ok(());
        };
        let sets: Vec<(u16, VarnodeId)> = eh
            .handler_values
            .iter()
            .filter_map(|h| {
                let v = match after.last() {
                    None => h.at_start.get(&b),
                    Some(o) => h.after.get(o),
                };
                Some((h.local?, *v?))
            })
            .collect();
        if sets.is_empty() {
            return Ok(());
        }
        // What throws before this in the native code does so with the value
        // from before, so nothing may still wait to be written.
        if after.iter().any(|d| {
            self.deferred_ops.contains(d)
                && !self.deferred_emitted.contains(d)
                && matches!(
                    self.op(*d).code(),
                    OpCode::Load
                        | OpCode::Call
                        | OpCode::Callind
                        | OpCode::IntDiv
                        | OpCode::IntSdiv
                )
        }) {
            fail!("exception handling not supported");
        }
        self.spill();
        for (local, v) in sets {
            let ty = self.local_types[&local].clone();
            self.load(v, Some(&ty))?;
            self.asm.stloc(local);
            self.handler_sets_done += 1;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn with_folded(
        throws: &[(i32, char)],
        next: &[(i32, &[i32])],
        computed: &[(char, i32)],
        folded: &[i32],
    ) -> Option<Sets<char>> {
        let next: BTreeMap<i32, Vec<i32>> = next.iter().map(|&(b, n)| (b, n.to_vec())).collect();
        let ways = Ways {
            blocks: next.keys().copied().collect(),
            folded: folded.iter().copied().collect(),
            entered: BTreeSet::new(),
            throws: throws.iter().copied().collect(),
            jumps: next.clone(),
            next,
        };
        place_sets(&ways, |v| computed.iter().find(|c| c.0 == v).map(|c| c.1))
    }

    fn sets(
        throws: &[(i32, char)],
        next: &[(i32, &[i32])],
        computed: &[(char, i32)],
    ) -> Sets<char> {
        with_folded(throws, next, computed, &[]).unwrap()
    }

    #[test]
    fn one_value_is_set_when_the_try_starts() {
        let s = sets(&[(1, 'a'), (2, 'a')], &[(1, &[2]), (2, &[])], &[]);
        assert_eq!(s.at_start, BTreeMap::from([(1, 'a')]));
        assert!(s.computed.is_empty());
    }

    #[test]
    fn a_call_that_computes_the_next_value_throws_with_the_old_one() {
        // `v = F(v); G(v);`
        let s = sets(&[(1, 'a'), (2, 'b')], &[(1, &[2]), (2, &[])], &[('b', 1)]);
        assert_eq!(s.at_start, BTreeMap::from([(1, 'a'), (2, 'b')]));
        assert!(s.computed.is_empty());
    }

    #[test]
    fn a_value_computed_before_the_call_is_set_there() {
        let s = sets(&[(2, 'b')], &[(1, &[2]), (2, &[])], &[('b', 1)]);
        assert!(s.at_start.is_empty());
        assert_eq!(s.computed, BTreeMap::from([(1, 'b')]));
    }

    #[test]
    fn a_loop_sets_it_back() {
        // Block 1 throws with `a` and block 2 with `b`, round and round.
        let s = sets(
            &[(1, 'a'), (2, 'b')],
            &[(1, &[2]), (2, &[1, 3]), (3, &[])],
            &[],
        );
        assert_eq!(s.at_start, BTreeMap::from([(1, 'a'), (2, 'b')]));
    }

    #[test]
    fn a_way_into_a_loop_sets_it() {
        let ways = Ways {
            blocks: BTreeSet::from([1]),
            folded: BTreeSet::new(),
            entered: BTreeSet::from([1]),
            throws: BTreeMap::from([(1, 'a')]),
            next: BTreeMap::from([(1, vec![1])]),
            jumps: BTreeMap::from([(1, vec![1])]),
        };
        let s = place_sets(&ways, |_| None).unwrap();
        assert_eq!(s.at_start, BTreeMap::from([(1, 'a')]));
    }

    #[test]
    fn ways_that_need_different_values_each_set_theirs() {
        let s = sets(
            &[(2, 'a'), (3, 'b')],
            &[(1, &[2, 3]), (2, &[]), (3, &[])],
            &[],
        );
        assert_eq!(s.at_start, BTreeMap::from([(2, 'a'), (3, 'b')]));
    }

    #[test]
    fn a_folded_block_leaves_the_set_to_the_ones_after_it() {
        // 2 is part of a statement of 1; 3 then throws with `b`.
        let next: &[(i32, &[i32])] = &[(1, &[2]), (2, &[3]), (3, &[])];
        let s = with_folded(&[(1, 'a'), (3, 'b')], next, &[], &[2]).unwrap();
        assert_eq!(s.at_start, BTreeMap::from([(1, 'a'), (3, 'b')]));
    }

    #[test]
    fn a_folded_raise_needs_the_value_of_the_block_before_it() {
        let next: &[(i32, &[i32])] = &[(1, &[2, 3]), (2, &[]), (3, &[])];
        assert_eq!(with_folded(&[(2, 'a'), (3, 'b')], next, &[], &[2]), None);
        let s = with_folded(&[(2, 'a'), (3, 'a')], next, &[], &[2]).unwrap();
        assert_eq!(s.at_start, BTreeMap::from([(1, 'a')]));
    }
}
