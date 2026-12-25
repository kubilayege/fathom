//! `MoveNext` taken apart by the state it starts in.
//!
//! Compiled for IL2CPP and lifted back, the state machine of an iterator
//! no longer has the C# compiler's shape: the dispatch is mixed with the
//! code it leads to, states share their tails, and one `return` serves the
//! yields and the ends (`return state == 0`). What it does is still
//! decided by a few variables that only ever hold constants: the state,
//! the locals copied from it, and those the return value is made of.
//!
//! So this pass runs `MoveNext` over the values of those variables. Each
//! block is copied once for every combination it is reached with, starting
//! from the entry in state 0; what the variables decide is decided in the
//! copy. A `return true` in state `k` becomes a `yield` and goes on at the
//! entry in state `k`, which is what the next call of `MoveNext` does.
//! Nothing is recognised: whatever a variable's value does not decide
//! stays as it was, and a return or a state that stays unknown fails.

use fathom_cil::Token;
use fathom_cil::det::{HashMap, HashSet};
use fathom_cil::ir::*;
use fathom_cil::sig::{Primitive, TypeSig};
use std::collections::BTreeMap;

/// What the pass needs to know about the state machine.
pub(crate) struct Machine<'a> {
    pub is_state: &'a dyn Fn(Token) -> bool,
    pub is_current: &'a dyn Fn(Token) -> bool,
    /// The state a finally method (`<>m__FinallyN`) goes back to.
    pub finally_state: &'a dyn Fn(Token) -> Option<i64>,
    /// Whether the states mark try blocks, so that the same code in two
    /// states is not the same code.
    pub has_finally: bool,
}

/// The known values of the deciding variables at some point.
#[derive(Clone, Default, PartialEq, Eq, Hash)]
struct Known {
    state: Option<i64>,
    locals: BTreeMap<u16, i64>,
    /// Those of the block's own parameters, by index.
    params: BTreeMap<usize, i64>,
}

impl Known {
    /// What holds in both.
    fn meet(&self, other: &Self) -> Self {
        fn both<K: Ord + Copy>(a: &BTreeMap<K, i64>, b: &BTreeMap<K, i64>) -> BTreeMap<K, i64> {
            a.iter()
                .filter(|(k, v)| b.get(k) == Some(v))
                .map(|(k, v)| (*k, *v))
                .collect()
        }
        Self {
            state: self.state.filter(|s| other.state == Some(*s)),
            locals: both(&self.locals, &other.locals),
            params: both(&self.params, &other.params),
        }
    }
}

/// Times the walk starts over because a region's entry is reached with
/// other values than before.
const RESTARTS: usize = 64;

/// `MoveNext` as the code its successive calls run, from state 0. Returns
/// of true are `yield`s of the current value, those of false return
/// nothing. The current value is a local, the last one.
pub(crate) fn specialise(f: &Function, machine: &Machine) -> Result<Function, String> {
    if !f.blocks[0].params.is_empty() {
        return Err("entry with values on the stack".into());
    }
    // A body that was not recovered decides nothing by the state.
    if !f
        .blocks
        .iter()
        .flat_map(|b| &b.insts)
        .any(|i| matches!(i.op, Op::LdFld(t) if (machine.is_state)(t)))
    {
        return Err("no dispatch on the state".into());
    }
    let deciding = Deciding::of(f, machine);
    let live = live_deciding(f, machine, &deciding);
    let handlers = handlers(f);
    // Blocks a region starts at stay single: the region is found by them.
    let mut single: HashMap<usize, Option<Known>> = HashMap::default();
    for region in &f.regions {
        if region.kind != RegionKind::Pinned
            && let Some(b) = f.blocks.iter().position(|b| b.il_start == region.start)
        {
            single.insert(b, None);
        }
    }
    for _ in 0..RESTARTS {
        let mut walk = Walk {
            f,
            machine,
            deciding: &deciding,
            live: &live,
            handlers: &handlers,
            single: &mut single,
            restart: false,
            copies: HashMap::default(),
            order: Vec::new(),
            out: Function {
                blocks: Vec::new(),
                values: Vec::new(),
                ..f.clone()
            },
        };
        walk.run()?;
        if !walk.restart {
            let mut out = walk.finish(f);
            join_blocks(&mut out);
            yield_values(&mut out);
            crate::iterators::redefine(&mut out);
            debug_assert_eq!(out.verify(), Ok(()));
            return Ok(out);
        }
    }
    Err("values at a try statement that do not settle".into())
}

/// The variables that decide what `MoveNext` does.
struct Deciding {
    locals: HashSet<u16>,
    params: HashSet<ValueId>,
}

impl Deciding {
    /// Those holding the state or something computed from it, and those
    /// the state and the return value come from.
    fn of(f: &Function, machine: &Machine) -> Self {
        let mut incoming: HashMap<ValueId, Vec<ValueId>> = HashMap::default();
        for block in &f.blocks {
            for edge in block.terminator.edges() {
                for (param, arg) in f.block(edge.target).params.iter().zip(&edge.args) {
                    incoming.entry(*param).or_default().push(*arg);
                }
            }
        }
        let computes = |op: &Op| {
            matches!(
                op,
                Op::Binary(_) | Op::Unary(_) | Op::Compare(_) | Op::Conv { .. }
            )
        };
        let insts = || f.blocks.iter().flat_map(|b| &b.insts);
        // What the state and the return value are made of.
        let mut values: HashSet<ValueId> = HashSet::default();
        let mut locals: HashSet<u16> = HashSet::default();
        let mut work: Vec<ValueId> = Vec::new();
        for block in &f.blocks {
            if let Terminator::Return(Some(v)) = block.terminator {
                work.push(v);
            }
        }
        for inst in insts() {
            if matches!(inst.op, Op::StFld(t) if (machine.is_state)(t)) {
                work.push(inst.args[1]);
            }
        }
        while let Some(v) = work.pop() {
            if !values.insert(v) {
                continue;
            }
            match f.value(v).def {
                ValueDef::Param { .. } => work.extend(incoming.get(&v).into_iter().flatten()),
                ValueDef::Inst { block, index } => {
                    let inst = &f.block(block).insts[index as usize];
                    match inst.op {
                        Op::LdLoc(n) => {
                            if locals.insert(n) {
                                work.extend(
                                    insts().filter(|i| i.op == Op::StLoc(n)).map(|i| i.args[0]),
                                );
                            }
                        }
                        ref op if computes(op) => work.extend(&inst.args),
                        _ => {}
                    }
                }
            }
        }
        // What is made of the state.
        let mut from_state: HashSet<ValueId> = HashSet::default();
        let mut holding: HashSet<u16> = HashSet::default();
        loop {
            let before = (from_state.len(), holding.len());
            for inst in insts() {
                let known = match inst.op {
                    Op::LdFld(t) => (machine.is_state)(t),
                    Op::LdLoc(n) => holding.contains(&n),
                    Op::StLoc(n) => {
                        if from_state.contains(&inst.args[0]) {
                            holding.insert(n);
                        }
                        false
                    }
                    ref op => computes(op) && inst.args.iter().any(|a| from_state.contains(a)),
                };
                if known && let Some(result) = inst.result {
                    from_state.insert(result);
                }
            }
            for (param, args) in &incoming {
                if args.iter().any(|a| from_state.contains(a)) {
                    from_state.insert(*param);
                }
            }
            if before == (from_state.len(), holding.len()) {
                break;
            }
        }
        locals.extend(holding);
        for inst in insts() {
            if let Op::LdLocA(n) = inst.op {
                locals.remove(&n);
            }
        }
        values.extend(from_state);
        let params = f
            .blocks
            .iter()
            .flat_map(|b| &b.params)
            .copied()
            .filter(|p| values.contains(p))
            .collect();
        Self { locals, params }
    }
}

/// The handlers an exception in each block can reach first or later.
fn handlers(f: &Function) -> Vec<Vec<usize>> {
    f.blocks
        .iter()
        .map(|block| {
            let mut found = Vec::new();
            let mut region = block.region;
            while let Some(id) = region {
                let info = &f.regions[id.0 as usize];
                if info.kind == RegionKind::Try {
                    found.extend(
                        f.regions
                            .iter()
                            .filter(|h| {
                                !matches!(h.kind, RegionKind::Try | RegionKind::Pinned)
                                    && h.parent == info.parent
                                    && h.clauses.iter().all(|c| info.clauses.contains(c))
                            })
                            .filter_map(|h| f.blocks.iter().position(|b| b.il_start == h.start)),
                    );
                }
                region = info.parent;
            }
            found
        })
        .collect()
}

/// What each block, or what follows it, reads of the deciding variables:
/// whether the state, and which locals.
fn live_deciding(
    f: &Function,
    machine: &Machine,
    deciding: &Deciding,
) -> Vec<(bool, HashSet<u16>)> {
    let handlers = handlers(f);
    let mut live: Vec<(bool, HashSet<u16>)> = vec![Default::default(); f.blocks.len()];
    loop {
        let mut changed = false;
        for (b, block) in f.blocks.iter().enumerate().rev() {
            let mut now: (bool, HashSet<u16>) = Default::default();
            for s in block.terminator.successors() {
                let next = &live[s.0 as usize];
                now.0 |= next.0;
                now.1.extend(&next.1);
            }
            // A return of true goes on in the state set last.
            if let Terminator::Return(Some(v)) = block.terminator {
                now.0 |= crate::iterators::constant(f, v) != Some(0);
            }
            for inst in block.insts.iter().rev() {
                match inst.op {
                    Op::StLoc(n) => {
                        now.1.remove(&n);
                    }
                    Op::LdLoc(n) if deciding.locals.contains(&n) => {
                        now.1.insert(n);
                    }
                    Op::StFld(t) if (machine.is_state)(t) => now.0 = false,
                    Op::LdFld(t) if (machine.is_state)(t) => now.0 = true,
                    _ => {}
                }
            }
            for &h in &handlers[b] {
                now.0 |= live[h].0;
                now.1.extend(&live[h].1);
            }
            now.0 |= machine.has_finally;
            if now != live[b] {
                live[b] = now;
                changed = true;
            }
        }
        if !changed {
            return live;
        }
    }
}

struct Walk<'a> {
    f: &'a Function,
    machine: &'a Machine<'a>,
    deciding: &'a Deciding,
    live: &'a [(bool, HashSet<u16>)],
    handlers: &'a [Vec<usize>],
    single: &'a mut HashMap<usize, Option<Known>>,
    restart: bool,
    copies: HashMap<(usize, Known), BlockId>,
    /// The block and the values each copy is made for.
    order: Vec<(usize, Known)>,
    out: Function,
}

impl Walk<'_> {
    fn run(&mut self) -> Result<(), String> {
        self.copy_of(
            BlockId(0),
            Known {
                state: Some(0),
                ..Default::default()
            },
        );
        let most = self.f.blocks.len() * 4 + 32;
        let mut next = 0;
        while next < self.order.len() && !self.restart {
            if self.order.len() > most {
                return Err("body that grows too much when taken apart by state".into());
            }
            let (block, known) = self.order[next].clone();
            self.copy(next, block, known)?;
            next += 1;
        }
        Ok(())
    }

    /// The copy of `block` for these values, made later when it is new.
    fn copy_of(&mut self, block: BlockId, mut known: Known) -> BlockId {
        let b = block.0 as usize;
        let live = &self.live[b];
        if !live.0 {
            known.state = None;
        }
        known.locals.retain(|n, _| live.1.contains(n));
        if let Some(entry) = self.single.get_mut(&b) {
            let met = match entry {
                Some(before) => before.meet(&known),
                None => known.clone(),
            };
            if entry.as_ref().is_some_and(|before| *before != met) {
                self.restart = true;
            }
            *entry = Some(met.clone());
            known = met;
        }
        let key = (b, known);
        if let Some(&id) = self.copies.get(&key) {
            return id;
        }
        let id = BlockId(self.order.len() as u32);
        self.copies.insert(key.clone(), id);
        self.order.push(key);
        id
    }

    fn value(&mut self, ty: Ty) -> ValueId {
        self.out.values.push(Value {
            ty,
            // `redefine` sets it.
            def: ValueDef::Inst {
                block: BlockId(0),
                index: 0,
            },
        });
        ValueId(self.out.values.len() as u32 - 1)
    }

    fn copy(&mut self, id: usize, b: usize, mut known: Known) -> Result<(), String> {
        let f = self.f;
        let block = &f.blocks[b];
        let mut renamed: HashMap<ValueId, ValueId> = HashMap::default();
        let mut values: HashMap<ValueId, i64> = HashMap::default();
        let mut params = Vec::with_capacity(block.params.len());
        for (i, &param) in block.params.iter().enumerate() {
            let new = self.value(f.value(param).ty.clone());
            renamed.insert(param, new);
            params.push(new);
            if let Some(&v) = known.params.get(&i) {
                values.insert(param, v);
            }
        }
        known.params.clear();
        for &h in &self.handlers[b] {
            self.copy_of(BlockId(h as u32), known.clone());
        }
        let mut insts: Vec<Inst> = Vec::with_capacity(block.insts.len());
        // The unknown values deciding locals hold, for what a branch on
        // one of them tells.
        let mut holds_value: BTreeMap<u16, ValueId> = BTreeMap::default();
        for inst in &block.insts {
            let result = match &inst.op {
                Op::LdFld(t) if (self.machine.is_state)(*t) => known.state,
                Op::LdLoc(n) => known.locals.get(n).copied(),
                op => fold(op, &inst.args, &values),
            };
            let mut new = inst.clone();
            new.result = inst.result.map(|r| {
                let v = self.value(f.value(r).ty.clone());
                renamed.insert(r, v);
                v
            });
            if let (Some(v), Some(r)) = (result, inst.result) {
                values.insert(r, v);
                new.op = Op::Const(Constant::I4(v as i32));
                new.args.clear();
                new.prefixes = Default::default();
                insts.push(new);
                continue;
            }
            for arg in &mut new.args {
                *arg = renamed[arg];
            }
            let mut decided = false;
            match inst.op {
                Op::LdLoc(n) if self.deciding.locals.contains(&n) => {
                    if let Some(result) = inst.result {
                        holds_value.insert(n, result);
                    }
                }
                Op::StLoc(n) if self.deciding.locals.contains(&n) => {
                    match values.get(&inst.args[0]) {
                        Some(&v) => known.locals.insert(n, v),
                        None => known.locals.remove(&n),
                    };
                    holds_value.insert(n, inst.args[0]);
                    decided = true;
                }
                Op::StFld(t) if (self.machine.is_state)(t) => {
                    known.state = values.get(&inst.args[1]).copied();
                    // The value may have come from another block.
                    if let Some(v) = known.state {
                        let constant = self.value(i4());
                        insts.push(Inst {
                            il_offset: inst.il_offset,
                            op: Op::Const(Constant::I4(v as i32)),
                            args: Vec::new(),
                            result: Some(constant),
                            prefixes: Default::default(),
                        });
                        new.args[1] = constant;
                    }
                    decided = true;
                }
                Op::StFld(t) if (self.machine.is_current)(t) => {
                    new.op = Op::StLoc(self.current());
                    new.args.remove(0);
                }
                Op::LdFld(t) if (self.machine.is_current)(t) => {
                    new.op = Op::LdLoc(self.current());
                    new.args.clear();
                }
                Op::LdFldA(t) if (self.machine.is_current)(t) => {
                    new.op = Op::LdLocA(self.current());
                    new.args.clear();
                }
                Op::Call { method, .. } => {
                    if let Some(state) = (self.machine.finally_state)(method) {
                        known.state = Some(state);
                        decided = true;
                    }
                }
                _ => {}
            }
            insts.push(new);
            if decided {
                for &h in &self.handlers[b] {
                    self.copy_of(BlockId(h as u32), known.clone());
                }
            }
        }
        let terminator = match &block.terminator {
            Terminator::Return(value) => {
                let returned = value.ok_or("MoveNext returning nothing")?;
                match values.get(&returned) {
                    Some(0) => Terminator::Return(None),
                    Some(_) => {
                        let state = known.state.ok_or("yield to an unknown state")?;
                        if state < 0 {
                            return Err("return true without a state to go on in".into());
                        }
                        let n = self.current();
                        let current = self.value(self.out.locals[n as usize].clone());
                        for (op, args, result) in [
                            (Op::LdLoc(n), Vec::new(), Some(current)),
                            (Op::Yield, vec![current], None),
                        ] {
                            insts.push(Inst {
                                il_offset: block.il_end,
                                op,
                                args,
                                result,
                                prefixes: Default::default(),
                            });
                        }
                        // The next call: its locals start over.
                        let next = Known {
                            state: Some(state),
                            ..Default::default()
                        };
                        Terminator::Jump(Edge {
                            target: self.copy_of(BlockId(0), next),
                            args: Vec::new(),
                        })
                    }
                    None => return Err("MoveNext returns a computed value".into()),
                }
            }
            Terminator::Jump(e) => Terminator::Jump(self.edge(e, &known, &values, &renamed)),
            Terminator::Branch {
                condition,
                operands,
                taken,
                fallthrough,
            } => match holds(*condition, operands, &values) {
                Some(yes) => {
                    let e = if yes { taken } else { fallthrough };
                    Terminator::Jump(self.edge(e, &known, &values, &renamed))
                }
                None => {
                    let told = |outcome: bool| {
                        let mut known = known.clone();
                        let truth = match condition {
                            Condition::True => outcome,
                            Condition::False => !outcome,
                            _ => return known,
                        };
                        let tested = operands[0];
                        for (&n, &held) in &holds_value {
                            if held == tested && (!truth || self.boolean(tested, n)) {
                                known.locals.insert(n, truth as i64);
                            }
                        }
                        known
                    };
                    let (on_taken, on_fallthrough) = (told(true), told(false));
                    Terminator::Branch {
                        condition: *condition,
                        operands: operands.iter().map(|o| renamed[o]).collect(),
                        taken: self.edge(taken, &on_taken, &values, &renamed),
                        fallthrough: self.edge(fallthrough, &on_fallthrough, &values, &renamed),
                    }
                }
            },
            Terminator::Switch {
                value,
                targets,
                default,
            } => match values.get(value) {
                Some(&v) => {
                    let e = usize::try_from(v)
                        .ok()
                        .and_then(|v| targets.get(v))
                        .unwrap_or(default);
                    Terminator::Jump(self.edge(e, &known, &values, &renamed))
                }
                None => Terminator::Switch {
                    value: renamed[value],
                    targets: targets
                        .iter()
                        .map(|e| self.edge(e, &known, &values, &renamed))
                        .collect(),
                    default: self.edge(default, &known, &values, &renamed),
                },
            },
            Terminator::Leave(target) => {
                // The finally handlers on the way may set any of them.
                let mut after = known.clone();
                for block in &f.blocks {
                    let handler = block.region.is_some_and(|r| {
                        let mut region = Some(r);
                        std::iter::from_fn(|| {
                            let info = &f.regions[region?.0 as usize];
                            region = info.parent;
                            Some(info.kind)
                        })
                        .any(|k| k == RegionKind::Finally)
                    });
                    if !handler {
                        continue;
                    }
                    for inst in &block.insts {
                        match inst.op {
                            Op::StLoc(n) => {
                                after.locals.remove(&n);
                            }
                            Op::StFld(t) if (self.machine.is_state)(t) => after.state = None,
                            _ => {}
                        }
                    }
                }
                Terminator::Leave(self.copy_of(*target, after))
            }
            Terminator::Throw(v) => Terminator::Throw(renamed[v]),
            Terminator::EndFilter(v) => Terminator::EndFilter(renamed[v]),
            Terminator::Rethrow => Terminator::Rethrow,
            Terminator::EndFinally => Terminator::EndFinally,
            Terminator::Jmp(_) => return Err("MoveNext that jumps to another method".into()),
        };
        debug_assert_eq!(id, self.out.blocks.len());
        self.out.blocks.push(Block {
            il_start: block.il_start,
            il_end: block.il_end,
            region: block.region,
            params,
            insts,
            terminator,
        });
        Ok(())
    }

    /// Whether a value local `n` holds is 0 or 1.
    fn boolean(&self, value: ValueId, n: u16) -> bool {
        let is = |ty: &Ty| ty.sig == Some(TypeSig::Primitive(Primitive::Bool));
        let known = self.f.value(value);
        is(&known.ty)
            || is(&self.f.locals[n as usize])
            || matches!(known.def, ValueDef::Inst { block, index }
                if matches!(self.f.block(block).insts[index as usize].op, Op::Compare(_)))
    }

    /// The local of the current value: the last.
    fn current(&self) -> u16 {
        self.out.locals.len() as u16 - 1
    }

    fn edge(
        &mut self,
        e: &Edge,
        known: &Known,
        values: &HashMap<ValueId, i64>,
        renamed: &HashMap<ValueId, ValueId>,
    ) -> Edge {
        let mut known = known.clone();
        for (i, (param, arg)) in self
            .f
            .block(e.target)
            .params
            .iter()
            .zip(&e.args)
            .enumerate()
        {
            if self.deciding.params.contains(param)
                && let Some(&v) = values.get(arg)
            {
                known.params.insert(i, v);
            }
        }
        Edge {
            target: self.copy_of(e.target, known),
            args: e.args.iter().map(|a| renamed[a]).collect(),
        }
    }

    /// The copies in the order of the blocks they are of. Further copies of
    /// a block start at offsets of their own, since regions and statements
    /// are found by offset.
    fn finish(self, f: &Function) -> Function {
        let mut out = self.out;
        let mut order: Vec<usize> = (0..out.blocks.len()).collect();
        order.sort_by_key(|&i| (self.order[i].0, i));
        let mut place = vec![BlockId(0); order.len()];
        for (new, &old) in order.iter().enumerate() {
            place[old] = BlockId(new as u32);
        }
        let mut blocks: Vec<Option<Block>> = out.blocks.into_iter().map(Some).collect();
        let mut offset = f.blocks.iter().map(|b| b.il_end).max().unwrap_or(0) + 0x10;
        let mut seen: HashSet<usize> = HashSet::default();
        out.blocks = order
            .iter()
            .map(|&old| {
                let mut block = blocks[old].take().expect("placed once");
                if !seen.insert(self.order[old].0) {
                    let length = block.il_end - block.il_start;
                    block.il_start = offset;
                    block.il_end = offset + length;
                    offset += length + 1;
                }
                retarget(&mut block.terminator, &|b| place[b.0 as usize]);
                block
            })
            .collect();
        crate::iterators::redefine(&mut out);
        out
    }
}

fn i4() -> Ty {
    Ty::exact(StackKind::I4, TypeSig::Primitive(Primitive::I4))
}

fn retarget(t: &mut Terminator, to: &dyn Fn(BlockId) -> BlockId) {
    match t {
        Terminator::Jump(e) => e.target = to(e.target),
        Terminator::Branch {
            taken, fallthrough, ..
        } => {
            taken.target = to(taken.target);
            fallthrough.target = to(fallthrough.target);
        }
        Terminator::Switch {
            targets, default, ..
        } => {
            for e in targets {
                e.target = to(e.target);
            }
            default.target = to(default.target);
        }
        Terminator::Leave(b) => *b = to(*b),
        _ => {}
    }
}

/// What a computation on known 32-bit integers gives.
pub(crate) fn fold(op: &Op, args: &[ValueId], values: &HashMap<ValueId, i64>) -> Option<i64> {
    let at = |i: usize| values.get(args.get(i)?).map(|v| *v as i32);
    Some(match op {
        Op::Const(Constant::I4(v)) => *v,
        Op::Binary(op) => {
            let (a, b) = (at(0)?, at(1)?);
            match op {
                BinaryOp::Add => a.wrapping_add(b),
                BinaryOp::Sub => a.wrapping_sub(b),
                BinaryOp::And => a & b,
                BinaryOp::Or => a | b,
                BinaryOp::Xor => a ^ b,
                _ => return None,
            }
        }
        Op::Unary(UnaryOp::Neg) => at(0)?.wrapping_neg(),
        Op::Unary(UnaryOp::Not) => !at(0)?,
        Op::Compare(op) => {
            let (a, b) = (at(0)?, at(1)?);
            i32::from(match op {
                CompareOp::Eq => a == b,
                CompareOp::Gt => a > b,
                CompareOp::Lt => a < b,
                CompareOp::GtUn => a as u32 > b as u32,
                CompareOp::LtUn => (a as u32) < b as u32,
            })
        }
        Op::Conv {
            to,
            overflow: false,
            ..
        } => {
            let a = at(0)?;
            match to {
                ConvTarget::I1 => a as i8 as i32,
                ConvTarget::U1 => a as u8 as i32,
                ConvTarget::I2 => a as i16 as i32,
                ConvTarget::U2 => a as u16 as i32,
                ConvTarget::I4 | ConvTarget::U4 => a,
                _ => return None,
            }
        }
        _ => return None,
    } as i64)
}

/// Whether a branch on known values is taken.
pub(crate) fn holds(
    condition: Condition,
    operands: &[ValueId],
    values: &HashMap<ValueId, i64>,
) -> Option<bool> {
    let a = *values.get(operands.first()?)? as i32;
    let b = match operands.get(1) {
        Some(b) => *values.get(b)? as i32,
        None => 0,
    };
    Some(match condition {
        Condition::True => a != 0,
        Condition::False => a == 0,
        Condition::Eq => a == b,
        Condition::NeUn => a != b,
        Condition::Ge => a >= b,
        Condition::Gt => a > b,
        Condition::Le => a <= b,
        Condition::Lt => a < b,
        Condition::GeUn => a as u32 >= b as u32,
        Condition::GtUn => a as u32 > b as u32,
        Condition::LeUn => a as u32 <= b as u32,
        Condition::LtUn => (a as u32) < b as u32,
    })
}

/// Joins each block with the one it alone jumps to.
fn join_blocks(f: &mut Function) {
    let mut entered = vec![0usize; f.blocks.len()];
    entered[0] = 1;
    for block in &f.blocks {
        for s in block.terminator.successors() {
            entered[s.0 as usize] += 1;
        }
    }
    let starts: HashSet<u32> = f.regions.iter().map(|r| r.start).collect();
    let mut gone = vec![false; f.blocks.len()];
    for b in 0..f.blocks.len() {
        if gone[b] {
            continue;
        }
        while let Terminator::Jump(edge) = &f.blocks[b].terminator {
            let t = edge.target.0 as usize;
            if t == b
                || entered[t] != 1
                || f.blocks[t].region != f.blocks[b].region
                || starts.contains(&f.blocks[t].il_start)
            {
                break;
            }
            let renamed: HashMap<ValueId, ValueId> = f.blocks[t]
                .params
                .iter()
                .copied()
                .zip(edge.args.iter().copied())
                .collect();
            let name = |v: ValueId| *renamed.get(&v).unwrap_or(&v);
            let insts = std::mem::take(&mut f.blocks[t].insts);
            let end = std::mem::replace(&mut f.blocks[t].terminator, Terminator::Return(None));
            let end = crate::iterators::map_terminator(&end, &name, &|b| b);
            f.blocks[t].params.clear();
            gone[t] = true;
            f.blocks[b].insts.extend(insts.into_iter().map(|mut i| {
                for a in &mut i.args {
                    *a = name(*a);
                }
                i
            }));
            f.blocks[b].terminator = end;
        }
    }
    // The rest closes up.
    let mut place = vec![BlockId(0); f.blocks.len()];
    let mut next = 0;
    for (b, gone) in gone.iter().enumerate() {
        if !gone {
            place[b] = BlockId(next);
            next += 1;
        }
    }
    let mut index = 0;
    f.blocks.retain(|_| {
        index += 1;
        !gone[index - 1]
    });
    for block in &mut f.blocks {
        retarget(&mut block.terminator, &|b| place[b.0 as usize]);
    }
}

/// `yield` of the current value yields what the same block set it to; the
/// store goes when every yield does.
fn yield_values(f: &mut Function) {
    let current = f.locals.len() as u16 - 1;
    // One made in place, member by member.
    if f.blocks
        .iter()
        .flat_map(|b| &b.insts)
        .any(|i| i.op == Op::LdLocA(current))
    {
        return;
    }
    for block in &mut f.blocks {
        let mut set: Option<ValueId> = None;
        let mut loads: HashMap<ValueId, ValueId> = HashMap::default();
        for inst in &mut block.insts {
            match inst.op {
                Op::StLoc(n) if n == current => set = Some(inst.args[0]),
                Op::LdLoc(n) if n == current => {
                    if let (Some(value), Some(result)) = (set, inst.result) {
                        loads.insert(result, value);
                    }
                }
                Op::Yield => {
                    if let Some(&value) = loads.get(&inst.args[0]) {
                        inst.args[0] = value;
                    }
                }
                _ => {}
            }
        }
        let used: HashSet<ValueId> = block
            .insts
            .iter()
            .flat_map(|i| i.args.iter().copied())
            .chain(block.terminator.operands())
            .chain(
                block
                    .terminator
                    .edges()
                    .iter()
                    .flat_map(|e| e.args.iter().copied()),
            )
            .collect();
        block
            .insts
            .retain(|i| i.op != Op::LdLoc(current) || i.result.is_some_and(|r| used.contains(&r)));
    }
    let insts = || f.blocks.iter().flat_map(|b| &b.insts);
    if !insts().any(|i| i.op == Op::LdLoc(current)) {
        for block in &mut f.blocks {
            block.insts.retain(|i| i.op != Op::StLoc(current));
        }
    }
}

/// Every call of `MoveNext` starts with its own locals unset; in the
/// method they live on. Those (the first `own`) that something reads after
/// a `yield` without setting them are set to their default there.
pub(crate) fn reset_locals(
    f: &mut Function,
    own: usize,
    struct_fields: &dyn Fn(&TypeSig) -> Option<usize>,
    method_name: &dyn Fn(Token) -> Option<String>,
) -> Result<(), String> {
    crate::iterators::prune(f);
    crate::iterators::redefine(f);
    let reads = Reads::of(f, own, struct_fields, method_name);
    let live = reads.live();
    // From the last, so that the places before stay where they are.
    let mut resets: Vec<(usize, usize, Vec<u16>)> = Vec::new();
    for (b, block) in f.blocks.iter().enumerate() {
        for (i, inst) in block.insts.iter().enumerate().rev() {
            if inst.op == Op::Yield {
                let mut read: Vec<u16> = reads.before(&live, b, i + 1).into_iter().collect();
                read.sort_unstable();
                resets.push((b, i, read));
            }
        }
    }
    for (b, i, read) in resets {
        let mut insts: Vec<Inst> = Vec::new();
        for n in read {
            let ty = f.locals[n as usize].clone();
            let float = |p| ty.sig == Some(TypeSig::Primitive(p));
            let zero = match ty.kind {
                StackKind::I4 => Some(Constant::I4(0)),
                StackKind::I8 => Some(Constant::I8(0)),
                StackKind::Ref => Some(Constant::Null),
                StackKind::F if float(Primitive::R4) => Some(Constant::R4(0)),
                StackKind::F if float(Primitive::R8) => Some(Constant::R8(0)),
                _ => None,
            };
            let (first, ty, second) = match (zero, &ty.sig) {
                (Some(zero), _) => (Op::Const(zero), ty, Op::StLoc(n)),
                (None, Some(TypeSig::Type(_, token))) => (
                    Op::LdLocA(n),
                    Ty::kind(StackKind::ByRef),
                    Op::InitObj(*token),
                ),
                _ => return Err("variable read after a yield that did not set it".into()),
            };
            let value = ValueId(f.values.len() as u32);
            f.values.push(Value {
                ty,
                def: ValueDef::Inst {
                    block: BlockId(b as u32),
                    index: 0,
                },
            });
            for (op, args, result) in [
                (first, Vec::new(), Some(value)),
                (second, vec![value], None),
            ] {
                insts.push(Inst {
                    il_offset: f.blocks[b].insts[i].il_offset,
                    op,
                    args,
                    result,
                    prefixes: Default::default(),
                });
            }
        }
        f.blocks[b].insts.splice(i + 1..i + 1, insts);
    }
    crate::iterators::redefine(f);
    Ok(())
}

/// The locals read from block `b` on before they are set.
pub(crate) fn read_from(f: &Function, b: BlockId) -> HashSet<u16> {
    let reads = Reads::of(f, f.locals.len(), &|_| None, &|_| None);
    reads.live().swap_remove(b.0 as usize)
}

/// Which locals are read before they are set.
struct Reads<'a> {
    f: &'a Function,
    own: usize,
    struct_fields: &'a dyn Fn(&TypeSig) -> Option<usize>,
    method_name: &'a dyn Fn(Token) -> Option<String>,
    /// Addresses of locals only taken to set the local or a field of it.
    setting: HashMap<ValueId, u16>,
}

impl<'a> Reads<'a> {
    fn of(
        f: &'a Function,
        own: usize,
        struct_fields: &'a dyn Fn(&TypeSig) -> Option<usize>,
        method_name: &'a dyn Fn(Token) -> Option<String>,
    ) -> Self {
        let mut reads = Self {
            f,
            own,
            struct_fields,
            method_name,
            setting: HashMap::default(),
        };
        for inst in f.blocks.iter().flat_map(|b| &b.insts) {
            if let (Op::LdLocA(n), Some(result)) = (&inst.op, inst.result) {
                reads.setting.insert(result, *n);
            }
        }
        for block in &f.blocks {
            for inst in &block.insts {
                let from = usize::from(reads.sets(inst));
                for arg in inst.args.iter().skip(from) {
                    reads.setting.remove(arg);
                }
            }
            for arg in block.terminator.operands() {
                reads.setting.remove(&arg);
            }
            for arg in block.terminator.edges().iter().flat_map(|e| &e.args) {
                reads.setting.remove(arg);
            }
        }
        reads
    }

    /// Whether an instruction only sets what its first operand points at,
    /// or a field of it.
    fn sets(&self, inst: &Inst) -> bool {
        match inst.op {
            Op::InitObj(_) | Op::StObj(_) | Op::StFld(_) => true,
            Op::Call {
                kind: CallKind::Call,
                method,
            } => (self.method_name)(method).is_some_and(|n| n == ".ctor"),
            _ => false,
        }
    }

    /// The locals read at instruction `at` of block `b` or after it before
    /// they are set, given those read from the start of each block.
    fn before(&self, live: &[HashSet<u16>], b: usize, at: usize) -> HashSet<u16> {
        let block = &self.f.blocks[b];
        let mut now: HashSet<u16> = HashSet::default();
        for s in block.terminator.successors() {
            now.extend(&live[s.0 as usize]);
        }
        // Fields of a local set from here on, before it is read.
        let mut fields: HashMap<u16, HashSet<Token>> = HashMap::default();
        for inst in block.insts[at..].iter().rev() {
            let set = inst
                .args
                .first()
                .filter(|_| self.sets(inst))
                .and_then(|a| self.setting.get(a));
            match inst.op {
                Op::StLoc(n) => {
                    now.remove(&n);
                }
                Op::LdLoc(n) | Op::LdLocA(n)
                    if (n as usize) < self.own
                        && inst.result.is_some_and(|r| !self.setting.contains_key(&r)) =>
                {
                    now.insert(n);
                    fields.remove(&n);
                }
                Op::StFld(field) => {
                    let Some(n) = set else { continue };
                    let sig = self.f.locals[*n as usize].sig.as_ref();
                    let set = fields.entry(*n).or_default();
                    set.insert(field);
                    if sig.and_then(|s| (self.struct_fields)(s)) == Some(set.len()) {
                        now.remove(n);
                    }
                }
                _ => {
                    if let Some(n) = set {
                        now.remove(n);
                    }
                }
            }
        }
        now
    }

    fn live(&self) -> Vec<HashSet<u16>> {
        let handlers = handlers(self.f);
        let mut live: Vec<HashSet<u16>> = vec![HashSet::default(); self.f.blocks.len()];
        loop {
            let mut changed = false;
            for b in (0..live.len()).rev() {
                let mut now = self.before(&live, b, 0);
                for &h in &handlers[b] {
                    now.extend(&live[h]);
                }
                if now != live[b] {
                    live[b] = now;
                    changed = true;
                }
            }
            if !changed {
                return live;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const STATE: Token = Token(0x0400_0001);
    const CURRENT: Token = Token(0x0400_0002);
    const WORK: Token = Token(0x0600_0002);

    /// Writes blocks of instructions, numbering their values.
    struct Builder {
        f: Function,
    }

    impl Builder {
        fn new(locals: usize) -> Self {
            Self {
                f: Function {
                    method: Token(0x0600_0001),
                    args: Vec::new(),
                    locals: vec![i4(); locals],
                    init_locals: true,
                    ret: Some(i4()),
                    blocks: Vec::new(),
                    values: Vec::new(),
                    regions: Vec::new(),
                    max_stack: 2,
                    unreachable_bytes: 0,
                    diagnostics: Vec::new(),
                },
            }
        }

        fn block(&mut self) {
            let at = self.f.blocks.len() as u32 * 0x10;
            self.f.blocks.push(Block {
                il_start: at,
                il_end: at + 0x10,
                region: None,
                params: Vec::new(),
                insts: Vec::new(),
                terminator: Terminator::Return(None),
            });
        }

        fn op(&mut self, op: Op, args: &[ValueId]) -> ValueId {
            let sets = matches!(
                op,
                Op::StLoc(_) | Op::StFld(_) | Op::Call { .. } | Op::Yield
            );
            let result = (!sets).then(|| {
                self.f.values.push(Value {
                    ty: i4(),
                    def: ValueDef::Inst {
                        block: BlockId(0),
                        index: 0,
                    },
                });
                ValueId(self.f.values.len() as u32 - 1)
            });
            self.f.blocks.last_mut().expect("a block").insts.push(Inst {
                il_offset: 0,
                op,
                args: args.to_vec(),
                result,
                prefixes: Default::default(),
            });
            result.unwrap_or(ValueId(0))
        }

        fn number(&mut self, n: i32) -> ValueId {
            self.op(Op::Const(Constant::I4(n)), &[])
        }

        fn set(&mut self, field: Token, n: i32) {
            let this = self.op(Op::LdArg(0), &[]);
            let n = self.number(n);
            self.op(Op::StFld(field), &[this, n]);
        }

        fn end(&mut self, t: Terminator) {
            self.f.blocks.last_mut().expect("a block").terminator = t;
        }

        /// `if (local == n) goto yes; goto no;`
        fn test(&mut self, local: u16, n: i32, yes: u32, no: u32) {
            let value = self.op(Op::LdLoc(local), &[]);
            let n = self.number(n);
            self.end(Terminator::Branch {
                condition: Condition::Eq,
                operands: vec![value, n],
                taken: to(yes),
                fallthrough: to(no),
            });
        }

        fn specialised(mut self) -> Result<Function, String> {
            // The current value's local.
            self.f.locals.push(i4());
            crate::iterators::redefine(&mut self.f);
            self.f.verify().expect("a body that holds together");
            specialise(
                &self.f,
                &Machine {
                    is_state: &|t| t == STATE,
                    is_current: &|t| t == CURRENT,
                    finally_state: &|_| None,
                    has_finally: false,
                },
            )
        }
    }

    fn to(b: u32) -> Edge {
        Edge {
            target: BlockId(b),
            args: Vec::new(),
        }
    }

    fn work() -> Op {
        Op::Call {
            kind: CallKind::Call,
            method: WORK,
        }
    }

    /// `yield return 7; Work();` as lifted code has it: both states end in
    /// `return num == 0`.
    fn shared_return() -> Builder {
        let mut b = Builder::new(1);
        b.block();
        let this = b.op(Op::LdArg(0), &[]);
        let state = b.op(Op::LdFld(STATE), &[this]);
        b.op(Op::StLoc(0), &[state]);
        b.test(0, 0, 2, 1);
        b.block();
        b.test(0, 1, 3, 4);
        b.block();
        b.set(CURRENT, 7);
        b.set(STATE, 1);
        b.end(Terminator::Jump(to(4)));
        b.block();
        b.set(STATE, -1);
        b.op(work(), &[]);
        b.end(Terminator::Jump(to(4)));
        b.block();
        let num = b.op(Op::LdLoc(0), &[]);
        let zero = b.number(0);
        let ends = b.op(Op::Compare(CompareOp::Eq), &[num, zero]);
        b.end(Terminator::Return(Some(ends)));
        b
    }

    #[test]
    fn one_return_for_the_yield_and_the_end() {
        let f = shared_return().specialised().expect("taken apart");
        f.verify().expect("a body that holds together");
        let [block] = f.blocks.as_slice() else {
            panic!("one straight body, not\n{}", f.display());
        };
        assert_eq!(block.terminator, Terminator::Return(None));
        let at = |op: &Op| block.insts.iter().position(|i| i.op == *op);
        let (yields, works) = (at(&Op::Yield), at(&work()));
        assert!(yields.is_some() && yields < works);
        let yielded = block.insts[yields.expect("a yield")].args[0];
        assert_eq!(crate::iterators::constant(&f, yielded), Some(7));
    }

    #[test]
    fn a_yield_goes_on_in_the_state_it_leaves() {
        let mut b = shared_return();
        // Block 2 without `state = 1`: the next call starts in state 0.
        let insts = &mut b.f.blocks[2].insts;
        insts.truncate(insts.len() - 3);
        let f = b.specialised().expect("taken apart");
        // So it yields for ever.
        assert!(
            f.blocks
                .iter()
                .all(|b| !matches!(b.terminator, Terminator::Return(_)))
        );
    }

    #[test]
    fn a_result_the_state_does_not_decide_fails() {
        let mut b = shared_return();
        let value = b.f.blocks[4].insts[0].result;
        b.f.blocks[4].insts[0].op = Op::LdArg(1);
        b.f.blocks[4].terminator = Terminator::Return(value);
        assert_eq!(
            b.specialised(),
            Err("MoveNext returns a computed value".into())
        );
    }

    #[test]
    fn a_local_read_after_the_yield_starts_over() {
        let mut b = Builder::new(2);
        b.block();
        b.op(Op::Yield, &[]);
        let kept = b.op(Op::LdLoc(1), &[]);
        b.op(Op::StLoc(0), &[kept]);
        let read = b.op(Op::LdLoc(0), &[]);
        b.op(Op::StLoc(1), &[read]);
        crate::iterators::redefine(&mut b.f);
        let mut f = b.f;
        reset_locals(&mut f, 2, &|_| None, &|_| None).expect("reset");
        f.verify().expect("a body that holds together");
        let ops: Vec<&Op> = f.blocks[0].insts.iter().map(|i| &i.op).take(3).collect();
        // Only local 1: local 0 is set before it is read.
        assert_eq!(
            ops,
            [&Op::Yield, &Op::Const(Constant::I4(0)), &Op::StLoc(1)]
        );
        assert_eq!(f.blocks[0].insts.len(), 7);
    }
}
