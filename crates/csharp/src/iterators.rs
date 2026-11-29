//! Iterators.
//!
//! C# compiles a method with `yield return` into a state machine class
//! (`<Range>d__1`): the method only creates it, copying its arguments into
//! fields, and the class's `MoveNext` runs the body. That body keeps the
//! method's locals in fields, starts with a dispatch on a state field to
//! the code after the last `yield`, and for each `yield return x` stores
//! `x` in a current field, sets the state to the point to resume from, and
//! returns true; `yield break` and the end return false.
//!
//! This pass rewrites `MoveNext` into the method's own frame: fields of the
//! state machine become locals, the arguments and `this` they copy become
//! the arguments, the dispatch goes, and each return of true becomes a
//! `yield` followed by a jump to where the state machine resumes. Iterators
//! with try/finally (whose finally blocks the compiler moves into other
//! methods) are left as they are.

use fathom_cil::Token;
use fathom_cil::ir::*;
use fathom_cil::sig::TypeSig;
use std::collections::{HashMap, HashSet};

/// A field of the state machine.
pub struct Field {
    pub rid: u32,
    pub name: String,
    pub ty: Ty,
}

/// What the rewrite needs to know besides `MoveNext`.
pub struct Setup<'a> {
    pub fields: &'a [Field],
    /// Fields the method copies its arguments into, with the argument's
    /// IL index in the method.
    pub argument_fields: HashMap<u32, u16>,
    /// The method's argument types, `this` first for an instance method.
    pub args: Vec<Ty>,
    pub instance: bool,
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum Role {
    State,
    Current,
    InitialThread,
    This,
    Argument(u16),
    Local(u16),
    /// Copies of arguments for `GetEnumerator`; `MoveNext` never reads them.
    Unused,
}

/// `MoveNext` (`move_next`) rewritten as the body of the method the state
/// machine came from. `field_of` resolves a field token to its row.
pub fn rewrite(
    move_next: &Function,
    setup: &Setup,
    field_of: &dyn Fn(Token) -> Option<u32>,
) -> Result<Function, String> {
    if !move_next.regions.is_empty() {
        return Err("iterator with try blocks".into());
    }
    let mut f = move_next.clone();
    // Roles of the fields; hoisted locals get new locals.
    let mut roles: HashMap<u32, Role> = HashMap::new();
    for field in setup.fields {
        let role = if field.name == "<>1__state" {
            Role::State
        } else if field.name == "<>2__current" {
            Role::Current
        } else if field.name == "<>l__initialThreadId" {
            Role::InitialThread
        } else if field.name == "<>4__this" {
            if !setup.instance {
                return Err("state machine of a static method keeps this".into());
            }
            Role::This
        } else if let Some(&index) = setup.argument_fields.get(&field.rid) {
            Role::Argument(index)
        } else if field.name.starts_with("<>3__") {
            Role::Unused
        } else if field.name.starts_with('<') {
            // `<x>5__2`, `<>7__wrap1`, `<>s__3`: the method's own variables.
            let index = f.locals.len() as u16;
            f.locals.push(field.ty.clone());
            Role::Local(index)
        } else {
            // A field named as a parameter the method does not copy.
            let index = f.locals.len() as u16;
            f.locals.push(field.ty.clone());
            Role::Local(index)
        };
        roles.insert(field.rid, role);
    }
    let role_of = |token: Token| field_of(token).and_then(|rid| roles.get(&rid).copied());
    let state_machine = |f: &Function, value: ValueId| {
        matches!(f.value(value).def, ValueDef::Inst { block, index }
            if matches!(f.block(block).insts[index as usize].op, Op::LdArg(0)))
    };

    // The resume point of each state: where the dispatch leads.
    let mut states: Vec<i64> = vec![0];
    for block in &f.blocks {
        for (index, inst) in block.insts.iter().enumerate() {
            if let Op::StFld(token) = inst.op
                && role_of(token) == Some(Role::State)
                && let Some(k) = constant(&f, inst.args[1])
                && k >= 0
                && !states.contains(&k)
            {
                let _ = index;
                states.push(k);
            }
        }
    }
    let mut resume: HashMap<i64, BlockId> = HashMap::new();
    for &state in &states {
        let target = dispatch(&f, state, &|t| role_of(t) == Some(Role::State))
            .ok_or("dispatch on the state that could not be followed")?;
        resume.insert(state, target);
    }
    let entry_target = resume[&0];
    if entry_target == BlockId(0) {
        return Err("no dispatch before the body".into());
    }
    let distinct: HashSet<BlockId> = resume.values().copied().collect();
    if distinct.len() != resume.len() {
        return Err("two states resume at one place".into());
    }
    if resume.values().any(|b| !f.block(*b).params.is_empty()) {
        return Err("resume point with values on the stack".into());
    }

    // Yields and returns.
    for b in 0..f.blocks.len() {
        let Terminator::Return(Some(value)) = f.blocks[b].terminator else {
            continue;
        };
        match constant(&f, value) {
            Some(0) => f.blocks[b].terminator = Terminator::Return(None),
            Some(1) => {
                let block = &f.blocks[b];
                let current = block.insts.iter().rposition(
                    |i| matches!(i.op, Op::StFld(t) if role_of(t) == Some(Role::Current)),
                );
                let state = block
                    .insts
                    .iter()
                    .rposition(|i| matches!(i.op, Op::StFld(t) if role_of(t) == Some(Role::State)));
                let (Some(current), Some(state)) = (current, state) else {
                    return Err("return true without a yield".into());
                };
                let next = constant(&f, block.insts[state].args[1])
                    .ok_or("state set to a computed value")?;
                let target = *resume.get(&next).ok_or("yield to an unknown state")?;
                let yielded = block.insts[current].args[1];
                let inst = &mut f.blocks[b].insts[current];
                inst.op = Op::Yield;
                inst.args = vec![yielded];
                f.blocks[b].terminator = Terminator::Jump(Edge {
                    target,
                    args: Vec::new(),
                });
            }
            _ => return Err("MoveNext returns a computed value".into()),
        }
    }
    // The entry goes straight to the start of the body.
    f.blocks[0].terminator = Terminator::Jump(Edge {
        target: entry_target,
        args: Vec::new(),
    });

    // Field accesses on the state machine become variables.
    let mut removed: HashSet<ValueId> = HashSet::new();
    for b in 0..f.blocks.len() {
        let mut insts = std::mem::take(&mut f.blocks[b].insts);
        let mut kept = Vec::with_capacity(insts.len());
        for mut inst in insts.drain(..) {
            match inst.op {
                Op::LdArg(0) => {
                    if let Some(result) = inst.result {
                        removed.insert(result);
                    }
                    continue;
                }
                Op::LdFld(token) | Op::LdFldA(token) | Op::StFld(token)
                    if state_machine(move_next, inst.args[0]) =>
                {
                    let address = matches!(inst.op, Op::LdFldA(_));
                    let store = matches!(inst.op, Op::StFld(_));
                    let role =
                        role_of(token).ok_or("field of another type on the state machine")?;
                    let op = match (role, store, address) {
                        (Role::State | Role::InitialThread, true, _) => None,
                        (Role::State, false, false) => {
                            // Read only by the dispatch.
                            if let Some(result) = inst.result {
                                removed.insert(result);
                            }
                            None
                        }
                        (Role::This, false, false) => Some(Op::LdArg(0)),
                        (Role::Argument(i), false, false) => Some(Op::LdArg(i)),
                        (Role::Argument(i), false, true) => Some(Op::LdArgA(i)),
                        (Role::Argument(i), true, _) => Some(Op::StArg(i)),
                        (Role::Local(i), false, false) => Some(Op::LdLoc(i)),
                        (Role::Local(i), false, true) => Some(Op::LdLocA(i)),
                        (Role::Local(i), true, _) => Some(Op::StLoc(i)),
                        (role, _, _) => {
                            return Err(format!("state machine field used as {role:?}"));
                        }
                    };
                    let Some(op) = op else { continue };
                    inst.op = op;
                    inst.args.remove(0);
                }
                Op::StLoc(_) if inst.args.iter().any(|a| removed.contains(a)) => {
                    // The dispatch's copy of the state.
                    continue;
                }
                _ => {}
            }
            kept.push(inst);
        }
        f.blocks[b].insts = kept;
    }
    // The state machine itself must not be used otherwise.
    for block in &f.blocks {
        for inst in &block.insts {
            if inst.args.iter().any(|a| removed.contains(a)) {
                return Err("state machine used as a value".into());
            }
        }
        if block
            .terminator
            .operands()
            .iter()
            .chain(block.terminator.edges().iter().flat_map(|e| e.args.iter()))
            .any(|a| removed.contains(a))
        {
            return Err("state machine used as a value".into());
        }
    }
    redefine(&mut f);
    forward_this(&mut f);
    prune(&mut f);
    redefine(&mut f);
    // Locals of the dispatch no reachable block may read.
    let reachable = reachable(&f);
    let stored: HashSet<u16> = f
        .blocks
        .iter()
        .flat_map(|b| &b.insts)
        .filter_map(|i| match i.op {
            Op::StLoc(n) | Op::LdLocA(n) => Some(n),
            _ => None,
        })
        .collect();
    for (index, block) in f.blocks.iter().enumerate() {
        if !reachable[index] {
            continue;
        }
        for inst in &block.insts {
            if let Op::LdLoc(n) = inst.op
                && (n as usize) < move_next.locals.len()
                && !stored.contains(&n)
            {
                return Err("dispatch local read in the body".into());
            }
        }
    }
    // Unreachable dispatch blocks may still mention removed values: empty
    // them, keeping their stack parameters passed on.
    for (index, block) in f.blocks.iter_mut().enumerate() {
        if !reachable[index] && index != 0 {
            block.insts.clear();
            block.terminator = Terminator::Return(None);
        }
    }
    redefine(&mut f);
    f.args = setup.args.clone();
    f.ret = None;
    Ok(f)
}

/// The values that are the state machine (`ldarg.0` of MoveNext), with
/// the block parameters that only ever carry it, which go: a receiver the
/// compiler pushed before a branch and stored through after it.
pub(crate) fn state_machine_values(f: &mut Function) -> HashSet<ValueId> {
    let mut machine: HashSet<ValueId> = HashSet::new();
    for block in &f.blocks {
        for inst in &block.insts {
            if matches!(inst.op, Op::LdArg(0))
                && let Some(result) = inst.result
            {
                machine.insert(result);
            }
        }
    }
    // Parameters every incoming edge gives the state machine.
    let mut params: HashSet<(usize, usize)> = HashSet::new();
    loop {
        let mut changed = false;
        for (b, block) in f.blocks.iter().enumerate() {
            for (i, param) in block.params.iter().enumerate() {
                if params.contains(&(b, i)) {
                    continue;
                }
                let mut incoming = f
                    .blocks
                    .iter()
                    .flat_map(|p| p.terminator.edges())
                    .filter(|e| e.target.0 as usize == b)
                    .map(|e| e.args[i])
                    .peekable();
                if incoming.peek().is_none() {
                    continue;
                }
                if incoming.all(|a| machine.contains(&a)) {
                    machine.insert(*param);
                    params.insert((b, i));
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    if params.is_empty() {
        return machine;
    }
    // Drop them from the blocks and from the edges into them.
    let mut by_block: HashMap<usize, Vec<usize>> = HashMap::new();
    for (b, i) in params {
        by_block.entry(b).or_default().push(i);
    }
    for indexes in by_block.values_mut() {
        indexes.sort_unstable_by(|a, b| b.cmp(a));
    }
    for block in &mut f.blocks {
        let edges: Vec<&mut Edge> = match &mut block.terminator {
            Terminator::Jump(edge) => vec![edge],
            Terminator::Branch {
                taken, fallthrough, ..
            } => vec![taken, fallthrough],
            Terminator::Switch {
                targets, default, ..
            } => targets.iter_mut().chain(std::iter::once(default)).collect(),
            _ => Vec::new(),
        };
        for edge in edges {
            if let Some(indexes) = by_block.get(&(edge.target.0 as usize)) {
                for &i in indexes {
                    edge.args.remove(i);
                }
            }
        }
    }
    for (b, indexes) in &by_block {
        for &i in indexes {
            f.blocks[*b].params.remove(i);
        }
    }
    machine
}

/// Points each value at the instruction that now defines it.
pub(crate) fn redefine(f: &mut Function) {
    for (b, block) in f.blocks.iter().enumerate() {
        for (i, param) in block.params.iter().enumerate() {
            f.values[param.0 as usize].def = ValueDef::Param {
                block: BlockId(b as u32),
                index: i as u32,
            };
        }
        for (i, inst) in block.insts.iter().enumerate() {
            if let Some(result) = inst.result {
                f.values[result.0 as usize].def = ValueDef::Inst {
                    block: BlockId(b as u32),
                    index: i as u32,
                };
            }
        }
    }
}

/// A local set once to `this` (the compiler's copy of `<>4__this`) reads
/// as `this`.
pub(crate) fn forward_this(f: &mut Function) {
    let is_this = |f: &Function, value: ValueId| {
        matches!(f.value(value).def, ValueDef::Inst { block, index }
            if matches!(f.block(block).insts[index as usize].op, Op::LdArg(0)))
    };
    let mut stores: HashMap<u16, usize> = HashMap::new();
    let mut from_this: HashSet<u16> = HashSet::new();
    let mut addressed: HashSet<u16> = HashSet::new();
    for block in &f.blocks {
        for inst in &block.insts {
            match inst.op {
                Op::StLoc(n) => {
                    *stores.entry(n).or_default() += 1;
                    if is_this(f, inst.args[0]) {
                        from_this.insert(n);
                    }
                }
                Op::LdLocA(n) => {
                    addressed.insert(n);
                }
                _ => {}
            }
        }
    }
    let copies: HashSet<u16> = from_this
        .into_iter()
        .filter(|n| stores.get(n) == Some(&1) && !addressed.contains(n))
        .collect();
    if copies.is_empty() {
        return;
    }
    for block in &mut f.blocks {
        block
            .insts
            .retain(|inst| !matches!(inst.op, Op::StLoc(n) if copies.contains(&n)));
        for inst in &mut block.insts {
            if let Op::LdLoc(n) = inst.op
                && copies.contains(&n)
            {
                inst.op = Op::LdArg(0);
            }
        }
    }
}

/// Removes loads and constants nothing uses (what fed the dispatch).
pub(crate) fn prune(f: &mut Function) {
    loop {
        let mut used: HashSet<ValueId> = HashSet::new();
        for block in &f.blocks {
            for inst in &block.insts {
                used.extend(inst.args.iter().copied());
            }
            used.extend(block.terminator.operands());
            for edge in block.terminator.edges() {
                used.extend(edge.args.iter().copied());
            }
        }
        let mut changed = false;
        for block in &mut f.blocks {
            let before = block.insts.len();
            block.insts.retain(|inst| {
                let pure = matches!(
                    inst.op,
                    Op::Const(_) | Op::LdLoc(_) | Op::LdArg(_) | Op::LdLocA(_) | Op::LdArgA(_)
                );
                !(pure && inst.result.is_some_and(|r| !used.contains(&r)))
            });
            changed |= block.insts.len() != before;
        }
        if !changed {
            break;
        }
    }
}

/// The integer a value always is, when it is a constant.
pub(crate) fn constant(f: &Function, value: ValueId) -> Option<i64> {
    match f.value(value).def {
        ValueDef::Inst { block, index } => match &f.block(block).insts[index as usize].op {
            Op::Const(Constant::I4(v)) => Some(*v as i64),
            _ => None,
        },
        ValueDef::Param { .. } => None,
    }
}

/// Where the dispatch at the start of `MoveNext` leads for `state`: the
/// first block that sets the state, or a return.
pub(crate) fn dispatch(
    f: &Function,
    state: i64,
    is_state: &dyn Fn(Token) -> bool,
) -> Option<BlockId> {
    let mut block = BlockId(0);
    let mut values: HashMap<ValueId, i64> = HashMap::new();
    let mut locals: HashMap<u16, i64> = HashMap::new();
    for _ in 0..64 {
        let b = f.block(block);
        // The dispatch only reads fields and locals and compares; the
        // first block doing anything else (or setting the state) is where
        // the state resumes.
        let only_reads = b.insts.iter().all(|i| {
            matches!(
                i.op,
                Op::LdArg(_)
                    | Op::LdFld(_)
                    | Op::LdLoc(_)
                    | Op::StLoc(_)
                    | Op::Const(_)
                    | Op::Binary(_)
            )
        });
        if block != BlockId(0) && !only_reads
            || b.insts
                .iter()
                .any(|i| matches!(i.op, Op::StFld(t) if is_state(t)))
        {
            return Some(block);
        }
        for inst in &b.insts {
            let known = |v: &ValueId| values.get(v).copied();
            let result = match &inst.op {
                Op::LdFld(t) if is_state(*t) => Some(state),
                Op::Const(Constant::I4(c)) => Some(*c as i64),
                Op::LdLoc(n) => locals.get(n).copied(),
                Op::Binary(BinaryOp::Sub) => Some(known(&inst.args[0])? - known(&inst.args[1])?),
                Op::Binary(BinaryOp::Add) => Some(known(&inst.args[0])? + known(&inst.args[1])?),
                Op::StLoc(n) => {
                    match known(&inst.args[0]) {
                        Some(v) => locals.insert(*n, v),
                        None => locals.remove(n),
                    };
                    None
                }
                _ => None,
            };
            if let (Some(r), Some(v)) = (inst.result, result) {
                values.insert(r, v);
            }
        }
        let known = |v: &ValueId| values.get(v).copied();
        block = match &b.terminator {
            Terminator::Jump(edge) => edge.target,
            Terminator::Switch {
                value,
                targets,
                default,
            } => {
                let v = known(value)?;
                if v >= 0 && (v as usize) < targets.len() {
                    targets[v as usize].target
                } else {
                    default.target
                }
            }
            Terminator::Branch {
                condition,
                operands,
                taken,
                fallthrough,
            } => {
                let a = known(&operands[0])?;
                let b2 = operands.get(1).map(known).unwrap_or(Some(0))?;
                let yes = match condition {
                    Condition::True => a != 0,
                    Condition::False => a == 0,
                    Condition::Eq => a == b2,
                    Condition::NeUn => a != b2,
                    Condition::Ge => a >= b2,
                    Condition::Gt => a > b2,
                    Condition::Le => a <= b2,
                    Condition::Lt => a < b2,
                    Condition::GeUn => (a as u32) >= (b2 as u32),
                    Condition::GtUn => (a as u32) > (b2 as u32),
                    Condition::LeUn => (a as u32) <= (b2 as u32),
                    Condition::LtUn => (a as u32) < (b2 as u32),
                };
                if yes {
                    taken.target
                } else {
                    fallthrough.target
                }
            }
            Terminator::Return(_) => return Some(block),
            _ => return None,
        };
    }
    None
}

/// Blocks the entry reaches, or a handler of the regions left: handlers
/// are entered by exceptions and leaving, not by edges.
pub(crate) fn reachable(f: &Function) -> Vec<bool> {
    let mut reached = vec![false; f.blocks.len()];
    let mut work = vec![0usize];
    for region in &f.regions {
        if !matches!(region.kind, RegionKind::Try | RegionKind::Pinned)
            && let Some(first) = f.blocks.iter().position(|b| b.il_start == region.start)
        {
            work.push(first);
        }
    }
    while let Some(index) = work.pop() {
        if reached[index] {
            continue;
        }
        reached[index] = true;
        for successor in f.blocks[index].terminator.successors() {
            work.push(successor.0 as usize);
        }
    }
    reached
}

/// The type `IEnumerable<T>` or `IEnumerator<T>` yields, or `object` for
/// the non-generic ones.
pub fn element_type(ret: &TypeSig, names: &dyn Fn(&TypeSig) -> Option<String>) -> Option<TypeSig> {
    match ret {
        TypeSig::GenericInst(generic, args) if args.len() == 1 => {
            let name = names(generic)?;
            (name == "System.Collections.Generic.IEnumerable`1"
                || name == "System.Collections.Generic.IEnumerator`1")
                .then(|| args[0].clone())
        }
        other => {
            let name = names(other)?;
            (name == "System.Collections.IEnumerable" || name == "System.Collections.IEnumerator")
                .then_some(TypeSig::Primitive(fathom_cil::sig::Primitive::Object))
        }
    }
}
