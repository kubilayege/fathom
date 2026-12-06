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
//! `yield` followed by a jump to where the state machine resumes.
//!
//! A try/finally around yields is not an IL try region: the compiler moves
//! the finally block into a method (`<>m__Finally1`), marks the code inside
//! the try by a negative state (-3 for the first, -4 for the second, ...),
//! calls the method where the try is left, and wraps `MoveNext` in a
//! try/fault that runs `Dispose` (which calls the finally methods of the
//! state it is in) on an exception. The pass rebuilds those try/finally
//! statements from the states, with the finally methods' bodies as their
//! handlers.

use fathom_cil::Token;
use fathom_cil::det::{HashMap, HashSet};
use fathom_cil::ir::*;
use fathom_cil::sig::TypeSig;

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
    /// The name of a method token, to tell calls of the finally methods.
    pub method_name: &'a dyn Fn(Token) -> Option<String>,
    /// The state machine's `<>m__FinallyN` methods, by N.
    pub finally_methods: Vec<(u32, Function)>,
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
    let mut f = move_next.clone();
    strip_fault(&mut f);
    return_flags(&mut f);
    // Roles of the fields; hoisted locals get new locals.
    let mut roles: HashMap<u32, Role> = HashMap::default();
    let mut hoisted: HashSet<u16> = HashSet::default();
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
        } else {
            // `<x>5__2`, `<>7__wrap1`, `<>s__3`: the method's own variables
            // (or a field named as a parameter the method does not copy).
            let index = f.locals.len() as u16;
            f.locals.push(field.ty.clone());
            hoisted.insert(index);
            Role::Local(index)
        };
        roles.insert(field.rid, role);
    }
    // Each `<>3__x` keeps argument x for GetEnumerator: x must be known to
    // be that argument, or the body would read an unset variable.
    for field in setup.fields {
        if let Some(name) = field.name.strip_prefix("<>3__")
            && let Some(target) = setup.fields.iter().find(|f| f.name == name)
            && !matches!(roles.get(&target.rid), Some(Role::Argument(_) | Role::This))
        {
            return Err(format!("argument {name} not found"));
        }
    }
    let role_of = |token: Token| field_of(token).and_then(|rid| roles.get(&rid).copied());
    return_state_tests(&mut f, &|t| role_of(t) == Some(Role::State));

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
    let mut resume: HashMap<i64, BlockId> = HashMap::default();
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
    redefine(&mut f);
    let finally_number = |token: Token| {
        (setup.method_name)(token)?
            .strip_prefix("<>m__Finally")?
            .parse::<u32>()
            .ok()
    };
    rebuild_finally(
        &mut f,
        &|t| role_of(t) == Some(Role::State),
        &finally_number,
        &setup.finally_methods,
    )?;
    // What the dispatch and the try/fault ran no longer runs.
    let live = reachable(&f);
    for (index, block) in f.blocks.iter_mut().enumerate() {
        if !live[index] && index != 0 {
            block.insts.clear();
            block.terminator = Terminator::Return(None);
        }
    }
    redefine(&mut f);

    // Field accesses on the state machine become variables.
    let machine = state_machine_values(&mut f);
    redefine(&mut f);
    let state_machine = |value: ValueId| machine.contains(&value);
    let mut removed: HashSet<ValueId> = HashSet::default();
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
                    if state_machine(inst.args[0]) =>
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
                        // A struct's copy of itself: its `this` is an address.
                        (Role::This, false, true)
                            if setup
                                .args
                                .first()
                                .is_some_and(|a| a.kind == StackKind::ByRef) =>
                        {
                            Some(Op::LdArg(0))
                        }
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
    remove_dead_clears(&mut f, &hoisted);
    remove_unread(&mut f);
    f.args = setup.args.clone();
    f.ret = None;
    Ok(f)
}

/// Removes the try/fault around `MoveNext` that disposes the iterator when
/// the body throws; the rebuilt finally blocks do that now.
fn strip_fault(f: &mut Function) {
    let Some(fault) = f
        .regions
        .iter()
        .position(|r| r.kind == RegionKind::Fault && r.parent.is_none() && r.clauses.len() == 1)
    else {
        return;
    };
    let Some(protected) = f.regions.iter().position(|r| {
        r.kind == RegionKind::Try && r.parent.is_none() && r.clauses == f.regions[fault].clauses
    }) else {
        return;
    };
    let removed = [protected, fault];
    for block in &mut f.blocks {
        if let Terminator::Leave(target) = block.terminator
            && leaves_only(&f.regions, block.region, &removed)
        {
            block.terminator = Terminator::Jump(Edge {
                target,
                args: Vec::new(),
            });
        }
    }
    remove_regions(f, &removed);
}

/// `MoveNext` that returns from inside a try region sets a local and
/// leaves to a `return flag`: each block leaving there with the flag known
/// returns that value itself.
fn return_flags(f: &mut Function) {
    let follow = |f: &Function, mut b: BlockId| -> BlockId {
        for _ in 0..16 {
            let block = f.block(b);
            if !block.insts.is_empty() || !block.params.is_empty() {
                break;
            }
            match &block.terminator {
                Terminator::Jump(e) if e.args.is_empty() => b = e.target,
                Terminator::Leave(t) => b = *t,
                _ => break,
            }
        }
        b
    };
    let exit = |f: &Function, b: usize| -> Option<u16> {
        let target = match &f.blocks[b].terminator {
            Terminator::Jump(e) if e.args.is_empty() => e.target,
            Terminator::Leave(t) => *t,
            _ => return None,
        };
        let ret = f.block(follow(f, target));
        let [load] = ret.insts.as_slice() else {
            return None;
        };
        let Op::LdLoc(flag) = load.op else {
            return None;
        };
        (ret.params.is_empty() && ret.terminator == Terminator::Return(load.result)).then_some(flag)
    };
    let flags: HashSet<u16> = (0..f.blocks.len()).filter_map(|b| exit(f, b)).collect();
    for flag in flags {
        // Read only by the return.
        let reads = f
            .blocks
            .iter()
            .flat_map(|b| &b.insts)
            .filter(|i| matches!(i.op, Op::LdLoc(n) | Op::LdLocA(n) if n == flag))
            .count();
        if reads != 1 {
            continue;
        }
        // The flag's constant value at the end of each block.
        let count = f.blocks.len();
        let mut at_start: Vec<Option<Option<i64>>> = vec![None; count];
        let mut work = vec![0usize];
        at_start[0] = Some(None);
        for region in &f.regions {
            if region.kind != RegionKind::Try
                && let Some(b) = f.blocks.iter().position(|b| b.il_start == region.start)
            {
                at_start[b] = Some(None);
                work.push(b);
            }
        }
        let mut at_end: Vec<Option<i64>> = vec![None; count];
        while let Some(b) = work.pop() {
            let mut value = at_start[b].flatten();
            for inst in &f.blocks[b].insts {
                if let Op::StLoc(n) = inst.op
                    && n == flag
                {
                    value = constant(f, inst.args[0]);
                }
            }
            at_end[b] = value;
            for s in f.blocks[b].terminator.successors() {
                let s = s.0 as usize;
                let merged = match at_start[s] {
                    None => Some(value),
                    Some(known) if known == value => continue,
                    Some(_) => Some(None),
                };
                if at_start[s] != merged {
                    at_start[s] = merged;
                    work.push(s);
                }
            }
        }
        let leaving: Vec<usize> = (0..count)
            .filter(|&b| at_start[b].is_some() && exit(f, b) == Some(flag))
            .collect();
        if leaving.iter().any(|&b| at_end[b].is_none()) {
            continue;
        }
        for b in leaving {
            let value = ValueId(f.values.len() as u32);
            f.values.push(Value {
                ty: Ty::exact(
                    StackKind::I4,
                    TypeSig::Primitive(fathom_cil::sig::Primitive::I4),
                ),
                def: ValueDef::Inst {
                    block: BlockId(b as u32),
                    index: f.blocks[b].insts.len() as u32,
                },
            });
            let il_offset = f.blocks[b].il_end;
            f.blocks[b].insts.push(Inst {
                il_offset,
                op: Op::Const(Constant::I4(at_end[b].expect("known") as i32)),
                args: Vec::new(),
                result: Some(value),
                prefixes: Default::default(),
            });
            f.blocks[b].terminator = Terminator::Return(Some(value));
        }
        for block in &mut f.blocks {
            block
                .insts
                .retain(|i| !matches!(i.op, Op::StLoc(n) if n == flag));
            // The return of the flag, now reached by nothing.
            if block.insts.len() == 1 && matches!(block.insts[0].op, Op::LdLoc(n) if n == flag) {
                block.insts.clear();
                block.terminator = Terminator::Return(None);
            }
        }
    }
    redefine(f);
}

/// Lifted code returns `num == c` for the state `num` MoveNext started in
/// (true for the yields, which only the first state's path makes, false
/// for the ends): each block jumping to that return returns the
/// comparison's value instead where the dispatch's tests of `num` on the
/// way decide it.
fn return_state_tests(f: &mut Function, is_state: &dyn Fn(Token) -> bool) {
    fn def(f: &Function, v: ValueId) -> Option<&Inst> {
        match f.value(v).def {
            ValueDef::Inst { block, index } => Some(&f.block(block).insts[index as usize]),
            ValueDef::Param { .. } => None,
        }
    }
    // The state local: set once, from the state field.
    let stores: Vec<(u16, bool)> = f
        .blocks
        .iter()
        .flat_map(|b| &b.insts)
        .filter_map(|i| match i.op {
            Op::StLoc(n) => Some((
                n,
                def(f, i.args[0]).is_some_and(|d| matches!(d.op, Op::LdFld(t) if is_state(t))),
            )),
            _ => None,
        })
        .collect();
    let set_from_state: Vec<u16> = stores.iter().filter(|s| s.1).map(|s| s.0).collect();
    let [num] = set_from_state.as_slice() else {
        return;
    };
    let num = *num;
    if stores.iter().filter(|s| s.0 == num).count() != 1
        || f.blocks
            .iter()
            .flat_map(|b| &b.insts)
            .any(|i| matches!(i.op, Op::LdLocA(n) if n == num))
    {
        return;
    }
    // `num == k`: k.
    let tests = |f: &Function, v: ValueId| -> Option<i64> {
        let compare = def(f, v)?;
        if compare.op != Op::Compare(CompareOp::Eq) {
            return None;
        }
        let load = def(f, compare.args[0])?;
        (load.op == Op::LdLoc(num)).then_some(())?;
        constant(f, compare.args[1])
    };
    for r in 0..f.blocks.len() {
        let Terminator::Return(Some(value)) = f.blocks[r].terminator else {
            continue;
        };
        let Some(c) = tests(f, value) else { continue };
        let block = &f.blocks[r];
        if block.insts.len() != 3 || !block.params.is_empty() {
            continue;
        }
        // A block only setting the state (or locals) on the way to the
        // return goes into the blocks jumping to it (where what the state
        // is set to may be known).
        for t in 0..f.blocks.len() {
            let simple = t != r
                && t != 0
                && f.blocks[t].params.is_empty()
                && matches!(&f.blocks[t].terminator, Terminator::Jump(e) if e.target.0 as usize == r && e.args.is_empty())
                && f.blocks[t].insts.iter().all(|i| match i.op {
                    Op::LdArg(0) | Op::LdLoc(_) | Op::Const(_) => true,
                    Op::StFld(token) => is_state(token),
                    _ => false,
                })
                && f.regions.iter().all(|g| g.start != f.blocks[t].il_start);
            if !simple {
                continue;
            }
            let preds: Vec<usize> = (0..f.blocks.len())
                .filter(|&p| {
                    f.blocks[p]
                        .terminator
                        .successors()
                        .contains(&BlockId(t as u32))
                })
                .collect();
            if preds.len() < 2
                || preds.iter().any(|&p| {
                    !matches!(&f.blocks[p].terminator, Terminator::Jump(e) if e.args.is_empty())
                        || f.blocks[p].region != f.blocks[t].region
                })
            {
                continue;
            }
            for p in preds {
                inline_tail(f, p, t);
            }
            // Reached by nothing now.
            f.blocks[t].insts.clear();
            f.blocks[t].terminator = Terminator::Return(None);
        }
        // Whether `num == c` at the end of each block: Some(known).
        let count = f.blocks.len();
        let mut at_start: Vec<Option<Option<bool>>> = vec![None; count];
        let mut at_end: Vec<Option<bool>> = vec![None; count];
        at_start[0] = Some(None);
        let mut work = vec![0usize];
        for region in &f.regions {
            if region.kind != RegionKind::Try
                && let Some(b) = f.blocks.iter().position(|b| b.il_start == region.start)
            {
                at_start[b] = Some(None);
                work.push(b);
            }
        }
        // The successors of `b` with whether `num == c` on the way, given
        // whether it holds at the end of `b`.
        let edges = |f: &Function, b: usize, known: Option<bool>| -> Vec<(usize, Option<bool>)> {
            if let Terminator::Branch {
                condition: condition @ (Condition::True | Condition::False),
                operands,
                taken,
                fallthrough,
            } = &f.blocks[b].terminator
                && let [tested] = operands.as_slice()
                && let Some(k) = tests(f, *tested)
            {
                // Where `num == k` holds, and where it does not (taken
                // first, as successors() lists them).
                let equal = Some(k == c);
                let unequal = if k == c { Some(false) } else { known };
                let (on_taken, on_fallthrough) = match condition {
                    Condition::True => (equal, unequal),
                    _ => (unequal, equal),
                };
                return vec![
                    (taken.target.0 as usize, on_taken),
                    (fallthrough.target.0 as usize, on_fallthrough),
                ];
            }
            f.blocks[b]
                .terminator
                .successors()
                .iter()
                .map(|s| (s.0 as usize, known))
                .collect()
        };
        while let Some(b) = work.pop() {
            let known = at_start[b].flatten();
            at_end[b] = known;
            for (s, value) in edges(f, b, known) {
                let merged = match at_start[s] {
                    None => Some(value),
                    Some(old) if old == value => continue,
                    Some(_) => Some(None),
                };
                if at_start[s] != merged {
                    at_start[s] = merged;
                    work.push(s);
                }
            }
        }
        // Each way into the return returns the value known there.
        let mut returns: [Option<BlockId>; 2] = [None, None];
        for p in 0..count {
            if at_start[p].is_none() {
                continue;
            }
            let into: Vec<(usize, bool)> = edges(f, p, at_end[p])
                .into_iter()
                .enumerate()
                .filter_map(|(i, (s, v))| (s == r).then_some((i, v?)))
                .collect();
            for (i, known) in into {
                let value = ValueId(f.values.len() as u32);
                f.values.push(Value {
                    ty: Ty::exact(
                        StackKind::I4,
                        TypeSig::Primitive(fathom_cil::sig::Primitive::I4),
                    ),
                    def: ValueDef::Inst {
                        block: BlockId(p as u32),
                        index: f.blocks[p].insts.len() as u32,
                    },
                });
                let constant = Inst {
                    il_offset: f.blocks[r].il_start,
                    op: Op::Const(Constant::I4(known as i32)),
                    args: Vec::new(),
                    result: Some(value),
                    prefixes: Default::default(),
                };
                match &mut f.blocks[p].terminator {
                    Terminator::Jump(edge) if edge.args.is_empty() => {
                        f.blocks[p].insts.push(constant);
                        f.blocks[p].terminator = Terminator::Return(Some(value));
                    }
                    Terminator::Branch {
                        taken, fallthrough, ..
                    } if taken.args.is_empty() && fallthrough.args.is_empty() => {
                        // A block returning the value (one per value).
                        let id = match returns[known as usize] {
                            Some(id) => {
                                f.values.pop();
                                id
                            }
                            None => {
                                let id = BlockId(f.blocks.len() as u32);
                                f.values[value.0 as usize].def = ValueDef::Inst {
                                    block: id,
                                    index: 0,
                                };
                                f.blocks.push(Block {
                                    il_start: f.blocks[r].il_start,
                                    il_end: f.blocks[r].il_start,
                                    region: f.blocks[r].region,
                                    params: Vec::new(),
                                    insts: vec![constant],
                                    terminator: Terminator::Return(Some(value)),
                                });
                                returns[known as usize] = Some(id);
                                id
                            }
                        };
                        let Terminator::Branch {
                            taken, fallthrough, ..
                        } = &mut f.blocks[p].terminator
                        else {
                            unreachable!()
                        };
                        if i == 0 && taken.target.0 as usize == r {
                            taken.target = id;
                        } else {
                            fallthrough.target = id;
                        }
                    }
                    _ => {
                        f.values.pop();
                    }
                }
            }
        }
        // The return, now reached by nothing.
        if f.blocks
            .iter()
            .all(|b| !b.terminator.successors().contains(&BlockId(r as u32)))
        {
            f.blocks[r].insts.clear();
            f.blocks[r].terminator = Terminator::Return(None);
        }
    }
    redefine(f);
}

/// Copies block `t`'s instructions into `p`, which jumps to it, and makes
/// `p` go where `t` goes. A local `t` reads that `p` sets to a constant
/// reads as that constant.
fn inline_tail(f: &mut Function, p: usize, t: usize) {
    let mut renamed: HashMap<ValueId, ValueId> = HashMap::default();
    let copied = f.blocks[t].insts.clone();
    for inst in copied {
        let mut inst = inst;
        if let Op::LdLoc(n) = inst.op
            && let Some(set) = f.blocks[p]
                .insts
                .iter()
                .rev()
                .find(|i| matches!(i.op, Op::StLoc(m) | Op::LdLocA(m) if m == n))
            && matches!(set.op, Op::StLoc(_))
            && let Some(k) = constant(f, set.args[0])
        {
            inst.op = Op::Const(Constant::I4(k as i32));
        }
        inst.args = inst
            .args
            .iter()
            .map(|a| *renamed.get(a).unwrap_or(a))
            .collect();
        if let Some(result) = inst.result {
            let value = ValueId(f.values.len() as u32);
            let ty = f.value(result).ty.clone();
            f.values.push(Value {
                ty,
                def: ValueDef::Inst {
                    block: BlockId(p as u32),
                    index: f.blocks[p].insts.len() as u32,
                },
            });
            renamed.insert(result, value);
            inst.result = Some(value);
        }
        f.blocks[p].insts.push(inst);
    }
    f.blocks[p].terminator = f.blocks[t].terminator.clone();
}

/// The try/finally statements around yields, rebuilt from the states that
/// mark them (see the module comment). `finally_number` tells a call of
/// `<>m__FinallyN` and its N; `bodies` are those methods.
fn rebuild_finally(
    f: &mut Function,
    is_state: &dyn Fn(Token) -> bool,
    finally_number: &dyn Fn(Token) -> Option<u32>,
    bodies: &[(u32, Function)],
) -> Result<(), String> {
    let calls = |f: &Function| {
        f.blocks
            .iter()
            .flat_map(|b| &b.insts)
            .any(|i| matches!(i.op, Op::Call { method, .. } if finally_number(method).is_some()))
    };
    if bodies.is_empty() {
        return if calls(f) {
            Err("finally method that could not be read".into())
        } else {
            Ok(())
        };
    }
    // The state inside each try, and the state its finally method goes
    // back to: -1 outside any try, or the enclosing try's state.
    let state_of = |n: u32| -(n as i64) - 2;
    let mut parent: HashMap<u32, i64> = HashMap::default();
    let mut try_of: HashMap<i64, u32> = HashMap::default();
    for (n, body) in bodies {
        if !body.regions.is_empty() {
            return Err("finally method with try blocks".into());
        }
        let back = body
            .blocks
            .iter()
            .flat_map(|b| &b.insts)
            .find_map(|i| match i.op {
                Op::StFld(t) if is_state(t) => constant(body, i.args[1]),
                _ => None,
            })
            .ok_or("finally method that does not set the state")?;
        parent.insert(*n, back);
        try_of.insert(state_of(*n), *n);
    }
    for back in parent.values() {
        if *back != -1 && !try_of.contains_key(back) {
            return Err("finally method going back to an unknown state".into());
        }
    }
    let is_call = |inst: &Inst| match inst.op {
        Op::Call { method, .. } => finally_number(method),
        _ => None,
    };

    // The state each block runs in, from the entry and the stores.
    let count = f.blocks.len();
    let block_at = |f: &Function, offset: u32| f.blocks.iter().position(|b| b.il_start == offset);
    let mut handlers: HashMap<usize, Vec<usize>> = HashMap::default();
    for region in &f.regions {
        if region.kind != RegionKind::Try {
            continue;
        }
        let Some(entry) = block_at(f, region.start) else {
            continue;
        };
        for handler in &f.regions {
            if handler.kind != RegionKind::Try
                && handler.parent == region.parent
                && !handler.clauses.is_empty()
                && handler.clauses.iter().all(|c| region.clauses.contains(c))
                && let Some(first) = block_at(f, handler.start)
            {
                handlers.entry(entry).or_default().push(first);
            }
        }
    }
    let step = |f: &Function, state: i64, inst: &Inst| -> Result<i64, String> {
        match inst.op {
            Op::StFld(t) if is_state(t) => {
                let k = constant(f, inst.args[1]).ok_or("state set to a computed value")?;
                if k >= 0 {
                    // Suspending; the state resumes where the yield jumps.
                    Ok(state)
                } else if k == -1 || try_of.contains_key(&k) {
                    Ok(k)
                } else {
                    Err(format!("unknown state {k}"))
                }
            }
            _ => match is_call(inst) {
                Some(n) => {
                    if state != state_of(n) {
                        return Err("finally method run outside its try".into());
                    }
                    Ok(parent[&n])
                }
                None => Ok(state),
            },
        }
    };
    let states = |f: &Function| -> Result<Vec<Option<i64>>, String> {
        let mut state_in: Vec<Option<i64>> = vec![None; count];
        state_in[0] = Some(-1);
        let mut work = vec![0usize];
        while let Some(b) = work.pop() {
            let entry_state = state_in[b].expect("queued with a state");
            let mut state = entry_state;
            for inst in &f.blocks[b].insts {
                state = step(f, state, inst)?;
            }
            let mut next: Vec<(usize, i64)> = f.blocks[b]
                .terminator
                .successors()
                .into_iter()
                .map(|s| (s.0 as usize, state))
                .collect();
            for &h in handlers.get(&b).into_iter().flatten() {
                next.push((h, entry_state));
            }
            for (s, k) in next {
                match state_in[s] {
                    Some(known) if known != k => {
                        return Err("block reached in two states".into());
                    }
                    Some(_) => {}
                    None => {
                        state_in[s] = Some(k);
                        work.push(s);
                    }
                }
            }
        }
        Ok(state_in)
    };
    // Checks each finally call runs where its try ends.
    states(f)?;

    // `yield break` inside tries runs their finally methods, innermost
    // first, and returns: a return from inside them does that. A block
    // that only runs finally methods and returns, or goes on to one that
    // does, is such an exit.
    let mut exits: Vec<Option<Vec<u32>>> = vec![None; count];
    for _ in 0..count {
        let mut changed = false;
        for b in 0..count {
            if exits[b].is_some() {
                continue;
            }
            let block = &f.blocks[b];
            if !block
                .insts
                .iter()
                .all(|i| matches!(i.op, Op::LdArg(0) | Op::Const(_)) || is_call(i).is_some())
            {
                continue;
            }
            let mut numbers: Vec<u32> = block.insts.iter().filter_map(is_call).collect();
            match &block.terminator {
                Terminator::Return(None) => {}
                Terminator::Jump(e) if e.args.is_empty() && block.params.is_empty() => {
                    match &exits[e.target.0 as usize] {
                        Some(rest) => numbers.extend(rest),
                        None => continue,
                    }
                }
                _ => continue,
            }
            exits[b] = Some(numbers);
            changed = true;
        }
        if !changed {
            break;
        }
    }
    let leaves_all = |numbers: &[u32]| numbers.last().and_then(|n| parent.get(n)) == Some(&-1);
    for b in 0..count {
        let block = &f.blocks[b];
        let suffix_from = block
            .insts
            .iter()
            .rposition(|i| !matches!(i.op, Op::LdArg(0) | Op::Const(_)) && is_call(i).is_none())
            .map_or(0, |i| i + 1);
        let mut numbers: Vec<u32> = block.insts[suffix_from..]
            .iter()
            .filter_map(is_call)
            .collect();
        match &block.terminator {
            Terminator::Return(None) => {}
            Terminator::Jump(e) if e.args.is_empty() => match &exits[e.target.0 as usize] {
                Some(rest) => numbers.extend(rest),
                None => continue,
            },
            _ => continue,
        }
        if numbers.is_empty() || !leaves_all(&numbers) {
            continue;
        }
        let block = &mut f.blocks[b];
        block.insts.truncate(suffix_from);
        block.terminator = Terminator::Return(None);
    }
    let state_in = states(f)?;

    // Split blocks where the state changes, dropping the finally calls:
    // leaving a try is now leaving its block.
    let mut state_of_block = state_in.clone();
    for (b, &start) in state_in.iter().enumerate() {
        let Some(mut state) = start else {
            continue;
        };
        let mut after = Vec::with_capacity(f.blocks[b].insts.len());
        for inst in &f.blocks[b].insts {
            after.push(step(f, *after.last().unwrap_or(&state), inst)?);
        }
        let insts = std::mem::take(&mut f.blocks[b].insts);
        // (state, instructions, IL offset the part starts at)
        let mut parts: Vec<(i64, Vec<Inst>, u32)> = vec![(state, Vec::new(), f.blocks[b].il_start)];
        for (inst, next) in insts.into_iter().zip(after) {
            let offset = inst.il_offset;
            if is_call(&inst).is_none() {
                parts.last_mut().expect("a part").1.push(inst);
            }
            if next != state {
                parts.push((next, Vec::new(), offset));
                state = next;
            }
        }
        if parts.len() == 1 {
            f.blocks[b].insts = parts.pop().expect("a part").1;
            continue;
        }
        // Values stay in their part: these are statement boundaries.
        let mut defined: HashSet<ValueId> = HashSet::default();
        for (index, (_, part, _)) in parts.iter().enumerate() {
            let own: HashSet<ValueId> = part.iter().filter_map(|i| i.result).collect();
            if part
                .iter()
                .flat_map(|i| &i.args)
                .any(|a| defined.contains(a) && !own.contains(a))
            {
                return Err("value kept across a try boundary".into());
            }
            if index + 1 == parts.len() {
                let terminator = &f.blocks[b].terminator;
                if terminator
                    .operands()
                    .iter()
                    .chain(terminator.edges().iter().flat_map(|e| e.args.iter()))
                    .any(|a| defined.contains(a) && !own.contains(a))
                {
                    return Err("value kept across a try boundary".into());
                }
            }
            defined.extend(own);
        }
        let terminator = f.blocks[b].terminator.clone();
        let il_end = f.blocks[b].il_end;
        let region = f.blocks[b].region;
        let mut parts = parts.into_iter();
        let (_, first, _) = parts.next().expect("a part");
        f.blocks[b].insts = first;
        let mut previous = b;
        for (k, insts, start) in parts {
            let id = f.blocks.len();
            f.blocks[previous].terminator = Terminator::Jump(Edge {
                target: BlockId(id as u32),
                args: Vec::new(),
            });
            f.blocks[previous].il_end = start;
            f.blocks.push(Block {
                il_start: start,
                il_end,
                region,
                params: Vec::new(),
                insts,
                terminator: terminator.clone(),
            });
            state_of_block.push(Some(k));
            previous = id;
        }
    }
    redefine(f);

    // Each try holds the blocks running in its state or a nested one's.
    let depth = |mut state: i64| {
        let mut depth = 0;
        while state != -1 {
            state = parent[&try_of[&state]];
            depth += 1;
        }
        depth
    };
    let mut order: Vec<u32> = bodies.iter().map(|(n, _)| *n).collect();
    order.sort_by_key(|n| (depth(state_of(*n)), *n));
    let mut try_region: HashMap<u32, RegionId> = HashMap::default();
    let mut handler_region: HashMap<u32, RegionId> = HashMap::default();
    let synthetic_from = f.regions.len();
    for &n in &order {
        let enclosing = match parent[&n] {
            -1 => None,
            back => Some(try_region[&try_of[&back]]),
        };
        let clause = 1_000_000 + n as usize;
        try_region.insert(n, RegionId(f.regions.len() as u32));
        f.regions.push(Region {
            kind: RegionKind::Try,
            start: 0,
            end: 0,
            parent: enclosing,
            clauses: vec![clause],
            catch_type: None,
        });
        handler_region.insert(n, RegionId(f.regions.len() as u32));
        f.regions.push(Region {
            kind: RegionKind::Finally,
            start: 0,
            end: 0,
            parent: enclosing,
            clauses: vec![clause],
            catch_type: None,
        });
    }
    let within = |state: i64, n: u32| {
        let mut state = state;
        while state != -1 {
            let m = try_of[&state];
            if m == n {
                return true;
            }
            state = parent[&m];
        }
        false
    };
    for (b, &known) in state_of_block.iter().enumerate() {
        let Some(state) = known else {
            continue;
        };
        if state == -1 {
            continue;
        }
        let innermost = try_region[&try_of[&state]];
        match f.blocks[b].region {
            None => f.blocks[b].region = Some(innermost),
            Some(mut id) => {
                // A try statement without yields inside: its outermost
                // region goes in the try.
                while let Some(up) = f.regions[id.0 as usize].parent {
                    if up.0 as usize >= synthetic_from {
                        break;
                    }
                    id = up;
                }
                match f.regions[id.0 as usize].parent {
                    None => f.regions[id.0 as usize].parent = Some(innermost),
                    Some(up) if up == innermost => {}
                    Some(_) => return Err("try statement across a try boundary".into()),
                }
            }
        }
    }
    // Where each try starts: the one block entered from outside it.
    for &n in &order {
        let members: Vec<usize> = (0..f.blocks.len())
            .filter(|&b| state_of_block[b].is_some_and(|s| within(s, n)))
            .collect();
        let mut entries: Vec<usize> = Vec::new();
        for (b, block) in f.blocks.iter().enumerate() {
            if state_of_block[b].is_none() || members.contains(&b) {
                continue;
            }
            for target in block.terminator.successors() {
                let t = target.0 as usize;
                if members.contains(&t) && !entries.contains(&t) {
                    entries.push(t);
                }
            }
        }
        let [entry] = entries.as_slice() else {
            return Err("try entered at other than one place".into());
        };
        let id = try_region[&n].0 as usize;
        f.regions[id].start = f.blocks[*entry].il_start;
        f.regions[id].end = members
            .iter()
            .map(|&b| f.blocks[b].il_end)
            .max()
            .unwrap_or(0);
    }

    // The finally methods' bodies become the handlers.
    let mut next_offset = f.blocks.iter().map(|b| b.il_end).max().unwrap_or(0) + 0x10;
    for (n, body) in bodies {
        let block_base = f.blocks.len() as u32;
        let value_base = f.values.len() as u32;
        let local_base = f.locals.len() as u16;
        let il_base = next_offset;
        next_offset += body.blocks.iter().map(|b| b.il_end).max().unwrap_or(0) + 0x10;
        f.locals.extend(body.locals.iter().cloned());
        f.values.extend(body.values.iter().cloned());
        let value = |v: ValueId| ValueId(v.0 + value_base);
        let block_id = |b: BlockId| BlockId(b.0 + block_base);
        let region = handler_region[n];
        for block in &body.blocks {
            let mut insts = Vec::with_capacity(block.insts.len());
            for inst in &block.insts {
                let op = match inst.op {
                    Op::LdLoc(i) => Op::LdLoc(i + local_base),
                    Op::StLoc(i) => Op::StLoc(i + local_base),
                    Op::LdLocA(i) => Op::LdLocA(i + local_base),
                    Op::LdArg(0) => Op::LdArg(0),
                    Op::LdArg(_) | Op::LdArgA(_) | Op::StArg(_) => {
                        return Err("finally method using an argument".into());
                    }
                    ref op => op.clone(),
                };
                insts.push(Inst {
                    il_offset: inst.il_offset + il_base,
                    op,
                    args: inst.args.iter().map(|&a| value(a)).collect(),
                    result: inst.result.map(value),
                    prefixes: inst.prefixes,
                });
            }
            let terminator = match &block.terminator {
                Terminator::Return(None) => Terminator::EndFinally,
                Terminator::Return(Some(_)) => return Err("finally method returning".into()),
                other => map_terminator(other, &value, &block_id),
            };
            f.blocks.push(Block {
                il_start: block.il_start + il_base,
                il_end: block.il_end + il_base,
                region: Some(region),
                params: block.params.iter().map(|&p| value(p)).collect(),
                insts,
                terminator,
            });
        }
        let handler = &mut f.regions[region.0 as usize];
        handler.start = body.blocks[0].il_start + il_base;
        handler.end = body.blocks.iter().map(|b| b.il_end).max().unwrap_or(0) + il_base;
    }
    redefine(f);
    if calls(f) {
        return Err("finally method run where no try ends".into());
    }
    Ok(())
}

/// A terminator with its values and blocks renamed.
fn map_terminator(
    t: &Terminator,
    value: &dyn Fn(ValueId) -> ValueId,
    block: &dyn Fn(BlockId) -> BlockId,
) -> Terminator {
    let edge = |e: &Edge| Edge {
        target: block(e.target),
        args: e.args.iter().map(|&a| value(a)).collect(),
    };
    match t {
        Terminator::Jump(e) => Terminator::Jump(edge(e)),
        Terminator::Branch {
            condition,
            operands,
            taken,
            fallthrough,
        } => Terminator::Branch {
            condition: *condition,
            operands: operands.iter().map(|&a| value(a)).collect(),
            taken: edge(taken),
            fallthrough: edge(fallthrough),
        },
        Terminator::Switch {
            value: v,
            targets,
            default,
        } => Terminator::Switch {
            value: value(*v),
            targets: targets.iter().map(edge).collect(),
            default: edge(default),
        },
        Terminator::Return(v) => Terminator::Return(v.map(value)),
        Terminator::Throw(v) => Terminator::Throw(value(*v)),
        Terminator::Rethrow => Terminator::Rethrow,
        Terminator::Leave(b) => Terminator::Leave(block(*b)),
        Terminator::EndFinally => Terminator::EndFinally,
        Terminator::EndFilter(v) => Terminator::EndFilter(value(*v)),
        Terminator::Jmp(t) => Terminator::Jmp(*t),
    }
}

/// What the dispatch left that nothing uses: a local nothing reads only
/// set to constants or cleared (the state's copies, the awaiters), and
/// comparisons and constants no instruction reads.
pub(crate) fn remove_unread(f: &mut Function) {
    let read: HashSet<u16> = f
        .blocks
        .iter()
        .flat_map(|b| &b.insts)
        .filter_map(|i| match i.op {
            Op::LdLoc(n) => Some(n),
            // The address of a local stays read unless only cleared.
            Op::LdLocA(n)
                if !i.result.is_some_and(|r| {
                    f.blocks
                        .iter()
                        .flat_map(|b| &b.insts)
                        .filter(|j| j.args.contains(&r))
                        .all(|j| matches!(j.op, Op::InitObj(_)))
                        && f.blocks.iter().all(|b| {
                            !b.terminator.operands().contains(&r)
                                && b.terminator.edges().iter().all(|e| !e.args.contains(&r))
                        })
                }) =>
            {
                Some(n)
            }
            _ => None,
        })
        .collect();
    for _ in 0..4 {
        let mut used: HashSet<ValueId> = HashSet::default();
        for block in &f.blocks {
            used.extend(block.insts.iter().flat_map(|i| i.args.iter().copied()));
            used.extend(block.terminator.operands());
            used.extend(
                block
                    .terminator
                    .edges()
                    .iter()
                    .flat_map(|e| e.args.iter().copied()),
            );
        }
        let mut changed = false;
        for b in 0..f.blocks.len() {
            let before = f.blocks[b].insts.len();
            let constants: Vec<bool> = f.blocks[b]
                .insts
                .iter()
                .map(|i| match i.op {
                    Op::StLoc(_) => constant(f, i.args[0]).is_some(),
                    Op::InitObj(_) => true,
                    _ => false,
                })
                .collect();
            let addresses: HashMap<ValueId, u16> = f.blocks[b]
                .insts
                .iter()
                .filter_map(|i| match i.op {
                    Op::LdLocA(n) => Some((i.result?, n)),
                    _ => None,
                })
                .collect();
            let mut index = 0;
            f.blocks[b].insts.retain(|i| {
                let k = index;
                index += 1;
                let unused = i.result.is_none_or(|r| !used.contains(&r));
                match i.op {
                    Op::StLoc(n) => !constants[k] || read.contains(&n),
                    Op::InitObj(_) => {
                        !(constants[k]
                            && addresses.get(&i.args[0]).is_some_and(|n| !read.contains(n)))
                    }
                    Op::Const(_) | Op::LdLoc(_) | Op::LdLocA(_) | Op::LdArg(_) | Op::Compare(_) => {
                        !unused || i.result.is_none()
                    }
                    _ => true,
                }
            });
            changed |= f.blocks[b].insts.len() != before;
        }
        redefine(f);
        if !changed {
            break;
        }
    }
}

/// Clears of hoisted variables that nothing reads afterwards: the compiler
/// sets a state machine's fields to null or default where their variable's
/// scope ends, so the collector can take what they held.
pub(crate) fn remove_dead_clears(f: &mut Function, hoisted: &HashSet<u16>) {
    let def_op = |f: &Function, v: ValueId| match f.value(v).def {
        ValueDef::Inst { block, index } => Some(f.block(block).insts[index as usize].op.clone()),
        ValueDef::Param { .. } => None,
    };
    // `ldloca x; initobj`: a write of x.
    let mut initialized: HashMap<ValueId, u16> = HashMap::default();
    for block in &f.blocks {
        for inst in &block.insts {
            if let Op::InitObj(_) = inst.op
                && let Some(Op::LdLocA(n)) = def_op(f, inst.args[0])
            {
                initialized.insert(inst.args[0], n);
            }
        }
    }
    // Exceptions reach a handler from anywhere in its try, and clears
    // inside handlers stay.
    let mut handler_entries: Vec<Vec<usize>> = vec![Vec::new(); f.blocks.len()];
    let mut in_handler: Vec<bool> = vec![false; f.blocks.len()];
    for (b, block) in f.blocks.iter().enumerate() {
        let mut region = block.region;
        while let Some(id) = region {
            let info = &f.regions[id.0 as usize];
            match info.kind {
                RegionKind::Try => {
                    for handler in &f.regions {
                        if handler.kind != RegionKind::Try
                            && handler.kind != RegionKind::Pinned
                            && handler.parent == info.parent
                            && !handler.clauses.is_empty()
                            && handler.clauses.iter().all(|c| info.clauses.contains(c))
                            && let Some(h) =
                                f.blocks.iter().position(|x| x.il_start == handler.start)
                        {
                            handler_entries[b].push(h);
                        }
                    }
                }
                RegionKind::Pinned => {}
                _ => in_handler[b] = true,
            }
            region = info.parent;
        }
    }
    let successors: Vec<Vec<usize>> = (0..f.blocks.len())
        .map(|b| {
            let mut next: Vec<usize> = f.blocks[b]
                .terminator
                .successors()
                .iter()
                .map(|s| s.0 as usize)
                .collect();
            next.extend(handler_entries[b].iter().copied());
            next
        })
        .collect();
    let count = f.blocks.len();
    let mut uses: Vec<HashSet<u16>> = vec![HashSet::default(); count];
    let mut defs: Vec<HashSet<u16>> = vec![HashSet::default(); count];
    for (b, block) in f.blocks.iter().enumerate() {
        for inst in &block.insts {
            match inst.op {
                Op::LdLoc(n) if !defs[b].contains(&n) => {
                    uses[b].insert(n);
                }
                Op::LdLocA(n) => {
                    if inst.result.is_some_and(|r| initialized.contains_key(&r)) {
                        defs[b].insert(n);
                    } else if !defs[b].contains(&n) {
                        uses[b].insert(n);
                    }
                }
                Op::StLoc(n) => {
                    defs[b].insert(n);
                }
                _ => {}
            }
        }
    }
    let mut live_in: Vec<HashSet<u16>> = uses.clone();
    loop {
        let mut changed = false;
        for b in (0..count).rev() {
            let mut live: HashSet<u16> = HashSet::default();
            for &s in &successors[b] {
                live.extend(live_in[s].iter().copied());
            }
            for n in &defs[b] {
                live.remove(n);
            }
            live.extend(uses[b].iter().copied());
            if live != live_in[b] {
                live_in[b] = live;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    for b in 0..count {
        if in_handler[b] {
            continue;
        }
        let mut live: HashSet<u16> = HashSet::default();
        for &s in &successors[b] {
            live.extend(live_in[s].iter().copied());
        }
        let mut dead: HashSet<usize> = HashSet::default();
        let insts = &f.blocks[b].insts;
        for i in (0..insts.len()).rev() {
            let inst = &insts[i];
            match inst.op {
                Op::StLoc(n) => {
                    let clear = matches!(def_op(f, inst.args[0]), Some(Op::Const(Constant::Null)));
                    if clear && hoisted.contains(&n) && !live.contains(&n) {
                        dead.insert(i);
                    }
                    live.remove(&n);
                }
                Op::InitObj(_) => {
                    if let Some(&n) = initialized.get(&inst.args[0]) {
                        if hoisted.contains(&n) && !live.contains(&n) {
                            dead.insert(i);
                            if let Some(a) =
                                insts.iter().position(|x| x.result == Some(inst.args[0]))
                            {
                                dead.insert(a);
                            }
                        }
                        live.remove(&n);
                    }
                }
                Op::LdLoc(n) => {
                    live.insert(n);
                }
                Op::LdLocA(n) if !inst.result.is_some_and(|r| initialized.contains_key(&r)) => {
                    live.insert(n);
                }
                _ => {}
            }
        }
        if !dead.is_empty() {
            let mut index = 0;
            f.blocks[b].insts.retain(|_| {
                index += 1;
                !dead.contains(&(index - 1))
            });
        }
    }
    redefine(f);
    prune(f);
    redefine(f);
}

/// Whether a `leave` from `region` exits only the removed regions.
pub(crate) fn leaves_only(regions: &[Region], region: Option<RegionId>, removed: &[usize]) -> bool {
    match region {
        None => true,
        Some(id) => {
            removed.contains(&(id.0 as usize))
                && leaves_only(regions, regions[id.0 as usize].parent, removed)
        }
    }
}

/// The regions without `removed`; their blocks belong to the parents.
pub(crate) fn remove_regions(f: &mut Function, removed: &[usize]) {
    let mut map: Vec<Option<u32>> = Vec::with_capacity(f.regions.len());
    let mut next = 0;
    for index in 0..f.regions.len() {
        if removed.contains(&index) {
            map.push(None);
        } else {
            map.push(Some(next));
            next += 1;
        }
    }
    let lift = |mut region: Option<RegionId>, regions: &[Region]| -> Option<RegionId> {
        while let Some(id) = region {
            match map[id.0 as usize] {
                Some(new) => return Some(RegionId(new)),
                None => region = regions[id.0 as usize].parent,
            }
        }
        None
    };
    let old = f.regions.clone();
    for block in &mut f.blocks {
        block.region = lift(block.region, &old);
    }
    f.regions = old
        .iter()
        .enumerate()
        .filter(|(index, _)| !removed.contains(index))
        .map(|(_, region)| {
            let mut region = region.clone();
            region.parent = lift(region.parent, &old);
            region
        })
        .collect();
}

/// The values that are the state machine (`ldarg.0` of MoveNext), with
/// the block parameters that only ever carry it, which go: a receiver the
/// compiler pushed before a branch and stored through after it.
pub(crate) fn state_machine_values(f: &mut Function) -> HashSet<ValueId> {
    let mut machine: HashSet<ValueId> = HashSet::default();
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
    let mut params: HashSet<(usize, usize)> = HashSet::default();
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
    let mut by_block: HashMap<usize, Vec<usize>> = HashMap::default();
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
    let mut stores: HashMap<u16, usize> = HashMap::default();
    let mut from_this: HashSet<u16> = HashSet::default();
    let mut addressed: HashSet<u16> = HashSet::default();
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
        let mut used: HashSet<ValueId> = HashSet::default();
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
    dispatch_walk(f, state, is_state, None)
}

/// Where the dispatch leads for `state`, past the dispatches at the start
/// of try blocks, comparisons, clearing locals and reading the `stable`
/// fields (which `MoveNext` never changes) into locals: the block that
/// resumes it.
pub(crate) fn dispatch_resume(
    f: &Function,
    state: i64,
    is_state: &dyn Fn(Token) -> bool,
    stable: &dyn Fn(Token) -> bool,
) -> Option<BlockId> {
    dispatch_walk(f, state, is_state, Some(stable))
}

fn dispatch_walk(
    f: &Function,
    state: i64,
    is_state: &dyn Fn(Token) -> bool,
    resuming: Option<&dyn Fn(Token) -> bool>,
) -> Option<BlockId> {
    let stop_at_try = resuming.is_none();
    let mut block = BlockId(0);
    let mut values: HashMap<ValueId, i64> = HashMap::default();
    let mut locals: HashMap<u16, i64> = HashMap::default();
    for _ in 0..64 {
        let b = f.block(block);
        // The dispatch only reads fields and locals and compares; the
        // first block doing anything else (or setting the state) is where
        // the state resumes.
        let only_reads = b.insts.iter().all(|i| {
            matches!(
                i.op,
                Op::LdArg(_)
                    | Op::LdLoc(_)
                    | Op::StLoc(_)
                    | Op::Const(_)
                    | Op::Binary(_)
                    | Op::Compare(_)
            ) || matches!(i.op, Op::LdFld(t) if is_state(t))
                || resuming.is_some_and(|stable| match i.op {
                    Op::LdLocA(_) | Op::InitObj(_) => true,
                    Op::LdFld(t) => stable(t),
                    _ => false,
                })
        });
        let enters_inner_try = stop_at_try
            && block != BlockId(0)
            && matches!(b.terminator, Terminator::Jump(_))
            && f.regions
                .iter()
                .any(|r| r.kind == RegionKind::Try && r.parent.is_some() && r.start == b.il_start);
        if block != BlockId(0) && (!only_reads || enters_inner_try)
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
                // Comparisons of the 32-bit state: `(uint)state < 2u` tests
                // two states at once.
                Op::Compare(c) => known(&inst.args[0])
                    .zip(known(&inst.args[1]))
                    .map(|(a, b)| {
                        (match c {
                            CompareOp::Eq => a == b,
                            CompareOp::Gt => a > b,
                            CompareOp::Lt => a < b,
                            CompareOp::GtUn => (a as u32) > (b as u32),
                            CompareOp::LtUn => (a as u32) < (b as u32),
                        }) as i64
                    }),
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

#[cfg(test)]
mod tests {
    use super::*;

    const STATE: Token = Token(0x0400_0001);

    /// A state machine's dispatch that tests two states at once with
    /// `(uint)state < 2u` computed as a value (`clt.un`), as lifted IL2CPP
    /// code does: block 1 tells states 0 and 1 apart, blocks 3 and 4 resume
    /// them and block 2 starts the body.
    fn unsigned_dispatch() -> Function {
        let mut f = Function {
            method: Token(0x0600_0001),
            args: Vec::new(),
            locals: Vec::new(),
            init_locals: true,
            ret: None,
            blocks: Vec::new(),
            values: Vec::new(),
            regions: Vec::new(),
            max_stack: 2,
            unreachable_bytes: 0,
            diagnostics: Vec::new(),
        };
        let mut value = |f: &mut Function, block: u32, index: u32| {
            f.values.push(Value {
                ty: Ty::kind(StackKind::I4),
                def: ValueDef::Inst {
                    block: BlockId(block),
                    index,
                },
            });
            ValueId(f.values.len() as u32 - 1)
        };
        let inst = |op: Op, args: Vec<ValueId>, result: Option<ValueId>| Inst {
            il_offset: 0,
            op,
            args,
            result,
            prefixes: Default::default(),
        };
        let edge = |b: u32| Edge {
            target: BlockId(b),
            args: Vec::new(),
        };
        let block = |insts, terminator| Block {
            il_start: 0,
            il_end: 0,
            region: None,
            params: Vec::new(),
            insts,
            terminator,
        };
        let (this0, s0, two, lt) = (
            value(&mut f, 0, 0),
            value(&mut f, 0, 1),
            value(&mut f, 0, 2),
            value(&mut f, 0, 3),
        );
        let (this1, s1, zero, eq) = (
            value(&mut f, 1, 0),
            value(&mut f, 1, 1),
            value(&mut f, 1, 2),
            value(&mut f, 1, 3),
        );
        let resume = |f: &mut Function, b: u32| {
            let (this, minus) = (value(f, b, 0), value(f, b, 1));
            block(
                vec![
                    inst(Op::LdArg(0), Vec::new(), Some(this)),
                    inst(Op::Const(Constant::I4(-1)), Vec::new(), Some(minus)),
                    inst(Op::StFld(STATE), vec![this, minus], None),
                ],
                Terminator::Return(None),
            )
        };
        let (b3, b4) = (resume(&mut f, 3), resume(&mut f, 4));
        let call = Op::Call {
            kind: CallKind::Call,
            method: Token(0x0600_0002),
        };
        f.blocks = vec![
            block(
                vec![
                    inst(Op::LdArg(0), Vec::new(), Some(this0)),
                    inst(Op::LdFld(STATE), vec![this0], Some(s0)),
                    inst(Op::Const(Constant::I4(2)), Vec::new(), Some(two)),
                    inst(Op::Compare(CompareOp::LtUn), vec![s0, two], Some(lt)),
                ],
                Terminator::Branch {
                    condition: Condition::True,
                    operands: vec![lt],
                    taken: edge(1),
                    fallthrough: edge(2),
                },
            ),
            block(
                vec![
                    inst(Op::LdArg(0), Vec::new(), Some(this1)),
                    inst(Op::LdFld(STATE), vec![this1], Some(s1)),
                    inst(Op::Const(Constant::I4(0)), Vec::new(), Some(zero)),
                    inst(Op::Compare(CompareOp::Eq), vec![s1, zero], Some(eq)),
                ],
                Terminator::Branch {
                    condition: Condition::True,
                    operands: vec![eq],
                    taken: edge(3),
                    fallthrough: edge(4),
                },
            ),
            block(vec![inst(call, Vec::new(), None)], Terminator::Return(None)),
            b3,
            b4,
        ];
        f
    }

    #[test]
    fn unsigned_range_dispatch_is_followed() {
        let f = unsigned_dispatch();
        let is_state = |t: Token| t == STATE;
        assert_eq!(dispatch(&f, -1, &is_state), Some(BlockId(2)));
        assert_eq!(dispatch(&f, 0, &is_state), Some(BlockId(3)));
        assert_eq!(dispatch(&f, 1, &is_state), Some(BlockId(4)));
        // 2 is not below 2u, and -1 is above it as a uint.
        assert_eq!(dispatch(&f, 2, &is_state), Some(BlockId(2)));
        let stable = |_: Token| false;
        assert_eq!(dispatch_resume(&f, 1, &is_state, &stable), Some(BlockId(4)));
    }
}
