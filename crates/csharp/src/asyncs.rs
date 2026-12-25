//! Async methods.
//!
//! C# compiles an `async` method into a state machine (`<Run>d__0`) whose
//! `MoveNext` runs the body inside a try/catch that hands an exception to
//! the method builder. For each `await e` it gets an awaiter, and when the
//! awaiter has not completed it stores it and its state, asks the builder
//! to call back, and returns; the dispatch at the start of `MoveNext`
//! resumes there, and both paths meet at the awaiter's `GetResult()`. The
//! end hands the result to the builder's `SetResult`.
//!
//! This pass rewrites `MoveNext` into the method's own frame, as the
//! iterator pass does for iterators: the dispatch, the suspensions and the
//! builder's try/catch go, each `GetAwaiter()` becomes an `Await` of the
//! awaitable whose result `GetResult()` then reads, and `SetResult(x)`
//! becomes `return x`.

use crate::iterators::{
    constant, dispatch, dispatch_resume, forward_this, leaves_only, prune, reachable, redefine,
    remove_dead_clears, remove_regions,
};
use fathom_cil::Token;
use fathom_cil::det::{HashMap, HashSet};
use fathom_cil::ir::*;
use fathom_cil::sig::TypeSig;

pub use crate::iterators::Field;

/// What the rewrite needs to know besides `MoveNext`.
pub struct Setup<'a> {
    pub fields: &'a [Field],
    /// Fields the method copies its arguments into, with the argument's
    /// IL index in the method.
    pub argument_fields: HashMap<u32, u16>,
    pub args: Vec<Ty>,
    pub instance: bool,
    /// The name of a method token (for the builder's and awaiters' calls).
    pub method_name: &'a dyn Fn(Token) -> Option<String>,
    /// The type a method token returns.
    pub returns_value: &'a dyn Fn(Token) -> Option<bool>,
    /// The type declaring a method token: its full name and generic
    /// arguments.
    pub method_owner: &'a dyn Fn(Token) -> Option<(String, Vec<TypeSig>)>,
    /// Whether the build proves that `t.GetAwaiter()` is `new Awaiter(in t)`
    /// for this UniTask awaiter constructor (see
    /// [`crate::decl`]'s `get_awaiter_is_ctor`).
    pub get_awaiter_is_ctor: &'a dyn Fn(Token) -> bool,
    /// Whether the build proves that the awaiter's `IsCompleted` is
    /// `task.Status != Pending` for this UniTask `get_Status`.
    pub is_completed_is_status: &'a dyn Fn(Token) -> bool,
    /// Whether a method token is an instance method (`Some(false)` for a
    /// static one, such as an extension `GetAwaiter`).
    pub has_this: &'a dyn Fn(Token) -> Option<bool>,
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum Role {
    State,
    Builder,
    This,
    Argument(u16),
    Local(u16),
    /// A stored awaiter; only suspensions and resumptions use it.
    Awaiter,
}

pub fn rewrite(
    move_next: &Function,
    setup: &Setup,
    field_of: &dyn Fn(Token) -> Option<u32>,
) -> Result<Function, String> {
    let mut f = move_next.clone();
    fuse_chains(&mut f);
    let mut roles: HashMap<u32, Role> = HashMap::default();
    let mut hoisted: HashSet<u16> = HashSet::default();
    for field in setup.fields {
        let role = match field.name.as_str() {
            "<>1__state" => Role::State,
            "<>t__builder" => Role::Builder,
            "<>4__this" if setup.instance => Role::This,
            "<>4__this" => return Err("state machine of a static method keeps this".into()),
            name if name.starts_with("<>u__") => Role::Awaiter,
            _ => match setup.argument_fields.get(&field.rid) {
                Some(&index) => Role::Argument(index),
                None => {
                    let index = f.locals.len() as u16;
                    f.locals.push(field.ty.clone());
                    hoisted.insert(index);
                    Role::Local(index)
                }
            },
        };
        roles.insert(field.rid, role);
    }
    let role_of = |token: Token| field_of(token).and_then(|rid| roles.get(&rid).copied());
    let name_of = |token: Token| (setup.method_name)(token).unwrap_or_default();
    let def = |f: &Function, value: ValueId| -> Option<(BlockId, usize)> {
        match f.value(value).def {
            ValueDef::Inst { block, index } => Some((block, index as usize)),
            ValueDef::Param { .. } => None,
        }
    };

    // The builder's try/catch around the body.
    let outer = f
        .regions
        .iter()
        .position(|r| r.kind == RegionKind::Try && r.parent.is_none())
        .ok_or("async method without the builder's try")?;
    let handler = f
        .regions
        .iter()
        .position(|r| {
            r.kind == RegionKind::Catch && r.parent.is_none() && r.start == f.regions[outer].end
        })
        .ok_or("async method without the builder's catch")?;

    // Where the body starts: the dispatch for the first state, -1.
    let is_state = |t: Token| role_of(t) == Some(Role::State);
    let start = dispatch(&f, -1, &is_state).ok_or("dispatch that could not be followed")?;
    if start == BlockId(0) || !f.block(start).params.is_empty() {
        return Err("no dispatch before the body".into());
    }

    // Awaits: `a = e.GetAwaiter(); if (!a.IsCompleted) { suspend }` then
    // `a.GetResult()`. UniTask's awaits are inlined in IL2CPP code:
    // `a = new UniTask.Awaiter(in t); if (t.Status == 0) { suspend }`.
    let mut suspended_states: HashSet<i64> = HashSet::default();
    let mut suspensions: HashSet<usize> = HashSet::default();
    for b in 0..f.blocks.len() {
        let Terminator::Branch {
            condition,
            operands,
            taken,
            fallthrough,
        } = f.blocks[b].terminator.clone()
        else {
            continue;
        };
        let [tested] = operands.as_slice() else {
            continue;
        };
        let Some(guard) = guard_of(
            &f,
            b,
            *tested,
            &name_of,
            setup.method_owner,
            setup.is_completed_is_status,
        ) else {
            continue;
        };
        let (resume, suspend) = match (condition, guard.true_when_completed) {
            (Condition::True, true) | (Condition::False, false) => {
                (taken.target, fallthrough.target)
            }
            (Condition::False, true) | (Condition::True, false) => {
                (fallthrough.target, taken.target)
            }
            _ => continue,
        };
        let (resume, suspend) = (through(&f, resume), through(&f, suspend));
        // The suspension stores the awaiter and leaves.
        let on_completed = f.block(suspend).insts.iter().find(|i| {
            matches!(i.op, Op::Call { method, .. }
                if name_of(method).starts_with("Await") && name_of(method).ends_with("OnCompleted"))
        });
        let suspends = on_completed.is_some() && leaves_quietly(&f, suspend);
        if !suspends {
            continue;
        }
        // The awaiter: the local whose address the suspension hands the
        // builder (and IsCompleted reads).
        let given = on_completed
            .and_then(|i| i.args.get(1).copied())
            .and_then(|v| def(&f, v))
            .map(|(xb, xi)| f.block(xb).insts[xi].op.clone());
        let Some(Op::LdLocA(awaiter)) = given else {
            return Err("awaiter that is not a local".into());
        };
        if guard.awaiter.is_some_and(|a| a != awaiter) {
            return Err("IsCompleted of another awaiter".into());
        }
        // The suspension sets a state the dispatch resumes at this await.
        let state = resumes_here(&f, suspend, awaiter, resume, &role_of, &is_state)?;
        if !suspended_states.insert(state) {
            return Err("two awaits suspend with one state".into());
        }
        suspensions.insert(suspend.0 as usize);
        let ci = guard.call;
        // `a = e.GetAwaiter()` earlier in this block, possibly through
        // temporaries (`t = e.GetAwaiter(); a = t; a = t;`, how lifted
        // IL2CPP code copies the awaiter).
        let store = f.blocks[b].insts[..ci]
            .iter()
            .rposition(|i| matches!(i.op, Op::StLoc(n) if n == awaiter))
            .ok_or("awaiter got in another block")?;
        let mut copies: Vec<usize> = vec![store];
        let mut temps: Vec<u16> = Vec::new();
        let mut got = f.blocks[b].insts[store].args[0];
        let (gb, gi) = loop {
            let Some((gb, gi)) = def(&f, got) else {
                return Err("awaiter that is not a call".into());
            };
            match f.block(gb).insts[gi].op {
                Op::LdLoc(t) if gb.0 as usize == b && t != awaiter && temps.len() < 4 => {
                    let s = f.blocks[b].insts[..gi]
                        .iter()
                        .rposition(|i| matches!(i.op, Op::StLoc(n) if n == t))
                        .ok_or("awaiter copied from another block")?;
                    temps.push(t);
                    copies.push(s);
                    got = f.blocks[b].insts[s].args[0];
                }
                _ => break (gb, gi),
            }
        };
        if gb.0 as usize != b || gi > ci {
            return Err("awaiter got after its test".into());
        }
        // Every other store of the awaiter or a temporary in this block
        // copies the same value (`a = t; a = t;`); they all go, and the
        // temporaries are read nowhere else.
        for (index, inst) in f.blocks[b].insts.iter().enumerate() {
            match inst.op {
                Op::StLoc(n)
                    if (n == awaiter || temps.contains(&n)) && !copies.contains(&index) =>
                {
                    let same = def(&f, inst.args[0]).is_some_and(|(xb, xi)| {
                        xb.0 as usize == b
                            && (xi == gi
                                || matches!(f.block(xb).insts[xi].op, Op::LdLoc(m) if temps.contains(&m)))
                    });
                    if !same {
                        return Err("awaiter set twice".into());
                    }
                    copies.push(index);
                }
                _ => {}
            }
        }
        for (bi, block) in f.blocks.iter().enumerate() {
            for inst in &block.insts {
                if let Op::LdLoc(n) | Op::LdLocA(n) = inst.op
                    && temps.contains(&n)
                    && (bi != b
                        || !inst.result.is_some_and(|r| {
                            block
                                .insts
                                .iter()
                                .enumerate()
                                .any(|(k, i)| copies.contains(&k) && i.args.first() == Some(&r))
                        }))
                {
                    return Err("awaiter temporary read elsewhere".into());
                }
            }
        }
        let get = f.block(gb).insts[gi].clone();
        if get.result.is_none_or(|r| uses(&f, r) != 1) {
            return Err("awaiter used before it is stored".into());
        }
        let Op::Call {
            kind: get_kind,
            method: get_method,
        } = get.op
        else {
            return Err("awaiter that is not a call".into());
        };
        // What the test and the awaiter drop besides: the Status
        // comparison.
        let mut dropped: Vec<usize> = guard.compare.into_iter().collect();
        // The awaitable: the call's argument, or the local whose address
        // a struct awaitable's GetAwaiter takes.
        // `new UniTask.Awaiter(in t)` is `t.GetAwaiter()` inlined, where the
        // build proves `GetAwaiter` is that.
        let unitask_awaiter = get_kind == CallKind::NewObj
            && name_of(get_method) == ".ctor"
            && get.args.len() == 1
            && (setup.method_owner)(get_method).is_some_and(|(name, _)| {
                matches!(
                    name.as_str(),
                    "Cysharp.Threading.Tasks.UniTask.Awaiter"
                        | "Cysharp.Threading.Tasks.UniTask`1.Awaiter"
                )
            })
            && (setup.get_awaiter_is_ctor)(get_method);
        let awaitable = match guard.task {
            None if unitask_awaiter => get.args[0],
            None => {
                if name_of(get_method) != "GetAwaiter" {
                    return Err(format!(
                        "awaiter from something other than GetAwaiter: {}",
                        name_of(get_method)
                    ));
                }
                // `await x` finds an extension GetAwaiter only through a
                // `using` of its namespace, which the writer does not write.
                if (setup.has_this)(get_method) != Some(true) {
                    return Err("awaiter from an extension GetAwaiter".into());
                }
                *get.args.first().ok_or("GetAwaiter without an awaitable")?
            }
            Some((task, ref owner)) => {
                // The awaiter of the task whose Status the test reads.
                let awaiter_of_task = unitask_awaiter
                    && (setup.method_owner)(get_method).is_some_and(|(name, args)| {
                        name == format!("{}.Awaiter", owner.0) && args == owner.1
                    });
                if !awaiter_of_task {
                    return Err("UniTask Status test of something other than its awaiter".into());
                }
                same_task(&f, b, get.args[0], gi, task, ci)?;
                get.args[0]
            }
        };
        dropped.push(ci);
        let mut awaitable_value = awaitable;
        let mut loads: Vec<Inst> = Vec::new();
        if let Some((ab, ai)) = def(&f, awaitable)
            && let Op::LdLocA(local) = f.block(ab).insts[ai].op
        {
            // Load the struct's value instead of its address.
            let value = ValueId(f.values.len() as u32);
            let ty = f.locals[local as usize].clone();
            f.values.push(Value {
                ty,
                def: ValueDef::Inst {
                    block: BlockId(b as u32),
                    index: 0,
                },
            });
            loads.push(Inst {
                il_offset: get.il_offset,
                op: Op::LdLoc(local),
                args: Vec::new(),
                result: Some(value),
                prefixes: Default::default(),
            });
            awaitable_value = value;
        }
        // GetResult in the block both paths meet at.
        let result_at = f
            .block(resume)
            .insts
            .iter()
            .position(|i| {
                matches!(i.op, Op::Call { method, .. } if name_of(method) == "GetResult")
                    && i.args.len() == 1
                    && def(&f, i.args[0]).is_some_and(|(xb, xi)| {
                        matches!(f.block(xb).insts[xi].op, Op::LdLocA(n) if n == awaiter)
                    })
            })
            .ok_or("GetResult not where the await resumes")?;
        let result_inst = f.block(resume).insts[result_at].clone();
        let Op::Call {
            method: result_method,
            ..
        } = result_inst.op
        else {
            unreachable!("matched a call")
        };
        if unitask_awaiter
            && (setup.method_owner)(result_method) != (setup.method_owner)(get_method)
        {
            return Err("GetResult of another awaiter type".into());
        }
        let has_value = (setup.returns_value)(result_method).unwrap_or(false);
        // The await, its result kept in a new local GetResult reads.
        let await_result = has_value.then_some(ValueId(f.values.len() as u32));
        let result_local = f.locals.len() as u16;
        if let Some(value) = await_result {
            let ty = f
                .value(result_inst.result.expect("GetResult with a value"))
                .ty
                .clone();
            f.values.push(Value {
                ty: ty.clone(),
                def: ValueDef::Inst {
                    block: BlockId(b as u32),
                    index: 0,
                },
            });
            f.locals.push(ty);
            let _ = value;
        }
        let mut replacement = loads;
        replacement.push(Inst {
            il_offset: get.il_offset,
            op: Op::Await,
            args: vec![awaitable_value],
            result: await_result,
            prefixes: Default::default(),
        });
        if let Some(value) = await_result {
            replacement.push(Inst {
                il_offset: get.il_offset,
                op: Op::StLoc(result_local),
                args: vec![value],
                result: None,
                prefixes: Default::default(),
            });
        }
        // Replace GetAwaiter and the store; drop IsCompleted.
        let block = &mut f.blocks[b];
        let mut insts = Vec::new();
        for (index, inst) in block.insts.drain(..).enumerate() {
            if index == gi {
                insts.append(&mut replacement);
            } else if copies.contains(&index) || dropped.contains(&index) {
                continue;
            } else {
                insts.push(inst);
            }
        }
        block.insts = insts;
        block.terminator = Terminator::Jump(Edge {
            target: resume,
            args: Vec::new(),
        });
        if !f.block(resume).params.is_empty() {
            return Err("await resuming with values on the stack".into());
        }
        // GetResult reads the await's result.
        let resume_block = &mut f.blocks[resume.0 as usize];
        match result_inst.result {
            Some(_) if has_value => {
                let inst = &mut resume_block.insts[result_at];
                inst.op = Op::LdLoc(result_local);
                inst.args.clear();
            }
            _ => {
                resume_block.insts.remove(result_at);
            }
        }
        redefine(&mut f);
    }

    // The state is only ever set to an await's state where it suspends,
    // and to -1 (running) or -2 (finished) otherwise.
    for (bi, block) in f.blocks.iter().enumerate() {
        for inst in &block.insts {
            if let Op::StFld(t) = inst.op
                && is_state(t)
            {
                let accounted = match inst.args.get(1).and_then(|&v| constant(&f, v)) {
                    Some(-1 | -2) => true,
                    Some(k) => suspensions.contains(&bi) && suspended_states.contains(&k),
                    None => false,
                };
                if !accounted {
                    return Err("state set where no await suspends".into());
                }
            }
        }
    }

    // `SetResult(x)` ends the method with `return x`.
    let mut results: HashSet<usize> = HashSet::default();
    for b in 0..f.blocks.len() {
        let Some(at) = f.blocks[b].insts.iter().position(
            // (The body may call another SetResult, a TaskCompletionSource's.)
            |i| {
                matches!(i.op, Op::Call { method, .. } if name_of(method) == "SetResult")
                    && i.args.first().and_then(|&a| def(&f, a)).is_some_and(|(xb, xi)| {
                        matches!(f.block(xb).insts[xi].op, Op::LdFldA(t) if role_of(t) == Some(Role::Builder))
                    })
            },
        ) else {
            continue;
        };
        let args = f.blocks[b].insts[at].args.clone();
        f.blocks[b].insts.truncate(at);
        f.blocks[b].terminator = Terminator::Return(args.get(1).copied());
        results.insert(b);
    }

    // The entry goes straight to the body; the builder's try/catch goes.
    f.blocks[0].terminator = Terminator::Jump(Edge {
        target: start,
        args: Vec::new(),
    });
    for block in &mut f.blocks {
        if let Terminator::Leave(target) = block.terminator
            && leaves_only(&f.regions, block.region, &[outer, handler])
        {
            block.terminator = Terminator::Jump(Edge {
                target,
                args: Vec::new(),
            });
        }
    }
    remove_regions(&mut f, &[outer, handler]);

    // The state local, read by finally blocks to tell a suspension from
    // leaving: never suspending now, it is always -1.
    // (Lifted code reads it after the dispatch's first block.) It is only
    // ever set to the state, -1, or where an await suspends.
    let state_locals: HashSet<u16> = f
        .blocks
        .iter()
        .flat_map(|b| &b.insts)
        .filter_map(|i| match i.op {
            Op::StLoc(n)
                if def(&f, i.args[0]).is_some_and(
                    |(xb, xi)| matches!(f.block(xb).insts[xi].op, Op::LdFld(t) if is_state(t)),
                ) =>
            {
                Some(n)
            }
            _ => None,
        })
        .collect();
    for (bi, block) in f.blocks.iter().enumerate() {
        for inst in &block.insts {
            let Op::StLoc(n) = inst.op else { continue };
            if !state_locals.contains(&n) {
                continue;
            }
            let from_state = def(&f, inst.args[0]).is_some_and(
                |(xb, xi)| matches!(f.block(xb).insts[xi].op, Op::LdFld(t) if is_state(t)),
            );
            let accounted = from_state
                || match constant(&f, inst.args[0]) {
                    Some(-1) => true,
                    Some(k) => suspensions.contains(&bi) && suspended_states.contains(&k),
                    None => false,
                };
            if !accounted {
                return Err("state local set to something else".into());
            }
        }
    }

    // Never suspending now, the state local is -1 wherever it is read:
    // dispatches inside try blocks go straight on, and finally blocks run.
    for block in &mut f.blocks {
        block
            .insts
            .retain(|i| !matches!(i.op, Op::StLoc(n) if state_locals.contains(&n)));
        for inst in &mut block.insts {
            if let Op::LdLoc(n) = inst.op
                && state_locals.contains(&n)
            {
                inst.op = Op::Const(Constant::I4(-1));
            }
        }
    }
    // The state field read inside the body is -1 too.
    for block in &mut f.blocks {
        for inst in &mut block.insts {
            if let Op::LdFld(token) = inst.op
                && is_state(token)
                && state_machine_arg(move_next, inst.args.first().copied())
            {
                inst.op = Op::Const(Constant::I4(-1));
                inst.args.clear();
            }
        }
    }
    redefine(&mut f);
    fold_constant_branches(&mut f);
    fold_selectors(&mut f, move_next.locals.len());

    // Field accesses on the state machine become variables.
    let machine = crate::iterators::state_machine_values(&mut f);
    redefine(&mut f);
    let state_machine = |value: ValueId| machine.contains(&value);
    let mut removed: HashSet<ValueId> = HashSet::default();
    let live = reachable(&f);
    for (b, &is_live) in live.iter().enumerate() {
        if !is_live {
            f.blocks[b].insts.clear();
            f.blocks[b].terminator = Terminator::Return(None);
            continue;
        }
        let insts = std::mem::take(&mut f.blocks[b].insts);
        let mut kept = Vec::with_capacity(insts.len());
        for mut inst in insts {
            match inst.op {
                Op::LdArg(0) => {
                    if let Some(result) = inst.result {
                        removed.insert(result);
                    }
                    continue;
                }
                _ if inst.args.first().is_some_and(|a| machine.contains(a))
                    && !matches!(inst.op, Op::LdFld(_) | Op::LdFldA(_) | Op::StFld(_)) =>
                {
                    return Err("state machine used as a value".into());
                }
                Op::LdFld(token) | Op::LdFldA(token) | Op::StFld(token)
                    if state_machine(inst.args[0]) =>
                {
                    let address = matches!(inst.op, Op::LdFldA(_));
                    let store = matches!(inst.op, Op::StFld(_));
                    let role =
                        role_of(token).ok_or("field of another type on the state machine")?;
                    let op = match (role, store, address) {
                        (Role::State, true, _) => None,
                        (Role::State, false, false) => {
                            if let Some(result) = inst.result {
                                removed.insert(result);
                            }
                            None
                        }
                        // The builder's address, only for the calls that went.
                        (Role::Builder, false, true) => {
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
                Op::StLoc(_) if inst.args.iter().any(|a| removed.contains(a)) => continue,
                _ => {}
            }
            kept.push(inst);
        }
        f.blocks[b].insts = kept;
    }
    for block in &f.blocks {
        let used = block
            .insts
            .iter()
            .flat_map(|i| i.args.iter())
            .chain(block.terminator.operands().iter())
            .chain(block.terminator.edges().iter().flat_map(|e| e.args.iter()))
            .any(|a| removed.contains(a) || machine.contains(a));
        if used {
            return Err("state machine used as a value".into());
        }
    }
    redefine(&mut f);
    forward_this(&mut f);
    prune(&mut f);
    redefine(&mut f);
    fold_constant_branches(&mut f);
    remove_dead_clears(&mut f, &hoisted);
    crate::iterators::remove_unread(&mut f);
    // Every way out sets the result: a return of MoveNext reached
    // otherwise (lifted code choosing where to leave a finally by a
    // computed target) would leave it suspended, not finished.
    let live = reachable(&f);
    for (b, block) in f.blocks.iter().enumerate() {
        if live[b] && matches!(block.terminator, Terminator::Return(_)) && !results.contains(&b) {
            return Err("a return that sets no result".into());
        }
    }
    f.args = setup.args.clone();
    f.ret = None;
    Ok(f)
}

fn def_of(f: &Function, value: ValueId) -> Option<(BlockId, usize)> {
    match f.value(value).def {
        ValueDef::Inst { block, index } => Some((block, index as usize)),
        ValueDef::Param { .. } => None,
    }
}

/// The instruction defining `value` in block `b`.
fn op_in(f: &Function, b: usize, value: ValueId) -> Option<(usize, &Op)> {
    let (xb, xi) = def_of(f, value)?;
    (xb.0 as usize == b).then(|| (xi, &f.block(xb).insts[xi].op))
}

/// How often `value` is used, by instructions and terminators.
fn uses(f: &Function, value: ValueId) -> usize {
    f.blocks
        .iter()
        .map(|block| {
            block
                .insts
                .iter()
                .flat_map(|i| &i.args)
                .filter(|&&a| a == value)
                .count()
                + block
                    .terminator
                    .operands()
                    .iter()
                    .filter(|&&a| a == value)
                    .count()
                + block
                    .terminator
                    .edges()
                    .iter()
                    .flat_map(|e| &e.args)
                    .filter(|&&a| a == value)
                    .count()
        })
        .sum()
}

/// Whether `b` ends returning from `MoveNext` with nothing more to do: it
/// returns, or leaves (maybe by a jump to an empty block leaving, as lifted
/// code shares one) to an empty block that returns.
fn leaves_quietly(f: &Function, b: BlockId) -> bool {
    let mut terminator = &f.block(b).terminator;
    if let Terminator::Jump(edge) = terminator {
        let next = through(f, edge.target);
        if !edge.args.is_empty() || !f.block(next).insts.is_empty() {
            return false;
        }
        terminator = &f.block(next).terminator;
    }
    match terminator {
        Terminator::Return(None) => true,
        Terminator::Leave(target) => {
            let end = f.block(through(f, *target));
            end.insts.is_empty() && matches!(end.terminator, Terminator::Return(None))
        }
        _ => false,
    }
}

/// Past blocks that only jump on (lifted IL branches to `br`s).
fn through(f: &Function, mut b: BlockId) -> BlockId {
    for _ in 0..8 {
        match &f.block(b).terminator {
            Terminator::Jump(edge)
                if f.block(b).insts.is_empty()
                    && f.block(b).params.is_empty()
                    && edge.args.is_empty() =>
            {
                b = edge.target
            }
            _ => break,
        }
    }
    b
}

/// The test of an await: `a.IsCompleted`, or (UniTask's inlined
/// `IsCompleted`, which is `Status != Pending`) `t.Status == 0` or
/// `t.Status` of the task `t` the awaiter was made from.
struct Guard {
    /// The IsCompleted or Status call.
    call: usize,
    /// The comparison of Status with 0 (Pending).
    compare: Option<usize>,
    /// Whether the tested value is true when the await has completed.
    true_when_completed: bool,
    /// The awaiter IsCompleted reads.
    awaiter: Option<u16>,
    /// The task local Status reads, and the UniTask type declaring Status.
    task: Option<(u16, (String, Vec<TypeSig>))>,
}

fn guard_of(
    f: &Function,
    b: usize,
    tested: ValueId,
    name_of: &dyn Fn(Token) -> String,
    method_owner: &dyn Fn(Token) -> Option<(String, Vec<TypeSig>)>,
    is_completed_is_status: &dyn Fn(Token) -> bool,
) -> Option<Guard> {
    let (at, op) = op_in(f, b, tested)?;
    if uses(f, tested) != 1 {
        return None;
    }
    let inst = &f.block(BlockId(b as u32)).insts[at];
    let (call, compare, true_when_completed) = match op {
        Op::Compare(CompareOp::Eq) => {
            let (ci, _) = op_in(f, b, inst.args[0])?;
            if constant(f, inst.args[1]) != Some(0) || uses(f, inst.args[0]) != 1 {
                return None;
            }
            (ci, Some(at), false)
        }
        Op::Call { .. } => (at, None, true),
        _ => return None,
    };
    let call_inst = &f.block(BlockId(b as u32)).insts[call];
    let Op::Call {
        kind: CallKind::Call,
        method,
    } = call_inst.op
    else {
        return None;
    };
    let [receiver] = call_inst.args.as_slice() else {
        return None;
    };
    let Some((_, Op::LdLocA(local))) = op_in(f, b, *receiver) else {
        return None;
    };
    let local = *local;
    match (name_of(method).as_str(), compare) {
        ("get_IsCompleted", None) => Some(Guard {
            call,
            compare,
            true_when_completed,
            awaiter: Some(local),
            task: None,
        }),
        ("get_Status", _) => {
            let owner = method_owner(method)?;
            // `Status == Pending` stands for `!awaiter.IsCompleted` only
            // where the build proves it does.
            if !matches!(
                owner.0.as_str(),
                "Cysharp.Threading.Tasks.UniTask" | "Cysharp.Threading.Tasks.UniTask`1"
            ) || !is_completed_is_status(method)
            {
                return None;
            }
            Some(Guard {
                call,
                compare,
                true_when_completed,
                awaiter: None,
                task: Some((local, owner)),
            })
        }
        _ => None,
    }
}

/// Checks that the awaiter made at `made` (from the struct `argument`
/// points at) holds the task the Status test at `tested` reads from the
/// local `task`: the argument is a copy of `task`, and between the copy
/// and the test nothing but copies and the awaiter's construction runs and
/// nothing sets `task`.
fn same_task(
    f: &Function,
    b: usize,
    argument: ValueId,
    made: usize,
    task: u16,
    tested: usize,
) -> Result<(), String> {
    let insts = &f.blocks[b].insts;
    let Some((ia, Op::LdLocA(copy))) = op_in(f, b, argument) else {
        return Err("UniTask awaiter of something other than a local".into());
    };
    let copy = *copy;
    // Where the value the awaiter is made of was read from `task`.
    let read = if copy == task {
        ia
    } else {
        let set = insts[..ia]
            .iter()
            .rposition(|i| matches!(i.op, Op::StLoc(n) if n == copy))
            .ok_or("UniTask awaiter of a task set in another block")?;
        let from = match op_in(f, b, insts[set].args[0]) {
            Some((iw, Op::LdObj(_))) => match op_in(f, b, insts[iw].args[0]) {
                Some((_, Op::LdLocA(n))) if *n == task => iw,
                _ => return Err("UniTask awaiter of another task".into()),
            },
            Some((iw, Op::LdLoc(n))) if *n == task => iw,
            _ => return Err("UniTask awaiter of another task".into()),
        };
        // The copy is not set or lent between its setting and the awaiter.
        for (k, inst) in insts.iter().enumerate().take(made).skip(set + 1) {
            if matches!(inst.op, Op::StLoc(n) if n == copy)
                || matches!(inst.op, Op::LdLocA(n) if n == copy) && k != ia
            {
                return Err("UniTask awaiter's task copy changes".into());
            }
        }
        from
    };
    let receiver = def_of(f, insts[tested].args[0]).map(|(_, i)| i);
    for (k, inst) in insts.iter().enumerate().take(tested).skip(read + 1) {
        if k == made {
            continue;
        }
        let pure = matches!(
            inst.op,
            Op::LdLoc(_) | Op::LdLocA(_) | Op::StLoc(_) | Op::LdObj(_) | Op::Const(_)
        );
        let sets_task = matches!(inst.op, Op::StLoc(n) if n == task)
            || matches!(inst.op, Op::LdLocA(n) if n == task) && Some(k) != receiver && k != ia;
        if !pure || sets_task {
            return Err("UniTask task changes between its awaiter and its Status".into());
        }
    }
    Ok(())
}

/// The state an await's suspension sets, checked to resume the await: the
/// suspension stores the awaiter `a` in an awaiter field and sets the
/// state, and the dispatch for that state reloads `a` from that field,
/// sets the state to -1 and goes on to `resume`.
fn resumes_here(
    f: &Function,
    suspend: BlockId,
    awaiter: u16,
    resume: BlockId,
    role_of: &dyn Fn(Token) -> Option<Role>,
    is_state: &dyn Fn(Token) -> bool,
) -> Result<i64, String> {
    let insts = &f.block(suspend).insts;
    let is_awaiter = |v: ValueId| match def_of(f, v) {
        Some((xb, xi)) => match &f.block(xb).insts[xi].op {
            Op::LdLoc(n) => *n == awaiter,
            Op::LdObj(_) => def_of(f, f.block(xb).insts[xi].args[0]).is_some_and(
                |(yb, yi)| matches!(f.block(yb).insts[yi].op, Op::LdLocA(n) if n == awaiter),
            ),
            _ => false,
        },
        None => false,
    };
    let mut state = None;
    let mut field = None;
    for inst in insts {
        let Op::StFld(t) = inst.op else { continue };
        if is_state(t) {
            let k = constant(f, inst.args[1]).filter(|&k| k >= 0);
            if state.is_some() || k.is_none() {
                return Err("suspension with an unknown state".into());
            }
            state = k;
        } else if role_of(t) == Some(Role::Awaiter) {
            if field.is_some() || !is_awaiter(inst.args[1]) {
                return Err("suspension storing another awaiter".into());
            }
            field = Some(t);
        }
    }
    let (Some(state), Some(field)) = (state, field) else {
        return Err("suspension without its state or awaiter".into());
    };
    let same_field = |t: Token| role_of(t) == Some(Role::Awaiter) && t == field;
    // Fields MoveNext never sets: reading them again on resuming gives what
    // they held when suspending.
    let stable = |t: Token| {
        !f.blocks
            .iter()
            .flat_map(|b| &b.insts)
            .any(|i| matches!(i.op, Op::StFld(u) | Op::LdFldA(u) if u == t))
    };
    let back =
        dispatch_resume(f, state, is_state, &stable).ok_or("suspended state not dispatched")?;
    let block = f.block(back);
    let mut reloaded = false;
    let mut running = false;
    let mut chosen: HashMap<u16, i64> = HashMap::default();
    for inst in &block.insts {
        match inst.op {
            Op::LdArg(0) | Op::LdLoc(_) | Op::LdLocA(_) | Op::Const(_) | Op::LdObj(_) => {}
            // `<>u__1 = default`: on the field, or through a local only
            // ever used for it.
            Op::InitObj(_) => {
                match def_of(f, inst.args[0]).map(|(xb, xi)| &f.block(xb).insts[xi].op) {
                    Some(Op::LdFldA(t)) if same_field(*t) => {}
                    Some(Op::LdLocA(n)) if clears_only(f, *n, role_of) => {}
                    _ => return Err("resumption clearing something else".into()),
                }
            }
            Op::LdFld(t) | Op::LdFldA(t) if same_field(t) => {}
            Op::StFld(t) if same_field(t) => {}
            Op::StFld(t) if is_state(t) && constant(f, inst.args[1]) == Some(-1) => running = true,
            Op::StLoc(n) if n == awaiter => {
                let from_field = match def_of(f, inst.args[0]) {
                    Some((xb, xi)) => match &f.block(xb).insts[xi].op {
                        Op::LdFld(t) => same_field(*t),
                        Op::LdObj(_) => def_of(f, f.block(xb).insts[xi].args[0]).is_some_and(
                            |(yb, yi)| matches!(f.block(yb).insts[yi].op, Op::LdFldA(t) if same_field(t)),
                        ),
                        _ => false,
                    },
                    None => false,
                };
                if !from_field || reloaded {
                    return Err("resumption reloading another awaiter".into());
                }
                reloaded = true;
            }
            // The state local, -1.
            Op::StLoc(_) if constant(f, inst.args[0]) == Some(-1) => {}
            // Which way the try statements on the way are entered.
            Op::StLoc(n) if let Some(k) = constant(f, inst.args[0]) => {
                chosen.insert(n, k);
            }
            _ => return Err("resumption doing more than reloading the awaiter".into()),
        }
    }
    let Terminator::Jump(edge) = &block.terminator else {
        return Err("resumption that does not go on".into());
    };
    if !reloaded || !running || !edge.args.is_empty() || !arrives(f, edge.target, &chosen, resume) {
        return Err("suspended state resumes elsewhere".into());
    }
    // An await that had completed goes on without them.
    if !chosen.is_empty() {
        let read = crate::specialise::read_from(f, resume);
        if chosen.keys().any(|n| read.contains(n)) {
            return Err("resumption setting what the method reads".into());
        }
    }
    Ok(state)
}

/// Whether the code from `from` only finds its way to `to`, by the values
/// of the locals in `chosen`. Code cannot jump into a try statement: to
/// resume inside one, lifted code enters it at its start and goes on by a
/// number set before.
fn arrives(f: &Function, from: BlockId, chosen: &HashMap<u16, i64>, to: BlockId) -> bool {
    let mut b = from;
    for _ in 0..64 {
        b = through(f, b);
        if b == to {
            return true;
        }
        let block = f.block(b);
        let mut known: HashMap<ValueId, i64> = HashMap::default();
        for inst in &block.insts {
            let value = match inst.op {
                Op::LdLoc(n) => chosen.get(&n).copied(),
                Op::Const(Constant::I4(v)) => Some(v as i64),
                Op::Compare(_) | Op::Binary(_) => {
                    crate::specialise::fold(&inst.op, &inst.args, &known)
                }
                _ => return false,
            };
            if let (Some(value), Some(result)) = (value, inst.result) {
                known.insert(result, value);
            }
        }
        let next = match &block.terminator {
            Terminator::Jump(e) => Some(e),
            Terminator::Switch {
                value,
                targets,
                default,
            } => known.get(value).map(|&v| {
                usize::try_from(v)
                    .ok()
                    .and_then(|v| targets.get(v))
                    .unwrap_or(default)
            }),
            Terminator::Branch {
                condition,
                operands,
                taken,
                fallthrough,
            } => crate::specialise::holds(*condition, operands, &known)
                .map(|yes| if yes { taken } else { fallthrough }),
            _ => None,
        };
        match next {
            Some(e) if e.args.is_empty() => b = e.target,
            _ => return false,
        }
    }
    false
}

/// Whether the local `n` only ever is cleared and stored in awaiter fields.
fn clears_only(f: &Function, n: u16, role_of: &dyn Fn(Token) -> Option<Role>) -> bool {
    f.blocks
        .iter()
        .flat_map(|b| &b.insts)
        .all(|inst| match inst.op {
            Op::StLoc(m) => m != n,
            Op::LdLocA(m) if m == n => inst.result.is_some_and(|r| {
                f.blocks
                    .iter()
                    .flat_map(|b| &b.insts)
                    .filter(|i| i.args.contains(&r))
                    .all(|i| matches!(i.op, Op::InitObj(_)))
            }),
            Op::LdLoc(m) if m == n => inst.result.is_some_and(|r| {
                f.blocks
                    .iter()
                    .flat_map(|b| &b.insts)
                    .filter(|i| i.args.contains(&r))
                    .all(|i| matches!(i.op, Op::StFld(t) if role_of(t) == Some(Role::Awaiter)))
                    && f.blocks
                        .iter()
                        .all(|b| !b.terminator.operands().contains(&r))
            }),
            _ => true,
        })
}

/// Joins a block that only jumps to a block with no other predecessor in
/// the same region (lifted IL keeps each step in its own block).
fn fuse_chains(f: &mut Function) {
    loop {
        let mut preds = vec![0usize; f.blocks.len()];
        for block in &f.blocks {
            for s in block.terminator.successors() {
                preds[s.0 as usize] += 1;
            }
        }
        let mut fused = false;
        for a in 0..f.blocks.len() {
            let Terminator::Jump(edge) = &f.blocks[a].terminator else {
                continue;
            };
            let t = edge.target.0 as usize;
            // (Block 0 stays the entry the dispatch starts from.)
            if t == a
                || a == 0
                || t == 0
                || preds[t] != 1
                || !edge.args.is_empty()
                || !f.blocks[t].params.is_empty()
                || f.blocks[a].region != f.blocks[t].region
            {
                continue;
            }
            let start = f.blocks[t].il_start;
            if f.regions.iter().any(|r| r.start == start || r.end == start) {
                continue;
            }
            let moved = std::mem::take(&mut f.blocks[t].insts);
            let terminator =
                std::mem::replace(&mut f.blocks[t].terminator, Terminator::Return(None));
            f.blocks[a].insts.extend(moved);
            f.blocks[a].terminator = terminator;
            f.blocks[a].il_end = f.blocks[t].il_end;
            fused = true;
            break;
        }
        if !fused {
            break;
        }
    }
    redefine(f);
}

fn state_machine_arg(f: &Function, value: Option<ValueId>) -> bool {
    value.is_some_and(|v| {
        matches!(f.value(v).def, ValueDef::Inst { block, index }
            if matches!(f.block(block).insts[index as usize].op, Op::LdArg(0)))
    })
}

/// The integers values always are: constants and arithmetic on them.
fn constants(f: &Function) -> HashMap<ValueId, i64> {
    let mut known: HashMap<ValueId, i64> = HashMap::default();
    for block in &f.blocks {
        for inst in &block.insts {
            let Some(result) = inst.result else { continue };
            let arg = |i: usize| inst.args.get(i).and_then(|a| known.get(a)).copied();
            let value = match &inst.op {
                Op::Const(Constant::I4(v)) => Some(*v as i64),
                Op::Binary(BinaryOp::Add) => arg(0).zip(arg(1)).map(|(a, b)| a + b),
                Op::Binary(BinaryOp::Sub) => arg(0).zip(arg(1)).map(|(a, b)| a - b),
                Op::Compare(op) => arg(0).zip(arg(1)).map(|(a, b)| {
                    let yes = match op {
                        CompareOp::Eq => a == b,
                        CompareOp::Gt => a > b,
                        CompareOp::Lt => a < b,
                        CompareOp::GtUn => (a as u32) > (b as u32),
                        CompareOp::LtUn => (a as u32) < (b as u32),
                    };
                    yes as i64
                }),
                _ => None,
            };
            if let Some(value) = value {
                known.insert(result, value);
            }
        }
    }
    known
}

/// The numbers lifted code enters a try statement by (see [`arrives`]):
/// locals of `MoveNext`, the first `own`, only ever set to constants and
/// switched on. Those that resumed an await are never set now, and their
/// cases go.
fn fold_selectors(f: &mut Function, own: usize) {
    for _ in 0..4 {
        let live = reachable(f);
        for (b, live) in live.iter().enumerate() {
            if !live {
                f.blocks[b].insts.clear();
                f.blocks[b].terminator = Terminator::Return(None);
            }
        }
        // What each is set to, all starting as 0.
        let mut set: Vec<Option<HashSet<i64>>> = vec![Some(HashSet::from_iter([0])); own];
        for block in &f.blocks {
            for inst in &block.insts {
                match inst.op {
                    Op::StLoc(n) if (n as usize) < own => {
                        match (constant(f, inst.args[0]), &mut set[n as usize]) {
                            (Some(k), Some(set)) => {
                                set.insert(k);
                            }
                            (_, set) => *set = None,
                        }
                    }
                    Op::LdLocA(n) if (n as usize) < own => set[n as usize] = None,
                    _ => {}
                }
            }
        }
        let mut changed = false;
        for b in 0..f.blocks.len() {
            let Terminator::Switch { value, .. } = f.blocks[b].terminator else {
                continue;
            };
            let Some((_, Op::LdLoc(n))) = op_in(f, b, value) else {
                continue;
            };
            let Some(Some(values)) = set.get(*n as usize) else {
                continue;
            };
            let Terminator::Switch {
                targets, default, ..
            } = &mut f.blocks[b].terminator
            else {
                unreachable!("matched a switch")
            };
            for (case, target) in targets.iter_mut().enumerate() {
                if !values.contains(&(case as i64)) && target != default {
                    *target = default.clone();
                    changed = true;
                }
            }
            // One way left: no switch.
            let mut ways = values.iter().map(|&v| {
                usize::try_from(v)
                    .ok()
                    .and_then(|v| targets.get(v))
                    .unwrap_or(default)
            });
            let first = ways.next().cloned();
            if let Some(first) = first.filter(|first| ways.all(|w| w == first)) {
                f.blocks[b].terminator = Terminator::Jump(first);
                changed = true;
            }
        }
        if !changed {
            break;
        }
        prune(f);
        redefine(f);
    }
}

/// A branch or switch on constants goes the one way it can.
fn fold_constant_branches(f: &mut Function) {
    let known = constants(f);
    for b in 0..f.blocks.len() {
        if let Terminator::Switch {
            value,
            targets,
            default,
        } = f.blocks[b].terminator.clone()
            && let Some(&v) = known.get(&value)
        {
            let edge = if v >= 0 && (v as usize) < targets.len() {
                targets[v as usize].clone()
            } else {
                default
            };
            f.blocks[b].terminator = Terminator::Jump(edge);
            continue;
        }
        let Terminator::Branch {
            condition,
            operands,
            taken,
            fallthrough,
        } = f.blocks[b].terminator.clone()
        else {
            continue;
        };
        let values: Option<Vec<i64>> = operands.iter().map(|o| known.get(o).copied()).collect();
        let Some(values) = values else { continue };
        let a = values[0];
        let c = values.get(1).copied().unwrap_or(0);
        let yes = match condition {
            Condition::True => a != 0,
            Condition::False => a == 0,
            Condition::Eq => a == c,
            Condition::NeUn => a != c,
            Condition::Ge => a >= c,
            Condition::Gt => a > c,
            Condition::Le => a <= c,
            Condition::Lt => a < c,
            Condition::GeUn => (a as u32) >= (c as u32),
            Condition::GtUn => (a as u32) > (c as u32),
            Condition::LeUn => (a as u32) <= (c as u32),
            Condition::LtUn => (a as u32) < (c as u32),
        };
        let edge = if yes { taken } else { fallthrough };
        f.blocks[b].terminator = Terminator::Jump(edge);
    }
    prune(f);
    redefine(f);
}

#[cfg(test)]
mod tests {
    use super::*;
    use fathom_cil::sig::Primitive;

    fn i4() -> Ty {
        Ty::exact(StackKind::I4, TypeSig::Primitive(Primitive::I4))
    }

    fn to(b: u32) -> Edge {
        Edge {
            target: BlockId(b),
            args: Vec::new(),
        }
    }

    /// A function of blocks that each set or read local 0, or do nothing.
    enum Does {
        Set(i32, u32),
        Switch(Vec<u32>, u32),
        End,
    }

    fn function(blocks: Vec<Does>) -> Function {
        let mut f = Function {
            method: Token(0x0600_0001),
            args: Vec::new(),
            locals: vec![i4()],
            init_locals: true,
            ret: None,
            blocks: Vec::new(),
            values: Vec::new(),
            regions: Vec::new(),
            max_stack: 2,
            unreachable_bytes: 0,
            diagnostics: Vec::new(),
        };
        for (b, does) in blocks.into_iter().enumerate() {
            let value = ValueId(f.values.len() as u32);
            let inst = |op, args, result| Inst {
                il_offset: 0,
                op,
                args,
                result,
                prefixes: Default::default(),
            };
            let (insts, terminator) = match does {
                Does::Set(n, next) => (
                    vec![
                        inst(Op::Const(Constant::I4(n)), vec![], Some(value)),
                        inst(Op::StLoc(0), vec![value], None),
                    ],
                    Terminator::Jump(to(next)),
                ),
                Does::Switch(targets, default) => (
                    vec![inst(Op::LdLoc(0), vec![], Some(value))],
                    Terminator::Switch {
                        value,
                        targets: targets.into_iter().map(to).collect(),
                        default: to(default),
                    },
                ),
                Does::End => (vec![], Terminator::Return(None)),
            };
            if !insts.is_empty() {
                f.values.push(Value {
                    ty: i4(),
                    def: ValueDef::Inst {
                        block: BlockId(b as u32),
                        index: 0,
                    },
                });
            }
            f.blocks.push(Block {
                il_start: b as u32 * 0x10,
                il_end: b as u32 * 0x10 + 0x10,
                region: None,
                params: Vec::new(),
                insts,
                terminator,
            });
        }
        f
    }

    /// The number set before a try statement picks where in it to go on.
    #[test]
    fn a_resumption_arrives_by_the_number_it_set() {
        let f = function(vec![Does::Switch(vec![1, 2], 1), Does::End, Does::End]);
        let chosen = |n| HashMap::from_iter([(0u16, n)]);
        assert!(arrives(&f, BlockId(0), &chosen(1), BlockId(2)));
        assert!(!arrives(&f, BlockId(0), &chosen(0), BlockId(2)));
        // Nothing known of the number: nothing proven.
        assert!(!arrives(&f, BlockId(0), &HashMap::default(), BlockId(2)));
    }

    #[test]
    fn a_number_set_one_way_leaves_no_switch() {
        let mut f = function(vec![
            Does::Set(0, 1),
            Does::Switch(vec![2, 3], 2),
            Does::End,
            Does::End,
        ]);
        fold_selectors(&mut f, 1);
        assert!(
            f.blocks
                .iter()
                .all(|b| !matches!(b.terminator, Terminator::Switch { .. }))
        );
    }

    #[test]
    fn a_number_set_two_ways_keeps_its_switch() {
        let mut f = function(vec![
            Does::Set(1, 1),
            Does::Switch(vec![2, 3], 2),
            Does::End,
            Does::End,
        ]);
        // A local starts as 0: both cases may be meant.
        fold_selectors(&mut f, 1);
        assert!(
            f.blocks
                .iter()
                .any(|b| matches!(b.terminator, Terminator::Switch { .. }))
        );
    }
}
