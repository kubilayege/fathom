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

use crate::iterators::{dispatch, forward_this, prune, reachable, redefine};
use fathom_cil::Token;
use fathom_cil::ir::*;
use std::collections::{HashMap, HashSet};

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
    let mut roles: HashMap<u32, Role> = HashMap::new();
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
    // `a.GetResult()`.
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
        let [completed] = operands.as_slice() else {
            continue;
        };
        let Some((cb, ci)) = def(&f, *completed) else {
            continue;
        };
        if cb.0 as usize != b {
            continue;
        }
        let Op::Call { method, .. } = f.blocks[b].insts[ci].op else {
            continue;
        };
        if name_of(method) != "get_IsCompleted" {
            continue;
        }
        let (resume, suspend) = match condition {
            Condition::True => (taken.target, fallthrough.target),
            Condition::False => (fallthrough.target, taken.target),
            _ => continue,
        };
        // The suspension stores the awaiter and leaves.
        let suspends = f.block(suspend).insts.iter().any(|i| {
            matches!(i.op, Op::Call { method, .. }
                if name_of(method).starts_with("Await") && name_of(method).ends_with("OnCompleted"))
        }) && matches!(
            f.block(suspend).terminator,
            Terminator::Leave(_) | Terminator::Return(None)
        );
        if !suspends {
            continue;
        }
        // The awaiter: `ldloca a` given to IsCompleted.
        let receiver = f.blocks[b].insts[ci].args[0];
        let Some((rb, ri)) = def(&f, receiver) else {
            return Err("awaiter that is not a local".into());
        };
        let Op::LdLocA(awaiter) = f.block(rb).insts[ri].op else {
            return Err("awaiter that is not a local".into());
        };
        // `a = e.GetAwaiter()` earlier in this block.
        let store = f.blocks[b]
            .insts
            .iter()
            .rposition(|i| matches!(i.op, Op::StLoc(n) if n == awaiter))
            .ok_or("awaiter got in another block")?;
        let got = f.blocks[b].insts[store].args[0];
        let Some((gb, gi)) = def(&f, got) else {
            return Err("awaiter that is not a call".into());
        };
        let get = f.block(gb).insts[gi].clone();
        let Op::Call {
            method: get_method, ..
        } = get.op
        else {
            return Err("awaiter that is not a call".into());
        };
        if name_of(get_method) != "GetAwaiter" || gb.0 as usize != b {
            return Err("awaiter from something other than GetAwaiter".into());
        }
        // The awaitable: the call's argument, or the local whose address
        // a struct awaitable's GetAwaiter takes.
        let awaitable = *get.args.first().ok_or("GetAwaiter without an awaitable")?;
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
            } else if index == store || index == ci {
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

    // `SetResult(x)` ends the method with `return x`.
    for b in 0..f.blocks.len() {
        let Some(at) = f.blocks[b].insts.iter().position(
            |i| matches!(i.op, Op::Call { method, .. } if name_of(method) == "SetResult"),
        ) else {
            continue;
        };
        let args = f.blocks[b].insts[at].args.clone();
        f.blocks[b].insts.truncate(at);
        f.blocks[b].terminator = Terminator::Return(args.get(1).copied());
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
    let state_locals: HashSet<u16> = f
        .block(BlockId(0))
        .insts
        .iter()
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

    // Field accesses on the state machine become variables.
    let machine = crate::iterators::state_machine_values(&mut f);
    redefine(&mut f);
    let state_machine = |value: ValueId| machine.contains(&value);
    let mut removed: HashSet<ValueId> = HashSet::new();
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
    f.args = setup.args.clone();
    f.ret = None;
    Ok(f)
}

/// Whether a `leave` from `region` exits only the removed regions.
fn leaves_only(regions: &[Region], region: Option<RegionId>, removed: &[usize]) -> bool {
    match region {
        None => true,
        Some(id) => {
            removed.contains(&(id.0 as usize))
                && leaves_only(regions, regions[id.0 as usize].parent, removed)
        }
    }
}

/// The regions without `removed`; their blocks belong to the parents.
fn remove_regions(f: &mut Function, removed: &[usize]) {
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

fn state_machine_arg(f: &Function, value: Option<ValueId>) -> bool {
    value.is_some_and(|v| {
        matches!(f.value(v).def, ValueDef::Inst { block, index }
            if matches!(f.block(block).insts[index as usize].op, Op::LdArg(0)))
    })
}

/// The integers values always are: constants and arithmetic on them.
fn constants(f: &Function) -> HashMap<ValueId, i64> {
    let mut known: HashMap<ValueId, i64> = HashMap::new();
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
