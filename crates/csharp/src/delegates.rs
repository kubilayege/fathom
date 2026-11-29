//! Cached delegates.
//!
//! C# compilers keep the delegate for a lambda that captures nothing in a
//! static field and create it on first use:
//!
//! ```text
//! ldsfld <>9__0_0; dup; brtrue L; pop
//! ldsfld <>9; ldftn <M>b__0_0; newobj D::.ctor; dup; stsfld <>9__0_0
//! L: ...
//! ```
//!
//! Written as it is, that is a conditional around the lambda. This pass
//! rewrites it to create the delegate every time, which C# then writes as
//! the lambda expression it was. Only delegate identity changes (a new
//! instance per evaluation), which the C# compiler's own caching restores
//! when the output is compiled.

use fathom_cil::Token;
use fathom_cil::ir::*;

/// The function without cached-delegate checks, or None when it has none.
/// `is_cache` tells whether a field token is a compiler's delegate cache.
pub fn uncache(function: &Function, is_cache: &dyn Fn(Token) -> bool) -> Option<Function> {
    let mut out: Option<Function> = None;
    for x in 0..function.blocks.len() {
        let current = out.as_ref().unwrap_or(function);
        let Some(rewrite) = pattern(current, BlockId(x as u32), is_cache) else {
            continue;
        };
        let target = out.get_or_insert_with(|| function.clone());
        apply(target, rewrite);
    }
    out
}

struct Rewrite {
    test: BlockId,
    create: BlockId,
    join: BlockId,
    created: ValueId,
}

fn pattern(function: &Function, x: BlockId, is_cache: &dyn Fn(Token) -> bool) -> Option<Rewrite> {
    let block = function.block(x);
    let load = block.insts.last()?;
    let Op::LdSFld(cache) = load.op else {
        return None;
    };
    let cached = load.result?;
    if !is_cache(cache) {
        return None;
    }
    let Terminator::Branch {
        condition,
        operands,
        taken,
        fallthrough,
    } = &block.terminator
    else {
        return None;
    };
    if operands.as_slice() != [cached] {
        return None;
    }
    let (join, create) = match condition {
        Condition::True => (taken, fallthrough),
        Condition::False => (fallthrough, taken),
        _ => return None,
    };
    if join.args.last() != Some(&cached) || create.args.last() != Some(&cached) {
        return None;
    }
    let y = function.block(create.target);
    let preds = function
        .blocks
        .iter()
        .filter(|b| b.terminator.successors().contains(&create.target))
        .count();
    if preds != 1 || y.region != block.region {
        return None;
    }
    // [ldsfld <>9 | ldnull]? ldftn newobj stsfld
    let (store, creation) = y.insts.split_last()?;
    let Op::StSFld(stored) = store.op else {
        return None;
    };
    if stored != cache {
        return None;
    }
    let newobj = creation.last()?;
    let created = newobj.result?;
    if !matches!(
        newobj.op,
        Op::Call {
            kind: CallKind::NewObj,
            ..
        }
    ) || store.args.as_slice() != [created]
        || !creation.iter().any(|i| matches!(i.op, Op::LdFtn(_)))
        || creation.iter().any(|i| {
            !matches!(
                i.op,
                Op::LdSFld(_)
                    | Op::Const(Constant::Null)
                    | Op::LdFtn(_)
                    | Op::Call {
                        kind: CallKind::NewObj,
                        ..
                    }
            )
        })
    {
        return None;
    }
    let Terminator::Jump(next) = &y.terminator else {
        return None;
    };
    // The join gets the stack as it was, with the new delegate on top.
    let passed = &y.params[..y.params.len().checked_sub(1)?];
    if next.target != join.target
        || next.args.last() != Some(&created)
        || next.args[..next.args.len() - 1] != *passed
        || join.args.len() != next.args.len()
    {
        return None;
    }
    Some(Rewrite {
        test: x,
        create: create.target,
        join: join.target,
        created,
    })
}

fn apply(function: &mut Function, rewrite: Rewrite) {
    let creation: Vec<Inst> = {
        let y = function.block(rewrite.create);
        y.insts[..y.insts.len() - 1].to_vec()
    };
    let x = rewrite.test;
    let block = &mut function.blocks[x.0 as usize];
    block.insts.pop();
    let base = block.insts.len();
    let Terminator::Branch {
        taken, fallthrough, ..
    } = &block.terminator
    else {
        unreachable!("matched a branch")
    };
    let join = if taken.target == rewrite.join {
        taken.clone()
    } else {
        fallthrough.clone()
    };
    let mut args = join.args;
    *args.last_mut().expect("checked") = rewrite.created;
    block.insts.extend(creation.iter().cloned());
    block.terminator = Terminator::Jump(Edge {
        target: rewrite.join,
        args,
    });
    for (offset, inst) in creation.iter().enumerate() {
        if let Some(result) = inst.result {
            function.values[result.0 as usize].def = ValueDef::Inst {
                block: x,
                index: (base + offset) as u32,
            };
        }
    }
    // The creation block is no longer reached; it now just passes its
    // stack on, so it still reads as valid code if written.
    let y = &mut function.blocks[rewrite.create.0 as usize];
    y.insts.clear();
    y.terminator = Terminator::Jump(Edge {
        target: rewrite.join,
        args: y.params.clone(),
    });
}
