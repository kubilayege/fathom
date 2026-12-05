//! Branches that go nowhere, and stores nothing reads.
//!
//! A branch whose two edges reach the same block, through blocks that only
//! jump on, does the same thing whichever way it goes: only computing its
//! condition can matter. IL2CPP's lifter leaves such branches where it drops
//! a check and keeps the test in front of it (the null test before an array
//! store's covariance check), and C# would print them as `if (x != null) { }`.
//! When the condition is computed only from constants, arguments and locals
//! by operations that cannot throw, and nothing else reads those values, the
//! branch becomes a jump and the condition goes.

use fathom_cil::Token;
use fathom_cil::det::HashSet;
use fathom_cil::ir::*;

/// The function without such branches, or None when it has none.
pub fn drop_empty(f: &Function) -> Option<Function> {
    let mut uses = vec![0u32; f.values.len()];
    for block in &f.blocks {
        for inst in &block.insts {
            for arg in &inst.args {
                uses[arg.0 as usize] += 1;
            }
        }
        for value in block.terminator.operands() {
            uses[value.0 as usize] += 1;
        }
        for edge in block.terminator.edges() {
            for arg in &edge.args {
                uses[arg.0 as usize] += 1;
            }
        }
    }
    // Where a jump-only chain of blocks starting at `b` ends.
    let follow = |mut b: BlockId| -> BlockId {
        for _ in 0..16 {
            let block = f.block(b);
            if !block.insts.is_empty() || !block.params.is_empty() {
                break;
            }
            match &block.terminator {
                Terminator::Jump(e) if e.args.is_empty() => b = e.target,
                _ => break,
            }
        }
        b
    };
    let mut out = f.clone();
    let mut removed: HashSet<(usize, usize)> = HashSet::default();
    let mut changed = false;
    for (b, block) in f.blocks.iter().enumerate() {
        let Terminator::Branch {
            operands,
            taken,
            fallthrough,
            ..
        } = &block.terminator
        else {
            continue;
        };
        if !taken.args.is_empty()
            || !fallthrough.args.is_empty()
            || follow(taken.target) != follow(fallthrough.target)
        {
            continue;
        }
        // The instructions computing the condition, all in this block.
        let mut tree = Vec::new();
        let mut work = operands.clone();
        let mut pure = true;
        while let Some(value) = work.pop() {
            let ValueDef::Inst { block: at, index } = f.value(value).def else {
                pure = false;
                break;
            };
            let inst = &block.insts.get(index as usize);
            match inst {
                Some(inst)
                    if at.0 as usize == b
                        && uses[value.0 as usize] == 1
                        && inst.result == Some(value)
                        && cannot_throw(f, inst) =>
                {
                    tree.push(index as usize);
                    work.extend(inst.args.iter().copied());
                }
                _ => {
                    pure = false;
                    break;
                }
            }
        }
        if !pure {
            continue;
        }
        removed.extend(tree.into_iter().map(|i| (b, i)));
        changed = true;
        out.blocks[b].terminator = Terminator::Jump(Edge {
            target: taken.target,
            args: Vec::new(),
        });
    }
    if !changed {
        return None;
    }
    for (b, block) in out.blocks.iter_mut().enumerate() {
        let mut index = 0;
        block.insts.retain(|_| {
            let keep = !removed.contains(&(b, index));
            index += 1;
            keep
        });
    }
    redefine(&mut out);
    Some(out)
}

/// The function without stores to locals no instruction reads or takes
/// the address of, or None when it has none. Native code computes values
/// it then drops (the unused half of a register holding a packed pair);
/// lifted, each is a local set and never read. A store goes when the value
/// it stores is computed in its block, used nowhere else, by instructions
/// that cannot throw (`pure_call` names calls that cannot either, such as
/// `BitConverter.SingleToInt32Bits`). Pinned locals keep their stores: a
/// store pins.
pub fn drop_dead_stores(f: &Function, pure_call: &dyn Fn(Token) -> bool) -> Option<Function> {
    let mut read: HashSet<u16> = HashSet::default();
    let mut uses = vec![0u32; f.values.len()];
    for block in &f.blocks {
        for inst in &block.insts {
            if let Op::LdLoc(n) | Op::LdLocA(n) = inst.op {
                read.insert(n);
            }
            for arg in &inst.args {
                uses[arg.0 as usize] += 1;
            }
        }
        for value in block.terminator.operands() {
            uses[value.0 as usize] += 1;
        }
        for edge in block.terminator.edges() {
            for arg in &edge.args {
                uses[arg.0 as usize] += 1;
            }
        }
    }
    let dead = |n: u16| {
        !read.contains(&n)
            && f.locals
                .get(n as usize)
                .is_some_and(|l| !l.sig.as_ref().is_some_and(fathom_cil::import::is_pinned))
    };
    let mut removed: HashSet<(usize, usize)> = HashSet::default();
    for (b, block) in f.blocks.iter().enumerate() {
        for (i, inst) in block.insts.iter().enumerate() {
            let Op::StLoc(n) = inst.op else { continue };
            if !dead(n) {
                continue;
            }
            let mut tree = vec![i];
            let mut work = inst.args.clone();
            let mut pure = true;
            while let Some(value) = work.pop() {
                let ValueDef::Inst { block: at, index } = f.value(value).def else {
                    pure = false;
                    break;
                };
                match block.insts.get(index as usize) {
                    Some(def)
                        if at.0 as usize == b
                            && uses[value.0 as usize] == 1
                            && def.result == Some(value)
                            && (cannot_throw(f, def)
                                || matches!(def.op, Op::Call { method, .. } if pure_call(method))) =>
                    {
                        tree.push(index as usize);
                        work.extend(def.args.iter().copied());
                    }
                    _ => {
                        pure = false;
                        break;
                    }
                }
            }
            if pure {
                removed.extend(tree.into_iter().map(|i| (b, i)));
            }
        }
    }
    if removed.is_empty() {
        return None;
    }
    let mut out = f.clone();
    for (b, block) in out.blocks.iter_mut().enumerate() {
        let mut index = 0;
        block.insts.retain(|_| {
            let keep = !removed.contains(&(b, index));
            index += 1;
            keep
        });
    }
    redefine(&mut out);
    Some(out)
}

/// The instruction reads only its operands, writes nothing and cannot throw.
/// A field is read so only off the address of a local or an argument (a
/// struct in a variable), never off an object that could be null.
fn cannot_throw(f: &Function, inst: &Inst) -> bool {
    use BinaryOp::*;
    match &inst.op {
        Op::Const(_) | Op::LdArg(_) | Op::LdLoc(_) | Op::Compare(_) | Op::Unary(_) => true,
        Op::LdArgA(_) | Op::LdLocA(_) | Op::IsInst(_) => true,
        Op::LdFld(_) => inst.args.first().is_some_and(|&object| {
            let ValueDef::Inst { block, index } = f.value(object).def else {
                return false;
            };
            f.block(block).insts.get(index as usize).is_some_and(|i| {
                i.result == Some(object) && matches!(i.op, Op::LdLocA(_) | Op::LdArgA(_))
            })
        }),
        Op::Binary(op) => matches!(op, Add | Sub | Mul | And | Or | Xor | Shl | Shr | ShrUn),
        Op::Conv { overflow, .. } => !overflow,
        _ => false,
    }
}

fn redefine(f: &mut Function) {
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

#[cfg(test)]
mod tests {
    use super::*;
    use fathom_cil::Token;

    fn value(f: &mut Function, block: u32, index: u32) -> ValueId {
        f.values.push(Value {
            ty: Ty::kind(StackKind::Ref),
            def: ValueDef::Inst {
                block: BlockId(block),
                index,
            },
        });
        ValueId(f.values.len() as u32 - 1)
    }

    fn inst(op: Op, args: Vec<ValueId>, result: Option<ValueId>) -> Inst {
        Inst {
            il_offset: 0,
            op,
            args,
            result,
            prefixes: Default::default(),
        }
    }

    fn jump(target: u32) -> Terminator {
        Terminator::Jump(Edge {
            target: BlockId(target),
            args: Vec::new(),
        })
    }

    /// `ldarg.1; ldnull; ceq; brfalse` with both arms jumping to block 3,
    /// whose test reads `test` (an argument or a call's result).
    fn function(test: Op) -> Function {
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
        let x = value(&mut f, 0, 0);
        let null = value(&mut f, 0, 1);
        let eq = value(&mut f, 0, 2);
        let block = |insts, terminator| Block {
            il_start: 0,
            il_end: 0,
            region: None,
            params: Vec::new(),
            insts,
            terminator,
        };
        f.blocks = vec![
            block(
                vec![
                    inst(test, Vec::new(), Some(x)),
                    inst(Op::Const(Constant::Null), Vec::new(), Some(null)),
                    inst(Op::Compare(CompareOp::Eq), vec![x, null], Some(eq)),
                ],
                Terminator::Branch {
                    condition: Condition::False,
                    operands: vec![eq],
                    taken: Edge {
                        target: BlockId(1),
                        args: Vec::new(),
                    },
                    fallthrough: Edge {
                        target: BlockId(2),
                        args: Vec::new(),
                    },
                },
            ),
            block(Vec::new(), jump(3)),
            block(Vec::new(), jump(3)),
            block(Vec::new(), Terminator::Return(None)),
        ];
        f
    }

    #[test]
    fn pure_test_of_a_branch_to_one_place_goes() {
        let dropped = drop_empty(&function(Op::LdArg(1))).expect("dropped");
        assert!(dropped.blocks[0].insts.is_empty());
        assert_eq!(dropped.blocks[0].terminator, jump(1));
        // A call's result keeps the branch: the call must still run.
        let call = Op::Call {
            kind: CallKind::Call,
            method: Token(0x0600_0002),
        };
        assert!(drop_empty(&function(call)).is_none());
    }

    #[test]
    fn stores_nothing_reads_go() {
        // l0 = arg0 * 8L; never read. l1 = arg0; read by the return.
        let mut f = function(Op::LdArg(1));
        f.locals = vec![Ty::kind(StackKind::I8), Ty::kind(StackKind::I8)];
        let mut next = |f: &mut Function, index: u32| value(f, 3, index);
        let (a, k, m) = (next(&mut f, 0), next(&mut f, 1), next(&mut f, 2));
        let (b, c) = (next(&mut f, 4), next(&mut f, 6));
        f.blocks[3].insts = vec![
            inst(Op::LdArg(0), Vec::new(), Some(a)),
            inst(Op::Const(Constant::I8(8)), Vec::new(), Some(k)),
            inst(Op::Binary(BinaryOp::Mul), vec![a, k], Some(m)),
            inst(Op::StLoc(0), vec![m], None),
            inst(Op::LdArg(0), Vec::new(), Some(b)),
            inst(Op::StLoc(1), vec![b], None),
            inst(Op::LdLoc(1), Vec::new(), Some(c)),
        ];
        f.blocks[3].terminator = Terminator::Return(Some(c));
        let out = drop_dead_stores(&f, &|_| false).expect("dropped");
        let ops: Vec<&Op> = out.blocks[3].insts.iter().map(|i| &i.op).collect();
        assert_eq!(ops, [&Op::LdArg(0), &Op::StLoc(1), &Op::LdLoc(1)]);
        // A store whose value calls stays.
        f.blocks[3].insts[2].op = Op::Call {
            kind: CallKind::Call,
            method: Token(0x0600_0003),
        };
        assert!(drop_dead_stores(&f, &|_| false).is_none());
    }
}
