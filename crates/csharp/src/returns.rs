//! Returns through a local.
//!
//! IL cannot return from inside a protected region, so `return x;` in a try
//! block (a `foreach` or `using` body, say) stores x in a local and leaves
//! to a shared `ldloc; ret` after the region. Written as it is, that is an
//! assignment and a goto to a label before `return local;`. This pass makes
//! each block that sets the local and goes there return the value itself,
//! which C# allows inside try blocks and which runs the finally blocks the
//! same way.

use fathom_cil::det::HashSet;
use fathom_cil::ir::*;

/// The function with direct returns, or None when nothing changed.
pub fn direct(f: &Function) -> Option<Function> {
    // Where a pinned local ends its pin is found by where the code goes;
    // leave such bodies as they are, and references, whose locals keep
    // the type a returned address needs.
    if f.ret.as_ref().is_some_and(|r| r.kind == StackKind::ByRef)
        || f.locals
            .iter()
            .any(|l| l.sig.as_ref().is_some_and(fathom_cil::import::is_pinned))
    {
        return None;
    }
    // `ldloc n; ret` blocks, by the local they return.
    let returns: Vec<(usize, u16)> = f
        .blocks
        .iter()
        .enumerate()
        .filter_map(|(b, block)| {
            let [load] = block.insts.as_slice() else {
                return None;
            };
            let Op::LdLoc(n) = load.op else { return None };
            (block.params.is_empty()
                && load.result.is_some()
                && block.terminator == Terminator::Return(load.result))
            .then_some((b, n))
        })
        .collect();
    if returns.is_empty() {
        return None;
    }
    let follow = |mut b: BlockId| -> BlockId {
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
    let in_handler = |block: &Block| {
        let mut region = block.region;
        while let Some(id) = region {
            let info = &f.regions[id.0 as usize];
            if !matches!(info.kind, RegionKind::Try | RegionKind::Pinned) {
                return true;
            }
            region = info.parent;
        }
        false
    };
    // A handler that touches the local could change it after the store.
    let touched: HashSet<u16> = f
        .blocks
        .iter()
        .filter(|b| in_handler(b))
        .flat_map(|b| &b.insts)
        .filter_map(|i| match i.op {
            Op::LdLoc(n) | Op::StLoc(n) | Op::LdLocA(n) => Some(n),
            _ => None,
        })
        .collect();
    let mut out = f.clone();
    let mut redirected: HashSet<u16> = HashSet::default();
    let mut changed = false;
    for b in 0..f.blocks.len() {
        let target = match &f.blocks[b].terminator {
            Terminator::Jump(e) if e.args.is_empty() => e.target,
            Terminator::Leave(t) => *t,
            _ => continue,
        };
        let end = follow(target).0 as usize;
        let Some(&(_, local)) = returns.iter().find(|(r, _)| *r == end) else {
            continue;
        };
        if end == b || touched.contains(&local) || in_handler(&f.blocks[b]) {
            continue;
        }
        let block = &f.blocks[b];
        let Some(at) = block
            .insts
            .iter()
            .rposition(|i| matches!(i.op, Op::StLoc(n) if n == local))
        else {
            continue;
        };
        // Nothing after the store may read the local or take its address.
        if block.insts[at + 1..]
            .iter()
            .any(|i| matches!(i.op, Op::LdLoc(n) | Op::LdLocA(n) if n == local))
        {
            continue;
        }
        let value = block.insts[at].args[0];
        if f.value(value).ty.sig.is_some() && f.value(value).ty == f.locals[local as usize] {
            out.blocks[b].terminator = Terminator::Return(Some(value));
            redirected.insert(local);
        } else {
            // A value typed otherwise than the local returns as the local.
            let load = ValueId(out.values.len() as u32);
            out.values.push(Value {
                ty: f.locals[local as usize].clone(),
                def: ValueDef::Inst {
                    block: BlockId(b as u32),
                    index: out.blocks[b].insts.len() as u32,
                },
            });
            let il_offset = out.blocks[b].il_end;
            out.blocks[b].insts.push(Inst {
                il_offset,
                op: Op::LdLoc(local),
                args: Vec::new(),
                result: Some(load),
                prefixes: Default::default(),
            });
            out.blocks[b].terminator = Terminator::Return(Some(load));
            changed = true;
        }
    }
    if redirected.is_empty() && !changed {
        return None;
    }
    // Stores of those locals nothing reads any more go.
    let read: HashSet<u16> = reachable_reads(&out);
    for block in &mut out.blocks {
        block.insts.retain(
            |i| !matches!(i.op, Op::StLoc(n) if redirected.contains(&n) && !read.contains(&n)),
        );
    }
    redefine(&mut out);
    Some(out)
}

/// The locals some block the entry or a handler reaches reads.
fn reachable_reads(f: &Function) -> HashSet<u16> {
    let mut reached = vec![false; f.blocks.len()];
    let mut work = vec![0usize];
    for region in &f.regions {
        if !matches!(region.kind, RegionKind::Try | RegionKind::Pinned)
            && let Some(first) = f.blocks.iter().position(|b| b.il_start == region.start)
        {
            work.push(first);
        }
    }
    while let Some(b) = work.pop() {
        if reached[b] {
            continue;
        }
        reached[b] = true;
        for s in f.blocks[b].terminator.successors() {
            work.push(s.0 as usize);
        }
    }
    f.blocks
        .iter()
        .enumerate()
        .filter(|(b, _)| reached[*b])
        .flat_map(|(_, block)| &block.insts)
        .filter_map(|i| match i.op {
            Op::LdLoc(n) | Op::LdLocA(n) => Some(n),
            _ => None,
        })
        .collect()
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
