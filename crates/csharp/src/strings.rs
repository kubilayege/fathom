//! Switches on strings.
//!
//! C# compiles `switch (s)` with string cases into a decision tree that
//! narrows the candidates cheaply before comparing whole strings: on the
//! string's hash (`ComputeStringHash`, older compilers) or on its length
//! and some of its characters (newer ones), each leaf an `s == "case"` that
//! goes to the case's code, every other way out going to the default. This
//! pass finds such trees and puts a switch on the string in their place:
//! a `Switch` terminator on the string whose case labels the backend writes
//! as the strings.

use fathom_cil::Token;
use fathom_cil::det::{HashMap, HashSet};
use fathom_cil::ir::*;

/// What a call does to the switched string.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum StringOp {
    /// `s.Length`
    Length,
    /// `s[i]`
    Chars,
    /// `s == t` or `string.Equals(s, t)`
    Equality,
    /// `ComputeStringHash(s)`
    Hash,
}

/// The variable switched on.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Var {
    Local(u16),
    Arg(u16),
}

/// The function with string switches in place of their decision trees, and
/// the case labels (C# literals, or `null`) of each switch by its block.
pub fn recover(
    f: &Function,
    classify: &dyn Fn(Token) -> Option<StringOp>,
    literal: &dyn Fn(Token) -> Option<String>,
) -> Option<(Function, HashMap<BlockId, Vec<String>>)> {
    // Only bodies that use the dispatch helpers can hold one.
    let calls_dispatch = f.blocks.iter().flat_map(|b| &b.insts).any(|i| {
        matches!(i.op, Op::Call { method, .. }
            if matches!(classify(method), Some(StringOp::Length | StringOp::Hash)))
    });
    if !calls_dispatch {
        return None;
    }
    let mut out = f.clone();
    let mut labels = HashMap::default();
    let mut taken: HashSet<usize> = HashSet::default();
    for head in 0..f.blocks.len() {
        if taken.contains(&head) {
            continue;
        }
        let Some(found) = find(&out, head, classify, literal) else {
            continue;
        };
        taken.extend(found.region.iter().copied());
        apply(&mut out, head, found, &mut labels);
    }
    if labels.is_empty() {
        return None;
    }
    redefine(&mut out);
    Some((out, labels))
}

struct Found {
    var: Var,
    /// Where the decision starts in the head block.
    from: usize,
    /// The blocks of the tree besides the head.
    region: Vec<usize>,
    /// Each case's label and code.
    cases: Vec<(String, BlockId)>,
    default: BlockId,
}

fn find(
    f: &Function,
    head: usize,
    classify: &dyn Fn(Token) -> Option<StringOp>,
    literal: &dyn Fn(Token) -> Option<String>,
) -> Option<Found> {
    let def = |v: ValueId| match f.value(v).def {
        ValueDef::Inst { block, index } => Some(&f.block(block).insts[index as usize]),
        ValueDef::Param { .. } => None,
    };
    let var_of = |v: ValueId| match def(v)?.op {
        Op::LdLoc(n) => Some(Var::Local(n)),
        Op::LdArg(n) => Some(Var::Arg(n)),
        _ => None,
    };
    let string_op = |inst: &Inst| match inst.op {
        Op::Call { method, .. } => classify(method),
        _ => None,
    };
    let block = &f.blocks[head];
    // The variable: what the head's null check or first dispatch call reads.
    let null_check = match &block.terminator {
        Terminator::Branch {
            condition: Condition::True | Condition::False,
            operands,
            ..
        } if operands.len() == 1 => var_of(operands[0]),
        _ => None,
    };
    let var = null_check.or_else(|| {
        block.insts.iter().find_map(|i| match string_op(i)? {
            StringOp::Length | StringOp::Hash => var_of(*i.args.first()?),
            _ => None,
        })
    })?;
    let loads_var = |inst: &Inst| match (inst.op.clone(), var) {
        (Op::LdLoc(n), Var::Local(m)) | (Op::LdArg(n), Var::Arg(m)) => n == m,
        _ => false,
    };
    // Instructions a decision may hold: reads of the variable, of the
    // temporaries holding its length, characters or hash, constants,
    // arithmetic and the string calls on the variable.
    let pure = |inst: &Inst| {
        loads_var(inst)
            || match inst.op {
                Op::Const(_) | Op::Binary(BinaryOp::Add | BinaryOp::Sub) | Op::Conv { .. } => true,
                Op::Compare(_) => true,
                Op::LdLoc(n) | Op::StLoc(n) => Var::Local(n) != var,
                Op::Call { method, .. } => {
                    classify(method).is_some_and(|op| {
                        inst.args.first().and_then(|&a| var_of(a)) == Some(var)
                            && (op != StringOp::Equality
                                || inst.args.get(1).and_then(|&a| def(a)).is_some_and(|d| {
                                    matches!(d.op, Op::Const(Constant::String(_)))
                                }))
                    })
                }
                _ => false,
            }
    };
    let from = block
        .insts
        .iter()
        .rposition(|i| !pure(i))
        .map_or(0, |i| i + 1);
    let mut temps: HashSet<u16> = HashSet::default();
    let mut dispatches = false;
    let mut note = |inst: &Inst, temps: &mut HashSet<u16>| {
        if let Op::StLoc(n) = inst.op {
            temps.insert(n);
        }
        if matches!(
            string_op(inst),
            Some(StringOp::Length | StringOp::Hash | StringOp::Chars)
        ) {
            dispatches = true;
        }
    };
    for inst in &block.insts[from..] {
        note(inst, &mut temps);
    }
    // A decision block reads what the tree computed; an empty block only
    // passes on.
    let decides = |b: &Block, temps: &HashSet<u16>| {
        b.params.is_empty()
            && b.insts.iter().all(&pure)
            && (b.insts.is_empty() && matches!(b.terminator, Terminator::Jump(_))
                || b.insts.iter().any(|i| {
                    string_op(i).is_some() || matches!(i.op, Op::LdLoc(n) if temps.contains(&n))
                }))
            && matches!(
                b.terminator,
                Terminator::Jump(_) | Terminator::Branch { .. } | Terminator::Switch { .. }
            )
    };
    // The literal an equality block's true edge leads to the case of.
    let equality = |b: &Block| -> Option<(String, BlockId, BlockId)> {
        let Terminator::Branch {
            condition,
            operands,
            taken,
            fallthrough,
        } = &b.terminator
        else {
            return None;
        };
        let [value] = operands.as_slice() else {
            return None;
        };
        let call = def(*value)?;
        if string_op(call) != Some(StringOp::Equality) {
            return None;
        }
        let Op::Const(Constant::String(token)) = def(*call.args.get(1)?)?.op else {
            return None;
        };
        let text = literal(token)?;
        match condition {
            Condition::True => Some((text, taken.target, fallthrough.target)),
            Condition::False => Some((text, fallthrough.target, taken.target)),
            _ => None,
        }
    };

    let mut cases: Vec<(String, BlockId)> = Vec::new();
    let mut exits: HashSet<BlockId> = HashSet::default();
    let mut region: Vec<usize> = Vec::new();
    let mut work: Vec<(usize, BlockId)> = Vec::new();
    let mut null_target = None;
    // The head's own edges.
    match (&block.terminator, null_check) {
        (
            Terminator::Branch {
                condition,
                taken,
                fallthrough,
                ..
            },
            Some(_),
        ) => {
            let (present, absent) = if *condition == Condition::True {
                (taken.target, fallthrough.target)
            } else {
                (fallthrough.target, taken.target)
            };
            null_target = Some(absent);
            work.push((head, present));
        }
        _ => {
            if let Some((text, case, other)) = equality(block) {
                cases.push((text, case));
                work.push((head, other));
            } else {
                for target in block.terminator.successors() {
                    work.push((head, target));
                }
            }
        }
    }
    for edge in block.terminator.edges() {
        if !edge.args.is_empty() {
            return None;
        }
    }
    let mut seen: HashSet<usize> = HashSet::from_iter([head]);
    while let Some((_, target)) = work.pop() {
        let t = target.0 as usize;
        if seen.contains(&t) {
            if !region.contains(&t) && t != head {
                exits.insert(target);
            }
            if t == head {
                return None;
            }
            continue;
        }
        let candidate = &f.blocks[t];
        if !decides(candidate, &temps) {
            exits.insert(target);
            seen.insert(t);
            continue;
        }
        seen.insert(t);
        region.push(t);
        for inst in &candidate.insts {
            note(inst, &mut temps);
        }
        for edge in candidate.terminator.edges() {
            if !edge.args.is_empty() {
                return None;
            }
        }
        if let Some((text, case, other)) = equality(candidate) {
            if cases.iter().any(|(t, _)| *t == text) {
                return None;
            }
            cases.push((text, case));
            work.push((t, other));
        } else {
            for next in candidate.terminator.successors() {
                work.push((t, next));
            }
        }
    }
    // A case block is reached from its equality, never as a fall-out.
    for (_, case) in &cases {
        exits.remove(case);
    }
    let [default] = exits.iter().copied().collect::<Vec<_>>()[..] else {
        return None;
    };
    if !dispatches || cases.len() < 2 {
        return None;
    }
    if let Some(absent) = null_target
        && absent != default
    {
        cases.push(("null".into(), absent));
    }
    // The tree is entered at its head only.
    let inside: HashSet<usize> = region.iter().copied().collect();
    for (b, other) in f.blocks.iter().enumerate() {
        if !inside.contains(&b)
            && b != head
            && other
                .terminator
                .successors()
                .iter()
                .any(|s| inside.contains(&(s.0 as usize)))
        {
            return None;
        }
    }
    // What the tree leaves in its temporaries is not read after it (the
    // compiler may use the same local for something else later).
    let mut targets: Vec<BlockId> = cases.iter().map(|(_, t)| *t).collect();
    targets.push(default);
    for &n in &temps {
        let live = live_in(f, n);
        if targets.iter().any(|t| live[t.0 as usize]) {
            return None;
        }
    }
    // Handlers would see the temporaries too; keep to plain code.
    if region
        .iter()
        .chain(std::iter::once(&head))
        .any(|&b| f.blocks[b].region != block.region)
    {
        return None;
    }
    Some(Found {
        var,
        from,
        region,
        cases,
        default,
    })
}

fn apply(f: &mut Function, head: usize, found: Found, labels: &mut HashMap<BlockId, Vec<String>>) {
    let Found {
        var,
        from,
        region,
        mut cases,
        default,
    } = found;
    let ty = match var {
        Var::Local(n) => f.locals[n as usize].clone(),
        Var::Arg(n) => f.args[n as usize].clone(),
    };
    let value = ValueId(f.values.len() as u32);
    f.values.push(Value {
        ty,
        def: ValueDef::Inst {
            block: BlockId(head as u32),
            index: from as u32,
        },
    });
    let block = &mut f.blocks[head];
    let il_offset = block.insts.get(from).map_or(block.il_end, |i| i.il_offset);
    block.insts.truncate(from);
    block.insts.push(Inst {
        il_offset,
        op: match var {
            Var::Local(n) => Op::LdLoc(n),
            Var::Arg(n) => Op::LdArg(n),
        },
        args: Vec::new(),
        result: Some(value),
        prefixes: Default::default(),
    });
    // Cases in the order of their code, those sharing it as one case with
    // several labels.
    cases.sort_by_key(|(_, target)| target.0);
    let mut merged: Vec<(String, BlockId)> = Vec::new();
    for (label, target) in cases {
        match merged.last_mut() {
            Some((labels, last)) if *last == target => {
                labels.push_str(&format!(":\ncase {label}"));
            }
            _ => merged.push((label, target)),
        }
    }
    let cases = merged;
    block.terminator = Terminator::Switch {
        value,
        targets: cases
            .iter()
            .map(|(_, target)| Edge {
                target: *target,
                args: Vec::new(),
            })
            .collect(),
        default: Edge {
            target: default,
            args: Vec::new(),
        },
    };
    labels.insert(
        BlockId(head as u32),
        cases.into_iter().map(|(label, _)| label).collect(),
    );
    // The tree no longer runs.
    for b in region {
        let block = &mut f.blocks[b];
        block.insts.clear();
        block.terminator = Terminator::Return(None);
    }
}

/// The blocks local `n` is live at the start of: read before it is
/// written, on some path. Handlers count as read by every block.
fn live_in(f: &Function, n: u16) -> Vec<bool> {
    let count = f.blocks.len();
    let mut reads = vec![false; count];
    let mut writes = vec![false; count];
    let mut in_handler = false;
    for (b, block) in f.blocks.iter().enumerate() {
        for inst in &block.insts {
            match inst.op {
                Op::LdLoc(m) | Op::LdLocA(m) if m == n => {
                    if !writes[b] {
                        reads[b] = true;
                    }
                    if block.region.is_some_and(|r| {
                        f.regions[r.0 as usize].kind != RegionKind::Try
                            && f.regions[r.0 as usize].kind != RegionKind::Pinned
                    }) {
                        in_handler = true;
                    }
                }
                Op::StLoc(m) if m == n => writes[b] = true,
                _ => {}
            }
        }
    }
    if in_handler {
        return vec![true; count];
    }
    let mut live = reads.clone();
    loop {
        let mut changed = false;
        for b in (0..count).rev() {
            if live[b] || writes[b] {
                continue;
            }
            if f.blocks[b]
                .terminator
                .successors()
                .iter()
                .any(|s| live[s.0 as usize])
            {
                live[b] = true;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    live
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
