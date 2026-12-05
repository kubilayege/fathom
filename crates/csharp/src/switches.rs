//! Switches on integers and enums.
//!
//! Clang compiles a sparse `switch` into a binary search: blocks that each
//! compare the value with a constant (`x < 5`, `x == 3`, `(uint)x < 8`)
//! and branch, the leaves the cases' code and the default. This pass finds
//! such trees, works out exactly which values of the variable reach each
//! leaf, and puts one `Switch` terminator in their place when every leaf
//! but one is reached by a few values (its case labels) and that one by
//! all the others (the default). The tree's blocks only read the variable
//! and constants, so nothing else runs differently.

use fathom_cil::det::{HashMap, HashSet};
use fathom_cil::ir::*;

/// The variable switched on.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Var {
    Local(u16),
    Arg(u16),
}

/// Values of a 32-bit variable, as sorted disjoint inclusive ranges.
type Set = Vec<(i64, i64)>;

/// The values of each case of each switch, by the switch's block.
pub type Cases = HashMap<BlockId, Vec<Vec<i64>>>;

const MIN: i64 = i32::MIN as i64;
const MAX: i64 = i32::MAX as i64;

/// The most labels one case may have, and a switch in all.
const CASE_LABELS: i64 = 16;
const ALL_LABELS: i64 = 512;

/// The function with switches in place of their decision trees, and the
/// values of each case of each switch by its block (in the order of the
/// switch's targets). `domain` gives the values a variable of a type can
/// hold (as its 32-bit stack value), None for types not switched on.
pub fn recover(
    f: &Function,
    domain: &dyn Fn(&Ty) -> Option<(i64, i64)>,
) -> Option<(Function, Cases)> {
    let mut out = f.clone();
    let mut cases = HashMap::default();
    let mut taken: HashSet<usize> = HashSet::default();
    for head in 0..f.blocks.len() {
        if taken.contains(&head) {
            continue;
        }
        let Some(found) = find(&out, head, domain) else {
            continue;
        };
        taken.extend(found.region.iter().copied());
        taken.insert(head);
        apply(&mut out, head, found, &mut cases);
    }
    if cases.is_empty() {
        return None;
    }
    redefine(&mut out);
    Some((out, cases))
}

struct Found {
    var: Var,
    /// Where the decision starts in the head block.
    from: usize,
    /// The blocks of the tree besides the head.
    region: Vec<usize>,
    /// Each case's values and code, in the order of the code.
    cases: Vec<(Vec<i64>, BlockId)>,
    default: BlockId,
}

/// One decision: the edges a block's test sends values along.
struct Decision {
    /// Values for which the branch is taken.
    taken: Set,
    taken_target: BlockId,
    fall_target: BlockId,
    /// Whether the test orders (`<`, `>=`...) rather than compares equal.
    ordered: bool,
}

fn complement(set: &Set) -> Set {
    let mut out = Vec::new();
    let mut next = MIN;
    for &(low, high) in set {
        if low > next {
            out.push((next, low - 1));
        }
        next = high + 1;
    }
    if next <= MAX {
        out.push((next, MAX));
    }
    out
}

fn intersect(a: &Set, b: &Set) -> Set {
    let mut out = Vec::new();
    for &(al, ah) in a {
        for &(bl, bh) in b {
            let (low, high) = (al.max(bl), ah.min(bh));
            if low <= high {
                out.push((low, high));
            }
        }
    }
    out.sort();
    out
}

fn union(a: &Set, b: &Set) -> Set {
    let mut all: Vec<(i64, i64)> = a.iter().chain(b).copied().collect();
    all.sort();
    let mut out: Set = Vec::new();
    for (low, high) in all {
        match out.last_mut() {
            Some(last) if low <= last.1 + 1 => last.1 = last.1.max(high),
            _ => out.push((low, high)),
        }
    }
    out
}

fn size(set: &Set) -> i64 {
    set.iter().map(|(low, high)| high - low + 1).sum()
}

/// The values of a 32-bit `x` for which `x op k` holds (`unsigned`
/// compares both as unsigned).
fn test_set(op: Condition, k: i64, unsigned: bool) -> Option<Set> {
    // Work over the order the comparison uses, then map back.
    let (low, high) = if unsigned {
        (0, u32::MAX as i64)
    } else {
        (MIN, MAX)
    };
    let k = if unsigned { k & 0xffff_ffff } else { k };
    let range = match op {
        Condition::Eq => (k, k),
        Condition::Lt | Condition::LtUn => (low, k - 1),
        Condition::Le | Condition::LeUn => (low, k),
        Condition::Gt | Condition::GtUn => (k + 1, high),
        Condition::Ge | Condition::GeUn => (k, high),
        Condition::NeUn => {
            return Some(complement(&test_set(Condition::Eq, k, false)?));
        }
        _ => return None,
    };
    if range.0 > range.1 {
        return Some(Vec::new());
    }
    if !unsigned {
        return Some(vec![range]);
    }
    // Unsigned values 0..=2^31-1 are themselves; the rest are negative.
    let mut set = Vec::new();
    let (a, b) = (range.0, range.1.min(MAX));
    if a <= b {
        set.push((a, b));
    }
    let (a, b) = (range.0.max(MAX + 1), range.1);
    if a <= b {
        set.push((a - (1 << 32), b - (1 << 32)));
    }
    set.sort();
    Some(set)
}

fn is_unsigned(op: Condition) -> bool {
    matches!(
        op,
        Condition::GeUn | Condition::GtUn | Condition::LeUn | Condition::LtUn
    )
}

/// The opposite order of a comparison (`k < x` is `x > k`).
fn flipped(op: Condition) -> Condition {
    match op {
        Condition::Lt => Condition::Gt,
        Condition::LtUn => Condition::GtUn,
        Condition::Le => Condition::Ge,
        Condition::LeUn => Condition::GeUn,
        Condition::Gt => Condition::Lt,
        Condition::GtUn => Condition::LtUn,
        Condition::Ge => Condition::Le,
        Condition::GeUn => Condition::LeUn,
        other => other,
    }
}

fn find(f: &Function, head: usize, domain: &dyn Fn(&Ty) -> Option<(i64, i64)>) -> Option<Found> {
    let def = |v: ValueId| match f.value(v).def {
        ValueDef::Inst { block, index } => {
            let inst = &f.block(block).insts[index as usize];
            (inst.result == Some(v)).then_some((block, index as usize, inst))
        }
        ValueDef::Param { .. } => None,
    };
    let var_of = |v: ValueId| match def(v)?.2.op {
        Op::LdLoc(n) => Some(Var::Local(n)),
        Op::LdArg(n) => Some(Var::Arg(n)),
        _ => None,
    };
    let int32 = |v: ValueId| f.value(v).ty.kind == StackKind::I4;
    let constant = |v: ValueId| match def(v)?.2.op {
        Op::Const(Constant::I4(k)) => Some(k as i64),
        _ => None,
    };
    // The decision a block's terminator makes on a variable, with the
    // values its instructions compute (which must be all of them).
    let decision = |b: usize| -> Option<(Var, Decision, Vec<usize>)> {
        let block = &f.blocks[b];
        let Terminator::Branch {
            condition,
            operands,
            taken,
            fallthrough,
        } = &block.terminator
        else {
            return None;
        };
        if !taken.args.is_empty() || !fallthrough.args.is_empty() {
            return None;
        }
        let in_block = |v: ValueId| def(v).filter(|(at, _, _)| at.0 as usize == b);
        let (var, set, ordered, used) = match (condition, operands.as_slice()) {
            (Condition::True | Condition::False, [value]) => {
                let when_true = *condition == Condition::True;
                let (_, index, inst) = in_block(*value)?;
                if let Some(var) = var_of(*value) {
                    // `brtrue x`: x != 0.
                    if !int32(*value) {
                        return None;
                    }
                    let zero = test_set(Condition::Eq, 0, false)?;
                    let set = if when_true { complement(&zero) } else { zero };
                    (var, set, false, vec![index])
                } else {
                    let Op::Compare(op) = inst.op else {
                        return None;
                    };
                    let [a, b] = inst.args.as_slice() else {
                        return None;
                    };
                    let (_, ia, _) = in_block(*a)?;
                    let (_, ib, _) = in_block(*b)?;
                    let op = match op {
                        CompareOp::Eq => Condition::Eq,
                        CompareOp::Gt => Condition::Gt,
                        CompareOp::GtUn => Condition::GtUn,
                        CompareOp::Lt => Condition::Lt,
                        CompareOp::LtUn => Condition::LtUn,
                    };
                    let (var, op, k) = match (var_of(*a), constant(*b), var_of(*b), constant(*a)) {
                        (Some(var), Some(k), _, _) if int32(*a) => (var, op, k),
                        (_, _, Some(var), Some(k)) if int32(*b) => (var, flipped(op), k),
                        _ => return None,
                    };
                    let set = test_set(op, k, is_unsigned(op))?;
                    let set = if when_true { set } else { complement(&set) };
                    (var, set, op != Condition::Eq, vec![index, ia, ib])
                }
            }
            (op, [a, b]) => {
                let (_, ia, _) = in_block(*a)?;
                let (_, ib, _) = in_block(*b)?;
                let (var, op, k) = match (var_of(*a), constant(*b), var_of(*b), constant(*a)) {
                    (Some(var), Some(k), _, _) if int32(*a) => (var, *op, k),
                    (_, _, Some(var), Some(k)) if int32(*b) => (var, flipped(*op), k),
                    _ => return None,
                };
                let set = test_set(op, k, is_unsigned(op))?;
                (
                    var,
                    set,
                    !matches!(op, Condition::Eq | Condition::NeUn),
                    vec![ia, ib],
                )
            }
            _ => return None,
        };
        Some((
            var,
            Decision {
                taken: set,
                taken_target: taken.target,
                fall_target: fallthrough.target,
                ordered,
            },
            used,
        ))
    };
    let (var, first, used) = decision(head)?;
    let (low, high) = domain(match var {
        Var::Local(n) => &f.locals[n as usize],
        Var::Arg(n) => &f.args[n as usize],
    })?;
    let block = &f.blocks[head];
    // The decision's instructions end the head block.
    let from = *used.iter().min()?;
    if used.len() != block.insts.len() - from {
        return None;
    }
    // A block of the tree only decides on the variable.
    let decides = |b: usize| -> Option<Decision> {
        let candidate = &f.blocks[b];
        if !candidate.params.is_empty() || candidate.region != block.region {
            return None;
        }
        let (v, d, used) = decision(b)?;
        (v == var && used.len() == candidate.insts.len()).then_some(d)
    };
    let mut region: Vec<usize> = Vec::new();
    let mut reach: HashMap<BlockId, Set> = HashMap::default();
    let mut ordered = first.ordered;
    let mut tests = 1;
    let mut work = vec![(vec![(low.max(MIN), high.min(MAX))], first)];
    while let Some((values, d)) = work.pop() {
        let edges = [
            (d.taken_target, intersect(&values, &d.taken)),
            (d.fall_target, intersect(&values, &complement(&d.taken))),
        ];
        for (mut target, set) in edges {
            // Blocks that only jump on pass the values along.
            let mut passed = Vec::new();
            loop {
                let next = &f.blocks[target.0 as usize];
                match &next.terminator {
                    Terminator::Jump(edge)
                        if next.insts.is_empty()
                            && next.params.is_empty()
                            && edge.args.is_empty()
                            && next.region == block.region
                            && passed.len() < 16 =>
                    {
                        passed.push(target.0 as usize);
                        target = edge.target;
                    }
                    _ => break,
                }
            }
            let t = target.0 as usize;
            if set.is_empty() {
                // An edge no value takes: leave the block out of the
                // switch only if nothing else reaches it.
                continue;
            }
            if t == head || region.contains(&t) {
                return None;
            }
            // A pass-through block belongs to the tree when it leads to a
            // decision; one leading to a leaf stays (the leaf's own way in).
            match decides(t) {
                Some(next) if !reach.contains_key(&target) => {
                    for &p in &passed {
                        if region.contains(&p) {
                            return None;
                        }
                        region.push(p);
                    }
                    region.push(t);
                    ordered |= next.ordered;
                    tests += 1;
                    work.push((set, next));
                }
                _ => {
                    let entry = reach.entry(target).or_default();
                    *entry = union(entry, &set);
                }
            }
        }
    }
    // A decision block is entered from the tree only, from one edge.
    let inside: HashSet<usize> = region.iter().copied().collect();
    for &b in &region {
        let preds = f
            .blocks
            .iter()
            .enumerate()
            .flat_map(|(p, other)| {
                other
                    .terminator
                    .successors()
                    .into_iter()
                    .filter(move |s| s.0 as usize == b)
                    .map(move |_| p)
            })
            .count();
        if preds != 1 {
            return None;
        }
    }
    if reach.keys().any(|t| inside.contains(&(t.0 as usize))) {
        return None;
    }
    // One leaf takes every value but a few: the default.
    let mut defaults = reach.iter().filter(|(_, s)| size(s) > CASE_LABELS);
    let (&default, _) = defaults.next()?;
    if defaults.next().is_some() {
        return None;
    }
    let mut cases: Vec<(Vec<i64>, BlockId)> = reach
        .iter()
        .filter(|(t, _)| **t != default)
        .map(|(t, s)| {
            let values = s.iter().flat_map(|&(low, high)| low..=high).collect();
            (values, *t)
        })
        .collect();
    let labels: i64 = cases.iter().map(|(v, _)| v.len() as i64).sum();
    // A switch: three or more cases of their own code, found by a search
    // tree or a chain of three or more tests (a range check, or two tests,
    // stay ifs).
    if labels > ALL_LABELS || cases.len() < 3 || tests < 2 || !(ordered || tests >= 3) {
        return None;
    }
    cases.sort_by_key(|(values, _)| values[0]);
    Some(Found {
        var,
        from,
        region,
        cases,
        default,
    })
}

fn apply(f: &mut Function, head: usize, found: Found, all: &mut HashMap<BlockId, Vec<Vec<i64>>>) {
    let Found {
        var,
        from,
        region,
        cases,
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
    all.insert(
        BlockId(head as u32),
        cases.into_iter().map(|(values, _)| values).collect(),
    );
    // The tree no longer runs. Its blocks stay valid code (a body left
    // in the goto form writes every block): they jump to the default.
    for b in region {
        let block = &mut f.blocks[b];
        block.insts.clear();
        block.terminator = Terminator::Jump(Edge {
            target: default,
            args: Vec::new(),
        });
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

    #[test]
    fn unsigned_tests_cover_negative_values() {
        // (uint)x < 5: 0..=4.
        assert_eq!(test_set(Condition::LtUn, 5, true), Some(vec![(0, 4)]));
        // (uint)x > 0xfffffffd: -2 and -1.
        assert_eq!(test_set(Condition::GtUn, -3, true), Some(vec![(-2, -1)]));
        assert_eq!(complement(&vec![(0, 4)]), vec![(MIN, -1), (5, MAX)]);
    }

    /// `if (x < 2) { if (x == 0) A; } else if (x == 2) B; else if (x == 3)
    /// C;` and everything else to D: blocks 3 (A), 4 (B), 7 (C), 6 (D).
    fn tree(f: &mut Function) {
        let mut decide = |b: u32, op: Condition, k: i32, taken: u32, fall: u32| {
            let load = ValueId(f.values.len() as u32);
            let constant = ValueId(load.0 + 1);
            for index in 0..2 {
                f.values.push(Value {
                    ty: Ty::kind(StackKind::I4),
                    def: ValueDef::Inst {
                        block: BlockId(b),
                        index,
                    },
                });
            }
            let inst = |op, result| Inst {
                il_offset: 0,
                op,
                args: Vec::new(),
                result: Some(result),
                prefixes: Default::default(),
            };
            let edge = |target| Edge {
                target: BlockId(target),
                args: Vec::new(),
            };
            let block = &mut f.blocks[b as usize];
            block.insts = vec![
                inst(Op::LdArg(0), load),
                inst(Op::Const(Constant::I4(k)), constant),
            ];
            block.terminator = Terminator::Branch {
                condition: op,
                operands: vec![load, constant],
                taken: edge(taken),
                fallthrough: edge(fall),
            };
        };
        decide(0, Condition::Lt, 2, 1, 2);
        decide(1, Condition::Eq, 0, 3, 6);
        decide(2, Condition::Eq, 2, 4, 5);
        decide(5, Condition::Eq, 3, 7, 6);
    }

    #[test]
    fn search_tree_is_a_switch() {
        let block = Block {
            il_start: 0,
            il_end: 0,
            region: None,
            params: Vec::new(),
            insts: Vec::new(),
            terminator: Terminator::Return(None),
        };
        let mut f = Function {
            method: Token(0x0600_0001),
            args: vec![Ty::kind(StackKind::I4)],
            locals: Vec::new(),
            init_locals: true,
            ret: None,
            blocks: vec![block; 8],
            values: Vec::new(),
            regions: Vec::new(),
            max_stack: 2,
            unreachable_bytes: 0,
            diagnostics: Vec::new(),
        };
        tree(&mut f);
        let (out, cases) = recover(&f, &|_| Some((MIN, MAX))).expect("a switch");
        let Terminator::Switch {
            targets, default, ..
        } = &out.blocks[0].terminator
        else {
            panic!("no switch");
        };
        let targets: Vec<u32> = targets.iter().map(|e| e.target.0).collect();
        assert_eq!(targets, [3, 4, 7]);
        assert_eq!(default.target, BlockId(6));
        assert_eq!(cases[&BlockId(0)], [vec![0], vec![2], vec![3]]);
        // With x known to be 0 or more and below 4, D is reached by 1 only:
        // no default takes the rest, and no switch is made.
        assert!(recover(&f, &|_| Some((0, 3))).is_none());
    }
}
