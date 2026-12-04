//! Pinned locals as `fixed` statements.
//!
//! IL pins whatever a pinned local refers to from each store until the next
//! store to it (or the end of the method). C# pins only for the extent of a
//! `fixed` statement, so each store that pins becomes a region: the blocks
//! reachable from the store without passing another store to the local. The
//! importer ends a block at every store to a pinned local, so regions start
//! at block boundaries. A region becomes a `fixed` statement over the
//! local's target when it has a single entry and nests with the exception
//! regions; the local itself turns into an ordinary local.
//!
//! A region may keep its target pinned for longer than the IL does (a path
//! that leaves without the clearing store stays pinned until the statement
//! ends), which only delays when the GC may move it.

use fathom_cil::Token;
use fathom_cil::det::{HashMap, HashSet};
use fathom_cil::import::is_pinned;
use fathom_cil::ir::*;
use fathom_cil::sig::TypeSig;
use std::collections::BTreeSet;

/// The function with its pinned locals unpinned and their regions added.
pub struct Pins {
    pub function: Function,
    /// What each added region pins.
    pub targets: HashMap<RegionId, Target>,
}

/// What a `fixed` statement pins.
#[derive(Clone, Copy, Debug)]
pub enum Target {
    /// What the (formerly pinned) local refers to when the region starts.
    Local(u16),
    /// The string in an argument (`arg`) or local: the region starts at the
    /// null test before the store of a reference to the string's first
    /// character, which leaves the pinned local alone for a null string.
    String { arg: bool, index: u16 },
}

struct Found {
    target: Target,
    entry: BlockId,
    /// A block whose region is the parent of the new region.
    outside: BlockId,
    set: BTreeSet<u32>,
}

fn unpin(sig: &TypeSig) -> TypeSig {
    match sig {
        TypeSig::Pinned(inner) => (**inner).clone(),
        TypeSig::Modified {
            required,
            modifier,
            ty,
        } => TypeSig::Modified {
            required: *required,
            modifier: modifier.clone(),
            ty: Box::new(unpin(ty)),
        },
        other => other.clone(),
    }
}

/// The pinned local a block ends by storing to, with the stored value.
fn store(function: &Function, block: &Block) -> Option<(u16, ValueId)> {
    let last = block.insts.last()?;
    match last.op {
        Op::StLoc(n) => function.locals[n as usize]
            .sig
            .as_ref()
            .is_some_and(is_pinned)
            .then(|| (n, last.args[0])),
        _ => None,
    }
}

/// Whether a value is a constant null or zero: storing it unpins.
fn is_null(function: &Function, value: ValueId) -> bool {
    let ValueDef::Inst { block, index } = function.value(value).def else {
        return false;
    };
    let inst = &function.block(block).insts[index as usize];
    match &inst.op {
        Op::Const(Constant::Null | Constant::I4(0) | Constant::I8(0)) => true,
        Op::Conv { .. } => is_null(function, inst.args[0]),
        _ => false,
    }
}

fn chain(function: &Function, mut region: Option<RegionId>) -> Vec<RegionId> {
    let mut out = Vec::new();
    while let Some(id) = region {
        out.push(id);
        region = function.regions[id.0 as usize].parent;
    }
    out
}

fn within(function: &Function, block: BlockId, region: Option<RegionId>) -> bool {
    match region {
        None => true,
        Some(region) => chain(function, function.block(block).region).contains(&region),
    }
}

/// The regions of the try statement `region` belongs to: the try and its
/// handlers and filters.
fn statement(function: &Function, region: RegionId) -> Vec<RegionId> {
    let info = &function.regions[region.0 as usize];
    let try_clauses: Vec<usize> = if info.kind == RegionKind::Try {
        info.clauses.clone()
    } else {
        // A handler or filter: the clauses of its try.
        function
            .regions
            .iter()
            .find(|r| {
                r.kind == RegionKind::Try
                    && r.parent == info.parent
                    && !info.clauses.is_empty()
                    && info.clauses.iter().all(|c| r.clauses.contains(c))
            })
            .map(|r| r.clauses.clone())
            .unwrap_or_default()
    };
    let mut out = vec![region];
    for (index, r) in function.regions.iter().enumerate() {
        let id = RegionId(index as u32);
        if id != region
            && r.parent == info.parent
            && !r.clauses.is_empty()
            && r.clauses.iter().all(|c| try_clauses.contains(c))
        {
            out.push(id);
        }
    }
    out
}

/// The `fixed (char* p = s)` shape: `if (s != null) { pinned = ref
/// s.GetPinnableReference(); }` joining the null path inside the region.
/// Extends `set` back to the null test and pins the string itself.
fn string_region(
    function: &Function,
    predecessors: &[Vec<BlockId>],
    store_block: BlockId,
    set: &BTreeSet<u32>,
    pins_string: &dyn Fn(Token) -> bool,
) -> Option<Found> {
    let block = function.block(store_block);
    let [load, call, _] = block.insts.as_slice() else {
        return None;
    };
    let (arg, index) = match load.op {
        Op::LdArg(n) => (true, n),
        Op::LdLoc(n) => (false, n),
        _ => return None,
    };
    let Op::Call { method, .. } = call.op else {
        return None;
    };
    if !pins_string(method) || call.args != [load.result?] {
        return None;
    }
    // The variable must keep its value from the test to the call.
    if function.blocks.iter().flat_map(|b| &b.insts).any(|i| {
        matches!(
            (arg, &i.op),
            (true, Op::LdArgA(n)) | (false, Op::LdLocA(n)) if *n == index
        )
    }) {
        return None;
    }
    let [test] = predecessors[store_block.0 as usize].as_slice() else {
        return None;
    };
    let test_block = function.block(*test);
    let Terminator::Branch {
        operands,
        taken,
        fallthrough,
        ..
    } = &test_block.terminator
    else {
        return None;
    };
    let null_path = if taken.target == store_block {
        fallthrough.target
    } else {
        taken.target
    };
    let tested = operands.first()?;
    let ValueDef::Inst {
        block: def_block,
        index: def,
    } = function.value(*tested).def
    else {
        return None;
    };
    if def_block != *test
        || !matches!(
            (arg, &test_block.insts[def as usize].op),
            (true, Op::LdArg(n)) | (false, Op::LdLoc(n)) if *n == index
        )
        || test_block.insts.iter().any(|i| {
            matches!(
                (arg, &i.op),
                (true, Op::StArg(n)) | (false, Op::StLoc(n)) if *n == index
            ) || matches!(i.op, Op::Call { .. } | Op::CallIndirect { .. })
        })
    {
        return None;
    }
    let parent = test_block.region;
    let mut extended = set.clone();
    extended.insert(test.0);
    extended.insert(store_block.0);
    let mut work = vec![null_path];
    while let Some(x) = work.pop() {
        if !within(function, x, parent) || !extended.insert(x.0) {
            continue;
        }
        let x_block = function.block(x);
        if x_block.region != parent || store(function, x_block).is_some() {
            return None;
        }
        work.extend(x_block.terminator.successors());
    }
    Some(Found {
        target: Target::String { arg, index },
        entry: *test,
        outside: *test,
        set: extended,
    })
}

/// The part of a candidate's blocks the entry dominates, when nothing in
/// the rest reads a variable that may hold a pointer made while pinned: the
/// region then ends at its exits instead of at the store that unpins, and
/// leaving earlier changes nothing the method can see.
fn dominated(
    function: &Function,
    candidate: &Found,
    local: u16,
    eh_successors: &[Vec<BlockId>],
) -> Option<BTreeSet<u32>> {
    let reached = reached_avoiding(function, candidate.entry, eh_successors);
    let inside: BTreeSet<u32> = candidate
        .set
        .iter()
        .copied()
        .filter(|&b| !reached[b as usize])
        .collect();
    let pointer = |v: ValueId| {
        matches!(
            function.value(v).ty.kind,
            StackKind::I | StackKind::ByRef | StackKind::Unknown
        )
    };
    // Stack values computed in the region, or passed along from one.
    let mut made_inside: HashSet<ValueId> = HashSet::default();
    for &b in &inside {
        made_inside.extend(
            function.blocks[b as usize]
                .insts
                .iter()
                .filter_map(|i| i.result),
        );
    }
    loop {
        let before = made_inside.len();
        for &b in &inside {
            for edge in function.blocks[b as usize].terminator.edges() {
                if !inside.contains(&edge.target.0) {
                    continue;
                }
                let params = &function.block(edge.target).params;
                for (arg, param) in edge.args.iter().zip(params) {
                    if made_inside.contains(arg) {
                        made_inside.insert(*param);
                    }
                }
            }
        }
        if made_inside.len() == before {
            break;
        }
    }
    let mut locals = vec![local];
    let mut args = Vec::new();
    for &b in &inside {
        let block = &function.blocks[b as usize];
        for inst in &block.insts {
            match inst.op {
                Op::StLoc(n) if pointer(inst.args[0]) => locals.push(n),
                Op::StArg(n) if pointer(inst.args[0]) => args.push(n),
                _ => {}
            }
        }
        for edge in block.terminator.edges() {
            if !inside.contains(&edge.target.0)
                && edge
                    .args
                    .iter()
                    .any(|&v| pointer(v) && made_inside.contains(&v))
            {
                return None;
            }
        }
    }
    for &b in candidate.set.difference(&inside) {
        for inst in &function.blocks[b as usize].insts {
            let reads = match inst.op {
                Op::LdLoc(n) | Op::LdLocA(n) => locals.contains(&n),
                Op::LdArg(n) | Op::LdArgA(n) => args.contains(&n),
                _ => false,
            };
            if reads {
                return None;
            }
        }
    }
    Some(inside)
}

/// The blocks reached from the method's entry without passing `entry`: the
/// rest are the ones `entry` dominates.
fn reached_avoiding(
    function: &Function,
    entry: BlockId,
    eh_successors: &[Vec<BlockId>],
) -> Vec<bool> {
    let mut reached = vec![false; function.blocks.len()];
    if entry.0 != 0 {
        let mut work = vec![BlockId(0)];
        while let Some(x) = work.pop() {
            if x == entry || std::mem::replace(&mut reached[x.0 as usize], true) {
                continue;
            }
            work.extend(function.block(x).terminator.successors());
            work.extend(eh_successors[x.0 as usize].iter().copied());
        }
    }
    reached
}

/// Every block the entry dominates in the candidate's parent region: the
/// pin then lasts until the code after it leaves the region, longer than
/// the IL keeps it, which only delays when the GC may move the target.
fn all_dominated(
    function: &Function,
    candidate: &Found,
    eh_successors: &[Vec<BlockId>],
) -> BTreeSet<u32> {
    let reached = reached_avoiding(function, candidate.entry, eh_successors);
    let parent = function.block(candidate.outside).region;
    // Reachable from the entry, staying in the parent region.
    let mut set = BTreeSet::new();
    let mut work = vec![candidate.entry];
    while let Some(x) = work.pop() {
        if reached[x.0 as usize] || !within(function, x, parent) || !set.insert(x.0) {
            continue;
        }
        work.extend(function.block(x).terminator.successors());
        work.extend(eh_successors[x.0 as usize].iter().copied());
    }
    set
}

/// Whether `set` is entered only at the candidate's entry: every other
/// block is reached from inside, and the entry from inside or, for a local's
/// pin, only through the store.
fn entered_once(predecessors: &[Vec<BlockId>], candidate: &Found, set: &BTreeSet<u32>) -> bool {
    let string_head = matches!(candidate.target, Target::String { .. });
    set.iter().all(|&y| {
        predecessors[y as usize].iter().all(|p| {
            set.contains(&p.0)
                || (y == candidate.entry.0 && (string_head || *p == candidate.outside))
        })
    })
}

/// `pins_string` tells whether a method token is
/// `string.GetPinnableReference`, which points into the string itself.
pub fn add_regions(
    function: &Function,
    pins_string: &dyn Fn(Token) -> bool,
) -> Result<Option<Pins>, String> {
    let pinned: Vec<u16> = (0..function.locals.len() as u16)
        .filter(|&n| {
            function.locals[n as usize]
                .sig
                .as_ref()
                .is_some_and(is_pinned)
        })
        .collect();
    if pinned.is_empty() {
        return Ok(None);
    }
    let count = function.blocks.len();
    let mut predecessors: Vec<Vec<BlockId>> = vec![Vec::new(); count];
    for (index, block) in function.blocks.iter().enumerate() {
        for target in block.terminator.successors() {
            predecessors[target.0 as usize].push(BlockId(index as u32));
        }
    }

    // Handler entries count as successors of the blocks they protect.
    let mut eh_successors: Vec<Vec<BlockId>> = vec![Vec::new(); count];
    for (index, block) in function.blocks.iter().enumerate() {
        for region in chain(function, block.region) {
            let info = &function.regions[region.0 as usize];
            if info.kind != RegionKind::Try {
                continue;
            }
            for handler in &function.regions {
                if handler.kind != RegionKind::Try
                    && handler.parent == info.parent
                    && !handler.clauses.is_empty()
                    && handler.clauses.iter().all(|c| info.clauses.contains(c))
                    && let Some(start) = function
                        .blocks
                        .iter()
                        .position(|b| b.il_start == handler.start)
                {
                    eh_successors[index].push(BlockId(start as u32));
                }
            }
        }
    }

    // The blocks each pinning store keeps pinned.
    let mut found: Vec<Found> = Vec::new();
    for (index, block) in function.blocks.iter().enumerate() {
        let Some((local, value)) = store(function, block) else {
            continue;
        };
        // Pinning a value that is neither an object nor an address does
        // nothing, and storing null ends a pin.
        if !matches!(
            function.locals[local as usize].kind,
            StackKind::Ref | StackKind::ByRef
        ) || is_null(function, value)
        {
            continue;
        }
        let from = BlockId(index as u32);
        let Terminator::Jump(edge) = &block.terminator else {
            return Err("store to a pinned local that does not fall through".into());
        };
        let entry = edge.target;
        let parent = block.region;
        let mut set = BTreeSet::from([entry.0]);
        let mut work = vec![entry];
        while let Some(x) = work.pop() {
            let x_block = function.block(x);
            let mut next = Vec::new();
            if store(function, x_block).is_none_or(|(l, _)| l != local) {
                next.extend(
                    x_block
                        .terminator
                        .successors()
                        .into_iter()
                        .filter(|&y| within(function, y, parent)),
                );
            }
            // A block in a try statement brings the whole statement.
            let regions = chain(function, x_block.region);
            let below: Vec<RegionId> = regions
                .iter()
                .copied()
                .take_while(|r| Some(*r) != parent)
                .collect();
            if let Some(&outer) = below.last() {
                let members = statement(function, outer);
                for (b, other) in function.blocks.iter().enumerate() {
                    if chain(function, other.region)
                        .iter()
                        .any(|r| members.contains(r))
                    {
                        next.push(BlockId(b as u32));
                    }
                }
            }
            for y in next {
                if set.insert(y.0) {
                    work.push(y);
                }
            }
        }
        if set.contains(&from.0) {
            return Err("pinned region that reaches its own store again".into());
        }
        let string = string_region(function, &predecessors, from, &set, pins_string);
        let plain = Found {
            target: Target::Local(local),
            entry,
            outside: from,
            set,
        };
        let mut chosen = None;
        for candidate in [Some(plain), string].into_iter().flatten() {
            let entered_once = |set: &BTreeSet<u32>| entered_once(&predecessors, &candidate, set);
            if entered_once(&candidate.set) {
                chosen = Some(candidate);
                break;
            }
            if let Some(set) = dominated(function, &candidate, local, &eh_successors)
                && entered_once(&set)
            {
                chosen = Some(Found { set, ..candidate });
                break;
            }
            let set = all_dominated(function, &candidate, &eh_successors);
            if candidate.set.is_subset(&set) && entered_once(&set) {
                chosen = Some(Found { set, ..candidate });
                break;
            }
        }
        match chosen {
            Some(found_region) => found.push(found_region),
            None => return Err("pinned region entered from outside its store".into()),
        }
    }

    // Pins released out of order (`fixed (a) { fixed (b) { ... unpin a } unpin
    // b }`): the region that starts first grows over the other, keeping its
    // target pinned a little longer.
    loop {
        let mut grown = false;
        for i in 0..found.len() {
            for j in 0..found.len() {
                let (a, b) = (&found[i], &found[j]);
                if i == j
                    || a.set.is_disjoint(&b.set)
                    || b.set.is_subset(&a.set)
                    || a.set.is_subset(&b.set)
                {
                    continue;
                }
                if a.set.contains(&b.entry.0) && !b.set.contains(&a.entry.0) {
                    let union: BTreeSet<u32> = a.set.union(&b.set).copied().collect();
                    if !entered_once(&predecessors, a, &union) {
                        return Err("pinned regions that overlap".into());
                    }
                    found[i].set = union;
                    grown = true;
                }
            }
        }
        if !grown {
            break;
        }
    }

    // Outer regions first, so inner ones find them as their parent.
    found.sort_by_key(|f| std::cmp::Reverse(f.set.len()));
    for (i, a) in found.iter().enumerate() {
        for b in &found[i + 1..] {
            if !b.set.is_disjoint(&a.set) && !b.set.is_subset(&a.set) {
                return Err("pinned regions that overlap".into());
            }
        }
    }

    let mut out = function.clone();
    for &local in &pinned {
        let slot = &mut out.locals[local as usize];
        slot.sig = slot.sig.as_ref().map(unpin);
    }
    let mut targets = HashMap::default();
    for Found {
        target,
        entry,
        outside,
        set,
    } in found
    {
        let parent = out.block(outside).region;
        if set.iter().any(|&b| !within(&out, BlockId(b), parent)) {
            return Err("pinned region that crosses an exception region".into());
        }
        let id = RegionId(out.regions.len() as u32);
        let mut end = 0;
        for &b in &set {
            end = end.max(out.blocks[b as usize].il_end);
        }
        let children = out.regions.len();
        out.regions.push(Region {
            kind: RegionKind::Pinned,
            start: out.block(entry).il_start,
            end,
            parent,
            clauses: Vec::new(),
            catch_type: None,
        });
        // Children of the parent that lie in the set move under the region;
        // the set holds whole try statements, so a child is in or out.
        for index in 0..children {
            if out.regions[index].parent != parent {
                continue;
            }
            let child = RegionId(index as u32);
            let blocks: Vec<u32> = (0..out.blocks.len() as u32)
                .filter(|&b| chain(&out, out.blocks[b as usize].region).contains(&child))
                .collect();
            let inside = blocks.iter().filter(|b| set.contains(b)).count();
            if inside == 0 {
                continue;
            }
            if inside != blocks.len() {
                return Err("pinned region that splits an exception region".into());
            }
            out.regions[index].parent = Some(id);
        }
        for &b in &set {
            let block = &mut out.blocks[b as usize];
            if block.region == parent {
                block.region = Some(id);
            }
        }
        targets.insert(id, target);
    }
    Ok(Some(Pins {
        function: out,
        targets,
    }))
}
