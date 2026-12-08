//! Structured statements recovered from a block graph.
//!
//! Follows Ramsey, "Beyond Relooper: recursive translation of unstructured
//! control flow to structured control flow" (ICFP 2022). For a reducible
//! graph, the dominator tree decides nesting: a node's code is emitted inside
//! its dominator; a node with two or more forward predecessors (a merge node)
//! is emitted right after the code of its immediate dominator, and branches to
//! it become `goto` to the label in front of it; a loop header wraps its
//! dominated nodes in `while (true)`, and back edges become `continue`.
//! Every `goto` this leaves jumps out of nested statements to a label in an
//! enclosing sequence, which C# allows. Cleanup then removes `goto`s that only
//! fall through and labels nothing jumps to, and rewrites loop shapes.

mod gotos;

use fathom_cil::det::HashSet;

use gotos::{combine_if_gotos, duplicate_small_returns, pull_try_catch_tail, skips_to_else};

#[derive(Clone, Debug, PartialEq)]
pub enum Stmt {
    Line(String),
    /// Lines written in the goto form, kept as one opaque piece.
    Raw(Vec<String>),
    Label(String),
    Goto(String),
    Continue,
    Break,
    If {
        cond: String,
        then: Vec<Stmt>,
        otherwise: Vec<Stmt>,
    },
    /// `while (cond) { body }`; `cond` is `true` for an endless loop.
    Loop {
        cond: String,
        body: Vec<Stmt>,
    },
    /// `do { body } while (cond);`
    DoWhile {
        body: Vec<Stmt>,
        cond: String,
    },
    Switch {
        value: String,
        cases: Vec<(String, Vec<Stmt>)>,
    },
    /// `try` with its handlers, or with none a block under another header
    /// (`fixed (...)`).
    Try {
        head: String,
        body: Vec<Stmt>,
        /// The header (`catch (T e)`, `catch`, `finally`) and body of each handler.
        handlers: Vec<(String, Vec<Stmt>)>,
    },
}

/// A node of the graph being structured.
pub struct Graph {
    pub successors: Vec<Vec<usize>>,
    pub entry: usize,
    /// Nodes whose every successor must be treated as a merge node, because
    /// the node is a statement that ends by jumping (a `try`).
    pub forced_merge_sources: HashSet<usize>,
    /// Nodes whose successors are reached from inside a `switch` section.
    pub switch_sources: HashSet<usize>,
}

/// The analysis Ramsey's translation needs.
pub struct Analysis {
    pub rpo: Vec<usize>,
    /// Reverse postorder number of each node; `usize::MAX` if unreachable.
    pub order: Vec<usize>,
    pub idom: Vec<usize>,
    pub children: Vec<Vec<usize>>,
    pub loop_headers: HashSet<usize>,
    pub merge: HashSet<usize>,
}

impl Analysis {
    /// `None` when some node is unreachable from the entry or the graph is
    /// irreducible; the caller then keeps the plain goto form.
    pub fn new(graph: &Graph) -> Option<Self> {
        let n = graph.successors.len();
        let mut order = vec![usize::MAX; n];
        let mut postorder = Vec::with_capacity(n);
        let mut visited = vec![false; n];
        // Iterative depth-first search.
        let mut stack = vec![(graph.entry, 0usize)];
        visited[graph.entry] = true;
        while let Some((node, next)) = stack.pop() {
            if next < graph.successors[node].len() {
                stack.push((node, next + 1));
                let successor = graph.successors[node][next];
                if !visited[successor] {
                    visited[successor] = true;
                    stack.push((successor, 0));
                }
            } else {
                postorder.push(node);
            }
        }
        // Nodes the entry does not reach are left out: nothing jumps to
        // them, and they are not written.
        let rpo: Vec<usize> = postorder.into_iter().rev().collect();
        for (index, &node) in rpo.iter().enumerate() {
            order[node] = index;
        }
        let reached = |node: usize| order[node] != usize::MAX;
        let mut predecessors = vec![Vec::new(); n];
        for (node, successors) in graph.successors.iter().enumerate() {
            if !reached(node) {
                continue;
            }
            for &successor in successors {
                predecessors[successor].push(node);
            }
        }
        // Cooper, Harvey and Kennedy's iterative dominators.
        let mut idom = vec![usize::MAX; n];
        idom[graph.entry] = graph.entry;
        let mut changed = true;
        while changed {
            changed = false;
            for &node in rpo.iter().skip(1) {
                let mut new = usize::MAX;
                for &pred in &predecessors[node] {
                    if idom[pred] == usize::MAX {
                        continue;
                    }
                    new = if new == usize::MAX {
                        pred
                    } else {
                        intersect(&idom, &order, pred, new)
                    };
                }
                if new != idom[node] {
                    idom[node] = new;
                    changed = true;
                }
            }
        }
        let dominates = |a: usize, mut b: usize| loop {
            if a == b {
                return true;
            }
            if b == graph.entry {
                return false;
            }
            b = idom[b];
        };
        let mut loop_headers = HashSet::default();
        let mut forward_preds = vec![0usize; n];
        for (node, successors) in graph.successors.iter().enumerate() {
            if !reached(node) {
                continue;
            }
            for &successor in successors {
                if order[successor] <= order[node] {
                    if !dominates(successor, node) {
                        return None; // irreducible
                    }
                    loop_headers.insert(successor);
                } else {
                    forward_preds[successor] += 1;
                }
            }
        }
        let mut merge = HashSet::default();
        for (node, &count) in forward_preds.iter().enumerate() {
            if node != graph.entry && count >= 2 {
                merge.insert(node);
            }
        }
        for &source in graph
            .forced_merge_sources
            .iter()
            .chain(&graph.switch_sources)
        {
            if !reached(source) {
                continue;
            }
            for &successor in &graph.successors[source] {
                if order[successor] > order[source] {
                    merge.insert(successor);
                }
            }
        }
        let mut children = vec![Vec::new(); n];
        for &node in &rpo {
            if node != graph.entry {
                children[idom[node]].push(node);
            }
        }
        Some(Self {
            rpo,
            order,
            idom,
            children,
            loop_headers,
            merge,
        })
    }
}

fn intersect(idom: &[usize], order: &[usize], mut a: usize, mut b: usize) -> usize {
    while a != b {
        while order[a] > order[b] {
            a = idom[a];
        }
        while order[b] > order[a] {
            b = idom[b];
        }
    }
    a
}

/// Writes statements as indented lines.
pub fn print(stmts: &[Stmt], indent: usize, out: &mut Vec<String>) {
    let pad = "    ".repeat(indent);
    for stmt in stmts {
        match stmt {
            Stmt::Line(text) => out.push(format!("{pad}{}", tidy(text))),
            Stmt::Raw(lines) => out.extend(lines.iter().map(|line| {
                let indent = &line[..line.len() - line.trim_start().len()];
                format!("{pad}{indent}{}", tidy(line.trim_start()))
            })),
            Stmt::Label(label) => out.push(format!("{pad}{label}: ;")),
            Stmt::Goto(label) => out.push(format!("{pad}goto {label};")),
            Stmt::Continue => out.push(format!("{pad}continue;")),
            Stmt::Break => out.push(format!("{pad}break;")),
            Stmt::If {
                cond,
                then,
                otherwise,
            } => {
                out.push(format!("{pad}if {}", wrap(cond)));
                out.push(format!("{pad}{{"));
                print(then, indent + 1, out);
                out.push(format!("{pad}}}"));
                if !otherwise.is_empty() {
                    // `else if` chains read better than nested blocks.
                    if let [Stmt::If { .. }] = otherwise.as_slice() {
                        let mut nested = Vec::new();
                        print(otherwise, indent, &mut nested);
                        if let Some(first) = nested.first_mut() {
                            *first = format!("{pad}else {}", first.trim_start());
                        }
                        out.extend(nested);
                    } else {
                        out.push(format!("{pad}else"));
                        out.push(format!("{pad}{{"));
                        print(otherwise, indent + 1, out);
                        out.push(format!("{pad}}}"));
                    }
                }
            }
            Stmt::Loop { cond, body } => {
                out.push(format!("{pad}while {}", wrap(cond)));
                out.push(format!("{pad}{{"));
                print(body, indent + 1, out);
                out.push(format!("{pad}}}"));
            }
            Stmt::DoWhile { body, cond } => {
                out.push(format!("{pad}do"));
                out.push(format!("{pad}{{"));
                print(body, indent + 1, out);
                out.push(format!("{pad}}}"));
                out.push(format!("{pad}while {};", wrap(cond)));
            }
            Stmt::Switch { value, cases } => {
                out.push(format!("{pad}switch ({value})"));
                out.push(format!("{pad}{{"));
                for (label, body) in cases {
                    for line in label.lines() {
                        out.push(format!("{pad}    {line}"));
                    }
                    print(body, indent + 2, out);
                }
                out.push(format!("{pad}}}"));
            }
            Stmt::Try {
                head,
                body,
                handlers,
            } => {
                out.push(format!("{pad}{head}"));
                out.push(format!("{pad}{{"));
                print(body, indent + 1, out);
                out.push(format!("{pad}}}"));
                for (header, body) in handlers {
                    out.push(format!("{pad}{header}"));
                    out.push(format!("{pad}{{"));
                    print(body, indent + 1, out);
                    out.push(format!("{pad}}}"));
                }
            }
        }
    }
}

fn wrap(cond: &str) -> String {
    format!("({})", strip_parens(cond))
}

/// Whether `text` is one parenthesized expression: its first `(` closes at
/// its end (string and character literals skipped).
pub fn wrapped(text: &str) -> bool {
    if !text.starts_with('(') || !text.ends_with(')') {
        return false;
    }
    let bytes = text.as_bytes();
    let mut depth = 0i32;
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'"' | b'\'' => {
                let quote = bytes[i];
                let verbatim = i > 0 && bytes[i - 1] == b'@';
                i += 1;
                while i < bytes.len() && bytes[i] != quote {
                    if bytes[i] == b'\\' && !verbatim {
                        i += 1;
                    }
                    i += 1;
                }
            }
            b'(' => depth += 1,
            b')' => {
                depth -= 1;
                if depth == 0 && i != bytes.len() - 1 {
                    return false;
                }
            }
            _ => {}
        }
        i += 1;
    }
    depth == 0
}

/// `text` without the parentheses around all of it, unless they make a
/// tuple.
pub fn strip_parens(text: &str) -> &str {
    let mut text = text.trim();
    while wrapped(text) {
        let inner = &text[1..text.len() - 1];
        if crate::ctor::top_level_comma(inner).is_some() {
            break;
        }
        text = inner.trim();
    }
    text
}

/// A statement without parentheses around the whole value it returns,
/// throws or assigns, where any expression may stand.
pub fn tidy(line: &str) -> String {
    for keyword in ["return ", "throw "] {
        if let Some(value) = line.strip_prefix(keyword).and_then(|r| r.strip_suffix(';')) {
            return format!("{keyword}{};", strip_parens(value));
        }
    }
    if let Some((left, right)) = crate::ctor::assignment(line) {
        let right = strip_parens(right);
        if !line.contains('"')
            && !line.contains('\'')
            && let Some(compound) = compound_assignment(left, right)
        {
            return compound;
        }
        return format!("{left} = {right};");
    }
    line.to_string()
}

/// `x = x + 1;` as `x++;`, `x = x op e;` as `x op= e;`, for a variable `x`
/// (a name or a path of names) and an operand `e` the operator would not
/// split differently.
fn compound_assignment(left: &str, right: &str) -> Option<String> {
    let variable = !left.is_empty()
        && left.split('.').all(|part| {
            !part.is_empty()
                && part
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'@')
        });
    if !variable {
        return None;
    }
    let rest = right.strip_prefix(left)?;
    for op in ["<<", ">>", "+", "-", "*", "/", "%", "&", "|", "^"] {
        let Some(operand) = rest.strip_prefix(&format!(" {op} ")) else {
            continue;
        };
        if operand == "1" && (op == "+" || op == "-") {
            return Some(format!("{left}{op}{op};"));
        }
        // The operand must be one term: a name, literal, call or
        // parenthesized expression, not `a - b` (x - a - b is not x -= a - b).
        let atom = wrapped(operand)
            || operand
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'.' || b == b'@')
            || (operand.ends_with(')') && !operand.contains(' ') && !operand.starts_with('('));
        if atom && !operand.is_empty() {
            return Some(format!("{left} {op}= {operand};"));
        }
        return None;
    }
    None
}

/// Whether the first `(` of `text` closes at its last character.
fn balanced_outer(text: &str) -> bool {
    let mut depth = 0i32;
    for (index, c) in text.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 && index + 1 != text.len() {
                    return false;
                }
            }
            _ => {}
        }
    }
    depth == 0
}

/// What follows a sequence when control falls off its end.
#[derive(Clone, Copy, PartialEq)]
enum Next<'a> {
    /// Control continues at these labels (the statement after).
    Labels(&'a [String]),
    /// The end of a loop body: control goes back to the loop's test.
    LoopTop,
    /// Nothing may follow (a switch section): keep every jump.
    Nothing,
}

/// Simplifies statements in place until nothing changes.
pub fn simplify(stmts: &mut Vec<Stmt>) {
    loop {
        let before = stmts.clone();
        drop_fallthrough_jumps(stmts, Next::Labels(&[]));
        let mut used = HashSet::default();
        collect_targets(stmts, &mut used);
        remove_unused_labels(stmts, &used);
        hoist_guards(stmts);
        pull_try_catch_tail(stmts);
        recover_switch_breaks(stmts);
        loop_top_continues(stmts);
        recover_loops(stmts);
        tidy_ifs(stmts);
        duplicate_small_returns(stmts);
        combine_if_gotos(stmts);
        skips_to_else(stmts);
        drop_unreachable(stmts);
        if *stmts == before {
            break;
        }
    }
}

/// Labels at the start of `stmts[from..]`, which a fallthrough would reach.
fn leading_labels(stmts: &[Stmt], from: usize) -> Vec<String> {
    stmts[from..]
        .iter()
        .map_while(|s| {
            if let Stmt::Label(label) = s {
                Some(label.clone())
            } else {
                None
            }
        })
        .collect()
}

fn drop_fallthrough_jumps(stmts: &mut Vec<Stmt>, next: Next) {
    let mut index = 0;
    while index < stmts.len() {
        let after_labels;
        let follow: Next = if index + 1 < stmts.len() {
            after_labels = leading_labels(stmts, index + 1);
            if after_labels.is_empty() {
                Next::Nothing
            } else {
                Next::Labels(&after_labels)
            }
        } else {
            next
        };
        let redundant = match (&stmts[index], follow) {
            (Stmt::Goto(label), Next::Labels(labels)) => labels.contains(label),
            (Stmt::Continue, Next::LoopTop) => true,
            _ => false,
        };
        if redundant {
            stmts.remove(index);
            continue;
        }
        match &mut stmts[index] {
            Stmt::If {
                then, otherwise, ..
            } => {
                drop_fallthrough_jumps(then, follow);
                drop_fallthrough_jumps(otherwise, follow);
            }
            Stmt::Loop { body, .. } => drop_fallthrough_jumps(body, Next::LoopTop),
            Stmt::DoWhile { body, .. } => drop_fallthrough_jumps(body, Next::Nothing),
            Stmt::Switch { cases, .. } => {
                for (_, body) in cases {
                    drop_fallthrough_jumps(body, Next::Nothing);
                }
            }
            Stmt::Try { body, handlers, .. } => {
                drop_fallthrough_jumps(body, follow);
                for (header, body) in handlers {
                    // Leaving a finally normally ends it; a fault handler's
                    // body is followed by the rethrow already in it.
                    let handler_follow = if header == "finally" {
                        Next::Nothing
                    } else {
                        follow
                    };
                    drop_fallthrough_jumps(body, handler_follow);
                }
            }
            _ => {}
        }
        index += 1;
    }
}

fn collect_targets(stmts: &[Stmt], used: &mut HashSet<String>) {
    for stmt in stmts {
        match stmt {
            Stmt::Goto(label) => {
                used.insert(label.clone());
            }
            Stmt::Line(_) | Stmt::Raw(_) => {
                // Gotos written by block code (endfinally, exits) are text.
                let text = match stmt {
                    Stmt::Raw(lines) => lines.join("\n"),
                    Stmt::Line(text) => text.clone(),
                    _ => unreachable!(),
                };
                for part in text.split("goto ").skip(1) {
                    let label: String = part
                        .chars()
                        .take_while(|c| c.is_alphanumeric() || *c == '_')
                        .collect();
                    used.insert(label);
                }
            }
            Stmt::If {
                then, otherwise, ..
            } => {
                collect_targets(then, used);
                collect_targets(otherwise, used);
            }
            Stmt::Loop { body, .. } | Stmt::DoWhile { body, .. } => collect_targets(body, used),
            Stmt::Switch { cases, .. } => cases
                .iter()
                .for_each(|(_, body)| collect_targets(body, used)),
            Stmt::Try { body, handlers, .. } => {
                collect_targets(body, used);
                handlers
                    .iter()
                    .for_each(|(_, body)| collect_targets(body, used));
            }
            _ => {}
        }
    }
}

/// The labels placed anywhere in `stmts`.
fn collect_labels(stmts: &[Stmt], labels: &mut HashSet<String>) {
    for stmt in stmts {
        match stmt {
            Stmt::Label(label) => {
                labels.insert(label.clone());
            }
            Stmt::If {
                then, otherwise, ..
            } => {
                collect_labels(then, labels);
                collect_labels(otherwise, labels);
            }
            Stmt::Loop { body, .. } | Stmt::DoWhile { body, .. } => collect_labels(body, labels),
            Stmt::Switch { cases, .. } => cases
                .iter()
                .for_each(|(_, body)| collect_labels(body, labels)),
            Stmt::Try { body, handlers, .. } => {
                collect_labels(body, labels);
                handlers
                    .iter()
                    .for_each(|(_, body)| collect_labels(body, labels));
            }
            _ => {}
        }
    }
}

/// Whether code in `from` jumps to a label in `into`: moving either out of
/// the statement holding both would jump into a block, which C# does not
/// allow.
fn jumps_into(from: &[Stmt], into: &[Stmt]) -> bool {
    let (mut targets, mut labels) = (HashSet::default(), HashSet::default());
    collect_targets(from, &mut targets);
    collect_labels(into, &mut labels);
    !targets.is_disjoint(&labels)
}

fn remove_unused_labels(stmts: &mut Vec<Stmt>, used: &HashSet<String>) {
    stmts.retain(|s| !matches!(s, Stmt::Label(label) if !used.contains(label)));
    for stmt in stmts.iter_mut() {
        match stmt {
            Stmt::If {
                then, otherwise, ..
            } => {
                remove_unused_labels(then, used);
                remove_unused_labels(otherwise, used);
            }
            Stmt::Loop { body, .. } | Stmt::DoWhile { body, .. } => {
                remove_unused_labels(body, used)
            }
            Stmt::Switch { cases, .. } => cases
                .iter_mut()
                .for_each(|(_, body)| remove_unused_labels(body, used)),
            Stmt::Try { body, handlers, .. } => {
                remove_unused_labels(body, used);
                handlers
                    .iter_mut()
                    .for_each(|(_, body)| remove_unused_labels(body, used));
            }
            _ => {}
        }
    }
}

pub fn ends_in_jump(stmts: &[Stmt]) -> bool {
    match stmts.last() {
        Some(Stmt::Goto(_) | Stmt::Continue | Stmt::Break) => true,
        Some(Stmt::Line(text)) => {
            // The keyword, not a variable named `returned` or `throwInst`.
            let text = text.trim_start();
            text.starts_with("yield break;")
                || ["return", "throw", "goto"].iter().any(|keyword| {
                    text.strip_prefix(keyword)
                        .is_some_and(|rest| rest.starts_with([' ', ';', '(']))
                })
        }
        Some(Stmt::If {
            then, otherwise, ..
        }) => ends_in_jump(then) && !otherwise.is_empty() && ends_in_jump(otherwise),
        Some(Stmt::Loop { cond, body }) => cond == "true" && !contains_break(body),
        _ => false,
    }
}

fn contains_break(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match s {
        Stmt::Break => true,
        Stmt::If {
            then, otherwise, ..
        } => contains_break(then) || contains_break(otherwise),
        Stmt::Try { body, handlers, .. } => {
            contains_break(body) || handlers.iter().any(|(_, b)| contains_break(b))
        }
        // A nested loop or switch owns its own breaks.
        _ => false,
    })
}

/// Removes statements after an unconditional jump until the next label.
fn drop_unreachable(stmts: &mut Vec<Stmt>) {
    let mut index = 0;
    while index < stmts.len() {
        if ends_in_jump(&stmts[..=index]) {
            let mut end = index + 1;
            while end < stmts.len() && !matches!(stmts[end], Stmt::Label(_)) {
                end += 1;
            }
            stmts.drain(index + 1..end);
        }
        match &mut stmts[index] {
            Stmt::If {
                then, otherwise, ..
            } => {
                drop_unreachable(then);
                drop_unreachable(otherwise);
            }
            Stmt::Loop { body, .. } | Stmt::DoWhile { body, .. } => drop_unreachable(body),
            Stmt::Switch { cases, .. } => cases
                .iter_mut()
                .for_each(|(_, body)| drop_unreachable(body)),
            Stmt::Try { body, handlers, .. } => {
                drop_unreachable(body);
                handlers
                    .iter_mut()
                    .for_each(|(_, body)| drop_unreachable(body));
            }
            _ => {}
        }
        index += 1;
    }
}

/// Finds the single top-level ` == ` or ` != ` in `plain`, outside string/char
/// literals and `()`/`[]`/`{}` brackets, when no other top-level binary or
/// logical operator competes with it. Generic angle brackets (`M<T>()`) stay
/// unspaced and do not block flipping.
fn top_level_equality(plain: &str) -> Option<(usize, &'static str, &'static str)> {
    let bytes = plain.as_bytes();
    let mut depth = 0i32;
    let mut i = 0;
    let mut found: Option<(usize, &'static str, &'static str)> = None;
    while i < bytes.len() {
        match bytes[i] {
            b'"' | b'\'' => {
                let quote = bytes[i];
                let verbatim = quote == b'"' && i > 0 && bytes[i - 1] == b'@';
                i += 1;
                while i < bytes.len() {
                    if bytes[i] == quote {
                        if verbatim && bytes.get(i + 1) == Some(&b'"') {
                            i += 2;
                            continue;
                        }
                        break;
                    }
                    if bytes[i] == b'\\' && !verbatim {
                        i += 1;
                    }
                    i += 1;
                }
            }
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth -= 1,
            b if depth == 0 && b.is_ascii() => {
                let tail = &plain[i..];
                if tail.starts_with(" == ") {
                    if found.is_some() {
                        return None;
                    }
                    found = Some((i, " == ", " != "));
                    i += 4;
                    continue;
                }
                if tail.starts_with(" != ") {
                    if found.is_some() {
                        return None;
                    }
                    found = Some((i, " != ", " == "));
                    i += 4;
                    continue;
                }
                if [
                    " && ", " || ", " & ", " | ", " ^ ", " ? ", " : ", " ?? ", " = ", " < ", " > ",
                    " <= ", " >= ", " is ", " as ",
                ]
                .iter()
                .any(|op| tail.starts_with(op))
                    || tail.starts_with("&&")
                    || tail.starts_with("||")
                    || (bytes[i] == b'!' && bytes.get(i + 1) != Some(&b'='))
                {
                    return None;
                }
            }
            _ => {}
        }
        i += 1;
    }
    if depth == 0 { found } else { None }
}

/// A condition as an operand of `&&`: parenthesized when it holds an
/// operator that binds less tightly.
fn and_operand(cond: &str) -> String {
    let cond = strip_parens(cond);
    let bytes = cond.as_bytes();
    let mut depth = 0i32;
    let mut i = 0;
    let mut loose = false;
    while i < bytes.len() {
        match bytes[i] {
            b'"' | b'\'' => {
                let quote = bytes[i];
                i += 1;
                while i < bytes.len() && bytes[i] != quote {
                    if bytes[i] == b'\\' {
                        i += 1;
                    }
                    i += 1;
                }
            }
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth -= 1,
            b'|' if depth == 0 && bytes.get(i + 1) == Some(&b'|') => loose = true,
            b'?' | b'=' if depth == 0 => {
                // `?.` and comparisons bind tighter; `?:`, `??`, `=`, `=>`
                // do not.
                let next = bytes.get(i + 1).copied();
                let prev = if i > 0 { bytes[i - 1] } else { b' ' };
                let comparison = bytes[i] == b'='
                    && (next == Some(b'=') || matches!(prev, b'=' | b'!' | b'<' | b'>'));
                let member = bytes[i] == b'?' && matches!(next, Some(b'.') | Some(b'['));
                if !comparison && !member {
                    loose = true;
                }
            }
            _ => {}
        }
        i += 1;
    }
    if loose {
        format!("({cond})")
    } else {
        cond.to_string()
    }
}

pub fn negate(cond: &str) -> String {
    // `a == b` and `a != b` are each other's negation for every type, NaN
    // included; the orderings are not.
    let plain = strip_parens(cond);
    if and_operand(plain) == plain
        && let Some((at, from, to)) = top_level_equality(plain)
    {
        return format!("{}{to}{}", &plain[..at], &plain[at + from.len()..]);
    }
    if let Some(inner) = unwrap_negation(plain) {
        return inner.to_string();
    }
    format!("!{}", wrap(cond))
}

/// If `expr` (after stripping outer parens) is `!inner`, returns `inner`
/// (with outer parens stripped) without flipping comparison operators.
pub fn unwrap_negation(expr: &str) -> Option<&str> {
    let plain = strip_parens(expr.trim());
    let inner = plain.strip_prefix('!')?.trim();
    let path = |text: &str| {
        !text.is_empty()
            && text
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'.')
    };
    // A call of a member path whose argument list ends the text.
    let call = inner
        .find('(')
        .is_some_and(|at| path(&inner[..at]) && balanced_outer(&inner[at..]));
    if (inner.starts_with('(') && balanced_outer(inner)) || path(inner) || call {
        Some(strip_parens(inner))
    } else {
        None
    }
}

/// `if (c) {} else { X }` becomes `if (!c) { X }`; empty ifs with no side
/// effect in their condition stay (the condition may have one). An `if`
/// whose only statement is another `if`, neither with an else, tests both
/// with `&&`.
fn tidy_ifs(stmts: &mut [Stmt]) {
    for stmt in stmts.iter_mut() {
        if let Stmt::If {
            cond,
            then,
            otherwise,
        } = stmt
        {
            tidy_ifs(then);
            tidy_ifs(otherwise);
            if then.is_empty() && !otherwise.is_empty() {
                *cond = negate(cond);
                std::mem::swap(then, otherwise);
            }
            if otherwise.is_empty()
                && let [
                    Stmt::If {
                        cond: inner,
                        then: inner_then,
                        otherwise: inner_otherwise,
                    },
                ] = then.as_slice()
                && inner_otherwise.is_empty()
            {
                *cond = format!("{} && {}", and_operand(cond), and_operand(inner));
                *then = inner_then.clone();
            }
        }
        match stmt {
            Stmt::Loop { body, .. } | Stmt::DoWhile { body, .. } => tidy_ifs(body),
            Stmt::Switch { cases, .. } => cases.iter_mut().for_each(|(_, body)| tidy_ifs(body)),
            Stmt::Try { body, handlers, .. } => {
                tidy_ifs(body);
                handlers.iter_mut().for_each(|(_, body)| tidy_ifs(body));
            }
            _ => {}
        }
    }
}

/// Whether `stmts` contain a `break` or `continue` that belongs to an
/// enclosing loop (not to a loop or switch inside them).
fn has_loop_jump(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match s {
        Stmt::Break | Stmt::Continue => true,
        Stmt::If {
            then, otherwise, ..
        } => has_loop_jump(then) || has_loop_jump(otherwise),
        Stmt::Try { body, handlers, .. } => {
            has_loop_jump(body) || handlers.iter().any(|(_, b)| has_loop_jump(b))
        }
        Stmt::Switch { cases, .. } => cases
            .iter()
            .any(|(_, b)| b.iter().any(|s| matches!(s, Stmt::Continue)) || has_continue_deep(b)),
        _ => false,
    })
}

fn has_continue_deep(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match s {
        Stmt::Continue => true,
        Stmt::If {
            then, otherwise, ..
        } => has_continue_deep(then) || has_continue_deep(otherwise),
        Stmt::Try { body, handlers, .. } => {
            has_continue_deep(body) || handlers.iter().any(|(_, b)| has_continue_deep(b))
        }
        Stmt::Switch { cases, .. } => cases.iter().any(|(_, b)| has_continue_deep(b)),
        _ => false,
    })
}

/// `if (c) { A } else { B }` where B always jumps becomes `if (!c) { B } A`,
/// and where A always jumps becomes `if (c) { A } B`: the branch that leaves
/// stays inside, the one that continues follows the if.
fn hoist_guards(stmts: &mut Vec<Stmt>) {
    let mut index = 0;
    while index < stmts.len() {
        let mut hoisted = None;
        if let Stmt::If {
            cond,
            then,
            otherwise,
        } = &mut stmts[index]
        {
            if !otherwise.is_empty() && ends_in_jump(otherwise) && !ends_in_jump(then) {
                let continuing = std::mem::take(then);
                *then = std::mem::take(otherwise);
                *cond = negate(cond);
                hoisted = Some(continuing);
            } else if !otherwise.is_empty() && ends_in_jump(then) {
                hoisted = Some(std::mem::take(otherwise));
            }
        }
        if let Some(rest) = hoisted {
            let count = rest.len();
            stmts.splice(index + 1..index + 1, rest);
            // The hoisted statements are revisited as part of this sequence.
            let _ = count;
        }
        match &mut stmts[index] {
            Stmt::If {
                then, otherwise, ..
            } => {
                hoist_guards(then);
                hoist_guards(otherwise);
            }
            Stmt::Loop { body, .. } | Stmt::DoWhile { body, .. } => hoist_guards(body),
            Stmt::Switch { cases, .. } => cases.iter_mut().for_each(|(_, body)| hoist_guards(body)),
            Stmt::Try { body, handlers, .. } => {
                hoist_guards(body);
                handlers.iter_mut().for_each(|(_, body)| hoist_guards(body));
            }
            _ => {}
        }
        index += 1;
    }
}

/// In a switch, `goto L` where L follows the switch becomes `break`, and a
/// section that only breaks is dropped when there is no default: the value
/// then reaches the code after the switch, as the break did.
fn recover_switch_breaks(stmts: &mut [Stmt]) {
    recover_switch_breaks_in(stmts, &[]);
}

/// `outer_after`: the labels falling off the end of `stmts` reaches.
fn recover_switch_breaks_in(stmts: &mut [Stmt], outer_after: &[String]) {
    for index in 0..stmts.len() {
        let after = if index + 1 < stmts.len() {
            leading_labels(stmts, index + 1)
        } else {
            outer_after.to_vec()
        };
        if let Stmt::Switch { cases, .. } = &mut stmts[index] {
            for (_, body) in cases.iter_mut() {
                if !after.is_empty() {
                    replace_exits(body, &after);
                }
            }
            // Without a default; with one, breaking is not what it does.
            if !cases
                .iter()
                .any(|(label, _)| label.lines().any(|l| l == "default:"))
            {
                cases.retain(|(_, body)| body.as_slice() != [Stmt::Break]);
            }
        }
        match &mut stmts[index] {
            Stmt::If {
                then, otherwise, ..
            } => {
                recover_switch_breaks_in(then, &after);
                recover_switch_breaks_in(otherwise, &after);
            }
            Stmt::Loop { body, .. } | Stmt::DoWhile { body, .. } => recover_switch_breaks(body),
            Stmt::Switch { cases, .. } => cases
                .iter_mut()
                .for_each(|(_, body)| recover_switch_breaks(body)),
            Stmt::Try { body, handlers, .. } => {
                recover_switch_breaks_in(body, &after);
                handlers.iter_mut().for_each(|(header, body)| {
                    let after: &[String] = if header == "finally" { &[] } else { &after };
                    recover_switch_breaks_in(body, after)
                });
            }
            _ => {}
        }
    }
}

/// Rewrites `while (true)` loops whose first statement exits to the label
/// right after the loop into `while (!c)`, turning other exits to that label
/// (including across an enclosing `if` or `try`/`catch` when the loop is the
/// last statement in it) into `break`.
fn recover_loops(stmts: &mut Vec<Stmt>) {
    recover_loops_in(stmts, &[]);
}

fn recover_loops_in(stmts: &mut Vec<Stmt>, outer_after: &[String]) {
    for index in 0..stmts.len() {
        let after = if index + 1 < stmts.len() {
            leading_labels(stmts, index + 1)
        } else {
            outer_after.to_vec()
        };
        if !after.is_empty() {
            match &mut stmts[index] {
                Stmt::Loop { cond, body } => {
                    // Exits to the label after the loop become `break`, unless a
                    // nested loop or switch would capture the break.
                    replace_exits(body, &after);
                    if cond == "true"
                        && let Some(Stmt::If {
                            cond: test,
                            then,
                            otherwise,
                        }) = body.first()
                        && otherwise.is_empty()
                        && then.as_slice() == [Stmt::Break]
                    {
                        let test = negate(test);
                        body.remove(0);
                        *cond = test;
                    }
                }
                Stmt::DoWhile { body, .. } => {
                    replace_exits(body, &after);
                }
                _ => {}
            }
        }
        // `while (true) { if (c) { B } rest }` where B always leaves and
        // nothing in the loop breaks out: `while (!c) { rest } B`.
        let mut exit = None;
        if let Stmt::Loop { cond, body } = &mut stmts[index]
            && cond == "true"
            && let Some(Stmt::If {
                cond: test,
                then,
                otherwise,
            }) = body.first()
        {
            let rest_breaks = contains_break(&body[1..]);
            let trimmed_then = if then.last() == Some(&Stmt::Break) {
                &then[..then.len() - 1]
            } else {
                then.as_slice()
            };
            if otherwise.is_empty()
                && ends_in_jump(then)
                && !has_loop_jump(trimmed_then)
                && !rest_breaks
                && !then.is_empty()
                && !jumps_into(then, &body[1..])
                && !jumps_into(&body[1..], then)
            {
                let test = negate(test);
                let Stmt::If { mut then, .. } = body.remove(0) else {
                    unreachable!()
                };
                if then.last() == Some(&Stmt::Break) {
                    then.pop();
                }
                *cond = test;
                exit = Some(then);
            }
        }
        // `while (true) { if (c) { B; continue; } R }` where R leaves the
        // loop and holds no other jump of it: `while (c) { B } R`.
        if let Stmt::Loop { cond, body } = &mut stmts[index]
            && cond == "true"
            && let [
                Stmt::If {
                    cond: test,
                    then,
                    otherwise,
                },
                rest @ ..,
            ] = body.as_slice()
            && otherwise.is_empty()
            && then.last() == Some(&Stmt::Continue)
            && !rest.is_empty()
            && ends_in_jump(rest)
            && !has_loop_jump(&rest[..rest.len() - 1])
            && !matches!(rest.last(), Some(Stmt::Continue))
            && !jumps_into(then, rest)
            && !jumps_into(rest, then)
        {
            let test = test.clone();
            let mut then = then.clone();
            then.pop();
            let mut rest = rest.to_vec();
            if rest.last() == Some(&Stmt::Break) {
                rest.pop();
            }
            // A last statement that is itself a jump of the loop (an `if`
            // ending in break) is not moved out.
            if !has_loop_jump(&rest) {
                *cond = test;
                *body = then;
                exit = Some(rest);
            }
        }
        // `while (true) { if (c) { B } else { R } }` where R leaves the loop
        // and B falls back to its top: `while (c) { B } R`.
        if exit.is_none()
            && let Stmt::Loop { cond, body } = &mut stmts[index]
            && cond == "true"
            && let [Stmt::If {
                cond: test,
                then,
                otherwise,
            }] = body.as_slice()
            && !otherwise.is_empty()
            && ends_in_jump(otherwise)
            && !has_loop_jump(otherwise)
            && !ends_in_jump(then)
            // A break in B would now run R.
            && !contains_break(then)
            && !jumps_into(then, otherwise)
            && !jumps_into(otherwise, then)
        {
            let test = test.clone();
            let mut then = then.clone();
            if then.last() == Some(&Stmt::Continue) {
                then.pop();
            }
            let rest = otherwise.clone();
            *cond = test;
            *body = then;
            exit = Some(rest);
        }
        // `while (true) { rest; if (c) { B } }` where B always leaves:
        // `do { rest } while (!c); B`.
        if exit.is_none()
            && let Stmt::Loop { cond, body } = &stmts[index]
            && cond == "true"
            && body.len() >= 2
            && let Some(Stmt::If {
                cond: test,
                then,
                otherwise,
            }) = body.last()
        {
            let rest = &body[..body.len() - 1];
            let trimmed_then = if then.last() == Some(&Stmt::Break) {
                &then[..then.len() - 1]
            } else {
                then.as_slice()
            };
            if otherwise.is_empty()
                && !then.is_empty()
                && ends_in_jump(then)
                && !has_loop_jump(trimmed_then)
                && !has_continue_deep(rest)
                && (trimmed_then.is_empty() || !contains_break(rest))
                && !jumps_into(rest, then)
                && !jumps_into(then, rest)
                && !declares_used_in(rest, test, trimmed_then)
            {
                let do_cond = negate(test);
                let do_body = rest.to_vec();
                let tail = trimmed_then.to_vec();
                stmts[index] = Stmt::DoWhile {
                    body: do_body,
                    cond: do_cond,
                };
                if !tail.is_empty() {
                    exit = Some(tail);
                }
            }
        }
        // `while (true) { prefix; if (c) { continue; } exit_tail }` where
        // exit_tail always leaves: `do { prefix } while (c); exit_tail`.
        if exit.is_none()
            && let Stmt::Loop { cond, body } = &stmts[index]
            && cond == "true"
            && body.len() >= 3
            && let Some(p) = (1..body.len() - 1).rev().find(|&k| {
                matches!(
                    &body[k],
                    Stmt::If {
                        then,
                        otherwise,
                        ..
                    } if otherwise.is_empty() && then.as_slice() == [Stmt::Continue]
                )
            })
            && let Stmt::If { cond: test, .. } = &body[p]
        {
            let prefix = &body[..p];
            let exit_tail = &body[p + 1..];
            let trimmed_tail = if exit_tail.last() == Some(&Stmt::Break) {
                &exit_tail[..exit_tail.len() - 1]
            } else {
                exit_tail
            };
            if !exit_tail.is_empty()
                && ends_in_jump(exit_tail)
                && !has_loop_jump(trimmed_tail)
                && !has_continue_deep(prefix)
                && !contains_break(prefix)
                && !jumps_into(prefix, exit_tail)
                && !jumps_into(exit_tail, prefix)
                && !declares_used_in(prefix, test, trimmed_tail)
            {
                let do_cond = test.clone();
                let do_body = prefix.to_vec();
                let tail = trimmed_tail.to_vec();
                stmts[index] = Stmt::DoWhile {
                    body: do_body,
                    cond: do_cond,
                };
                if !tail.is_empty() {
                    exit = Some(tail);
                }
            }
        }
        if let Some(exit) = exit {
            stmts.splice(index + 1..index + 1, exit);
        }
        let child_after = if index + 1 < stmts.len() {
            leading_labels(stmts, index + 1)
        } else {
            outer_after.to_vec()
        };
        match &mut stmts[index] {
            Stmt::If {
                then, otherwise, ..
            } => {
                recover_loops_in(then, &child_after);
                recover_loops_in(otherwise, &child_after);
            }
            Stmt::Loop { body, .. } | Stmt::DoWhile { body, .. } => recover_loops_in(body, &[]),
            Stmt::Switch { cases, .. } => cases
                .iter_mut()
                .for_each(|(_, body)| recover_loops_in(body, &[])),
            Stmt::Try { body, handlers, .. } => {
                recover_loops_in(body, &child_after);
                for (header, body) in handlers.iter_mut() {
                    // Leaving a `finally` via `break` is illegal C#.
                    let handler_after = if header == "finally" {
                        &[][..]
                    } else {
                        &child_after[..]
                    };
                    recover_loops_in(body, handler_after);
                }
            }
            _ => {}
        }
    }
}

/// Whether any top-level local variable declared in `prefix` is referenced by
/// `cond` or `exit` (so hoisting them out of `prefix`'s block would break scope).
fn declares_used_in(prefix: &[Stmt], cond: &str, exit: &[Stmt]) -> bool {
    let mut exit_text: Option<String> = None;
    let is_ident = |s: &str| {
        let s = s.strip_prefix('@').unwrap_or(s);
        !s.is_empty() && s.chars().all(|c| c.is_alphanumeric() || c == '_')
    };
    for stmt in prefix {
        match stmt {
            Stmt::Raw(_) => return true,
            Stmt::Line(text) => {
                let trimmed = text.trim();
                let decl_lhs = if let Some((lhs, _)) = trimmed.split_once(" = ") {
                    let lhs = lhs.trim();
                    (lhs.starts_with("ref ") || gotos::has_top_level_space(lhs)).then_some(lhs)
                } else if let Some(no_semi) = trimmed.strip_suffix(';') {
                    let no_semi = no_semi.trim();
                    let kw = ["return", "throw", "goto", "yield"].iter().any(|k| {
                        no_semi
                            .strip_prefix(k)
                            .is_some_and(|r| r.is_empty() || r.starts_with([' ', '(']))
                    });
                    (!kw && !no_semi.contains('=') && gotos::has_top_level_space(no_semi))
                        .then_some(no_semi)
                } else {
                    None
                };
                if let Some(lhs) = decl_lhs {
                    let Some(name) = lhs.split_whitespace().last().filter(|n| is_ident(n)) else {
                        return true;
                    };
                    let name = name.strip_prefix('@').unwrap_or(name);
                    if !crate::ctor::occurrences(cond, name).is_empty() {
                        return true;
                    }
                    if !exit.is_empty() {
                        let text = exit_text.get_or_insert_with(|| {
                            let mut out = Vec::new();
                            print(exit, 0, &mut out);
                            out.join("\n")
                        });
                        if !crate::ctor::occurrences(text, name).is_empty() {
                            return true;
                        }
                    }
                }
            }
            _ => {}
        }
    }
    false
}

/// In a loop whose body starts with label L (for `while (true)`) or ends with
/// trailing label L (for any `while`/`do-while`), `goto L` is `continue`,
/// except inside nested loops or `finally` handlers.
fn loop_top_continues(stmts: &mut [Stmt]) {
    fn replace(stmts: &mut [Stmt], labels: &[String]) {
        for stmt in stmts.iter_mut() {
            match stmt {
                Stmt::Goto(target) if labels.contains(target) => *stmt = Stmt::Continue,
                Stmt::If {
                    then, otherwise, ..
                } => {
                    replace(then, labels);
                    replace(otherwise, labels);
                }
                Stmt::Switch { cases, .. } => {
                    cases.iter_mut().for_each(|(_, body)| replace(body, labels))
                }
                Stmt::Try { body, handlers, .. } => {
                    replace(body, labels);
                    for (header, body) in handlers {
                        // Leaving a finally by a jump is not C#.
                        if header != "finally" {
                            replace(body, labels);
                        }
                    }
                }
                _ => {}
            }
        }
    }
    for stmt in stmts.iter_mut() {
        match stmt {
            Stmt::Loop { cond, body } => {
                if cond == "true" {
                    let lead = leading_labels(body, 0);
                    if !lead.is_empty() {
                        let n = lead.len();
                        replace(&mut body[n..], &lead);
                    }
                }
                let trail_start = body
                    .iter()
                    .rposition(|s| !matches!(s, Stmt::Label(_)))
                    .map_or(0, |i| i + 1);
                if trail_start < body.len() {
                    let trail: Vec<String> = body[trail_start..]
                        .iter()
                        .filter_map(|s| match s {
                            Stmt::Label(l) => Some(l.clone()),
                            _ => None,
                        })
                        .collect();
                    replace(&mut body[..trail_start], &trail);
                }
                loop_top_continues(body);
            }
            Stmt::DoWhile { body, .. } => {
                let trail_start = body
                    .iter()
                    .rposition(|s| !matches!(s, Stmt::Label(_)))
                    .map_or(0, |i| i + 1);
                if trail_start < body.len() {
                    let trail: Vec<String> = body[trail_start..]
                        .iter()
                        .filter_map(|s| match s {
                            Stmt::Label(l) => Some(l.clone()),
                            _ => None,
                        })
                        .collect();
                    replace(&mut body[..trail_start], &trail);
                }
                loop_top_continues(body);
            }
            Stmt::If {
                then, otherwise, ..
            } => {
                loop_top_continues(then);
                loop_top_continues(otherwise);
            }
            Stmt::Switch { cases, .. } => cases
                .iter_mut()
                .for_each(|(_, body)| loop_top_continues(body)),
            Stmt::Try { body, handlers, .. } => {
                loop_top_continues(body);
                handlers
                    .iter_mut()
                    .for_each(|(_, body)| loop_top_continues(body));
            }
            _ => {}
        }
    }
}

/// In a loop body, `goto L` where L follows the loop becomes `break`, except
/// inside nested loops and switches.
fn replace_exits(stmts: &mut [Stmt], after: &[String]) {
    for stmt in stmts.iter_mut() {
        match stmt {
            Stmt::Goto(label) if after.contains(label) => *stmt = Stmt::Break,
            Stmt::If {
                then, otherwise, ..
            } => {
                replace_exits(then, after);
                replace_exits(otherwise, after);
            }
            // break inside try/catch leaves the loop through finally like goto.
            Stmt::Try { body, handlers, .. } => {
                replace_exits(body, after);
                for (header, body) in handlers {
                    if header != "finally" {
                        replace_exits(body, after);
                    }
                }
            }
            _ => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::gotos::is_safe_return_prefix;
    use super::*;

    #[test]
    fn negation_flips_only_a_whole_comparison() {
        assert_eq!(negate("(x != null)"), "x == null");
        assert_eq!(negate("a.Length == 1"), "a.Length != 1");
        assert_eq!(
            negate("(l0.GetComponent<global::Crystal.SafeArea>()) != null"),
            "(l0.GetComponent<global::Crystal.SafeArea>()) == null"
        );
        assert_eq!(negate("s == \"a == b\""), "s != \"a == b\"");
        assert_eq!(negate("(((int)(a)) & 1) == 0"), "(((int)(a)) & 1) != 0");
        // The comparison is an argument or compound expression, not the condition.
        assert_eq!(negate("r.Read(c, (a != b))"), "!(r.Read(c, (a != b)))");
        assert_eq!(negate("a < b"), "!(a < b)");
        assert_eq!(negate("a == b && c == d"), "!(a == b && c == d)");
        assert_eq!(negate("a < b == c"), "!(a < b == c)");
        assert_eq!(
            tidy("this.s = (string.Format(\"a\", x));"),
            "this.s = string.Format(\"a\", x);"
        );
        // Pure double-negation unwrapping must not flip `==` into `!=`
        // (which could recurse inside a user-defined `operator !=`).
        assert_eq!(unwrap_negation("!(a <= b)"), Some("a <= b"));
        assert_eq!(unwrap_negation("(!flag)"), Some("flag"));
        assert_eq!(unwrap_negation("(a == b)"), None);
    }

    #[test]
    fn prints_balanced_braces() {
        let stmts = vec![Stmt::Try {
            head: "try".into(),
            body: vec![
                Stmt::Label("L_000e".into()),
                Stmt::If {
                    cond: "!(l0 != 0)".into(),
                    then: vec![Stmt::Goto("L_007d".into())],
                    otherwise: vec![],
                },
            ],
            handlers: vec![("finally".into(), vec![Stmt::Line("x();".into())])],
        }];
        let mut out = Vec::new();
        print(&stmts, 0, &mut out);
        let text = out.join("\n");
        assert_eq!(
            text.matches('{').count(),
            text.matches('}').count(),
            "{text}"
        );
    }

    #[test]
    fn try_loop_exit_becomes_break_and_while_cond() {
        let mut stmts = vec![
            Stmt::Try {
                head: "try".into(),
                body: vec![Stmt::Loop {
                    cond: "true".into(),
                    body: vec![
                        Stmt::If {
                            cond: "!(e.MoveNext())".into(),
                            then: vec![Stmt::Goto("L_end".into())],
                            otherwise: vec![],
                        },
                        Stmt::Line("Work();".into()),
                    ],
                }],
                handlers: vec![("finally".into(), vec![Stmt::Line("e.Dispose();".into())])],
            },
            Stmt::Label("L_end".into()),
            Stmt::Line("return r;".into()),
        ];
        simplify(&mut stmts);
        let mut out = Vec::new();
        print(&stmts, 0, &mut out);
        let text = out.join("\n");
        assert!(!text.contains("goto"), "{text}");
        assert!(text.contains("while (e.MoveNext())"), "{text}");
    }

    #[test]
    fn try_catch_tail_pulled_into_catch() {
        let mut stmts = vec![
            Stmt::Try {
                head: "try".into(),
                body: vec![
                    Stmt::Line("text = Read();".into()),
                    Stmt::Goto("L_ok".into()),
                ],
                handlers: vec![(
                    "catch (Exception ex)".into(),
                    vec![Stmt::Line("fallback = null;".into())],
                )],
            },
            Stmt::Line("return fallback;".into()),
            Stmt::Label("L_ok".into()),
            Stmt::Line("Save(text);".into()),
        ];
        simplify(&mut stmts);
        let mut out = Vec::new();
        print(&stmts, 0, &mut out);
        let text = out.join("\n");
        assert!(!text.contains("goto"), "{text}");
        assert!(text.contains("return fallback;"), "{text}");
    }

    #[test]
    fn catch_return_inlined_and_finally_preserves_local_mutation() {
        let mut stmts = vec![
            Stmt::If {
                cond: "ok".into(),
                then: vec![
                    Stmt::Try {
                        head: "try".into(),
                        body: vec![Stmt::Line("x = Parse();".into())],
                        handlers: vec![(
                            "catch (Exception ex)".into(),
                            vec![Stmt::Goto("L_ret".into())],
                        )],
                    },
                    Stmt::Line("return x;".into()),
                ],
                otherwise: vec![],
            },
            Stmt::Label("L_ret".into()),
            Stmt::Line("return new Fallback();".into()),
        ];
        simplify(&mut stmts);
        let mut out = Vec::new();
        print(&stmts, 0, &mut out);
        let text = out.join("\n");
        assert!(!text.contains("goto"), "{text}");

        // Across a `finally`, `goto L_ret` to `return x;` must NOT be inlined
        // into `try` because `finally` may mutate `x` before `return x;`.
        let mut with_finally = vec![
            Stmt::Try {
                head: "try".into(),
                body: vec![
                    Stmt::If {
                        cond: "c".into(),
                        then: vec![Stmt::Goto("L_ret".into())],
                        otherwise: vec![],
                    },
                    Stmt::Line("Work();".into()),
                ],
                handlers: vec![("finally".into(), vec![Stmt::Line("x = 2;".into())])],
            },
            Stmt::Line("After();".into()),
            Stmt::Label("L_ret".into()),
            Stmt::Line("return x;".into()),
        ];
        simplify(&mut with_finally);
        let mut out2 = Vec::new();
        print(&with_finally, 0, &mut out2);
        let text2 = out2.join("\n");
        assert!(text2.contains("goto L_ret;"), "{text2}");
    }

    #[test]
    fn duplicates_two_stmt_return_and_skips_declarations() {
        let mut stmts = vec![
            Stmt::If {
                cond: "a".into(),
                then: vec![Stmt::Goto("L_ret".into())],
                otherwise: vec![],
            },
            Stmt::Line("Work();".into()),
            Stmt::Label("L_ret".into()),
            Stmt::Line("l1 = l0;".into()),
            Stmt::Line("return l1;".into()),
        ];
        simplify(&mut stmts);
        let mut out = Vec::new();
        print(&stmts, 0, &mut out);
        let text = out.join("\n");
        assert!(!text.contains("goto"), "{text}");
        assert_eq!(text.matches("return l1;").count(), 2, "{text}");

        // A prefix that declares a local variable must not be duplicated.
        assert!(!is_safe_return_prefix("int v0 = Compute();"));
        assert!(!is_safe_return_prefix("ref int v0 = ref arr[0];"));
        assert!(is_safe_return_prefix("l1 = arr[i + 1];"));
    }

    #[test]
    fn skips_become_else_arms() {
        // `if (c) { A; goto L; } B; L: After();`, B's local used only in B.
        let mut stmts = vec![
            Stmt::If {
                cond: "c".into(),
                then: vec![Stmt::Line("x = 1;".into()), Stmt::Goto("L_end".into())],
                otherwise: vec![],
            },
            Stmt::Line("int v5 = Read();".into()),
            Stmt::Line("x = v5;".into()),
            Stmt::Label("L_end".into()),
            Stmt::Line("Use(x);".into()),
        ];
        simplify(&mut stmts);
        let mut out = Vec::new();
        print(&stmts, 0, &mut out);
        assert_eq!(
            out.join("\n"),
            "if (c)\n{\n    x = 1;\n}\nelse\n{\n    int v5 = Read();\n    x = v5;\n}\nUse(x);"
        );
        // A local B declares and the code after L reads stays in scope.
        let mut stmts = vec![
            Stmt::If {
                cond: "c".into(),
                then: vec![Stmt::Line("x = 1;".into()), Stmt::Goto("L_end".into())],
                otherwise: vec![],
            },
            Stmt::Line("int v5 = Read();".into()),
            Stmt::Label("L_end".into()),
            Stmt::Line("Use(v5);".into()),
        ];
        simplify(&mut stmts);
        let mut out = Vec::new();
        print(&stmts, 0, &mut out);
        assert!(out.join("\n").contains("goto L_end;"));
    }

    #[test]
    fn combines_if_guard_chains_into_and_else_and_or() {
        // C3: `if (!a) goto L_else; if (!b) goto L_else; A; goto L_end; L_else: B; L_end:`
        let mut stmts = vec![
            Stmt::If {
                cond: "!a".into(),
                then: vec![Stmt::Goto("L_else".into())],
                otherwise: vec![],
            },
            Stmt::If {
                cond: "!b".into(),
                then: vec![Stmt::Goto("L_else".into())],
                otherwise: vec![],
            },
            Stmt::Line("DoA();".into()),
            Stmt::Goto("L_end".into()),
            Stmt::Label("L_else".into()),
            Stmt::Line("DoB();".into()),
            Stmt::Label("L_end".into()),
            Stmt::Line("After();".into()),
        ];
        simplify(&mut stmts);
        let mut out = Vec::new();
        print(&stmts, 0, &mut out);
        let text = out.join("\n");
        assert!(!text.contains("goto"), "{text}");
        assert!(text.contains("if (a && b)"), "{text}");
        assert!(text.contains("else"), "{text}");

        // C2 across outer_after: `if (a) { if (b) goto L; A; } L:` -> `if (a && !b) { A; }`
        let mut stmts2 = vec![
            Stmt::If {
                cond: "a".into(),
                then: vec![
                    Stmt::If {
                        cond: "b".into(),
                        then: vec![Stmt::Goto("L_done".into())],
                        otherwise: vec![],
                    },
                    Stmt::Line("DoA();".into()),
                ],
                otherwise: vec![],
            },
            Stmt::Label("L_done".into()),
            Stmt::Line("After();".into()),
        ];
        simplify(&mut stmts2);
        let mut out2 = Vec::new();
        print(&stmts2, 0, &mut out2);
        let text2 = out2.join("\n");
        assert!(!text2.contains("goto"), "{text2}");
        assert!(text2.contains("if (a && !(b))"), "{text2}");
    }

    #[test]
    fn loop_bottom_continue_and_nested_do_while_recovery() {
        // Loop-bottom label in `while (flag)` becomes `continue;`.
        let mut stmts = vec![Stmt::Loop {
            cond: "flag".into(),
            body: vec![
                Stmt::If {
                    cond: "skip".into(),
                    then: vec![Stmt::Goto("L_bot".into())],
                    otherwise: vec![],
                },
                Stmt::Line("Work();".into()),
                Stmt::Label("L_bot".into()),
            ],
        }];
        simplify(&mut stmts);
        let mut out = Vec::new();
        print(&stmts, 0, &mut out);
        let text = out.join("\n");
        assert!(!text.contains("goto"), "{text}");
        assert!(!text.contains("L_bot"), "{text}");
        assert!(
            text.contains("continue;") || text.contains("if (!(skip))"),
            "{text}"
        );

        // Nested `while (true)` loops with bottom exits + backward goto (ForgetAround shape).
        let mut nested = vec![
            Stmt::Line("y = -1;".into()),
            Stmt::Loop {
                cond: "true".into(),
                body: vec![
                    Stmt::Label("L_y".into()),
                    Stmt::Line("z = -1;".into()),
                    Stmt::Loop {
                        cond: "true".into(),
                        body: vec![
                            Stmt::Line("Work(y, z);".into()),
                            Stmt::Line("z++;".into()),
                            Stmt::If {
                                cond: "z == 2".into(),
                                then: vec![
                                    Stmt::Line("y++;".into()),
                                    Stmt::If {
                                        cond: "y != 2".into(),
                                        then: vec![Stmt::Goto("L_y".into())],
                                        otherwise: vec![],
                                    },
                                    Stmt::Line("return;".into()),
                                ],
                                otherwise: vec![],
                            },
                        ],
                    },
                ],
            },
        ];
        simplify(&mut nested);
        let mut out2 = Vec::new();
        print(&nested, 0, &mut out2);
        let text2 = out2.join("\n");
        assert!(!text2.contains("goto"), "{text2}");
        assert_eq!(text2.matches("while (").count(), 2, "{text2}");
        assert_eq!(text2.matches("do\n").count(), 2, "{text2}");

        // Scope guard: local declared in body and referenced by exit condition stays `while (true)`.
        let mut scoped = vec![Stmt::Loop {
            cond: "true".into(),
            body: vec![
                Stmt::Line("int x = Read();".into()),
                Stmt::If {
                    cond: "x == 0".into(),
                    then: vec![Stmt::Break],
                    otherwise: vec![],
                },
            ],
        }];
        simplify(&mut scoped);
        let mut out3 = Vec::new();
        print(&scoped, 0, &mut out3);
        let text3 = out3.join("\n");
        assert!(text3.contains("while (true)"), "{text3}");

        // For-loop step label before `i++` becomes `continue;` inside `for`.
        let mut for_stmts = vec![
            Stmt::Line("i = 0;".into()),
            Stmt::Loop {
                cond: "i < n".into(),
                body: vec![
                    Stmt::If {
                        cond: "skip(i)".into(),
                        then: vec![Stmt::Goto("L_step".into())],
                        otherwise: vec![],
                    },
                    Stmt::Line("Work(i);".into()),
                    Stmt::Label("L_step".into()),
                    Stmt::Line("i++;".into()),
                ],
            },
        ];
        let mut local_types = fathom_cil::det::HashMap::default();
        local_types.insert("i".into(), "int".into());
        crate::statements::recover(
            &mut for_stmts,
            &crate::statements::Context {
                local_types: &local_types,
                retyped: Default::default(),
            },
        );
        let mut out4 = Vec::new();
        print(&for_stmts, 0, &mut out4);
        let text4 = out4.join("\n");
        assert!(!text4.contains("goto"), "{text4}");
        assert!(text4.contains("for (int i = 0; i < n; i++)"), "{text4}");
        assert!(text4.contains("continue;"), "{text4}");
    }
}
