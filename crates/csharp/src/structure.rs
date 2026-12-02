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

use std::collections::{HashMap, HashSet};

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
        let mut loop_headers = HashSet::new();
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
        let mut merge = HashSet::new();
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
    if !line.contains("\"")
        && !line.contains('\'')
        && let Some((left, right)) = crate::ctor::assignment(line)
    {
        let right = strip_parens(right);
        if let Some(compound) = compound_assignment(left, right) {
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
        let mut used = HashSet::new();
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
    let (mut targets, mut labels) = (HashSet::new(), HashSet::new());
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

/// How deep in brackets byte `at` of `text` is.
fn depth_at(text: &str, at: usize) -> i32 {
    let mut depth = 0;
    for b in text[..at].bytes() {
        match b {
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth -= 1,
            _ => {}
        }
    }
    depth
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
    if and_operand(plain) == plain && !plain.contains("&&") && !plain.contains("||") {
        for (from, to) in [(" != ", " == "), (" == ", " != ")] {
            // The comparison must be the whole condition: one operator at
            // the top level, not one inside a call's arguments.
            if plain.matches(from).count() == 1
                && !plain.contains(to)
                && let Some(at) = plain.find(from)
                && depth_at(plain, at) == 0
            {
                let (left, right) = (&plain[..at], &plain[at + from.len()..]);
                if !left.contains(['<', '>', '!', '&', '|', '^', '"'])
                    && !right.contains(['<', '>', '&', '|', '^', '!', '"'])
                {
                    return format!("{left}{to}{right}");
                }
            }
        }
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
    if (inner.starts_with('(') && balanced_outer(inner))
        || (!inner.is_empty()
            && inner
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'.'))
    {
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
    for index in 0..stmts.len() {
        let after = leading_labels(stmts, index + 1);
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
                recover_switch_breaks(then);
                recover_switch_breaks(otherwise);
            }
            Stmt::Loop { body, .. } | Stmt::DoWhile { body, .. } => recover_switch_breaks(body),
            Stmt::Switch { cases, .. } => cases
                .iter_mut()
                .for_each(|(_, body)| recover_switch_breaks(body)),
            Stmt::Try { body, handlers, .. } => {
                recover_switch_breaks(body);
                handlers
                    .iter_mut()
                    .for_each(|(_, body)| recover_switch_breaks(body));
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

/// Pulls a short exiting tail immediately after a `try`/`catch` (with no
/// `finally`) into its sole falling-through `catch` arm when the `try` body
/// never falls through and jumps to the label right after the tail.
///
/// Turns `try { A; goto L; } catch (E e) { B; } return x; L: C;` into
/// `try { A; } catch (E e) { B; return x; } C;`.
fn pull_try_catch_tail(stmts: &mut Vec<Stmt>) {
    let mut index = 0;
    while index < stmts.len() {
        let mut pull: Option<(usize, usize)> = None;
        if let Stmt::Try {
            head,
            body,
            handlers,
        } = &stmts[index]
            && head == "try"
            && !handlers.is_empty()
            && handlers.iter().all(|(h, _)| h != "finally")
            && ends_in_jump(body)
        {
            let fallthrough: Vec<usize> = handlers
                .iter()
                .enumerate()
                .filter(|(_, (_, hbody))| !ends_in_jump(hbody))
                .map(|(i, _)| i)
                .collect();
            if fallthrough.len() == 1 {
                let mut body_targets = HashSet::new();
                collect_targets(body, &mut body_targets);
                if let Some(rel) = stmts[index + 1..]
                    .iter()
                    .take(5)
                    .position(|s| matches!(s, Stmt::Label(_)))
                    && rel > 0
                {
                    let label_pos = index + 1 + rel;
                    let tail = &stmts[index + 1..label_pos];
                    let mut tail_labels = HashSet::new();
                    collect_labels(tail, &mut tail_labels);
                    if let Stmt::Label(label) = &stmts[label_pos]
                        && tail_labels.is_empty()
                        && ends_in_jump(tail)
                        && !has_loop_jump(tail)
                        && !contains_yield(tail)
                        && body_targets.contains(label)
                    {
                        pull = Some((fallthrough[0], label_pos));
                    }
                }
            }
        }
        if let Some((handler_idx, label_pos)) = pull {
            let tail: Vec<Stmt> = stmts.drain(index + 1..label_pos).collect();
            if let Stmt::Try { handlers, .. } = &mut stmts[index] {
                handlers[handler_idx].1.extend(tail);
            }
        }
        match &mut stmts[index] {
            Stmt::If {
                then, otherwise, ..
            } => {
                pull_try_catch_tail(then);
                pull_try_catch_tail(otherwise);
            }
            Stmt::Loop { body, .. } | Stmt::DoWhile { body, .. } => pull_try_catch_tail(body),
            Stmt::Switch { cases, .. } => {
                cases.iter_mut().for_each(|(_, b)| pull_try_catch_tail(b))
            }
            Stmt::Try { body, handlers, .. } => {
                pull_try_catch_tail(body);
                handlers
                    .iter_mut()
                    .for_each(|(_, b)| pull_try_catch_tail(b));
            }
            _ => {}
        }
        index += 1;
    }
}

fn contains_yield(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match s {
        Stmt::Line(text) => text.starts_with("yield "),
        Stmt::Raw(lines) => lines.iter().any(|l| l.trim_start().starts_with("yield ")),
        Stmt::If {
            then, otherwise, ..
        } => contains_yield(then) || contains_yield(otherwise),
        Stmt::Loop { body, .. } | Stmt::DoWhile { body, .. } => contains_yield(body),
        Stmt::Switch { cases, .. } => cases.iter().any(|(_, b)| contains_yield(b)),
        Stmt::Try { body, handlers, .. } => {
            contains_yield(body) || handlers.iter().any(|(_, b)| contains_yield(b))
        }
        _ => false,
    })
}

#[derive(Clone)]
struct ReturnTarget {
    stmts: Vec<Stmt>,
    /// Single-statement `return;` or `return <constant/literal>;` (neither
    /// throws nor reads locals).
    is_const: bool,
    /// Single-statement non-throwing return (also allows returning a plain
    /// local/parameter name).
    is_pure: bool,
    try_body_depth: usize,
    finally_depth: usize,
}

fn classify_return_line(line: &str) -> Option<(bool, bool)> {
    if line == "return;" {
        return Some((true, true));
    }
    let val = line.strip_prefix("return ")?.strip_suffix(';')?;
    let plain = strip_parens(val);
    let is_literal = |s: &str| {
        if matches!(s, "null" | "true" | "false" | "default") {
            return true;
        }
        let body = s
            .strip_prefix('-')
            .or_else(|| s.strip_prefix('+'))
            .unwrap_or(s);
        if let Some(hex) = body.strip_prefix("0x").or_else(|| body.strip_prefix("0X")) {
            let digits = hex.trim_end_matches(['u', 'U', 'l', 'L']);
            return !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_hexdigit());
        }
        let digits = body.trim_end_matches(['f', 'F', 'd', 'D', 'm', 'M', 'u', 'U', 'l', 'L']);
        !digits.is_empty()
            && digits.bytes().next().is_some_and(|b| b.is_ascii_digit())
            && digits.bytes().all(|b| b.is_ascii_digit() || b == b'.')
    };
    let is_null_cast = plain.ends_with("null")
        && plain.starts_with('(')
        && plain
            .strip_suffix("null")
            .map(str::trim_end)
            .is_some_and(wrapped);
    if is_literal(plain) || is_null_cast {
        return Some((true, true));
    }
    let is_ident = !plain.is_empty()
        && plain
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'@');
    if is_ident {
        return Some((false, true));
    }
    Some((false, false))
}

/// Whether `s` contains ASCII whitespace outside `(...)`, `[...]`, and `<...>`.
fn has_top_level_space(s: &str) -> bool {
    let mut depth = 0i32;
    let mut in_quote: Option<u8> = None;
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if let Some(q) = in_quote {
            if b == b'\\' {
                i += 2;
                continue;
            }
            if b == q {
                in_quote = None;
            }
            i += 1;
            continue;
        }
        match b {
            b'"' | b'\'' => in_quote = Some(b),
            b'(' | b'[' | b'<' => depth += 1,
            b')' | b']' | b'>' => depth = (depth - 1).max(0),
            b' ' | b'\t' if depth == 0 => return true,
            _ => {}
        }
        i += 1;
    }
    false
}

/// Whether `line` is a simple non-declaring statement safe to duplicate before
/// a `return` (no local declarations, no `yield`, no control-flow jumps).
fn is_safe_return_prefix(line: &str) -> bool {
    let s = line.trim();
    if s.is_empty()
        || !s.ends_with(';')
        || s.starts_with("return")
        || s.starts_with("throw")
        || s.starts_with("yield ")
        || s.starts_with("ref ")
        || s.starts_with("fixed ")
        || s.starts_with("using ")
        || s.contains("goto ")
        || s.contains("stackalloc ")
        || s.contains('{')
        || s.contains('}')
    {
        return false;
    }
    if let Some((lhs, _)) = s.split_once(" = ")
        && has_top_level_space(lhs.trim())
    {
        return false;
    }
    true
}

/// Replaces `goto L;` (outside `finally`) with a copy of `L`'s 1- or
/// 2-statement `return` block, preserving `finally` evaluation order and
/// `try`-body exception coverage.
fn duplicate_small_returns(stmts: &mut Vec<Stmt>) {
    fn collect(
        stmts: &[Stmt],
        try_body_depth: usize,
        finally_depth: usize,
        out: &mut HashMap<String, ReturnTarget>,
    ) {
        for index in 0..stmts.len() {
            if let Stmt::Label(label) = &stmts[index] {
                // Skip any consecutive labels to find the first real statement.
                let tail: Vec<&Stmt> = stmts[index + 1..]
                    .iter()
                    .skip_while(|s| matches!(s, Stmt::Label(_)))
                    .take(2)
                    .collect();
                match tail.as_slice() {
                    [Stmt::Line(ret), ..]
                        if let Some((is_const, is_pure)) = classify_return_line(ret)
                            && (is_pure || ret.len() <= 100) =>
                    {
                        out.insert(
                            label.clone(),
                            ReturnTarget {
                                stmts: vec![Stmt::Line(ret.clone())],
                                is_const,
                                is_pure,
                                try_body_depth,
                                finally_depth,
                            },
                        );
                    }
                    [Stmt::Line(prefix), Stmt::Line(ret)]
                        if is_safe_return_prefix(prefix)
                            && classify_return_line(ret).is_some()
                            && prefix.len() + ret.len() <= 100 =>
                    {
                        out.insert(
                            label.clone(),
                            ReturnTarget {
                                stmts: vec![Stmt::Line(prefix.clone()), Stmt::Line(ret.clone())],
                                is_const: false,
                                is_pure: false,
                                try_body_depth,
                                finally_depth,
                            },
                        );
                    }
                    _ => {}
                }
            }
            match &stmts[index] {
                Stmt::If {
                    then, otherwise, ..
                } => {
                    collect(then, try_body_depth, finally_depth, out);
                    collect(otherwise, try_body_depth, finally_depth, out);
                }
                Stmt::Loop { body, .. } | Stmt::DoWhile { body, .. } => {
                    collect(body, try_body_depth, finally_depth, out);
                }
                Stmt::Switch { cases, .. } => {
                    for (_, body) in cases {
                        collect(body, try_body_depth, finally_depth, out);
                    }
                }
                Stmt::Try {
                    head,
                    body,
                    handlers,
                } => {
                    let has_catch = head == "try" && handlers.iter().any(|(h, _)| h != "finally");
                    let has_finally = head == "try" && handlers.iter().any(|(h, _)| h == "finally");
                    collect(
                        body,
                        try_body_depth + usize::from(has_catch),
                        finally_depth + usize::from(has_finally),
                        out,
                    );
                    for (header, body) in handlers {
                        let h_finally =
                            finally_depth + usize::from(head == "try" && header == "finally");
                        collect(body, try_body_depth, h_finally, out);
                    }
                }
                _ => {}
            }
        }
    }

    fn rewrite(
        stmts: &mut Vec<Stmt>,
        in_finally: bool,
        try_body_depth: usize,
        finally_depth: usize,
        targets: &HashMap<String, ReturnTarget>,
    ) {
        let mut index = 0;
        while index < stmts.len() {
            if !in_finally
                && let Stmt::Goto(label) = &stmts[index]
                && let Some(rt) = targets.get(label)
            {
                let safe = if finally_depth != rt.finally_depth {
                    // Across a `finally`, only a 1-statement void or constant
                    // return avoids changing evaluation order or reading locals
                    // that `finally` may mutate.
                    rt.is_const
                } else if try_body_depth != rt.try_body_depth {
                    // Moving a potentially throwing return expression or prefix
                    // statement inside a `try` body would let its `catch` catch it.
                    rt.is_pure
                } else {
                    true
                };
                if safe {
                    let replacement = rt.stmts.clone();
                    let added = replacement.len();
                    stmts.splice(index..=index, replacement);
                    index += added;
                    continue;
                }
            }
            match &mut stmts[index] {
                Stmt::If {
                    then, otherwise, ..
                } => {
                    rewrite(then, in_finally, try_body_depth, finally_depth, targets);
                    rewrite(
                        otherwise,
                        in_finally,
                        try_body_depth,
                        finally_depth,
                        targets,
                    );
                }
                Stmt::Loop { body, .. } | Stmt::DoWhile { body, .. } => {
                    rewrite(body, in_finally, try_body_depth, finally_depth, targets);
                }
                Stmt::Switch { cases, .. } => {
                    for (_, body) in cases {
                        rewrite(body, in_finally, try_body_depth, finally_depth, targets);
                    }
                }
                Stmt::Try {
                    head,
                    body,
                    handlers,
                } => {
                    let is_try = head == "try";
                    let has_catch = is_try && handlers.iter().any(|(h, _)| h != "finally");
                    let has_finally = is_try && handlers.iter().any(|(h, _)| h == "finally");
                    rewrite(
                        body,
                        in_finally,
                        try_body_depth + usize::from(has_catch),
                        finally_depth + usize::from(has_finally),
                        targets,
                    );
                    for (header, body) in handlers {
                        let is_fin = is_try && header == "finally";
                        rewrite(
                            body,
                            in_finally || is_fin,
                            try_body_depth,
                            finally_depth + usize::from(is_fin),
                            targets,
                        );
                    }
                }
                _ => {}
            }
            index += 1;
        }
    }

    let mut targets = HashMap::new();
    collect(stmts, 0, 0, &mut targets);
    if !targets.is_empty() {
        rewrite(stmts, false, 0, 0, &targets);
    }
}

/// A condition as an operand of `||`: parenthesized when it holds an operator
/// that binds less tightly (or `&&`, for clarity).
fn or_operand(cond: &str) -> String {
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
            b'&' if depth == 0 && bytes.get(i + 1) == Some(&b'&') => loose = true,
            b'?' | b'=' if depth == 0 => {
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

/// Whether any top-level statement in `stmts` declares a local variable (e.g.
/// `T v0 = ...;` or `ref T v0 = ...;`) or is opaque `Raw`.
fn contains_local_decl(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match s {
        Stmt::Raw(_) => true,
        Stmt::Line(text) => {
            let trimmed = text.trim();
            if trimmed.starts_with("ref ") {
                return true;
            }
            if let Some((lhs, _)) = trimmed.split_once(" = ")
                && has_top_level_space(lhs.trim())
            {
                return true;
            }
            false
        }
        _ => false,
    })
}

fn count_target_refs(stmts: &[Stmt], counts: &mut HashMap<String, usize>) {
    for stmt in stmts {
        match stmt {
            Stmt::Goto(label) => {
                *counts.entry(label.clone()).or_insert(0) += 1;
            }
            Stmt::Line(text) => {
                for part in text.split("goto ").skip(1) {
                    let label: String = part
                        .chars()
                        .take_while(|c| c.is_alphanumeric() || *c == '_')
                        .collect();
                    *counts.entry(label).or_insert(0) += 1;
                }
            }
            Stmt::Raw(lines) => {
                for text in lines {
                    for part in text.split("goto ").skip(1) {
                        let label: String = part
                            .chars()
                            .take_while(|c| c.is_alphanumeric() || *c == '_')
                            .collect();
                        *counts.entry(label).or_insert(0) += 1;
                    }
                }
            }
            Stmt::If {
                then, otherwise, ..
            } => {
                count_target_refs(then, counts);
                count_target_refs(otherwise, counts);
            }
            Stmt::Loop { body, .. } | Stmt::DoWhile { body, .. } => count_target_refs(body, counts),
            Stmt::Switch { cases, .. } => {
                for (_, body) in cases {
                    count_target_refs(body, counts);
                }
            }
            Stmt::Try { body, handlers, .. } => {
                count_target_refs(body, counts);
                for (_, body) in handlers {
                    count_target_refs(body, counts);
                }
            }
            _ => {}
        }
    }
}

/// Combines `if (c1) { goto L; } if (c2) { goto L; } ...` guard chains:
/// - Into `if (!c1 && !c2) { A; } else { B; }` when jumping to a shared `else`
///   arm `L: B; L_end:` after `A; goto L_end;`.
/// - Into `if (!c1 && !c2) { A; }` when jumping past `A` to `L:` (or an
///   enclosing `outer_after` label).
/// - Into `if (c1 || c2) { J; }` when two adjacent guards share any single
///   jump statement `J` (`goto L`, `break`, `continue`, or a simple `return`).
fn combine_if_gotos(stmts: &mut Vec<Stmt>) {
    let mut ref_counts = HashMap::new();
    count_target_refs(stmts, &mut ref_counts);
    combine_if_gotos_in(stmts, &[], &ref_counts);
}

fn guard_goto(stmt: &Stmt) -> Option<(&str, &str)> {
    if let Stmt::If {
        cond,
        then,
        otherwise,
    } = stmt
        && otherwise.is_empty()
        && let [Stmt::Goto(target)] = then.as_slice()
    {
        Some((cond.as_str(), target.as_str()))
    } else {
        None
    }
}

fn combine_if_gotos_in(
    stmts: &mut Vec<Stmt>,
    outer_after: &[String],
    ref_counts: &HashMap<String, usize>,
) {
    let mut index = 0;
    while index < stmts.len() {
        // Check if `stmts[index..]` starts with a chain of 1+ `if (c_i) { goto L; }`.
        if let Some((_, first_target)) = guard_goto(&stmts[index]) {
            let target = first_target.to_string();
            let mut chain_end = index + 1;
            while chain_end < stmts.len()
                && guard_goto(&stmts[chain_end]).is_some_and(|(_, t)| t == target)
            {
                chain_end += 1;
            }
            let chain_len = chain_end - index;

            // Locate `target` in `stmts[chain_end..]` (or in `outer_after`).
            let local_target = stmts[chain_end..]
                .iter()
                .position(|s| matches!(s, Stmt::Label(l) if l == &target))
                .map(|rel| chain_end + rel);
            let outer_hit = local_target.is_none() && outer_after.contains(&target);

            // Rule C3: `if (c1) { goto L_else; } ... A; goto L_end; L_else: B; L_end:`
            // when `L_else` has no other incoming jumps anywhere in the method.
            let mut handled = false;
            if let Some(else_pos) = local_target
                && else_pos > chain_end
                && ref_counts.get(&target).copied() == Some(chain_len)
            {
                let a_slice = &stmts[chain_end..else_pos];
                let mut a_labels = HashSet::new();
                collect_labels(a_slice, &mut a_labels);
                if a_labels.is_empty()
                    && !contains_local_decl(a_slice)
                    && let Some(Stmt::Goto(end_label)) = a_slice.last()
                    && end_label != &target
                {
                    let end_label = end_label.clone();
                    // Skip any consecutive labels at `else_pos`.
                    let mut b_start = else_pos + 1;
                    while b_start < stmts.len() && matches!(stmts[b_start], Stmt::Label(_)) {
                        b_start += 1;
                    }
                    // Only safe if `else_pos` had no *other* label jumped to from outside.
                    if b_start == else_pos + 1 {
                        let b_end = stmts[b_start..]
                            .iter()
                            .position(|s| matches!(s, Stmt::Label(l) if l == &end_label))
                            .map(|rel| b_start + rel)
                            .or_else(|| outer_after.contains(&end_label).then_some(stmts.len()));
                        if let Some(end_pos) = b_end
                            && end_pos > b_start
                        {
                            let b_slice = &stmts[b_start..end_pos];
                            let mut b_labels = HashSet::new();
                            collect_labels(b_slice, &mut b_labels);
                            if b_labels.is_empty() && !contains_local_decl(b_slice) {
                                let cond = stmts[index..chain_end]
                                    .iter()
                                    .map(|s| {
                                        let (c, _) = guard_goto(s).unwrap();
                                        and_operand(&negate(c))
                                    })
                                    .collect::<Vec<_>>()
                                    .join(" && ");
                                let mut then_body: Vec<Stmt> = stmts[chain_end..else_pos].to_vec();
                                then_body.pop(); // drop `goto L_end;`
                                let else_body: Vec<Stmt> = stmts[b_start..end_pos].to_vec();
                                stmts.splice(
                                    index..end_pos,
                                    [Stmt::If {
                                        cond,
                                        then: then_body,
                                        otherwise: else_body,
                                    }],
                                );
                                handled = true;
                            }
                        }
                    }
                }
            }

            // Rule C2: `if (c1) { goto L; } ... A; L:` (or `L` in `outer_after`)
            // -> `if (!c1 && !c2) { A; }`.
            if !handled
                && let Some(end_pos) = local_target.or(outer_hit.then_some(stmts.len()))
                && end_pos > chain_end
            {
                let a_slice = &stmts[chain_end..end_pos];
                let mut a_labels = HashSet::new();
                collect_labels(a_slice, &mut a_labels);
                if a_labels.is_empty() && !contains_local_decl(a_slice) {
                    let cond = stmts[index..chain_end]
                        .iter()
                        .map(|s| {
                            let (c, _) = guard_goto(s).unwrap();
                            and_operand(&negate(c))
                        })
                        .collect::<Vec<_>>()
                        .join(" && ");
                    let then_body: Vec<Stmt> = stmts[chain_end..end_pos].to_vec();
                    stmts.splice(
                        index..end_pos,
                        [Stmt::If {
                            cond,
                            then: then_body,
                            otherwise: Vec::new(),
                        }],
                    );
                    handled = true;
                }
            }

            // Rule C1: `if (c1) { goto L; } if (c2) { goto L; }` -> `if (c1 || c2) { goto L; }`.
            if !handled && chain_len >= 2 {
                let cond = stmts[index..chain_end]
                    .iter()
                    .map(|s| {
                        let (c, _) = guard_goto(s).unwrap();
                        or_operand(c)
                    })
                    .collect::<Vec<_>>()
                    .join(" || ");
                stmts.splice(
                    index..chain_end,
                    [Stmt::If {
                        cond,
                        then: vec![Stmt::Goto(target)],
                        otherwise: Vec::new(),
                    }],
                );
            }
        } else if index + 1 < stmts.len() {
            // Also merge adjacent `if (c1) { J } if (c2) { J }` for identical
            // `break;` / `continue;` / pure 1-line `return`.
            let merge_pair = match (&stmts[index], &stmts[index + 1]) {
                (
                    Stmt::If {
                        cond: c1,
                        then: t1,
                        otherwise: o1,
                    },
                    Stmt::If {
                        cond: c2,
                        then: t2,
                        otherwise: o2,
                    },
                ) if o1.is_empty()
                    && o2.is_empty()
                    && t1 == t2
                    && match t1.as_slice() {
                        [Stmt::Break | Stmt::Continue] => true,
                        [Stmt::Line(l)] => classify_return_line(l).is_some_and(|(_, p)| p),
                        _ => false,
                    } =>
                {
                    Some(format!("{} || {}", or_operand(c1), or_operand(c2)))
                }
                _ => None,
            };
            if let Some(merged_cond) = merge_pair {
                if let Stmt::If { cond, .. } = &mut stmts[index] {
                    *cond = merged_cond;
                }
                stmts.remove(index + 1);
                continue;
            }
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
                combine_if_gotos_in(then, &child_after, ref_counts);
                combine_if_gotos_in(otherwise, &child_after, ref_counts);
            }
            Stmt::Loop { body, .. } | Stmt::DoWhile { body, .. } => {
                combine_if_gotos_in(body, &[], ref_counts);
            }
            Stmt::Switch { cases, .. } => {
                for (_, body) in cases {
                    combine_if_gotos_in(body, &[], ref_counts);
                }
            }
            Stmt::Try { body, handlers, .. } => {
                combine_if_gotos_in(body, &child_after, ref_counts);
                for (header, body) in handlers {
                    let h_after = if header == "finally" {
                        &[][..]
                    } else {
                        &child_after[..]
                    };
                    combine_if_gotos_in(body, h_after, ref_counts);
                }
            }
            _ => {}
        }
        index += 1;
    }
}

/// In a loop whose body starts with label L, `goto L` is `continue`, except
/// inside nested loops, where it would continue those.
fn loop_top_continues(stmts: &mut [Stmt]) {
    fn replace(stmts: &mut [Stmt], label: &str) {
        for stmt in stmts.iter_mut() {
            match stmt {
                Stmt::Goto(target) if target == label => *stmt = Stmt::Continue,
                Stmt::If {
                    then, otherwise, ..
                } => {
                    replace(then, label);
                    replace(otherwise, label);
                }
                Stmt::Switch { cases, .. } => {
                    cases.iter_mut().for_each(|(_, body)| replace(body, label))
                }
                Stmt::Try { body, handlers, .. } => {
                    replace(body, label);
                    for (header, body) in handlers {
                        // Leaving a finally by a jump is not C#.
                        if header != "finally" {
                            replace(body, label);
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
                if cond == "true"
                    && let Some(Stmt::Label(label)) = body.first()
                {
                    let label = label.clone();
                    replace(&mut body[1..], &label);
                }
                loop_top_continues(body);
            }
            Stmt::DoWhile { body, .. } => loop_top_continues(body),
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
    use super::*;

    #[test]
    fn negation_flips_only_a_whole_comparison() {
        assert_eq!(negate("(x != null)"), "x == null");
        assert_eq!(negate("a.Length == 1"), "a.Length != 1");
        // The comparison is an argument, not the condition.
        assert_eq!(negate("r.Read(c, (a != b))"), "!(r.Read(c, (a != b)))");
        assert_eq!(negate("a < b"), "!(a < b)");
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
}
