//! Forward-goto elimination passes: try/catch tail pulling, compact return
//! duplication, and consecutive `if`-guard combination (`&&`/`||` and `if`/`else`).

use fathom_cil::det::{HashMap, HashSet};

use super::{
    Stmt, and_operand, collect_labels, collect_targets, ends_in_jump, has_loop_jump,
    leading_labels, negate, strip_parens, wrapped,
};

/// Pulls a short exiting tail immediately after a `try`/`catch` (with no
/// `finally`) into its sole falling-through `catch` arm when the `try` body
/// never falls through and jumps to the label right after the tail.
///
/// Turns `try { A; goto L; } catch (E e) { B; } return x; L: C;` into
/// `try { A; } catch (E e) { B; return x; } C;`.
pub(super) fn pull_try_catch_tail(stmts: &mut Vec<Stmt>) {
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
                let mut body_targets = HashSet::default();
                collect_targets(body, &mut body_targets);
                if let Some(rel) = stmts[index + 1..]
                    .iter()
                    .take(5)
                    .position(|s| matches!(s, Stmt::Label(_)))
                    && rel > 0
                {
                    let label_pos = index + 1 + rel;
                    let tail = &stmts[index + 1..label_pos];
                    let mut tail_labels = HashSet::default();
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

/// Whether `line` declares a variable in a pattern (`x is T t ? …`): two of
/// it, one inside the other's block, do not compile.
fn declares_a_pattern_variable(line: &str) -> bool {
    line.split(" is ").skip(1).any(|rest| {
        rest.split(" ?")
            .next()
            .is_some_and(|pattern| pattern.contains(' ') && !pattern.starts_with("not "))
    })
}

fn classify_return_line(line: &str) -> Option<(bool, bool)> {
    if declares_a_pattern_variable(line) {
        return None;
    }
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
pub(super) fn has_top_level_space(s: &str) -> bool {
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
pub(super) fn is_safe_return_prefix(line: &str) -> bool {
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
pub(super) fn duplicate_small_returns(stmts: &mut Vec<Stmt>) {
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

    let mut targets = HashMap::default();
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
pub(super) fn combine_if_gotos(stmts: &mut Vec<Stmt>) {
    let mut ref_counts = HashMap::default();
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
                let mut a_labels = HashSet::default();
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
                            let mut b_labels = HashSet::default();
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
                let mut a_labels = HashSet::default();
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

/// `if (c) { A; goto L; } B; L:` (or L after the sequence, which falling
/// off its end reaches) becomes `if (c) { A; } else { B; } L:`: both arms
/// then go on at L, as the goto and falling through did. Only when no jump
/// from outside B reaches a label inside it (it would jump into the else
/// block) and every variable B declares at its top level is used only in B
/// (the else block scopes it).
pub(super) fn skips_to_else(stmts: &mut Vec<Stmt>) {
    let mut printed = Vec::new();
    super::print(stmts, 0, &mut printed);
    let whole = printed.join("\n");
    let mut ref_counts = HashMap::default();
    count_target_refs(stmts, &mut ref_counts);
    skips_to_else_in(stmts, &[], &whole, &ref_counts);
}

fn skip_goto(stmt: &Stmt) -> Option<&str> {
    match stmt {
        Stmt::If {
            then, otherwise, ..
        } if otherwise.is_empty() && then.len() >= 2 => match then.last() {
            Some(Stmt::Goto(label)) => Some(label),
            _ => None,
        },
        _ => None,
    }
}

/// The names `stmts` declare at their top level, or None for opaque code.
fn top_level_declarations(stmts: &[Stmt]) -> Option<Vec<String>> {
    let mut names = Vec::new();
    for stmt in stmts {
        match stmt {
            Stmt::Raw(_) => return None,
            Stmt::Line(text) => {
                let trimmed = text.trim();
                let lhs = match trimmed.split_once(" = ") {
                    Some((lhs, _)) => lhs.trim(),
                    None if trimmed.starts_with("ref ") => trimmed.trim_end_matches(';'),
                    None => continue,
                };
                if trimmed.starts_with("ref ") || has_top_level_space(lhs) {
                    let name: String = lhs
                        .rsplit(' ')
                        .next()
                        .unwrap_or(lhs)
                        .chars()
                        .filter(|c| c.is_alphanumeric() || *c == '_' || *c == '@')
                        .collect();
                    if name.is_empty() {
                        return None;
                    }
                    names.push(name);
                }
            }
            _ => {}
        }
    }
    Some(names)
}

fn skips_to_else_in(
    stmts: &mut Vec<Stmt>,
    outer_after: &[String],
    whole: &str,
    ref_counts: &HashMap<String, usize>,
) {
    let mut index = 0;
    while index < stmts.len() {
        if let Some(target) = skip_goto(&stmts[index]) {
            let target = target.to_string();
            // B runs up to the first label of this sequence, which must be
            // L, or to its end when L follows it.
            let end = match stmts[index + 1..]
                .iter()
                .position(|s| matches!(s, Stmt::Label(_)))
            {
                Some(rel) => leading_labels(stmts, index + 1 + rel)
                    .contains(&target)
                    .then_some(index + 1 + rel),
                None => outer_after.contains(&target).then_some(stmts.len()),
            };
            if let Some(end) = end
                && end > index + 1
            {
                let rest = &stmts[index + 1..end];
                let mut labels = HashSet::default();
                collect_labels(rest, &mut labels);
                let mut inner = HashMap::default();
                count_target_refs(rest, &mut inner);
                let closed = labels.iter().all(|l| {
                    inner.get(l).copied().unwrap_or(0) == ref_counts.get(l).copied().unwrap_or(0)
                });
                let mut printed = Vec::new();
                super::print(rest, 0, &mut printed);
                let text = printed.join("\n");
                let scoped = top_level_declarations(rest).is_some_and(|names| {
                    names.iter().all(|name| {
                        crate::ctor::occurrences(whole, name).len()
                            == crate::ctor::occurrences(&text, name).len()
                    })
                });
                if closed && scoped {
                    let rest: Vec<Stmt> = stmts.drain(index + 1..end).collect();
                    if let Stmt::If {
                        then, otherwise, ..
                    } = &mut stmts[index]
                    {
                        then.pop();
                        *otherwise = rest;
                    }
                }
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
                skips_to_else_in(then, &child_after, whole, ref_counts);
                skips_to_else_in(otherwise, &child_after, whole, ref_counts);
            }
            Stmt::Loop { body, .. } | Stmt::DoWhile { body, .. } => {
                skips_to_else_in(body, &[], whole, ref_counts);
            }
            Stmt::Switch { cases, .. } => {
                for (_, body) in cases {
                    skips_to_else_in(body, &[], whole, ref_counts);
                }
            }
            Stmt::Try { body, handlers, .. } => {
                skips_to_else_in(body, &child_after, whole, ref_counts);
                for (header, body) in handlers {
                    let after = if header == "finally" {
                        &[][..]
                    } else {
                        &child_after[..]
                    };
                    skips_to_else_in(body, after, whole, ref_counts);
                }
            }
            _ => {}
        }
        index += 1;
    }
}
