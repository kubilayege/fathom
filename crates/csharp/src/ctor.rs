//! Constructor initializers.
//!
//! IL runs a constructor's prologue (field initializers, then the base or
//! chained constructor's arguments, with whatever control flow `??`, `?:`
//! and throw expressions need) before calling the base constructor. C# says
//! the same with field declarations' initializers and one `: base(...)` or
//! `: this(...)` expression. The body writer marks the call with a line
//! starting with `MARKER`; once the body is structured, `lift` turns the
//! statements before the marker into that expression and the field
//! initializers, or refuses when they do something C# cannot put there.

use crate::structure::Stmt;
use fathom_cil::det::{HashMap, HashSet};

/// Starts the line standing for the base or chained constructor call; the
/// rest is `base(...)` or `this(...)`.
pub const MARKER: &str = "__fathom_initializer ";

pub struct Lifted {
    /// `base(...)` or `this(...)`.
    pub initializer: String,
    /// Own fields the prologue stores, in order, with their values.
    pub fields: Vec<(String, String)>,
    /// Locals the initializer declares as `out` variables, so the body
    /// must not declare them again.
    pub out_locals: Vec<String>,
    /// Statements moved from before the base call to the start of the body.
    pub deferred: Vec<String>,
    /// Some field values read the constructor's parameters: only a
    /// primary constructor can write them as field initializers.
    pub fields_read_parameters: bool,
}

/// What the method's variables are called, to tell them apart in text.
pub struct Names<'a> {
    pub args: &'a [String],
    /// By-value parameters (not `ref`, `out`, or `in`).
    pub value_args: &'a [String],
    /// Locals by name, with their declared type.
    pub locals: &'a HashMap<String, String>,
    /// Instance field names of non-explicit-layout structs referenced by locals,
    /// keyed by the type's C# spelling.
    pub struct_fields: &'a HashMap<String, Vec<String>>,
}

#[derive(Debug)]
enum Item {
    Bind(String, String),
    Field(String, String),
    /// `ref <ty> <alias> = ref <target>;` (e.g. `ref Vector3 v1 = ref this._scale;`).
    FieldRef {
        alias: String,
        ty: String,
        target: String,
    },
    /// `if (cond) throw value;`
    Guard(String, String),
    /// Any other assignment (`left = right;`), or with no left side a call
    /// statement.
    Effect(Option<String>, String),
}

#[derive(Clone)]
struct StructFieldInit {
    ty: String,
    leaves: Vec<(String, String)>,
    nested: Vec<(String, StructFieldInit)>,
}

impl StructFieldInit {
    fn is_empty(&self) -> bool {
        self.leaves.is_empty() && self.nested.iter().all(|(_, s)| s.is_empty())
    }

    fn navigate_mut(&mut self, path: &[String]) -> Option<&mut StructFieldInit> {
        let mut cur = self;
        for seg in path {
            let idx = cur.nested.iter().position(|(n, _)| n == seg)?;
            cur = &mut cur.nested[idx].1;
        }
        Some(cur)
    }

    fn set_leaf(&mut self, member: &str, right: String, err_line: &str) -> Result<(), String> {
        if let Some(prev_idx) = self.leaves.iter().position(|(m, _)| m == member) {
            if !is_order_independent_init(&self.leaves[prev_idx].1) {
                return Err(format!(
                    "statement before the base constructor call: {err_line}"
                ));
            }
            self.leaves.remove(prev_idx);
        }
        self.leaves.push((member.to_string(), right));
        Ok(())
    }

    fn rename_ident(&mut self, from: &str, to: &str) {
        for (_, v) in &mut self.leaves {
            for at in occurrences(v, from).into_iter().rev() {
                *v = replace_at(v, at, from.len(), to);
            }
        }
        for (_, sub) in &mut self.nested {
            sub.rename_ident(from, to);
        }
    }

    fn mentions(&self, name: &str) -> bool {
        self.leaves
            .iter()
            .any(|(_, v)| !occurrences(v, name).is_empty())
            || self.nested.iter().any(|(_, sub)| sub.mentions(name))
    }

    /// When every instance field of a non-explicit-layout struct is copied
    /// 1:1 from the same local of that exact struct type (`f = l4.f`), the
    /// whole struct initializer is semantically just `l4`.
    fn collapse_full_copy(&self, names: &Names) -> Option<String> {
        if !self.nested.is_empty() || self.leaves.is_empty() {
            return None;
        }
        let expected = names.struct_fields.get(&self.ty)?;
        if self.leaves.len() != expected.len() {
            return None;
        }
        let (first_field, first_val) = &self.leaves[0];
        let src = first_val.strip_suffix(&format!(".{first_field}"))?;
        if !is_ident(src) || names.locals.get(src).map(String::as_str) != Some(self.ty.as_str()) {
            return None;
        }
        if !self
            .leaves
            .iter()
            .all(|(f, v)| v.as_str() == format!("{src}.{f}"))
        {
            return None;
        }
        if !expected
            .iter()
            .all(|f| self.leaves.iter().any(|(lf, _)| lf == f))
        {
            return None;
        }
        Some(src.to_string())
    }

    fn format_expr(&self, names: &Names) -> String {
        if let Some(copy) = self.collapse_full_copy(names) {
            return copy;
        }
        let mut parts = Vec::with_capacity(self.leaves.len() + self.nested.len());
        for (name, val) in &self.leaves {
            parts.push(format!("{name} = {val}"));
        }
        for (name, sub) in &self.nested {
            parts.push(format!("{name} = {}", sub.format_expr(names)));
        }
        format!("new {} {{ {} }}", self.ty, parts.join(", "))
    }
}

/// Collapses `new T { f1 = ((T.Const).f1), f2 = ((T.Const).f2), ... }` (where
/// every instance field of a Unity struct `T` reads the matching field of the
/// same pure static constant of `T`) back to `T.Const`, including inside nested
/// expressions (arrays, outer struct initializers).
fn collapse_struct_constant_inits(expr: &str, names: &Names) -> String {
    let mut out = expr.to_string();
    let mut from = 0;
    while let Some(rel) = out[from..].find("new ") {
        let start = from + rel;
        // Require token boundary before `new `.
        if start > 0 && out.as_bytes()[start - 1].is_ascii_alphanumeric() {
            from = start + 4;
            continue;
        }
        let after_new = &out[start + 4..];
        let Some(brace_rel) = after_new.find(" { ") else {
            break;
        };
        let ty = after_new[..brace_rel].trim();
        let open_brace = start + 4 + brace_rel + 1;
        let expected: Option<Vec<&str>> = crate::structs::constructor_fields(ty)
            .map(|fs| fs.to_vec())
            .or_else(|| {
                names
                    .struct_fields
                    .get(ty)
                    .map(|fs| fs.iter().map(String::as_str).collect())
            });
        let Some(expected) = expected else {
            from = start + 4;
            continue;
        };
        // Find matching `}` for `open_brace`.
        let bytes = out.as_bytes();
        let mut depth = 0i32;
        let mut i = open_brace;
        let mut close_brace = None;
        while i < bytes.len() {
            match bytes[i] {
                b'"' | b'\'' => {
                    let q = bytes[i];
                    i += 1;
                    while i < bytes.len() && bytes[i] != q {
                        i += if bytes[i] == b'\\' { 2 } else { 1 };
                    }
                }
                b'{' => depth += 1,
                b'}' => {
                    depth -= 1;
                    if depth == 0 {
                        close_brace = Some(i);
                        break;
                    }
                }
                _ => {}
            }
            i += 1;
        }
        let Some(close_brace) = close_brace else {
            from = start + 4;
            continue;
        };
        let inner = &out[open_brace + 1..close_brace];
        let mut pairs: Vec<(&str, &str)> = Vec::new();
        let mut part_start = 0;
        let mut pdepth = 0i32;
        let ib = inner.as_bytes();
        let mut j = 0;
        let mut valid = true;
        while j <= ib.len() {
            let at_end = j == ib.len();
            if !at_end {
                match ib[j] {
                    b'"' | b'\'' => {
                        let q = ib[j];
                        j += 1;
                        while j < ib.len() && ib[j] != q {
                            j += if ib[j] == b'\\' { 2 } else { 1 };
                        }
                        j += 1;
                        continue;
                    }
                    b'(' | b'[' | b'{' => pdepth += 1,
                    b')' | b']' | b'}' => pdepth -= 1,
                    _ => {}
                }
            }
            if at_end || (ib[j] == b',' && pdepth == 0) {
                let piece = inner[part_start..j].trim();
                let Some((field, val)) = piece.split_once(" = ") else {
                    valid = false;
                    break;
                };
                pairs.push((field.trim(), val.trim()));
                part_start = j + 1;
            }
            j += 1;
        }
        let collapsed = if valid && pairs.len() == expected.len() {
            let mut common: Option<&str> = None;
            let mut all_match = true;
            for &(field, val) in &pairs {
                if !expected.contains(&field) {
                    all_match = false;
                    break;
                }
                let val = crate::structure::strip_parens(val);
                let Some(src) = val.strip_suffix(&format!(".{field}")) else {
                    all_match = false;
                    break;
                };
                let src = crate::structure::strip_parens(src);
                match common {
                    None => common = Some(src),
                    Some(prev) if prev == src => {}
                    Some(_) => {
                        all_match = false;
                        break;
                    }
                }
            }
            let all_fields_present =
                all_match && expected.iter().all(|ef| pairs.iter().any(|(f, _)| f == ef));
            if all_fields_present
                && let Some(src) = common
                && crate::structs::is_pure_struct_constant(ty, src)
            {
                Some(src.to_string())
            } else {
                None
            }
        } else {
            None
        };
        if let Some(src) = collapsed {
            out.replace_range(start..=close_brace, &src);
            from = start + src.len();
        } else {
            from = start + 4;
        }
    }
    out
}

#[derive(Clone, Debug)]
enum RefRoot {
    ThisField(String),
    ArrayElem {
        array: String,
        index: usize,
        ty: String,
    },
}

enum ArraySlot {
    Expr(String),
    Struct(StructFieldInit),
}

struct ArrayInit {
    slots: Vec<Option<ArraySlot>>,
    max_effect_index: Option<usize>,
}

impl ArrayInit {
    fn new(length: usize) -> Self {
        let mut slots = Vec::with_capacity(length);
        slots.resize_with(length, || None);
        Self {
            slots,
            max_effect_index: None,
        }
    }

    fn check_effect_order(&mut self, index: usize, value: &str) -> bool {
        if !is_order_independent_init(value) || may_read_mutable_static(value) {
            if self.max_effect_index.is_some_and(|prev| index < prev) {
                return false;
            }
            self.max_effect_index = Some(index);
        }
        true
    }

    fn rename_ident(&mut self, from: &str, to: &str) {
        for slot in self.slots.iter_mut().flatten() {
            match slot {
                ArraySlot::Expr(e) => {
                    for at in occurrences(e, from).into_iter().rev() {
                        *e = replace_at(e, at, from.len(), to);
                    }
                }
                ArraySlot::Struct(sf) => sf.rename_ident(from, to),
            }
        }
    }

    fn mentions(&self, name: &str) -> bool {
        self.slots.iter().flatten().any(|slot| match slot {
            ArraySlot::Expr(e) => !occurrences(e, name).is_empty(),
            ArraySlot::Struct(sf) => sf.mentions(name),
        })
    }
}

struct LocalStruct {
    source_field: Option<String>,
    init: StructFieldInit,
}

fn is_default_expr(expr: &str) -> bool {
    let e = expr.trim();
    e == "default"
        || (e.starts_with("default(") && e.ends_with(')') && balanced(&e["default".len()..]))
}

/// Whether `expr` can be safely evaluated right after `base(...)` instead of
/// before it: a constant literal / `default` or a by-value constructor
/// parameter that the prologue does not mutate.
fn is_deferrable_local_value(expr: &str, names: &Names, prologue_text: &str) -> bool {
    let mut e = expr.trim();
    loop {
        let unwrapped = without_wrapper(e).trim();
        if unwrapped.len() < e.len() {
            e = unwrapped;
            continue;
        }
        // Strip leading cast `(T)x`.
        if e.starts_with('(')
            && let Some(close) = matching_close(e, b'(', b')')
            && close + 1 < e.len()
        {
            let rest = e[close + 1..].trim();
            if !rest.is_empty()
                && !matches!(
                    rest.as_bytes()[0],
                    b'+' | b'-'
                        | b'*'
                        | b'/'
                        | b'%'
                        | b'&'
                        | b'|'
                        | b'^'
                        | b'='
                        | b'!'
                        | b'<'
                        | b'>'
                        | b'?'
                        | b':'
                )
            {
                e = rest;
                continue;
            }
        }
        break;
    }
    if matches!(e, "null" | "true" | "false") || is_default_expr(e) {
        return true;
    }
    // Numeric literal (int, float, hex, optional leading `-`).
    let num = e.strip_prefix('-').unwrap_or(e);
    let num_core = num.trim_end_matches(['f', 'F', 'd', 'D', 'm', 'M', 'u', 'U', 'l', 'L']);
    if !num_core.is_empty()
        && (num_core.parse::<f64>().is_ok()
            || num_core
                .strip_prefix("0x")
                .or_else(|| num_core.strip_prefix("0X"))
                .is_some_and(|h| !h.is_empty() && h.chars().all(|c| c.is_ascii_hexdigit())))
    {
        return true;
    }
    // Single string or char literal.
    if (e.starts_with('"') && e.ends_with('"') && e.len() >= 2)
        || (e.starts_with('\'') && e.ends_with('\'') && e.len() >= 3)
    {
        let quote = e.as_bytes()[0];
        let mut i = 1;
        let bytes = e.as_bytes();
        while i + 1 < bytes.len() {
            if bytes[i] == b'\\' {
                i += 2;
                continue;
            }
            if bytes[i] == quote {
                return false;
            }
            i += 1;
        }
        return i + 1 == bytes.len();
    }
    // By-value constructor parameter not mutated or passed by ref/out in the prologue.
    if is_ident(e) && names.value_args.iter().any(|a| a == e) {
        let ends_with_kw = |s: &str, kw: &str| {
            s.strip_suffix(kw).is_some_and(|prefix| {
                !prefix
                    .chars()
                    .next_back()
                    .is_some_and(|c| c.is_alphanumeric() || c == '_' || c == '@')
            })
        };
        for pos in occurrences(prologue_text, e) {
            let before = prologue_text[..pos].trim_end();
            let after = prologue_text[pos + e.len()..].trim_start();
            let by_ref = ends_with_kw(before, "ref")
                || ends_with_kw(before, "out")
                || (before.ends_with('&') && !before.ends_with("&&"));
            let written = (after.starts_with('=') && !after.starts_with("=="))
                || [
                    "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>=", "??=", "++", "--",
                ]
                .iter()
                .any(|op| after.starts_with(op))
                || before.ends_with("++")
                || before.ends_with("--");
            if by_ref || written {
                return false;
            }
        }
        return true;
    }
    false
}

/// What a run of prologue statements does: the items in order, and the
/// value it throws if it ends by throwing.
struct Flow {
    items: Vec<Item>,
    throws: Option<String>,
}

fn is_ident(text: &str) -> bool {
    let mut chars = text.chars();
    chars
        .next()
        .is_some_and(|c| c.is_alphabetic() || c == '_' || c == '@')
        && chars.all(|c| c.is_alphanumeric() || c == '_')
}

/// A slot (`s1e_0`) or temporary (`v12`) the body writer made up.
fn is_made_up(name: &str) -> bool {
    let digits = |s: &str| !s.is_empty() && s.chars().all(|c| c.is_ascii_digit());
    if let Some(rest) = name.strip_prefix('v') {
        return digits(rest);
    }
    if let Some(rest) = name.strip_prefix('s')
        && let Some((offset, index)) = rest.split_once('_')
    {
        return !offset.is_empty()
            && offset.chars().all(|c| c.is_ascii_hexdigit())
            && digits(index);
    }
    false
}

/// Byte ranges of `name` as a whole identifier in `text`, outside string
/// and character literals.
pub(crate) fn occurrences(text: &str, name: &str) -> Vec<usize> {
    let bytes = text.as_bytes();
    let mut found = Vec::new();
    let mut i = 0;
    let word = |b: u8| b.is_ascii_alphanumeric() || b == b'_' || b == b'@';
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
                i += 1;
            }
            b if word(b) => {
                let start = i;
                while i < bytes.len() && word(bytes[i]) {
                    i += 1;
                }
                // A member access (`x.name`) is not the variable.
                let member = start > 0 && bytes[start - 1] == b'.';
                if &text[start..i] == name && !member {
                    found.push(start);
                }
            }
            _ => i += 1,
        }
    }
    found
}

fn replace_at(text: &str, at: usize, len: usize, with: &str) -> String {
    format!("{}{with}{}", &text[..at], &text[at + len..])
}

/// Whether evaluating `text` twice is the same as once: no calls, object
/// creation, assignments or increments.
fn is_pure(text: &str) -> bool {
    let bytes = text.as_bytes();
    if text.contains("new ")
        || text.contains("++")
        || text.contains("--")
        || text.contains("stackalloc")
        || text.contains("throw")
    {
        return false;
    }
    for (i, &b) in bytes.iter().enumerate() {
        if b == b'('
            && i > 0
            && (bytes[i - 1].is_ascii_alphanumeric()
                || bytes[i - 1] == b'_'
                || bytes[i - 1] == b'>')
        {
            // `name(` is a call; `unchecked(` and casts are not.
            let start = text[..i]
                .rfind(|c: char| !(c.is_alphanumeric() || c == '_'))
                .map_or(0, |p| p + 1);
            if !matches!(
                &text[start..i],
                "unchecked" | "checked" | "default" | "typeof" | "sizeof"
            ) {
                return false;
            }
        }
        if b == b'=' {
            let prev = if i > 0 { bytes[i - 1] } else { b' ' };
            let next = bytes.get(i + 1).copied().unwrap_or(b' ');
            if !matches!(prev, b'=' | b'!' | b'<' | b'>') && next != b'=' && next != b'>' {
                return false;
            }
        }
    }
    true
}

fn is_dotted_path(text: &str) -> bool {
    let text = text.strip_prefix("global::").unwrap_or(text);
    !text.is_empty() && text.split('.').all(is_ident)
}

fn wrap(text: &str) -> String {
    if is_ident(text)
        || is_dotted_path(text)
        || (text.starts_with('(') && text.ends_with(')') && balanced(text))
        || text.parse::<f64>().is_ok()
        || (text.starts_with('"') && text.ends_with('"'))
    {
        text.to_string()
    } else {
        format!("({text})")
    }
}

/// `left = right;` split at its assignment (the first ` = ` outside
/// literals and brackets).
pub(crate) fn assignment(line: &str) -> Option<(&str, &str)> {
    let body = line.strip_suffix(';')?;
    let bytes = body.as_bytes();
    let mut depth = 0i32;
    let mut i = 0;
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
            b'=' if depth == 0
                && i > 0
                && bytes[i - 1] == b' '
                && bytes.get(i + 1) == Some(&b' ')
                && !matches!(
                    bytes.get(i.wrapping_sub(2)),
                    Some(b'=' | b'!' | b'<' | b'>')
                ) =>
            {
                return Some((&body[..i - 1], &body[i + 2..]));
            }
            _ => {}
        }
        i += 1;
    }
    None
}

fn flow(stmts: &[Stmt]) -> Result<Flow, String> {
    let mut items = Vec::new();
    for stmt in stmts {
        match stmt {
            Stmt::Label(_) => {}
            Stmt::Line(line) => {
                let line = line.trim();
                if let Some(value) = line
                    .strip_prefix("throw ")
                    .and_then(|l| l.strip_suffix(';'))
                {
                    return Ok(Flow {
                        items,
                        throws: Some(value.to_string()),
                    });
                }
                let Some((left, right)) = assignment(line) else {
                    if let Some(call) = line.strip_suffix(';')
                        && call.ends_with(')')
                    {
                        items.push(Item::Effect(None, call.to_string()));
                        continue;
                    }
                    return Err(format!(
                        "statement before the base constructor call: {line}"
                    ));
                };
                if let Some(field) = left.strip_prefix("this.")
                    && is_ident(field)
                {
                    items.push(Item::Field(field.to_string(), right.to_string()));
                    continue;
                }
                // A call whose result is dropped (`_ = set.Add(x);`).
                if left == "_" {
                    let call = right.strip_suffix(';').unwrap_or(right);
                    items.push(Item::Effect(None, call.to_string()));
                    continue;
                }
                if let Some(lhs_rest) = left.strip_prefix("ref ")
                    && let Some(rhs_target) = right.strip_prefix("ref ")
                    && let Some((ty, alias)) = lhs_rest.rsplit_once(' ')
                    && is_ident(alias)
                {
                    let ty = ty.trim();
                    let rhs_target = rhs_target.trim();
                    if !ty.is_empty() && !rhs_target.is_empty() {
                        items.push(Item::FieldRef {
                            alias: alias.to_string(),
                            ty: ty.to_string(),
                            target: rhs_target.to_string(),
                        });
                        continue;
                    }
                }
                if left.starts_with("ref ") || right.starts_with("ref ") {
                    return Err(format!(
                        "statement before the base constructor call: {line}"
                    ));
                }
                let name = left.rsplit(' ').next().unwrap_or(left);
                if (left.contains(' ') || is_ident(left)) && is_ident(name) {
                    items.push(Item::Bind(name.to_string(), right.to_string()));
                } else {
                    items.push(Item::Effect(Some(left.to_string()), right.to_string()));
                }
            }
            Stmt::If {
                cond,
                then,
                otherwise,
            } => {
                let then = branch(flow(then)?)?;
                let otherwise = branch(flow(otherwise)?)?;
                match (then, otherwise) {
                    (Branch::Throws(_), Branch::Throws(_)) => {
                        return Err("both branches before the base constructor call throw".into());
                    }
                    (Branch::Throws(value), Branch::Binds(binds)) => {
                        items.push(Item::Guard(cond.clone(), value));
                        items.extend(binds.into_iter().map(|(n, e)| Item::Bind(n, e)));
                    }
                    (Branch::Binds(binds), Branch::Throws(value)) => {
                        items.push(Item::Guard(crate::structure::negate(cond), value));
                        items.extend(binds.into_iter().map(|(n, e)| Item::Bind(n, e)));
                    }
                    (Branch::Binds(a), Branch::Binds(b)) => {
                        let mut names: Vec<&String> = Vec::new();
                        for (name, _) in a.iter().chain(&b) {
                            if !names.contains(&name) {
                                names.push(name);
                            }
                        }
                        let value = |binds: &[(String, String)], name: &String| {
                            binds
                                .iter()
                                .find(|(n, _)| n == name)
                                .map_or_else(|| name.clone(), |(_, e)| e.clone())
                        };
                        // A name both branches give the same pure value
                        // does not depend on the condition.
                        let (same, differ): (Vec<&String>, Vec<&String>) = names
                            .into_iter()
                            .partition(|n| value(&a, n) == value(&b, n) && is_pure(&value(&a, n)));
                        if differ.len() > 1 && !is_pure(cond) {
                            return Err(
                                "condition before the base constructor call picks several values"
                                    .into(),
                            );
                        }
                        for name in same {
                            items.push(Item::Bind(name.clone(), value(&a, name)));
                        }
                        if differ.is_empty() && !is_pure(cond) {
                            return Err(
                                "condition before the base constructor call picks nothing".into()
                            );
                        }
                        for name in differ {
                            items.push(Item::Bind(
                                name.clone(),
                                format!(
                                    "{} ? {} : {}",
                                    wrap(cond),
                                    wrap(&value(&a, name)),
                                    wrap(&value(&b, name))
                                ),
                            ));
                        }
                    }
                }
            }
            _ => return Err("control flow before the base constructor call".into()),
        }
    }
    Ok(Flow {
        items,
        throws: None,
    })
}

enum Branch {
    Throws(String),
    /// The values the branch leaves, its own temporaries folded in.
    Binds(Vec<(String, String)>),
}

/// A branch's items as values: temporaries used once by a later value of
/// the branch are folded into it; guards are not allowed inside a branch.
fn branch(flow: Flow) -> Result<Branch, String> {
    let mut binds: Vec<(String, String)> = Vec::new();
    for item in flow.items {
        match item {
            Item::Bind(name, mut expr) => {
                let mut index = 0;
                while index < binds.len() {
                    let (earlier, earlier_expr) = &binds[index];
                    let at = occurrences(&expr, earlier);
                    if at.len() == 1 && is_made_up(earlier) {
                        expr = replace_at(&expr, at[0], earlier.len(), &wrap(earlier_expr));
                        binds.remove(index);
                    } else {
                        index += 1;
                    }
                }
                binds.retain(|(n, _)| *n != name);
                binds.push((name, expr));
            }
            // `x = v` storing a value the branch goes on to use: an
            // assignment expression (`a ?? (cache = new F(...))`).
            Item::Effect(Some(left), right)
                if is_made_up(&right) && binds.iter().any(|(n, _)| *n == right) =>
            {
                let bind = binds
                    .iter_mut()
                    .find(|(n, _)| *n == right)
                    .expect("checked");
                bind.1 = format!("{left} = {}", bind.1);
            }
            _ => {
                return Err(
                    "field store or throw inside a condition before the base constructor call"
                        .into(),
                );
            }
        }
    }
    Ok(match flow.throws {
        // Slot copies on the way to a throw are dead.
        Some(value) if binds.iter().all(|(_, e)| is_pure(e)) => Branch::Throws(value),
        Some(_) => {
            return Err("branch before the base constructor call computes and throws".into());
        }
        None => Branch::Binds(binds),
    })
}

/// A local filled through `out` holds what the call put there: the value it
/// had before (`int n = 0; int.TryParse(s, out n)`) is not what a later
/// mention of it means.
fn out_values(items: &mut Vec<Item>, names: &Names) -> Result<(), String> {
    for name in names.locals.keys() {
        let passed = |item: &Item| match item {
            Item::Bind(_, t) | Item::Field(_, t) | Item::Effect(_, t) => {
                occurrences(t, name).iter().any(|&at| {
                    let before = &t[..at];
                    before.ends_with("out ") || before.ends_with("ref ")
                })
            }
            _ => false,
        };
        let Some(first) = items.iter().position(passed) else {
            continue;
        };
        let bound = |item: &Item| matches!(item, Item::Bind(n, _) if n == name);
        if items[first..].iter().any(bound) {
            return Err(format!(
                "local {name} set after it was passed by reference before the base constructor call"
            ));
        }
        let mut index = 0;
        items.retain(|item| {
            index += 1;
            index > first || !bound(item)
        });
    }
    Ok(())
}

/// Turns the statements before the marker into the initializer and field
/// initializers, removing them and the marker from `stmts`.
pub fn lift(stmts: &mut Vec<Stmt>, names: &Names) -> Result<Lifted, String> {
    while flatten_guard(stmts) {}
    let Some(position) = stmts
        .iter()
        .position(|s| matches!(s, Stmt::Line(l) if l.trim_start().starts_with(MARKER)))
    else {
        return Err("base constructor call inside control flow".into());
    };
    let prologue: Vec<Stmt> = stmts.drain(..=position).collect();
    let (marker, prologue) = prologue.split_last().expect("holds the marker");
    let Stmt::Line(marker) = marker else {
        unreachable!("found as a line")
    };
    let mut initializer = marker
        .trim_start()
        .strip_prefix(MARKER)
        .and_then(|m| m.strip_suffix(';'))
        .ok_or("malformed initializer marker")?
        .to_string();
    let mut flow = flow(prologue)?;
    if flow.throws.is_some() {
        return Err("constructor that throws before calling the base constructor".into());
    }
    out_values(&mut flow.items, names)?;

    // Field stores come first, as C# runs field initializers first.
    let mut fields: Vec<(String, String)> = Vec::new();
    let mut values: Vec<(String, String)> = Vec::new();
    let mut guards: Vec<(usize, String, String)> = Vec::new();
    // Objects and arrays being filled after their creation, by name: they
    // become object, collection and array initializers.
    let mut renames = 0;
    let mut renamed_locals: HashSet<String> = HashSet::default();
    let mut members: HashMap<String, Vec<String>> = HashMap::default();
    let mut adds: HashMap<String, Vec<String>> = HashMap::default();
    let mut elements: HashMap<String, ArrayInit> = HashMap::default();
    let bound = |values: &[(String, String)], name: &str| -> Option<usize> {
        values.iter().rposition(|(n, _)| n == name)
    };
    // What a name stands for through copies (`v2 = l0`).
    let resolve = |values: &[(String, String)], name: &str| -> String {
        let mut name = name.to_string();
        for _ in 0..values.len() + 1 {
            match bound(values, &name) {
                Some(index) if is_ident(&values[index].1) => name = values[index].1.clone(),
                _ => break,
            }
        }
        name
    };
    let is_this = |values: &[(String, String)], name: &str| resolve(values, name) == "this";
    let mut struct_closure: Vec<(String, String)> = Vec::new();
    let mut field_refs: HashMap<String, (RefRoot, Vec<String>)> = HashMap::default();
    let mut all_ref_aliases: Vec<String> = Vec::new();
    let mut struct_fields: Vec<(String, StructFieldInit)> = Vec::new();
    let mut local_structs: HashMap<String, LocalStruct> = HashMap::default();
    let mut consumed_struct_locals: Vec<String> = Vec::new();
    for item in flow.items {
        match item {
            Item::Field(name, value) => {
                if !guards.is_empty() {
                    return Err(
                        "field initializer after a check before the base constructor call".into(),
                    );
                }
                if is_ident(&value)
                    && local_structs
                        .get(&value)
                        .is_some_and(|ls| ls.source_field.as_deref() == Some(name.as_str()))
                {
                    let ls = local_structs.remove(&value).expect("checked");
                    if let Some((_, existing)) = struct_fields.iter_mut().find(|(f, _)| f == &name)
                    {
                        *existing = ls.init;
                    } else {
                        if let Some(prev_idx) = fields.iter().position(|(f, _)| f == &name) {
                            if is_default_expr(&fields[prev_idx].1) {
                                fields.remove(prev_idx);
                            } else {
                                return Err(format!(
                                    "field {name} written both directly and through ref before the base constructor call"
                                ));
                            }
                        }
                        fields.push((name.clone(), String::new()));
                        struct_fields.push((name, ls.init));
                    }
                    if let Some(at) = bound(&values, &value) {
                        values[at].1 = "default".into();
                    }
                    if !consumed_struct_locals.contains(&value) {
                        consumed_struct_locals.push(value);
                    }
                    continue;
                }
                if struct_fields.iter().any(|(f, _)| f == &name) {
                    return Err(format!(
                        "field {name} written both through ref and directly before the base constructor call"
                    ));
                }
                fields.push((name, value));
            }
            Item::FieldRef { alias, ty, target } => {
                if !(is_made_up(&alias) || names.locals.contains_key(&alias)) {
                    return Err(format!(
                        "statement before the base constructor call: ref {ty} {alias} = ref {target};"
                    ));
                }
                // `ref T alias = ref array[index];` on a newly created array.
                if let Some((arr, idx_str)) =
                    target.strip_suffix(']').and_then(|t| t.split_once('['))
                    && is_ident(arr)
                    && (is_made_up(arr) || names.locals.contains_key(arr))
                    && let array = resolve(&values, arr)
                    && let Some(at) = bound(&values, &array)
                    && let Some(length) = array_length(&values[at].1)
                    && let Ok(index) = idx_str.parse::<usize>()
                    && index < length
                {
                    let arr_init = elements
                        .entry(array.clone())
                        .or_insert_with(|| ArrayInit::new(length));
                    match &arr_init.slots[index] {
                        None => {}
                        Some(ArraySlot::Struct(existing)) if existing.ty == ty => {}
                        Some(ArraySlot::Expr(prev)) if is_default_expr(prev) => {
                            arr_init.slots[index] = None;
                        }
                        _ => {
                            return Err(format!(
                                "statement before the base constructor call: ref {ty} {alias} = ref {target};"
                            ));
                        }
                    }
                    field_refs.insert(
                        alias.clone(),
                        (RefRoot::ArrayElem { array, index, ty }, Vec::new()),
                    );
                    if !all_ref_aliases.contains(&alias) {
                        all_ref_aliases.push(alias);
                    }
                    continue;
                }
                let Some((recv, member)) = target.rsplit_once('.') else {
                    return Err(format!(
                        "statement before the base constructor call: ref {ty} {alias} = ref {target};"
                    ));
                };
                if !is_ident(recv) || !is_ident(member) {
                    return Err(format!(
                        "statement before the base constructor call: ref {ty} {alias} = ref {target};"
                    ));
                }
                if is_this(&values, recv) {
                    if !guards.is_empty() {
                        return Err(
                            "field initializer after a check before the base constructor call"
                                .into(),
                        );
                    }
                    if let Some((_, existing)) = struct_fields.iter().find(|(f, _)| f == member) {
                        if existing.ty != ty {
                            return Err(format!(
                                "statement before the base constructor call: ref {ty} {alias} = ref {target};"
                            ));
                        }
                    } else {
                        if let Some(prev_idx) = fields.iter().position(|(f, _)| f == member) {
                            if is_default_expr(&fields[prev_idx].1) {
                                fields.remove(prev_idx);
                            } else {
                                return Err(format!(
                                    "field {member} written both directly and through ref before the base constructor call"
                                ));
                            }
                        }
                        fields.push((member.to_string(), String::new()));
                        struct_fields.push((
                            member.to_string(),
                            StructFieldInit {
                                ty,
                                leaves: Vec::new(),
                                nested: Vec::new(),
                            },
                        ));
                    }
                    field_refs.insert(
                        alias.clone(),
                        (RefRoot::ThisField(member.to_string()), Vec::new()),
                    );
                    if !all_ref_aliases.contains(&alias) {
                        all_ref_aliases.push(alias);
                    }
                    continue;
                }
                if let Some((root, mut path)) = field_refs.get(recv).cloned() {
                    let root_init = match &root {
                        RefRoot::ThisField(root_field) => {
                            if !guards.is_empty() {
                                return Err(
                                    "field initializer after a check before the base constructor call"
                                        .into(),
                                );
                            }
                            let Some((_, init)) =
                                struct_fields.iter_mut().find(|(f, _)| f == root_field)
                            else {
                                return Err(format!(
                                    "statement before the base constructor call: ref {ty} {alias} = ref {target};"
                                ));
                            };
                            init
                        }
                        RefRoot::ArrayElem {
                            array,
                            index,
                            ty: elem_ty,
                        } => {
                            let Some(arr_init) = elements.get_mut(array) else {
                                return Err(format!(
                                    "statement before the base constructor call: ref {ty} {alias} = ref {target};"
                                ));
                            };
                            if arr_init.slots[*index].is_none() {
                                arr_init.slots[*index] = Some(ArraySlot::Struct(StructFieldInit {
                                    ty: elem_ty.clone(),
                                    leaves: Vec::new(),
                                    nested: Vec::new(),
                                }));
                            }
                            let Some(ArraySlot::Struct(init)) = arr_init.slots[*index].as_mut()
                            else {
                                return Err(format!(
                                    "statement before the base constructor call: ref {ty} {alias} = ref {target};"
                                ));
                            };
                            init
                        }
                    };
                    let Some(parent_init) = root_init.navigate_mut(&path) else {
                        return Err(format!(
                            "statement before the base constructor call: ref {ty} {alias} = ref {target};"
                        ));
                    };
                    if let Some((_, existing)) =
                        parent_init.nested.iter().find(|(n, _)| n == member)
                    {
                        if existing.ty != ty {
                            return Err(format!(
                                "statement before the base constructor call: ref {ty} {alias} = ref {target};"
                            ));
                        }
                    } else {
                        parent_init.nested.push((
                            member.to_string(),
                            StructFieldInit {
                                ty,
                                leaves: Vec::new(),
                                nested: Vec::new(),
                            },
                        ));
                    }
                    path.push(member.to_string());
                    field_refs.insert(alias.clone(), (root, path));
                    if !all_ref_aliases.contains(&alias) {
                        all_ref_aliases.push(alias);
                    }
                    continue;
                }
                return Err(format!(
                    "statement before the base constructor call: ref {ty} {alias} = ref {target};"
                ));
            }
            Item::Bind(name, mut value) => {
                if let Some((root, path)) = field_refs.get(&name).cloned() {
                    if let RefRoot::ArrayElem { array, index, .. } = root
                        && path.is_empty()
                        && let Some(arr_init) = elements.get_mut(&array)
                    {
                        if !arr_init.check_effect_order(index, &value) {
                            return Err(format!(
                                "statement before the base constructor call: {name} = {value};"
                            ));
                        }
                        match &arr_init.slots[index] {
                            None => {}
                            Some(ArraySlot::Expr(prev)) if is_order_independent_init(prev) => {}
                            _ => {
                                return Err(format!(
                                    "statement before the base constructor call: {name} = {value};"
                                ));
                            }
                        }
                        arr_init.slots[index] = Some(ArraySlot::Expr(value));
                        continue;
                    }
                    return Err(format!(
                        "statement before the base constructor call: {name} = {value};"
                    ));
                }
                // A variable set again: the earlier value gets its own name.
                if bound(&values, &name).is_some() {
                    renames += 1;
                    let fresh = format!("{name}__{renames}");
                    if names.locals.contains_key(&name) {
                        renamed_locals.insert(fresh.clone());
                    }
                    let rename = |text: &mut String| {
                        for at in occurrences(text, &name).into_iter().rev() {
                            *text = replace_at(text, at, name.len(), &fresh);
                        }
                    };
                    for (n, e) in values.iter_mut() {
                        if *n == name {
                            *n = fresh.clone();
                        }
                        rename(e);
                    }
                    for (_, v) in fields.iter_mut() {
                        rename(v);
                    }
                    for (_, sf) in struct_fields.iter_mut() {
                        sf.rename_ident(&name, &fresh);
                    }
                    for ls in local_structs.values_mut() {
                        ls.init.rename_ident(&name, &fresh);
                    }
                    if let Some(ls) = local_structs.remove(&name) {
                        local_structs.insert(fresh.clone(), ls);
                    }
                    for consumed in consumed_struct_locals.iter_mut() {
                        if *consumed == name {
                            *consumed = fresh.clone();
                        }
                    }
                    for list in members.values_mut().chain(adds.values_mut()) {
                        list.iter_mut().for_each(rename);
                    }
                    for arr_init in elements.values_mut() {
                        arr_init.rename_ident(&name, &fresh);
                    }
                    for (_, c, v) in guards.iter_mut() {
                        rename(c);
                        rename(v);
                    }
                    for map in [&mut members, &mut adds] {
                        if let Some(list) = map.remove(&name) {
                            map.insert(fresh.clone(), list);
                        }
                    }
                    if let Some(arr_init) = elements.remove(&name) {
                        elements.insert(fresh.clone(), arr_init);
                    }
                    for (root, _) in field_refs.values_mut() {
                        if let RefRoot::ArrayElem { array, .. } = root
                            && *array == name
                        {
                            *array = fresh.clone();
                        }
                    }
                    rename(&mut value);
                }
                values.push((name, value));
            }
            Item::Guard(cond, value) => guards.push((values.len(), cond, value)),
            Item::Effect(Some(left), right) => {
                // `x.member = value` on this, on a field ref, on a local struct,
                // or on an object just created.
                if let Some((target, member)) = left.rsplit_once('.')
                    && is_ident(member)
                    && is_ident(target)
                {
                    if is_this(&values, target) {
                        if !guards.is_empty() {
                            return Err(
                                "field initializer after a check before the base constructor call"
                                    .into(),
                            );
                        }
                        if is_ident(&right)
                            && local_structs
                                .get(&right)
                                .is_some_and(|ls| ls.source_field.as_deref() == Some(member))
                        {
                            let ls = local_structs.remove(&right).expect("checked");
                            if let Some((_, existing)) =
                                struct_fields.iter_mut().find(|(f, _)| f == member)
                            {
                                *existing = ls.init;
                            } else {
                                if let Some(prev_idx) = fields.iter().position(|(f, _)| f == member)
                                {
                                    if is_default_expr(&fields[prev_idx].1) {
                                        fields.remove(prev_idx);
                                    } else {
                                        return Err(format!(
                                            "field {member} written both directly and through ref before the base constructor call"
                                        ));
                                    }
                                }
                                fields.push((member.to_string(), String::new()));
                                struct_fields.push((member.to_string(), ls.init));
                            }
                            if let Some(at) = bound(&values, &right) {
                                values[at].1 = "default".into();
                            }
                            if !consumed_struct_locals.contains(&right) {
                                consumed_struct_locals.push(right);
                            }
                            continue;
                        }
                        if struct_fields.iter().any(|(f, _)| f == member) {
                            return Err(format!(
                                "field {member} written both through ref and directly before the base constructor call"
                            ));
                        }
                        fields.push((member.to_string(), right));
                        continue;
                    }
                    if let Some((root, path)) = field_refs.get(target).cloned() {
                        let err_line = format!("{left} = {right};");
                        let root_init = match &root {
                            RefRoot::ThisField(root_field) => {
                                if !guards.is_empty() {
                                    return Err(
                                        "field initializer after a check before the base constructor call"
                                            .into(),
                                    );
                                }
                                let Some((_, init)) =
                                    struct_fields.iter_mut().find(|(f, _)| f == root_field)
                                else {
                                    return Err(format!(
                                        "statement before the base constructor call: {err_line}"
                                    ));
                                };
                                init
                            }
                            RefRoot::ArrayElem {
                                array,
                                index,
                                ty: elem_ty,
                            } => {
                                let Some(arr_init) = elements.get_mut(array) else {
                                    return Err(format!(
                                        "statement before the base constructor call: {err_line}"
                                    ));
                                };
                                if !arr_init.check_effect_order(*index, &right) {
                                    return Err(format!(
                                        "statement before the base constructor call: {err_line}"
                                    ));
                                }
                                if arr_init.slots[*index].is_none() {
                                    arr_init.slots[*index] =
                                        Some(ArraySlot::Struct(StructFieldInit {
                                            ty: elem_ty.clone(),
                                            leaves: Vec::new(),
                                            nested: Vec::new(),
                                        }));
                                }
                                let Some(ArraySlot::Struct(init)) = arr_init.slots[*index].as_mut()
                                else {
                                    return Err(format!(
                                        "statement before the base constructor call: {err_line}"
                                    ));
                                };
                                init
                            }
                        };
                        let Some(node) = root_init.navigate_mut(&path) else {
                            return Err(format!(
                                "statement before the base constructor call: {err_line}"
                            ));
                        };
                        node.set_leaf(member, right, &err_line)?;
                        continue;
                    }
                    if let Some(ls) = local_structs.get_mut(target) {
                        let err_line = format!("{left} = {right};");
                        ls.init.set_leaf(member, right, &err_line)?;
                        continue;
                    }
                    let resolved_target = resolve(&values, target);
                    if bound(&values, &resolved_target).is_some_and(|i| is_creation(&values[i].1))
                        && !adds.contains_key(&resolved_target)
                    {
                        members
                            .entry(resolved_target)
                            .or_default()
                            .push(format!("{member} = {right}"));
                        continue;
                    }
                    // Value-type local initialized field-by-field: either a
                    // read-modify-writeback of `this.<field>` (`l0 = this.F; l0.b = 0.12f; this.F = l0;`)
                    // or a default-initialized struct local (`l0 = default(T); l0.x = 1f;`).
                    // Skip compiler display-class struct closures, which are deferred
                    // into the constructor body below.
                    if let Some(ty) = names.locals.get(target)
                        && !ty.contains("DisplayClass")
                        && !members.contains_key(target)
                        && !adds.contains_key(target)
                        && !elements.contains_key(target)
                    {
                        let err_line = format!("{left} = {right};");
                        let promoted = match bound(&values, target) {
                            Some(at) => {
                                let rhs = values[at].1.trim().to_string();
                                if let Some(field) = rhs.strip_prefix("this.")
                                    && is_ident(field)
                                    && guards.is_empty()
                                {
                                    let existing_init = if let Some((_, sf)) =
                                        struct_fields.iter().find(|(f, _)| f == field)
                                    {
                                        (sf.ty == *ty).then(|| sf.clone())
                                    } else if let Some(prev_idx) =
                                        fields.iter().position(|(f, _)| f == field)
                                    {
                                        is_default_expr(&fields[prev_idx].1).then(|| {
                                            StructFieldInit {
                                                ty: ty.clone(),
                                                leaves: Vec::new(),
                                                nested: Vec::new(),
                                            }
                                        })
                                    } else {
                                        Some(StructFieldInit {
                                            ty: ty.clone(),
                                            leaves: Vec::new(),
                                            nested: Vec::new(),
                                        })
                                    };
                                    existing_init.map(|init| LocalStruct {
                                        source_field: Some(field.to_string()),
                                        init,
                                    })
                                } else if is_default_expr(&rhs) {
                                    Some(LocalStruct {
                                        source_field: None,
                                        init: StructFieldInit {
                                            ty: ty.clone(),
                                            leaves: Vec::new(),
                                            nested: Vec::new(),
                                        },
                                    })
                                } else {
                                    None
                                }
                            }
                            None => {
                                values.push((target.to_string(), "default".into()));
                                Some(LocalStruct {
                                    source_field: None,
                                    init: StructFieldInit {
                                        ty: ty.clone(),
                                        leaves: Vec::new(),
                                        nested: Vec::new(),
                                    },
                                })
                            }
                        };
                        if let Some(mut ls) = promoted {
                            ls.init.set_leaf(member, right, &err_line)?;
                            local_structs.insert(target.to_string(), ls);
                            continue;
                        }
                    }
                }
                // `x[key] = value` on an object just created: an index
                // initializer.
                if let Some((target, index)) =
                    left.strip_suffix(']').and_then(|l| l.split_once('['))
                    && is_ident(target)
                    && let target = resolve(&values, target)
                    && bound(&values, &target).is_some_and(|i| is_creation(&values[i].1))
                    && !adds.contains_key(&target)
                {
                    members
                        .entry(target)
                        .or_default()
                        .push(format!("[{index}] = {right}"));
                    continue;
                }
                // `array[i] = value` filling a new array (possibly sparse when
                // default-valued zero elements were elided by the optimizer).
                if let Some((target, index)) =
                    left.strip_suffix(']').and_then(|l| l.split_once('['))
                    && is_ident(target)
                    && (is_made_up(target) || names.locals.contains_key(target))
                    && let target = resolve(&values, target)
                    && let Some(at) = bound(&values, &target)
                    && let Some(length) = array_length(&values[at].1)
                    && let Ok(index) = index.parse::<usize>()
                    && index < length
                {
                    let arr_init = elements
                        .entry(target)
                        .or_insert_with(|| ArrayInit::new(length));
                    let slot_ok = match &arr_init.slots[index] {
                        None => true,
                        Some(ArraySlot::Expr(prev)) => is_order_independent_init(prev),
                        Some(ArraySlot::Struct(_)) => false,
                    };
                    if slot_ok && arr_init.check_effect_order(index, &right) {
                        arr_init.slots[index] = Some(ArraySlot::Expr(right));
                        continue;
                    }
                }
                // `x = w + 1` where `w = x` was read just before: `x++`.
                {
                    let inner = without_wrapper(&right);
                    let step = inner
                        .strip_suffix(" + 1")
                        .map(|w| (w, "++"))
                        .or_else(|| inner.strip_suffix(" - 1").map(|w| (w, "--")));
                    if let Some((read, step)) = step
                        && is_made_up(read)
                        && let Some(at) = bound(&values, read)
                        && values[at].1 == left
                    {
                        values[at].1 = format!("{left}{step}");
                        continue;
                    }
                }
                // `x = w` where `w = x + 1` was just computed: `++x`.
                if let Some(at) = bound(&values, &right) {
                    let expr = &values[at].1;
                    let inner = without_wrapper(expr);
                    let step = if inner == format!("{left} + 1") {
                        Some("++")
                    } else if inner == format!("{left} - 1") {
                        Some("--")
                    } else {
                        None
                    };
                    if let Some(step) = step {
                        values[at].1 = format!("{step}{left}");
                        continue;
                    }
                    // Storing a value that is used later: an assignment
                    // expression where it is used.
                    if is_made_up(&right) {
                        values[at].1 = format!("{left} = {}", values[at].1);
                        continue;
                    }
                }
                // A struct closure (for local functions) gets a parameter:
                // nothing before the base call sees the closure, so the
                // store can wait, and reads of it are the parameter.
                if let Some((target, member)) = left.split_once('.')
                    && is_ident(member)
                    && names
                        .locals
                        .get(target)
                        .is_some_and(|ty| ty.contains("DisplayClass"))
                    && bound(&values, target).is_none()
                    && names.args.contains(&right)
                {
                    struct_closure.push((left.clone(), right.clone()));
                    continue;
                }
                return Err(format!(
                    "statement before the base constructor call: {left} = {right};"
                ));
            }
            Item::Effect(None, call) => {
                // `list.Add(x)` filling a new collection.
                if let Some((target, rest)) = call.split_once(".Add(")
                    && is_ident(target)
                    && let target = resolve(&values, target)
                    && bound(&values, &target).is_some_and(|i| is_creation(&values[i].1))
                    && !members.contains_key(&target)
                {
                    let args = &rest[..rest.len() - 1];
                    let element = if top_level_comma(args).is_some() {
                        format!("{{ {args} }}")
                    } else {
                        args.to_string()
                    };
                    adds.entry(target).or_default().push(element);
                    continue;
                }
                return Err(format!(
                    "statement before the base constructor call: {call};"
                ));
            }
        }
    }
    let mut rest_lines = Vec::new();
    crate::structure::print(stmts, 0, &mut rest_lines);
    let rest = rest_lines.join("\n");
    let mentions_anywhere = |alias: &str,
                             initializer: &str,
                             rest: &str,
                             values: &[(String, String)],
                             fields: &[(String, String)],
                             struct_fields: &[(String, StructFieldInit)],
                             local_structs: &HashMap<String, LocalStruct>,
                             members: &HashMap<String, Vec<String>>,
                             adds: &HashMap<String, Vec<String>>,
                             elements: &HashMap<String, ArrayInit>,
                             guards: &[(usize, String, String)]| {
        !occurrences(initializer, alias).is_empty()
            || !occurrences(rest, alias).is_empty()
            || values
                .iter()
                .any(|(_, e)| !occurrences(e, alias).is_empty())
            || fields
                .iter()
                .any(|(_, v)| !occurrences(v, alias).is_empty())
            || struct_fields.iter().any(|(_, sf)| sf.mentions(alias))
            || local_structs.values().any(|ls| ls.init.mentions(alias))
            || members
                .values()
                .chain(adds.values())
                .flatten()
                .any(|e| !occurrences(e, alias).is_empty())
            || elements.values().any(|arr| arr.mentions(alias))
            || guards.iter().any(|(_, c, v)| {
                !occurrences(c, alias).is_empty() || !occurrences(v, alias).is_empty()
            })
    };
    // Verify no `ref` alias to a struct field or array element escaped anywhere.
    for alias in &all_ref_aliases {
        if mentions_anywhere(
            alias,
            &initializer,
            &rest,
            &values,
            &fields,
            &struct_fields,
            &local_structs,
            &members,
            &adds,
            &elements,
            &guards,
        ) {
            return Err(format!(
                "ref {alias} to field escapes before the base constructor call"
            ));
        }
    }
    // Verify no struct local folded back into `this.<field>` escaped anywhere.
    for consumed in &consumed_struct_locals {
        if mentions_anywhere(
            consumed,
            &initializer,
            &rest,
            &values,
            &fields,
            &struct_fields,
            &local_structs,
            &members,
            &adds,
            &elements,
            &guards,
        ) {
            return Err(format!(
                "statement before the base constructor call: {consumed} escapes"
            ));
        }
    }
    // Fold each initialized struct field into `new T { ... }` (or a full copy
    // local when all instance fields were copied 1:1) at its placeholder slot.
    for (field, sf) in &struct_fields {
        if sf.is_empty() {
            return Err(format!(
                "ref to field {field} has no sub-field writes before the base constructor call"
            ));
        }
        let formatted = sf.format_expr(names);
        let slot = fields
            .iter_mut()
            .find(|(f, v)| f == field && v.is_empty())
            .ok_or_else(|| format!("missing placeholder for struct field {field}"))?;
        slot.1 = formatted;
    }
    // A closure's display class gets the constructor's parameters before
    // the base call, and the initializer reads them back from it (`seed`
    // as `l0.seed`): read the parameters instead, so the display class
    // can be made in the body.
    for (name, list) in &members {
        let creation = bound(&values, name)
            .map(|i| values[i].1.clone())
            .unwrap_or_default();
        if !names.locals.contains_key(name) || !creation.contains("DisplayClass") {
            continue;
        }
        for member in list {
            let Some((field, value)) = member.split_once(" = ") else {
                continue;
            };
            if !names.args.iter().any(|a| a == value) {
                continue;
            }
            let access = format!("{name}.{field}");
            let replace = |text: &mut String| {
                for at in occurrences(text, name).into_iter().rev() {
                    let end = at + access.len();
                    if text[at..].starts_with(&access)
                        && !text[end..].starts_with(|c: char| c.is_alphanumeric() || c == '_')
                    {
                        *text = replace_at(text, at, access.len(), value);
                    }
                }
            };
            for (n, e) in values.iter_mut() {
                if n != name {
                    replace(e);
                }
            }
            for (_, v) in fields.iter_mut() {
                replace(v);
            }
            replace(&mut initializer);
        }
    }
    for (access, value) in &struct_closure {
        let target = access.split('.').next().unwrap_or(access);
        let replace = |text: &mut String| {
            for at in occurrences(text, target).into_iter().rev() {
                let end = at + access.len();
                if text[at..].starts_with(access.as_str())
                    && !text[end..].starts_with(|c: char| c.is_alphanumeric() || c == '_')
                {
                    *text = replace_at(text, at, access.len(), value);
                }
            }
        };
        for (_, e) in values.iter_mut() {
            replace(e);
        }
        for (_, v) in fields.iter_mut() {
            replace(v);
        }
        replace(&mut initializer);
    }
    let mut containers: Vec<String> = Vec::new();
    for (name, expr) in values.iter_mut() {
        let list = members
            .remove(name.as_str())
            .or_else(|| adds.remove(name.as_str()));
        if let Some(list) = list {
            *expr = format!("{expr} {{ {} }}", list.join(", "));
            containers.push(name.clone());
        } else if let Some(arr_init) = elements.remove(name.as_str()) {
            if array_length(expr) != Some(arr_init.slots.len()) {
                return Err("array partly filled before the base constructor call".into());
            }
            let holes = arr_init.slots.iter().filter(|s| s.is_none()).count();
            if holes > 64 {
                return Err("array partly filled before the base constructor call".into());
            }
            let open = expr.rfind('[').ok_or("array creation expected")?;
            let mut items = Vec::with_capacity(arr_init.slots.len());
            for slot in arr_init.slots {
                match slot {
                    Some(ArraySlot::Expr(e)) => items.push(e),
                    Some(ArraySlot::Struct(sf)) => {
                        if sf.is_empty() {
                            return Err(
                                "array partly filled before the base constructor call".into()
                            );
                        }
                        items.push(sf.format_expr(names));
                    }
                    None => items.push("default".to_string()),
                }
            }
            *expr = format!("{}[] {{ {} }}", &expr[..open], items.join(", "));
            containers.push(name.clone());
        } else if let Some(ls) = local_structs.remove(name.as_str()) {
            let formatted = ls.init.format_expr(names);
            if ls.source_field.is_some() && !is_order_independent_init(&formatted) {
                return Err(format!(
                    "statement before the base constructor call: {name} copied from field"
                ));
            }
            *expr = formatted;
            containers.push(name.clone());
        }
    }
    // A guard throws before what follows it is computed: it wraps the next
    // value, or the whole argument list.
    for (before, cond, value) in guards.into_iter().rev() {
        // Values nothing reads and that do nothing (`this` copied into a
        // stack slot) are dropped later: the guard goes on the next one.
        let referenced = |index: usize| {
            let name = &values[index].0;
            !occurrences(&initializer, name).is_empty()
                || fields.iter().any(|(_, v)| !occurrences(v, name).is_empty())
                || values
                    .iter()
                    .enumerate()
                    .any(|(i, (_, e))| i != index && !occurrences(e, name).is_empty())
        };
        let mut before_used = before;
        while before_used < values.len()
            && is_pure(&values[before_used].1)
            && !referenced(before_used)
        {
            before_used += 1;
        }
        // `x ?? throw e`: the guard tests the value just computed.
        if before > 0
            && let Some(tested) = null_test(&cond)
            && values[before - 1].0 == tested
        {
            let expr = &mut values[before - 1].1;
            *expr = format!("{} ?? throw {value}", wrap(expr));
        } else if let Some((_, expr)) = values.get_mut(before_used) {
            *expr = format!("{} ? throw {value} : {}", wrap(&cond), wrap(expr));
        } else {
            let Some(open) = initializer.find('(') else {
                return Err("malformed initializer".into());
            };
            if initializer[open + 1..].starts_with(')') {
                return Err("guard before a base constructor call without arguments".into());
            }
            // Wrap the first argument.
            let args = &initializer[open + 1..initializer.len() - 1];
            let first_end = top_level_comma(args).unwrap_or(args.len());
            let first = &args[..first_end];
            initializer = format!(
                "{}({} ? throw {value} : {}{})",
                &initializer[..open],
                wrap(&cond),
                wrap(first),
                &args[first_end..]
            );
        }
    }

    // What fills a container was made after it and goes inside it, when
    // nothing else uses it; inner containers first.
    let mut removed = vec![false; values.len()];
    for index in (0..values.len()).rev() {
        if !containers.contains(&values[index].0) {
            continue;
        }
        for later in index + 1..values.len() {
            if removed[later] {
                continue;
            }
            let name = values[later].0.clone();
            let inlinable_local = (names.locals.contains_key(&name)
                && occurrences(&rest, &name).is_empty())
                || renamed_locals.contains(&name);
            if !(is_made_up(&name) || inlinable_local) {
                continue;
            }
            let at = occurrences(&values[index].1, &name);
            let elsewhere = values
                .iter()
                .enumerate()
                .filter(|(i, _)| *i != index && !removed[*i])
                .map(|(_, (_, e))| occurrences(e, &name).len())
                .sum::<usize>()
                + occurrences(&initializer, &name).len()
                + fields
                    .iter()
                    .map(|(_, v)| occurrences(v, &name).len())
                    .sum::<usize>();
            if !at.is_empty() && (at.len() == 1 || is_pure(&values[later].1)) && elsewhere == 0 {
                let replacement = wrap(&values[later].1);
                for &pos in at.iter().rev() {
                    values[index].1 = replace_at(&values[index].1, pos, name.len(), &replacement);
                }
                removed[later] = true;
            }
        }
    }
    let mut keep = removed.iter().map(|r| !r);
    values.retain(|_| keep.next().unwrap_or(true));

    // Values used once go in place; a value used in its own guard (`??`)
    // or several times stays only if evaluating it again changes nothing.
    // Field values and then the initializer, as one text so values computed
    // for them are placed and ordered alike.
    const SEPARATOR: &str = "\u{1}";
    let mut text = fields
        .iter()
        .map(|(_, value)| format!("{value}{SEPARATOR}"))
        .collect::<String>()
        + &initializer;
    let mut deferred: Vec<String> = struct_closure
        .iter()
        .map(|(access, value)| format!("{access} = {value};"))
        .collect();
    // Each placed value with the span of text it occupies.
    let mut order: Vec<(usize, usize, usize)> = Vec::new();
    for (index, (name, expr)) in values.iter().enumerate().rev() {
        let at = occurrences(&text, name);
        if at.is_empty() {
            if is_pure(expr) {
                continue;
            }
            // A closure's display class made early for the body's lambdas:
            // nothing before the base call sees it, so it can wait.
            if names.locals.contains_key(name)
                && expr.starts_with("new ")
                && expr.contains("DisplayClass")
                && expr
                    .split(" { ")
                    .next()
                    .is_some_and(|creation| creation.ends_with("()"))
            {
                deferred.push(format!("{name} = {expr};"));
                continue;
            }
            return Err(format!(
                "a value computed before the base constructor call is not used: {name}"
            ));
        }
        if at.len() > 1 && !is_pure(expr) {
            return Err("a value computed before the base constructor call is used twice".into());
        }
        let replacement = wrap(expr);
        for &position in at.iter().rev() {
            text = replace_at(&text, position, name.len(), &replacement);
            let shift = |p: &mut usize| {
                *p = (*p as isize + replacement.len() as isize - name.len() as isize) as usize;
            };
            for entry in order.iter_mut() {
                if entry.1 > position {
                    shift(&mut entry.1);
                }
                if entry.2 > position {
                    shift(&mut entry.2);
                }
            }
            order.push((index, position, position + replacement.len()));
        }
    }
    // Side effects keep their order. A value's own work happens when its
    // text ends (after the values inside it), so earlier values must end
    // no later than later ones.
    // Containers filled by initializers exist before their contents run.
    order.sort_by_key(|&(index, start, end)| {
        (
            if containers.contains(&values[index].0) {
                start
            } else {
                end
            },
            index,
        )
    });
    let mut last = 0;
    for (index, _, _) in order {
        // Values without side effects (copies, constants) may go anywhere.
        if is_pure(&values[index].1) {
            continue;
        }
        if index < last {
            return Err(
                "values before the base constructor call would run in another order".into(),
            );
        }
        last = index;
    }

    let prologue_text = text.clone();
    let mut parts: Vec<String> = text.split(SEPARATOR).map(str::to_string).collect();
    let mut text = parts.pop().expect("the initializer");
    for ((_, value), part) in fields.iter_mut().zip(parts) {
        let stripped = crate::structure::strip_parens(&part);
        *value = collapse_struct_constant_inits(stripped, names);
    }
    // Locals given their value here must not be read by the body, which
    // runs after the base constructor, unless the initializer is a constant,
    // `default`, or an unmutated by-value parameter that can safely run right
    // after the base constructor call.
    for (name, expr) in &values {
        let moved = deferred
            .iter()
            .any(|d| d.starts_with(&format!("{name} = ")));
        if names.locals.contains_key(name) && !moved && !occurrences(&rest, name).is_empty() {
            if is_deferrable_local_value(expr, names, &prologue_text) {
                deferred.push(format!("{name} = {expr};"));
                continue;
            }
            return Err(format!(
                "local {name} is set before the base constructor call and read after it"
            ));
        }
    }

    // What the expression may still mention: arguments, and locals the
    // initializer itself declares as `out` variables.
    let mut out_locals = Vec::new();
    for name in names.locals.keys() {
        let at = occurrences(&text, name);
        if at.is_empty() {
            continue;
        }
        let first = at[0];
        if !text[..first].ends_with("out ") {
            return Err(format!(
                "local {name} read before the base constructor call"
            ));
        }
        let ty = &names.locals[name];
        text = replace_at(&text, first, name.len(), &format!("{ty} {name}"));
        out_locals.push(name.clone());
    }
    let words = |t: &str| -> Vec<String> {
        t.split(|c: char| !(c.is_alphanumeric() || c == '_'))
            .filter(|w| is_made_up(w))
            .map(str::to_string)
            .collect()
    };
    if let Some(name) = words(&text).first().cloned().or_else(|| {
        renamed_locals
            .iter()
            .find(|l| !occurrences(&text, l).is_empty())
            .cloned()
    }) {
        return Err(format!(
            "{name} is not known before the base constructor call"
        ));
    }
    let mut fields_read_parameters = false;
    for (name, value) in &fields {
        let mentions = |n: &str| !occurrences(value, n).is_empty();
        if mentions("this")
            || mentions("base")
            || names.locals.keys().any(|l| mentions(l))
            || renamed_locals.iter().any(|l| mentions(l))
            || !words(value).is_empty()
        {
            return Err(format!(
                "field {name} is initialized from something only the constructor has"
            ));
        }
        if names.args.iter().any(|a| mentions(a)) {
            fields_read_parameters = true;
        }
    }
    for statement in &deferred {
        if !words(statement).is_empty()
            || renamed_locals
                .iter()
                .any(|l| !occurrences(statement, l).is_empty())
        {
            return Err("a closure made before the base constructor call uses a temporary".into());
        }
    }
    Ok(Lifted {
        initializer: text,
        fields,
        out_locals,
        deferred,
        fields_read_parameters,
    })
}

/// `new X(...)`: an object creation an initializer can follow.
fn is_creation(expr: &str) -> bool {
    expr.starts_with("new ") && expr.ends_with(')') && !expr.contains('{')
}

/// The length of `new T[n]` (including `L`/`U` integer suffixes).
fn array_length(expr: &str) -> Option<usize> {
    let rest = expr.strip_prefix("new ")?.strip_suffix(']')?;
    let open = rest.rfind('[')?;
    let len = rest[open + 1..]
        .trim()
        .trim_end_matches(['L', 'l', 'U', 'u']);
    len.parse().ok()
}

/// The variable a condition tests for null: `x == null`, `(object)(x) ==
/// null`, or their negated `!=` forms.
fn null_test(cond: &str) -> Option<&str> {
    let mut cond = cond.trim();
    let mut negated = false;
    loop {
        if let Some(inner) = cond.strip_prefix('!') {
            negated = !negated;
            cond = inner;
        } else if cond.starts_with('(') && cond.ends_with(')') && balanced(cond) {
            cond = &cond[1..cond.len() - 1];
        } else {
            break;
        }
    }
    let (left, equal) = if let Some(left) = cond.strip_suffix(" == null") {
        (left, true)
    } else {
        (cond.strip_suffix(" != null")?, false)
    };
    if equal == negated {
        return None;
    }
    let left = left.strip_prefix("(object)").unwrap_or(left);
    let left = left
        .strip_prefix('(')
        .and_then(|l| l.strip_suffix(')'))
        .unwrap_or(left);
    is_ident(left).then_some(left)
}

/// `text` without an `unchecked(...)` or `(...)` around all of it.
fn without_wrapper(text: &str) -> &str {
    let inner = text.strip_prefix("unchecked").unwrap_or(text);
    if inner.starts_with('(') && balanced(inner) {
        &inner[1..inner.len() - 1]
    } else {
        text
    }
}

/// Whether the `(` at the start of `text` closes at its end.
fn balanced(text: &str) -> bool {
    let mut depth = 0;
    for (i, c) in text.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 && i != text.len() - 1 {
                    return false;
                }
            }
            _ => {}
        }
    }
    depth == 0
}

fn has_marker(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match s {
        Stmt::Line(l) => l.trim_start().starts_with(MARKER),
        Stmt::If {
            then, otherwise, ..
        } => has_marker(then) || has_marker(otherwise),
        _ => false,
    })
}

/// Assignments ending in a throw.
fn only_throws(stmts: &[Stmt]) -> bool {
    match stmts.split_last() {
        Some((Stmt::Line(last), rest)) => {
            last.trim_start().starts_with("throw ")
                && rest.iter().all(|s| match s {
                    Stmt::Line(l) => assignment(l.trim()).is_some(),
                    Stmt::Label(_) => true,
                    _ => false,
                })
        }
        _ => false,
    }
}

/// `if (c) { ...marker... } else { throw e; }` becomes `if (!c) { throw e; }`
/// followed by the other branch, bringing the marker to the top level.
fn flatten_guard(stmts: &mut Vec<Stmt>) -> bool {
    for index in 0..stmts.len() {
        let Stmt::If {
            cond,
            then,
            otherwise,
        } = &stmts[index]
        else {
            continue;
        };
        // `if (c) { ...marker...; return; } ...; throw e;`
        if has_marker(then)
            && otherwise.is_empty()
            && crate::structure::ends_in_jump(then)
            && only_throws(&stmts[index + 1..])
        {
            let following: Vec<Stmt> = stmts.drain(index + 1..).collect();
            let Stmt::If { otherwise, .. } = &mut stmts[index] else {
                unreachable!("matched above")
            };
            *otherwise = following;
            return true;
        }
        let (guard, rest) = if has_marker(then) && only_throws(otherwise) {
            (crate::structure::negate(cond), then.clone())
        } else if has_marker(otherwise) && only_throws(then) {
            (cond.clone(), otherwise.clone())
        } else {
            continue;
        };
        let throw = if has_marker(then) {
            otherwise.clone()
        } else {
            then.clone()
        };
        let mut replacement = vec![Stmt::If {
            cond: guard,
            then: throw,
            otherwise: Vec::new(),
        }];
        replacement.extend(rest);
        stmts.splice(index..=index, replacement);
        return true;
    }
    false
}

/// The first comma of `args` outside brackets and literals.
pub(crate) fn top_level_comma(args: &str) -> Option<usize> {
    let mut depth = 0i32;
    let bytes = args.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth -= 1,
            // Type arguments (`List<int, T>`), not comparisons (` < `).
            b'<' if i > 0 && bytes[i - 1] != b' ' => depth += 1,
            b'>' if i > 0
                && bytes[i - 1] != b' '
                && bytes[i - 1] != b'='
                && bytes[i - 1] != b'-' =>
            {
                depth -= 1
            }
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
            b',' if depth == 0 => return Some(i),
            _ => {}
        }
        i += 1;
    }
    None
}

fn split_top_level(text: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut rest = text.trim();
    if rest.is_empty() {
        return parts;
    }
    while let Some(at) = top_level_comma(rest) {
        parts.push(rest[..at].trim());
        rest = rest[at + 1..].trim();
    }
    if !rest.is_empty() {
        parts.push(rest);
    }
    parts
}

/// Matching closing delimiter for the opening delimiter at byte 0 (`(`, `[`,
/// `{`, or `<`), skipping string/char literals.
pub(crate) fn matching_close(text: &str, open: u8, close: u8) -> Option<usize> {
    let bytes = text.as_bytes();
    if bytes.first() != Some(&open) {
        return None;
    }
    let mut depth = 0i32;
    let mut i = 0;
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
            b if b == open => depth += 1,
            b if b == close => {
                depth -= 1;
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

fn is_side_effect_free_ctor_type(ty: &str) -> bool {
    let ty = ty.trim();
    let ty = ty.strip_prefix("global::").unwrap_or(ty);
    let base = ty.split('<').next().unwrap_or(ty).trim();
    matches!(
        base,
        "object"
            | "System.Object"
            | "System.Collections.Generic.List"
            | "System.Collections.Generic.Dictionary"
            | "System.Collections.Generic.HashSet"
            | "System.Collections.Generic.Queue"
            | "System.Collections.Generic.Stack"
            | "System.Collections.Generic.LinkedList"
            | "System.Collections.Generic.SortedList"
            | "System.Collections.Generic.SortedSet"
            | "System.Collections.Generic.SortedDictionary"
            | "System.Collections.Generic.KeyValuePair"
            | "System.Text.StringBuilder"
            | "System.TimeSpan"
            | "System.DateTime"
            | "System.DateTimeOffset"
            | "System.Guid"
            | "System.Nullable"
            | "UnityEngine.Vector2"
            | "UnityEngine.Vector3"
            | "UnityEngine.Vector4"
            | "UnityEngine.Vector2Int"
            | "UnityEngine.Vector3Int"
            | "UnityEngine.Color"
            | "UnityEngine.Color32"
            | "UnityEngine.Quaternion"
            | "UnityEngine.Rect"
            | "UnityEngine.RectInt"
            | "UnityEngine.Bounds"
            | "UnityEngine.BoundsInt"
            | "UnityEngine.Matrix4x4"
            | "UnityEngine.Ray"
            | "UnityEngine.Plane"
            | "UnityEngine.AnimationCurve"
            | "UnityEngine.Keyframe"
            | "UnityEngine.Gradient"
            | "UnityEngine.MaterialPropertyBlock"
            | "UnityEngine.WaitForSeconds"
            | "UnityEngine.WaitForEndOfFrame"
            | "UnityEngine.WaitForFixedUpdate"
            | "UnityEngine.Events.UnityEvent"
    )
}

fn check_brace_inits(body: &str, depth: usize) -> bool {
    for item in split_top_level(body) {
        if item.starts_with('{') && item.ends_with('}') {
            if !check_brace_inits(&item[1..item.len() - 1], depth + 1) {
                return false;
            }
            continue;
        }
        if let Some((lhs, rhs)) = split_top_level_assign(item) {
            let lhs = lhs.trim();
            if let Some(key) = lhs.strip_prefix('[').and_then(|s| s.strip_suffix(']')) {
                if !is_order_independent_inner(key, depth + 1) {
                    return false;
                }
            } else if !is_ident(lhs) {
                return false;
            }
            if !is_order_independent_inner(rhs, depth + 1) {
                return false;
            }
        } else if !is_order_independent_inner(item, depth + 1) {
            return false;
        }
    }
    true
}

fn split_top_level_assign(text: &str) -> Option<(&str, &str)> {
    let bytes = text.as_bytes();
    let mut depth = 0i32;
    let mut i = 0;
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
            b'=' if depth == 0 => {
                let prev = if i > 0 { bytes[i - 1] } else { b' ' };
                let next = bytes.get(i + 1).copied().unwrap_or(b' ');
                if !matches!(prev, b'=' | b'!' | b'<' | b'>') && next != b'=' && next != b'>' {
                    return Some((&text[..i], &text[i + 1..]));
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

fn is_order_independent_inner(expr: &str, depth: usize) -> bool {
    if depth > 16 {
        return false;
    }
    let mut expr = expr.trim();
    loop {
        let unwrapped = without_wrapper(expr).trim();
        if unwrapped.len() < expr.len() {
            expr = unwrapped;
            continue;
        }
        // Strip leading cast `(T)x`.
        if expr.starts_with('(')
            && let Some(close) = matching_close(expr, b'(', b')')
            && close + 1 < expr.len()
        {
            let rest = expr[close + 1..].trim();
            if !rest.is_empty()
                && !matches!(
                    rest.as_bytes()[0],
                    b'+' | b'-'
                        | b'*'
                        | b'/'
                        | b'%'
                        | b'&'
                        | b'|'
                        | b'^'
                        | b'='
                        | b'!'
                        | b'<'
                        | b'>'
                        | b'?'
                        | b':'
                )
            {
                expr = rest;
                continue;
            }
        }
        break;
    }
    if is_pure(expr) {
        return true;
    }
    if let Some(rest) = expr
        .strip_prefix("global::System.Array.Empty<")
        .or_else(|| expr.strip_prefix("System.Array.Empty<"))
        && rest.ends_with(">()")
    {
        return true;
    }
    let Some(rest) = expr.strip_prefix("new ") else {
        return false;
    };
    let rest = rest.trim();
    // Parse type name (including `global::`, `.`, nested `<...>`).
    let bytes = rest.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'<' => {
                let Some(close) = matching_close(&rest[i..], b'<', b'>') else {
                    return false;
                };
                i += close + 1;
            }
            b'(' | b'[' | b'{' | b' ' => break,
            _ => i += 1,
        }
    }
    let ty_name = rest[..i].trim();
    let tail = rest[i..].trim();
    // Array creation: `new T[n]`, `new T[] { ... }`, `new T[n] { ... }`.
    if tail.starts_with('[') {
        let Some(close) = matching_close(tail, b'[', b']') else {
            return false;
        };
        let dims = tail[1..close].trim();
        if !dims.is_empty()
            && !split_top_level(dims)
                .into_iter()
                .all(|d| is_order_independent_inner(d, depth + 1))
        {
            return false;
        }
        let mut after = tail[close + 1..].trim();
        // Jagged array brackets like `new int[3][]`.
        while after.starts_with("[]") {
            after = after[2..].trim();
        }
        if after.is_empty() {
            return true;
        }
        if after.starts_with('{') && after.ends_with('}') {
            return check_brace_inits(&after[1..after.len() - 1], depth + 1);
        }
        return false;
    }
    if !is_side_effect_free_ctor_type(ty_name) {
        return false;
    }
    let after_args = if tail.starts_with('(') {
        let Some(close) = matching_close(tail, b'(', b')') else {
            return false;
        };
        let args = &tail[1..close];
        if !split_top_level(args)
            .into_iter()
            .all(|a| is_order_independent_inner(a, depth + 1))
        {
            return false;
        }
        tail[close + 1..].trim()
    } else {
        tail
    };
    if after_args.is_empty() {
        return true;
    }
    if after_args.starts_with('{') && after_args.ends_with('}') {
        return check_brace_inits(&after_args[1..after_args.len() - 1], depth + 1);
    }
    false
}

/// Whether a field initializer expression has no observable side effects, so
/// reordering it relative to other side-effect-free field initializers cannot
/// change program behavior.
pub(crate) fn is_order_independent_init(expr: &str) -> bool {
    is_order_independent_inner(expr, 0)
}

/// Conservative check for whether a pure initializer may read mutable static
/// state (used only when reordering across an effectful initializer).
fn may_read_mutable_static(expr: &str) -> bool {
    let bytes = expr.as_bytes();
    let mut i = 0;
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
                i += 1;
            }
            // Type contexts (`default(T)`, `typeof(T)`, `sizeof(T)`) do not read fields.
            b'd' if expr[i..].starts_with("default(") => {
                if let Some(c) = matching_close(&expr[i + 7..], b'(', b')') {
                    i += 7 + c + 1;
                    continue;
                }
                i += 1;
            }
            b't' if expr[i..].starts_with("typeof(") => {
                if let Some(c) = matching_close(&expr[i + 6..], b'(', b')') {
                    i += 6 + c + 1;
                    continue;
                }
                i += 1;
            }
            b's' if expr[i..].starts_with("sizeof(") => {
                if let Some(c) = matching_close(&expr[i + 6..], b'(', b')') {
                    i += 6 + c + 1;
                    continue;
                }
                i += 1;
            }
            // Cast `(Type)` or `new Type`: skip the type name itself.
            b'n' if expr[i..].starts_with("new ") => {
                i += 4;
                while i < bytes.len() && !matches!(bytes[i], b'(' | b'[' | b'{' | b' ') {
                    if bytes[i] == b'<'
                        && let Some(c) = matching_close(&expr[i..], b'<', b'>')
                    {
                        i += c + 1;
                    } else {
                        i += 1;
                    }
                }
            }
            b'.' => {
                // Decimal float literal (`0.5f`) or known immutable static constant.
                let after = bytes.get(i + 1).copied().unwrap_or(0);
                if after.is_ascii_digit() {
                    i += 1;
                    continue;
                }
                // Check if inside a cast `(global::Foo.Bar)` by looking for a following `)` with no operator.
                let mut end = i + 1;
                while end < bytes.len()
                    && (bytes[end].is_ascii_alphanumeric() || bytes[end] == b'_')
                {
                    end += 1;
                }
                let member = &expr[i + 1..end];
                let before_paren = bytes.get(end) == Some(&b')')
                    || bytes.get(end) == Some(&b'.')
                    || bytes.get(end) == Some(&b'<')
                    || bytes.get(end) == Some(&b'[');
                if before_paren {
                    i = end;
                    continue;
                }
                if matches!(
                    member,
                    "Empty"
                        | "Zero"
                        | "zero"
                        | "one"
                        | "identity"
                        | "white"
                        | "black"
                        | "clear"
                        | "red"
                        | "green"
                        | "blue"
                        | "up"
                        | "down"
                        | "left"
                        | "right"
                        | "forward"
                        | "back"
                        | "MinValue"
                        | "MaxValue"
                        | "NaN"
                        | "PositiveInfinity"
                        | "NegativeInfinity"
                        | "Epsilon"
                        | "PI"
                ) {
                    i = end;
                    continue;
                }
                return true;
            }
            _ => i += 1,
        }
    }
    false
}

/// Normalizes a constructor's pre-`base(...)` field initializer list into
/// canonical `field_order` order when reordering and dead-duplicate elimination
/// are sound. Returns `None` if reordering could change observable side effects
/// or a field name is unknown.
pub(crate) fn normalize_field_inits(
    list: &[(String, String)],
    field_order: &[String],
) -> Option<Vec<(String, String)>> {
    // 1. Eliminate dead earlier writes to the same field when pure/independent.
    let mut dedup: Vec<(String, String)> = Vec::with_capacity(list.len());
    for (name, rhs) in list {
        if let Some(prev_idx) = dedup.iter().position(|(n, _)| n == name) {
            if !is_order_independent_init(&dedup[prev_idx].1) {
                return None;
            }
            dedup.remove(prev_idx);
        }
        dedup.push((name.clone(), rhs.clone()));
    }
    // 2. Map every field to its declaration index.
    let mut indexed: Vec<(usize, String, String)> = Vec::with_capacity(dedup.len());
    for (name, rhs) in dedup {
        let pos = field_order.iter().position(|f| f == &name)?;
        indexed.push((pos, name, rhs));
    }
    // 3. Preserve relative order of all effectful initializers and never move
    // a potentially mutable static read across an effectful initializer.
    let mut last_effect_pos: Option<usize> = None;
    let effect_indices: Vec<(usize, usize)> = indexed
        .iter()
        .enumerate()
        .filter(|(_, (_, _, rhs))| !is_order_independent_init(rhs))
        .map(|(orig_i, (pos, _, _))| (orig_i, *pos))
        .collect();
    for &(_, pos) in &effect_indices {
        if last_effect_pos.is_some_and(|prev| pos < prev) {
            return None;
        }
        last_effect_pos = Some(pos);
    }
    if !effect_indices.is_empty() {
        for (orig_i, (pos, _, rhs)) in indexed.iter().enumerate() {
            if is_order_independent_init(rhs) && may_read_mutable_static(rhs) {
                let crosses = effect_indices.iter().any(|&(ei, epos)| {
                    (orig_i < ei && *pos > epos) || (orig_i > ei && *pos < epos)
                });
                if crosses {
                    return None;
                }
            }
        }
    }
    indexed.sort_by_key(|(pos, _, _)| *pos);
    Some(indexed.into_iter().map(|(_, n, r)| (n, r)).collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn normalizes_reordered_pure_and_collection_inits() {
        let order = vec!["a".into(), "b".into(), "c".into(), "d".into(), "e".into()];
        let inits = vec![
            (
                "d".into(),
                "new global::System.Collections.Generic.List<int>()".into(),
            ),
            ("b".into(), "1.5f".into()),
            ("e".into(), "new int[] { 1, 2, 3 }".into()),
            ("a".into(), "global::UnityEngine.Color.white".into()),
            (
                "c".into(),
                "new global::UnityEngine.Vector3(1.0f, 2.0f, 3.0f)".into(),
            ),
        ];
        let norm = normalize_field_inits(&inits, &order).expect("pure inits normalize");
        let names: Vec<&str> = norm.iter().map(|(n, _)| n.as_str()).collect();
        assert_eq!(names, vec!["a", "b", "c", "d", "e"]);
    }

    #[test]
    fn rejects_reversed_effectful_inits() {
        let order = vec!["a".into(), "b".into()];
        let inits = vec![
            ("b".into(), "MakeB()".into()),
            ("a".into(), "MakeA()".into()),
        ];
        assert!(normalize_field_inits(&inits, &order).is_none());
    }

    #[test]
    fn preserves_relative_order_of_effectful_inits_around_pure_ones() {
        let order = vec!["a".into(), "b".into(), "c".into()];
        let inits = vec![
            ("c".into(), "42".into()),
            ("a".into(), "MakeA()".into()),
            ("b".into(), "MakeB()".into()),
        ];
        let norm = normalize_field_inits(&inits, &order).expect("effect order preserved");
        let names: Vec<&str> = norm.iter().map(|(n, _)| n.as_str()).collect();
        assert_eq!(names, vec!["a", "b", "c"]);
    }

    #[test]
    fn rejects_mutable_static_read_reordered_across_effectful_init() {
        let order = vec!["a".into(), "b".into()];
        let inits = vec![
            ("b".into(), "MyState.Counter".into()),
            ("a".into(), "BumpCounter()".into()),
        ];
        assert!(normalize_field_inits(&inits, &order).is_none());
    }

    #[test]
    fn deduplicates_dead_pure_field_write() {
        let order = vec!["a".into(), "b".into()];
        let inits = vec![
            ("a".into(), "0".into()),
            ("b".into(), "true".into()),
            ("a".into(), "5".into()),
        ];
        let norm = normalize_field_inits(&inits, &order).expect("dedup pure");
        assert_eq!(
            norm,
            vec![("a".into(), "5".into()), ("b".into(), "true".into())]
        );
    }

    #[test]
    fn folds_ref_struct_field_initializers() {
        let mut stmts = vec![
            Stmt::Line("ref global::UnityEngine.Vector3 v1 = ref this._scale;".into()),
            Stmt::Line("v1.x = 1.0f;".into()),
            Stmt::Line("v1.y = 2.0f;".into()),
            Stmt::Line("ref global::UnityEngine.Vector3 v2 = ref this._scale;".into()),
            Stmt::Line("v2.z = 3.0f;".into()),
            Stmt::Line(format!("{MARKER}base();")),
        ];
        let locals = HashMap::default();
        let struct_fields = HashMap::default();
        let names = Names {
            args: &[],
            value_args: &[],
            locals: &locals,
            struct_fields: &struct_fields,
        };
        let lifted = lift(&mut stmts, &names).expect("ref struct field folds");
        assert_eq!(lifted.initializer, "base()");
        assert_eq!(
            lifted.fields,
            vec![(
                "_scale".into(),
                "new global::UnityEngine.Vector3 { x = 1.0f, y = 2.0f, z = 3.0f }".into()
            )]
        );
    }

    #[test]
    fn folds_nested_ref_struct_field_initializers() {
        let mut stmts = vec![
            Stmt::Line("ref global::Outer v1 = ref this._box;".into()),
            Stmt::Line("ref global::Inner v2 = ref v1.Inner;".into()),
            Stmt::Line("v2.Value = 7;".into()),
            Stmt::Line(format!("{MARKER}base();")),
        ];
        let locals = HashMap::default();
        let struct_fields = HashMap::default();
        let names = Names {
            args: &[],
            value_args: &[],
            locals: &locals,
            struct_fields: &struct_fields,
        };
        let lifted = lift(&mut stmts, &names).expect("nested ref folds");
        assert_eq!(
            lifted.fields,
            vec![(
                "_box".into(),
                "new global::Outer { Inner = new global::Inner { Value = 7 } }".into()
            )]
        );
    }

    #[test]
    fn rejects_escaping_field_ref() {
        let mut stmts = vec![
            Stmt::Line("ref global::UnityEngine.Vector3 v1 = ref this._scale;".into()),
            Stmt::Line("v1.x = 1.0f;".into()),
            Stmt::Line("float v2 = v1.x;".into()),
            Stmt::Line("this._other = v2;".into()),
            Stmt::Line(format!("{MARKER}base();")),
        ];
        let locals = HashMap::default();
        let struct_fields = HashMap::default();
        let names = Names {
            args: &[],
            value_args: &[],
            locals: &locals,
            struct_fields: &struct_fields,
        };
        assert!(lift(&mut stmts, &names).is_err());
    }

    #[test]
    fn folds_named_local_array_initializer_with_long_length() {
        let mut stmts = vec![
            Stmt::Line("l0 = new int[2L];".into()),
            Stmt::Line("l1 = 10;".into()),
            Stmt::Line("l0[0] = l1;".into()),
            Stmt::Line("l0[1] = 20;".into()),
            Stmt::Line("this._items = l0;".into()),
            Stmt::Line(format!("{MARKER}base();")),
        ];
        let locals =
            HashMap::from_iter([("l0".into(), "int[]".into()), ("l1".into(), "int".into())]);
        let struct_fields = HashMap::default();
        let names = Names {
            args: &[],
            value_args: &[],
            locals: &locals,
            struct_fields: &struct_fields,
        };
        let lifted = lift(&mut stmts, &names).expect("named local array folds");
        assert_eq!(
            lifted.fields,
            vec![("_items".into(), "new int[] { 10, 20 }".into())]
        );
    }

    #[test]
    fn folds_reassigned_local_into_collection_initializer() {
        let mut stmts = vec![
            Stmt::Line("l0 = new global::System.Collections.Generic.List<int>();".into()),
            Stmt::Line("l1 = 1;".into()),
            Stmt::Line("l0.Add(l1);".into()),
            Stmt::Line("l1 = 2;".into()),
            Stmt::Line("l0.Add(l1);".into()),
            Stmt::Line("l1 = 3;".into()),
            Stmt::Line("l0.Add(l1);".into()),
            Stmt::Line("this._seq = l0;".into()),
            Stmt::Line(format!("{MARKER}base();")),
        ];
        let locals = HashMap::from_iter([
            (
                "l0".into(),
                "global::System.Collections.Generic.List<int>".into(),
            ),
            ("l1".into(), "int".into()),
        ]);
        let struct_fields = HashMap::default();
        let names = Names {
            args: &[],
            value_args: &[],
            locals: &locals,
            struct_fields: &struct_fields,
        };
        let lifted = lift(&mut stmts, &names).expect("reassigned local folds into list");
        assert_eq!(
            lifted.fields,
            vec![(
                "_seq".into(),
                "new global::System.Collections.Generic.List<int>() { 1, 2, 3 }".into()
            )]
        );
    }

    #[test]
    fn folds_read_modify_writeback_struct_field_initializers() {
        let mut stmts = vec![
            Stmt::Line("l0 = this._color;".into()),
            Stmt::Line("l0.b = 0.12f;".into()),
            Stmt::Line("this._color = l0;".into()),
            Stmt::Line("l1 = this._color;".into()),
            Stmt::Line("l1.a = 1.0f;".into()),
            Stmt::Line("this._color = l1;".into()),
            Stmt::Line("l2 = this._color;".into()),
            Stmt::Line("l2.r = 1.0f;".into()),
            Stmt::Line("this._color = l2;".into()),
            Stmt::Line("l3 = this._color;".into()),
            Stmt::Line("l3.g = 0.65f;".into()),
            Stmt::Line("this._color = l3;".into()),
            Stmt::Line(format!("{MARKER}base();")),
        ];
        let locals = HashMap::from_iter([
            ("l0".into(), "global::UnityEngine.Color".into()),
            ("l1".into(), "global::UnityEngine.Color".into()),
            ("l2".into(), "global::UnityEngine.Color".into()),
            ("l3".into(), "global::UnityEngine.Color".into()),
        ]);
        let struct_fields = HashMap::default();
        let names = Names {
            args: &[],
            value_args: &[],
            locals: &locals,
            struct_fields: &struct_fields,
        };
        let lifted = lift(&mut stmts, &names).expect("read-modify-writeback folds");
        assert_eq!(lifted.initializer, "base()");
        assert_eq!(
            lifted.fields,
            vec![(
                "_color".into(),
                "new global::UnityEngine.Color { b = 0.12f, a = 1.0f, r = 1.0f, g = 0.65f }".into()
            )]
        );
    }

    #[test]
    fn rejects_escaping_read_modify_writeback_struct_local() {
        let mut stmts = vec![
            Stmt::Line("l0 = this._color;".into()),
            Stmt::Line("l0.b = 0.12f;".into()),
            Stmt::Line("this._color = l0;".into()),
            Stmt::Line(format!("{MARKER}base();")),
            Stmt::Line("Use(l0);".into()),
        ];
        let locals = HashMap::from_iter([("l0".into(), "global::UnityEngine.Color".into())]);
        let struct_fields = HashMap::default();
        let names = Names {
            args: &[],
            value_args: &[],
            locals: &locals,
            struct_fields: &struct_fields,
        };
        assert!(lift(&mut stmts, &names).is_err());
    }

    #[test]
    fn collapses_full_struct_copy_from_call_local() {
        let mut stmts = vec![
            Stmt::Line("l0 = global::ConsentMapper.Map();".into()),
            Stmt::Line("l1 = this._current;".into()),
            Stmt::Line("l1.A = l0.A;".into()),
            Stmt::Line("this._current = l1;".into()),
            Stmt::Line("l2 = this._current;".into()),
            Stmt::Line("l2.B = l0.B;".into()),
            Stmt::Line("this._current = l2;".into()),
            Stmt::Line(format!("{MARKER}base();")),
        ];
        let locals = HashMap::from_iter([
            ("l0".into(), "global::Snap".into()),
            ("l1".into(), "global::Snap".into()),
            ("l2".into(), "global::Snap".into()),
        ]);
        let struct_fields =
            HashMap::from_iter([("global::Snap".into(), vec!["A".into(), "B".into()])]);
        let names = Names {
            args: &[],
            value_args: &[],
            locals: &locals,
            struct_fields: &struct_fields,
        };
        let lifted = lift(&mut stmts, &names).expect("full struct copy collapses");
        assert_eq!(
            lifted.fields,
            vec![("_current".into(), "global::ConsentMapper.Map()".into())]
        );

        // Partial copy (missing field B) must NOT collapse to `l0`.
        let mut partial = vec![
            Stmt::Line("l0 = global::ConsentMapper.Map();".into()),
            Stmt::Line("l1 = this._current;".into()),
            Stmt::Line("l1.A = l0.A;".into()),
            Stmt::Line("this._current = l1;".into()),
            Stmt::Line(format!("{MARKER}base();")),
        ];
        let lifted_partial = lift(&mut partial, &names).expect("partial copy keeps initializer");
        assert_eq!(
            lifted_partial.fields,
            vec![(
                "_current".into(),
                "new global::Snap { A = (global::ConsentMapper.Map()).A }".into()
            )]
        );
    }

    #[test]
    fn folds_array_element_ref_ctor_and_field_initializers() {
        // Constructor call through element ref (`WavePrice`).
        let mut ctor_stmts = vec![
            Stmt::Line("l0 = new global::WavePrice[2L];".into()),
            Stmt::Line("ref global::WavePrice v1 = ref l0[0];".into()),
            Stmt::Line("v1 = new global::WavePrice(20);".into()),
            Stmt::Line("ref global::WavePrice v2 = ref l0[1];".into()),
            Stmt::Line("v2 = new global::WavePrice(30);".into()),
            Stmt::Line("this._prices = l0;".into()),
            Stmt::Line(format!("{MARKER}base();")),
        ];
        let locals = HashMap::from_iter([("l0".into(), "global::WavePrice[]".into())]);
        let struct_fields = HashMap::default();
        let names = Names {
            args: &[],
            value_args: &[],
            locals: &locals,
            struct_fields: &struct_fields,
        };
        let lifted = lift(&mut ctor_stmts, &names).expect("array elem ctor ref folds");
        assert_eq!(
            lifted.fields,
            vec![(
                "_prices".into(),
                "new global::WavePrice[] { new global::WavePrice(20), new global::WavePrice(30) }"
                    .into()
            )]
        );

        // Field-by-field writes through element ref (`FeedSlot`).
        let mut field_stmts = vec![
            Stmt::Line("l0 = new global::FeedSlot[2L];".into()),
            Stmt::Line("ref global::FeedSlot v1 = ref l0[0];".into()),
            Stmt::Line("v1.Y = 0.0f;".into()),
            Stmt::Line("ref global::FeedSlot v2 = ref l0[0];".into()),
            Stmt::Line("v2.Alpha = 1.0f;".into()),
            Stmt::Line("ref global::FeedSlot v3 = ref l0[1];".into()),
            Stmt::Line("v3.Y = -14.0f;".into()),
            Stmt::Line("this._slots = l0;".into()),
            Stmt::Line(format!("{MARKER}base();")),
        ];
        let slot_locals = HashMap::from_iter([("l0".into(), "global::FeedSlot[]".into())]);
        let slot_names = Names {
            args: &[],
            value_args: &[],
            locals: &slot_locals,
            struct_fields: &struct_fields,
        };
        let lifted_slots = lift(&mut field_stmts, &slot_names).expect("array elem field ref folds");
        assert_eq!(
            lifted_slots.fields,
            vec![(
                "_slots".into(),
                "new global::FeedSlot[] { new global::FeedSlot { Y = 0.0f, Alpha = 1.0f }, new global::FeedSlot { Y = -14.0f } }".into()
            )]
        );

        // Escaping ref to array element must be rejected.
        let mut escaping = vec![
            Stmt::Line("l0 = new global::FeedSlot[1L];".into()),
            Stmt::Line("ref global::FeedSlot v1 = ref l0[0];".into()),
            Stmt::Line("v1.Y = 1.0f;".into()),
            Stmt::Line("float v2 = v1.Y;".into()),
            Stmt::Line("this._slots = l0;".into()),
            Stmt::Line(format!("{MARKER}base(v2);")),
        ];
        assert!(lift(&mut escaping, &slot_names).is_err());
    }

    #[test]
    fn folds_sparse_array_initializer_with_default_holes_and_preserves_order() {
        let mut trailing_holes = vec![
            Stmt::Line("l0 = new global::Rarity[4L];".into()),
            Stmt::Line("l0[0] = global::Rarity.Rare;".into()),
            Stmt::Line("this._rarities = l0;".into()),
            Stmt::Line(format!("{MARKER}base();")),
        ];
        let locals = HashMap::from_iter([("l0".into(), "global::Rarity[]".into())]);
        let struct_fields = HashMap::default();
        let names = Names {
            args: &[],
            value_args: &[],
            locals: &locals,
            struct_fields: &struct_fields,
        };
        let lifted = lift(&mut trailing_holes, &names).expect("trailing default holes fold");
        assert_eq!(
            lifted.fields,
            vec![(
                "_rarities".into(),
                "new global::Rarity[] { global::Rarity.Rare, default, default, default }".into()
            )]
        );

        let mut leading_hole = vec![
            Stmt::Line("l0 = new global::Currency[3L];".into()),
            Stmt::Line("l0[1] = global::Currency.Ticket;".into()),
            Stmt::Line("l0[2] = global::Currency.Gold;".into()),
            Stmt::Line("this._visible = l0;".into()),
            Stmt::Line(format!("{MARKER}base();")),
        ];
        let lifted_lead = lift(&mut leading_hole, &names).expect("leading default hole folds");
        assert_eq!(
            lifted_lead.fields,
            vec![(
                "_visible".into(),
                "new global::Currency[] { default, global::Currency.Ticket, global::Currency.Gold }".into()
            )]
        );

        // Out-of-order side-effecting element writes must be rejected.
        let mut reversed_effects = vec![
            Stmt::Line("l0 = new int[2L];".into()),
            Stmt::Line("l0[1] = MakeA();".into()),
            Stmt::Line("l0[0] = MakeB();".into()),
            Stmt::Line("this._arr = l0;".into()),
            Stmt::Line(format!("{MARKER}base();")),
        ];
        assert!(lift(&mut reversed_effects, &names).is_err());
    }

    #[test]
    fn defers_pure_and_byval_param_locals_read_after_base_ctor() {
        let mut stmts = vec![
            Stmt::Line("l0 = default(global::System.Guid);".into()),
            Stmt::Line("l1 = null;".into()),
            Stmt::Line("l2 = index;".into()),
            Stmt::Line("this._items = new int[2L];".into()),
            Stmt::Line(format!("{MARKER}base();")),
            Stmt::Line("Use(l0, l1, l2);".into()),
        ];
        let args = vec!["index".to_string()];
        let value_args = vec!["index".to_string()];
        let locals = HashMap::from_iter([
            ("l0".into(), "global::System.Guid".into()),
            ("l1".into(), "object".into()),
            ("l2".into(), "int".into()),
        ]);
        let struct_fields = HashMap::default();
        let names = Names {
            args: &args,
            value_args: &value_args,
            locals: &locals,
            struct_fields: &struct_fields,
        };
        let lifted = lift(&mut stmts, &names).expect("pure and by-value param locals defer");
        assert_eq!(
            lifted.deferred,
            vec![
                "l0 = default(global::System.Guid);",
                "l1 = null;",
                "l2 = index;",
            ]
        );

        // A ref/out parameter (absent from value_args) must NOT be deferred.
        let ref_names = Names {
            args: &args,
            value_args: &[],
            locals: &locals,
            struct_fields: &struct_fields,
        };
        let mut ref_stmts = vec![
            Stmt::Line("l2 = index;".into()),
            Stmt::Line(format!("{MARKER}base();")),
            Stmt::Line("Use(l2);".into()),
        ];
        assert!(lift(&mut ref_stmts, &ref_names).is_err());

        // A side-effecting call or static read must NOT be deferred.
        let mut call_stmts = vec![
            Stmt::Line("l1 = MakeObj();".into()),
            Stmt::Line(format!("{MARKER}base();")),
            Stmt::Line("Use(l1);".into()),
        ];
        assert!(lift(&mut call_stmts, &names).is_err());

        let mut static_stmts = vec![
            Stmt::Line("l2 = global::State.Counter;".into()),
            Stmt::Line(format!("{MARKER}base();")),
            Stmt::Line("Use(l2);".into()),
        ];
        assert!(lift(&mut static_stmts, &names).is_err());
    }

    #[test]
    fn collapses_split_unity_struct_constant_initializers() {
        let mut locals = HashMap::default();
        locals.insert("l0".into(), "global::UnityEngine.Vector3".into());
        locals.insert("l1".into(), "global::UnityEngine.Vector3".into());
        locals.insert("l2".into(), "global::UnityEngine.Vector3".into());
        locals.insert(
            "l3".into(),
            "global::System.Collections.Generic.List<int>".into(),
        );
        let struct_fields = HashMap::default();
        let names = Names {
            args: &[],
            value_args: &[],
            locals: &locals,
            struct_fields: &struct_fields,
        };
        let mut stmts = vec![
            Stmt::Line("l0 = global::UnityEngine.Vector3.left;".into()),
            Stmt::Line("ref global::UnityEngine.Vector3 v1 = ref this.dir;".into()),
            Stmt::Line("v1.x = l0.x;".into()),
            Stmt::Line("l1 = global::UnityEngine.Vector3.left;".into()),
            Stmt::Line("ref global::UnityEngine.Vector3 v2 = ref this.dir;".into()),
            Stmt::Line("v2.y = l1.y;".into()),
            Stmt::Line("l2 = global::UnityEngine.Vector3.left;".into()),
            Stmt::Line("ref global::UnityEngine.Vector3 v3 = ref this.dir;".into()),
            Stmt::Line("v3.z = l2.z;".into()),
            Stmt::Line("l3 = new global::System.Collections.Generic.List<int>();".into()),
            Stmt::Line("this.items = l3;".into()),
            Stmt::Line(format!("{MARKER}base();")),
        ];
        let lifted = lift(&mut stmts, &names).expect("lifts split Vector3.left and new List");
        assert_eq!(
            lifted.fields,
            vec![
                ("dir".into(), "global::UnityEngine.Vector3.left".into()),
                (
                    "items".into(),
                    "new global::System.Collections.Generic.List<int>()".into()
                ),
            ]
        );

        // Reordered fields of Vector4.zero collapse too; mismatched constants do not.
        assert_eq!(
            collapse_struct_constant_inits(
                "new global::UnityEngine.Vector4 { z = ((global::UnityEngine.Vector4.zero).z), w = ((global::UnityEngine.Vector4.zero).w), x = ((global::UnityEngine.Vector4.zero).x), y = ((global::UnityEngine.Vector4.zero).y) }",
                &names
            ),
            "global::UnityEngine.Vector4.zero"
        );
        let mixed = "new global::UnityEngine.Vector2 { x = global::UnityEngine.Vector2.left.x, y = global::UnityEngine.Vector2.right.y }";
        assert_eq!(collapse_struct_constant_inits(mixed, &names), mixed);
    }
}
