//! Captured variables.
//!
//! C# compilers keep the variables lambdas capture as fields of a closure
//! class (`<>c__DisplayClass0_0`): the method makes an instance where the
//! variables' scope starts and reads and writes them as its fields, and so
//! do the lambdas, through their receiver. Once the lambdas are written as
//! lambda expressions over that instance, this pass turns it back into the
//! variables: each field becomes a local declared where the instance was
//! made, so a closure made per loop iteration still gives each iteration
//! its own variables.
//!
//! Fields that only link to `this` (`<>4__this`) or to an enclosing closure
//! (`<>8__locals1`) are set once, right after the instance is made, and
//! read as what they were set to; a field a parameter is copied into reads
//! as the parameter.

use fathom_cil::det::HashSet;
use std::collections::BTreeMap;

/// The fields of closure classes, with their C# types, by class.
pub type Fields = BTreeMap<String, BTreeMap<String, String>>;

/// Whether a written type is a compiler's closure class.
pub fn is_closure_class(ty: &str) -> bool {
    // The last name of `global::A<T>.B<U>`, outside type arguments.
    let mut depth = 0;
    let mut plain = String::with_capacity(ty.len());
    for c in ty.chars() {
        match c {
            '<' => depth += 1,
            '>' => depth -= 1,
            _ if depth == 0 => plain.push(c),
            _ => {}
        }
    }
    let name = plain.rsplit('.').next().unwrap_or(&plain);
    name.contains("c__DisplayClass") || name.contains("c__AnonStorey")
}

pub fn record(fields: &mut Fields, owner: &str, field: &str, ty: &str) {
    fields
        .entry(owner.to_string())
        .or_default()
        .entry(field.to_string())
        .or_insert_with(|| ty.to_string());
}

pub fn merge(into: &mut Fields, from: Fields) {
    for (owner, fields) in from {
        let entry = into.entry(owner).or_default();
        for (field, ty) in fields {
            entry.entry(field).or_insert(ty);
        }
    }
}

/// Whether a field name was made by the compiler (written with the `__`
/// prefix invalid names get).
fn is_generated_field(name: &str) -> bool {
    name.starts_with("__")
}

fn is_word(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'@'
}

/// Byte ranges of `variable.field` in `text`, outside literals, as
/// (start, end, field), and whether `variable` is also mentioned otherwise.
fn accesses(text: &str, variable: &str) -> (Vec<(usize, usize, String)>, bool) {
    let mut found = Vec::new();
    let mut bare = false;
    crate::lambda::identifiers(text, |at, word| {
        if word != variable {
            return;
        }
        let rest = text[at + word.len()..].strip_prefix('.').unwrap_or("");
        let length = rest.bytes().take_while(|&b| is_word(b)).count();
        if length == 0 {
            bare = true;
            return;
        }
        let end = at + word.len() + 1 + length;
        found.push((at, end, rest[..length].to_string()));
    });
    (found, bare)
}

/// Whether the text before a variable takes its address: `&` as a prefix
/// operator, not a binary one.
fn takes_address(before: &str) -> bool {
    let Some(rest) = before.trim_end().strip_suffix('&') else {
        return false;
    };
    let rest = rest.trim_end();
    !rest.ends_with('&')
        && !rest
            .chars()
            .last()
            .is_some_and(|c| c.is_alphanumeric() || c == '_' || c == ')' || c == ']')
}

/// Whether the variable spanning `start..end` of `text` is written there.
fn is_written(text: &str, start: usize, end: usize) -> bool {
    let after = text[end..].trim_start();
    let before = text[..start].trim_end();
    let assigns = after.starts_with('=') && !after.starts_with("==");
    let compound = [
        "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>=", ">>>=", "??=", "++", "--",
    ]
    .iter()
    .any(|op| after.starts_with(op));
    let by_reference =
        before.ends_with("ref") || before.ends_with("out") || takes_address(&text[..start]);
    let prefix = before.ends_with("++") || before.ends_with("--");
    assigns || compound || by_reference || prefix
}

/// `text` with each `variable.field` that `pick` maps replaced.
fn replace_accesses(text: &str, variable: &str, pick: impl Fn(&str) -> Option<String>) -> String {
    let (found, _) = accesses(text, variable);
    let mut out = String::with_capacity(text.len());
    let mut last = 0;
    for (start, end, field) in found {
        if let Some(replacement) = pick(&field) {
            out.push_str(&text[last..start]);
            out.push_str(&replacement);
            last = end;
        }
    }
    out.push_str(&text[last..]);
    out
}

/// Whether `text` is `this`, a name, or a path of names.
fn is_path(text: &str) -> bool {
    !text.is_empty()
        && text
            .split('.')
            .all(|part| !part.is_empty() && part.bytes().all(is_word))
}

/// The non-member identifiers of `text`.
pub fn names(text: &str) -> HashSet<String> {
    let mut all = HashSet::default();
    crate::lambda::identifiers(text, |_, word| {
        all.insert(word.to_string());
    });
    all
}

/// `text` (a method or lambda body) with the closures it makes turned into
/// the variables they hold. `params` are the body's parameter names,
/// `reserved` names of enclosing scopes the new variables must not take.
pub fn inline(
    text: &str,
    fields: &Fields,
    params: &[String],
    reserved: &HashSet<String>,
    in_struct: bool,
) -> String {
    if fields.is_empty() {
        return text.to_string();
    }
    let mut text = text.to_string();
    // Inner closures first: their links name the outer ones.
    let mut candidates = Vec::new();
    for line in text.lines() {
        let trimmed = line.trim();
        for owner in fields.keys() {
            if let Some(rest) = trimmed.strip_prefix(owner.as_str())
                && let Some(rest) = rest.strip_prefix(' ')
                && let Some(name) = rest
                    .strip_suffix(&format!(" = new {owner}();"))
                    .or_else(|| rest.strip_suffix(" = default;"))
                && !name.is_empty()
                && name.bytes().all(is_word)
            {
                candidates.push((name.to_string(), owner.clone()));
            }
        }
    }
    candidates.reverse();
    for (variable, owner) in candidates {
        if let Some(rewritten) = inline_one(
            &text,
            &variable,
            &owner,
            &fields[&owner],
            params,
            reserved,
            in_struct,
        ) {
            text = rewritten;
        }
    }
    text
}

fn inline_one(
    text: &str,
    variable: &str,
    owner: &str,
    fields: &BTreeMap<String, String>,
    params: &[String],
    reserved: &HashSet<String>,
    in_struct: bool,
) -> Option<String> {
    // A closure class is made with `new`; a struct one, for local
    // functions, starts as `default`.
    let declaration = format!("{owner} {variable} = new {owner}();");
    let struct_declaration = format!("{owner} {variable} = default;");
    let lines: Vec<&str> = text.lines().collect();
    let mut at = None;
    for (index, line) in lines.iter().enumerate() {
        if line.trim() == declaration || line.trim() == struct_declaration {
            if at.is_some() {
                return None;
            }
            at = Some(index);
        }
    }
    let at = at?;
    let indent = &lines[at][..lines[at].len() - lines[at].trim_start().len()];
    // The fields set right after the instance is made, from links and
    // parameters, read as those.
    let mut substitutes: BTreeMap<String, String> = BTreeMap::new();
    let mut dropped = HashSet::default();
    let all_names = names(text);
    let counts = |name: &str| {
        let mut n = 0;
        crate::lambda::identifiers(text, |_, word| {
            if word == name {
                n += 1;
            }
        });
        n
    };
    for (index, line) in lines.iter().enumerate().skip(at + 1) {
        let trimmed = line.trim();
        let Some(rest) = trimmed
            .strip_prefix(variable)
            .and_then(|r| r.strip_prefix('.'))
        else {
            break;
        };
        let Some((field, value)) = rest.split_once(" = ") else {
            break;
        };
        let Some(value) = value.strip_suffix(';') else {
            break;
        };
        if !field.bytes().all(is_word) || substitutes.contains_key(field) {
            break;
        }
        // Only the copy may mention a parameter: a nested lambda's
        // parameter of the same name would hide it where it is read.
        let parameter = |name: &str| params.iter().any(|p| p == name) && counts(name) == 1;
        let root = value.split('.').next().unwrap_or(value);
        let link = is_generated_field(field)
            && is_path(value)
            && ((!in_struct && root == "this")
                || crate::lambda::is_generated(root)
                || parameter(root));
        let parameter = parameter(value);
        if !link && !parameter {
            break;
        }
        // A link is never set again; a parameter's copy may be, as the
        // parameter it stands for.
        let writes = accesses(text, variable)
            .0
            .iter()
            .filter(|(start, end, f)| f == field && is_written(text, *start, *end))
            .count();
        if link && writes != 1 {
            break;
        }
        substitutes.insert(field.to_string(), value.to_string());
        dropped.insert(index);
    }
    let kept: Vec<&str> = lines
        .iter()
        .enumerate()
        .filter(|(index, _)| !dropped.contains(index) && *index != at)
        .map(|(_, line)| *line)
        .collect();
    let body = kept.join("\n");
    // Every other mention must be a field access, and none may take a
    // pointer to it: a local cannot be fixed.
    let (accessed, bare) = accesses(&body, variable);
    if bare
        || accessed
            .iter()
            .any(|(start, _, _)| takes_address(&body[..*start]))
    {
        return None;
    }
    let mut used: Vec<String> = Vec::new();
    for (_, _, field) in &accessed {
        if !fields.contains_key(field) && !substitutes.contains_key(field) {
            return None;
        }
        if !substitutes.contains_key(field) && !used.contains(field) {
            if is_generated_field(field) {
                return None;
            }
            used.push(field.clone());
        }
    }
    // Names for the variables, unlike any other in the text.
    let mut taken: HashSet<String> = all_names;
    taken.extend(params.iter().cloned());
    taken.extend(reserved.iter().cloned());
    let mut chosen = BTreeMap::new();
    for field in &used {
        let base = field.trim_start_matches('@');
        let mut name = field.clone();
        let mut n = 1;
        while taken.contains(&name) || taken.contains(name.trim_start_matches('@')) {
            n += 1;
            name = format!("{base}_{n}");
        }
        taken.insert(name.clone());
        chosen.insert(field.clone(), name);
    }
    let rewritten = replace_accesses(&body, variable, |field| {
        substitutes
            .get(field)
            .cloned()
            .or_else(|| chosen.get(field).cloned())
    });
    // The declarations go where the instance was made.
    let declarations: Vec<String> = used
        .iter()
        .map(|field| format!("{indent}{} {} = default;", fields[field], chosen[field]))
        .collect();
    let mut out: Vec<String> = rewritten.lines().map(str::to_string).collect();
    out.splice(at..at, declarations);
    Some(out.join("\n"))
}

/// `T x = default;` followed (past other such declarations) by `x = E;`
/// at the same indentation, with `E` not reading `x`, as `T x = E;`.
pub fn merge_declarations(text: &str) -> String {
    let mut lines: Vec<Option<String>> = text.lines().map(|l| Some(l.to_string())).collect();
    for i in 0..lines.len() {
        let Some(line) = lines[i].clone() else {
            continue;
        };
        let indent = &line[..line.len() - line.trim_start().len()];
        let Some((ty, name)) = line
            .trim()
            .strip_suffix(" = default;")
            .and_then(|d| d.rsplit_once(' '))
        else {
            continue;
        };
        if ty.starts_with("ref ") || !name.bytes().all(is_word) {
            continue;
        }
        let mut j = i + 1;
        while j < lines.len()
            && lines[j].as_ref().is_some_and(|l| {
                // Another declaration without a value, at the same level.
                l.starts_with(indent)
                    && !l[indent.len()..].starts_with(char::is_whitespace)
                    && l.trim()
                        .strip_suffix(" = default;")
                        .is_some_and(|d| d.contains(' ') && !d.contains('='))
            })
        {
            j += 1;
        }
        let Some(Some(next)) = lines.get(j) else {
            continue;
        };
        let prefix = format!("{indent}{name} = ");
        if next.starts_with(&prefix) && crate::ctor::occurrences(next, name).len() == 1 {
            lines[j] = Some(format!("{indent}{ty} {}", &next[indent.len()..]));
            lines[i] = None;
        }
    }
    lines.into_iter().flatten().collect::<Vec<_>>().join("\n")
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fields(owner: &str, list: &[(&str, &str)]) -> Fields {
        let mut all = Fields::new();
        for (field, ty) in list {
            record(&mut all, owner, field, ty);
        }
        all
    }

    #[test]
    fn closure_classes_by_name() {
        assert!(is_closure_class("global::A<T>.____c__DisplayClass1_0"));
        assert!(is_closure_class("global::A.____c__DisplayClass1_0<T>"));
        assert!(!is_closure_class(
            "global::A<global::B.____c__DisplayClass1_0>"
        ));
    }

    #[test]
    fn closure_becomes_variables() {
        let text = "    C l0 = new C();\n    l0.x = 1;\n    f = () => l0.x + 1;\n    l0.x = 2;";
        let all = fields("C", &[("x", "int")]);
        assert_eq!(
            inline(text, &all, &[], &HashSet::default(), false),
            "    int x = default;\n    x = 1;\n    f = () => x + 1;\n    x = 2;"
        );
    }

    #[test]
    fn links_and_parameters_read_as_what_they_hold() {
        let text = "    C v0 = new C();\n    v0.____4__this = this;\n    v0.scale = scale;\n    return () => v0.____4__this.count * v0.scale;";
        let all = fields("C", &[("____4__this", "P"), ("scale", "int")]);
        assert_eq!(
            inline(
                text,
                &all,
                &["scale".to_string()],
                &HashSet::default(),
                false
            ),
            "    return () => this.count * scale;"
        );
    }

    #[test]
    fn struct_closures_do_not_substitute_this() {
        let text = "    C v0 = new C();\n    v0.____4__this = this.____4__this;\n    return () => v0.____4__this.Run();";
        let all = fields("C", &[("____4__this", "P")]);
        assert_eq!(inline(text, &all, &[], &HashSet::default(), true), text);
    }

    #[test]
    fn other_uses_keep_the_closure() {
        let text = "    C l0 = new C();\n    l0.x = 1;\n    M(l0);";
        let all = fields("C", &[("x", "int")]);
        assert_eq!(inline(text, &all, &[], &HashSet::default(), false), text);
    }

    #[test]
    fn declarations_take_their_first_value() {
        let text =
            "    int a = default;\n    int b = default;\n    a = 1;\n    b = a;\n    a = a + 1;";
        assert_eq!(
            merge_declarations(text),
            "    int b = default;\n    int a = 1;\n    b = a;\n    a = a + 1;"
        );
        let text = "    int a = default;\n    a = a + 1;";
        assert_eq!(merge_declarations(text), text);
    }

    #[test]
    fn names_do_not_clash() {
        let text = "    int x = 3;\n    C l0 = new C();\n    l0.x = x;\n    f = () => l0.x;";
        let all = fields("C", &[("x", "int")]);
        assert_eq!(
            inline(text, &all, &[], &HashSet::default(), false),
            "    int x = 3;\n    int x_2 = default;\n    x_2 = x;\n    f = () => x_2;"
        );
    }
}
