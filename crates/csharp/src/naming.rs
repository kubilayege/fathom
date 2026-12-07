//! Variable names.
//!
//! The body writer names variables after where they live in the IL (`l3`
//! for local 3, `v12` for a temporary, `s4e_0` for a stack slot). This pass
//! gives each a name from what it holds, as ILSpy does without debug
//! information: what it is first set to (`GetEnumerator()` gives
//! `enumerator`, `x.Count` gives `count`), else its type (`text` for a
//! string, `num` for a number, `list` for a `List<T>`), with loop counters
//! `i`, `j`, `k` and caught exceptions `ex`. Names are unique in the whole
//! method, lambdas included, so no scope can hide another.

use fathom_cil::det::{HashMap, HashSet};

const KEYWORDS: &[&str] = &[
    "abstract",
    "as",
    "base",
    "bool",
    "break",
    "byte",
    "case",
    "catch",
    "char",
    "checked",
    "class",
    "const",
    "continue",
    "decimal",
    "default",
    "delegate",
    "do",
    "double",
    "else",
    "enum",
    "event",
    "explicit",
    "extern",
    "false",
    "finally",
    "fixed",
    "float",
    "for",
    "foreach",
    "goto",
    "if",
    "implicit",
    "in",
    "int",
    "interface",
    "internal",
    "is",
    "lock",
    "long",
    "namespace",
    "new",
    "null",
    "object",
    "operator",
    "out",
    "override",
    "params",
    "private",
    "protected",
    "public",
    "readonly",
    "ref",
    "return",
    "sbyte",
    "sealed",
    "short",
    "sizeof",
    "stackalloc",
    "static",
    "string",
    "struct",
    "switch",
    "this",
    "throw",
    "true",
    "try",
    "typeof",
    "uint",
    "ulong",
    "unchecked",
    "unsafe",
    "ushort",
    "using",
    "virtual",
    "void",
    "volatile",
    "while",
    "var",
    "await",
    "yield",
    "async",
    "dynamic",
    "nameof",
    "global",
    "when",
    "where",
    "record",
    "init",
    "with",
    "and",
    "or",
    "not",
    "args",
];

/// Whether the body writer made up `name` for a variable (not a label or a
/// helper).
fn is_variable(name: &str) -> bool {
    let name = name
        .split_once('_')
        .filter(|(prefix, _)| {
            prefix.len() > 1
                && prefix.starts_with('f')
                && prefix[1..].bytes().all(|b| b.is_ascii_digit())
        })
        .map_or(name, |(_, rest)| rest);
    if name.starts_with("L_") || name.starts_with("__") {
        return false;
    }
    crate::lambda::is_generated(name)
}

/// `chars` lower-cased at the start: `Count` as `count`, `IOStream` as
/// `ioStream`.
fn camel(name: &str) -> String {
    let chars: Vec<char> = name.chars().collect();
    let mut out = String::with_capacity(name.len());
    let mut upper_run = true;
    for (i, &c) in chars.iter().enumerate() {
        if upper_run && c.is_uppercase() {
            // Keep the last capital of a run before a lower-case letter.
            let next_lower = chars.get(i + 1).is_some_and(|n| n.is_lowercase());
            if i > 0 && next_lower {
                upper_run = false;
                out.push(c);
            } else {
                out.extend(c.to_lowercase());
            }
        } else {
            upper_run = false;
            out.push(c);
        }
    }
    out
}

/// The name a type suggests: `num`, `text`, `list`, `fooBar` for `FooBar`.
fn from_type(ty: &str) -> String {
    let ty = ty.trim();
    if ty.ends_with("[]") {
        return "array".into();
    }
    if ty.ends_with('*') {
        return "ptr".into();
    }
    if ty.starts_with("delegate*") {
        return "function".into();
    }
    if let Some(inner) = ty
        .strip_prefix("global::System.Nullable<")
        .and_then(|t| t.strip_suffix('>'))
    {
        return from_type(inner);
    }
    match ty {
        "int" | "long" | "short" | "uint" | "ulong" | "ushort" | "byte" | "sbyte" | "nint"
        | "nuint" | "double" | "float" | "decimal" => return "num".into(),
        "bool" => return "flag".into(),
        "string" => return "text".into(),
        "char" => return "c".into(),
        "object" => return "obj".into(),
        _ => {}
    }
    // The type's own name, without namespace and type arguments.
    let plain: String = {
        let mut depth = 0;
        ty.chars()
            .filter(|&c| {
                match c {
                    '<' => depth += 1,
                    '>' => depth -= 1,
                    _ => return depth == 0,
                }
                false
            })
            .collect()
    };
    let last = plain.rsplit(['.', ':']).next().unwrap_or(&plain);
    let last = last.trim_start_matches('_');
    if last.is_empty() || !last.chars().next().is_some_and(char::is_alphabetic) {
        return "obj".into();
    }
    // `IEnumerable` as `enumerable`.
    let mut chars = last.chars();
    let name = match (chars.next(), chars.next()) {
        (Some('I'), Some(second)) if second.is_uppercase() => &last[1..],
        _ => last,
    };
    if name.len() == 1 {
        return camel(name);
    }
    match name {
        "List" => "list".into(),
        "Dictionary" => "dictionary".into(),
        _ => camel(name),
    }
}

/// The name a value suggests, if it says anything: what a call or a member
/// read is called.
fn from_value(value: &str) -> Option<String> {
    let value = crate::structure::strip_parens(value.trim());
    if value.starts_with("new ") {
        return None;
    }
    // `(T)(x)`: the cast's operand.
    if value.starts_with('(')
        && let Some(close) = value.find(')')
        && !value[1..close].contains('(')
    {
        return from_value(&value[close + 1..]);
    }
    let call = value.ends_with(')');
    let head = if call {
        // The callee before the last argument list.
        let mut depth = 0;
        let mut open = None;
        for (i, c) in value.char_indices().rev() {
            match c {
                ')' => depth += 1,
                '(' => {
                    depth -= 1;
                    if depth == 0 {
                        open = Some(i);
                        break;
                    }
                }
                _ => {}
            }
        }
        &value[..open?]
    } else {
        value
    };
    // A member read off any receiver (`F<T>(x).Data`) names what it reads;
    // a callee's type arguments are not its name.
    let last = head.rsplit('.').next().unwrap_or(head);
    // Off a receiver that is one primary expression: no operator outside
    // brackets, spaces only after the commas of type arguments.
    let mut depth = 0i32;
    let mut previous = ' ';
    let primary = head.chars().all(|c| {
        match c {
            '(' | '[' => depth += 1,
            ')' | ']' => depth -= 1,
            _ => {}
        }
        let ok = depth > 0
            || (c == ' ' && previous == ',')
            || !(c.is_whitespace() || "+-*/%&|^!?=".contains(c));
        previous = c;
        ok
    });
    let read_off = !call && primary && head.len() > last.len();
    let head = if read_off
        && !last.is_empty()
        && last
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'@')
    {
        last
    } else {
        head.split('<').next().unwrap_or(head)
    };
    if head.contains(|c: char| !(c.is_alphanumeric() || matches!(c, '.' | '_' | ':' | '@'))) {
        return None;
    }
    let member = head.rsplit(['.', ':']).next()?.trim_start_matches('@');
    if member.is_empty() {
        return None;
    }
    // A field or property read names what it holds whatever its case, its
    // `m_` or `_` prefix left out (`_card` and `m_Card` as `card`), as
    // ILSpy names it. Only a call must be a `GetFoo()`.
    let member = if call {
        if member.starts_with('_') || !member.chars().next()?.is_uppercase() {
            return None;
        }
        member
    } else {
        let bare = member
            .strip_prefix("m_")
            .or_else(|| member.strip_prefix('_'))
            .unwrap_or(member);
        if !bare.chars().next()?.is_alphabetic() {
            return None;
        }
        // A plain variable copied says nothing the type would not.
        if head == member && !read_off {
            return None;
        }
        bare
    };
    let name = match member {
        "GetEnumerator" => "enumerator",
        "ToString" => "text",
        "ToArray" => "array",
        "ToList" => "list",
        "GetType" => "type",
        "Invoke" | "GetValueOrDefault" | "GetResult" | "Clone" | "Concat" | "Format" => {
            return None;
        }
        _ => member,
    };
    // A call names its result only as `GetFoo()` (ILSpy's rule); other
    // calls say what they do, not what they give, and the type speaks.
    let name = if call
        && !matches!(
            member,
            "GetEnumerator" | "ToString" | "ToArray" | "ToList" | "GetType"
        ) {
        name.strip_prefix("Get")
            .filter(|rest| rest.chars().next().is_some_and(char::is_uppercase))?
    } else {
        name
    };
    Some(camel(name))
}

/// The type written before `at` (where a declared name starts): back over
/// one type, brackets included.
fn type_before(text: &str, at: usize) -> Option<&str> {
    let before = text[..at].strip_suffix(' ')?;
    let bytes = before.as_bytes();
    let mut depth = 0i32;
    let mut i = bytes.len();
    while i > 0 {
        let b = bytes[i - 1];
        match b {
            b'>' | b']' => depth += 1,
            b'<' | b'[' => depth -= 1,
            b' ' | b'(' | b'{' | b';' | b',' | b'\n' if depth == 0 => break,
            _ => {}
        }
        i -= 1;
    }
    let ty = &before[i..];
    (!ty.is_empty() && !matches!(ty, "return" | "else" | "new" | "in" | "is" | "out" | "ref"))
        .then_some(ty)
}

/// `text` (a method's body) with its made-up variable names replaced.
/// `reserved` are names of the enclosing scope (parameters) it must not
/// take.
pub fn name_variables(texts: &[&str], reserved: &HashSet<String>) -> Vec<String> {
    let joined = texts.join("\n");
    let mut taken: HashSet<String> = reserved.clone();
    let mut variables: Vec<(usize, String)> = Vec::new();
    crate::lambda::identifiers(&joined, |at, word| {
        if is_variable(word) && !reserved.contains(word) {
            if !variables.iter().any(|(_, w)| w == word) {
                variables.push((at, word.to_string()));
            }
        } else {
            taken.insert(word.to_string());
        }
    });
    if variables.is_empty() {
        return texts.iter().map(|t| t.to_string()).collect();
    }
    let mut counters = 0usize;
    let mut names: HashMap<String, String> = HashMap::default();
    let mut used: HashMap<String, usize> = HashMap::default();
    for (_, variable) in &variables {
        // Its declaration: the first mention right after a type.
        let mut base = None;
        let mut declared_ty = None;
        for at in crate::ctor::occurrences(&joined, variable) {
            let Some(ty) = type_before(&joined, at) else {
                continue;
            };
            let before = joined[..at - ty.len() - 1].trim_end();
            let after = joined[at + variable.len()..].trim_start();
            declared_ty = Some(ty.to_string());
            if before.ends_with("catch (") {
                base = Some("ex".to_string());
            } else if before.ends_with("foreach (") && ty == "var" {
                base = Some("item".to_string());
            } else if before.ends_with("for (") && matches!(ty, "int" | "long" | "uint" | "nint") {
                let letters = ["i", "j", "k", "l", "m", "n"];
                base = Some(
                    letters
                        .get(counters)
                        .copied()
                        .unwrap_or("index")
                        .to_string(),
                );
                counters += 1;
            } else if let Some(value) = after.strip_prefix("= ") {
                let end = value
                    .find(";\n")
                    .or_else(|| value.find(';'))
                    .unwrap_or(value.len());
                base = from_value(&value[..end]);
            }
            break;
        }
        let base = base
            .or_else(|| declared_ty.as_deref().map(from_type))
            .unwrap_or_else(|| "obj".to_string());
        // Only letters, digits and underscores, not starting with a digit.
        let base: String = base
            .chars()
            .filter(|c| c.is_alphanumeric() || *c == '_')
            .collect();
        let base = if base.is_empty() || base.starts_with(|c: char| c.is_ascii_digit()) {
            "obj".to_string()
        } else {
            base
        };
        let base = if KEYWORDS.contains(&base.as_str()) || base.is_empty() {
            format!("{base}Value")
        } else {
            base
        };
        // `num`, `num2`, `num3`; `vector3`, `vector3_2` for a name ending
        // in a digit, which a counter would run into (`vector32`).
        let numbered = |n: usize| {
            if base.ends_with(|c: char| c.is_ascii_digit()) {
                format!("{base}_{n}")
            } else {
                format!("{base}{n}")
            }
        };
        let mut n = *used.get(&base).unwrap_or(&1);
        let mut name = if n == 1 { base.clone() } else { numbered(n) };
        while taken.contains(&name) {
            n += 1;
            name = numbered(n);
        }
        used.insert(base, n + 1);
        taken.insert(name.clone());
        names.insert(variable.clone(), name);
    }
    texts
        .iter()
        .map(|text| {
            let mut out = String::with_capacity(text.len());
            let mut last = 0;
            crate::lambda::identifiers(text, |at, word| {
                if let Some(name) = names.get(word) {
                    out.push_str(&text[last..at]);
                    out.push_str(name);
                    last = at + word.len();
                }
            });
            out.push_str(&text[last..]);
            out
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn names_from_values_and_types() {
        let text = "int l0 = 0;\nglobal::System.Collections.Generic.List<int> l1 = new global::System.Collections.Generic.List<int>();\nfor (int l2 = 0; l2 < 3; l2++)\n{\n    l1.Add(l2 + l0);\n}\nstring l3 = l1.Count.ToString();\nint v4 = x.GetLength(0);\ntry { } catch (global::System.Exception e1) { throw e1; }";
        let out = name_variables(&[text], &HashSet::from_iter(["x".to_string()]));
        assert_eq!(
            out[0],
            "int num = 0;\nglobal::System.Collections.Generic.List<int> list = new global::System.Collections.Generic.List<int>();\nfor (int i = 0; i < 3; i++)\n{\n    list.Add(i + num);\n}\nstring text = list.Count.ToString();\nint length = x.GetLength(0);\ntry { } catch (global::System.Exception ex) { throw ex; }"
        );
    }

    #[test]
    fn names_from_reads_off_calls() {
        // A member read off a generic call's result; a sum ending in a read
        // names by its type.
        let text = "global::G.SaveData l0 = global::E.Resolve<global::G.ISave>(c).Data;\ndouble l1 = (a.Area) + b.Area;";
        let out = name_variables(&[text], &HashSet::default());
        assert_eq!(
            out[0],
            "global::G.SaveData data = global::E.Resolve<global::G.ISave>(c).Data;\ndouble num = (a.Area) + b.Area;"
        );
    }

    #[test]
    fn names_from_fields_and_digits() {
        let text = "float l0 = this._fadeDuration;\nglobal::UnityEngine.Vector2 l1 = rt.sizeDelta;\nfloat l2 = this.m_FillAmount;\nfloat l3 = l1.x;\nglobal::UnityEngine.Vector3 l4 = default;\nglobal::UnityEngine.Vector3 l5 = default;\nint l6 = l0;";
        let out = name_variables(&[text], &HashSet::default());
        assert_eq!(
            out[0],
            "float fadeDuration = this._fadeDuration;\nglobal::UnityEngine.Vector2 sizeDelta = rt.sizeDelta;\nfloat fillAmount = this.m_FillAmount;\nfloat x = sizeDelta.x;\nglobal::UnityEngine.Vector3 vector3 = default;\nglobal::UnityEngine.Vector3 vector3_2 = default;\nint num = fadeDuration;"
        );
    }

    #[test]
    fn names_are_unique() {
        let text = "int l0 = 1;\nint l1 = 2;\nint num = 3;";
        let out = name_variables(&[text], &HashSet::default());
        assert_eq!(out[0], "int num2 = 1;\nint num3 = 2;\nint num = 3;");
    }

    #[test]
    fn reserved_parameter_looking_like_generated_variable_is_not_renamed() {
        let text = "return s1_0.CompareTo(s2_1);";
        let reserved = HashSet::from_iter(["s1_0".to_string(), "s2_1".to_string()]);
        let out = name_variables(&[text], &reserved);
        assert_eq!(out[0], "return s1_0.CompareTo(s2_1);");
    }
}
