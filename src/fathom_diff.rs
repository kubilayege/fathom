//! `diff`: what changed between two builds of a game.
//!
//! Methods compiled to the same code (see [`fathom_il2cpp::fingerprint`])
//! did not change, and are most of them. The rest are lifted to C# in both
//! builds and compared as text: a field that moved or a register chosen
//! differently changes the code and not the C#.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::io::Write;
use std::path::Path;
use std::time::Instant;

use fathom_il2cpp::csharp::{self, Files, Lift};
use fathom_il2cpp::fingerprint::{self, stable_name};
use serde::Serialize;

use crate::fathom::Options;
use crate::fathom_decompile::{self, PseudocodeRequest};
use crate::fathom_input;
use crate::il2cpp_index::{Index, TypeInfo};
use crate::inspect::Result;

/// Unchanged lines shown around changed ones.
const CONTEXT: usize = 3;

/// A type in both builds: its assembly and full name.
type TypeKey = (String, String);
/// A method in both builds: its type (the one that holds the lambdas and
/// state machines of its own methods), its name and its signature.
type MethodKey = (TypeKey, String, String);

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
enum Change {
    Added,
    Removed,
    Changed,
}

impl Change {
    fn letter(self) -> char {
        match self {
            Self::Added => 'A',
            Self::Removed => 'D',
            Self::Changed => 'M',
        }
    }
}

/// One difference, as `--json` writes it.
#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct Difference {
    change: Change,
    /// `type`, `fields` or `method`.
    kind: &'static str,
    assembly: String,
    #[serde(rename = "type")]
    type_name: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    method: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    signature: Option<String>,
    /// The lines of a unified diff: ` ` kept, `-` old, `+` new.
    lines: Vec<String>,
}

/// One of the two builds.
struct Side {
    game: fathom_input::Game,
    index: Index,
    /// Every type selected, by name.
    types: BTreeMap<TypeKey, usize>,
    /// Every method written as itself.
    methods: BTreeMap<MethodKey, Entry>,
    /// The code of what the compiler made for the methods of one name in
    /// one type (lambdas, local functions, iterators, async methods).
    parts: HashMap<(TypeKey, String), Parts>,
}

#[derive(Default)]
struct Parts {
    code: Vec<(String, Option<u64>)>,
    /// Their metadata method indices.
    methods: Vec<u32>,
}

struct Entry {
    /// The metadata method index.
    index: u32,
    /// Its place in [`Index::methods`].
    at: usize,
    code: Option<u64>,
    has_body: bool,
}

pub(crate) fn run(options: &Options, out: &mut dyn Write) -> Result<()> {
    let started = Instant::now();
    let [old_input, new_input] = options.inputs.as_slice() else {
        return Err(
            "diff takes two builds: the old one and the new one, each an APK, a library or a folder"
                .into(),
        );
    };
    let note = |text: &str| {
        if !options.quiet {
            eprintln!("{text}");
        }
    };
    let (old, new) = std::thread::scope(|scope| {
        let old = scope.spawn(|| read(old_input, options).map_err(|e| e.to_string()));
        let new = read(new_input, options).map_err(|e| e.to_string());
        (old.join().expect("the old build's reader"), new)
    });
    let old = old.map_err(|e| format!("{}: {e}", old_input.display()))?;
    let new = new.map_err(|e| format!("{}: {e}", new_input.display()))?;
    if old.types.is_empty() && new.types.is_empty() {
        return Err(
            "Nothing selected: no type or method matches. Try `info` to see the assemblies, or --all"
                .into(),
        );
    }

    let moved = moved_fields(&old, &new);
    let mut wanted: BTreeSet<MethodKey> = BTreeSet::new();
    let (mut same_code, mut compared) = (0usize, 0usize);
    for (key, entry) in &old.methods {
        let Some(other) = new.methods.get(key) else {
            continue;
        };
        if !entry.has_body && !other.has_body {
            continue;
        }
        let part = (key.0.clone(), stable_name(&key.1));
        let same = entry.code.is_some()
            && entry.code == other.code
            && code_of(&old, &part) == code_of(&new, &part)
            && !moved.contains(&key.0);
        if same {
            same_code += 1;
        } else {
            compared += 1;
            wanted.insert(key.clone());
        }
    }
    let gone: Vec<MethodKey> = old
        .methods
        .keys()
        .filter(|key| !new.methods.contains_key(*key))
        .cloned()
        .collect();
    let come: Vec<MethodKey> = new
        .methods
        .keys()
        .filter(|key| !old.methods.contains_key(*key))
        .cloned()
        .collect();
    note(&format!(
        "{same_code} methods have the same code, {compared} may differ, {} are new and {} are gone ({:.1} s)",
        come.len(),
        gone.len(),
        started.elapsed().as_secs_f64()
    ));

    let mut differences = if options.selection.methods.is_empty() {
        type_differences(&old, &new)
    } else {
        Vec::new()
    };
    // `--stat` names the methods only one build has and shows none of them.
    let names_only = options.stat && !options.json;
    if names_only {
        for (keys, change) in [(&gone, Change::Removed), (&come, Change::Added)] {
            differences.extend(keys.iter().map(|key| {
                let ((assembly, type_name), method, signature) = key.clone();
                Difference {
                    change,
                    kind: "method",
                    assembly,
                    type_name,
                    method: Some(method),
                    signature: Some(signature),
                    lines: Vec::new(),
                }
            }));
        }
    }
    let shown = |keys: &[MethodKey]| if names_only { 0 } else { keys.len() };
    let old_wanted: Vec<&MethodKey> = wanted.iter().chain(&gone[..shown(&gone)]).collect();
    let new_wanted: Vec<&MethodKey> = wanted.iter().chain(&come[..shown(&come)]).collect();
    // One build after the other: each lift already uses every core.
    let old_text = texts(old, &old_wanted, options)?;
    let new_text = texts(new, &new_wanted, options)?;
    let nothing = Vec::new();
    let mut same_text = 0;
    let everything: BTreeSet<&MethodKey> = old_text.keys().chain(new_text.keys()).collect();
    for key in everything {
        let (before, after) = (old_text.get(key), new_text.get(key));
        let change = match (before, after) {
            (Some(_), Some(_)) => Change::Changed,
            (None, _) => Change::Added,
            (_, None) => Change::Removed,
        };
        let (before, after) = (before.unwrap_or(&nothing), after.unwrap_or(&nothing));
        if change == Change::Changed && without_addresses(before) == without_addresses(after) {
            same_text += 1;
            continue;
        }
        let ((assembly, type_name), method, signature) = key.clone();
        differences.push(Difference {
            change,
            kind: "method",
            assembly,
            type_name,
            method: Some(method),
            signature: Some(signature),
            lines: {
                let (before, after) = (without_addresses(before), without_addresses(after));
                line_diff(&before, &with_names_of(&before, &after))
            },
        });
    }
    differences.sort_by(|a, b| {
        let key = |d: &Difference| {
            let kind = ["type", "fields", "method"]
                .iter()
                .position(|kind| *kind == d.kind);
            (d.assembly.clone(), d.type_name.clone(), kind)
        };
        key(a).cmp(&key(b))
    });
    write(&differences, options, out)?;
    let count = |kind: &str, change: Change| {
        differences
            .iter()
            .filter(|d| d.kind == kind && d.change == change)
            .count()
    };
    note(&format!(
        "methods: {} changed, {} added, {} removed; types: {} added, {} removed, {} with other fields; {} methods were compiled differently from the same C# ({:.1} s)",
        count("method", Change::Changed),
        count("method", Change::Added),
        count("method", Change::Removed),
        count("type", Change::Added),
        count("type", Change::Removed),
        count("fields", Change::Changed),
        same_text,
        started.elapsed().as_secs_f64()
    ));
    Ok(())
}

/// The code of the compiler's parts of a method, in an order of its own.
fn code_of(side: &Side, part: &(TypeKey, String)) -> Vec<(String, Option<u64>)> {
    side.parts
        .get(part)
        .map(|parts| parts.code.clone())
        .unwrap_or_default()
}

/// Whether the compiler made the type or member of this name.
fn is_generated(name: &str) -> bool {
    name.starts_with('<')
}

/// The method a compiler-made name says it is for: `Run` of `<Run>d__3` and
/// `<Run>b__0_1`.
fn host(name: &str) -> Option<&str> {
    let name = name.strip_prefix('<')?;
    let mut depth = 0;
    let end = name.find(|c| {
        match c {
            '<' => depth += 1,
            '>' if depth == 0 => return true,
            '>' => depth -= 1,
            _ => {}
        }
        false
    })?;
    match &name[..end] {
        "" => None,
        // The state machine of an async lambda.
        inner if is_generated(inner) => host(inner),
        host => Some(host),
    }
}

fn read(input: &Path, options: &Options) -> Result<Side> {
    let game = fathom_input::load(&[input.to_path_buf()])?;
    let index = Index::build(&game.library.bytes, &game.metadata.bytes)?;
    let selection = &options.selection;
    let outer = outer_types(&index);
    // A type the compiler made goes with the type it is in.
    let written: Vec<usize> = (0..index.types.len())
        .map(|t| {
            let mut current = t;
            while is_generated(&index.types[current].name)
                && let Some(outer) = outer[current]
            {
                current = outer;
            }
            current
        })
        .collect();
    let selected: Vec<bool> = written
        .iter()
        .map(|&t| selection.type_selected(&index, &index.types[t]))
        .collect();
    let codes = fingerprint::methods(&game.library.bytes, &game.metadata.bytes, &|t| {
        selected.get(t as usize).copied().unwrap_or(false)
    })?;
    let codes: HashMap<(&str, u32), &fingerprint::Method> = codes
        .iter()
        .map(|method| ((method.assembly.as_str(), method.token), method))
        .collect();
    let mut side_types = BTreeMap::new();
    let mut methods = BTreeMap::new();
    let mut parts: HashMap<(TypeKey, String), Parts> = HashMap::new();
    for (t, info) in index.types.iter().enumerate().filter(|(t, _)| selected[*t]) {
        let owner = &index.types[written[t]];
        let assembly = &index.assemblies[info.assembly].name;
        let key: TypeKey = (assembly.clone(), owner.full_name.clone());
        let generated = is_generated(&info.name);
        if !generated {
            side_types.insert(key.clone(), t);
        }
        for at in info.methods.clone() {
            let method = &index.methods[at];
            let Some(found) = codes.get(&(assembly.as_str(), method.token)) else {
                continue;
            };
            let of = host(&method.name).or_else(|| generated.then(|| host(&info.name)).flatten());
            if generated || of.is_some() {
                let Some(of) = of else { continue };
                let parts = parts.entry((key.clone(), stable_name(of))).or_default();
                let name = format!("{} {}", stable_name(&info.name), stable_name(&method.name));
                parts.code.push((name, found.code));
                parts.methods.push(found.index);
                continue;
            }
            if !selection.methods.is_empty() && !selection.method_selected(owner, method) {
                continue;
            }
            methods.insert(
                (key.clone(), method.name.clone(), method.signature.clone()),
                Entry {
                    index: found.index,
                    at,
                    code: found.code,
                    has_body: method.address.is_some() || !method.instances.is_empty(),
                },
            );
        }
    }
    for part in parts.values_mut() {
        part.code.sort();
    }
    Ok(Side {
        game,
        index,
        types: side_types,
        methods,
        parts,
    })
}

/// Each type's enclosing type, by the names (`A.B` and `A.B.C`).
fn outer_types(index: &Index) -> Vec<Option<usize>> {
    let by_name: HashMap<(usize, &str), usize> = index
        .types
        .iter()
        .enumerate()
        .map(|(t, info)| ((info.assembly, info.full_name.as_str()), t))
        .collect();
    index
        .types
        .iter()
        .map(|info| {
            let outer = info.full_name.strip_suffix(info.name.as_str())?;
            let outer = outer.strip_suffix(['.', '+', '/'])?;
            info.nested
                .then(|| by_name.get(&(info.assembly, outer)).copied())
                .flatten()
        })
        .collect()
}

/// The types where an offset holds another field now: code that reads it is
/// the same and means something else.
fn moved_fields(old: &Side, new: &Side) -> HashSet<TypeKey> {
    let mut found = HashSet::new();
    for (key, &before) in &old.types {
        let Some(&after) = new.types.get(key) else {
            continue;
        };
        let at = |info: &TypeInfo| -> BTreeMap<(bool, u32), String> {
            info.fields
                .iter()
                .filter_map(|field| Some(((field.is_static, field.offset?), field.name.clone())))
                .collect()
        };
        let (before, after) = (at(&old.index.types[before]), at(&new.index.types[after]));
        if before
            .iter()
            .any(|(offset, name)| after.get(offset).is_some_and(|other| other != name))
        {
            found.insert(key.clone());
        }
    }
    found
}

/// Types that came, went or have other fields.
fn type_differences(old: &Side, new: &Side) -> Vec<Difference> {
    let mut found = Vec::new();
    let names: BTreeSet<&TypeKey> = old.types.keys().chain(new.types.keys()).collect();
    for key in names {
        let lines = |side: &Side| -> Option<Vec<String>> {
            let info = &side.index.types[*side.types.get(key)?];
            Some(declarations(info))
        };
        let (before, after) = (lines(old), lines(new));
        let (change, kind) = match (&before, &after) {
            (None, _) => (Change::Added, "type"),
            (_, None) => (Change::Removed, "type"),
            (Some(before), Some(after)) if before != after => (Change::Changed, "fields"),
            _ => continue,
        };
        found.push(Difference {
            change,
            kind,
            assembly: key.0.clone(),
            type_name: key.1.clone(),
            method: None,
            signature: None,
            lines: line_diff(&before.unwrap_or_default(), &after.unwrap_or_default()),
        });
    }
    found
}

/// The fields of a type, or the members of an enum, as C# declares them.
fn declarations(info: &TypeInfo) -> Vec<String> {
    let mut lines = vec![format!("{} {}", info.kind.label(), info.full_name)];
    if info.enum_values.is_empty() {
        lines.extend(
            info.fields
                .iter()
                .filter(|field| !field.name.starts_with("<>"))
                .map(|field| {
                    // An auto-property's field: the property.
                    let name = host(&field.name).unwrap_or(&field.name);
                    let modifier = match (field.is_const, field.is_static) {
                        (true, _) => "const ",
                        (_, true) => "static ",
                        _ => "",
                    };
                    format!("    {modifier}{} {name};", field.type_name)
                }),
        );
    } else {
        lines.extend(
            info.enum_values
                .iter()
                .map(|(name, value)| format!("    {name} = {value},")),
        );
    }
    lines
}

/// The C# of `wanted` methods of a build, each as lines from its first
/// column.
fn texts(
    side: Side,
    wanted: &[&MethodKey],
    options: &Options,
) -> Result<BTreeMap<MethodKey, Vec<String>>> {
    let mut found = BTreeMap::new();
    let Side {
        game,
        index,
        methods,
        parts,
        ..
    } = side;
    let mut lifted: HashSet<u32> = HashSet::new();
    let mut key_of: HashMap<u32, &MethodKey> = HashMap::new();
    for &key in wanted {
        let Some(entry) = methods.get(key) else {
            continue;
        };
        if !entry.has_body {
            // Abstract, or never compiled: its declaration.
            found.insert(key.clone(), vec![index.methods[entry.at].signature.clone()]);
            continue;
        }
        lifted.insert(entry.index);
        key_of.insert(entry.index, key);
        if let Some(parts) = parts.get(&(key.0.clone(), stable_name(&key.1))) {
            lifted.extend(&parts.methods);
        }
    }
    if lifted.is_empty() {
        return Ok(found);
    }
    let metadata = game.metadata.bytes.clone();
    let accept = |m: u32| lifted.contains(&m);
    let build = csharp::build(&game.library.bytes, &metadata, Lift::Methods(&accept))
        .map_err(|error| format!("No C# for this build: {error}"))?;
    if let Some(error) = &build.lift_error
        && !options.quiet
    {
        eprintln!("nothing lifted: {error}");
    }
    let assemblies: HashSet<&str> = wanted.iter().map(|key| key.0.0.as_str()).collect();
    let mut game = Some(game);
    let written = build.csharp(
        &csharp::Write {
            images: &|name| assemblies.contains(name),
            stubs: false,
            readable: Some(Files::Types),
        },
        &mut |requests| {
            let game = game
                .take()
                .ok_or("the pseudocode engine ran once already")?;
            let requests: Vec<PseudocodeRequest> = requests
                .iter()
                .map(|request| PseudocodeRequest {
                    address: request.address,
                    length: request.length,
                    assembly: request.assembly.clone(),
                    token: request.token,
                })
                .collect();
            fathom_decompile::set_pseudocode_timeout();
            fathom_decompile::pseudocode_in(game, &index, &requests).map_err(|e| e.to_string())
        },
    );
    for file in written.modules.iter().flat_map(|module| &module.files) {
        let lines: Vec<&str> = file.text.lines().collect();
        for member in &file.members {
            for method in member.methods.iter().chain(&member.inside) {
                if let Some(&key) = key_of.get(method) {
                    let end = member.lines.end.min(lines.len());
                    found.insert(
                        key.clone(),
                        dedent(&lines[member.lines.start.min(end)..end]),
                    );
                }
            }
        }
    }
    // A method the C# writes nowhere as a member of its own (an accessor of
    // an auto-property, a default constructor): its signature.
    for (index_of, key) in key_of {
        found.entry(key.clone()).or_insert_with(|| {
            let entry = &methods[key];
            debug_assert_eq!(entry.index, index_of);
            vec![index.methods[entry.at].signature.clone()]
        });
    }
    Ok(found)
}

fn dedent(lines: &[&str]) -> Vec<String> {
    let blank = |line: &&&str| line.trim().is_empty();
    let first = lines.iter().take_while(blank).count();
    let last = lines.iter().rev().take_while(blank).count();
    let lines = &lines[first.min(lines.len() - last)..lines.len() - last];
    let indent = lines
        .iter()
        .filter(|line| !line.trim().is_empty())
        .map(|line| line.len() - line.trim_start().len())
        .min()
        .unwrap_or(0);
    lines
        .iter()
        .map(|line| line.get(indent..).unwrap_or("").trim_end().to_owned())
        .collect()
}

/// The lines with the addresses pseudocode names things by numbered in the
/// order they come: another build has them elsewhere. The numbers in the
/// names of lambdas and state machines (`__29_0`, `d__29`) are treated the same.
fn without_addresses(lines: &[String]) -> Vec<String> {
    let mut seen: HashMap<String, usize> = HashMap::new();
    lines
        .iter()
        .map(|line| {
            let mut text = String::with_capacity(line.len());
            let mut rest = line.as_str();
            while !rest.is_empty() {
                let digits = |text: &str| text.bytes().take_while(u8::is_ascii_digit).count();
                let first = digits(rest);
                let second = match rest[first..].strip_prefix('_') {
                    Some(rest) => digits(rest),
                    None => 0,
                };
                // `__29_0`: a lambda's method and its place in it. `d__29`:
                // the state machine of a method.
                let numbered = second > 0 && text.ends_with("__") || text.ends_with("d__");
                if first > 0 && numbered {
                    let whole = if second > 0 {
                        first + 1 + second
                    } else {
                        first
                    };
                    let next = seen.len() + 1;
                    let number = *seen.entry(rest[..whole].to_owned()).or_insert(next);
                    text.push_str(&format!("#{number}"));
                    rest = &rest[whole..];
                    continue;
                }
                let run = rest
                    .find(|c: char| !c.is_ascii_hexdigit())
                    .unwrap_or(rest.len());
                // An address: `Ram0000000003c27b68`, `func_0x01a2b3c4`.
                if run >= 6
                    && rest[..run].bytes().any(|b| b.is_ascii_digit())
                    && ["Ram", "0x", "_", "Global("]
                        .iter()
                        .any(|before| text.ends_with(before))
                {
                    let next = seen.len() + 1;
                    let number = *seen.entry(rest[..run].to_owned()).or_insert(next);
                    text.push_str(&format!("#{number}"));
                    rest = &rest[run..];
                } else {
                    let step = run.max(rest.chars().next().map_or(1, char::len_utf8));
                    text.push_str(&rest[..step]);
                    rest = &rest[step..];
                }
            }
            text
        })
        .collect()
}

/// The words of a line: identifiers and what is between them, string
/// literals (but for the holes of an interpolated one) whole.
fn words(line: &str) -> Vec<&str> {
    let is_word = |b: u8| b.is_ascii_alphanumeric() || b == b'_' || b >= 0x80;
    let bytes = line.as_bytes();
    let mut out = Vec::new();
    let mut at = 0;
    // The open holes of interpolated strings, and the braces open in each.
    let mut holes: Vec<usize> = Vec::new();
    let mut in_text = false;
    while at < bytes.len() {
        let from = at;
        if in_text {
            while at < bytes.len() {
                match bytes[at] {
                    b'\\' => at += 1,
                    b'{' if bytes.get(at + 1) == Some(&b'{') => at += 1,
                    b'{' => {
                        holes.push(0);
                        in_text = false;
                    }
                    b'"' => in_text = false,
                    _ => {}
                }
                at += 1;
                if !in_text {
                    break;
                }
            }
        } else if is_word(bytes[at]) {
            while at < bytes.len() && is_word(bytes[at]) {
                at += 1;
            }
        } else if bytes[at] == b'"' {
            at += 1;
            if from > 0 && bytes[from - 1] == b'$' {
                in_text = true;
            } else {
                while at < bytes.len() && bytes[at] != b'"' {
                    at += if bytes[at] == b'\\' { 2 } else { 1 };
                }
                at += 1;
            }
        } else {
            match (bytes[at], holes.last_mut()) {
                (b'{', Some(open)) => *open += 1,
                (b'}', Some(0)) => {
                    holes.pop();
                    in_text = true;
                }
                (b'}', Some(open)) => *open -= 1,
                _ => {}
            }
            at += 1;
        }
        at = at.min(bytes.len());
        out.push(&line[from..at]);
    }
    out
}

/// The locals a text declares: `T x = …;`, `T x;`, `out T x`, `is T x`,
/// `foreach (T x in …)`.
fn locals(lines: &[String]) -> HashSet<&str> {
    let mut found = HashSet::new();
    for line in lines {
        let words: Vec<&str> = words(line).into_iter().filter(|w| *w != " ").collect();
        for (at, pair) in words.windows(3).enumerate() {
            let [ty, name, after] = pair else { continue };
            let is_name = |word: &str| {
                word.starts_with(|c: char| c.is_ascii_lowercase()) && !is_keyword(word)
            };
            let ends_type = ty
                .ends_with(|c: char| c.is_ascii_alphanumeric() || "_>]?*".contains(c))
                && !matches!(
                    *ty,
                    "return" | "throw" | "goto" | "in" | "out" | "is" | "else" | "new"
                );
            let declares = matches!(*after, "=" | ";" | "in")
                || words[..at].iter().any(|word| matches!(*word, "out" | "is"));
            if ends_type && is_name(name) && declares {
                found.insert(*name);
            }
        }
    }
    found
}

fn is_keyword(word: &str) -> bool {
    [
        "as", "await", "base", "default", "false", "in", "is", "new", "null", "out", "ref",
        "return", "this", "throw", "true", "typeof", "when",
    ]
    .contains(&word)
}

/// `new` with its locals named as `old` names the ones they stand for: a
/// value more or less in the code renumbers every local after it
/// (`num4`, `num5`). Names only trade places, so the text means the same.
fn with_names_of(old: &[String], new: &[String]) -> Vec<String> {
    let (old_locals, new_locals) = (locals(old), locals(new));
    let shape = |lines: &[String], locals: &HashSet<&str>| -> Vec<String> {
        lines
            .iter()
            .map(|line| {
                words(line)
                    .into_iter()
                    .map(|word| if locals.contains(word) { "$" } else { word })
                    .collect()
            })
            .collect()
    };
    let common = common_lines(&shape(old, &old_locals), &shape(new, &new_locals));
    let mut name: HashMap<&str, String> = HashMap::new();
    let mut taken: HashSet<&str> = HashSet::new();
    for (i, j) in common {
        for (before, after) in words(&old[i]).into_iter().zip(words(&new[j])) {
            if old_locals.contains(before)
                && new_locals.contains(after)
                && !name.contains_key(after)
                && !taken.contains(before)
            {
                name.insert(after, before.to_owned());
                taken.insert(before);
            }
        }
    }
    // A local without a counterpart whose name another took gets one that
    // neither text has.
    let mut others: Vec<&str> = new_locals
        .iter()
        .copied()
        .filter(|local| !name.contains_key(local))
        .collect();
    others.sort_unstable();
    let mut used: HashSet<String> = old
        .iter()
        .chain(new)
        .flat_map(|line| words(line))
        .map(str::to_owned)
        .collect();
    for local in others {
        if taken.contains(local) {
            let stem = local.trim_end_matches(|c: char| c.is_ascii_digit());
            let fresh = (2..)
                .map(|n| format!("{stem}{n}"))
                .find(|name| !used.contains(name))
                .expect("some number is free");
            used.insert(fresh.clone());
            name.insert(local, fresh);
        }
    }
    new.iter()
        .map(|line| {
            let words = words(line);
            let mut out = String::with_capacity(line.len());
            for (at, word) in words.iter().enumerate() {
                // A member is not the local of its name.
                let member = at > 0 && words[at - 1] == ".";
                match name.get(word).filter(|_| !member) {
                    Some(name) => out.push_str(name),
                    None => out.push_str(word),
                }
            }
            out
        })
        .collect()
}

/// The lines two texts have in common, in order: a longest common
/// subsequence, as pairs of line numbers.
fn common_lines(old: &[String], new: &[String]) -> Vec<(usize, usize)> {
    // The common start and end first: the table is for what is between.
    let start = old.iter().zip(new).take_while(|(a, b)| a == b).count();
    let end = old[start..]
        .iter()
        .rev()
        .zip(new[start..].iter().rev())
        .take_while(|(a, b)| a == b)
        .count();
    let (a, b) = (&old[start..old.len() - end], &new[start..new.len() - end]);
    // The longest common subsequence of every two suffixes.
    let width = b.len() + 1;
    let mut longest = vec![0u32; (a.len() + 1) * width];
    for i in (0..a.len()).rev() {
        for j in (0..b.len()).rev() {
            longest[i * width + j] = if a[i] == b[j] {
                longest[(i + 1) * width + j + 1] + 1
            } else {
                longest[(i + 1) * width + j].max(longest[i * width + j + 1])
            };
        }
    }
    let mut common: Vec<(usize, usize)> = (0..start).map(|i| (i, i)).collect();
    let (mut i, mut j) = (0, 0);
    while i < a.len() && j < b.len() {
        if a[i] == b[j] {
            common.push((start + i, start + j));
            (i, j) = (i + 1, j + 1);
        } else if longest[(i + 1) * width + j] >= longest[i * width + j + 1] {
            i += 1;
        } else {
            j += 1;
        }
    }
    common.extend((0..end).map(|k| (old.len() - end + k, new.len() - end + k)));
    common
}

/// A unified diff of two texts, without its headers: changed lines with
/// [`CONTEXT`] lines around them, `…` where lines are left out.
fn line_diff(old: &[String], new: &[String]) -> Vec<String> {
    let mut lines: Vec<(char, &String)> = Vec::new();
    let (mut i, mut j) = (0, 0);
    let end = (old.len(), new.len());
    for (to_i, to_j) in common_lines(old, new).into_iter().chain([end]) {
        lines.extend(old[i..to_i].iter().map(|line| ('-', line)));
        lines.extend(new[j..to_j].iter().map(|line| ('+', line)));
        lines.extend(old.get(to_i).map(|line| (' ', line)));
        (i, j) = (to_i + 1, to_j + 1);
    }

    let near = |at: usize| {
        let from = at.saturating_sub(CONTEXT);
        let to = (at + CONTEXT + 1).min(lines.len());
        lines[from..to].iter().any(|(mark, _)| *mark != ' ')
    };
    let mut out = Vec::new();
    let mut skipped = false;
    for (at, (mark, line)) in lines.iter().enumerate() {
        if near(at) {
            if std::mem::take(&mut skipped) && !out.is_empty() {
                out.push(" …".to_owned());
            }
            out.push(format!("{mark}{line}").trim_end().to_owned());
        } else {
            skipped = true;
        }
    }
    out
}

fn write(differences: &[Difference], options: &Options, out: &mut dyn Write) -> Result<()> {
    let mut last: Option<(&str, &str)> = None;
    for difference in differences {
        if options.json {
            serde_json::to_writer(&mut *out, difference)?;
            writeln!(out)?;
            continue;
        }
        let Difference {
            change,
            kind,
            assembly,
            type_name,
            signature,
            lines,
            ..
        } = difference;
        let what = signature.as_deref().unwrap_or(kind);
        if options.stat {
            match signature {
                Some(signature) => {
                    writeln!(out, "{} {type_name}: {signature}", change.letter())?;
                }
                None => writeln!(out, "{} {type_name} ({kind})", change.letter())?,
            }
            continue;
        }
        if last != Some((assembly, type_name)) {
            writeln!(out, "--- {assembly}/{type_name}")?;
            writeln!(out, "+++ {assembly}/{type_name}")?;
            last = Some((assembly, type_name));
        }
        writeln!(out, "@@ {} {what} @@", change.letter())?;
        for line in lines {
            writeln!(out, "{line}")?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lines(text: &str) -> Vec<String> {
        text.lines().map(str::to_owned).collect()
    }

    #[test]
    fn a_line_diff_keeps_what_is_common() {
        let old = lines("a\nb\nc\nd\ne\nf\ng\nh");
        let new = lines("a\nb\nc\nd\nE\nf\ng\nh\ni");
        assert_eq!(
            line_diff(&old, &new),
            [" b", " c", " d", "-e", "+E", " f", " g", " h", "+i"]
        );
        assert_eq!(line_diff(&[], &lines("x")), ["+x"]);
        assert!(line_diff(&old, &old).is_empty());
        let (old, new) = (
            lines("a\n1\n2\n3\n4\n5\n6\n7\nb"),
            lines("A\n1\n2\n3\n4\n5\n6\n7\nB"),
        );
        let far = line_diff(&old, &new);
        assert_eq!(far[..6], ["-a", "+A", " 1", " 2", " 3", " …"]);
    }

    #[test]
    fn addresses_in_pseudocode_do_not_count() {
        let old = lines(
            "x = *pxRam0000000003c27b68;\ny = func_0x01a2b3c4(0x18);\nz = pxRam0000000003c27b68;",
        );
        let new = lines(
            "x = *pxRam0000000003c30000;\ny = func_0x01a2c000(0x18);\nz = pxRam0000000003c30000;",
        );
        assert_eq!(without_addresses(&old), without_addresses(&new));
        assert_eq!(without_addresses(&old)[1], "y = func_0x#2(0x18);");
        let generated = |a: &str, b: &str| {
            without_addresses(&lines(&format!("c.____9__{a}; _R_d__{b} m; ____4__this")))
        };
        assert_eq!(generated("29_0", "4"), generated("30_1", "5"));
        assert_eq!(
            generated("29_0", "4")[0],
            "c.____9__#1; _R_d__#2 m; ____4__this"
        );
        let other = lines(
            "x = *pxRam0000000003c30000;\ny = func_0x01a2c000(0x20);\nz = pxRam0000000003c30000;",
        );
        assert_ne!(without_addresses(&old), without_addresses(&other));
    }

    #[test]
    fn locals_keep_their_old_names() {
        let old = lines("float num = a;\nfloat num2 = b;\nreturn $\"{num2} num2\" + x.num2;");
        let new = lines(
            "float num = c;\nfloat num2 = a;\nfloat num3 = b;\nreturn $\"{num3} num3\" + x.num3;",
        );
        assert_eq!(
            with_names_of(&old, &new),
            lines(
                "float num4 = c;\nfloat num = a;\nfloat num2 = b;\nreturn $\"{num2} num3\" + x.num3;"
            )
        );
        // Two locals that changed places are a change.
        let swapped = lines("float num = a;\nfloat num2 = b;\nreturn $\"{num} num2\" + x.num2;");
        assert_ne!(with_names_of(&old, &swapped), old);
    }

    #[test]
    fn compiler_made_names_name_their_method() {
        assert_eq!(host("<Run>d__3"), Some("Run"));
        assert_eq!(host("<Run>b__0_1"), Some("Run"));
        assert_eq!(host("<>c__DisplayClass3_0"), None);
        assert_eq!(host("<<Run>b__0>d"), Some("Run"));
        assert_eq!(host("<I<int>.Run>d__3"), Some("I<int>.Run"));
        assert_eq!(host("Run"), None);
    }
}
