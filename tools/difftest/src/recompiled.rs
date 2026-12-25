//! Which of the build's types, methods and fields the rows of an assembly
//! compiled from the lifted C# are. A lifted assembly keeps the build's rows;
//! a compiler makes its own, so here names and signatures decide, and what
//! the compiler makes itself (closures, state machines) goes by what it was
//! made for, since its numbers differ from build to build.

use crate::resolve::{Module, Resolver};
use fathom_cil::sig;
use fathom_cil::tables::{FieldRow, MethodDefRow, NestedClassRow, TableId, TypeDefRow};
use std::collections::{BTreeMap, HashMap, HashSet};

#[derive(Default)]
pub struct Rows {
    pub types: HashMap<u32, u32>,
    pub methods: HashMap<u32, u32>,
    pub fields: HashMap<u32, (u32, u32)>,
    /// The row of each method's body.
    pub bodies: HashMap<u32, u32>,
    /// Fields the build's type does not have: (type, bytes past its end).
    pub extra: HashMap<u32, (u32, u64)>,
    pub extra_size: HashMap<u32, u64>,
    /// Types the compiler made, not the C# that was given to it.
    pub made: HashSet<u32>,
}

/// A name the way the C# writer spells it.
fn spelled(raw: &str) -> String {
    let fits = |c: char| c == '_' || c.is_alphanumeric();
    let (name, arity) = match raw.rsplit_once('`') {
        Some((n, a)) => (n, format!("`{a}")),
        None => (raw, String::new()),
    };
    let valid = name.chars().all(fits) && !name.starts_with(|c: char| c.is_numeric());
    if valid {
        return raw.into();
    }
    let body: String = name
        .chars()
        .map(|c| if fits(c) { c } else { '_' })
        .collect();
    format!("__{body}{arity}")
}

/// A generated name as the member it was made for, what it is, and its
/// numbers: `<Run>d__12` is (`Run`, `d`, [12]).
fn generated(name: &str) -> Option<(String, String, Vec<u32>)> {
    let rest = name.strip_prefix('<')?;
    let mut depth = 1;
    let end = rest.char_indices().find(|&(_, c)| {
        depth += i32::from(c == '<') - i32::from(c == '>');
        depth == 0
    })?;
    let (of, tail) = (&rest[..end.0], &rest[end.0 + 1..]);
    let (what, numbers) = tail.split_once("__").unwrap_or((tail, ""));
    let word: String = numbers.chars().filter(|c| c.is_alphabetic()).collect();
    let digits = |text: &str| -> Vec<u32> {
        text.split(|c: char| !c.is_ascii_digit())
            .filter_map(|n| n.parse().ok())
            .collect()
    };
    // The machine of a local function, `<<Run>g__Step|12_0>d`, or a lambda,
    // `<<Run>b__3_1>d`, has the numbers in the name it is made for.
    let (of, mut all) = match of.split_once('|').or_else(|| of.split_once("b__")) {
        Some((name, numbers)) => (name, digits(numbers)),
        None => (of, Vec::new()),
    };
    all.extend(digits(numbers));
    Some((of.into(), format!("{what}__{word}"), all))
}

/// The build's method, type or field for each of `here`, both given as
/// (number, name): the same name where that names one thing, and of the
/// generated ones the same place among those made for the same member.
fn by_place(here: &[(u32, String)], there: &[(u32, String)]) -> HashMap<u32, u32> {
    let mut groups: BTreeMap<(String, String), [Vec<(Vec<u32>, u32)>; 2]> = BTreeMap::new();
    for (side, list) in [here, there].into_iter().enumerate() {
        for (id, name) in list {
            if let Some((of, what, numbers)) = generated(name) {
                groups.entry((of, what)).or_default()[side].push((numbers, *id));
            }
        }
    }
    let mut out = HashMap::new();
    for [mut a, mut b] in groups.into_values() {
        if a.len() != b.len() {
            continue;
        }
        a.sort();
        b.sort();
        out.extend(a.iter().zip(&b).map(|(a, b)| (a.1, b.1)));
    }
    out
}

/// Works out the rows of `module`, which stands for the build's image.
pub fn rows(r: &Resolver, module: &Module) -> Rows {
    let cil = &module.assembly.metadata;
    let mut out = Rows::default();
    let enclosing: HashMap<u32, u32> = (1..=cil.tables.row_count(TableId::NestedClass))
        .filter_map(|n| NestedClassRow::read(&cil.tables, n).ok())
        .map(|n| (n.nested, n.enclosing))
        .collect();
    let count = cil.tables.row_count(TableId::TypeDef);
    let text = |s: fathom_cil::tables::StringIndex| cil.strings.get(s.0).unwrap_or_default();
    let type_row = |t: u32| TypeDefRow::read(&cil.tables, t).ok();
    let field_names = |t: u32| -> Vec<(u32, String)> {
        cil.type_fields(t)
            .unwrap_or_default()
            .into_iter()
            .filter_map(|f| Some((f, text(FieldRow::read(&cil.tables, f).ok()?.name))))
            .collect()
    };
    let method_names = |t: u32| -> Vec<(u32, String)> {
        cil.type_methods(t)
            .unwrap_or_default()
            .into_iter()
            .filter_map(|m| Some((m, text(MethodDefRow::read(&cil.tables, m).ok()?.name))))
            .collect()
    };
    let there_fields = |t: u32| -> Vec<(u32, String)> {
        let Some(d) = r.metadata.type_def(t) else {
            return Vec::new();
        };
        (0..u32::from(d.field_count))
            .filter_map(|f| Some((f, r.metadata.field(d.field_start + f)?.name.to_string())))
            .collect()
    };
    let there_methods = |t: u32| -> Vec<(u32, String)> {
        let Some(d) = r.metadata.type_def(t) else {
            return Vec::new();
        };
        (d.method_start..d.method_start + u32::from(d.method_count))
            .filter_map(|m| Some((m, r.metadata.method(m)?.name.to_string())))
            .collect()
    };
    // Types, from the outside in.
    let mut nested: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
    let mut top = Vec::new();
    for t in 1..=count {
        match enclosing.get(&t) {
            Some(&o) => nested.entry(o).or_default().push(t),
            None => top.push(t),
        }
    }
    let mut names = HashMap::new();
    let mut work = Vec::new();
    for (t, d) in r.top_level(module.image) {
        names.insert((d.0.to_string(), spelled(d.1)), t);
        names.insert((d.0.to_string(), d.1.to_string()), t);
    }
    for t in top {
        let Some(row) = type_row(t) else { continue };
        if let Some(&d) = names.get(&(text(row.namespace), text(row.name))) {
            work.push((t, d));
        }
    }
    while let Some((t, def)) = work.pop() {
        out.types.insert(t, def);
        if type_row(t).is_some_and(|row| text(row.name).starts_with('<')) {
            out.made.insert(def);
        }
        let Some(d) = r.metadata.type_def(def) else {
            continue;
        };
        let here: Vec<(u32, String)> = nested
            .get(&t)
            .into_iter()
            .flatten()
            .filter_map(|&n| Some((n, text(type_row(n)?.name))))
            .collect();
        let there: Vec<(u32, String)> = (0..u32::from(d.nested_count))
            .filter_map(|n| r.metadata.nested_type(d.nested_start + n))
            .filter_map(|n| Some((n, r.metadata.type_def(n)?.name.to_string())))
            .collect();
        // Closures by what they hold and which lambdas they have.
        let closure = |name: &str| name.starts_with("<>c__DisplayClass");
        let key = |fields: Vec<(u32, String)>, methods: Vec<(u32, String)>| {
            let mut k: Vec<String> = fields
                .into_iter()
                .chain(methods)
                .map(|(_, n)| match generated(&n) {
                    Some((of, what, _)) => format!("{of}|{what}"),
                    None => spelled(&n).trim_end_matches(char::is_numeric).into(),
                })
                .collect();
            k.sort();
            k
        };
        // Two of one shape follow the order of their lambdas in the source.
        let order = |name: &str, methods: &[(u32, String)]| {
            let first = methods
                .iter()
                .filter_map(|m| generated(&m.1)?.2.last().copied())
                .min();
            let mut k = vec![first.unwrap_or(u32::MAX)];
            k.extend(generated(name).map_or(Vec::new(), |g| g.2));
            k
        };
        let mut left: [Vec<&(u32, String)>; 2] =
            [&here, &there].map(|list| list.iter().filter(|n| closure(&n.1)).collect());
        // By fields and lambdas, then by the lambdas alone, since the C# may
        // name or keep the captured variables otherwise.
        for with_fields in [true, false] {
            let mut closures: BTreeMap<Vec<String>, [Vec<(Vec<u32>, u32)>; 2]> = BTreeMap::new();
            for (side, list) in left.iter().enumerate() {
                for (n, name) in list {
                    let (fields, methods) = match side {
                        0 => (field_names(*n), method_names(*n)),
                        _ => (there_fields(*n), there_methods(*n)),
                    };
                    let place = order(name, &methods);
                    let fields = if with_fields { fields } else { Vec::new() };
                    closures.entry(key(fields, methods)).or_default()[side].push((place, *n));
                }
            }
            let mut found = Vec::new();
            for [mut a, mut b] in closures.into_values() {
                if a.len() == b.len() {
                    a.sort();
                    b.sort();
                    found.extend(a.iter().zip(&b).map(|(a, b)| (a.1, b.1)));
                }
            }
            left[0].retain(|n| found.iter().all(|f| f.0 != n.0));
            left[1].retain(|n| found.iter().all(|f| f.1 != n.0));
            work.extend(found);
        }
        let numbered =
            |n: &&(u32, String)| generated(&n.1).is_some_and(|g| !g.2.is_empty()) && !closure(&n.1);
        let placed = by_place(
            &here.iter().filter(numbered).cloned().collect::<Vec<_>>(),
            &there.iter().filter(numbered).cloned().collect::<Vec<_>>(),
        );
        for (n, name) in &here {
            if closure(name) {
                continue;
            }
            let found = placed.get(n).copied().or_else(|| {
                there
                    .iter()
                    .filter(|_| !numbered(&&(*n, name.clone())))
                    .find(|(_, o)| o == name || spelled(o) == *name)
                    .map(|o| o.0)
            });
            work.extend(found.map(|f| (*n, f)));
        }
    }
    let closures: HashSet<u32> = (1..=count)
        .filter(|&t| type_row(t).is_some_and(|row| text(row.name).starts_with("<>c__DisplayClass")))
        .collect();
    // Members: signatures name types, so all of those come first.
    module.set_types(&out.types);
    for (&t, &def) in &out.types {
        let (here, there) = (method_names(t), there_methods(def));
        let placed = by_place(&here, &there);
        for (m, name) in &here {
            let found = placed.get(m).copied().or_else(|| {
                let row = MethodDefRow::read(&cil.tables, *m).ok()?;
                let want = sig::method(cil.blobs.get(row.signature.0).ok()?).ok()?;
                there
                    .iter()
                    .filter(|(_, o)| {
                        o == name || spelled(o) == *name || format!("{o}__method") == *name
                    })
                    .find(|o| r.same_signature(module, o.0, &want))
                    .map(|o| o.0)
            });
            let Some(found) = found else { continue };
            out.methods.insert(*m, found);
            out.bodies.insert(found, *m);
        }
        let (here, there) = (field_names(t), there_fields(def));
        // `<>9__4_0` keeps the lambda `<Run>b__4_0`: their numbers go together.
        let lambda = |numbers: &[u32]| -> Option<Vec<u32>> {
            let (_, m) = method_names(t).iter().find_map(|(m, n)| {
                let g = generated(n)?;
                (g.1 == "b__" && g.2 == numbers).then_some(())?;
                Some(((), *out.methods.get(m)?))
            })?;
            generated(r.metadata.method(m)?.name).map(|g| g.2)
        };
        let start = r.metadata.type_def(def).map_or(0, |d| d.field_start);
        let there_type = |n: u32| {
            let d = r.metadata.field(start + n)?;
            Some(r.plain(&r.registration.type_use(d.type_index).ty))
        };
        let mut taken = HashSet::new();
        let mut left = Vec::new();
        for (f, name) in here {
            let ty = FieldRow::read(&cil.tables, f)
                .ok()
                .and_then(|row| sig::field(cil.blobs.get(row.signature.0).ok()?).ok())
                .and_then(|s| r.sig(module, &s))
                .map(|ty| r.plain(&ty.ty));
            let cached = generated(&name)
                .filter(|g| g.0.is_empty() && g.1 == "9__" && !g.2.is_empty())
                .and_then(|g| lambda(&g.2));
            let found = there.iter().find(|(n, o)| {
                let named = match &cached {
                    Some(k) => generated(o).is_some_and(|g| g.1 == "9__" && g.2 == *k),
                    None => {
                        o == &name || spelled(o) == name || format!("{}__field", spelled(o)) == name
                    }
                };
                named && !taken.contains(n) && ty.is_some() && there_type(*n) == ty
            });
            if let Some((n, _)) = found {
                taken.insert(*n);
                out.fields.insert(f, (def, *n));
            } else {
                left.push((f, ty));
            }
        }
        // A closure's variables may have other names in the C#: the only one
        // of its type on each side is the same.
        let mut size = 0;
        for (f, ty) in &left {
            let mut same = there
                .iter()
                .filter(|(n, _)| !taken.contains(n) && ty.is_some() && there_type(*n) == *ty);
            let (one, more) = (same.next(), same.next());
            let alone = left.iter().filter(|(_, t)| t == ty).count() == 1;
            match one {
                Some((n, _)) if more.is_none() && alone && closures.contains(&t) => {
                    out.fields.insert(*f, (def, *n));
                }
                _ => {
                    out.extra.insert(*f, (def, size));
                    // Room for any struct a machine keeps.
                    size += 256;
                }
            }
        }
        if size > 0 {
            out.extra_size.insert(def, size);
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn generated_names_by_what_they_are_for() {
        assert_eq!(
            generated("<Run>d__12"),
            Some(("Run".into(), "d__".into(), vec![12]))
        );
        assert_eq!(
            generated("<<Run>b__3_1>d"),
            Some(("<Run>".into(), "d__".into(), vec![3, 1]))
        );
        assert_eq!(
            generated("<<Run>g__Step|12_0>d"),
            Some(("<Run>g__Step".into(), "d__".into(), vec![12, 0]))
        );
        let list = |v: &[(u32, &str)]| -> Vec<(u32, String)> {
            v.iter().map(|(n, s)| (*n, s.to_string())).collect()
        };
        let here = list(&[(1, "<Run>d__4"), (2, "<Run>d__10"), (3, "<Stop>d__5")]);
        let there = list(&[(7, "<Run>d__21"), (8, "<Run>d__9"), (9, "<Go>d__5")]);
        assert_eq!(by_place(&here, &there), HashMap::from([(1, 8), (2, 7)]));
    }

    #[test]
    fn names_as_the_writer_spells_them() {
        assert_eq!(spelled("<>c__DisplayClass8_0"), "____c__DisplayClass8_0");
        assert_eq!(spelled("<Run>d__6"), "___Run_d__6");
        assert_eq!(spelled("List`1"), "List`1");
    }
}
