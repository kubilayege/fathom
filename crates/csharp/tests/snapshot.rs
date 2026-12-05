//! Decompiles fathom-cil's checked-in Fixture.dll and Consumer.dll and
//! compares with snapshots of this crate's own output. The snapshots are not
//! an oracle: `roundtrip/roundtrip.sh` checks behaviour against Roslyn and the
//! runtime. They turn any change to the generated C# into a reviewed diff.
//! Refresh with `UPDATE_SNAPSHOT=1 cargo test -p fathom-csharp`.

use fathom_cil::{LoadedFile, Universe};

fn check(name: &str) {
    let here = env!("CARGO_MANIFEST_DIR");
    let files = vec![
        LoadedFile::read(format!("{here}/../cil/tests/fixture/Fixture.dll")).unwrap(),
        LoadedFile::read(format!("{here}/../cil/tests/consumer/Consumer.dll")).unwrap(),
    ];
    let universe = Universe::new(&files);
    let module = universe.find_assembly(name).unwrap();
    let (text, stats) = fathom_csharp::decompile_module(&universe, module);
    let path = format!("{here}/tests/snapshots/{name}.cs");
    if std::env::var_os("UPDATE_SNAPSHOT").is_some() {
        std::fs::create_dir_all(format!("{here}/tests/snapshots")).unwrap();
        std::fs::write(&path, &text).unwrap();
    }
    let expected = std::fs::read_to_string(&path).expect("snapshot exists");
    for (number, (actual, expected)) in text.lines().zip(expected.lines()).enumerate() {
        assert_eq!(
            actual,
            expected,
            "{name}: first difference on line {}",
            number + 1
        );
    }
    assert_eq!(
        text.lines().count(),
        expected.lines().count(),
        "{name}: line count"
    );
    assert!(stats.methods > 0);
}

#[test]
fn fixture_snapshot() {
    check("Fixture");
}

#[test]
fn consumer_snapshot() {
    check("Consumer");
}

/// The module split into one file per top-level type: every file is a
/// whole C# file (header, its own `using` lines, its namespace), the types'
/// lines are the module's in the same order, and each member's lines start
/// at its declaration.
fn check_types(name: &str) {
    let here = env!("CARGO_MANIFEST_DIR");
    let files = vec![
        LoadedFile::read(format!("{here}/../cil/tests/fixture/Fixture.dll")).unwrap(),
        LoadedFile::read(format!("{here}/../cil/tests/consumer/Consumer.dll")).unwrap(),
    ];
    let universe = Universe::new(&files);
    let module = universe.find_assembly(name).unwrap();
    let (text, _) = fathom_csharp::decompile_module(&universe, module);
    let (types, _) = fathom_csharp::decompile_module_types(&universe, module, None, &|_| true);
    assert!(types.len() > 1, "{name}: {} files", types.len());
    // Lines that are not the file's frame (header, usings, namespace).
    let frame = |line: &str| {
        let t = line.trim();
        t.is_empty()
            || t.starts_with("using ")
            || t.starts_with("namespace ")
            || t.starts_with('#')
            || t.starts_with("// Decompiled by Fathom.")
            || ((t == "{" || t == "}") && !line.starts_with(' '))
    };
    let mut split: Vec<String> = Vec::new();
    let mut checked = 0;
    for file in &types {
        assert_eq!(file.lines[0], "// Decompiled by Fathom.", "{name}");
        assert!(file.lines.iter().any(|l| l == "#pragma warning disable"));
        let opens = file
            .lines
            .iter()
            .map(|l| l.matches('{').count())
            .sum::<usize>();
        let closes = file
            .lines
            .iter()
            .map(|l| l.matches('}').count())
            .sum::<usize>();
        assert_eq!(opens, closes, "{name}: {} braces", file.name);
        for member in &file.members {
            assert!(member.lines.end <= file.lines.len());
            assert!(!member.methods.is_empty());
            // It starts at its first attribute or its declaration.
            let head = file.lines[member.lines.start].trim();
            assert!(
                !head.is_empty() && head != "{" && head != "}",
                "{name}: {} has a member starting with {head:?}",
                file.name
            );
            let first = file.lines[member.lines.clone()]
                .iter()
                .find(|l| !l.trim().is_empty() && !l.trim_start().starts_with('['));
            assert!(first.is_some(), "{name}: {} has an empty member", file.name);
            // A plain method's member starts with its declaration.
            let method = fathom_csharp::decl::method_name(&universe, module, member.methods[0]);
            if member.methods.len() == 1
                && method.chars().all(|c| c.is_alphanumeric() || c == '_')
                && !method.starts_with("__")
                && !["get_", "set_", "add_", "remove_", "op_"]
                    .iter()
                    .any(|p| method.starts_with(p))
            {
                checked += 1;
                assert!(
                    first.unwrap().contains(&format!("{method}("))
                        || first.unwrap().contains(&format!("{method}<")),
                    "{name}: member {method} starts with {:?}",
                    first.unwrap()
                );
            }
        }
        split.extend(file.lines.iter().filter(|l| !frame(l)).cloned());
    }
    assert!(checked > 0, "{name}: {checked} members checked");
    let whole: Vec<String> = text
        .lines()
        .filter(|l| !frame(l))
        .map(str::to_string)
        .collect();
    assert_eq!(split.len(), whole.len(), "{name}: line count");
    for (a, b) in split.iter().zip(&whole) {
        // The same line, give or take how a name is shortened.
        let words = |s: &str| {
            s.split(|c: char| !c.is_alphanumeric() && c != '_')
                .filter(|w| !w.is_empty())
                .last()
                .map(str::to_string)
        };
        assert_eq!(words(a), words(b), "{name}:\n{a}\n{b}");
    }
}

#[test]
fn fixture_types() {
    check_types("Fixture");
}

#[test]
fn consumer_types() {
    check_types("Consumer");
}

fn fixtures() -> Vec<LoadedFile> {
    let here = env!("CARGO_MANIFEST_DIR");
    vec![
        LoadedFile::read(format!("{here}/../cil/tests/fixture/Fixture.dll")).unwrap(),
        LoadedFile::read(format!("{here}/../cil/tests/consumer/Consumer.dll")).unwrap(),
    ]
}

/// The rows of the methods of `module` whose written name `pick` accepts.
fn rows(
    universe: &Universe,
    module: fathom_cil::universe::ModuleId,
    pick: &dyn Fn(&str) -> bool,
) -> Vec<u32> {
    let tables = &universe.module(module).metadata().tables;
    (1..=tables.row_count(fathom_cil::TableId::MethodDef))
        .filter(|&rid| pick(&fathom_csharp::decl::method_name(universe, module, rid)))
        .collect()
}

/// Every method with a body is written once: as a member of its own, or
/// inside the member of the method that makes it (a lambda, a local
/// function, a state machine's methods), so its code is somewhere. That
/// holds when some bodies are left for the caller to fill in (here, every
/// method that makes a lambda or a state machine), whose lambdas are then
/// members of their own.
fn every_body_is_written(name: &str, not_recovered: &dyn Fn(&str) -> bool) {
    let files = fixtures();
    let universe = Universe::new(&files);
    let module = universe.find_assembly(name).unwrap();
    let marked: fathom_cil::det::HashSet<u32> =
        rows(&universe, module, not_recovered).into_iter().collect();
    let (types, _) =
        fathom_csharp::decompile_module_types(&universe, module, Some(marked), &|_| true);
    let mut members = std::collections::HashMap::new();
    let mut inside = std::collections::HashMap::new();
    for file in &types {
        for member in &file.members {
            let text = file.lines[member.lines.clone()].join("\n");
            for &m in &member.methods {
                assert!(
                    members.insert(m, text.clone()).is_none(),
                    "{name}: {m} twice"
                );
            }
            for &m in &member.inside {
                inside.insert(m, member.methods[0]);
            }
        }
    }
    let tables = &universe.module(module).metadata().tables;
    for rid in 1..=tables.row_count(fathom_cil::TableId::MethodDef) {
        let row = fathom_cil::tables::MethodDefRow::read(tables, rid).unwrap();
        let method = fathom_csharp::decl::method_name(&universe, module, rid);
        if row.rva == 0 || members.contains_key(&rid) {
            continue;
        }
        // The plumbing of a generated class that is not written (its
        // lambdas are written in place): constructors.
        let plumbing = ["_ctor", "_cctor", ".ctor", ".cctor"].contains(&method.as_str());
        assert!(
            inside.contains_key(&rid) || plumbing,
            "{name}: {method} ({rid}) is written nowhere"
        );
    }
}

#[test]
fn every_body_is_written_once() {
    let makes = |m: &str| ["Adder", "LaterAsync", "Squares"].contains(&m);
    for name in ["Fixture", "Consumer"] {
        every_body_is_written(name, &|_| false);
        every_body_is_written(name, &makes);
    }
}

/// A lambda whose maker's body is left to the caller (it is pseudocode)
/// is a member of its closure class, with its own body; otherwise it is
/// written inside the method that makes it.
#[test]
fn a_lambda_whose_maker_is_pseudocode_is_a_member() {
    let files = fixtures();
    let universe = Universe::new(&files);
    let module = universe.find_assembly("Fixture").unwrap();
    let adder = rows(&universe, module, &|m| m == "Adder");
    let lambda = rows(&universe, module, &|m| {
        m.contains("Adder") && m.contains("b__")
    });
    assert_eq!((adder.len(), lambda.len()), (1, 1));
    for marked in [false, true] {
        let rows: fathom_cil::det::HashSet<u32> = if marked {
            adder.iter().copied().collect()
        } else {
            Default::default()
        };
        let (types, _) =
            fathom_csharp::decompile_module_types(&universe, module, Some(rows), &|_| true);
        let members: Vec<(&fathom_csharp::Member, String)> = types
            .iter()
            .flat_map(|file| {
                file.members
                    .iter()
                    .map(|m| (m, file.lines[m.lines.clone()].join("\n")))
            })
            .collect();
        let own = members.iter().find(|(m, _)| m.methods == lambda);
        let maker = members.iter().find(|(m, _)| m.methods == adder).unwrap();
        if marked {
            let (_, text) = own.expect("the lambda is a member");
            assert!(
                text.contains("n + this.bias") || text.contains("n + bias"),
                "{text}"
            );
            assert!(maker.1.contains("//@fathom-fallback"), "{}", maker.1);
            assert!(maker.0.inside.is_empty());
        } else {
            assert!(own.is_none(), "the lambda is written in Adder");
            assert_eq!(maker.0.inside, lambda);
            assert!(maker.1.contains("n + bias"), "{}", maker.1);
        }
    }
}
