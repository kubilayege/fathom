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
