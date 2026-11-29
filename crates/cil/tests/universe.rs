//! Resolves the checked-in Consumer.dll against Fixture.dll and compares with
//! ILSpy. `*.resolved.txt` were printed by `oracle/ilspy` with only these two
//! files loaded, so references to the .NET libraries stay unresolved on both
//! sides. Regenerate with `oracle/regenerate-fixture.sh`.

use fathom_cil::ir::{Op, StackKind};
use fathom_cil::tables::{MethodDefRow, TableId};
use fathom_cil::universe::ModuleId;
use fathom_cil::{Importer, LoadedFile, Universe};

fn files() -> Vec<LoadedFile> {
    let here = env!("CARGO_MANIFEST_DIR");
    ["tests/fixture/Fixture.dll", "tests/consumer/Consumer.dll"]
        .iter()
        .map(|path| LoadedFile::read(format!("{here}/{path}")).unwrap())
        .collect()
}

fn module_named(universe: &Universe, name: &str) -> ModuleId {
    universe
        .find_assembly(name)
        .unwrap_or_else(|| panic!("{name} is not loaded"))
}

fn compare(actual: &str, expected: &str, what: &str) {
    for (number, (actual, expected)) in actual.lines().zip(expected.lines()).enumerate() {
        assert_eq!(
            actual,
            expected,
            "{what}: first difference on line {}",
            number + 1
        );
    }
    assert_eq!(
        actual.lines().count(),
        expected.lines().count(),
        "{what}: line count"
    );
}

#[test]
fn resolution_matches_ilspy() {
    let files = files();
    let universe = Universe::new(&files);
    let fixture = fathom_cil::dump::resolved(&universe, module_named(&universe, "Fixture"));
    compare(
        &fixture,
        include_str!("fixture/Fixture.resolved.txt"),
        "Fixture",
    );
    let consumer = fathom_cil::dump::resolved(&universe, module_named(&universe, "Consumer"));
    compare(
        &consumer,
        include_str!("consumer/Consumer.resolved.txt"),
        "Consumer",
    );
    // The comparison is only meaningful if references into Fixture resolve.
    assert!(
        consumer
            .lines()
            .filter(|line| line.contains("Fixture:0x"))
            .count()
            >= 20,
        "{consumer}"
    );
}

#[test]
fn imported_enums_and_structs_get_their_stack_category() {
    let files = files();
    let universe = Universe::new(&files);
    let consumer = module_named(&universe, "Consumer");
    let tables = &universe.module(consumer).metadata().tables;
    let promote = (1..=tables.row_count(TableId::MethodDef))
        .find(|&rid| {
            let row = MethodDefRow::read(tables, rid).unwrap();
            universe
                .module(consumer)
                .metadata()
                .strings
                .get(row.name.0)
                .unwrap()
                == "Promote"
        })
        .unwrap();
    let field_kinds = |importer: Importer| -> Vec<StackKind> {
        let function = importer.import(promote).unwrap();
        function
            .blocks
            .iter()
            .flat_map(|block| &block.insts)
            .filter(|inst| matches!(inst.op, Op::LdFld(_)))
            .map(|inst| function.value(inst.result.unwrap()).ty.kind)
            .collect()
    };
    // `Role` is Fixture.Kind, an enum of ushort, and `Layout.Low` an int.
    let resolved = field_kinds(Importer::in_universe(&universe, consumer));
    assert_eq!(resolved, [StackKind::I4, StackKind::I4, StackKind::I4]);
    // Without the universe, the imported enum is only known as a value type.
    let module = universe.module(consumer);
    let local = field_kinds(Importer::new(&module.assembly, &module.relations));
    assert_eq!(local[0], StackKind::Value);
}
