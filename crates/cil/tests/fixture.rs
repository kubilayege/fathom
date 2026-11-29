//! Compares fathom-cil with System.Reflection.Metadata on a checked-in assembly.
//! `Fixture.expected.txt` was printed by `oracle/` (the .NET reader), so this
//! test needs no .NET at run time. Regenerate both files with
//! `oracle/regenerate-fixture.sh`.

use fathom_cil::{Assembly, TableId, opcodes, sig};

const FIXTURE: &[u8] = include_bytes!("fixture/Fixture.dll");
const EXPECTED: &str = include_str!("fixture/Fixture.expected.txt");

#[test]
fn dump_matches_system_reflection_metadata() {
    let actual = fathom_cil::dump::dump(FIXTURE);
    for (number, (actual, expected)) in actual.lines().zip(EXPECTED.lines()).enumerate() {
        assert_eq!(actual, expected, "first difference on line {}", number + 1);
    }
    assert_eq!(actual.lines().count(), EXPECTED.lines().count());
}

#[test]
fn reads_a_vararg_call_site_and_a_method_body() {
    let assembly = Assembly::parse(FIXTURE).unwrap();
    let metadata = &assembly.metadata;
    let tables = &metadata.tables;
    let call_site = (1..=tables.row_count(TableId::MemberRef))
        .map(|rid| fathom_cil::tables::MemberRefRow::read(tables, rid).unwrap())
        .find(|row| metadata.strings.get(row.name.0).unwrap() == "Sum")
        .expect("the CallVarargs call site");
    let signature = sig::method(metadata.blobs.get(call_site.signature.0).unwrap()).unwrap();
    assert_eq!(signature.required_param_count, 0);
    assert_eq!(signature.params.len(), 3);

    let guard = (1..=tables.row_count(TableId::MethodDef))
        .map(|rid| fathom_cil::tables::MethodDefRow::read(tables, rid).unwrap())
        .find(|row| metadata.strings.get(row.name.0).unwrap() == "Guard")
        .unwrap();
    let body = assembly.method_body(guard.rva).unwrap();
    let kinds: Vec<_> = body.clauses.iter().map(|clause| clause.kind()).collect();
    use fathom_cil::ClauseKind::*;
    assert_eq!(kinds, [Filter, Catch, Finally]);
    let instructions = opcodes::decode(body.code).unwrap();
    assert!(instructions.iter().any(|i| i.opcode.name == "endfilter"));
    assert_eq!(instructions.last().unwrap().opcode.name, "ret");
}

#[test]
fn rejects_files_that_are_not_managed_assemblies() {
    assert_eq!(fathom_cil::dump::dump(b"not a pe file"), "notpe\n");
    let mut truncated = FIXTURE.to_vec();
    truncated.truncate(1024);
    assert!(Assembly::parse(&truncated).is_err());
}
