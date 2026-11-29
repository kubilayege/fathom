//! Imports every method of the checked-in fixture and checks the graphs.
//! `Fixture.ir.txt` is a snapshot of this crate's own output, not an oracle:
//! it makes any change to the lifted form show up as a reviewed diff. Refresh
//! it with `UPDATE_SNAPSHOT=1 cargo test -p fathom-cil --test import`.

use fathom_cil::ir::{CallKind, Condition, Op, RegionKind, StackKind, Terminator};
use fathom_cil::tables::{MethodDefRow, TableId};
use fathom_cil::{Assembly, Importer, Relations};

const FIXTURE: &[u8] = include_bytes!("fixture/Fixture.dll");

fn method_named(assembly: &Assembly, name: &str) -> u32 {
    let tables = &assembly.metadata.tables;
    (1..=tables.row_count(TableId::MethodDef))
        .find(|&rid| {
            let row = MethodDefRow::read(tables, rid).unwrap();
            assembly.metadata.strings.get(row.name.0).unwrap() == name
        })
        .unwrap_or_else(|| panic!("no method {name}"))
}

#[test]
fn every_fixture_method_imports_and_verifies() {
    let assembly = Assembly::parse(FIXTURE).unwrap();
    let relations = Relations::build(&assembly.metadata);
    let importer = Importer::new(&assembly, &relations);
    let tables = &assembly.metadata.tables;
    let mut snapshot = String::new();
    for rid in 1..=tables.row_count(TableId::MethodDef) {
        let row = MethodDefRow::read(tables, rid).unwrap();
        if row.rva == 0 || row.impl_flags & 3 != 0 {
            continue;
        }
        let function = importer
            .import(rid)
            .unwrap_or_else(|e| panic!("method {rid}: {e}"));
        function
            .verify()
            .unwrap_or_else(|e| panic!("method {rid}: {e}"));
        let declared = assembly.method_body(row.rva).unwrap().max_stack;
        assert!(
            function.max_stack <= usize::from(declared),
            "method {rid} exceeds maxstack"
        );
        snapshot.push_str(&function.display());
    }
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixture/Fixture.ir.txt");
    if std::env::var_os("UPDATE_SNAPSHOT").is_some() {
        std::fs::write(path, &snapshot).unwrap();
    }
    let expected = std::fs::read_to_string(path).expect("snapshot exists");
    for (number, (actual, expected)) in snapshot.lines().zip(expected.lines()).enumerate() {
        assert_eq!(
            actual,
            expected,
            "first difference on snapshot line {}",
            number + 1
        );
    }
    assert_eq!(snapshot.lines().count(), expected.lines().count());
}

#[test]
fn guard_has_nested_regions_and_a_filter() {
    let assembly = Assembly::parse(FIXTURE).unwrap();
    let relations = Relations::build(&assembly.metadata);
    let function = Importer::new(&assembly, &relations)
        .import(method_named(&assembly, "Guard"))
        .unwrap();
    let kinds: Vec<_> = function.regions.iter().map(|r| r.kind).collect();
    for kind in [
        RegionKind::Try,
        RegionKind::Filter,
        RegionKind::FilterHandler,
        RegionKind::Catch,
        RegionKind::Finally,
    ] {
        assert!(kinds.contains(&kind), "{kind:?} missing from {kinds:?}");
    }
    let inner_try = function
        .regions
        .iter()
        .position(|r| r.kind == RegionKind::Try && r.start == 0 && r.parent.is_some())
        .unwrap();
    let outer = function.regions[inner_try].parent.unwrap();
    assert_eq!(function.regions[outer.0 as usize].kind, RegionKind::Try);
    // The filter's two paths meet at endfilter with one int32 on the stack.
    let join = function
        .blocks
        .iter()
        .find(|b| matches!(b.terminator, Terminator::EndFilter(_)))
        .unwrap();
    assert_eq!(join.params.len(), 1);
    assert_eq!(function.value(join.params[0]).ty.kind, StackKind::I4);
    // Catch and filter handlers start with the exception object.
    for block in &function.blocks {
        let region = block.region.map(|r| &function.regions[r.0 as usize]);
        if let Some(region) = region.filter(|r| r.start == block.il_start) {
            let expected = matches!(
                region.kind,
                RegionKind::Catch | RegionKind::Filter | RegionKind::FilterHandler
            );
            assert_eq!(
                block.params.len(),
                usize::from(expected),
                "{:?} entry",
                region.kind
            );
        }
    }
}

#[test]
fn switch_vararg_and_generic_calls_are_typed() {
    let assembly = Assembly::parse(FIXTURE).unwrap();
    let relations = Relations::build(&assembly.metadata);
    let importer = Importer::new(&assembly, &relations);

    let dense = importer.import(method_named(&assembly, "Dense")).unwrap();
    assert!(dense.blocks.iter().any(
        |b| matches!(&b.terminator, Terminator::Switch { targets, .. } if targets.len() == 6)
    ));
    // `label = value < 0 ? "negative" : "other"` keeps the out parameter's
    // address on the stack across both arms of the conditional.
    let classify = importer
        .import(method_named(&assembly, "Classify"))
        .unwrap();
    assert!(classify.blocks.iter().any(|b| matches!(
        b.terminator,
        Terminator::Branch {
            condition: Condition::Lt,
            ..
        }
    )));
    let join = classify
        .blocks
        .iter()
        .find(|b| b.params.len() == 2)
        .expect("a join with two stack values");
    assert_eq!(classify.value(join.params[0]).ty.kind, StackKind::ByRef);

    // Sum(__arglist(1, 2, 3)) passes three values to a method declaring none.
    let call_varargs = importer
        .import(method_named(&assembly, "CallVarargs"))
        .unwrap();
    let call = call_varargs.blocks[0]
        .insts
        .iter()
        .find(|i| matches!(i.op, Op::Call { .. }))
        .unwrap();
    assert_eq!(call.args.len(), 3);
    assert_eq!(
        call_varargs.value(call.result.unwrap()).ty.kind,
        StackKind::I4
    );

    // Make<string, List<int>>("x") returns !!1 substituted to List<int>.
    let generic = importer.import(method_named(&assembly, "Generic")).unwrap();
    let call = generic.blocks[0]
        .insts
        .iter()
        .find(|i| {
            matches!(
                i.op,
                Op::Call {
                    kind: CallKind::Call,
                    ..
                }
            )
        })
        .unwrap();
    let ty = &generic.value(call.result.unwrap()).ty;
    assert_eq!(ty.kind, StackKind::Ref);
    assert!(
        ty.sig.as_ref().unwrap().to_string().contains("<i4>"),
        "{ty}"
    );

    // `ref int Cell(...)` returns a managed pointer.
    let cell = importer.import(method_named(&assembly, "Cell")).unwrap();
    assert_eq!(cell.ret.as_ref().unwrap().kind, StackKind::ByRef);
}

#[test]
fn rejects_a_method_without_il() {
    let assembly = Assembly::parse(FIXTURE).unwrap();
    let relations = Relations::build(&assembly.metadata);
    let error = Importer::new(&assembly, &relations)
        .import(method_named(&assembly, "Length"))
        .unwrap_err();
    assert!(error.to_string().contains("no IL body"));
}
