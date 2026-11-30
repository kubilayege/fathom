//! Checks against a real IL2CPP build. Point `FATHOM_IL2CPP` at a folder
//! that holds `libil2cpp.so` and `global-metadata.dat` (at any depth):
//!
//!   FATHOM_IL2CPP=/path/to/extracted-apk cargo test -p fathom-il2cpp --release -- --ignored

use fathom_cil::tables::TypeDefRow;
use fathom_cil::{LoadedFile, TableId, Universe};
use std::path::{Path, PathBuf};

fn find(folder: &Path, name: &str) -> Option<PathBuf> {
    for entry in std::fs::read_dir(folder).ok()?.flatten() {
        let path = entry.path();
        if path.is_dir() {
            if let Some(found) = find(&path, name) {
                return Some(found);
            }
        } else if path.file_name().is_some_and(|n| n == name) {
            return Some(path);
        }
    }
    None
}

#[test]
#[ignore = "needs an IL2CPP build in FATHOM_IL2CPP"]
fn every_assembly_reads_back_and_decompiles() {
    let folder = PathBuf::from(std::env::var("FATHOM_IL2CPP").expect("FATHOM_IL2CPP"));
    let library = std::fs::read(find(&folder, "libil2cpp.so").expect("libil2cpp.so")).unwrap();
    let metadata_bytes =
        std::fs::read(find(&folder, "global-metadata.dat").expect("global-metadata.dat")).unwrap();
    let written = fathom_il2cpp::write_assemblies(&library, &metadata_bytes).unwrap();
    let metadata = fathom_il2cpp::metadata::Metadata::parse(&metadata_bytes).unwrap();
    assert_eq!(written.len() as u32, metadata.image_count());

    let files: Vec<LoadedFile> = written
        .iter()
        .map(|w| LoadedFile {
            path: PathBuf::from(&w.name),
            bytes: w.bytes.clone(),
        })
        .collect();
    let universe = Universe::new(&files);
    assert_eq!(
        universe.modules().count(),
        written.len(),
        "every image parses"
    );
    for (image, w) in written.iter().enumerate() {
        let info = metadata.image(image as u32).unwrap();
        let id = universe
            .modules()
            .find(|(_, m)| m.path == Path::new(&w.name))
            .map(|(id, _)| id)
            .unwrap();
        let tables = &universe.module(id).metadata().tables;
        // Every type keeps its name, in the original token order.
        assert_eq!(
            tables.row_count(TableId::TypeDef),
            info.type_count,
            "{}",
            w.name
        );
        for rid in 1..=tables.row_count(TableId::TypeDef) {
            TypeDefRow::read(tables, rid).unwrap();
        }
        // References resolve.
        for rid in 1..=tables.row_count(TableId::TypeRef) {
            let token = fathom_cil::Token::new(TableId::TypeRef, rid);
            assert!(
                universe.resolve_type_token(id, token).is_ok(),
                "{}: TypeRef {rid} does not resolve",
                w.name
            );
        }
    }
    for (id, module) in universe.modules() {
        if module.name.starts_with("Assembly-CSharp") {
            let (text, stats) = fathom_csharp::decompile_module(&universe, id);
            assert!(stats.types > 0 && !text.is_empty());
        }
    }
}
