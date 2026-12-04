//! Lists the public top-level types of assemblies, as `crate::usings`
//! reads them: one line per namespace, its type names (with their arity
//! suffix) after a tab, separated by spaces.
//!
//!   typenames ASSEMBLY_OR_FOLDER... > LIST
//!
//! `src/framework_types.txt` is this list for the assemblies Unity code
//! compiles against (netstandard 2.1 and the UnityEngine modules of Unity
//! 6000.0), which IL2CPP strips from a game's metadata.

use fathom_cil::tables::TypeDefRow;
use fathom_cil::{LoadedFile, TableId, Universe};
use std::collections::{BTreeMap, BTreeSet};

fn main() {
    let mut files = Vec::new();
    for arg in std::env::args().skip(1) {
        let path = std::path::PathBuf::from(&arg);
        let paths: Vec<_> = if path.is_dir() {
            let mut entries: Vec<_> = std::fs::read_dir(&path)
                .expect("read folder")
                .flatten()
                .map(|e| e.path())
                .filter(|p| p.extension().is_some_and(|e| e.eq_ignore_ascii_case("dll")))
                .collect();
            entries.sort();
            entries
        } else {
            vec![path]
        };
        for path in paths {
            if let Ok(file) = LoadedFile::read(&path) {
                files.push(file);
            }
        }
    }
    let universe = Universe::new(&files);
    let mut by_namespace: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (_, module) in universe.modules() {
        let metadata = module.metadata();
        let tables = &metadata.tables;
        for rid in 2..=tables.row_count(TableId::TypeDef) {
            if module.relations.enclosing_type.contains_key(&rid) {
                continue;
            }
            let Ok(row) = TypeDefRow::read(tables, rid) else {
                continue;
            };
            if row.flags & 7 != 1 {
                continue;
            }
            let namespace = metadata.strings.get(row.namespace.0).unwrap_or_default();
            let name = metadata.strings.get(row.name.0).unwrap_or_default();
            if name.contains([' ', '\t']) {
                continue;
            }
            by_namespace.entry(namespace).or_default().insert(name);
        }
    }
    for (namespace, names) in by_namespace {
        println!(
            "{namespace}\t{}",
            names.into_iter().collect::<Vec<_>>().join(" ")
        );
    }
}
