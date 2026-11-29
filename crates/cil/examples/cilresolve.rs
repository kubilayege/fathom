//! Resolves every TypeRef and MemberRef, and reports type facts for every
//! TypeDef, across a set of assemblies. `oracle/ilspy` prints the same form
//! with ILSpy's type system, so the two can be compared line by line.
//!
//!   cilresolve LIST OUT    LIST holds one assembly path per line; every
//!                          listed file is part of the universe, and the dump
//!                          of line N goes to OUT/N.txt

use fathom_cil::{LoadedFile, Universe};
use std::collections::HashMap;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [list, out] = args.as_slice() else {
        eprintln!("usage: cilresolve LIST OUT");
        std::process::exit(2);
    };
    let paths: Vec<String> = std::fs::read_to_string(list)
        .expect("read list")
        .lines()
        .map(String::from)
        .collect();
    let files: Vec<LoadedFile> = paths
        .iter()
        .filter_map(|path| LoadedFile::read(path).ok())
        .collect();
    let started = std::time::Instant::now();
    let universe = Universe::new(&files);
    eprintln!(
        "loaded {} modules in {:.1}s",
        universe.modules().count(),
        started.elapsed().as_secs_f64()
    );
    let by_path: HashMap<_, _> = universe
        .modules()
        .map(|(id, module)| (module.path.clone(), id))
        .collect();
    std::fs::create_dir_all(out).expect("create output folder");
    for (index, path) in paths.iter().enumerate() {
        let text = match by_path.get(std::path::Path::new(path)) {
            Some(&module) => fathom_cil::dump::resolved(&universe, module),
            None => "notloaded\n".into(),
        };
        std::fs::write(format!("{out}/{index}.txt"), text).expect("write dump");
    }
    eprintln!("done in {:.1}s", started.elapsed().as_secs_f64());
}
