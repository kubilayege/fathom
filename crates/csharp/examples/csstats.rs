//! Decompiles every assembly in LIST within one universe and reports how many
//! method bodies were written and why the rest were not.
//!
//!   csstats LIST [OUT_DIR]   OUT_DIR, when given, receives N.cs per line

use fathom_cil::{LoadedFile, Universe};
use std::collections::BTreeMap;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let list = args.first().expect("csstats LIST [OUT_DIR]");
    let paths: Vec<String> = std::fs::read_to_string(list)
        .expect("read list")
        .lines()
        .map(String::from)
        .collect();
    let files: Vec<LoadedFile> = paths
        .iter()
        .filter_map(|p| LoadedFile::read(p).ok())
        .collect();
    let universe = Universe::new(&files);
    let started = std::time::Instant::now();
    let (mut methods, mut types, mut goto_methods) = (0, 0, 0);
    let mut reasons: BTreeMap<String, usize> = BTreeMap::new();
    for (index, (id, module)) in universe.modules().enumerate() {
        let (text, stats) = fathom_csharp::decompile_module(&universe, id);
        methods += stats.methods;
        types += stats.types;
        goto_methods += stats.goto_methods;
        for (reason, count) in stats.unsupported {
            *reasons.entry(reason).or_default() += count;
        }
        if let Some(out) = args.get(1) {
            std::fs::create_dir_all(out).expect("create output folder");
            let name = module
                .path
                .file_stem()
                .map(|s| s.to_string_lossy().into_owned())
                .unwrap_or_default();
            std::fs::write(format!("{out}/{index}-{name}.cs"), text).expect("write");
        }
    }
    let unsupported: usize = reasons.values().sum();
    println!(
        "modules {}  types {types}  method bodies {methods}  unsupported {unsupported} ({:.2}%)  time {:.1}s",
        universe.modules().count(),
        100.0 * unsupported as f64 / methods.max(1) as f64,
        started.elapsed().as_secs_f64()
    );
    let mut sorted: Vec<_> = reasons.into_iter().collect();
    sorted.sort_by_key(|entry| std::cmp::Reverse(entry.1));
    println!(
        "  bodies with an irreducible region left as gotos: {goto_methods} ({:.2}%)",
        100.0 * goto_methods as f64 / methods.max(1) as f64
    );
    for (reason, count) in sorted.iter().take(20) {
        println!(
            "  {count:8}  {}",
            reason.chars().take(110).collect::<String>()
        );
    }
}
