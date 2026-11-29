//! Imports every IL method body of many assemblies and reports how it went.
//!
//!   cilimport LIST [FAILURES]   LIST holds one assembly path per line
//!   cilimport FILE METHOD_RID   print one method's graph
//!   cilimport --world LIST [--local]
//!                               import with every listed assembly loaded in one
//!                               universe, so types resolve across assemblies;
//!                               --local imports the same set without it
//!
//! For each method it checks the graph's invariants and that the deepest stack
//! the import computed never exceeds the `maxstack` the compiler declared.
//! FAILURES, when given, receives one `path<TAB>token<TAB>error` line per
//! method that did not import.

use fathom_cil::ir::StackKind;
use fathom_cil::sig::TypeSig;
use fathom_cil::tables::{MethodDefRow, TableId};
use fathom_cil::{Assembly, Importer, LoadedFile, Relations, Universe};
use std::collections::BTreeMap;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

#[derive(Default)]
struct Stats {
    assemblies: usize,
    methods: usize,
    imported: usize,
    failures: BTreeMap<String, usize>,
    invariant_failures: usize,
    stack_over_declared: usize,
    stack_equal_declared: usize,
    fat_bodies: usize,
    blocks: usize,
    values: usize,
    unknown_values: usize,
    unknown_generic: usize,
    with_unreachable: usize,
    diagnostics: BTreeMap<String, usize>,
    failure_lines: Vec<String>,
    over_lines: Vec<String>,
}

fn normalize(message: &str) -> String {
    let mut out = String::new();
    let mut digits = false;
    for c in message.chars() {
        if c.is_ascii_hexdigit() && (digits || c.is_ascii_digit()) {
            if !digits {
                out.push('N');
            }
            digits = true;
        } else {
            digits = false;
            out.push(c);
        }
    }
    out
}

fn import_assembly(path: &str, stats: &mut Stats) {
    let Ok(data) = std::fs::read(path) else {
        return;
    };
    let Ok(assembly) = Assembly::parse(&data) else {
        return;
    };
    let relations = Relations::build(&assembly.metadata);
    import_module(
        path,
        &assembly,
        &Importer::new(&assembly, &relations),
        stats,
    );
}

fn is_generic(sig: &TypeSig) -> bool {
    match sig {
        TypeSig::Var(_) | TypeSig::MVar(_) => true,
        TypeSig::Modified { ty, .. } | TypeSig::Pinned(ty) => is_generic(ty),
        _ => false,
    }
}

fn import_module(path: &str, assembly: &Assembly, importer: &Importer, stats: &mut Stats) {
    stats.assemblies += 1;
    let tables = &assembly.metadata.tables;
    for rid in 1..=tables.row_count(TableId::MethodDef) {
        let Ok(row) = MethodDefRow::read(tables, rid) else {
            continue;
        };
        if row.rva == 0 || row.impl_flags & 3 != 0 {
            continue;
        }
        let Ok(body) = assembly.method_body(row.rva) else {
            continue;
        };
        stats.methods += 1;
        match importer.import(rid) {
            Ok(function) => {
                stats.imported += 1;
                if let Err(error) = function.verify() {
                    stats.invariant_failures += 1;
                    stats.failure_lines.push(format!(
                        "{path}\t{:#010x}\tINVARIANT {error}",
                        function.method.0
                    ));
                }
                let declared = usize::from(body.max_stack);
                if function.max_stack > declared {
                    stats.stack_over_declared += 1;
                    stats.over_lines.push(format!(
                        "{path}\t{:#010x}\tcomputed {} > declared {declared}",
                        function.method.0, function.max_stack
                    ));
                } else if function.max_stack == declared && body.fat {
                    stats.stack_equal_declared += 1;
                }
                if body.fat {
                    stats.fat_bodies += 1;
                }
                stats.blocks += function.blocks.len();
                stats.values += function.values.len();
                for value in &function.values {
                    if value.ty.kind == StackKind::Unknown {
                        stats.unknown_values += 1;
                        if value.ty.sig.as_ref().is_some_and(is_generic) {
                            stats.unknown_generic += 1;
                        }
                    }
                }
                if function.unreachable_bytes > 0 {
                    stats.with_unreachable += 1;
                }
                for diagnostic in &function.diagnostics {
                    *stats
                        .diagnostics
                        .entry(normalize(&diagnostic.message))
                        .or_default() += 1;
                }
            }
            Err(error) => {
                let reason = if body.code == [0x2a] {
                    "invalid IL: a non-void stub body that is only `ret`".to_string()
                } else {
                    normalize(&error.to_string())
                };
                *stats.failures.entry(reason).or_default() += 1;
                stats
                    .failure_lines
                    .push(format!("{path}\t{:#010x}\t{error}", 0x0600_0000 | rid));
            }
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if let [path, rid] = args.as_slice() {
        let rid = match rid.strip_prefix("0x") {
            Some(hex) => u32::from_str_radix(hex, 16)
                .ok()
                .map(|token| token & 0xff_ffff),
            None => rid.parse().ok(),
        };
        if let Some(rid) = rid {
            let data = std::fs::read(path).expect("read assembly");
            let assembly = Assembly::parse(&data).expect("parse assembly");
            let relations = Relations::build(&assembly.metadata);
            match Importer::new(&assembly, &relations).import(rid) {
                Ok(function) => {
                    print!("{}", function.display());
                    if let Err(error) = function.verify() {
                        println!("INVARIANT {error}");
                    }
                }
                Err(error) => println!("ERR {error}"),
            }
            return;
        }
    }
    if args.first().map(String::as_str) == Some("--world") {
        let list = args.get(1).expect("cilimport --world LIST [--local]");
        let local = args.get(2).map(String::as_str) == Some("--local");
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
        let mut stats = Stats::default();
        for (id, module) in universe.modules() {
            let path = module.path.to_string_lossy().into_owned();
            let importer = if local {
                Importer::new(&module.assembly, &module.relations)
            } else {
                Importer::in_universe(&universe, id)
            };
            import_module(&path, &module.assembly, &importer, &mut stats);
        }
        report(&stats, started.elapsed(), None);
        return;
    }
    let Some(list) = args.first() else {
        eprintln!("usage: cilimport LIST [FAILURES] | cilimport FILE METHOD_RID");
        std::process::exit(2);
    };
    let paths: Vec<String> = std::fs::read_to_string(list)
        .expect("read list")
        .lines()
        .map(String::from)
        .collect();
    let next = AtomicUsize::new(0);
    let total = Mutex::new(Stats::default());
    let started = std::time::Instant::now();
    let workers = std::thread::available_parallelism().map_or(4, |n| n.get());
    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                let mut stats = Stats::default();
                loop {
                    let index = next.fetch_add(1, Ordering::Relaxed);
                    let Some(path) = paths.get(index) else { break };
                    import_assembly(path, &mut stats);
                }
                let mut total = total.lock().unwrap();
                total.assemblies += stats.assemblies;
                total.methods += stats.methods;
                total.imported += stats.imported;
                total.invariant_failures += stats.invariant_failures;
                total.stack_over_declared += stats.stack_over_declared;
                total.stack_equal_declared += stats.stack_equal_declared;
                total.fat_bodies += stats.fat_bodies;
                total.blocks += stats.blocks;
                total.values += stats.values;
                total.unknown_values += stats.unknown_values;
                total.unknown_generic += stats.unknown_generic;
                total.with_unreachable += stats.with_unreachable;
                for (key, count) in stats.failures {
                    *total.failures.entry(key).or_default() += count;
                }
                for (key, count) in stats.diagnostics {
                    *total.diagnostics.entry(key).or_default() += count;
                }
                total.failure_lines.extend(stats.failure_lines);
                total.over_lines.extend(stats.over_lines);
            });
        }
    });
    let stats = total.into_inner().unwrap();
    report(&stats, started.elapsed(), args.get(1));
}

fn report(stats: &Stats, elapsed: std::time::Duration, failures_out: Option<&String>) {
    println!(
        "assemblies {}  methods with IL {}  imported {}  failed {}",
        stats.assemblies,
        stats.methods,
        stats.imported,
        stats.methods - stats.imported
    );
    println!(
        "invariant failures {}  computed stack > declared maxstack {}  equal in fat headers {} of {}",
        stats.invariant_failures,
        stats.stack_over_declared,
        stats.stack_equal_declared,
        stats.fat_bodies
    );
    println!(
        "blocks {}  values {}  unknown-category values {} ({} of them generic parameters)",
        stats.blocks, stats.values, stats.unknown_values, stats.unknown_generic
    );
    println!(
        "methods with unreachable IL {}  time {:.1}s",
        stats.with_unreachable,
        elapsed.as_secs_f64()
    );
    let mut failures: Vec<_> = stats.failures.iter().collect();
    failures.sort_by_key(|entry| std::cmp::Reverse(*entry.1));
    println!("failures by reason:");
    for (reason, count) in failures.iter().take(25) {
        println!("  {count:9}  {reason}");
    }
    let mut diagnostics: Vec<_> = stats.diagnostics.iter().collect();
    diagnostics.sort_by_key(|entry| std::cmp::Reverse(*entry.1));
    println!("notes by kind:");
    for (reason, count) in diagnostics.iter().take(10) {
        println!("  {count:9}  {reason}");
    }
    if let Some(out) = failures_out {
        let mut lines = stats.failure_lines.clone();
        lines.extend(stats.over_lines.iter().cloned());
        lines.sort();
        std::fs::write(out, lines.join("\n") + "\n").expect("write failures");
    }
}
