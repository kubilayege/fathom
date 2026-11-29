//! Decompiles one assembly to a single C# file.
//!
//!   csdecompile ASSEMBLY OUT.cs [REFERENCE_FOLDER...]
//!
//! Every .dll in the reference folders joins the universe so references
//! resolve. Prints a summary and the reasons methods were left unsupported.

use fathom_cil::{LoadedFile, Universe};

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [input, output, references @ ..] = args.as_slice() else {
        eprintln!("usage: csdecompile ASSEMBLY OUT.cs [REFERENCE_FOLDER...]");
        std::process::exit(2);
    };
    let mut files = vec![LoadedFile::read(input).expect("read assembly")];
    for folder in references {
        let mut entries: Vec<_> = std::fs::read_dir(folder)
            .expect("read folder")
            .flatten()
            .map(|e| e.path())
            .collect();
        entries.sort();
        for path in entries {
            if path
                .extension()
                .is_some_and(|e| e.eq_ignore_ascii_case("dll"))
                && let Ok(file) = LoadedFile::read(&path)
            {
                files.push(file);
            }
        }
    }
    let universe = Universe::new(&files);
    let module = universe
        .modules()
        .find(|(_, m)| m.path == std::path::Path::new(input))
        .map(|(id, _)| id)
        .expect("the input is a managed assembly");
    let (text, stats) = fathom_csharp::decompile_module(&universe, module);
    std::fs::write(output, text).expect("write output");
    eprintln!(
        "types {}  method bodies {}  unsupported {}  left with gotos {}",
        stats.types,
        stats.methods,
        stats.unsupported_count(),
        stats.goto_methods
    );
    for line in &stats.unsupported_methods {
        eprintln!("  {line}");
    }
}
