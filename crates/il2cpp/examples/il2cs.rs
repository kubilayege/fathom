//! Writes the assemblies of an IL2CPP build and decompiles the chosen ones
//! to C#.
//!
//!   il2cs LIBIL2CPP.so GLOBAL-METADATA.dat OUT_DIR [ASSEMBLY...]
//!
//! The assemblies go to OUT_DIR/dll, the C# of each named assembly (all
//! when none is named) to OUT_DIR/cs.

use fathom_cil::{LoadedFile, Universe};
use std::io::Write;
use std::time::Instant;

fn write_json_str(out: &mut String, s: &str) {
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = std::fmt::Write::write_fmt(out, format_args!("\\u{:04x}", c as u32));
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

fn write_failures_jsonl(path: &str, failures: &[fathom_il2cpp::lift::Failure]) {
    if let Some(parent) = std::path::Path::new(path).parent()
        && !parent.as_os_str().is_empty()
    {
        std::fs::create_dir_all(parent).expect("create failures directory");
    }
    let file = std::fs::File::create(path).expect("create failures file");
    let mut writer = std::io::BufWriter::new(file);
    let mut line = String::new();
    for f in failures {
        line.clear();
        line.push_str("{\"assembly\":");
        write_json_str(&mut line, &f.assembly);
        line.push_str(",\"type\":");
        write_json_str(&mut line, &f.type_name);
        line.push_str(",\"method\":");
        write_json_str(&mut line, &f.method);
        line.push_str(",\"signature\":");
        write_json_str(&mut line, &f.signature);
        let _ = std::fmt::Write::write_fmt(&mut line, format_args!(",\"token\":{}", f.token));
        match f.address {
            Some(addr) => {
                let _ = std::fmt::Write::write_fmt(&mut line, format_args!(",\"address\":{addr}"));
            }
            None => line.push_str(",\"address\":null"),
        }
        let _ = std::fmt::Write::write_fmt(
            &mut line,
            format_args!(",\"code_size\":{},\"reason\":", f.code_size),
        );
        write_json_str(&mut line, &f.reason);
        line.push_str("}\n");
        writer
            .write_all(line.as_bytes())
            .expect("write failure record");
    }
    writer.flush().expect("flush failures file");
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [library, metadata, out, chosen @ ..] = args.as_slice() else {
        eprintln!("usage: il2cs LIBIL2CPP.so GLOBAL-METADATA.dat OUT_DIR [ASSEMBLY...]");
        std::process::exit(2);
    };
    let start = Instant::now();
    let library = std::fs::read(library).expect("read library");
    let metadata = std::fs::read(metadata).expect("read metadata");
    // FATHOM_LIFT=Name,Name lifts the bodies of those assemblies.
    let lift: Vec<String> = std::env::var("FATHOM_LIFT")
        .map(|v| v.split(',').map(str::to_string).collect())
        .unwrap_or_default();
    let written = if lift.is_empty() {
        fathom_il2cpp::write_assemblies(&library, &metadata)
    } else {
        fathom_il2cpp::write_assemblies_lifted(&library, &metadata, &|name| {
            lift.iter().any(|l| l == name)
        })
        .map(|(written, stats)| {
            eprintln!("lifted {} methods, {} failed", stats.lifted, stats.failed);
            let mut reasons: Vec<_> = stats.reasons.iter().collect();
            reasons.sort_by(|a, b| b.1.cmp(a.1));
            for (reason, count) in reasons.iter().take(25) {
                eprintln!("  {count:5} {reason}");
            }
            for (kind, (count, time)) in &stats.analyses {
                eprintln!("analyses {kind}: {count} in {time:.1?}");
            }
            if let Ok(path) = std::env::var("FATHOM_LIFT_FAILURES")
                && !path.is_empty()
            {
                write_failures_jsonl(&path, &stats.failures);
            }
            written
        })
    }
    .unwrap_or_else(|e| {
        eprintln!("{e}");
        std::process::exit(1);
    });
    let out = std::path::Path::new(out);
    std::fs::create_dir_all(out.join("dll")).expect("create dll folder");
    std::fs::create_dir_all(out.join("cs")).expect("create cs folder");
    let mut files = Vec::new();
    for w in &written {
        let path = out.join("dll").join(&w.name);
        std::fs::write(&path, &w.bytes).expect("write assembly");
        files.push(LoadedFile {
            path,
            bytes: w.bytes.clone(),
        });
    }
    eprintln!(
        "{} assemblies written in {:.1?}",
        written.len(),
        start.elapsed()
    );
    let universe = Universe::new(&files);
    for (id, module) in universe.modules() {
        let name = module
            .path
            .file_stem()
            .unwrap()
            .to_string_lossy()
            .to_string();
        if !chosen.is_empty() && !chosen.contains(&name) {
            continue;
        }
        let begin = Instant::now();
        let (text, stats) = fathom_csharp::decompile_module(&universe, id);
        std::fs::write(out.join("cs").join(format!("{name}.cs")), text).expect("write C#");
        eprintln!("{name}: {stats:?} in {:.1?}", begin.elapsed());
    }
}
