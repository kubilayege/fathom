//! Writes the assemblies of an IL2CPP build and decompiles the chosen ones
//! to C#.
//!
//!   il2cs LIBIL2CPP.so GLOBAL-METADATA.dat OUT_DIR [ASSEMBLY...]
//!
//! The assemblies go to OUT_DIR/dll, the C# of each named assembly (all
//! when none is named) to OUT_DIR/cs.
//!
//! A lifted method whose code does not lift, or that the C# writer cannot
//! write, keeps its signature and gets a body of comments: why, then its
//! native pseudocode with managed names, as `fathom decompile` prints it.
//! FATHOM_CS_MODE picks the C# written:
//!
//!   readable  (default) those bodies as pseudocode, in OUT_DIR/cs
//!   compile   `throw null` stubs instead, which compile, in OUT_DIR/cs
//!   both      the stubs in OUT_DIR/cs and the pseudocode in OUT_DIR/readable

use std::io::Write;
use std::time::Instant;

use fathom_il2cpp::csharp::{self, Files, Lift};

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    Readable,
    Compile,
    Both,
}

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
    // The pseudocode engine runs in worker processes of this program.
    if std::env::args_os()
        .nth(1)
        .is_some_and(|a| a == "--decompile-worker")
    {
        std::process::exit(match binary_inspector::run_cli("il2cs") {
            std::process::ExitCode::SUCCESS => 0,
            _ => 1,
        });
    }
    let mode = match std::env::var("FATHOM_CS_MODE").as_deref() {
        Ok("compile") => Mode::Compile,
        Ok("both") => Mode::Both,
        Ok("readable") | Ok("") | Err(_) => Mode::Readable,
        Ok(other) => {
            eprintln!("FATHOM_CS_MODE must be readable, compile or both, not {other}");
            std::process::exit(2);
        }
    };
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [library, metadata, out, chosen @ ..] = args.as_slice() else {
        eprintln!("usage: il2cs LIBIL2CPP.so GLOBAL-METADATA.dat OUT_DIR [ASSEMBLY...]");
        std::process::exit(2);
    };
    let start = Instant::now();
    let inputs = [
        std::path::PathBuf::from(library),
        std::path::PathBuf::from(metadata),
    ];
    let library = std::fs::read(library).expect("read library");
    let metadata = std::fs::read(metadata).expect("read metadata");
    // FATHOM_LIFT=Name,Name lifts the bodies of those assemblies.
    let lift: Vec<String> = std::env::var("FATHOM_LIFT")
        .map(|v| v.split(',').map(str::to_string).collect())
        .unwrap_or_default();
    let accept = |name: &str| lift.iter().any(|l| l == name);
    let build = csharp::build(
        &library,
        &metadata,
        if lift.is_empty() {
            Lift::Nothing
        } else {
            Lift::Images(&accept)
        },
    )
    .unwrap_or_else(|e| {
        eprintln!("{e}");
        std::process::exit(1);
    });
    if let Some(error) = &build.lift_error {
        eprintln!("not lifted: {error}");
    }
    if let Some(stats) = &build.stats {
        eprintln!(
            "lifted {} methods, {} failed ({} never compiled)",
            stats.lifted,
            stats.failed,
            stats.uncompiled.len()
        );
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
    }
    let out = std::path::Path::new(out);
    std::fs::create_dir_all(out.join("dll")).expect("create dll folder");
    std::fs::create_dir_all(out.join("cs")).expect("create cs folder");
    for w in &build.assemblies {
        std::fs::write(out.join("dll").join(&w.name), &w.bytes).expect("write assembly");
    }
    eprintln!(
        "{} assemblies written in {:.1?}",
        build.assemblies.len(),
        start.elapsed()
    );
    let images = |name: &str| chosen.is_empty() || chosen.iter().any(|c| c == name);
    let written = build.csharp(
        &csharp::Write {
            images: &images,
            stubs: mode != Mode::Readable,
            readable: (mode != Mode::Compile).then_some(Files::Module),
        },
        &mut |requests| {
            let requests: Vec<binary_inspector::PseudocodeRequest> = requests
                .iter()
                .map(|r| binary_inspector::PseudocodeRequest {
                    address: r.address,
                    length: r.length,
                    assembly: r.assembly.clone(),
                    token: r.token,
                })
                .collect();
            binary_inspector::pseudocode(&inputs, &requests).map_err(|e| e.to_string())
        },
    );
    let readable_dir = if mode == Mode::Both {
        out.join("readable")
    } else {
        out.join("cs")
    };
    for module in &written.modules {
        let name = &module.name;
        // The stubs, as the writer writes them on its own: what compiles.
        if let Some((text, stats, took)) = &module.stubs {
            std::fs::write(out.join("cs").join(format!("{name}.cs")), text).expect("write C#");
            eprintln!("{name}: {stats:?} in {took:.1?}");
        }
        if mode == Mode::Readable
            && let Some((stats, took)) = &module.readable_stats
        {
            eprintln!("{name}: {stats:?} in {took:.1?}");
        }
    }
    if mode == Mode::Compile {
        return;
    }
    eprintln!(
        "pseudocode: {} of {} bodies in {:.1?}",
        written.pseudocode_recovered, written.pseudocode_requested, written.pseudocode_elapsed
    );
    std::fs::create_dir_all(&readable_dir).expect("create readable folder");
    for module in &written.modules {
        for file in &module.files {
            std::fs::write(readable_dir.join(format!("{}.cs", module.name)), &file.text)
                .expect("write C#");
        }
    }
}
