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

use fathom_cil::det::{HashMap, HashSet};
use fathom_cil::{LoadedFile, Universe};
use std::io::Write;
use std::time::Instant;

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    Readable,
    Compile,
    Both,
}

/// A body of `decompile_module_marked`'s output to replace.
struct Marked {
    module: String,
    rid: u32,
    /// The writer's reason, or empty for a method whose code did not lift.
    reason: String,
}

/// The marked bodies of `text`, in order.
fn marked(module: &str, text: &str) -> Vec<Marked> {
    text.lines()
        .filter_map(|line| {
            let rest = line
                .trim_start()
                .strip_prefix(fathom_csharp::FALLBACK_MARK)?;
            let (token, reason) = rest.split_once(' ').unwrap_or((rest, ""));
            Some(Marked {
                module: module.to_string(),
                rid: u32::from_str_radix(token, 16).ok()? & 0x00ff_ffff,
                reason: reason.to_string(),
            })
        })
        .collect()
}

/// The C# text with every marked body replaced by `bodies`, in order.
fn readable(text: &str, bodies: &mut impl Iterator<Item = String>) -> String {
    let mut out = String::with_capacity(text.len());
    let mut inside = false;
    for line in text.lines() {
        let trimmed = line.trim_start();
        let indent = &line[..line.len() - trimmed.len()];
        if trimmed.starts_with(fathom_csharp::FALLBACK_MARK) {
            inside = true;
            // The marker sits at the braces' depth; the body one deeper.
            for body_line in bodies.next().unwrap_or_default().lines() {
                if !body_line.is_empty() {
                    out.push_str(indent);
                    out.push_str("    ");
                    out.push_str(body_line);
                }
                out.push('\n');
            }
            continue;
        }
        if trimmed == fathom_csharp::FALLBACK_END {
            inside = false;
            continue;
        }
        if inside {
            continue;
        }
        // In lifted code, `throw null` only ends a path after code that
        // never returns (a throw of null fails the method instead): IL
        // needs it, a reader does not.
        if trimmed == "throw (global::System.Exception)(null);" {
            out.push_str(indent);
            out.push_str("// fathom: not reached (the code before it never returns)\n");
            continue;
        }
        out.push_str(line);
        out.push('\n');
    }
    out
}

/// A body of comments: why the method is not lifted, then its pseudocode.
fn fallback_body(reason: &str, pseudocode: &Result<String, String>) -> String {
    let mut body = format!("// fathom: not lifted: {}\n", reason.replace('\n', " "));
    match pseudocode {
        Ok(code) => {
            body.push_str("/*\n");
            // A `*/` in the code would end the comment early.
            body.push_str(&code.trim_end().replace("*/", "*\\/"));
            body.push_str("\n*/\n");
        }
        Err(why) => {
            body.push_str(&format!(
                "// fathom: no pseudocode: {}\n",
                why.replace('\n', " ")
            ));
        }
    }
    body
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
    // Methods whose code did not lift: by (assembly, method row), the
    // reason and the native body tried, with its length.
    let mut not_lifted: HashMap<(String, u32), (String, Option<(u64, u64)>)> = HashMap::default();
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
            for f in stats.failures.iter().chain(&stats.uncompiled) {
                not_lifted.insert(
                    (f.assembly.clone(), f.token & 0x00ff_ffff),
                    (f.reason.clone(), f.address.map(|a| (a, f.code_size))),
                );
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
    let mut texts: Vec<(String, String)> = Vec::new();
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
        // The stubs, as the writer writes them on its own: what compiles.
        if mode != Mode::Readable {
            let (text, stats) = fathom_csharp::decompile_module(&universe, id);
            std::fs::write(out.join("cs").join(format!("{name}.cs")), text).expect("write C#");
            eprintln!("{name}: {stats:?} in {:.1?}", begin.elapsed());
        }
        if mode == Mode::Compile {
            continue;
        }
        // The readable text: with the bodies to replace marked (a lambda
        // or local function whose code did not lift then stays a method).
        let begin = Instant::now();
        let rows: HashSet<u32> = not_lifted
            .keys()
            .filter(|(assembly, _)| *assembly == name)
            .map(|&(_, rid)| rid)
            .collect();
        let (text, stats) = fathom_csharp::decompile_module_marked(&universe, id, rows);
        if mode == Mode::Readable {
            eprintln!("{name}: {stats:?} in {:.1?}", begin.elapsed());
        }
        texts.push((name, text));
    }
    if mode == Mode::Compile {
        return;
    }
    let cs = out.join("cs");
    // Every marked body's pseudocode, from one run of the engine.
    let begin = Instant::now();
    let bodies: Vec<Marked> = texts
        .iter()
        .flat_map(|(name, text)| marked(name, text))
        .collect();
    // A generic definition the build never compiled has none.
    let has_code: Vec<bool> = bodies
        .iter()
        .map(|b| {
            not_lifted
                .get(&(b.module.clone(), b.rid))
                .is_none_or(|(reason, _)| reason != fathom_il2cpp::lift::NO_CODE)
        })
        .collect();
    let compiled: Vec<&Marked> = bodies
        .iter()
        .zip(&has_code)
        .filter_map(|(b, &code)| code.then_some(b))
        .collect();
    let requests: Vec<binary_inspector::PseudocodeRequest> = compiled
        .iter()
        .map(|b| {
            let body = not_lifted
                .get(&(b.module.clone(), b.rid))
                .and_then(|&(_, body)| body);
            binary_inspector::PseudocodeRequest {
                address: body.map(|(address, _)| address),
                length: body.map(|(_, length)| length).filter(|&l| l > 0),
                assembly: b.module.clone(),
                token: 0x0600_0000 | b.rid,
            }
        })
        .collect();
    let mut found = if requests.is_empty() {
        Vec::new()
    } else {
        binary_inspector::pseudocode(&inputs, &requests).unwrap_or_else(|e| {
            let why = format!("the pseudocode engine failed: {e}");
            requests.iter().map(|_| Err(why.clone())).collect()
        })
    }
    .into_iter();
    let pseudocode: Vec<Result<String, String>> = has_code
        .iter()
        .map(|&code| {
            if code {
                found.next().unwrap_or_else(|| Err("no pseudocode".into()))
            } else {
                Err("the build has no code for it".into())
            }
        })
        .collect();
    let recovered = pseudocode.iter().filter(|p| p.is_ok()).count();
    eprintln!(
        "pseudocode: {recovered} of {} bodies in {:.1?}",
        requests.len(),
        begin.elapsed()
    );
    let mut replacements = bodies.iter().zip(&pseudocode).map(|(b, code)| {
        let reason = match not_lifted.get(&(b.module.clone(), b.rid)) {
            Some((reason, _)) => reason.clone(),
            None => format!("the C# writer cannot write it: {}", b.reason),
        };
        fallback_body(&reason, code)
    });
    let readable_dir = if mode == Mode::Both {
        let dir = out.join("readable");
        std::fs::create_dir_all(&dir).expect("create readable folder");
        dir
    } else {
        cs.clone()
    };
    for (name, text) in &texts {
        std::fs::write(
            readable_dir.join(format!("{name}.cs")),
            readable(text, &mut replacements),
        )
        .expect("write C#");
    }
}
