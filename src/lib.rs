mod deep;
mod deep_control_flow;
mod deep_elf;
mod deep_flow;
mod deep_il2cpp_dispatch;
mod deep_il2cpp_helpers;
mod deep_il2cpp_metadata;
mod deep_memory;
mod deep_parameters;
mod deep_pool;
mod deep_print;
mod deep_types;
mod fathom;
mod fathom_cs;
mod fathom_decompile;
mod fathom_diff;
mod il2cpp_image;
mod il2cpp_index;
mod il2cpp_meta;
mod inspect;
pub use fathom_decompile::{PseudocodeRequest, pseudocode};
mod fathom_input;
mod symbol_binary;
mod symbolicate;

use std::env;
use std::fs::File;
use std::io::{self, BufWriter, Read, Write};
use std::num::NonZeroUsize;
use std::path::Path;
use std::process::ExitCode;

const GAME_HELP: &str = "Usage:
  PROGRAM decompile INPUT... [-o DIR] [options]
  PROGRAM info INPUT... [options]
  PROGRAM methods INPUT... [options]
  PROGRAM types INPUT... [options]
  PROGRAM diff OLD NEW [--stat] [options]
  PROGRAM symbol-index INPUT... [-o FILE] [options]
  PROGRAM symbolicate --index FILE --address ADDR [options]

Decompile a Unity IL2CPP game to C#, list what it holds, or
build a reusable method index to symbolicate IL2CPP crash addresses.
INPUT is an APK (the base plus its arm64 split), an AAB, a folder or XAPK/APKS
bundle of them, an iOS IPA/.app/.xcarchive, or libil2cpp.so/UnityFramework
together with its global-metadata.dat.

decompile writes one C# file per type under DIR/cs, every method as a row of
DIR/methods.jsonl and a DIR/summary.json. Each method is lifted from its ARM
code, or its pseudocode stands in a comment where it does not lift. With
--pseudocode it writes one pseudocode listing per type under DIR/code instead,
which is faster. With --type or --method and no -o it prints the selected
methods. Without options it takes the studio's own code: every assembly except
the runtime and the engine, minus bundled libraries.

diff compares two builds of a game, OLD first (one path each), and prints the
types, fields and methods that changed as a unified diff of their C#.

Use `PROGRAM symbol-index --help` and `PROGRAM symbolicate --help` for crash
symbolication options.
";

const BINARY_HELP: &str = "
Binary-level commands:
  PROGRAM sections FILE
  PROGRAM disasm FILE SECTION [--max-bytes N]
  PROGRAM functions FILE
  PROGRAM decompile FILE VIRTUAL_ADDRESS
  PROGRAM decompile-offset FILE FILE_OFFSET NAME [RETURN_TYPE] [--length N] [--il2cpp-metadata FILE]
  PROGRAM decompile-map FILE METHODS.tsv [--il2cpp-metadata FILE]

These read 64-bit little-endian ELF, Mach-O, and PE for AArch64 and x86-64.
Sections are emitted as JSON and disassembly as JSON Lines.
Select a Mach-O section by name or by SEGMENT,SECTION.
For AArch64, N must be a positive multiple of 4.
Pseudocode and function listings support AArch64 ELF.";

fn help(program: &str) -> String {
    format!("{GAME_HELP}\n{}\n{BINARY_HELP}", fathom::OPTIONS_HELP).replace("PROGRAM", program)
}

const MAX_FILE_BYTES: u64 = 512 * 1024 * 1024;

/// Run the command line for the binary named `program` and report its exit status.
pub fn run_cli(program: &'static str) -> ExitCode {
    let mut out = BufWriter::new(io::stdout().lock());
    match run(program, &mut out).and_then(|()| out.flush().map_err(Into::into)) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) if is_broken_pipe(error.as_ref()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("{program}: {error}");
            ExitCode::FAILURE
        }
    }
}

fn is_broken_pipe(error: &(dyn std::error::Error + 'static)) -> bool {
    let kind = error
        .downcast_ref::<io::Error>()
        .map(io::Error::kind)
        .or_else(|| error.downcast_ref::<serde_json::Error>()?.io_error_kind());
    kind == Some(io::ErrorKind::BrokenPipe)
}

fn run(program: &'static str, out: &mut impl Write) -> inspect::Result<()> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    let command = args.first().and_then(|command| command.to_str());
    // `decompile FILE ADDRESS` stays the single-function form.
    let function_form = args.len() == 3
        && args[2]
            .to_str()
            .is_some_and(|address| deep::number(address).is_ok());
    let game = |action: fn(&fathom::Options, &mut dyn Write) -> inspect::Result<()>,
                out: &mut dyn Write| {
        action(&fathom::parse_options(args[1..].iter().cloned())?, out)
    };
    match command {
        Some("--help" | "-h" | "help") if args.len() == 1 => {
            writeln!(out, "{}", help(program))?;
            Ok(())
        }
        Some("--version" | "-V") if args.len() == 1 => {
            writeln!(out, "{program} {}", env!("CARGO_PKG_VERSION"))?;
            Ok(())
        }
        Some("decompile") if !function_form => game(
            |options, out| {
                if options.pseudocode {
                    fathom_decompile::run(options, out)
                } else {
                    fathom_cs::run(options, out)
                }
            },
            out,
        ),
        Some("info") => game(|options, out| fathom::info(options, out), out),
        Some("methods") => game(|options, out| fathom::methods(options, out), out),
        Some("types") => game(|options, out| fathom::types(options, out), out),
        Some("diff") => game(|options, out| fathom_diff::run(options, out), out),
        Some("symbol-index") => symbolicate::index_command(program, args[1..].iter().cloned(), out),
        Some("symbolicate") => {
            symbolicate::symbolicate_command(program, args[1..].iter().cloned(), out)
        }
        _ => binary_command(program, args.into_iter(), out),
    }
}

fn binary_command(
    program: &str,
    mut args: impl ExactSizeIterator<Item = std::ffi::OsString>,
    out: &mut impl Write,
) -> inspect::Result<()> {
    let usage = || help(program);
    let command = args.next();
    match command.as_deref().and_then(|command| command.to_str()) {
        Some("sections") if args.len() == 1 => {
            let input = read_input(Path::new(&args.next().expect("one file argument")))?;
            inspect::Binary::parse(&input)?.write_sections(out)?;
        }
        Some("disasm") if args.len() == 2 || args.len() == 4 => {
            let path = args.next().expect("one file argument");
            let section = args
                .next()
                .expect("one section argument")
                .into_string()
                .map_err(|_| "section selector must be UTF-8")?;
            let max_bytes = match args.next().as_deref().and_then(|flag| flag.to_str()) {
                None if args.len() == 0 => None,
                Some("--max-bytes") => Some(
                    args.next()
                        .and_then(|size| size.to_str()?.parse::<NonZeroUsize>().ok())
                        .ok_or("--max-bytes requires a positive integer")?,
                ),
                _ => return Err(usage().into()),
            };
            let input = read_input(Path::new(&path))?;
            inspect::Binary::parse(&input)?.disassemble(&section, max_bytes, out)?;
        }
        Some("functions") if args.len() == 1 => {
            let path = args.next().expect("one file argument");
            deep::write_functions(&read_input(Path::new(&path))?, out)?;
        }
        Some("decompile") if args.len() == 2 => {
            let path = args.next().expect("one file argument");
            let address = text_arg(args.next(), "virtual address")?;
            deep::decompile(read_input(Path::new(&path))?, deep::number(&address)?, out)?;
        }
        Some("decompile-offset") if (3..=8).contains(&args.len()) => {
            let path = args.next().expect("one file argument");
            let offset = text_arg(args.next(), "file offset")?;
            let name = text_arg(args.next(), "method name")?;
            let mut next = args.next();
            let return_type = if next
                .as_ref()
                .is_some_and(|value| !value.as_encoded_bytes().starts_with(b"--"))
            {
                let value = text_arg(next, "return type")?;
                next = args.next();
                Some(deep_types::HfaReturn::parse(&value).ok_or("Unsupported ARM64 return type")?)
            } else {
                None
            };
            let mut length = None;
            let mut metadata = None;
            while let Some(flag) = next {
                match flag.to_str() {
                    Some("--length") if length.is_none() => {
                        length = Some(deep::number(&text_arg(args.next(), "method length")?)?);
                    }
                    Some("--il2cpp-metadata") if metadata.is_none() => {
                        metadata = Some(args.next().ok_or_else(usage)?);
                    }
                    _ => return Err(usage().into()),
                }
                next = args.next();
            }
            deep::decompile_offset(
                read_input(Path::new(&path))?,
                deep::number(&offset)?,
                &name,
                return_type,
                length,
                metadata.as_deref().map(Path::new),
                out,
            )?;
        }
        Some(action @ ("decompile-map" | "--decompile-worker"))
            if matches!(args.len(), 2 | 4 | 6) =>
        {
            let path = args.next().expect("one file argument");
            let map = args.next().expect("one map argument");
            let mut metadata = None;
            let mut precomputed = None;
            while let Some(flag) = args.next() {
                match flag.to_str() {
                    Some("--il2cpp-metadata") if metadata.is_none() => {
                        metadata = Some(args.next().ok_or_else(usage)?);
                    }
                    Some("--precomputed")
                        if action == "--decompile-worker" && precomputed.is_none() =>
                    {
                        precomputed = Some(args.next().ok_or_else(usage)?);
                    }
                    _ => return Err(usage().into()),
                }
            }
            let binary = Path::new(&path);
            let map = Path::new(&map);
            let metadata = metadata.as_deref().map(Path::new);
            let precomputed = precomputed.as_deref().map(Path::new);
            let input = read_input(binary)?;
            if action == "decompile-map" {
                deep::decompile_map(input, binary, map, metadata, out)?;
            } else {
                deep_pool::exit_with_parent()?;
                deep::decompile_worker(input, map, metadata, precomputed, io::stdin().lock(), out)?;
            }
        }
        _ => return Err(usage().into()),
    }
    Ok(())
}

fn text_arg(value: Option<std::ffi::OsString>, label: &str) -> inspect::Result<String> {
    value
        .and_then(|text| text.into_string().ok())
        .ok_or_else(|| format!("{label} must be UTF-8").into())
}

fn read_input(path: &Path) -> inspect::Result<Vec<u8>> {
    // Reject special files before opening the input.
    let metadata = path
        .metadata()
        .map_err(|error| format!("{}: {error}", path.display()))?;
    if !metadata.is_file() || metadata.len() > MAX_FILE_BYTES {
        return Err(format!("{} must be a regular file up to 512 MiB", path.display()).into());
    }

    let mut input = Vec::new();
    File::open(path)?
        .take(MAX_FILE_BYTES + 1)
        .read_to_end(&mut input)?;
    if input.len() as u64 > MAX_FILE_BYTES {
        return Err("input exceeded 512 MiB while reading".into());
    }
    Ok(input)
}
