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
mod inspect;

use std::env;
use std::fs::File;
use std::io::{self, BufWriter, Read, Write};
use std::num::NonZeroUsize;
use std::path::Path;
use std::process::ExitCode;

const HELP: &str = "Usage:
  binary-inspector sections FILE
  binary-inspector disasm FILE SECTION [--max-bytes N]
  binary-inspector functions FILE
  binary-inspector decompile FILE VIRTUAL_ADDRESS
  binary-inspector decompile-offset FILE FILE_OFFSET NAME [RETURN_TYPE] [--length N] [--il2cpp-metadata FILE]
  binary-inspector decompile-map FILE METHODS.tsv [--il2cpp-metadata FILE]

Read 64-bit little-endian ELF, Mach-O, and PE for AArch64 and x86-64.
Sections are emitted as JSON and disassembly as JSON Lines.
Select a Mach-O section by name or by SEGMENT,SECTION.
For AArch64, N must be a positive multiple of 4.
Pseudocode and function listings support AArch64 ELF.";
const MAX_FILE_BYTES: u64 = 512 * 1024 * 1024;

fn main() -> ExitCode {
    let mut out = BufWriter::new(io::stdout().lock());
    match run(&mut out).and_then(|()| out.flush().map_err(Into::into)) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) if is_broken_pipe(error.as_ref()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("binary-inspector: {error}");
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

fn run(out: &mut impl Write) -> inspect::Result<()> {
    let mut args = env::args_os().skip(1);
    let command = args.next();
    match command.as_deref().and_then(|command| command.to_str()) {
        Some("--help" | "-h") if args.len() == 0 => writeln!(out, "{HELP}")?,
        Some("--version" | "-V") if args.len() == 0 => {
            writeln!(out, "binary-inspector {}", env!("CARGO_PKG_VERSION"))?;
        }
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
                _ => return Err(HELP.into()),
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
                        metadata = Some(args.next().ok_or(HELP)?);
                    }
                    _ => return Err(HELP.into()),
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
        Some(action @ ("decompile-map" | "--decompile-worker")) if matches!(args.len(), 2 | 4 | 6) => {
            let path = args.next().expect("one file argument");
            let map = args.next().expect("one map argument");
            let mut metadata = None;
            let mut precomputed = None;
            while let Some(flag) = args.next() {
                match flag.to_str() {
                    Some("--il2cpp-metadata") if metadata.is_none() => {
                        metadata = Some(args.next().ok_or(HELP)?);
                    }
                    Some("--precomputed") if action == "--decompile-worker" && precomputed.is_none() => {
                        precomputed = Some(args.next().ok_or(HELP)?);
                    }
                    _ => return Err(HELP.into()),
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
                deep::decompile_worker(input, map, metadata, precomputed, io::stdin().lock(), out)?;
            }
        }
        _ => return Err(HELP.into()),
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
