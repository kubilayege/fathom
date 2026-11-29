//! Finds the IL2CPP library and its metadata in whatever the user points at:
//! APKs (base and splits), an XAPK/APKS bundle, a folder of them, or the two files.

use std::fs::File;
use std::io::{Cursor, Read, Seek};
use std::path::{Path, PathBuf};

use zip::ZipArchive;

use crate::inspect::Result;

const LIBRARY_MEMBER: &str = "lib/arm64-v8a/libil2cpp.so";
const METADATA_MEMBER: &str = "assets/bin/Data/Managed/Metadata/global-metadata.dat";
const MAX_LIBRARY_BYTES: u64 = 512 * 1024 * 1024;
const MAX_METADATA_BYTES: u64 = 128 * 1024 * 1024;
const MAX_NESTED_APK_BYTES: u64 = 2 * 1024 * 1024 * 1024;

/// One of the two files, and where it came from.
pub(crate) struct Part {
    pub(crate) bytes: Vec<u8>,
    /// Set when the bytes are a plain file on disk the engine can reopen.
    pub(crate) path: Option<PathBuf>,
    pub(crate) origin: String,
}

pub(crate) struct Game {
    pub(crate) library: Part,
    pub(crate) metadata: Part,
}

#[derive(Default)]
struct Found {
    library: Vec<Part>,
    metadata: Vec<Part>,
    other_abis: Vec<String>,
    mono: bool,
}

pub(crate) fn load(inputs: &[PathBuf]) -> Result<Game> {
    if inputs.is_empty() {
        return Err(
            "Give an APK, a folder of split APKs, or libil2cpp.so with global-metadata.dat".into(),
        );
    }
    let mut files = Vec::new();
    for input in inputs {
        let info = input
            .metadata()
            .map_err(|error| format!("{}: {error}", input.display()))?;
        if info.is_dir() {
            let mut inside: Vec<_> = std::fs::read_dir(input)?
                .filter_map(|entry| Some(entry.ok()?.path()))
                .filter(|path| path.is_file())
                .collect();
            inside.sort();
            files.extend(inside);
            // An unpacked APK keeps the two files at their package paths.
            for member in [LIBRARY_MEMBER, METADATA_MEMBER] {
                let path = input.join(member);
                if path.is_file() {
                    files.push(path);
                }
            }
        } else {
            files.push(input.clone());
        }
    }

    let mut found = Found::default();
    for path in &files {
        let mut magic = [0u8; 4];
        let Ok(mut file) = File::open(path) else {
            continue;
        };
        if file.read_exact(&mut magic).is_err() {
            continue;
        }
        match magic {
            [0x7f, b'E', b'L', b'F'] => {
                // A folder may hold other native libraries next to libil2cpp.so.
                let named = path
                    .file_name()
                    .is_some_and(|name| name.to_string_lossy().contains("il2cpp"));
                if named || inputs.iter().any(|input| input == path) {
                    found.library.push(read_file(path, MAX_LIBRARY_BYTES)?);
                }
            }
            [0xaf, 0x1b, 0xb1, 0xfa] => found.metadata.push(read_file(path, MAX_METADATA_BYTES)?),
            [b'P', b'K', 3, 4] => {
                let archive = ZipArchive::new(File::open(path)?)
                    .map_err(|error| format!("{}: {error}", path.display()))?;
                scan_archive(archive, &path.display().to_string(), true, &mut found)?;
            }
            _ => {}
        }
    }

    let library = single(found.library, "IL2CPP library (libil2cpp.so)").map_err(|error| {
        if !found.other_abis.is_empty() {
            format!(
                "The input has libil2cpp.so only for {}; this build decompiles arm64-v8a",
                found.other_abis.join(", ")
            )
        } else if found.mono {
            "This is a Mono build (managed DLLs, no libil2cpp.so); use a .NET decompiler for it"
                .to_owned()
        } else if !found.metadata.is_empty() {
            format!("{error}. A split install keeps it in the arm64 split: pass that APK too, or the folder that holds both")
        } else {
            error
        }
    })?;
    let metadata = single(found.metadata, "IL2CPP metadata (global-metadata.dat)").map_err(
        |error| format!("{error}. A split install keeps it in the base APK: pass that APK too, or the folder that holds both"),
    )?;
    Ok(Game { library, metadata })
}

fn single(mut parts: Vec<Part>, what: &str) -> std::result::Result<Part, String> {
    match parts.len() {
        1 => Ok(parts.remove(0)),
        0 => Err(format!("No {what} in the input")),
        _ => Err(format!(
            "More than one {what} in the input: {}",
            parts
                .iter()
                .map(|part| part.origin.as_str())
                .collect::<Vec<_>>()
                .join(", ")
        )),
    }
}

fn read_file(path: &Path, limit: u64) -> Result<Part> {
    let size = path.metadata()?.len();
    if size > limit {
        return Err(format!("{} is larger than {} MiB", path.display(), limit >> 20).into());
    }
    Ok(Part {
        bytes: std::fs::read(path)?,
        path: Some(path.to_owned()),
        origin: path.display().to_string(),
    })
}

fn scan_archive<R: Read + Seek>(
    mut archive: ZipArchive<R>,
    origin: &str,
    outer: bool,
    found: &mut Found,
) -> Result<()> {
    let names: Vec<String> = archive
        .file_names()
        .filter_map(|name| Some(name.ok()?.into_owned()))
        .collect();
    for name in names {
        let limit = match name.as_str() {
            LIBRARY_MEMBER => MAX_LIBRARY_BYTES,
            METADATA_MEMBER => MAX_METADATA_BYTES,
            // XAPK and APKS bundles carry the APKs as members.
            _ if outer && name.ends_with(".apk") => MAX_NESTED_APK_BYTES,
            _ => {
                if name.starts_with("lib/") && name.ends_with("/libil2cpp.so") {
                    found.other_abis.push(name[4..name.len() - 13].to_owned());
                } else if name.starts_with("assets/bin/Data/Managed/") && name.ends_with(".dll") {
                    found.mono = true;
                }
                continue;
            }
        };
        let mut member = archive
            .by_name(&name)
            .map_err(|error| format!("{origin}: {name}: {error}"))?;
        if member.size() > limit {
            return Err(format!("{origin}: {name} is larger than {} MiB", limit >> 20).into());
        }
        let mut bytes = Vec::with_capacity(member.size() as usize);
        (&mut member).take(limit + 1).read_to_end(&mut bytes)?;
        if bytes.len() as u64 > limit {
            return Err(format!("{origin}: {name} is larger than {} MiB", limit >> 20).into());
        }
        drop(member);
        let part_origin = format!("{origin}!{name}");
        match name.as_str() {
            LIBRARY_MEMBER => found.library.push(Part {
                bytes,
                path: None,
                origin: part_origin,
            }),
            METADATA_MEMBER => found.metadata.push(Part {
                bytes,
                path: None,
                origin: part_origin,
            }),
            _ => {
                if let Ok(nested) = ZipArchive::new(Cursor::new(bytes)) {
                    scan_archive(nested, &part_origin, false, found)?;
                }
            }
        }
    }
    Ok(())
}
