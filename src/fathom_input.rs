//! Finds the IL2CPP library and its metadata in whatever the user points at:
//! Android APKs/XAPKs/APKS, iOS IPAs/`.app` bundles, a folder of them, or the two files.

use std::collections::{BTreeMap, BTreeSet};
use std::fs::File;
use std::io::{Cursor, Read, Seek};
use std::path::{Path, PathBuf};

use zip::ZipArchive;

use crate::inspect::Result;

const LIBRARY_MEMBER: &str = "lib/arm64-v8a/libil2cpp.so";
const ARM32_LIBRARY_MEMBER: &str = "lib/armeabi-v7a/libil2cpp.so";
const METADATA_MEMBER: &str = "assets/bin/Data/Managed/Metadata/global-metadata.dat";
const IOS_FRAMEWORK_MEMBER: &str = "Frameworks/UnityFramework.framework/UnityFramework";
const IOS_METADATA_MEMBER: &str = "Data/Managed/Metadata/global-metadata.dat";
const IOS_FRAMEWORK_METADATA_MEMBER: &str =
    "Frameworks/UnityFramework.framework/Data/Managed/Metadata/global-metadata.dat";
const MAX_LIBRARY_BYTES: u64 = 512 * 1024 * 1024;
const MAX_METADATA_BYTES: u64 = 128 * 1024 * 1024;
const MAX_NESTED_APK_BYTES: u64 = 2 * 1024 * 1024 * 1024;

const MH_MAGIC_64: [u8; 4] = [0xcf, 0xfa, 0xed, 0xfe];
const FAT_MAGIC: [u8; 4] = [0xca, 0xfe, 0xba, 0xbe];
const FAT_CIGAM: [u8; 4] = [0xbe, 0xba, 0xfe, 0xca];
const FAT_MAGIC_64: [u8; 4] = [0xca, 0xfe, 0xba, 0xbf];
const FAT_CIGAM_64: [u8; 4] = [0xbf, 0xba, 0xfe, 0xca];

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
    fallback_library: Vec<Part>,
    metadata: Vec<Part>,
    other_abis: Vec<String>,
    mono: bool,
}

fn is_fat_macho_magic(magic: [u8; 4]) -> bool {
    matches!(magic, FAT_MAGIC | FAT_CIGAM | FAT_MAGIC_64 | FAT_CIGAM_64)
}

fn is_macho_magic(magic: [u8; 4]) -> bool {
    magic == MH_MAGIC_64 || is_fat_macho_magic(magic)
}

fn read_magic(path: &Path) -> Option<[u8; 4]> {
    let mut magic = [0u8; 4];
    let mut file = File::open(path).ok()?;
    file.read_exact(&mut magic).ok()?;
    Some(magic)
}

fn has_non_binary_extension(name: &str) -> bool {
    let Some((_, ext)) = name.rsplit_once('.') else {
        return false;
    };
    matches!(
        ext.to_ascii_lowercase().as_str(),
        "plist"
            | "png"
            | "jpg"
            | "jpeg"
            | "webp"
            | "gif"
            | "icns"
            | "nib"
            | "storyboardc"
            | "car"
            | "mobileprovision"
            | "json"
            | "txt"
            | "dat"
            | "assets"
            | "resource"
            | "ress"
            | "bundle"
            | "dylib"
            | "so"
            | "dll"
            | "class"
            | "metallib"
            | "strings"
            | "xml"
            | "bin"
            | "zip"
            | "ipa"
            | "apk"
    )
}

fn push_candidate(candidates: &mut Vec<(PathBuf, bool)>, path: PathBuf, trusted: bool) {
    if let Some((_, existing)) = candidates.iter_mut().find(|(p, _)| *p == path) {
        *existing |= trusted;
    } else {
        candidates.push((path, trusted));
    }
}

fn discover_app_dir(app_dir: &Path, candidates: &mut Vec<(PathBuf, bool)>) {
    for member in [IOS_METADATA_MEMBER, IOS_FRAMEWORK_METADATA_MEMBER] {
        let path = app_dir.join(member);
        if path.is_file() {
            push_candidate(candidates, path, false);
        }
    }

    let framework_candidates = [
        app_dir.join(IOS_FRAMEWORK_MEMBER),
        app_dir.join("UnityFramework.framework/UnityFramework"),
        app_dir.join("UnityFramework"),
    ];
    for path in framework_candidates {
        if path.is_file() && read_magic(&path).is_some_and(is_macho_magic) {
            push_candidate(candidates, path, true);
            return;
        }
    }

    // Static / non-framework iOS `.app` bundle: fall back to the main app executable.
    let is_app_bundle = app_dir
        .extension()
        .is_some_and(|ext| ext.eq_ignore_ascii_case("app"));
    if !is_app_bundle {
        return;
    }
    if let Some(stem) = app_dir.file_stem() {
        let main_bin = app_dir.join(stem);
        if main_bin.is_file() && read_magic(&main_bin).is_some_and(is_macho_magic) {
            push_candidate(candidates, main_bin, true);
            return;
        }
    }
    if let Ok(entries) = std::fs::read_dir(app_dir) {
        let mut children: Vec<PathBuf> = entries
            .filter_map(|entry| Some(entry.ok()?.path()))
            .filter(|path| path.is_file())
            .collect();
        children.sort();
        for child in children {
            let name = child
                .file_name()
                .map(|n| n.to_string_lossy())
                .unwrap_or_default();
            if has_non_binary_extension(&name) {
                continue;
            }
            if read_magic(&child).is_some_and(is_macho_magic) {
                push_candidate(candidates, child, true);
                return;
            }
        }
    }
}

fn normalize_library_part(mut part: Part) -> Result<Part> {
    if let Some(magic) = part.bytes.get(..4)
        && let Ok(magic) = <[u8; 4]>::try_from(magic)
        && is_fat_macho_magic(magic)
    {
        let slice = crate::il2cpp_image::extract_macho_arm64_slice(&part.bytes)
            .map_err(|error| format!("{}: {error}", part.origin))?;
        part.bytes = slice.to_vec();
        // Downstream tools reopen `path` directly; clear it when sliced from a universal Mach-O.
        part.path = None;
    }
    Ok(part)
}

pub(crate) fn load(inputs: &[PathBuf]) -> Result<Game> {
    if inputs.is_empty() {
        return Err(
            "Give an APK/IPA, an .app bundle, a folder of split APKs, or libil2cpp.so/UnityFramework with global-metadata.dat"
                .into(),
        );
    }
    let mut files: Vec<(PathBuf, bool)> = Vec::new();
    let mut fallback_files: Vec<PathBuf> = Vec::new();
    for input in inputs {
        let info = input
            .metadata()
            .map_err(|error| format!("{}: {error}", input.display()))?;
        if info.is_dir() {
            let mut inside: Vec<_> = std::fs::read_dir(input)?
                .filter_map(|entry| Some(entry.ok()?.path()))
                .collect();
            inside.sort();
            for path in &inside {
                if path.is_file() {
                    push_candidate(&mut files, path.clone(), false);
                }
            }
            // An unpacked APK keeps the two files at their package paths.
            for (member, trusted) in [(LIBRARY_MEMBER, true), (METADATA_MEMBER, false)] {
                let path = input.join(member);
                if path.is_file() {
                    push_candidate(&mut files, path, trusted);
                }
            }
            let arm32_path = input.join(ARM32_LIBRARY_MEMBER);
            if arm32_path.is_file() && !fallback_files.contains(&arm32_path) {
                fallback_files.push(arm32_path);
            }
            // Extracted `.app` bundle, Xcode export folder, or unpacked `.ipa` (`Payload/*.app`).
            discover_app_dir(input, &mut files);
            for path in &inside {
                if path.is_dir()
                    && path
                        .extension()
                        .is_some_and(|ext| ext.eq_ignore_ascii_case("app"))
                {
                    discover_app_dir(path, &mut files);
                }
            }
            let payload_dir = input.join("Payload");
            if payload_dir.is_dir()
                && let Ok(entries) = std::fs::read_dir(&payload_dir)
            {
                let mut apps: Vec<PathBuf> = entries
                    .filter_map(|entry| Some(entry.ok()?.path()))
                    .filter(|path| {
                        path.is_dir()
                            && path
                                .extension()
                                .is_some_and(|ext| ext.eq_ignore_ascii_case("app"))
                    })
                    .collect();
                apps.sort();
                for app in apps {
                    discover_app_dir(&app, &mut files);
                }
            }
        } else {
            push_candidate(&mut files, input.clone(), true);
        }
    }

    let mut found = Found::default();
    for (path, trusted) in &files {
        let Some(magic) = read_magic(path) else {
            continue;
        };
        match magic {
            [0x7f, b'E', b'L', b'F'] => {
                // A folder may hold other native libraries next to libil2cpp.so.
                let named = path
                    .file_name()
                    .is_some_and(|name| name.to_string_lossy().contains("il2cpp"));
                if *trusted || named || inputs.iter().any(|input| input == path) {
                    found.library.push(read_file(path, MAX_LIBRARY_BYTES)?);
                }
            }
            magic if is_macho_magic(magic) => {
                let named = path.file_name().is_some_and(|name| {
                    let s = name.to_string_lossy();
                    s == "UnityFramework" || s.contains("il2cpp")
                });
                if *trusted || named || inputs.iter().any(|input| input == path) {
                    let part = read_file(path, MAX_LIBRARY_BYTES)?;
                    found.library.push(normalize_library_part(part)?);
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

    if found.library.is_empty() {
        for path in &fallback_files {
            if files.iter().any(|(existing, _)| existing == path) {
                continue;
            }
            if read_magic(path) == Some([0x7f, b'E', b'L', b'F']) {
                found
                    .fallback_library
                    .push(read_file(path, MAX_LIBRARY_BYTES)?);
            }
        }
    }

    let libraries = if !found.library.is_empty() {
        found.library
    } else {
        found.fallback_library
    };
    let library =
        single(libraries, "IL2CPP library (libil2cpp.so or UnityFramework)").map_err(|error| {
            if !found.other_abis.is_empty() {
                format!(
                    "The input has libil2cpp.so only for {}; this build supports arm64-v8a and armeabi-v7a",
                    found.other_abis.join(", ")
                )
            } else if found.mono {
                "This is a Mono build (managed DLLs, no IL2CPP library); use a .NET decompiler for it"
                    .to_owned()
            } else if !found.metadata.is_empty() {
                format!("{error}. A split install keeps it in the arm64 or armeabi-v7a split: pass that APK too, or the folder that holds both")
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

/// Splits an `.ipa` member path `Payload/<App>.app/<rest>` into `("<App>", "<rest>")`.
fn split_ipa_member(name: &str) -> Option<(&str, &str)> {
    let rest = name.strip_prefix("Payload/")?;
    let (app_dir, inner) = rest.split_once('/')?;
    let app_name = app_dir.strip_suffix(".app")?;
    if app_name.is_empty() || inner.is_empty() {
        return None;
    }
    Some((app_name, inner))
}

fn peek_archive_magic<R: Read + Seek>(archive: &mut ZipArchive<R>, name: &str) -> Option<[u8; 4]> {
    let mut member = archive.by_name(name).ok()?;
    let mut magic = [0u8; 4];
    member.read_exact(&mut magic).ok()?;
    Some(magic)
}

fn read_archive_member<R: Read + Seek>(
    archive: &mut ZipArchive<R>,
    origin: &str,
    name: &str,
    limit: u64,
) -> Result<Vec<u8>> {
    let mut member = archive
        .by_name(name)
        .map_err(|error| format!("{origin}: {name}: {error}"))?;
    if member.size() > limit {
        return Err(format!("{origin}: {name} is larger than {} MiB", limit >> 20).into());
    }
    let mut bytes = Vec::with_capacity(member.size() as usize);
    (&mut member).take(limit + 1).read_to_end(&mut bytes)?;
    if bytes.len() as u64 > limit {
        return Err(format!("{origin}: {name} is larger than {} MiB", limit >> 20).into());
    }
    Ok(bytes)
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

    // First pass: identify iOS `.ipa` app bundles so UnityFramework takes precedence
    // over the thin launcher executable `Payload/<App>.app/<App>`.
    let mut ipa_framework_apps: BTreeSet<String> = BTreeSet::new();
    let mut ipa_static_candidates: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut ipa_libraries: BTreeSet<String> = BTreeSet::new();
    let mut ipa_metadata: BTreeSet<String> = BTreeSet::new();

    for name in &names {
        if let Some((app, inner)) = split_ipa_member(name) {
            if inner == IOS_FRAMEWORK_MEMBER {
                ipa_framework_apps.insert(app.to_owned());
                ipa_libraries.insert(name.clone());
            } else if inner == IOS_METADATA_MEMBER || inner == IOS_FRAMEWORK_METADATA_MEMBER {
                ipa_metadata.insert(name.clone());
            } else if inner.starts_with("Data/Managed/") && inner.ends_with(".dll") {
                found.mono = true;
            } else if !inner.contains('/') && !has_non_binary_extension(inner) {
                ipa_static_candidates
                    .entry(app.to_owned())
                    .or_default()
                    .push(name.clone());
            }
        }
    }

    for (app, mut candidates) in ipa_static_candidates {
        if ipa_framework_apps.contains(&app) {
            continue;
        }
        // Prefer the executable matching the `.app` bundle stem.
        let expected = format!("Payload/{app}.app/{app}");
        if let Some(pos) = candidates.iter().position(|c| *c == expected) {
            let main_bin = candidates.remove(pos);
            candidates.insert(0, main_bin);
        }
        for candidate in candidates {
            if peek_archive_magic(&mut archive, &candidate).is_some_and(is_macho_magic) {
                ipa_libraries.insert(candidate);
                break;
            }
        }
    }

    let has_arm64 = names.iter().any(|name| name == LIBRARY_MEMBER);
    for name in names {
        enum Kind {
            Library,
            FallbackLibrary,
            Metadata,
            NestedApk,
        }
        let (kind, limit) = match name.as_str() {
            LIBRARY_MEMBER => (Kind::Library, MAX_LIBRARY_BYTES),
            ARM32_LIBRARY_MEMBER if !has_arm64 => (Kind::FallbackLibrary, MAX_LIBRARY_BYTES),
            ARM32_LIBRARY_MEMBER => continue,
            METADATA_MEMBER => (Kind::Metadata, MAX_METADATA_BYTES),
            _ if ipa_libraries.contains(&name) => (Kind::Library, MAX_LIBRARY_BYTES),
            _ if ipa_metadata.contains(&name) => (Kind::Metadata, MAX_METADATA_BYTES),
            // XAPK and APKS bundles carry the APKs as members.
            _ if outer && name.ends_with(".apk") => (Kind::NestedApk, MAX_NESTED_APK_BYTES),
            _ => {
                if name.starts_with("lib/") && name.ends_with("/libil2cpp.so") {
                    found.other_abis.push(name[4..name.len() - 13].to_owned());
                } else if name.starts_with("assets/bin/Data/Managed/") && name.ends_with(".dll") {
                    found.mono = true;
                }
                continue;
            }
        };
        let bytes = read_archive_member(&mut archive, origin, &name, limit)?;
        let part_origin = format!("{origin}!{name}");
        match kind {
            Kind::Library => found.library.push(normalize_library_part(Part {
                bytes,
                path: None,
                origin: part_origin,
            })?),
            Kind::FallbackLibrary => found.fallback_library.push(Part {
                bytes,
                path: None,
                origin: part_origin,
            }),
            Kind::Metadata => found.metadata.push(Part {
                bytes,
                path: None,
                origin: part_origin,
            }),
            Kind::NestedApk => {
                if let Ok(nested) = ZipArchive::new(Cursor::new(bytes)) {
                    scan_archive(nested, &part_origin, false, found)?;
                }
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Write;
    use std::sync::atomic::{AtomicU64, Ordering};

    static TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

    struct TempDir(PathBuf);

    impl TempDir {
        fn new(label: &str) -> Self {
            let id = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
            let path = std::env::temp_dir().join(format!(
                "fathom-input-test-{label}-{}-{id}",
                std::process::id()
            ));
            let _ = std::fs::remove_dir_all(&path);
            std::fs::create_dir_all(&path).unwrap();
            Self(path)
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    fn minimal_thin_macho(cputype: u32, tag: &[u8]) -> Vec<u8> {
        let mut bytes = vec![0u8; 64];
        bytes[0..4].copy_from_slice(&MH_MAGIC_64);
        bytes[4..8].copy_from_slice(&cputype.to_le_bytes());
        bytes[12..16].copy_from_slice(&6u32.to_le_bytes());
        let n = tag.len().min(32);
        bytes[32..32 + n].copy_from_slice(&tag[..n]);
        bytes
    }

    fn minimal_fat_macho(x86_slice: &[u8], arm64_slice: &[u8]) -> Vec<u8> {
        const CPU_TYPE_X86_64: u32 = 0x0100_0007;
        const CPU_TYPE_ARM64: u32 = 0x0100_000c;
        let x86_off = 0x100usize;
        let arm64_off = x86_off + x86_slice.len();
        let mut fat = vec![0u8; arm64_off + arm64_slice.len()];
        fat[0..4].copy_from_slice(&FAT_MAGIC);
        fat[4..8].copy_from_slice(&2u32.to_be_bytes());
        // arch 0: x86_64
        fat[8..12].copy_from_slice(&CPU_TYPE_X86_64.to_be_bytes());
        fat[16..20].copy_from_slice(&(x86_off as u32).to_be_bytes());
        fat[20..24].copy_from_slice(&(x86_slice.len() as u32).to_be_bytes());
        // arch 1: arm64
        fat[28..32].copy_from_slice(&CPU_TYPE_ARM64.to_be_bytes());
        fat[36..40].copy_from_slice(&(arm64_off as u32).to_be_bytes());
        fat[40..44].copy_from_slice(&(arm64_slice.len() as u32).to_be_bytes());
        fat[x86_off..x86_off + x86_slice.len()].copy_from_slice(x86_slice);
        fat[arm64_off..arm64_off + arm64_slice.len()].copy_from_slice(arm64_slice);
        fat
    }

    fn minimal_metadata() -> Vec<u8> {
        let mut bytes = vec![0u8; 32];
        bytes[0..4].copy_from_slice(&[0xaf, 0x1b, 0xb1, 0xfa]);
        bytes[4..8].copy_from_slice(&29u32.to_le_bytes());
        bytes
    }

    fn build_zip(entries: &[(&str, &[u8])]) -> Vec<u8> {
        let mut cursor = Cursor::new(Vec::new());
        {
            let mut writer = zip::ZipWriter::new(&mut cursor);
            let options = zip::write::SimpleFileOptions::default()
                .compression_method(zip::CompressionMethod::Stored);
            for &(name, data) in entries {
                writer.start_file(name, options).unwrap();
                writer.write_all(data).unwrap();
            }
            writer.finish().unwrap();
        }
        cursor.into_inner()
    }

    #[test]
    fn ipa_discovers_unity_framework_and_metadata_over_launcher_binary() {
        const CPU_TYPE_ARM64: u32 = 0x0100_000c;
        let launcher = minimal_thin_macho(CPU_TYPE_ARM64, b"LAUNCHER");
        let framework = minimal_thin_macho(CPU_TYPE_ARM64, b"UNITYFRAMEWORK");
        let metadata = minimal_metadata();

        let ipa_bytes = build_zip(&[
            ("Payload/Game.app/Game", &launcher),
            (
                "Payload/Game.app/Frameworks/UnityFramework.framework/UnityFramework",
                &framework,
            ),
            (
                "Payload/Game.app/Data/Managed/Metadata/global-metadata.dat",
                &metadata,
            ),
            ("Payload/Game.app/Info.plist", b"<plist/>"),
        ]);

        // Verify in-memory scan_archive directly
        let mut found = Found::default();
        let archive = ZipArchive::new(Cursor::new(&ipa_bytes)).unwrap();
        scan_archive(archive, "Game.ipa", true, &mut found).unwrap();
        assert_eq!(found.library.len(), 1);
        assert_eq!(found.library[0].bytes, framework);
        assert!(found.library[0].origin.ends_with("UnityFramework"));
        assert_eq!(found.metadata.len(), 1);
        assert_eq!(found.metadata[0].bytes, metadata);

        // Verify end-to-end load() from an .ipa file on disk
        let dir = TempDir::new("ipa-framework");
        let ipa_path = dir.0.join("Game.ipa");
        std::fs::write(&ipa_path, &ipa_bytes).unwrap();
        let game = load(&[ipa_path]).unwrap();
        assert_eq!(game.library.bytes, framework);
        assert_eq!(game.metadata.bytes, metadata);
        assert!(game.library.path.is_none());
    }

    #[test]
    fn ipa_static_app_and_universal_fat_macho_slice() {
        const CPU_TYPE_X86_64: u32 = 0x0100_0007;
        const CPU_TYPE_ARM64: u32 = 0x0100_000c;
        let x86 = minimal_thin_macho(CPU_TYPE_X86_64, b"X86_SLICE");
        let arm64 = minimal_thin_macho(CPU_TYPE_ARM64, b"ARM64_STATIC");
        let fat = minimal_fat_macho(&x86, &arm64);
        let metadata = minimal_metadata();

        let ipa_bytes = build_zip(&[
            ("Payload/StaticGame.app/StaticGame", &fat),
            (
                "Payload/StaticGame.app/Data/Managed/Metadata/global-metadata.dat",
                &metadata,
            ),
        ]);

        let dir = TempDir::new("ipa-static-fat");
        let ipa_path = dir.0.join("StaticGame.ipa");
        std::fs::write(&ipa_path, &ipa_bytes).unwrap();
        let game = load(&[ipa_path]).unwrap();
        // Fat binary must be unwrapped to the clean thin ARM64 Mach-O slice.
        assert_eq!(game.library.bytes, arm64);
        assert_eq!(game.metadata.bytes, metadata);
    }

    #[test]
    fn extracted_app_directory_and_direct_macho_files() {
        const CPU_TYPE_X86_64: u32 = 0x0100_0007;
        const CPU_TYPE_ARM64: u32 = 0x0100_000c;
        let launcher = minimal_thin_macho(CPU_TYPE_ARM64, b"LAUNCHER");
        let framework = minimal_thin_macho(CPU_TYPE_ARM64, b"FRAMEWORK_THIN");
        let x86 = minimal_thin_macho(CPU_TYPE_X86_64, b"X86");
        let fat_framework = minimal_fat_macho(&x86, &framework);
        let metadata = minimal_metadata();

        // Extracted `.app` directory
        let dir = TempDir::new("app-dir");
        let app_dir = dir.0.join("Game.app");
        let fw_dir = app_dir.join("Frameworks/UnityFramework.framework");
        let meta_dir = app_dir.join("Data/Managed/Metadata");
        std::fs::create_dir_all(&fw_dir).unwrap();
        std::fs::create_dir_all(&meta_dir).unwrap();
        std::fs::write(app_dir.join("Game"), &launcher).unwrap();
        std::fs::write(fw_dir.join("UnityFramework"), &framework).unwrap();
        std::fs::write(meta_dir.join("global-metadata.dat"), &metadata).unwrap();

        let from_app = load(&[app_dir.clone()]).unwrap();
        assert_eq!(from_app.library.bytes, framework);
        assert_eq!(from_app.library.path, Some(fw_dir.join("UnityFramework")));
        assert_eq!(from_app.metadata.bytes, metadata);

        // Parent folder containing `Game.app` (Xcode export layout)
        let from_parent = load(&[dir.0.clone()]).unwrap();
        assert_eq!(from_parent.library.bytes, framework);
        assert_eq!(from_parent.metadata.bytes, metadata);

        // Direct file arguments with a fat Mach-O: sliced to thin ARM64 and path cleared
        let fat_path = dir.0.join("FatUnityFramework");
        let meta_path = meta_dir.join("global-metadata.dat");
        std::fs::write(&fat_path, &fat_framework).unwrap();
        let from_direct_fat = load(&[fat_path, meta_path.clone()]).unwrap();
        assert_eq!(from_direct_fat.library.bytes, framework);
        assert!(from_direct_fat.library.path.is_none());
        assert_eq!(from_direct_fat.metadata.bytes, metadata);

        // Direct file arguments with a thin Mach-O: path preserved
        let thin_path = fw_dir.join("UnityFramework");
        let from_direct_thin = load(&[thin_path.clone(), meta_path]).unwrap();
        assert_eq!(from_direct_thin.library.bytes, framework);
        assert_eq!(from_direct_thin.library.path, Some(thin_path));
    }

    fn minimal_elf(class: u8, tag: &[u8]) -> Vec<u8> {
        let mut bytes = vec![0u8; 64];
        bytes[0..6].copy_from_slice(&[0x7f, b'E', b'L', b'F', class, 1]);
        let n = tag.len().min(32);
        bytes[32..32 + n].copy_from_slice(&tag[..n]);
        bytes
    }

    #[test]
    fn apk_and_folder_prefer_arm64_and_fall_back_to_armeabi_v7a() {
        let arm64 = minimal_elf(2, b"ARM64_SO");
        let arm32 = minimal_elf(1, b"ARM32_SO");
        let metadata = minimal_metadata();

        let dir = TempDir::new("arm32-discovery");

        // 1. APK with BOTH arm64-v8a and armeabi-v7a -> prefers arm64-v8a
        let both_apk = dir.0.join("both.apk");
        std::fs::write(
            &both_apk,
            build_zip(&[
                (LIBRARY_MEMBER, &arm64),
                (ARM32_LIBRARY_MEMBER, &arm32),
                (METADATA_MEMBER, &metadata),
            ]),
        )
        .unwrap();
        let game = load(&[both_apk]).unwrap();
        assert_eq!(game.library.bytes, arm64);
        assert!(game.library.origin.ends_with(LIBRARY_MEMBER));

        // 2. APK with ONLY armeabi-v7a -> falls back to armeabi-v7a
        let arm32_apk = dir.0.join("arm32_only.apk");
        std::fs::write(
            &arm32_apk,
            build_zip(&[(ARM32_LIBRARY_MEMBER, &arm32), (METADATA_MEMBER, &metadata)]),
        )
        .unwrap();
        let game = load(&[arm32_apk]).unwrap();
        assert_eq!(game.library.bytes, arm32);
        assert!(game.library.origin.ends_with(ARM32_LIBRARY_MEMBER));

        // 3. Unpacked folder with ONLY lib/armeabi-v7a/libil2cpp.so
        let unpacked_arm32 = dir.0.join("unpacked_arm32");
        std::fs::create_dir_all(unpacked_arm32.join("lib/armeabi-v7a")).unwrap();
        std::fs::create_dir_all(unpacked_arm32.join("assets/bin/Data/Managed/Metadata")).unwrap();
        std::fs::write(unpacked_arm32.join(ARM32_LIBRARY_MEMBER), &arm32).unwrap();
        std::fs::write(unpacked_arm32.join(METADATA_MEMBER), &metadata).unwrap();
        let game = load(&[unpacked_arm32.clone()]).unwrap();
        assert_eq!(game.library.bytes, arm32);
        assert_eq!(
            game.library.path,
            Some(unpacked_arm32.join(ARM32_LIBRARY_MEMBER))
        );

        // 4. Unpacked folder with BOTH arm64-v8a and armeabi-v7a -> prefers arm64-v8a
        std::fs::create_dir_all(unpacked_arm32.join("lib/arm64-v8a")).unwrap();
        std::fs::write(unpacked_arm32.join(LIBRARY_MEMBER), &arm64).unwrap();
        let game = load(&[unpacked_arm32.clone()]).unwrap();
        assert_eq!(game.library.bytes, arm64);
        assert_eq!(game.library.path, Some(unpacked_arm32.join(LIBRARY_MEMBER)));

        // 5. Direct file arguments: armeabi-v7a/libil2cpp.so + global-metadata.dat
        let direct_arm32 = unpacked_arm32.join(ARM32_LIBRARY_MEMBER);
        let direct_meta = unpacked_arm32.join(METADATA_MEMBER);
        let game = load(&[direct_arm32.clone(), direct_meta]).unwrap();
        assert_eq!(game.library.bytes, arm32);
        assert_eq!(game.library.path, Some(direct_arm32));

        // 6. Split APK folder: base + arm32 split -> falls back; adding arm64 split -> prefers arm64
        let splits_dir = dir.0.join("splits");
        std::fs::create_dir_all(&splits_dir).unwrap();
        std::fs::write(
            splits_dir.join("base.apk"),
            build_zip(&[(METADATA_MEMBER, &metadata)]),
        )
        .unwrap();
        std::fs::write(
            splits_dir.join("split_armeabi.apk"),
            build_zip(&[(ARM32_LIBRARY_MEMBER, &arm32)]),
        )
        .unwrap();
        let game = load(&[splits_dir.clone()]).unwrap();
        assert_eq!(game.library.bytes, arm32);

        std::fs::write(
            splits_dir.join("split_arm64.apk"),
            build_zip(&[(LIBRARY_MEMBER, &arm64)]),
        )
        .unwrap();
        let game = load(&[splits_dir]).unwrap();
        assert_eq!(game.library.bytes, arm64);
    }
}
