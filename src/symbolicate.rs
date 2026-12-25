//! Build-time versioned IL2CPP symbol index generation and deterministic
//! crash address symbolication (`fathom symbol-index` and `fathom symbolicate`).

use std::collections::BTreeMap;
use std::ffi::OsString;
use std::fs::File;
use std::io::{self, BufReader, BufWriter, Read, Write};
use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};

use crate::fathom::Selection;
use crate::fathom_input::{self, AbiPreference};
use crate::il2cpp_index::Index;
use crate::inspect::Result;
use crate::symbol_binary::{
    self, BinaryMetadata, BuildIdKind, CodeSection, DebugSymbolKind, SegmentLayout,
    containing_code_section, next_start_length, normalize_build_id,
};

pub(crate) const SCHEMA_VERSION: u32 = 1;
pub(crate) const INDEX_FORMAT: &str = "fathom-il2cpp-symbol-index";
const MAX_METHOD_BYTES: u64 = 512 * 1024;
const MAX_INDEX_BYTES: u64 = 512 * 1024 * 1024;
const MAX_FRAMES_INPUT_BYTES: u64 = 64 * 1024 * 1024;

pub(crate) const SYMBOL_INDEX_HELP: &str = "Usage:
  PROGRAM symbol-index INPUT... [-o FILE] [options]

Build a reusable, versioned IL2CPP method index for crash symbolication.
By default every assembly in the build is indexed.

Options:
  -o, --output FILE       Write the index JSON to FILE (default: stdout)
      --symbols PATH      Match debug symbols (unstripped ELF .so, Unity *IL2CPP.symbols.zip,
                          Mach-O .dSYM bundle/binary, or .xcarchive) for tighter method bounds
      --abi ABI           Select arm64-v8a or armeabi-v7a when INPUT holds both ABIs
  -a, --assembly NAME     Restrict indexed methods to matching assemblies (repeatable, * allowed)
      --no-unwind-bounds  Disable stripped-binary unwind/function-start refinement (.eh_frame,
                          LC_FUNCTION_STARTS, .ARM.exidx); use next-IL2CPP-start estimates only
      --pretty            Pretty-print the JSON output
  -q, --quiet             Suppress status messages on stderr";

pub(crate) const SYMBOLICATE_HELP: &str = "Usage:
  PROGRAM symbolicate --index FILE --address ADDR [options]
  PROGRAM symbolicate --index FILE --frames FILE|- [options]

Symbolicate one or more IL2CPP crash addresses using a prebuilt symbol index.
Addresses must be 0x-prefixed hex or non-negative decimal; malformed inputs are rejected.

Options:
      --index FILE          Path to the versioned symbol index JSON (required)
      --address ADDR        Address to resolve (repeatable). Interpreted as static virtual
                            address by default, or runtime PC with --load-address / --slide
      --offset ADDR         Module-relative offset from loaded image base (repeatable)
      --runtime-pc ADDR     Runtime PC (repeatable; requires --load-address or --slide)
      --file-offset ADDR    Binary file offset mapped through load segments (repeatable)
      --address-kind KIND   Kind for --address: va | module-offset | runtime-pc | file-offset
      --load-address ADDR   Runtime load base address of the module (ASLR base)
      --slide ADDR          ASLR slide / ELF load bias (mutually exclusive with --load-address)
      --build-id ID         Expected GNU Build ID or Mach-O LC_UUID (alias: --uuid);
                            rejects mismatched or unverifiable indexes
      --uuid ID             Alias for --build-id
      --module NAME         Expected module name (e.g. libil2cpp.so or UnityFramework)
      --arch ARCH           Expected architecture or ABI (e.g. aarch64, arm64-v8a, arm, armeabi-v7a)
      --return-address      The addresses are return addresses (every frame but the crashing one
                            in iOS and Sentry reports): resolve the call before them.
                            Android tombstones already point at the call. In --frames input,
                            set returnAddress on a frame or on the envelope instead
      --frames FILE|-       JSON file (or '-' for stdin) with an array of frame requests or
                            an envelope object { buildId?, module?, arch?, loadAddress?, slide?, frames }
      --pretty              Pretty-print JSON output";

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub(crate) enum BoundsSource {
    DebugSymbol,
    DsymSymtab,
    ElfEhFrame,
    MachoFunctionStarts,
    ArmExidx,
    Il2cppNextStartEstimate,
    Unknown,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct SerializedSegment {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) name: Option<String>,
    pub(crate) vmaddr: String,
    pub(crate) vmsize: u64,
    pub(crate) file_offset: String,
    pub(crate) file_size: u64,
    pub(crate) executable: bool,
    pub(crate) writable: bool,
    #[serde(default)]
    pub(crate) align: u64,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct SerializedCodeSection {
    pub(crate) name: String,
    pub(crate) start: String,
    pub(crate) end: String,
    pub(crate) file_offset: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct SerializedBinaryInfo {
    pub(crate) format: String,
    pub(crate) arch: String,
    pub(crate) abi: String,
    pub(crate) pointer_size: u8,
    pub(crate) module: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) install_name: Option<String>,
    pub(crate) build_id: Option<String>,
    pub(crate) build_id_kind: BuildIdKind,
    pub(crate) preferred_image_base: String,
    pub(crate) library_origin: String,
    pub(crate) metadata_origin: String,
    pub(crate) metadata_version: u32,
    pub(crate) segments: Vec<SerializedSegment>,
    pub(crate) code_sections: Vec<SerializedCodeSection>,
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct BoundsCounts {
    pub(crate) debug_symbol: usize,
    pub(crate) dsym_symtab: usize,
    pub(crate) elf_eh_frame: usize,
    pub(crate) macho_function_starts: usize,
    pub(crate) arm_exidx: usize,
    pub(crate) il2cpp_next_start_estimate: usize,
    pub(crate) unknown: usize,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct DebugSymbolProvenance {
    pub(crate) origin: String,
    pub(crate) kind: DebugSymbolKind,
    pub(crate) build_id: Option<String>,
    pub(crate) build_id_verified: bool,
    pub(crate) matched_bodies: usize,
    pub(crate) unmatched_bodies: usize,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct BoundsProvenance {
    pub(crate) strategy: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) debug_symbols: Option<DebugSymbolProvenance>,
    pub(crate) counts: BoundsCounts,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct IndexSelection {
    pub(crate) all: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub(crate) assemblies: Vec<String>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct IndexStats {
    pub(crate) assemblies: usize,
    pub(crate) types: usize,
    pub(crate) methods: usize,
    pub(crate) bodies: usize,
    pub(crate) shared_bodies: usize,
    #[serde(default)]
    pub(crate) fully_shared_generic_bodies: usize,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct Candidate {
    pub(crate) assembly: String,
    #[serde(rename = "type")]
    pub(crate) type_name: String,
    pub(crate) method: String,
    pub(crate) signature: String,
    pub(crate) token: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) instance: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub(crate) shared_instances: Vec<String>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct SerializedBody {
    pub(crate) address: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) length: Option<u64>,
    pub(crate) bounds_source: BoundsSource,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub(crate) thumb: bool,
    pub(crate) candidates: Vec<Candidate>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct SymbolIndex {
    pub(crate) schema_version: u32,
    pub(crate) format: String,
    pub(crate) fathom_version: String,
    pub(crate) binary: SerializedBinaryInfo,
    pub(crate) bounds: BoundsProvenance,
    pub(crate) selection: IndexSelection,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub(crate) warnings: Vec<String>,
    pub(crate) stats: IndexStats,
    pub(crate) bodies: Vec<SerializedBody>,
}

#[derive(Clone, Debug)]
pub(crate) struct IndexedBody {
    pub(crate) address: u64,
    pub(crate) length: Option<u64>,
    pub(crate) bounds_source: BoundsSource,
    pub(crate) thumb: bool,
    pub(crate) candidates: Vec<Candidate>,
}

/// Validated in-memory representation of a `SymbolIndex` ready for O(log N) lookups.
pub(crate) struct LoadedSymbolIndex {
    pub(crate) raw: SymbolIndex,
    pub(crate) preferred_image_base: u64,
    pub(crate) normalized_build_id: Option<String>,
    pub(crate) segments: Vec<SegmentLayout>,
    pub(crate) code_sections: Vec<CodeSection>,
    pub(crate) bodies: Vec<IndexedBody>,
}

pub(crate) struct BuildIndexOptions {
    pub(crate) symbols: Option<PathBuf>,
    pub(crate) assemblies: Vec<String>,
    pub(crate) no_unwind_bounds: bool,
}

impl Default for BuildIndexOptions {
    fn default() -> Self {
        Self {
            symbols: None,
            assemblies: Vec::new(),
            no_unwind_bounds: false,
        }
    }
}

/// Strictly parses a `0x`-prefixed hex or non-negative decimal `u64` address.
/// Rejects empty strings, whitespace, signs, trailing text, bare hex, and overflow.
pub(crate) fn parse_address(raw: &str) -> Result<u64> {
    if raw.is_empty() {
        return Err("address must not be empty".into());
    }
    if raw != raw.trim() {
        return Err(format!("invalid address {raw:?}: leading or trailing whitespace is not allowed").into());
    }
    if raw.starts_with('-') || raw.starts_with('+') {
        return Err(format!("invalid address {raw:?}: signed addresses are not supported").into());
    }
    if let Some(hex) = raw.strip_prefix("0x").or_else(|| raw.strip_prefix("0X")) {
        if hex.is_empty() || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err(format!("invalid hex address {raw:?}").into());
        }
        return u64::from_str_radix(hex, 16)
            .map_err(|_| format!("hex address {raw:?} overflows 64 bits").into());
    }
    if raw.bytes().all(|b| b.is_ascii_digit()) {
        return raw
            .parse::<u64>()
            .map_err(|_| format!("decimal address {raw:?} overflows 64 bits").into());
    }
    if raw.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err(format!(
            "invalid address {raw:?}: prefix hexadecimal addresses with 0x"
        )
        .into());
    }
    Err(format!(
        "invalid address {raw:?}: expected 0x-prefixed hex or non-negative decimal integer"
    )
    .into())
}

fn fmt_hex(value: u64) -> String {
    format!("{value:#x}")
}

fn merge_sorted_unique(a: &[u64], b: &[u64]) -> Vec<u64> {
    let mut merged = Vec::with_capacity(a.len() + b.len());
    merged.extend_from_slice(a);
    merged.extend_from_slice(b);
    merged.sort_unstable();
    merged.dedup();
    merged
}

pub(crate) fn build_symbol_index(
    game: &fathom_input::Game,
    index: &Index,
    options: &BuildIndexOptions,
) -> Result<SymbolIndex> {
    let binary_meta =
        symbol_binary::extract_binary_metadata(&game.library.bytes, &game.library.origin)?;
    let internal = symbol_binary::extract_internal_bounds(&game.library.bytes, &binary_meta)?;
    let external_symbols = match &options.symbols {
        Some(path) => Some(symbol_binary::load_debug_symbols(path, &binary_meta)?),
        None => None,
    };

    build_symbol_index_from_parts(
        &game.library.origin,
        &game.metadata.origin,
        index,
        &binary_meta,
        &internal,
        external_symbols.as_ref(),
        options,
    )
}

pub(crate) fn build_symbol_index_from_parts(
    library_origin: &str,
    metadata_origin: &str,
    index: &Index,
    binary_meta: &BinaryMetadata,
    internal: &symbol_binary::InternalBounds,
    external_symbols: Option<&symbol_binary::DebugSymbols>,
    options: &BuildIndexOptions,
) -> Result<SymbolIndex> {
    let selection = Selection {
        assemblies: options.assemblies.clone(),
        all: options.assemblies.is_empty(),
        ..Selection::default()
    };

    let mut warnings = Vec::new();
    if binary_meta.build_id.is_none() {
        warnings.push(
            "binary has no GNU Build ID or LC_UUID; crash report build verification is unavailable"
                .to_owned(),
        );
    }
    if !selection.all {
        warnings.push(format!(
            "index is filtered to assemblies [{}]; addresses in other assemblies will report as unknown",
            options.assemblies.join(", ")
        ));
    }

    let align: u64 = if index.is_32bit() { 2 } else { 4 };
    let all_il2cpp_starts = index.starts();

    // Prepare merged start tables so next-start bounds can never be looser than IL2CPP starts.
    let dsym_merged_starts: Option<Vec<u64>> = external_symbols
        .filter(|s| s.kind == DebugSymbolKind::MachoDsymSymtab)
        .map(|s| merge_sorted_unique(&s.function_starts, all_il2cpp_starts));
    let macho_fs_merged: Option<Vec<u64>> = (!options.no_unwind_bounds
        && !internal.macho_function_starts.is_empty())
    .then(|| merge_sorted_unique(&internal.macho_function_starts, all_il2cpp_starts));
    let arm_exidx_merged: Option<Vec<u64>> = (!options.no_unwind_bounds
        && !internal.arm_exidx_starts.is_empty())
    .then(|| merge_sorted_unique(&internal.arm_exidx_starts, all_il2cpp_starts));
    let eh_starts_merged: Option<Vec<u64>> = (!options.no_unwind_bounds
        && !internal.elf_eh_frame.is_empty())
    .then(|| {
        let eh_keys: Vec<u64> = internal.elf_eh_frame.keys().copied().collect();
        merge_sorted_unique(&eh_keys, all_il2cpp_starts)
    });

    // Collect bodies grouped by address across selected assemblies, preserving all
    // shared generic instantiations that IL2CPP compiles into the same native body.
    let mut by_address: BTreeMap<u64, Vec<Candidate>> = BTreeMap::new();
    for ty in &index.types {
        if !selection.type_selected(index, ty) {
            continue;
        }
        let assembly = &index.assemblies[ty.assembly].name;
        for method in &index.methods[ty.methods.clone()] {
            if let Some(address) = method.address {
                by_address.entry(address).or_default().push(Candidate {
                    assembly: assembly.clone(),
                    type_name: ty.full_name.clone(),
                    method: method.name.clone(),
                    signature: method.signature.clone(),
                    token: format!("{:#x}", method.token),
                    instance: None,
                    shared_instances: Vec::new(),
                });
            }
            for inst in &method.instances {
                let mut all_args = Vec::with_capacity(1 + inst.shared_arguments.len());
                all_args.push(inst.arguments.clone());
                all_args.extend(inst.shared_arguments.iter().cloned());
                all_args.sort();
                all_args.dedup();
                let (instance, shared_instances) = if all_args.len() > 1 {
                    (None, all_args)
                } else {
                    (all_args.into_iter().next(), Vec::new())
                };
                by_address.entry(inst.address).or_default().push(Candidate {
                    assembly: assembly.clone(),
                    type_name: ty.full_name.clone(),
                    method: method.name.clone(),
                    signature: method.signature.clone(),
                    token: format!("{:#x}", method.token),
                    instance,
                    shared_instances,
                });
            }
        }
    }

    let mut serialized_bodies = Vec::with_capacity(by_address.len());
    let mut counts = BoundsCounts::default();
    let mut debug_matched = 0usize;
    let mut debug_unmatched = 0usize;
    let mut shared_bodies = 0usize;
    let mut fully_shared_generic_bodies = 0usize;

    for (address, mut candidates) in by_address {
        // Deterministic ordering and deduplication of candidates on shared bodies.
        candidates.sort_by(|a, b| {
            (
                &a.assembly,
                &a.type_name,
                &a.method,
                &a.signature,
                &a.token,
                &a.instance,
                &a.shared_instances,
            )
                .cmp(&(
                    &b.assembly,
                    &b.type_name,
                    &b.method,
                    &b.signature,
                    &b.token,
                    &b.instance,
                    &b.shared_instances,
                ))
        });
        candidates.dedup();
        if candidates.is_empty() {
            continue;
        }
        let is_shared =
            candidates.len() > 1 || candidates.iter().any(|c| c.shared_instances.len() > 1);
        if is_shared {
            shared_bodies += 1;
        }
        if candidates.iter().any(is_fully_shared_generic_candidate) {
            fully_shared_generic_bodies += 1;
        }

        let section_end =
            containing_code_section(&binary_meta.code_sections, address).map(|s| s.end);
        let clamp_exact = |size: u64| -> Option<u64> {
            if size == 0 || size > MAX_METHOD_BYTES {
                return None;
            }
            if let Some(se) = section_end
                && address.checked_add(size).is_none_or(|end| end > se)
            {
                return se.checked_sub(address).filter(|&s| s > 0 && s <= MAX_METHOD_BYTES);
            }
            Some(size)
        };

        // Resolve bounds in strict provenance order.
        let mut resolved: Option<(u64, BoundsSource)> = None;

        if let Some(ext) = external_symbols {
            match ext.kind {
                DebugSymbolKind::ElfSymtab => {
                    if let Some(&sz) = ext.exact_sizes.get(&address)
                        && let Some(clamped) = clamp_exact(sz)
                    {
                        resolved = Some((clamped, BoundsSource::DebugSymbol));
                        debug_matched += 1;
                    } else {
                        debug_unmatched += 1;
                    }
                }
                DebugSymbolKind::MachoDsymSymtab => {
                    if ext.function_starts.binary_search(&address).is_ok()
                        && let Some(merged) = dsym_merged_starts.as_deref()
                    {
                        let len = next_start_length(
                            merged,
                            &binary_meta.code_sections,
                            address,
                            align,
                            MAX_METHOD_BYTES,
                        );
                        if len > 0 {
                            resolved = Some((len, BoundsSource::DsymSymtab));
                            debug_matched += 1;
                        } else {
                            debug_unmatched += 1;
                        }
                    } else {
                        debug_unmatched += 1;
                    }
                }
            }
        } else if !options.no_unwind_bounds
            && let Some(embedded) = internal.embedded_elf_symtab.as_ref()
            && let Some(&sz) = embedded.get(&address)
            && let Some(clamped) = clamp_exact(sz)
        {
            resolved = Some((clamped, BoundsSource::DebugSymbol));
        }

        if resolved.is_none() && !options.no_unwind_bounds {
            if let Some(&eh_sz) = internal.elf_eh_frame.get(&address)
                && let Some(clamped) = clamp_exact(eh_sz)
            {
                resolved = Some((clamped, BoundsSource::ElfEhFrame));
            } else if let Some(merged) = macho_fs_merged.as_deref()
                && internal.macho_function_starts.binary_search(&address).is_ok()
            {
                let len = next_start_length(
                    merged,
                    &binary_meta.code_sections,
                    address,
                    align,
                    MAX_METHOD_BYTES,
                );
                if len > 0 {
                    resolved = Some((len, BoundsSource::MachoFunctionStarts));
                }
            } else if let Some(merged) = arm_exidx_merged.as_deref()
                && internal.arm_exidx_starts.binary_search(&address).is_ok()
            {
                let len = next_start_length(
                    merged,
                    &binary_meta.code_sections,
                    address,
                    align,
                    MAX_METHOD_BYTES,
                );
                if len > 0 {
                    resolved = Some((len, BoundsSource::ArmExidx));
                }
            }
        }

        if resolved.is_none() {
            // Fallback to next-start estimate (still bounded by any unwind starts when enabled).
            let starts_for_estimate = eh_starts_merged
                .as_deref()
                .or(macho_fs_merged.as_deref())
                .or(arm_exidx_merged.as_deref())
                .unwrap_or(all_il2cpp_starts);
            let len = next_start_length(
                starts_for_estimate,
                &binary_meta.code_sections,
                address,
                align,
                MAX_METHOD_BYTES,
            );
            if len > 0 {
                resolved = Some((len, BoundsSource::Il2cppNextStartEstimate));
            }
        }

        let (length, bounds_source) = match resolved {
            Some((len, src)) => (Some(len), src),
            None => (None, BoundsSource::Unknown),
        };
        match bounds_source {
            BoundsSource::DebugSymbol => counts.debug_symbol += 1,
            BoundsSource::DsymSymtab => counts.dsym_symtab += 1,
            BoundsSource::ElfEhFrame => counts.elf_eh_frame += 1,
            BoundsSource::MachoFunctionStarts => counts.macho_function_starts += 1,
            BoundsSource::ArmExidx => counts.arm_exidx += 1,
            BoundsSource::Il2cppNextStartEstimate => counts.il2cpp_next_start_estimate += 1,
            BoundsSource::Unknown => counts.unknown += 1,
        }

        serialized_bodies.push(SerializedBody {
            address: fmt_hex(address),
            length,
            bounds_source,
            thumb: index.is_thumb(address),
            candidates,
        });
    }

    let debug_symbols = external_symbols.map(|ext| {
        if !ext.build_id_verified {
            warnings.push(
                "debug symbols could not be verified by build ID because the binary has no build ID"
                    .to_owned(),
            );
        }
        DebugSymbolProvenance {
            origin: ext.origin.clone(),
            kind: ext.kind,
            build_id: ext.build_id.clone(),
            build_id_verified: ext.build_id_verified,
            matched_bodies: debug_matched,
            unmatched_bodies: debug_unmatched,
        }
    });

    if external_symbols.is_none() && counts.debug_symbol == 0 {
        warnings.push(
            "index was built without external debug symbols; in-method offsets use estimated bounds and are marked estimated"
                .to_owned(),
        );
    }

    let strategy = if counts.debug_symbol > 0 {
        "debug_symbol"
    } else if counts.dsym_symtab > 0 {
        "dsym_symtab"
    } else if counts.elf_eh_frame > 0 {
        "elf_eh_frame"
    } else if counts.macho_function_starts > 0 {
        "macho_function_starts"
    } else if counts.arm_exidx > 0 {
        "arm_exidx"
    } else {
        "il2cpp_next_start_estimate"
    }
    .to_owned();

    let stats = IndexStats {
        assemblies: index.assemblies.len(),
        types: index.types.len(),
        methods: index.methods.len(),
        bodies: serialized_bodies.len(),
        shared_bodies,
        fully_shared_generic_bodies,
    };

    Ok(SymbolIndex {
        schema_version: SCHEMA_VERSION,
        format: INDEX_FORMAT.to_owned(),
        fathom_version: env!("CARGO_PKG_VERSION").to_owned(),
        binary: SerializedBinaryInfo {
            format: binary_meta.format.clone(),
            arch: binary_meta.arch.clone(),
            abi: binary_meta.abi.clone(),
            pointer_size: binary_meta.pointer_size,
            module: binary_meta.module.clone(),
            install_name: binary_meta.install_name.clone(),
            build_id: binary_meta.build_id.clone(),
            build_id_kind: binary_meta.build_id_kind,
            preferred_image_base: fmt_hex(binary_meta.preferred_image_base),
            library_origin: library_origin.to_owned(),
            metadata_origin: metadata_origin.to_owned(),
            metadata_version: index.metadata_version,
            segments: binary_meta
                .segments
                .iter()
                .map(|s| SerializedSegment {
                    name: s.name.clone(),
                    vmaddr: fmt_hex(s.vmaddr),
                    vmsize: s.vmsize,
                    file_offset: fmt_hex(s.file_offset),
                    file_size: s.file_size,
                    executable: s.executable,
                    writable: s.writable,
                    align: s.align,
                })
                .collect(),
            code_sections: binary_meta
                .code_sections
                .iter()
                .map(|s| SerializedCodeSection {
                    name: s.name.clone(),
                    start: fmt_hex(s.start),
                    end: fmt_hex(s.end),
                    file_offset: fmt_hex(s.file_offset),
                })
                .collect(),
        },
        bounds: BoundsProvenance {
            strategy,
            debug_symbols,
            counts,
        },
        selection: IndexSelection {
            all: selection.all,
            assemblies: options.assemblies.clone(),
        },
        warnings,
        stats,
        bodies: serialized_bodies,
    })
}

pub(crate) fn load_symbol_index(path: &Path) -> Result<LoadedSymbolIndex> {
    let meta = path
        .metadata()
        .map_err(|e| format!("{}: {e}", path.display()))?;
    if !meta.is_file() || meta.len() > MAX_INDEX_BYTES {
        return Err(format!(
            "{}: symbol index must be a regular file up to {} MiB",
            path.display(),
            MAX_INDEX_BYTES >> 20
        )
        .into());
    }
    let reader = BufReader::new(File::open(path)?);
    let raw: SymbolIndex = serde_json::from_reader(reader)
        .map_err(|e| format!("{}: invalid symbol index JSON: {e}", path.display()))?;
    validate_symbol_index(raw).map_err(|e| format!("{}: {e}", path.display()).into())
}

pub(crate) fn validate_symbol_index(raw: SymbolIndex) -> Result<LoadedSymbolIndex> {
    if raw.format != INDEX_FORMAT {
        return Err(format!(
            "unsupported index format {:?} (expected {:?})",
            raw.format, INDEX_FORMAT
        )
        .into());
    }
    if raw.schema_version != SCHEMA_VERSION {
        return Err(format!(
            "unsupported symbol index schemaVersion {} (supported: {SCHEMA_VERSION})",
            raw.schema_version
        )
        .into());
    }
    if !matches!(raw.binary.format.as_str(), "elf" | "mach-o") {
        return Err(format!("unsupported binary format {:?} in index", raw.binary.format).into());
    }
    if !matches!(raw.binary.arch.as_str(), "aarch64" | "arm") {
        return Err(format!("unsupported architecture {:?} in index", raw.binary.arch).into());
    }
    let expected_ptr = if raw.binary.arch == "arm" { 4 } else { 8 };
    if raw.binary.pointer_size != expected_ptr {
        return Err(format!(
            "inconsistent pointerSize {} for architecture {}",
            raw.binary.pointer_size, raw.binary.arch
        )
        .into());
    }
    let preferred_image_base = parse_address(&raw.binary.preferred_image_base)
        .map_err(|e| format!("invalid binary.preferredImageBase: {e}"))?;
    let normalized_build_id = match &raw.binary.build_id {
        Some(id) => Some(normalize_build_id(id).map_err(|e| format!("invalid binary.buildId: {e}"))?),
        None => None,
    };

    let mut segments = Vec::with_capacity(raw.binary.segments.len());
    for (i, s) in raw.binary.segments.iter().enumerate() {
        let vmaddr = parse_address(&s.vmaddr)
            .map_err(|e| format!("invalid binary.segments[{i}].vmaddr: {e}"))?;
        let file_offset = parse_address(&s.file_offset)
            .map_err(|e| format!("invalid binary.segments[{i}].fileOffset: {e}"))?;
        if vmaddr.checked_add(s.vmsize).is_none() || file_offset.checked_add(s.file_size).is_none()
        {
            return Err(format!("binary.segments[{i}] address or file range overflows u64").into());
        }
        segments.push(SegmentLayout {
            name: s.name.clone(),
            vmaddr,
            vmsize: s.vmsize,
            file_offset,
            file_size: s.file_size,
            executable: s.executable,
            writable: s.writable,
            align: s.align,
        });
    }

    let mut code_sections = Vec::with_capacity(raw.binary.code_sections.len());
    for (i, s) in raw.binary.code_sections.iter().enumerate() {
        let start = parse_address(&s.start)
            .map_err(|e| format!("invalid binary.codeSections[{i}].start: {e}"))?;
        let end = parse_address(&s.end)
            .map_err(|e| format!("invalid binary.codeSections[{i}].end: {e}"))?;
        let file_offset = parse_address(&s.file_offset)
            .map_err(|e| format!("invalid binary.codeSections[{i}].fileOffset: {e}"))?;
        if end <= start {
            return Err(format!(
                "invalid binary.codeSections[{i}] ({}): end <= start",
                s.name
            )
            .into());
        }
        code_sections.push(CodeSection {
            name: s.name.clone(),
            start,
            end,
            file_offset,
        });
    }

    let mut bodies = Vec::with_capacity(raw.bodies.len());
    let mut prev_addr: Option<u64> = None;
    for (i, b) in raw.bodies.iter().enumerate() {
        let address = parse_address(&b.address)
            .map_err(|e| format!("invalid bodies[{i}].address: {e}"))?;
        if let Some(prev) = prev_addr
            && address <= prev
        {
            return Err(format!(
                "bodies must be sorted in strictly ascending address order (bodies[{i}] = {address:#x} <= {prev:#x})"
            )
            .into());
        }
        prev_addr = Some(address);
        if b.candidates.is_empty() {
            return Err(format!("bodies[{i}] at {address:#x} has no candidates").into());
        }
        if let Some(len) = b.length {
            if len == 0 {
                return Err(format!("bodies[{i}] at {address:#x} has zero length; omit null/unknown length instead").into());
            }
            if address.checked_add(len).is_none() {
                return Err(format!("bodies[{i}] at {address:#x} length overflows u64").into());
            }
        }
        bodies.push(IndexedBody {
            address,
            length: b.length,
            bounds_source: b.bounds_source,
            thumb: b.thumb,
            candidates: b.candidates.clone(),
        });
    }

    Ok(LoadedSymbolIndex {
        raw,
        preferred_image_base,
        normalized_build_id,
        segments,
        code_sections,
        bodies,
    })
}

// ---------------------------------------------------------------------------
// Symbolication lookup
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub(crate) enum AddressKind {
    StaticVa,
    ModuleOffset,
    RuntimePc,
    FileOffset,
}

impl AddressKind {
    fn parse(raw: &str) -> Result<Self> {
        match raw {
            "va" | "static-va" | "static_va" | "vaddr" => Ok(Self::StaticVa),
            "offset" | "module-offset" | "module_offset" | "rva" => Ok(Self::ModuleOffset),
            "runtime" | "runtime-pc" | "runtime_pc" | "pc" => Ok(Self::RuntimePc),
            "file-offset" | "file_offset" => Ok(Self::FileOffset),
            _ => Err(format!(
                "unknown address kind {raw:?}: expected va, module-offset, runtime-pc, or file-offset"
            )
            .into()),
        }
    }
}

#[derive(Clone, Debug)]
pub(crate) struct FrameRequest {
    pub(crate) frame_index: Option<usize>,
    pub(crate) raw_address: String,
    pub(crate) kind: AddressKind,
    pub(crate) load_address: Option<String>,
    pub(crate) slide: Option<String>,
    /// The address is where a call returns to, not where execution is.
    pub(crate) return_address: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub(crate) enum FrameStatus {
    Resolved,
    Estimated,
    Ambiguous,
    Unknown,
    OutOfRange,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub(crate) enum MatchKind {
    ExactStart,
    InMethod,
    None,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub(crate) enum Confidence {
    Exact,
    High,
    Medium,
    Low,
    Ambiguous,
    None,
}

#[derive(Clone, Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct FrameInputEcho {
    pub(crate) raw: String,
    pub(crate) kind: AddressKind,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) load_address: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) slide: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) thumb_bit_set: Option<bool>,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub(crate) return_address: bool,
}

#[derive(Clone, Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct ResolvedAddress {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) static_va: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) module_offset: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) file_offset: Option<String>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub(crate) enum GenericSharingKind {
    SharedBody,
    MultiInstantiation,
    FullyShared,
    CanonicalObject,
}

fn is_fully_shared_generic_candidate(candidate: &Candidate) -> bool {
    let has_marker = |s: &str| s.contains("__Il2CppFullySharedGeneric");
    candidate.instance.as_deref().is_some_and(has_marker)
        || candidate.shared_instances.iter().any(|s| has_marker(s))
}

fn has_canonical_object_generic_arg(candidate: &Candidate) -> bool {
    let has_obj = |s: &str| {
        s == "Object"
            || s.contains("<Object>")
            || s.contains("<Object,")
            || s.contains(", Object>")
            || s.contains(", Object,")
            || s.starts_with("Object,")
            || s.ends_with(", Object")
    };
    candidate.instance.as_deref().is_some_and(has_obj)
        || candidate.shared_instances.iter().any(|s| has_obj(s))
}

#[derive(Clone, Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct FrameResult {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) frame_index: Option<usize>,
    pub(crate) status: FrameStatus,
    pub(crate) match_kind: MatchKind,
    pub(crate) confidence: Confidence,
    pub(crate) estimated: bool,
    pub(crate) evidence_source: String,
    pub(crate) input: FrameInputEcho,
    pub(crate) resolved_address: ResolvedAddress,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) section: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) assembly: Option<String>,
    #[serde(rename = "type", skip_serializing_if = "Option::is_none")]
    pub(crate) type_name: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) method: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) signature: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) token: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) instance: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) start_address: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) end_address: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) offset: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) length: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) bounds_source: Option<BoundsSource>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) thumb: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) generic_sharing: Option<GenericSharingKind>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub(crate) shared_generic_instances: Vec<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub(crate) candidates: Vec<Candidate>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) reason: Option<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub(crate) warnings: Vec<String>,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct SymbolicateBinarySummary<'a> {
    format: &'a str,
    arch: &'a str,
    abi: &'a str,
    module: &'a str,
    build_id: Option<&'a str>,
    build_id_kind: BuildIdKind,
    preferred_image_base: &'a str,
    bounds_strategy: &'a str,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct VerificationSummary {
    build_id_status: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    expected_build_id: Option<String>,
    module_status: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    expected_module: Option<String>,
    arch_status: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    expected_arch: Option<String>,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct SymbolicateResponse<'a> {
    schema_version: u32,
    binary: SymbolicateBinarySummary<'a>,
    verification: VerificationSummary,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    warnings: Vec<String>,
    results: Vec<FrameResult>,
}

impl LoadedSymbolIndex {
    pub(crate) fn verify_identity(
        &self,
        expected_build_id: Option<&str>,
        expected_module: Option<&str>,
        expected_arch: Option<&str>,
    ) -> Result<VerificationSummary> {
        let build_id_status = if let Some(expected_raw) = expected_build_id {
            let expected_norm = normalize_build_id(expected_raw)?;
            match &self.normalized_build_id {
                Some(actual_norm) if actual_norm == &expected_norm => "verified",
                Some(_) => {
                    return Err(format!(
                        "build ID mismatch: report expects {expected_raw}, index has {}",
                        self.raw.binary.build_id.as_deref().unwrap_or("<missing>")
                    )
                    .into());
                }
                None => {
                    return Err(format!(
                        "build ID unverifiable: report expects {expected_raw}, but index has no build ID / UUID"
                    )
                    .into());
                }
            }
        } else if self.normalized_build_id.is_some() {
            "not_checked"
        } else {
            "missing_in_index"
        };

        let module_status = if let Some(expected) = expected_module {
            let expected_trimmed = expected.trim();
            if expected_trimmed.is_empty() {
                return Err("expected module name must not be empty".into());
            }
            let matches_module = expected_trimmed.eq_ignore_ascii_case(&self.raw.binary.module)
                || self
                    .raw
                    .binary
                    .install_name
                    .as_deref()
                    .is_some_and(|install| expected_trimmed.eq_ignore_ascii_case(install));
            if !matches_module {
                return Err(format!(
                    "module mismatch: report expects {:?}, index is for {:?}",
                    expected_trimmed, self.raw.binary.module
                )
                .into());
            }
            "verified"
        } else {
            "not_checked"
        };

        let arch_status = if let Some(expected) = expected_arch {
            if !arch_matches(expected, &self.raw.binary.arch, &self.raw.binary.abi) {
                return Err(format!(
                    "architecture mismatch: report expects {:?}, index is {} ({})",
                    expected, self.raw.binary.arch, self.raw.binary.abi
                )
                .into());
            }
            "verified"
        } else {
            "not_checked"
        };

        Ok(VerificationSummary {
            build_id_status,
            expected_build_id: expected_build_id.map(str::to_owned),
            module_status,
            expected_module: expected_module.map(str::to_owned),
            arch_status,
            expected_arch: expected_arch.map(str::to_owned),
        })
    }

    fn file_offset_for_va(&self, va: u64) -> Option<u64> {
        self.segments.iter().find_map(|seg| {
            let delta = va.checked_sub(seg.vmaddr)?;
            (delta < seg.file_size).then(|| seg.file_offset + delta)
        })
    }

    fn va_for_file_offset(&self, file_offset: u64) -> Option<u64> {
        self.segments.iter().find_map(|seg| {
            let delta = file_offset.checked_sub(seg.file_offset)?;
            (delta < seg.file_size).then(|| seg.vmaddr + delta)
        })
    }

    fn containing_segment(&self, va: u64) -> Option<&SegmentLayout> {
        self.segments.iter().find(|seg| {
            va.checked_sub(seg.vmaddr)
                .is_some_and(|delta| delta < seg.vmsize)
        })
    }

    fn containing_code_section(&self, va: u64) -> Option<&CodeSection> {
        containing_code_section(&self.code_sections, va)
    }

    pub(crate) fn symbolicate(&self, req: &FrameRequest) -> Result<FrameResult> {
        let input_val = parse_address(&req.raw_address)?;
        let load_addr_val = req
            .load_address
            .as_deref()
            .map(parse_address)
            .transpose()?;
        let slide_val = req.slide.as_deref().map(parse_address).transpose()?;

        if load_addr_val.is_some() && slide_val.is_some() {
            return Err("cannot specify both --load-address and --slide".into());
        }
        match req.kind {
            AddressKind::RuntimePc => {
                if load_addr_val.is_none() && slide_val.is_none() {
                    return Err(
                        "runtime PC address requires --load-address or --slide to convert ASLR address"
                            .into(),
                    );
                }
            }
            AddressKind::StaticVa | AddressKind::ModuleOffset | AddressKind::FileOffset => {
                if load_addr_val.is_some() || slide_val.is_some() {
                    return Err(format!(
                        "address kind {:?} cannot be combined with --load-address or --slide",
                        req.kind
                    )
                    .into());
                }
            }
        }

        let is_arm32 = self.raw.binary.arch == "arm";
        let base = self.preferred_image_base;
        let mut echo = FrameInputEcho {
            raw: req.raw_address.clone(),
            kind: req.kind,
            load_address: load_addr_val.map(fmt_hex),
            slide: slide_val.map(fmt_hex),
            thumb_bit_set: None,
            return_address: req.return_address,
        };

        let make_non_match = |status: FrameStatus,
                              echo: FrameInputEcho,
                              resolved: ResolvedAddress,
                              section: Option<String>,
                              reason: String,
                              warnings: Vec<String>| FrameResult {
            frame_index: req.frame_index,
            status,
            match_kind: MatchKind::None,
            confidence: Confidence::None,
            estimated: false,
            evidence_source: "binary_layout".to_owned(),
            input: echo,
            resolved_address: resolved,
            section,
            assembly: None,
            type_name: None,
            method: None,
            signature: None,
            token: None,
            instance: None,
            start_address: None,
            end_address: None,
            offset: None,
            length: None,
            bounds_source: None,
            thumb: None,
            generic_sharing: None,
            shared_generic_instances: Vec::new(),
            candidates: Vec::new(),
            reason: Some(reason),
            warnings,
        };

        // Step 1: Convert input address into static virtual address space.
        let (static_va, module_offset, file_offset) = match req.kind {
            AddressKind::StaticVa => {
                let mod_off = input_val.checked_sub(base);
                let foff = self.file_offset_for_va(input_val);
                if mod_off.is_none() {
                    let hint = if base > 0 {
                        format!(
                            "static virtual address {input_val:#x} is below preferred image base {base:#x}; if this is a module-relative offset pass --offset or --address-kind module-offset"
                        )
                    } else {
                        format!("static virtual address {input_val:#x} is below preferred image base {base:#x}")
                    };
                    return Ok(make_non_match(
                        FrameStatus::OutOfRange,
                        echo,
                        ResolvedAddress {
                            static_va: Some(fmt_hex(input_val)),
                            module_offset: None,
                            file_offset: foff.map(fmt_hex),
                        },
                        None,
                        hint,
                        Vec::new(),
                    ));
                }
                (input_val, mod_off, foff)
            }
            AddressKind::ModuleOffset => {
                let Some(va) = base.checked_add(input_val) else {
                    return Ok(make_non_match(
                        FrameStatus::OutOfRange,
                        echo,
                        ResolvedAddress {
                            static_va: None,
                            module_offset: Some(fmt_hex(input_val)),
                            file_offset: None,
                        },
                        None,
                        format!(
                            "module offset {input_val:#x} + preferred image base {base:#x} overflows 64 bits"
                        ),
                        Vec::new(),
                    ));
                };
                let foff = self.file_offset_for_va(va);
                (va, Some(input_val), foff)
            }
            AddressKind::RuntimePc => {
                if let Some(load_addr) = load_addr_val {
                    let Some(mod_off) = input_val.checked_sub(load_addr) else {
                        return Ok(make_non_match(
                            FrameStatus::OutOfRange,
                            echo,
                            ResolvedAddress {
                                static_va: None,
                                module_offset: None,
                                file_offset: None,
                            },
                            None,
                            format!(
                                "runtime PC {input_val:#x} is below module load address {load_addr:#x}"
                            ),
                            Vec::new(),
                        ));
                    };
                    let Some(va) = base.checked_add(mod_off) else {
                        return Ok(make_non_match(
                            FrameStatus::OutOfRange,
                            echo,
                            ResolvedAddress {
                                static_va: None,
                                module_offset: Some(fmt_hex(mod_off)),
                                file_offset: None,
                            },
                            None,
                            format!(
                                "module offset {mod_off:#x} + preferred image base {base:#x} overflows 64 bits"
                            ),
                            Vec::new(),
                        ));
                    };
                    let foff = self.file_offset_for_va(va);
                    (va, Some(mod_off), foff)
                } else {
                    let slide = slide_val.expect("checked above");
                    let Some(va) = input_val.checked_sub(slide) else {
                        return Ok(make_non_match(
                            FrameStatus::OutOfRange,
                            echo,
                            ResolvedAddress {
                                static_va: None,
                                module_offset: None,
                                file_offset: None,
                            },
                            None,
                            format!("runtime PC {input_val:#x} is below ASLR slide {slide:#x}"),
                            Vec::new(),
                        ));
                    };
                    let mod_off = va.checked_sub(base);
                    let foff = self.file_offset_for_va(va);
                    if mod_off.is_none() {
                        return Ok(make_non_match(
                            FrameStatus::OutOfRange,
                            echo,
                            ResolvedAddress {
                                static_va: Some(fmt_hex(va)),
                                module_offset: None,
                                file_offset: foff.map(fmt_hex),
                            },
                            None,
                            format!(
                                "unslid address {va:#x} (PC {input_val:#x} - slide {slide:#x}) is below preferred image base {base:#x}"
                            ),
                            Vec::new(),
                        ));
                    }
                    (va, mod_off, foff)
                }
            }
            AddressKind::FileOffset => {
                let Some(va) = self.va_for_file_offset(input_val) else {
                    return Ok(make_non_match(
                        FrameStatus::OutOfRange,
                        echo,
                        ResolvedAddress {
                            static_va: None,
                            module_offset: None,
                            file_offset: Some(fmt_hex(input_val)),
                        },
                        None,
                        format!(
                            "file offset {input_val:#x} is not mapped by any loaded segment"
                        ),
                        Vec::new(),
                    ));
                };
                let mod_off = va.checked_sub(base);
                (va, mod_off, Some(input_val))
            }
        };

        // Step 2: Architecture-specific normalization & bounds checks.
        let mut warnings = Vec::new();
        let lookup_va = if is_arm32 {
            if static_va > u64::from(u32::MAX) {
                return Ok(make_non_match(
                    FrameStatus::OutOfRange,
                    echo,
                    ResolvedAddress {
                        static_va: Some(fmt_hex(static_va)),
                        module_offset: module_offset.map(fmt_hex),
                        file_offset: file_offset.map(fmt_hex),
                    },
                    None,
                    format!("address {static_va:#x} exceeds 32-bit ARM address space"),
                    warnings,
                ));
            }
            let thumb_bit = (static_va & 1) != 0;
            echo.thumb_bit_set = Some(thumb_bit);
            static_va & !1
        } else {
            if !static_va.is_multiple_of(4) {
                warnings.push(format!(
                    "address {static_va:#x} is not 4-byte aligned for AArch64 instructions"
                ));
            }
            static_va
        };
        // A return address is the instruction after the call. When the call is a
        // method's last instruction (a throw helper), that is already the next
        // method, so look up an address inside the call instead. Thumb calls can
        // be 2 bytes long; 2 bytes back is inside every ARM32 call.
        let lookup_va = if req.return_address {
            lookup_va.saturating_sub(if is_arm32 { 2 } else { 4 })
        } else {
            lookup_va
        };

        let resolved_addr = ResolvedAddress {
            static_va: Some(fmt_hex(lookup_va)),
            module_offset: lookup_va.checked_sub(base).map(fmt_hex),
            file_offset: self.file_offset_for_va(lookup_va).map(fmt_hex),
        };

        // Step 3: Check loaded segment and executable code section membership.
        let seg = self.containing_segment(lookup_va);
        let code_sec = self.containing_code_section(lookup_va);
        if seg.is_none() && code_sec.is_none() {
            return Ok(make_non_match(
                FrameStatus::OutOfRange,
                echo,
                resolved_addr,
                None,
                format!(
                    "address {lookup_va:#x} is outside all loaded segments of {}",
                    self.raw.binary.module
                ),
                warnings,
            ));
        }
        let section_name = match code_sec {
            Some(sec) => Some(sec.name.clone()),
            None => {
                // Only fall back to executable segment if the index has no code sections recorded.
                if self.code_sections.is_empty() && seg.is_some_and(|s| s.executable) {
                    seg.and_then(|s| s.name.clone())
                } else {
                    let seg_label = seg.and_then(|s| s.name.clone());
                    let detail = if seg.is_some_and(|s| s.executable) {
                        format!(
                            "address {lookup_va:#x} is in an executable segment outside recorded code sections"
                        )
                    } else {
                        format!("address {lookup_va:#x} is in a non-executable segment")
                    };
                    return Ok(make_non_match(
                        FrameStatus::OutOfRange,
                        echo,
                        resolved_addr,
                        seg_label,
                        detail,
                        warnings,
                    ));
                }
            }
        };

        // Step 4: Deterministic O(log N) lookup in sorted indexed bodies.
        let idx = self.bodies.partition_point(|b| b.address <= lookup_va);
        if idx == 0 {
            return Ok(make_non_match(
                FrameStatus::Unknown,
                echo,
                resolved_addr,
                section_name.clone(),
                format!(
                    "address {lookup_va:#x} is in executable section {} before the first indexed IL2CPP method",
                    section_name.as_deref().unwrap_or("<exec>")
                ),
                warnings,
            ));
        }

        let body = &self.bodies[idx - 1];
        let offset = lookup_va - body.address;

        // Verify the address is in the same code section as the candidate body.
        let body_sec = self.containing_code_section(body.address);
        if let (Some(addr_sec), Some(b_sec)) = (code_sec, body_sec)
            && addr_sec.start != b_sec.start
        {
            return Ok(make_non_match(
                FrameStatus::Unknown,
                echo,
                resolved_addr,
                section_name.clone(),
                format!(
                    "address {lookup_va:#x} is in executable section {} with no indexed IL2CPP method at or before it in that section",
                    addr_sec.name
                ),
                warnings,
            ));
        }

        if offset > 0 {
            match body.length {
                None => {
                    return Ok(make_non_match(
                        FrameStatus::Unknown,
                        echo,
                        resolved_addr,
                        section_name,
                        format!(
                            "preceding IL2CPP method at {:#x} has unknown length; interior offset +{offset:#x} cannot be verified",
                            body.address
                        ),
                        warnings,
                    ));
                }
                Some(len) if offset >= len => {
                    return Ok(make_non_match(
                        FrameStatus::Unknown,
                        echo,
                        resolved_addr,
                        section_name,
                        format!(
                            "address {lookup_va:#x} falls in a gap past preceding IL2CPP method [{:#x}, {:#x}) (bounds source: {:?})",
                            body.address,
                            body.address + len,
                            body.bounds_source
                        ),
                        warnings,
                    ));
                }
                Some(_) => {}
            }
        }

        // Step 5: Compute alignment notes, confidence, provenance, and ambiguity.
        if is_arm32 {
            if !req.return_address && !body.thumb && !lookup_va.is_multiple_of(4) {
                warnings.push(format!(
                    "address {lookup_va:#x} is not 4-byte aligned for non-Thumb ARM method"
                ));
            }
            if offset == 0 && echo.thumb_bit_set == Some(true) && !body.thumb {
                warnings.push(
                    "input address had Thumb bit 0 set, but indexed method entry is ARM mode"
                        .to_owned(),
                );
            }
        }

        if offset == 0
            && !req.return_address
            && let Some(previous) = idx.checked_sub(2).map(|i| &self.bodies[i])
            && previous.length.is_some_and(|len| previous.address + len == lookup_va)
        {
            warnings.push(format!(
                "{lookup_va:#x} is also the end of the preceding method at {:#x}; if this is a caller frame's return address, pass returnAddress (--return-address)",
                previous.address
            ));
        }

        let match_kind = if offset == 0 {
            MatchKind::ExactStart
        } else {
            MatchKind::InMethod
        };
        let single_method_shared_generic =
            body.candidates.len() == 1 && body.candidates[0].shared_instances.len() > 1;
        let multi_method_shared = body.candidates.len() > 1;
        let fully_shared_generic =
            body.candidates.len() == 1 && is_fully_shared_generic_candidate(&body.candidates[0]);
        let canonical_object_generic = body.candidates.len() == 1
            && !single_method_shared_generic
            && !fully_shared_generic
            && has_canonical_object_generic_arg(&body.candidates[0]);
        let is_shared =
            single_method_shared_generic || multi_method_shared || fully_shared_generic;
        let generic_sharing = if multi_method_shared {
            Some(GenericSharingKind::SharedBody)
        } else if single_method_shared_generic {
            Some(GenericSharingKind::MultiInstantiation)
        } else if fully_shared_generic {
            Some(GenericSharingKind::FullyShared)
        } else if canonical_object_generic {
            warnings.push(
                "IL2CPP reference-type generic sharing may execute this canonical Object body for any reference-type instantiation"
                    .to_owned(),
            );
            Some(GenericSharingKind::CanonicalObject)
        } else {
            None
        };
        let unaligned_arm64 = !is_arm32 && !static_va.is_multiple_of(4);

        let shared_desc = if multi_method_shared {
            let total: usize = body
                .candidates
                .iter()
                .map(|c| c.shared_instances.len().max(1))
                .sum();
            format!(
                "native body at {:#x} is shared by {} managed methods ({} total candidates)",
                body.address,
                body.candidates.len(),
                total
            )
        } else if single_method_shared_generic {
            let c = &body.candidates[0];
            format!(
                "shared generic body: {}.{} is shared by {} generic instantiations",
                c.type_name,
                c.method,
                c.shared_instances.len()
            )
        } else {
            let c = &body.candidates[0];
            format!(
                "IL2CPP fully shared generic body: {}.{}<{}> shares native code across multiple concrete type arguments",
                c.type_name,
                c.method,
                c.instance.as_deref().unwrap_or("__Il2CppFullySharedGenericType")
            )
        };

        let (status, confidence, estimated, evidence_source, reason) = match match_kind {
            MatchKind::ExactStart => {
                let ev = match body.bounds_source {
                    BoundsSource::DebugSymbol => "il2cpp_registration+debug_symbol",
                    BoundsSource::DsymSymtab => "il2cpp_registration+dsym_symtab",
                    _ => "il2cpp_registration",
                };
                if is_shared {
                    (
                        FrameStatus::Ambiguous,
                        Confidence::Ambiguous,
                        false,
                        ev.to_owned(),
                        Some(shared_desc),
                    )
                } else {
                    (
                        FrameStatus::Resolved,
                        Confidence::Exact,
                        false,
                        ev.to_owned(),
                        None,
                    )
                }
            }
            MatchKind::InMethod => {
                let (ev, base_conf, base_est, est_note) = match body.bounds_source {
                    BoundsSource::DebugSymbol => (
                        "il2cpp_registration+debug_symbol",
                        Confidence::High,
                        false,
                        None,
                    ),
                    BoundsSource::DsymSymtab => (
                        "il2cpp_registration+dsym_symtab",
                        Confidence::Medium,
                        true,
                        Some("method end is bounded by the next dSYM symbol in the code section (may include trailing alignment padding)".to_owned()),
                    ),
                    BoundsSource::ElfEhFrame => (
                        "il2cpp_registration+elf_eh_frame",
                        Confidence::Medium,
                        true,
                        Some("index has no external debug symbols; in-method range is bounded by stripped ELF .eh_frame unwind info".to_owned()),
                    ),
                    BoundsSource::MachoFunctionStarts => (
                        "il2cpp_registration+macho_function_starts",
                        Confidence::Medium,
                        true,
                        Some("index has no external debug symbols; in-method range is bounded by stripped Mach-O LC_FUNCTION_STARTS".to_owned()),
                    ),
                    BoundsSource::ArmExidx => (
                        "il2cpp_registration+arm_exidx",
                        Confidence::Medium,
                        true,
                        Some("index has no external debug symbols; in-method range is bounded by stripped ELF .ARM.exidx unwind entries".to_owned()),
                    ),
                    BoundsSource::Il2cppNextStartEstimate | BoundsSource::Unknown => (
                        "il2cpp_registration+next_start_estimate",
                        Confidence::Low,
                        true,
                        Some("in-method range is estimated up to the next registered IL2CPP method start and may include padding or unindexed native helpers".to_owned()),
                    ),
                };
                if is_shared {
                    let mut msg = shared_desc;
                    if let Some(note) = est_note {
                        msg.push_str("; ");
                        msg.push_str(&note);
                    }
                    (
                        FrameStatus::Ambiguous,
                        Confidence::Ambiguous,
                        base_est || unaligned_arm64,
                        ev.to_owned(),
                        Some(msg),
                    )
                } else if base_est || unaligned_arm64 {
                    let conf = if unaligned_arm64 {
                        Confidence::Low
                    } else {
                        base_conf
                    };
                    (
                        FrameStatus::Estimated,
                        conf,
                        true,
                        ev.to_owned(),
                        est_note.or_else(|| {
                            Some("unaligned AArch64 instruction address inside method range".to_owned())
                        }),
                    )
                } else {
                    (FrameStatus::Resolved, base_conf, false, ev.to_owned(), None)
                }
            }
            MatchKind::None => unreachable!(),
        };

        let (assembly, type_name, method, signature, token, instance, shared_generic_instances) =
            if !multi_method_shared {
                let c = &body.candidates[0];
                (
                    Some(c.assembly.clone()),
                    Some(c.type_name.clone()),
                    Some(c.method.clone()),
                    Some(c.signature.clone()),
                    Some(c.token.clone()),
                    c.instance.clone(),
                    c.shared_instances.clone(),
                )
            } else {
                (None, None, None, None, None, None, Vec::new())
            };

        Ok(FrameResult {
            frame_index: req.frame_index,
            status,
            match_kind,
            confidence,
            estimated,
            evidence_source,
            input: echo,
            resolved_address: resolved_addr,
            section: section_name,
            assembly,
            type_name,
            method,
            signature,
            token,
            instance,
            start_address: Some(fmt_hex(body.address)),
            end_address: body.length.map(|len| fmt_hex(body.address + len)),
            offset: Some(offset),
            length: body.length,
            bounds_source: Some(body.bounds_source),
            thumb: is_arm32.then_some(body.thumb),
            generic_sharing,
            shared_generic_instances,
            candidates: body.candidates.clone(),
            reason,
            warnings,
        })
    }
}

fn arch_matches(expected: &str, arch: &str, abi: &str) -> bool {
    let e = expected.trim().to_ascii_lowercase();
    if e == arch || e == abi {
        return true;
    }
    match arch {
        "aarch64" => matches!(e.as_str(), "arm64" | "aarch64")
            || (abi == "arm64-v8a" && e == "arm64-v8a")
            || (abi == "arm64e" && e == "arm64e"),
        "arm" => matches!(e.as_str(), "arm" | "arm32" | "armv7" | "armv7a" | "armeabi-v7a"),
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Batch JSON input parsing
// ---------------------------------------------------------------------------

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct BatchFrameEntry {
    #[serde(default)]
    frame_index: Option<usize>,
    #[serde(default)]
    address: Option<String>,
    #[serde(default, alias = "moduleOffset")]
    offset: Option<String>,
    #[serde(default)]
    runtime_pc: Option<String>,
    #[serde(default)]
    file_offset: Option<String>,
    #[serde(default)]
    kind: Option<String>,
    #[serde(default)]
    load_address: Option<String>,
    #[serde(default)]
    slide: Option<String>,
    #[serde(default)]
    build_id: Option<String>,
    #[serde(default)]
    uuid: Option<String>,
    #[serde(default)]
    module: Option<String>,
    #[serde(default)]
    arch: Option<String>,
    #[serde(default)]
    return_address: Option<bool>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct BatchEnvelope {
    #[serde(default)]
    build_id: Option<String>,
    #[serde(default)]
    uuid: Option<String>,
    #[serde(default)]
    module: Option<String>,
    #[serde(default)]
    arch: Option<String>,
    #[serde(default)]
    load_address: Option<String>,
    #[serde(default)]
    slide: Option<String>,
    #[serde(default)]
    address_kind: Option<String>,
    #[serde(default)]
    return_address: Option<bool>,
    frames: Vec<BatchFrameEntry>,
}

enum BatchInput {
    Envelope(BatchEnvelope),
    List(Vec<BatchFrameEntry>),
}

fn read_frames_input(path: &str) -> Result<BatchInput> {
    let mut bytes = Vec::new();
    if path == "-" {
        io::stdin()
            .lock()
            .take(MAX_FRAMES_INPUT_BYTES + 1)
            .read_to_end(&mut bytes)?;
    } else {
        let p = Path::new(path);
        let meta = p
            .metadata()
            .map_err(|e| format!("{}: {e}", p.display()))?;
        if !meta.is_file() || meta.len() > MAX_FRAMES_INPUT_BYTES {
            return Err(format!(
                "{}: frames input must be a regular file up to {} MiB",
                p.display(),
                MAX_FRAMES_INPUT_BYTES >> 20
            )
            .into());
        }
        File::open(p)?
            .take(MAX_FRAMES_INPUT_BYTES + 1)
            .read_to_end(&mut bytes)?;
    }
    if bytes.len() as u64 > MAX_FRAMES_INPUT_BYTES {
        return Err("frames input exceeded size limit".into());
    }
    // Not an untagged enum: its error would hide which field is wrong.
    let is_list = bytes.iter().find(|b| !b.is_ascii_whitespace()) == Some(&b'[');
    if is_list {
        serde_json::from_slice(&bytes).map(BatchInput::List)
    } else {
        serde_json::from_slice(&bytes).map(BatchInput::Envelope)
    }
    .map_err(|e| format!("invalid --frames JSON input: {e}").into())
}

// ---------------------------------------------------------------------------
// CLI entrypoints
// ---------------------------------------------------------------------------

pub(crate) fn index_command(
    program: &str,
    args: impl Iterator<Item = OsString>,
    out: &mut dyn Write,
) -> Result<()> {
    let mut inputs: Vec<PathBuf> = Vec::new();
    let mut output: Option<PathBuf> = None;
    let mut symbols: Option<PathBuf> = None;
    let mut abi = AbiPreference::Auto;
    let mut assemblies: Vec<String> = Vec::new();
    let mut no_unwind_bounds = false;
    let mut pretty = false;
    let mut quiet = false;

    let mut args = args;
    while let Some(arg) = args.next() {
        let Some(text) = arg.to_str() else {
            inputs.push(PathBuf::from(arg));
            continue;
        };
        if matches!(text, "-h" | "--help") {
            writeln!(out, "{}", SYMBOL_INDEX_HELP.replace("PROGRAM", program))?;
            return Ok(());
        }
        let mut value = |flag: &str| -> Result<String> {
            args.next()
                .and_then(|v| v.into_string().ok())
                .ok_or_else(|| format!("{flag} requires a UTF-8 value").into())
        };
        match text {
            "-o" | "--output" => {
                if output.is_some() {
                    return Err("duplicate -o / --output option".into());
                }
                output = Some(PathBuf::from(value(text)?));
            }
            "--symbols" => {
                if symbols.is_some() {
                    return Err("duplicate --symbols option".into());
                }
                symbols = Some(PathBuf::from(value(text)?));
            }
            "--abi" => {
                let raw = value(text)?;
                abi = match raw.as_str() {
                    "arm64-v8a" | "arm64" | "aarch64" => AbiPreference::Arm64,
                    "armeabi-v7a" | "arm32" | "arm" => AbiPreference::Arm32,
                    _ => {
                        return Err(format!(
                            "unsupported --abi {raw:?}: expected arm64-v8a or armeabi-v7a"
                        )
                        .into());
                    }
                };
            }
            "-a" | "--assembly" => {
                let name = value(text)?;
                assemblies.push(name.strip_suffix(".dll").unwrap_or(&name).to_owned());
            }
            "--no-unwind-bounds" => no_unwind_bounds = true,
            "--pretty" => pretty = true,
            "-q" | "--quiet" => quiet = true,
            _ if text.starts_with('-') && text.len() > 1 => {
                return Err(format!("unknown option {text} for symbol-index").into());
            }
            _ => inputs.push(PathBuf::from(text)),
        }
    }

    let game = fathom_input::load_with_abi(&inputs, abi)?;
    let il2cpp_index = Index::build(&game.library.bytes, &game.metadata.bytes)?;
    let symbol_index = build_symbol_index(
        &game,
        &il2cpp_index,
        &BuildIndexOptions {
            symbols,
            assemblies,
            no_unwind_bounds,
        },
    )?;

    if !quiet {
        eprintln!(
            "fathom symbol-index: {} ({}, buildId={}), {} bodies ({} shared), bounds={}",
            symbol_index.binary.module,
            symbol_index.binary.abi,
            symbol_index.binary.build_id.as_deref().unwrap_or("missing"),
            symbol_index.stats.bodies,
            symbol_index.stats.shared_bodies,
            symbol_index.bounds.strategy,
        );
        for warning in &symbol_index.warnings {
            eprintln!("fathom symbol-index: warning: {warning}");
        }
    }

    if let Some(path) = output {
        if let Some(parent) = path.parent()
            && !parent.as_os_str().is_empty()
        {
            std::fs::create_dir_all(parent)?;
        }
        let mut writer = BufWriter::new(File::create(&path)?);
        if pretty {
            serde_json::to_writer_pretty(&mut writer, &symbol_index)?;
        } else {
            serde_json::to_writer(&mut writer, &symbol_index)?;
        }
        writer.write_all(b"\n")?;
        writer.flush()?;
    } else {
        if pretty {
            serde_json::to_writer_pretty(&mut *out, &symbol_index)?;
        } else {
            serde_json::to_writer(&mut *out, &symbol_index)?;
        }
        out.write_all(b"\n")?;
    }
    Ok(())
}

pub(crate) fn symbolicate_command(
    program: &str,
    args: impl Iterator<Item = OsString>,
    out: &mut dyn Write,
) -> Result<()> {
    let mut index_path: Option<PathBuf> = None;
    let mut raw_addresses: Vec<(Option<AddressKind>, String)> = Vec::new();
    let mut default_kind: Option<AddressKind> = None;
    let mut load_address: Option<String> = None;
    let mut slide: Option<String> = None;
    let mut expected_build_id: Option<String> = None;
    let mut expected_module: Option<String> = None;
    let mut expected_arch: Option<String> = None;
    let mut frames_path: Option<String> = None;
    let mut return_address = false;
    let mut pretty = false;

    let mut args = args;
    while let Some(arg) = args.next() {
        let Some(text) = arg.to_str() else {
            return Err("symbolicate arguments must be UTF-8".into());
        };
        if matches!(text, "-h" | "--help") {
            writeln!(out, "{}", SYMBOLICATE_HELP.replace("PROGRAM", program))?;
            return Ok(());
        }
        let mut value = |flag: &str| -> Result<String> {
            args.next()
                .and_then(|v| v.into_string().ok())
                .ok_or_else(|| format!("{flag} requires a UTF-8 value").into())
        };
        match text {
            "--index" => {
                if index_path.is_some() {
                    return Err("duplicate --index option".into());
                }
                index_path = Some(PathBuf::from(value(text)?));
            }
            "--address" => raw_addresses.push((None, value(text)?)),
            "--offset" => raw_addresses.push((Some(AddressKind::ModuleOffset), value(text)?)),
            "--runtime-pc" => raw_addresses.push((Some(AddressKind::RuntimePc), value(text)?)),
            "--file-offset" => raw_addresses.push((Some(AddressKind::FileOffset), value(text)?)),
            "--address-kind" => {
                if default_kind.is_some() {
                    return Err("duplicate --address-kind option".into());
                }
                default_kind = Some(AddressKind::parse(&value(text)?)?);
            }
            "--load-address" => {
                if load_address.is_some() {
                    return Err("duplicate --load-address option".into());
                }
                load_address = Some(value(text)?);
            }
            "--slide" => {
                if slide.is_some() {
                    return Err("duplicate --slide option".into());
                }
                slide = Some(value(text)?);
            }
            "--build-id" | "--uuid" => {
                if expected_build_id.is_some() {
                    return Err("duplicate --build-id / --uuid option".into());
                }
                expected_build_id = Some(value(text)?);
            }
            "--module" => {
                if expected_module.is_some() {
                    return Err("duplicate --module option".into());
                }
                expected_module = Some(value(text)?);
            }
            "--arch" => {
                if expected_arch.is_some() {
                    return Err("duplicate --arch option".into());
                }
                expected_arch = Some(value(text)?);
            }
            "--frames" => {
                if frames_path.is_some() {
                    return Err("duplicate --frames option".into());
                }
                frames_path = Some(value(text)?);
            }
            "--return-address" => return_address = true,
            "--pretty" => pretty = true,
            _ => {
                return Err(format!(
                    "unexpected argument {text:?} for symbolicate (use --help for usage)"
                )
                .into());
            }
        }
    }

    let index_path = index_path.ok_or("symbolicate requires --index FILE")?;
    if load_address.is_some() && slide.is_some() {
        return Err("cannot specify both --load-address and --slide".into());
    }

    let loaded = load_symbol_index(&index_path)?;

    let mut requests: Vec<FrameRequest> = Vec::new();
    let mut batch_build_id: Option<String> = None;
    let mut batch_module: Option<String> = None;
    let mut batch_arch: Option<String> = None;

    // CLI address arguments
    let inferred_default_kind = default_kind.unwrap_or_else(|| {
        if load_address.is_some() || slide.is_some() {
            AddressKind::RuntimePc
        } else {
            AddressKind::StaticVa
        }
    });
    for (explicit_kind, raw) in raw_addresses {
        let kind = explicit_kind.unwrap_or(inferred_default_kind);
        let (frame_load, frame_slide) = if kind == AddressKind::RuntimePc {
            (load_address.clone(), slide.clone())
        } else {
            if explicit_kind.is_none() && (load_address.is_some() || slide.is_some()) {
                // Explicitly rejected inside symbolicate() as conflicting options.
                (load_address.clone(), slide.clone())
            } else {
                (None, None)
            }
        };
        requests.push(FrameRequest {
            frame_index: None,
            raw_address: raw,
            kind,
            load_address: frame_load,
            slide: frame_slide,
            return_address,
        });
    }

    // Optional batch JSON frames
    if let Some(path) = frames_path {
        let (env_load, env_slide, env_kind, env_return, entries) = match read_frames_input(&path)? {
            BatchInput::List(list) => (
                load_address.clone(),
                slide.clone(),
                default_kind,
                return_address,
                list,
            ),
            BatchInput::Envelope(env) => {
                if env.build_id.is_some() && env.uuid.is_some() {
                    return Err("frames envelope cannot set both buildId and uuid".into());
                }
                batch_build_id = env.build_id.or(env.uuid);
                batch_module = env.module;
                batch_arch = env.arch;
                if env.load_address.is_some() && env.slide.is_some() {
                    return Err("frames envelope cannot set both loadAddress and slide".into());
                }
                let env_kind = env
                    .address_kind
                    .as_deref()
                    .map(AddressKind::parse)
                    .transpose()?
                    .or(default_kind);
                (
                    env.load_address.or_else(|| load_address.clone()),
                    env.slide.or_else(|| slide.clone()),
                    env_kind,
                    env.return_address.unwrap_or(return_address),
                    env.frames,
                )
            }
        };

        for (i, entry) in entries.into_iter().enumerate() {
            if entry.build_id.is_some() && entry.uuid.is_some() {
                return Err(format!("frames[{i}] cannot set both buildId and uuid").into());
            }
            // Verify per-frame identity constraints if provided.
            if let Some(id) = entry.build_id.as_deref().or(entry.uuid.as_deref()) {
                loaded
                    .verify_identity(Some(id), None, None)
                    .map_err(|e| format!("frames[{i}]: {e}"))?;
            }
            if let Some(m) = entry.module.as_deref() {
                loaded
                    .verify_identity(None, Some(m), None)
                    .map_err(|e| format!("frames[{i}]: {e}"))?;
            }
            if let Some(a) = entry.arch.as_deref() {
                loaded
                    .verify_identity(None, None, Some(a))
                    .map_err(|e| format!("frames[{i}]: {e}"))?;
            }
            if entry.load_address.is_some() && entry.slide.is_some() {
                return Err(format!("frames[{i}] cannot set both loadAddress and slide").into());
            }
            let addr_fields = [
                entry.address.as_ref().map(|v| (None, v.clone())),
                entry
                    .offset
                    .as_ref()
                    .map(|v| (Some(AddressKind::ModuleOffset), v.clone())),
                entry
                    .runtime_pc
                    .as_ref()
                    .map(|v| (Some(AddressKind::RuntimePc), v.clone())),
                entry
                    .file_offset
                    .as_ref()
                    .map(|v| (Some(AddressKind::FileOffset), v.clone())),
            ];
            let present: Vec<_> = addr_fields.into_iter().flatten().collect();
            if present.len() != 1 {
                return Err(format!(
                    "frames[{i}] must specify exactly one of address, offset, runtimePc, or fileOffset"
                )
                .into());
            }
            let (field_kind, raw_addr) = present.into_iter().next().expect("1");
            let explicit_kind = entry.kind.as_deref().map(AddressKind::parse).transpose()?;
            if let (Some(fk), Some(ek)) = (field_kind, explicit_kind)
                && fk != ek
            {
                return Err(format!(
                    "frames[{i}] has conflicting address field ({fk:?}) and kind ({ek:?})"
                )
                .into());
            }
            let has_entry_aslr = entry.load_address.is_some() || entry.slide.is_some();
            let (f_load, f_slide) = if has_entry_aslr {
                (entry.load_address, entry.slide)
            } else {
                (env_load.clone(), env_slide.clone())
            };
            let kind = field_kind.or(explicit_kind).or(env_kind).unwrap_or_else(|| {
                if f_load.is_some() || f_slide.is_some() {
                    AddressKind::RuntimePc
                } else {
                    AddressKind::StaticVa
                }
            });
            let (final_load, final_slide) = if kind == AddressKind::RuntimePc {
                (f_load, f_slide)
            } else if has_entry_aslr {
                // Per-frame loadAddress/slide explicitly conflicts with non-runtimePc kind.
                (f_load, f_slide)
            } else {
                // Envelope-level loadAddress/slide applies only to runtimePc frames.
                (None, None)
            };
            requests.push(FrameRequest {
                frame_index: Some(entry.frame_index.unwrap_or(i)),
                raw_address: raw_addr,
                kind,
                load_address: final_load,
                slide: final_slide,
                return_address: entry.return_address.unwrap_or(env_return),
            });
        }
    }

    if requests.is_empty() {
        return Err("symbolicate requires at least one --address, --offset, --runtime-pc, --file-offset, or --frames input".into());
    }

    // Reconcile CLI and batch-envelope identity expectations.
    let final_build_id = match (expected_build_id, batch_build_id) {
        (Some(cli), Some(batch)) => {
            if normalize_build_id(&cli)? != normalize_build_id(&batch)? {
                return Err(format!(
                    "conflicting build IDs between CLI ({cli}) and frames input ({batch})"
                )
                .into());
            }
            Some(cli)
        }
        (a, b) => a.or(b),
    };
    let final_module = match (expected_module, batch_module) {
        (Some(cli), Some(batch)) => {
            if !cli.eq_ignore_ascii_case(&batch) {
                return Err(format!(
                    "conflicting module names between CLI ({cli}) and frames input ({batch})"
                )
                .into());
            }
            Some(cli)
        }
        (a, b) => a.or(b),
    };
    let final_arch = match (expected_arch, batch_arch) {
        (Some(cli), Some(batch)) => {
            if !cli.eq_ignore_ascii_case(&batch) {
                return Err(format!(
                    "conflicting architectures between CLI ({cli}) and frames input ({batch})"
                )
                .into());
            }
            Some(cli)
        }
        (a, b) => a.or(b),
    };

    let verification = loaded.verify_identity(
        final_build_id.as_deref(),
        final_module.as_deref(),
        final_arch.as_deref(),
    )?;

    let mut results = Vec::with_capacity(requests.len());
    for req in &requests {
        results.push(loaded.symbolicate(req)?);
    }

    let response = SymbolicateResponse {
        schema_version: SCHEMA_VERSION,
        binary: SymbolicateBinarySummary {
            format: &loaded.raw.binary.format,
            arch: &loaded.raw.binary.arch,
            abi: &loaded.raw.binary.abi,
            module: &loaded.raw.binary.module,
            build_id: loaded.raw.binary.build_id.as_deref(),
            build_id_kind: loaded.raw.binary.build_id_kind,
            preferred_image_base: &loaded.raw.binary.preferred_image_base,
            bounds_strategy: &loaded.raw.bounds.strategy,
        },
        verification,
        warnings: loaded.raw.warnings.clone(),
        results,
    };

    if pretty {
        serde_json::to_writer_pretty(&mut *out, &response)?;
    } else {
        serde_json::to_writer(&mut *out, &response)?;
    }
    out.write_all(b"\n")?;
    Ok(())
}

/// Summary helper used in tests and diagnostics to inspect bounds distributions.
#[allow(dead_code)]
pub(crate) fn bounds_summary(index: &SymbolIndex) -> BTreeMap<&'static str, usize> {
    BTreeMap::from([
        ("debug_symbol", index.bounds.counts.debug_symbol),
        ("dsym_symtab", index.bounds.counts.dsym_symtab),
        ("elf_eh_frame", index.bounds.counts.elf_eh_frame),
        ("macho_function_starts", index.bounds.counts.macho_function_starts),
        ("arm_exidx", index.bounds.counts.arm_exidx),
        (
            "il2cpp_next_start_estimate",
            index.bounds.counts.il2cpp_next_start_estimate,
        ),
        ("unknown", index.bounds.counts.unknown),
    ])
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_elf_index(
        build_id: Option<&str>,
        preferred_base: u64,
        bodies: Vec<SerializedBody>,
    ) -> LoadedSymbolIndex {
        let idx = SymbolIndex {
            schema_version: SCHEMA_VERSION,
            format: INDEX_FORMAT.to_owned(),
            fathom_version: "0.2.0".to_owned(),
            binary: SerializedBinaryInfo {
                format: "elf".to_owned(),
                arch: "aarch64".to_owned(),
                abi: "arm64-v8a".to_owned(),
                pointer_size: 8,
                module: "libil2cpp.so".to_owned(),
                install_name: None,
                build_id: build_id.map(str::to_owned),
                build_id_kind: if build_id.is_some() {
                    BuildIdKind::GnuBuildId
                } else {
                    BuildIdKind::Missing
                },
                preferred_image_base: fmt_hex(preferred_base),
                library_origin: "libil2cpp.so".to_owned(),
                metadata_origin: "global-metadata.dat".to_owned(),
                metadata_version: 31,
                segments: vec![
                    SerializedSegment {
                        name: None,
                        vmaddr: fmt_hex(preferred_base),
                        vmsize: 0x2000,
                        file_offset: "0x0".to_owned(),
                        file_size: 0x2000,
                        executable: false,
                        writable: false,
                        align: 0x4000,
                    },
                    // Executable segment with 0x4000 file-to-vaddr shift (like Android 16 KiB align)
                    SerializedSegment {
                        name: None,
                        vmaddr: fmt_hex(preferred_base + 0x6000),
                        vmsize: 0x4000,
                        file_offset: "0x2000".to_owned(),
                        file_size: 0x4000,
                        executable: true,
                        writable: false,
                        align: 0x4000,
                    },
                ],
                code_sections: vec![
                    SerializedCodeSection {
                        name: ".text".to_owned(),
                        start: fmt_hex(preferred_base + 0x6000),
                        end: fmt_hex(preferred_base + 0x7000),
                        file_offset: "0x2000".to_owned(),
                    },
                    SerializedCodeSection {
                        name: "il2cpp".to_owned(),
                        start: fmt_hex(preferred_base + 0x7000),
                        end: fmt_hex(preferred_base + 0x9000),
                        file_offset: "0x3000".to_owned(),
                    },
                ],
            },
            bounds: BoundsProvenance {
                strategy: "debug_symbol".to_owned(),
                debug_symbols: None,
                counts: BoundsCounts::default(),
            },
            selection: IndexSelection {
                all: true,
                assemblies: Vec::new(),
            },
            warnings: Vec::new(),
            stats: IndexStats {
                assemblies: 1,
                types: 2,
                methods: 3,
                bodies: bodies.len(),
                shared_bodies: 0,
                fully_shared_generic_bodies: 0,
            },
            bodies,
        };
        validate_symbol_index(idx).unwrap()
    }

    fn cand(ty: &str, method: &str, instance: Option<&str>) -> Candidate {
        Candidate {
            assembly: "Assembly-CSharp".to_owned(),
            type_name: ty.to_owned(),
            method: method.to_owned(),
            signature: format!("public void {method}()"),
            token: "0x6000001".to_owned(),
            instance: instance.map(str::to_owned),
            shared_instances: Vec::new(),
        }
    }

    #[test]
    fn parse_address_rejects_malformed_and_ambiguous_inputs() {
        assert_eq!(parse_address("0x2CC87A0").unwrap(), 0x2cc_87a0);
        assert_eq!(parse_address("0X0").unwrap(), 0);
        assert_eq!(parse_address("46958496").unwrap(), 46_958_496);
        for bad in [
            "",
            " ",
            " 0x10",
            "0x10 ",
            "0x",
            "0x10+4",
            "-0x10",
            "-4",
            "+16",
            "2CC87A0",
            "deadbeef",
            "0x10000000000000000",
            "0xzz",
        ] {
            assert!(parse_address(bad).is_err(), "should reject {bad:?}");
        }
    }

    #[test]
    fn resolves_exact_interior_gaps_shared_bodies_and_out_of_range() {
        let loaded = sample_elf_index(
            Some("fdd14f1a9ea251ce3c1d03d34239da26d42673ad"),
            0,
            vec![
                // Exact debug symbol bounds: [0x7100, 0x7140), gap at [0x7140, 0x7200)
                SerializedBody {
                    address: "0x7100".to_owned(),
                    length: Some(0x40),
                    bounds_source: BoundsSource::DebugSymbol,
                    thumb: false,
                    candidates: vec![cand("Game.Bee", "AdvancePhase", None)],
                },
                // Shared generic body with estimated bounds: [0x7200, 0x7300)
                SerializedBody {
                    address: "0x7200".to_owned(),
                    length: Some(0x100),
                    bounds_source: BoundsSource::Il2cppNextStartEstimate,
                    thumb: false,
                    candidates: vec![
                        cand("System.Collections.Generic.List`1", "Add", Some("Bee")),
                        cand("System.Collections.Generic.List`1", "Add", Some("Hive")),
                    ],
                },
                // Method with estimated next-start bounds only
                SerializedBody {
                    address: "0x7300".to_owned(),
                    length: Some(0x80),
                    bounds_source: BoundsSource::Il2cppNextStartEstimate,
                    thumb: false,
                    candidates: vec![cand("Game.Bee", "Tick", None)],
                },
                // Method with unknown length
                SerializedBody {
                    address: "0x7400".to_owned(),
                    length: None,
                    bounds_source: BoundsSource::Unknown,
                    thumb: false,
                    candidates: vec![cand("Game.Bee", "Mystery", None)],
                },
            ],
        );

        let ask = |raw: &str| {
            loaded
                .symbolicate(&FrameRequest {
                    frame_index: None,
                    raw_address: raw.to_owned(),
                    kind: AddressKind::StaticVa,
                    load_address: None,
                    slide: None,
                    return_address: false,
                })
                .unwrap()
        };

        // 1. Exact start of AdvancePhase
        let r = ask("0x7100");
        assert_eq!(r.status, FrameStatus::Resolved);
        assert_eq!(r.match_kind, MatchKind::ExactStart);
        assert_eq!(r.confidence, Confidence::Exact);
        assert!(!r.estimated);
        assert_eq!(r.method.as_deref(), Some("AdvancePhase"));
        assert_eq!(r.offset, Some(0));
        assert_eq!(r.resolved_address.file_offset.as_deref(), Some("0x3100"));

        // 2. Last valid instruction inside debug-bounded AdvancePhase (0x713c)
        let r = ask("0x713c");
        assert_eq!(r.status, FrameStatus::Resolved);
        assert_eq!(r.match_kind, MatchKind::InMethod);
        assert_eq!(r.confidence, Confidence::High);
        assert!(!r.estimated);
        assert_eq!(r.offset, Some(0x3c));
        assert_eq!(r.evidence_source, "il2cpp_registration+debug_symbol");

        // 3. Exact end boundary (0x7140) is OUTSIDE [0x7100, 0x7140) -> unknown gap!
        let r = ask("0x7140");
        assert_eq!(r.status, FrameStatus::Unknown);
        assert_eq!(r.confidence, Confidence::None);
        assert!(r.method.is_none());

        // 4. Shared generic body (multi-candidate) -> ambiguous, lists all generic candidates
        let r = ask("0x7200");
        assert_eq!(r.status, FrameStatus::Ambiguous);
        assert_eq!(r.confidence, Confidence::Ambiguous);
        assert_eq!(r.match_kind, MatchKind::ExactStart);
        assert!(r.method.is_none());
        assert_eq!(r.candidates.len(), 2);

        // 4b. Single-method shared generic body (same method, multiple instantiations)
        let shared_gen = sample_elf_index(
            Some("fdd14f1a"),
            0,
            vec![SerializedBody {
                address: "0x7100".to_owned(),
                length: Some(0x40),
                bounds_source: BoundsSource::DebugSymbol,
                thumb: false,
                candidates: vec![Candidate {
                    assembly: "mscorlib".to_owned(),
                    type_name: "System.Collections.Generic.List`1".to_owned(),
                    method: "Add".to_owned(),
                    signature: "public void Add(T item)".to_owned(),
                    token: "0x6001001".to_owned(),
                    instance: None,
                    shared_instances: vec!["Bee".to_owned(), "Hive".to_owned()],
                }],
            }],
        );
        let rg = shared_gen
            .symbolicate(&FrameRequest {
                frame_index: None,
                raw_address: "0x7108".to_owned(),
                kind: AddressKind::StaticVa,
                load_address: None,
                slide: None,
                return_address: false,
            })
            .unwrap();
        assert_eq!(rg.status, FrameStatus::Ambiguous);
        assert_eq!(rg.confidence, Confidence::Ambiguous);
        assert_eq!(rg.method.as_deref(), Some("Add"));
        assert_eq!(rg.shared_generic_instances, vec!["Bee", "Hive"]);
        assert_eq!(rg.generic_sharing, Some(GenericSharingKind::MultiInstantiation));
        assert!(!rg.estimated);

        // 4c. Unity Full Generic Sharing placeholder (__Il2CppFullySharedGenericType)
        let full_shared = sample_elf_index(
            Some("fdd14f1a"),
            0,
            vec![
                SerializedBody {
                    address: "0x7100".to_owned(),
                    length: Some(0x40),
                    bounds_source: BoundsSource::DebugSymbol,
                    thumb: false,
                    candidates: vec![cand(
                        "System.Collections.Generic.List`1",
                        "Add",
                        Some("__Il2CppFullySharedGenericType"),
                    )],
                },
                SerializedBody {
                    address: "0x7200".to_owned(),
                    length: Some(0x40),
                    bounds_source: BoundsSource::DebugSymbol,
                    thumb: false,
                    candidates: vec![cand(
                        "System.Collections.Generic.List`1",
                        "Remove",
                        Some("Object"),
                    )],
                },
            ],
        );
        let rf = full_shared
            .symbolicate(&FrameRequest {
                frame_index: None,
                raw_address: "0x7100".to_owned(),
                kind: AddressKind::StaticVa,
                load_address: None,
                slide: None,
                return_address: false,
            })
            .unwrap();
        assert_eq!(rf.status, FrameStatus::Ambiguous);
        assert_eq!(rf.confidence, Confidence::Ambiguous);
        assert_eq!(rf.generic_sharing, Some(GenericSharingKind::FullyShared));
        assert_eq!(rf.method.as_deref(), Some("Add"));

        let ro = full_shared
            .symbolicate(&FrameRequest {
                frame_index: None,
                raw_address: "0x7200".to_owned(),
                kind: AddressKind::StaticVa,
                load_address: None,
                slide: None,
                return_address: false,
            })
            .unwrap();
        assert_eq!(ro.status, FrameStatus::Resolved);
        assert_eq!(ro.generic_sharing, Some(GenericSharingKind::CanonicalObject));
        assert!(!ro.warnings.is_empty());

        // 5. Interior of estimated method -> status Estimated, confidence Low, estimated=true
        let r = ask("0x7310");
        assert_eq!(r.status, FrameStatus::Estimated);
        assert_eq!(r.match_kind, MatchKind::InMethod);
        assert_eq!(r.confidence, Confidence::Low);
        assert!(r.estimated);
        assert_eq!(r.method.as_deref(), Some("Tick"));
        assert_eq!(r.offset, Some(0x10));

        // 6. Unknown length: exact start resolves, interior +0x4 stays unknown
        assert_eq!(ask("0x7400").status, FrameStatus::Resolved);
        assert_eq!(ask("0x7404").status, FrameStatus::Unknown);

        // 7. Executable .text before il2cpp -> unknown with section ".text"
        let r = ask("0x6100");
        assert_eq!(r.status, FrameStatus::Unknown);
        assert_eq!(r.section.as_deref(), Some(".text"));

        // 8. Non-executable segment (.rodata at 0x100) and past module end -> out_of_range
        assert_eq!(ask("0x100").status, FrameStatus::OutOfRange);
        assert_eq!(ask("0x50000").status, FrameStatus::OutOfRange);

        // 9. Unaligned AArch64 address inside method warns and downgrades to estimated/low
        let r = ask("0x7101");
        assert_eq!(r.status, FrameStatus::Estimated);
        assert_eq!(r.confidence, Confidence::Low);
        assert!(!r.warnings.is_empty());
    }

    #[test]
    fn converts_aslr_load_address_slide_non_zero_base_and_file_offset() {
        // Static iOS-like non-zero preferred base 0x1_0000_0000
        let loaded = sample_elf_index(
            Some("fdd14f1a9ea251ce"),
            0x1_0000_0000,
            vec![SerializedBody {
                address: "0x100007100".to_owned(),
                length: Some(0x40),
                bounds_source: BoundsSource::DebugSymbol,
                thumb: false,
                candidates: vec![cand("Game.Bee", "AdvancePhase", None)],
            }],
        );

        // Runtime PC with loadAddress = 0x104abc000 (slide = 0x4abc000)
        // Expected runtime PC for static VA 0x100007110 = 0x104abc000 + 0x7110 = 0x104ac3110
        let r = loaded
            .symbolicate(&FrameRequest {
                frame_index: Some(0),
                raw_address: "0x104ac3110".to_owned(),
                kind: AddressKind::RuntimePc,
                load_address: Some("0x104abc000".to_owned()),
                slide: None,
                return_address: false,
            })
            .unwrap();
        assert_eq!(r.status, FrameStatus::Resolved);
        assert_eq!(r.offset, Some(0x10));
        assert_eq!(r.resolved_address.static_va.as_deref(), Some("0x100007110"));
        assert_eq!(r.resolved_address.module_offset.as_deref(), Some("0x7110"));

        // Same via ASLR slide = 0x4abc000
        let r_slide = loaded
            .symbolicate(&FrameRequest {
                frame_index: Some(1),
                raw_address: "0x104ac3110".to_owned(),
                kind: AddressKind::RuntimePc,
                load_address: None,
                slide: Some("0x4abc000".to_owned()),
                return_address: false,
            })
            .unwrap();
        assert_eq!(r_slide.status, FrameStatus::Resolved);
        assert_eq!(r_slide.offset, Some(0x10));

        // Same via module offset = 0x7110
        let r_off = loaded
            .symbolicate(&FrameRequest {
                frame_index: None,
                raw_address: "0x7110".to_owned(),
                kind: AddressKind::ModuleOffset,
                load_address: None,
                slide: None,
                return_address: false,
            })
            .unwrap();
        assert_eq!(r_off.status, FrameStatus::Resolved);
        assert_eq!(r_off.offset, Some(0x10));

        // Passing raw 0x7110 as static VA MUST NOT silently guess it's a module offset!
        let r_va = loaded
            .symbolicate(&FrameRequest {
                frame_index: None,
                raw_address: "0x7110".to_owned(),
                kind: AddressKind::StaticVa,
                load_address: None,
                slide: None,
                return_address: false,
            })
            .unwrap();
        assert_eq!(r_va.status, FrameStatus::OutOfRange);

        // File offset 0x3110 maps through PT_LOAD (fileoff 0x2000 -> vmaddr base+0x6000) to base+0x7110
        let r_foff = loaded
            .symbolicate(&FrameRequest {
                frame_index: None,
                raw_address: "0x3110".to_owned(),
                kind: AddressKind::FileOffset,
                load_address: None,
                slide: None,
                return_address: false,
            })
            .unwrap();
        assert_eq!(r_foff.status, FrameStatus::Resolved);
        assert_eq!(r_foff.offset, Some(0x10));

        // Runtime PC without loadAddress or slide must error.
        assert!(
            loaded
                .symbolicate(&FrameRequest {
                    frame_index: None,
                    raw_address: "0x104ac3110".to_owned(),
                    kind: AddressKind::RuntimePc,
                    load_address: None,
                    slide: None,
                    return_address: false,
                })
                .is_err()
        );
    }

    #[test]
    fn verifies_build_id_module_arch_and_rejects_mismatches_or_corrupt_indexes() {
        let loaded = sample_elf_index(Some("fdd14f1a9ea251ce"), 0, vec![]);
        assert_eq!(
            loaded
                .verify_identity(Some("FDD14F1A9EA251CE"), Some("libil2cpp.so"), Some("arm64-v8a"))
                .unwrap()
                .build_id_status,
            "verified"
        );
        // Mismatched build ID, module, arch all fail.
        assert!(loaded.verify_identity(Some("deadbeef"), None, None).is_err());
        assert!(loaded.verify_identity(None, Some("UnityFramework"), None).is_err());
        assert!(loaded.verify_identity(None, None, Some("armeabi-v7a")).is_err());

        // Missing build ID in index cannot satisfy expected build ID.
        let no_id = sample_elf_index(None, 0, vec![]);
        assert_eq!(
            no_id.verify_identity(None, None, None).unwrap().build_id_status,
            "missing_in_index"
        );
        assert!(no_id.verify_identity(Some("fdd14f1a"), None, None).is_err());

        // Corrupted index validation: bad schema version, unsorted bodies, empty candidates.
        let mut bad_ver = loaded.raw.clone();
        bad_ver.schema_version = 99;
        assert!(validate_symbol_index(bad_ver).is_err());

        let mut unsorted = loaded.raw.clone();
        unsorted.bodies = vec![
            SerializedBody {
                address: "0x7200".to_owned(),
                length: Some(0x10),
                bounds_source: BoundsSource::DebugSymbol,
                thumb: false,
                candidates: vec![cand("T", "B", None)],
            },
            SerializedBody {
                address: "0x7100".to_owned(),
                length: Some(0x10),
                bounds_source: BoundsSource::DebugSymbol,
                thumb: false,
                candidates: vec![cand("T", "A", None)],
            },
        ];
        assert!(validate_symbol_index(unsorted).is_err());

        let mut empty_cands = loaded.raw.clone();
        empty_cands.bodies = vec![SerializedBody {
            address: "0x7100".to_owned(),
            length: Some(0x10),
            bounds_source: BoundsSource::DebugSymbol,
            thumb: false,
            candidates: Vec::new(),
        }];
        assert!(validate_symbol_index(empty_cands).is_err());
    }

    #[test]
    fn arm32_thumb_normalization_works_for_thumb_entries_and_pc() {
        let mut idx = sample_elf_index(Some("6217ff65"), 0, vec![]).raw;
        idx.binary.arch = "arm".to_owned();
        idx.binary.abi = "armeabi-v7a".to_owned();
        idx.binary.pointer_size = 4;
        idx.bodies = vec![SerializedBody {
            address: "0x7100".to_owned(),
            length: Some(0x20),
            bounds_source: BoundsSource::DebugSymbol,
            thumb: true,
            candidates: vec![cand("Game.Thumb", "Run", None)],
        }];
        let loaded = validate_symbol_index(idx).unwrap();
        // Thumb LR/entry with bit 0 set (0x7101) normalizes cleanly to 0x7100 offset 0
        let r = loaded
            .symbolicate(&FrameRequest {
                frame_index: None,
                raw_address: "0x7101".to_owned(),
                kind: AddressKind::StaticVa,
                load_address: None,
                slide: None,
                return_address: false,
            })
            .unwrap();
        assert_eq!(r.status, FrameStatus::Resolved);
        assert_eq!(r.match_kind, MatchKind::ExactStart);
        assert_eq!(r.offset, Some(0));
        assert_eq!(r.thumb, Some(true));
        assert_eq!(r.input.thumb_bit_set, Some(true));
        assert!(r.warnings.is_empty());

        // Thumb interior 2-byte aligned address (0x7106)
        let r2 = loaded
            .symbolicate(&FrameRequest {
                frame_index: None,
                raw_address: "0x7106".to_owned(),
                kind: AddressKind::StaticVa,
                load_address: None,
                slide: None,
                return_address: false,
            })
            .unwrap();
        assert_eq!(r2.status, FrameStatus::Resolved);
        assert_eq!(r2.offset, Some(6));
        assert!(r2.warnings.is_empty());

        // > 32-bit address is out_of_range on ARM32
        let r3 = loaded
            .symbolicate(&FrameRequest {
                frame_index: None,
                raw_address: "0x100007100".to_owned(),
                kind: AddressKind::StaticVa,
                load_address: None,
                slide: None,
                return_address: false,
            })
            .unwrap();
        assert_eq!(r3.status, FrameStatus::OutOfRange);
    }
}
