use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, btree_map::Entry};
use std::fs::File;
use std::io::{BufRead, Read, Write};
use std::ops::Range;
use std::path::Path;

use ghidra_decompiler::address::Address;
use ghidra_decompiler::database::{Database, SymbolId};
use ghidra_decompiler::flow::{ERROR_BADDATA, ERROR_OUTOFBOUNDS, ERROR_UNIMPLEMENTED};
use ghidra_decompiler::program::Program;
use object::{
    Architecture, BinaryFormat, Object, ObjectKind, ObjectSection, ObjectSymbol, SymbolKind,
};
use serde::{Deserialize, Serialize};

use crate::deep_control_flow::{self, AnalysisContext, CallTarget, ControlFlow};
use crate::deep_il2cpp_dispatch::{DispatchResolution, ResolvedCall, ResolvedSwitch};
use crate::deep_parameters::{self, RegisterParameters};
use crate::deep_print::{self, CodeAnchor, PrintOutput};
use crate::deep_types::HfaReturn;
use crate::inspect::{Result, is_executable};

const MAX_SYMBOLS: usize = 20_000;
const MAX_NAME_BYTES: usize = 512;
const MAX_MAP_BYTES: u64 = 128 * 1024 * 1024;
const MAX_MAP_ROWS: usize = 1_000_000;
const MAX_CODE_BYTES: usize = 512 * 1024;
const MAX_INSTRUCTIONS: u32 = 32_768;
/// The most instructions a method may have, see [`set_max_instructions`].
static METHOD_INSTRUCTIONS: std::sync::atomic::AtomicU32 =
    std::sync::atomic::AtomicU32::new(MAX_INSTRUCTIONS);

/// Gives up on methods of more than `count` instructions before the time
/// limit does. What a method takes grows much faster than its code, and
/// unlike a time limit this one gives the same output on every run.
pub(crate) fn set_max_instructions(count: u32) {
    METHOD_INSTRUCTIONS.store(count, std::sync::atomic::Ordering::Relaxed);
}
const DECOMPILER_PANIC: &str = "Internal decompiler error while processing the method range";

struct CodeRange {
    address: u64,
    offset: u64,
    size: u64,
}

impl CodeRange {
    fn contains(start: u64, size: u64, position: u64, length: u64) -> bool {
        position
            .checked_sub(start)
            .is_some_and(|delta| length <= size.saturating_sub(delta))
    }

    fn address_at(&self, offset: u64, length: u64, align: u64) -> Option<u64> {
        if !length.is_multiple_of(align)
            || !Self::contains(self.offset, self.size, offset, length.max(align))
        {
            return None;
        }
        let address = self.address + (offset - self.offset);
        address.is_multiple_of(align).then_some(address)
    }
}

struct Elf<'data> {
    file: object::File<'data>,
    arch: Architecture,
    code: BTreeMap<usize, CodeRange>,
}

#[derive(Serialize)]
struct Function {
    name: String,
    address: String,
    size: u64,
}

#[derive(Serialize)]
struct FunctionList {
    functions: Vec<Function>,
    truncated: bool,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct Decompiled<'a> {
    name: &'a str,
    address: Option<String>,
    code: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    error: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    file_offset: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    range: Option<&'static str>,
    #[serde(skip_serializing_if = "RegisterParameters::is_empty")]
    integer_parameters: RegisterParameters,
    #[serde(skip_serializing_if = "RegisterParameters::is_empty")]
    float_parameters: RegisterParameters,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    resolved_calls: Vec<ResolvedCall>,
    #[serde(skip_serializing_if = "Option::is_none")]
    resolved_switch: Option<ResolvedSwitch>,
    #[serde(skip_serializing_if = "Option::is_none")]
    control_flow: Option<ControlFlow>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    code_anchors: Vec<CodeAnchor>,
}

struct Method<'a> {
    name: &'a str,
    offset: u64,
    length: u64,
    address: Option<u64>,
    target: bool,
    thumb: bool,
    return_type: Option<HfaReturn>,
}

#[derive(Clone, Copy)]
struct MethodBounds<'a> {
    arch: Architecture,
    thumb: bool,
    length: u64,
    known_entries: &'a BTreeSet<u64>,
    executable_ranges: &'a [Range<u64>],
}

impl<'data> Elf<'data> {
    fn parse(input: &'data [u8]) -> Result<Self> {
        let file = object::File::parse(input)?;
        let arch = file.architecture();
        let supported = match arch {
            Architecture::Aarch64 => file.is_64(),
            Architecture::Arm => !file.is_64(),
            _ => false,
        };
        let known_format = match file.format() {
            BinaryFormat::Elf => true,
            // An iOS build's UnityFramework.
            BinaryFormat::MachO => arch == Architecture::Aarch64,
            _ => false,
        };
        if !known_format
            || !supported
            || !matches!(file.kind(), ObjectKind::Dynamic | ObjectKind::Executable)
            || !file.is_little_endian()
        {
            return Err("Deep decompile expects a little-endian ARM64 or ARM32 ELF library, or an ARM64 Mach-O one".into());
        }
        let min_size = if arch == Architecture::Arm { 2 } else { 4 };
        let code: BTreeMap<_, _> = file
            .sections()
            .filter_map(|section| {
                if !is_executable(section.flags()) {
                    return None;
                }
                let (offset, file_size) = section.file_range()?;
                let size = section.size().min(file_size);
                let address = section.address();
                address.checked_add(size)?;
                if size < min_size || offset.checked_add(size)? > input.len() as u64 {
                    return None;
                }
                Some((
                    section.index().0,
                    CodeRange {
                        address,
                        offset,
                        size,
                    },
                ))
            })
            .collect();
        if code.is_empty() {
            return Err("The library has no file-backed executable section".into());
        }
        Ok(Self { file, arch, code })
    }

    fn align(&self) -> u64 {
        if self.arch == Architecture::Arm { 2 } else { 4 }
    }

    fn address_at(&self, offset: u64, length: u64) -> Option<u64> {
        let align = self.align();
        let mut matches = self
            .code
            .values()
            .filter_map(|range| range.address_at(offset, length, align));
        let address = matches.next()?;
        matches.next().is_none().then_some(address)
    }

    fn has_address(&self, address: u64) -> bool {
        let (addr, align) = if self.arch == Architecture::Arm {
            (address & !1, if address & 1 != 0 { 2 } else { 4 })
        } else {
            (address, 4)
        };
        addr.is_multiple_of(align)
            && self
                .code
                .values()
                .any(|range| CodeRange::contains(range.address, range.size, addr, align))
    }

    fn function_symbol<'a>(&self, symbol: impl ObjectSymbol<'a>) -> Option<(u64, Function)> {
        if symbol.kind() != SymbolKind::Text || symbol.is_undefined() {
            return None;
        }
        let section = self.code.get(&symbol.section_index()?.0)?;
        let raw_address = symbol.address();
        let (address, align) = if self.arch == Architecture::Arm {
            (raw_address & !1, if raw_address & 1 != 0 { 2 } else { 4 })
        } else {
            (raw_address, 4)
        };
        if !address.is_multiple_of(align)
            || !CodeRange::contains(
                section.address,
                section.size,
                address,
                symbol.size().max(align),
            )
        {
            return None;
        }
        let name = symbol.name().ok()?;
        if !valid_name(name) {
            return None;
        }
        Some((
            address,
            Function {
                name: name.to_owned(),
                address: format!("{address:#x}"),
                size: symbol.size(),
            },
        ))
    }

    fn symbols(&self) -> impl Iterator<Item = (u64, Function)> {
        self.file
            .symbols()
            .chain(self.file.dynamic_symbols())
            .filter_map(|symbol| self.function_symbol(symbol))
    }

    fn executable_ranges(&self) -> Vec<Range<u64>> {
        self.code
            .values()
            .map(|range| range.address..range.address + range.size)
            .collect()
    }
}

pub fn number(text: &str) -> Result<u64> {
    if let Some(hex) = text.strip_prefix("0x").or_else(|| text.strip_prefix("0X")) {
        Ok(u64::from_str_radix(hex, 16)?)
    } else {
        Ok(text.parse()?)
    }
}

pub fn write_functions(input: &[u8], out: &mut impl Write) -> Result<()> {
    let elf = Elf::parse(input)?;
    let mut functions = BTreeMap::new();
    let mut truncated = false;
    for (address, function) in elf.symbols() {
        if functions.len() == MAX_SYMBOLS && !functions.contains_key(&address) {
            truncated = true;
            break;
        }
        functions.entry(address).or_insert(function);
    }
    write_json(
        out,
        &FunctionList {
            functions: functions.into_values().collect(),
            truncated,
        },
    )
}

pub fn decompile(input: Vec<u8>, address: u64, out: &mut impl Write) -> Result<()> {
    let elf = Elf::parse(&input)?;
    if !elf.has_address(address) {
        return Err(
            "The virtual address must start in a file-backed executable code section".into(),
        );
    }
    let arch = elf.arch;
    let thumb = arch == Architecture::Arm && (address & 1) != 0;
    let address = if arch == Architecture::Arm {
        address & !1
    } else {
        address
    };
    let function = elf.symbols().find(|(start, _)| *start == address);
    let name = function.map_or_else(|| format!("FUN_{address:x}"), |(_, function)| function.name);
    let mut program = program(input)?;
    if arch == Architecture::Arm {
        set_arm_tmode(program.architecture(), address, 0, thumb);
    }
    let row = interactive_row(&mut program, &name, address, None, None);
    write_json(out, &row)
}

pub fn decompile_offset(
    input: Vec<u8>,
    offset: u64,
    name: &str,
    return_type: Option<HfaReturn>,
    length: Option<u64>,
    metadata: Option<&Path>,
    out: &mut impl Write,
) -> Result<()> {
    if !valid_name(name) {
        return Err("The method name is empty, too long, or contains a control character".into());
    }
    let elf = Elf::parse(&input)?;
    let arch = elf.arch;
    let address = elf
        .address_at(offset, 0)
        .ok_or("The offset does not identify an aligned instruction in an executable section")?;
    let plt_stubs = crate::deep_elf::plt_import_stubs(&elf.file);
    let method_slice = length.and_then(|length| {
        let start = usize::try_from(offset).ok()?;
        let end = usize::try_from(offset.checked_add(length)?).ok()?;
        input.get(start..end)
    });
    let branch_targets = if arch == Architecture::Aarch64 {
        method_slice
            .map(|slice| scan_direct_targets_in_slice(slice, address))
            .unwrap_or_default()
    } else {
        BTreeSet::new()
    };
    let helpers: BTreeMap<u64, String> = crate::deep_il2cpp_helpers::recognize_helpers(
        &elf.file,
        branch_targets.iter().copied(),
        &plt_stubs,
    )
    .into_iter()
    .map(|(addr, name)| (addr, name.to_owned()))
    .collect();
    let call_targets = length.map(|_| {
        let mut targets = call_targets(&elf, &[], &plt_stubs, &helpers);
        targets.insert(
            address,
            CallTarget {
                name: Some(Cow::Borrowed(name)),
                file_offset: Some(offset),
            },
        );
        targets
    });
    let bounds = length
        .map(|length| -> Result<_> {
            if length == 0 || elf.address_at(offset, length) != Some(address) {
                return Err("The method length must cover aligned, file-backed code".into());
            }
            let mut known_entries: BTreeSet<u64> = call_targets
                .as_ref()
                .expect("bounded method call targets")
                .keys()
                .copied()
                .collect();
            if arch == Architecture::Aarch64
                && let Some(slice) = method_slice
            {
                scan_call_targets_in_slice(slice, address, &mut known_entries);
            }
            let terminal_entries = crate::deep_elf::terminal_import_stubs(&elf.file);
            Ok((
                length,
                known_entries,
                terminal_entries,
                elf.executable_ranges(),
            ))
        })
        .transpose()?;
    let dispatch = match (length, metadata) {
        (Some(length), Some(path)) if arch == Architecture::Aarch64 => {
            let method = &input[offset as usize..(offset + length) as usize];
            crate::deep_il2cpp_dispatch::resolve(&elf.file, method, address, path)?
        }
        _ => DispatchResolution::default(),
    };
    let managed = managed_code(&elf.file);
    let mut program = program(input)?;
    install_aux_symbols(&mut program, &plt_stubs, &helpers, Some(address))?;
    let symbol = install_name(&mut program, address, name)?;
    if arch == Architecture::Aarch64
        && let Some(return_type) = return_type
    {
        let architecture = program.architecture();
        let output = return_type.output(architecture)?;
        crate::deep_types::lock_output(architecture, symbol, &output)?;
    }
    let (map_range, noreturn) = if let Some((length, entries, terminals, ranges)) = &bounds {
        let noreturn = if arch == Architecture::Aarch64 {
            install_noreturn(
                &mut program,
                [(address, *length)],
                branch_targets.iter().copied(),
                entries,
                terminals,
                ranges,
            )?
        } else {
            crate::deep_flow::mark_noreturn(program.architecture(), terminals)?;
            terminals.clone()
        };
        (
            Some(MethodBounds {
                arch,
                thumb: false,
                length: *length,
                known_entries: entries,
                executable_ranges: ranges,
            }),
            noreturn,
        )
    } else {
        (None, BTreeSet::new())
    };
    let mut row = interactive_row(&mut program, name, address, Some(offset), map_range);
    let flow = if arch == Architecture::Aarch64
        && let (Some((length, entries, _, executable_ranges)), Some(targets)) =
            (&bounds, &call_targets)
    {
        let context = AnalysisContext {
            targets,
            known_entries: entries,
            executable_ranges,
            noreturn: &noreturn,
            managed_code: managed,
        };
        deep_control_flow::analyze(
            program.architecture(),
            address,
            *length,
            &context,
            &dispatch.calls,
        )
    } else {
        None
    };
    attach_dispatch(&mut row, dispatch, &noreturn, flow.as_ref());
    row.control_flow = flow;
    write_json(out, &row)
}

/// The address range of the section IL2CPP puts the managed methods' code
/// in (`il2cpp`); the runtime's code is elsewhere (`.text`).
fn managed_code(file: &object::File<'_>) -> Option<std::ops::Range<u64>> {
    use object::{Object, ObjectSection};
    let section = file.section_by_name("il2cpp")?;
    Some(section.address()..section.address().checked_add(section.size())?)
}

/// How many landing pads inside the method the `.gcc_except_table` entry
/// of each method `(address, length)` lists, for the methods that have
/// any. A method counts only when its own FDE starts at its address.
fn landing_pad_counts(
    input: &[u8],
    methods: impl Iterator<Item = (u64, u64)>,
) -> BTreeMap<u64, usize> {
    let Ok(image) = fathom_il2cpp::image::Image::parse(input) else {
        return BTreeMap::new();
    };
    let mut counts = BTreeMap::new();
    for (address, length) in methods {
        let Some(info) = image.eh_info(address) else {
            continue;
        };
        if info.pc_begin != address {
            continue;
        }
        let extent = address..address.saturating_add(length);
        let pads: BTreeSet<u64> = info
            .sites
            .iter()
            .map(|site| site.landing_pad)
            .filter(|pad| extent.contains(pad))
            .collect();
        if !pads.is_empty() {
            counts.insert(address, pads.len());
        }
    }
    counts
}

fn attach_dispatch(
    row: &mut Decompiled<'_>,
    dispatch: DispatchResolution,
    noreturn: &BTreeSet<u64>,
    flow: Option<&ControlFlow>,
) {
    if row.code.is_some() && (row.range == Some("metadata") || flow.is_some()) {
        row.resolved_calls = match flow {
            Some(flow) => dispatch
                .calls
                .into_iter()
                .filter(|call| {
                    call.instruction_address()
                        .is_some_and(|addr| flow.is_reachable_indirect_call(addr))
                })
                .collect(),
            None => dispatch.calls,
        };
        if row.range == Some("metadata")
            && let Some((handler, summary)) = dispatch.switch_summary
            && noreturn.contains(&handler)
        {
            row.resolved_switch = Some(summary);
        }
    }
}

fn read_method_table(path: &Path) -> Result<String> {
    let mut map = String::new();
    if !path.metadata()?.is_file() {
        return Err("Choose a regular method map file".into());
    }
    let map_file = File::open(path)?;
    if !map_file.metadata()?.is_file() {
        return Err("Choose a regular method map file".into());
    }
    map_file.take(MAX_MAP_BYTES + 1).read_to_string(&mut map)?;
    if map.len() as u64 > MAX_MAP_BYTES {
        return Err("The method map exceeds 128 MiB".into());
    }
    Ok(map)
}

#[derive(Deserialize, Serialize)]
struct Precomputed {
    plt_stubs: BTreeMap<u64, String>,
    helpers: BTreeMap<u64, String>,
    dispatch: BTreeMap<usize, DispatchResolution>,
    noreturn: BTreeSet<u64>,
    /// Addresses some method calls with `bl`. Each is a function start even when
    /// nothing names it, so a plain branch to one is a tail call, not a local jump.
    call_entries: BTreeSet<u64>,
    /// See [`set_max_instructions`].
    max_instructions: u32,
}

struct TempFileGuard(std::path::PathBuf);

impl Drop for TempFileGuard {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

fn write_precomputed(data: &Precomputed) -> Result<TempFileGuard> {
    use std::time::{SystemTime, UNIX_EPOCH};
    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
    let path = std::env::temp_dir().join(format!(
        ".fathom-precomputed-{}-{nonce}.json",
        std::process::id()
    ));
    let mut options = std::fs::OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.mode(0o600);
    }
    let file = options.open(&path)?;
    let guard = TempFileGuard(path);
    let mut writer = std::io::BufWriter::new(file);
    serde_json::to_writer(&mut writer, data)?;
    writer.flush()?;
    Ok(guard)
}

fn scan_call_targets_in_slice(slice: &[u8], start: u64, targets: &mut BTreeSet<u64>) {
    for (index, chunk) in slice.chunks_exact(4).enumerate() {
        let word = u32::from_le_bytes(chunk.try_into().expect("word"));
        if word & 0xfc00_0000 == 0x9400_0000
            && let Some(target) =
                crate::deep_flow::direct_branch_target(word, start + index as u64 * 4)
        {
            targets.insert(target);
        }
    }
}

fn scan_direct_targets_in_slice(slice: &[u8], start: u64) -> BTreeSet<u64> {
    let mut targets = BTreeSet::new();
    for (index, chunk) in slice.chunks_exact(4).enumerate() {
        let word = u32::from_le_bytes(chunk.try_into().expect("word"));
        let opcode = word & 0xfc00_0000;
        if opcode == 0x9400_0000 || opcode == 0x1400_0000 {
            let pc = start + index as u64 * 4;
            if let Some(target) = crate::deep_flow::direct_branch_target(word, pc) {
                targets.insert(target);
            }
        }
    }
    targets
}

fn scan_arm32_direct_targets_in_slice(slice: &[u8], start: u64, targets: &mut BTreeSet<u64>) {
    for (index, chunk) in slice.chunks_exact(4).enumerate() {
        let word = u32::from_le_bytes(chunk.try_into().expect("word"));
        if word >> 28 != 0xf && (word & 0x0e00_0000) == 0x0a00_0000 {
            let pc = start + index as u64 * 4;
            if let Some(target) = crate::deep_flow::arm32_direct_branch_target(word, pc) {
                targets.insert(target);
            }
        }
    }
}

fn compute_batch_facts(
    elf: &Elf<'_>,
    input: &[u8],
    methods: &[Method<'_>],
    targets: &[&Method<'_>],
    metadata: Option<&Path>,
) -> Result<Precomputed> {
    let plt_stubs = crate::deep_elf::plt_import_stubs(&elf.file);
    if elf.arch != Architecture::Aarch64 {
        let terminal_entries = crate::deep_elf::terminal_import_stubs(&elf.file);
        let executable_ranges = elf.executable_ranges();
        let mut observed_targets = BTreeSet::new();
        for method in targets {
            if !method.thumb
                && let Some(address) = method.address
                && let Some(start) = usize::try_from(method.offset).ok()
                && let Some(end) = method
                    .offset
                    .checked_add(method.length)
                    .and_then(|v| usize::try_from(v).ok())
                && let Some(slice) = input.get(start..end)
            {
                scan_arm32_direct_targets_in_slice(slice, address, &mut observed_targets);
            }
        }
        let mut known_entries: BTreeSet<u64> = methods.iter().filter_map(|m| m.address).collect();
        known_entries.extend(plt_stubs.keys().copied());
        for (addr, _) in elf.symbols() {
            known_entries.insert(addr);
        }
        let code_ranges: Vec<&CodeRange> = elf.code.values().collect();
        let read_word = |va: u64| -> Option<u32> {
            for range in &code_ranges {
                if let Some(delta) = va.checked_sub(range.address)
                    && delta + 4 <= range.size
                {
                    let off = (range.offset + delta) as usize;
                    let bytes = input.get(off..off + 4)?;
                    return Some(u32::from_le_bytes(bytes.try_into().ok()?));
                }
            }
            None
        };
        let noreturn = if terminal_entries.is_empty() {
            BTreeSet::new()
        } else {
            crate::deep_flow::discover_arm32_noreturn_from_bytes(
                read_word,
                observed_targets.iter().copied(),
                &known_entries,
                &terminal_entries,
                &executable_ranges,
            )
        };
        return Ok(Precomputed {
            plt_stubs,
            helpers: BTreeMap::new(),
            dispatch: BTreeMap::new(),
            noreturn,
            call_entries: BTreeSet::new(),
            max_instructions: METHOD_INSTRUCTIONS.load(std::sync::atomic::Ordering::Relaxed),
        });
    }
    let mut observed_targets = BTreeSet::new();
    for method in targets {
        if let Some(address) = method.address
            && let Some(start) = usize::try_from(method.offset).ok()
            && let Some(end) = method
                .offset
                .checked_add(method.length)
                .and_then(|v| usize::try_from(v).ok())
            && let Some(slice) = input.get(start..end)
        {
            observed_targets.extend(scan_direct_targets_in_slice(slice, address));
        }
    }
    let known_method_addrs: BTreeSet<u64> = methods.iter().filter_map(|m| m.address).collect();
    let unnamed_targets: Vec<u64> = observed_targets
        .iter()
        .copied()
        .filter(|addr| !known_method_addrs.contains(addr))
        .collect();
    let mut helpers: BTreeMap<u64, String> = crate::deep_il2cpp_helpers::recognize_helpers(
        &elf.file,
        unnamed_targets.iter().copied(),
        &plt_stubs,
    )
    .into_iter()
    .map(|(addr, name)| (addr, name.to_owned()))
    .collect();
    // The recognizer above knows the code one Unity version and compiler
    // write. Apple's clang, branch protection and other Unity versions change
    // it, so ask the lifter, which finds the helpers through the runtime's
    // exports.
    if let Some(metadata) = metadata {
        let unknown = unnamed_targets
            .iter()
            .copied()
            .filter(|address| !helpers.contains_key(address) && !plt_stubs.contains_key(address));
        let found = crate::deep_il2cpp_helpers::lifter_helpers(
            input,
            &std::fs::read(metadata)?,
            unknown,
        );
        helpers.extend(found);
    }
    let dispatch = if let Some(metadata) = metadata {
        let regions = targets.iter().map(|method| {
            let address = method.address?;
            let start = usize::try_from(method.offset).ok()?;
            let end = usize::try_from(method.offset.checked_add(method.length)?).ok()?;
            Some((input.get(start..end)?, address))
        });
        crate::deep_il2cpp_dispatch::resolve_batch(&elf.file, regions, metadata)?
    } else {
        BTreeMap::new()
    };

    let executable_ranges = elf.executable_ranges();
    // Shared runtime helpers have no row in the method table, yet every method that
    // calls one with `bl` proves where it starts.
    let mut call_entries = BTreeSet::new();
    for method in methods {
        if let Some(address) = method.address
            && let Some(start) = usize::try_from(method.offset).ok()
            && let Some(end) = method
                .offset
                .checked_add(method.length)
                .and_then(|end| usize::try_from(end).ok())
            && let Some(slice) = input.get(start..end)
        {
            scan_call_targets_in_slice(slice, address, &mut call_entries);
        }
    }
    call_entries
        .retain(|&address| crate::deep_flow::executable_address(&executable_ranges, address));
    // A helper's name never makes it terminal. Each one has to reach a verified import.
    let terminal_entries = crate::deep_elf::terminal_import_stubs(&elf.file);
    let mut known_entries = known_method_addrs;
    known_entries.extend(plt_stubs.keys().copied());
    known_entries.extend(helpers.keys().copied());
    known_entries.extend(call_entries.iter().copied());
    for (addr, _) in elf.symbols() {
        known_entries.insert(addr);
    }
    let code_ranges: Vec<&CodeRange> = elf.code.values().collect();
    let read_word = |va: u64| -> Option<u32> {
        for range in &code_ranges {
            if let Some(delta) = va.checked_sub(range.address)
                && delta + 4 <= range.size
            {
                let off = (range.offset + delta) as usize;
                let bytes = input.get(off..off + 4)?;
                return Some(u32::from_le_bytes(bytes.try_into().ok()?));
            }
        }
        None
    };
    let noreturn = if terminal_entries.is_empty() {
        BTreeSet::new()
    } else {
        crate::deep_flow::discover_noreturn_from_bytes(
            read_word,
            targets
                .iter()
                .filter_map(|method| Some((method.address?, method.length))),
            unnamed_targets.iter().copied(),
            &known_entries,
            &terminal_entries,
            &executable_ranges,
        )
    };
    Ok(Precomputed {
        plt_stubs,
        helpers,
        dispatch,
        noreturn,
        call_entries,
        max_instructions: METHOD_INSTRUCTIONS.load(std::sync::atomic::Ordering::Relaxed),
    })
}

pub fn decompile_map(
    input: Vec<u8>,
    binary: &Path,
    path: &Path,
    metadata: Option<&Path>,
    out: &mut impl Write,
) -> Result<()> {
    let map = read_method_table(path)?;
    let elf = Elf::parse(&input)?;
    let methods = parse_methods(&map, &elf)?;
    let targets: Vec<_> = methods.iter().filter(|method| method.target).collect();
    let precomputed = compute_batch_facts(&elf, &input, &methods, &targets, metadata)?;
    let precomputed_file = write_precomputed(&precomputed)?;
    let file_size = input.len();
    drop(elf);
    drop(input);
    crate::deep_pool::run(
        binary,
        path,
        metadata,
        Some(&precomputed_file.0),
        targets.len(),
        file_size,
        out,
        |index, message| {
            let method = targets.get(index).ok_or("Invalid method result index")?;
            let record = Decompiled {
                integer_parameters: RegisterParameters::new(),
                float_parameters: RegisterParameters::new(),
                resolved_calls: Vec::new(),
                resolved_switch: None,
                control_flow: None,
                code_anchors: Vec::new(),
                name: method.name,
                address: method.address.map(|address| format!("{address:#x}")),
                code: None,
                error: Some(message.to_owned()),
                file_offset: Some(format!("{:#x}", method.offset)),
                range: None,
            };
            let mut row = Vec::new();
            write_json(&mut row, &record)?;
            Ok(row)
        },
    )
}

pub fn decompile_worker(
    input: Vec<u8>,
    path: &Path,
    metadata: Option<&Path>,
    precomputed_path: Option<&Path>,
    requests: impl BufRead,
    out: &mut impl Write,
) -> Result<()> {
    let map = read_method_table(path)?;
    let elf = Elf::parse(&input)?;
    let methods = parse_methods(&map, &elf)?;
    let targets: Vec<_> = methods.iter().filter(|method| method.target).collect();
    let Precomputed {
        plt_stubs,
        helpers,
        dispatch,
        noreturn,
        call_entries,
        max_instructions,
    } = if let Some(precomputed_path) = precomputed_path {
        let file = File::open(precomputed_path)?;
        serde_json::from_reader(std::io::BufReader::new(file))?
    } else {
        compute_batch_facts(&elf, &input, &methods, &targets, metadata)?
    };
    let call_targets = call_targets(&elf, &methods, &plt_stubs, &helpers);
    let mut known_entries: BTreeSet<_> = call_targets.keys().copied().collect();
    known_entries.extend(call_entries);
    let executable_ranges = elf.executable_ranges();
    let managed_code = managed_code(&elf.file);
    let arch = elf.arch;
    drop(elf);
    let landing_pads = if arch == Architecture::Aarch64 {
        landing_pad_counts(
            &input,
            targets
                .iter()
                .filter_map(|method| Some((method.address?, method.length))),
        )
    } else {
        BTreeMap::new()
    };
    let mut program = named_program(input, arch, &methods, &plt_stubs, &helpers)?;
    program.architecture().max_instructions = max_instructions;
    if !noreturn.is_empty() {
        crate::deep_flow::mark_noreturn(program.architecture(), &noreturn)?;
    }
    let flow_context = AnalysisContext {
        targets: &call_targets,
        known_entries: &known_entries,
        executable_ranges: &executable_ranges,
        noreturn: &noreturn,
        managed_code,
    };
    let parameters = metadata.map(|_| deep_parameters::ParameterCapture::install(&mut program));
    writeln!(out, "READY")?;
    out.flush()?;
    for request in requests.lines() {
        let index: usize = request?.parse()?;
        let method = targets.get(index).ok_or("Invalid method request index")?;
        // How long each body takes, to choose the limits from.
        let times = std::env::var_os("FATHOM_PSEUDOCODE_TIMES").is_some();
        if times {
            eprintln!("begin {} {}", method.length, method.name);
        }
        let started = std::time::Instant::now();
        let mut record = decompiled(
            &mut program,
            method.name,
            method.address,
            Some(method.offset),
            Some(MethodBounds {
                arch,
                thumb: method.thumb,
                length: method.length,
                known_entries: &known_entries,
                executable_ranges: &executable_ranges,
            }),
        );
        if times {
            eprintln!(
                "time {:.3} {} {} {}",
                started.elapsed().as_secs_f64(),
                method.length,
                record.code.as_ref().map_or(0, String::len),
                method.name,
            );
        }
        if let Some(error) = &mut record.error
            && error.contains("Flow exceeded maximum allowable instructions")
        {
            *error =
                format!("it has more than {max_instructions} instructions, too many to decompile");
        }
        if let Some(parameters) = &parameters {
            let captured = parameters.take();
            if record.code.is_some() {
                record.integer_parameters = captured.integer;
                record.float_parameters = captured.float;
            }
        }
        let method_dispatch = dispatch.get(&index).cloned();
        let dispatch_calls = method_dispatch
            .as_ref()
            .map_or(&[][..], |d| d.calls.as_slice());
        let flow = if arch == Architecture::Aarch64 {
            method.address.and_then(|address| {
                let mut flow = deep_control_flow::analyze(
                    program.architecture(),
                    address,
                    method.length,
                    &flow_context,
                    dispatch_calls,
                )?;
                flow.set_landing_pads(landing_pads.get(&address).copied().unwrap_or(0));
                Some(flow)
            })
        } else {
            None
        };
        if let Some(dispatch) = method_dispatch {
            attach_dispatch(&mut record, dispatch, &noreturn, flow.as_ref());
        }
        record.control_flow = flow;
        let recycle = record.error.as_deref() == Some(DECOMPILER_PANIC);
        if recycle {
            out.write_all(&[crate::deep_pool::RECYCLE_AFTER_ROW])?;
        }
        write_json(out, &record)?;
        out.flush()?;
        if recycle {
            break;
        }
    }
    Ok(())
}

fn call_targets<'a>(
    elf: &Elf<'_>,
    methods: &[Method<'a>],
    plt_stubs: &'a BTreeMap<u64, String>,
    helpers: &'a BTreeMap<u64, String>,
) -> BTreeMap<u64, CallTarget<'a>> {
    let mut targets = BTreeMap::new();
    for method in methods {
        let Some(address) = method.address else {
            continue;
        };
        targets
            .entry(address)
            .and_modify(|target: &mut CallTarget<'_>| {
                if target.name.as_deref() != Some(method.name) {
                    target.name = None;
                }
                if target.file_offset != Some(method.offset) {
                    target.file_offset = None;
                }
            })
            .or_insert(CallTarget {
                name: Some(Cow::Borrowed(method.name)),
                file_offset: Some(method.offset),
            });
    }
    for (address, function) in elf.symbols() {
        targets
            .entry(address)
            .and_modify(|target| {
                if target.file_offset.is_none() && target.name.as_deref() != Some(&function.name) {
                    target.name = None;
                }
            })
            .or_insert_with(|| CallTarget {
                name: Some(Cow::Owned(function.name)),
                file_offset: None,
            });
    }
    for (&address, name) in plt_stubs.iter().chain(helpers.iter()) {
        targets.entry(address).or_insert_with(|| CallTarget {
            name: Some(Cow::Borrowed(name.as_str())),
            file_offset: None,
        });
    }
    targets
}

fn install_noreturn(
    program: &mut Program,
    targets: impl IntoIterator<Item = (u64, u64)>,
    extra_candidates: impl IntoIterator<Item = u64>,
    known_entries: &BTreeSet<u64>,
    terminal_entries: &BTreeSet<u64>,
    executable_ranges: &[Range<u64>],
) -> Result<BTreeSet<u64>> {
    if terminal_entries.is_empty() {
        return Ok(BTreeSet::new());
    }
    let architecture = program.architecture();
    let space = architecture
        .manager
        .get_default_code_space()
        .ok_or("Missing ARM64 address space")?;
    let loader = architecture
        .loader
        .as_deref()
        .ok_or("Missing method image")?;
    let read = |address| {
        let mut bytes = [0; 4];
        loader
            .load_fill(&mut bytes, &Address::new(space.clone(), address))
            .ok()?;
        Some(u32::from_le_bytes(bytes))
    };
    let noreturn = crate::deep_flow::discover_noreturn_from_bytes(
        read,
        targets,
        extra_candidates,
        known_entries,
        terminal_entries,
        executable_ranges,
    );
    crate::deep_flow::mark_noreturn(architecture, &noreturn)?;
    Ok(noreturn)
}

fn install_aux_symbols(
    program: &mut Program,
    plt_stubs: &BTreeMap<u64, String>,
    helpers: &BTreeMap<u64, String>,
    skip_address: Option<u64>,
) -> Result<()> {
    for (&address, name) in helpers.iter().chain(plt_stubs.iter()) {
        if skip_address == Some(address) {
            continue;
        }
        install_name(program, address, name)?;
    }
    Ok(())
}

fn named_program(
    input: Vec<u8>,
    arch: Architecture,
    methods: &[Method<'_>],
    plt_stubs: &BTreeMap<u64, String>,
    helpers: &BTreeMap<u64, String>,
) -> Result<Program> {
    let mut program = program(input)?;
    let mut named = BTreeSet::new();
    let mut outputs = BTreeMap::new();
    // If an offset has aliases, prefer a name requested for decompilation.
    for method in methods
        .iter()
        .filter(|method| method.target)
        .chain(methods.iter())
    {
        if let Some(address) = method.address
            && named.insert(address)
        {
            let symbol = install_name(&mut program, address, method.name)?;
            if arch == Architecture::Arm && method.thumb {
                set_arm_tmode(program.architecture(), address, method.length, true);
            }
            if arch == Architecture::Aarch64
                && let Some(return_type) = method.return_type
            {
                let architecture = program.architecture();
                if let Entry::Vacant(entry) = outputs.entry(return_type) {
                    entry.insert(return_type.output(architecture)?);
                }
                crate::deep_types::lock_output(architecture, symbol, &outputs[&return_type])?;
            }
        }
    }
    for (&address, name) in helpers.iter().chain(plt_stubs.iter()) {
        if named.insert(address) {
            install_name(&mut program, address, name)?;
        }
    }
    Ok(program)
}

fn set_arm_tmode(
    architecture: &mut ghidra_decompiler::architecture::Architecture,
    address: u64,
    length: u64,
    thumb: bool,
) {
    let Some(space) = architecture.manager.get_default_code_space() else {
        return;
    };
    let Some(ctx) = architecture.context.as_ref() else {
        return;
    };
    let Ok(mut ctx) = ctx.lock() else {
        return;
    };
    let start = Address::new(space, address);
    let end = if length > 0 {
        start.add(length as i64)
    } else {
        Address::invalid()
    };
    let _ = ctx.set_variable_region("TMode", &start, &end, u32::from(thumb));
}

fn parse_methods<'a>(map: &'a str, elf: &Elf<'_>) -> Result<Vec<Method<'a>>> {
    let mut methods = Vec::new();
    for (index, line) in map.lines().enumerate() {
        if line.is_empty() {
            continue;
        }
        if methods.len() == MAX_MAP_ROWS {
            return Err("The method map exceeds 1,000,000 entries".into());
        }
        let bad_row = || {
            format!(
                "Invalid method map row {}. Expected offset, name, 1 or 0, byte length, and optional return type or mode",
                index + 1
            )
        };
        let mut fields = line.split('\t');
        let (Some(offset), Some(name), Some(target), Some(size), extra, None) = (
            fields.next(),
            fields.next(),
            fields.next(),
            fields.next(),
            fields.next(),
            fields.next(),
        ) else {
            return Err(bad_row().into());
        };
        let target = match target {
            "0" => false,
            "1" => true,
            _ => return Err(bad_row().into()),
        };
        if !valid_name(name) {
            return Err(bad_row().into());
        }
        let offset = number(offset).map_err(|_| bad_row())?;
        let length = size.parse().map_err(|_| bad_row())?;
        let address = elf.address_at(offset, length);
        let (return_type, thumb) = match extra {
            None | Some("") => (None, false),
            Some("thumb") if elf.arch == Architecture::Arm => (None, true),
            Some(value) if elf.arch == Architecture::Aarch64 => {
                (Some(HfaReturn::parse(value).ok_or_else(bad_row)?), false)
            }
            _ => return Err(bad_row().into()),
        };
        methods.push(Method {
            name,
            offset,
            length,
            address,
            target,
            thumb,
            return_type,
        });
    }
    if !methods.iter().any(|method| method.target) {
        return Err("The method map contains no requested functions".into());
    }
    Ok(methods)
}

fn program(input: Vec<u8>) -> Result<Program> {
    let mut program = Program::from_image("library", input, None)?;
    let architecture = program.architecture();
    architecture.max_instructions = MAX_INSTRUCTIONS;
    architecture.flowoptions |= ERROR_BADDATA | ERROR_UNIMPLEMENTED;
    // Ghidra's own front end turns this on: a load from a read-only section is the
    // constant stored there, so `fRam…` reads as `0.9`.
    architecture.readonlypropagate = true;
    Ok(program)
}

fn install_name(program: &mut Program, address: u64, name: &str) -> Result<SymbolId> {
    let architecture = program.architecture();
    let space = architecture
        .manager
        .get_default_code_space()
        .ok_or("Missing ARM64 address space")?;
    let position = Address::new(space, address);
    let symbols = architecture.symboltab_mut()?;
    let scope = symbols
        .get_global_scope()
        .ok_or("Missing global symbol scope")?;

    // Use the address and name indexes for a whole Cpp2IL map rather than testing
    // each imported label against a linear scan of previously seeded functions.
    let known = symbols.scope_find_function(scope, &position);
    let base_name = c_identifier(name);
    let unique_name = if symbols
        .scope_query_function_by_name(scope, &base_name)
        .is_some_and(|existing| Some(existing) != known)
    {
        format!("{base_name}_{address:x}")
    } else {
        base_name
    };
    if let Some(symbol) = known {
        symbols.scope_rename_symbol(scope, symbol, &unique_name)?;
        Ok(symbol)
    } else {
        Ok(Database::scope_add_function(
            architecture,
            scope,
            &position,
            &unique_name,
        )?)
    }
}

fn valid_name(name: &str) -> bool {
    !name.is_empty() && name.len() <= MAX_NAME_BYTES && !name.chars().any(char::is_control)
}

fn c_identifier(name: &str) -> String {
    let mut result = String::with_capacity(name.len() + 1);
    if name.starts_with(|first: char| first.is_ascii_digit()) {
        result.push('_');
    }
    result.extend(
        name.chars()
            .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' }),
    );
    result
}

fn decompile_named(
    program: &mut Program,
    address: u64,
    bounds: Option<MethodBounds<'_>>,
    anchor_length: Option<u64>,
) -> Result<PrintOutput> {
    use ghidra_decompiler::error::Error;

    let architecture = program.architecture();
    let space = architecture
        .manager
        .get_default_code_space()
        .ok_or("Missing default code address space")?;
    let first = Address::new(space, address);
    let symbols = architecture.symboltab_mut()?;
    let scope = symbols
        .get_global_scope()
        .ok_or("Missing global symbol scope")?;
    let symbol = symbols
        .scope_find_function(scope, &first)
        .ok_or("Missing method symbol")?;

    let original_flow = architecture.flowoptions;
    if bounds.is_some() {
        architecture.flowoptions |= ERROR_OUTOFBOUNDS;
    }
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        architecture.with_function(symbol, |function, architecture| {
            let first_new = crate::deep_memory::symbol_mark(architecture)?;
            architecture.clear_analysis(function);
            let code = (|| {
                if function.has_no_code() {
                    return Err(Error::Lowlevel("The function has no code".into()));
                }
                if let Some(bounds) = bounds {
                    match bounds.arch {
                        Architecture::Aarch64 => {
                            crate::deep_flow::apply_tail_transfers(
                                function,
                                architecture,
                                &first,
                                bounds.length,
                                bounds.known_entries,
                                bounds.executable_ranges,
                            )?;
                        }
                        Architecture::Arm => {
                            set_arm_tmode(architecture, address, bounds.length, bounds.thumb);
                            crate::deep_flow::apply_arm32_tail_transfers(
                                function,
                                architecture,
                                &first,
                                bounds.length,
                                bounds.thumb,
                                bounds.known_entries,
                            )?;
                        }
                        _ => {}
                    }
                    // ActionStart uses existing basic blocks when flow has already been followed.
                    function.follow_flow(
                        &first,
                        &first.add(bounds.length as i64 - 1),
                        architecture,
                    )?;
                }
                architecture.with_current_action(|action, architecture| {
                    action.reset(function, architecture);
                    action.perform(function, architecture)
                })?;
                deep_print::print_with_anchors(
                    function,
                    architecture,
                    &first,
                    bounds.map(|b| b.length).or(anchor_length),
                )
            })();
            let reclaimed = crate::deep_memory::reclaim(function, architecture, first_new);
            code.and_then(|text| reclaimed.map(|()| text))
        })
    }));
    architecture.flowoptions = original_flow;
    Ok(result.map_err(|_| DECOMPILER_PANIC)??)
}

fn interactive_row<'a>(
    program: &mut Program,
    name: &'a str,
    address: u64,
    offset: Option<u64>,
    map_range: Option<MethodBounds<'_>>,
) -> Decompiled<'a> {
    let (mut row, parameters) = deep_parameters::capture(program, |program| {
        decompiled(program, name, Some(address), offset, map_range)
    });
    if row.code.is_some() {
        row.integer_parameters = parameters.integer;
        row.float_parameters = parameters.float;
    }
    row
}

fn decompiled<'a>(
    program: &mut Program,
    name: &'a str,
    address: Option<u64>,
    offset: Option<u64>,
    map_range: Option<MethodBounds<'_>>,
) -> Decompiled<'a> {
    let mut range = None;
    let result = match (address, map_range) {
        (Some(address), Some(bounds)) => {
            range = Some("control-flow");
            if bounds.length > 0 {
                match decompile_named(program, address, Some(bounds), Some(bounds.length)) {
                    Err(error)
                        if error
                            .to_string()
                            .starts_with("Function flow out of bounds:") =>
                    {
                        decompile_named(program, address, None, Some(bounds.length))
                    }
                    result => {
                        range = Some("metadata");
                        result
                    }
                }
            } else {
                decompile_named(program, address, None, None)
            }
        }
        (Some(address), None) => program
            .decompile(address)
            .map(|code| PrintOutput {
                code,
                anchors: Vec::new(),
            })
            .map_err(Into::into),
        (None, _) => {
            Err("The method range is outside a file-backed executable code section".into())
        }
    };
    let (code, code_anchors, error) = match result {
        Ok(output) if output.code.trim().is_empty() => (
            None,
            Vec::new(),
            Some("The decompiler returned no pseudocode".into()),
        ),
        Ok(output) if output.code.len() > MAX_CODE_BYTES => (
            None,
            Vec::new(),
            Some("The pseudocode exceeds 512 KiB".into()),
        ),
        Ok(output) => (Some(output.code), output.anchors, None),
        Err(error) => (None, Vec::new(), Some(error.to_string())),
    };
    Decompiled {
        name,
        address: address.map(|value| format!("{value:#x}")),
        code,
        error,
        file_offset: offset.map(|value| format!("{value:#x}")),
        range,
        integer_parameters: RegisterParameters::new(),
        float_parameters: RegisterParameters::new(),
        resolved_calls: Vec::new(),
        resolved_switch: None,
        control_flow: None,
        code_anchors,
    }
}

fn write_json(out: &mut impl Write, record: &impl Serialize) -> Result<()> {
    serde_json::to_writer(&mut *out, record)?;
    writeln!(out)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// An ARM64 dylib with `__text`, `il2cpp` and one import stub.
    fn macho_library() -> Vec<u8> {
        fn name16(name: &str) -> [u8; 16] {
            let mut bytes = [0; 16];
            bytes[..name.len()].copy_from_slice(name.as_bytes());
            bytes
        }
        let sections: [(&str, u64, u64, u32, u32); 3] = [
            ("__text", 0x400, 0x10, 0x8000_0400, 0),
            ("il2cpp", 0x410, 0x10, 0x8000_0400, 0),
            ("__stubs", 0x420, 12, 0x8000_0408, 12),
        ];
        let segment_size = 72 + 80 * sections.len() as u32;
        let mut out = Vec::new();
        let words = |out: &mut Vec<u8>, words: &[u32]| {
            out.extend(words.iter().flat_map(|w| w.to_le_bytes()));
        };
        // MH_MAGIC_64, ARM64, MH_DYLIB, 3 commands
        words(&mut out, &[0xfeed_facf, 0x0100_000c, 0, 6, 3, segment_size + 24 + 80, 0, 0]);
        words(&mut out, &[0x19, segment_size]);
        out.extend(name16("__TEXT"));
        for value in [0u64, 0x1000, 0, 0x600] {
            out.extend(value.to_le_bytes());
        }
        words(&mut out, &[5, 5, sections.len() as u32, 0]);
        for (name, address, size, flags, stub_size) in sections {
            out.extend(name16(name));
            out.extend(name16("__TEXT"));
            out.extend(address.to_le_bytes());
            out.extend(size.to_le_bytes());
            words(&mut out, &[address as u32, 2, 0, 0, flags, 0, stub_size, 0]);
        }
        // LC_SYMTAB: one undefined symbol; LC_DYSYMTAB: one indirect entry
        words(&mut out, &[0x2, 24, 0x500, 1, 0x520, 14]);
        let mut dysymtab = [0u32; 20];
        dysymtab[..2].copy_from_slice(&[0xb, 80]);
        dysymtab[14..16].copy_from_slice(&[0x540, 1]);
        words(&mut out, &dysymtab);
        out.resize(0x400, 0);
        // `return field` in il2cpp; everything else returns
        for _ in 0..4 {
            words(&mut out, &[0xd65f_03c0]);
        }
        words(&mut out, &[0xb940_1000, 0xd65f_03c0, 0xd503_201f, 0xd503_201f]);
        words(&mut out, &[0xd503_201f, 0xd503_201f, 0xd65f_03c0]);
        out.resize(0x500, 0);
        words(&mut out, &[1]);
        out.extend([0x01, 0, 0, 0]);
        out.extend(0u64.to_le_bytes());
        out.resize(0x520, 0);
        out.extend(b"\0___cxa_throw\0");
        out.resize(0x540, 0);
        words(&mut out, &[0]);
        out.resize(0x600, 0);
        out
    }

    #[test]
    fn reads_an_ios_library() {
        let input = macho_library();
        let elf = Elf::parse(&input).unwrap();
        assert_eq!(elf.address_at(0x410, 8), Some(0x410));
        assert_eq!(managed_code(&elf.file), Some(0x410..0x420));
        assert_eq!(
            crate::deep_elf::terminal_import_stubs(&elf.file),
            BTreeSet::from([0x420])
        );
        let mut out = Vec::new();
        decompile(input, 0x410, &mut out).unwrap();
        let row: serde_json::Value = serde_json::from_slice(&out).unwrap();
        assert!(row["code"].as_str().unwrap().contains("0x10"), "{row}");
    }

    #[test]
    fn interactive_parameters_use_register_storage_instead_of_print_order() {
        let address = 0x1000;
        // Store an incoming float and integer through the incoming pointer.
        let words = [0xbd00_0000u32, 0xb900_0401, 0xd65f_03c0];
        let bytes: Vec<_> = words.into_iter().flat_map(u32::to_le_bytes).collect();
        let mut baseline =
            Program::from_raw_bytes(bytes.clone(), "AARCH64:LE:64:v8A", address).unwrap();
        let mut inspected = Program::from_raw_bytes(bytes, "AARCH64:LE:64:v8A", address).unwrap();

        let raw = baseline.decompile(address).unwrap();
        let row = interactive_row(&mut inspected, "FUN_1000", address, None, None);
        assert_eq!(row.code.as_deref(), Some(raw.as_str()));
        assert_eq!(
            row.integer_parameters,
            RegisterParameters::from([
                ("x0".to_owned(), "param_2".to_owned()),
                ("w1".to_owned(), "param_3".to_owned()),
            ]),
            "{raw}"
        );
        assert_eq!(
            row.float_parameters,
            RegisterParameters::from([("s0".to_owned(), "param_1".to_owned())]),
            "{raw}"
        );
    }

    #[test]
    fn reused_parameter_capture_does_not_leak_bindings_between_methods() {
        let address = 0x1000;
        // The first method stores two incoming values; the second just returns.
        let words = [0xbd00_0000u32, 0xb900_0401, 0xd65f_03c0, 0xd65f_03c0];
        let bytes: Vec<_> = words.into_iter().flat_map(u32::to_le_bytes).collect();
        let mut program = Program::from_raw_bytes(bytes, "AARCH64:LE:64:v8A", address).unwrap();
        let parameters = deep_parameters::ParameterCapture::install(&mut program);
        let first = decompiled(&mut program, "FUN_1000", Some(address), None, None);
        assert!(first.code.is_some());
        assert!(parameters.take().integer.contains_key("x0"));

        let second = decompiled(&mut program, "FUN_100c", Some(address + 12), None, None);
        assert!(second.code.is_some());
        assert!(parameters.take().integer.is_empty());
    }

    #[test]
    fn file_offsets_map_to_executable_addresses_and_respect_section_extent() {
        let code = CodeRange {
            address: 0x11000,
            offset: 0x1000,
            size: 16,
        };

        assert_eq!(code.address_at(0x1004, 12, 4), Some(0x11004));
        assert_eq!(code.address_at(0x100c, 0, 4), Some(0x1100c));
        assert_eq!(code.address_at(0x1004, 16, 4), None);
        assert_eq!(code.address_at(0x1004, 5, 4), None);
        assert_eq!(code.address_at(0x1002, 4, 4), None);
        assert_eq!(code.address_at(0x11004, 4, 4), None);
        assert_eq!(code.address_at(0xffc, 4, 4), None);
    }

    #[test]
    fn mapped_method_distinguishes_metadata_extent_from_control_flow() {
        // add x0, x0, #1 followed by ret
        let bytes = vec![0x00, 0x04, 0x00, 0x91, 0xc0, 0x03, 0x5f, 0xd6];
        let address = 0x1000;
        let name = "increment";
        let mut program = Program::from_raw_bytes(bytes, "AARCH64:LE:64:v8A", address).unwrap();
        install_name(&mut program, address, name).unwrap();
        let entries = BTreeSet::from([address]);

        let bounded = decompiled(
            &mut program,
            name,
            Some(address),
            Some(0),
            Some(MethodBounds {
                arch: Architecture::Aarch64,
                thumb: false,
                length: 8,
                known_entries: &entries,
                executable_ranges: &[],
            }),
        );
        assert_eq!(bounded.range, Some("metadata"));
        assert!(
            bounded
                .code
                .as_ref()
                .is_some_and(|code| code.contains("return"))
        );

        let extended = decompiled(
            &mut program,
            name,
            Some(address),
            Some(0),
            Some(MethodBounds {
                arch: Architecture::Aarch64,
                thumb: false,
                length: 4,
                known_entries: &entries,
                executable_ranges: &[],
            }),
        );
        assert_eq!(extended.range, Some("control-flow"));
        assert_eq!(extended.code, bounded.code);
    }

    #[test]
    fn direct_tail_transfer_keeps_the_named_callee() {
        let address = 0x1000;
        let words = [0x1400_0002u32, 0xd503_201f, 0x5280_00e0, 0xd65f_03c0];
        let bytes = words.into_iter().flat_map(u32::to_le_bytes).collect();
        let mut program = Program::from_raw_bytes(bytes, "AARCH64:LE:64:v8A", address).unwrap();
        install_name(&mut program, address, "forward").unwrap();
        install_name(&mut program, address + 8, "build_value").unwrap();
        let entries = BTreeSet::from([address, address + 8]);
        let row = decompiled(
            &mut program,
            "forward",
            Some(address),
            Some(0),
            Some(MethodBounds {
                arch: Architecture::Aarch64,
                thumb: false,
                length: 4,
                known_entries: &entries,
                executable_ranges: &[],
            }),
        );
        assert_eq!(row.range, Some("metadata"));
        assert!(
            row.code
                .as_ref()
                .is_some_and(|code| code.contains("build_value")),
            "{:?} {:?}",
            row.code,
            row.error
        );
    }

    #[test]
    fn unnamed_tail_callee_preserves_fallthrough_from_earlier_call() {
        let address = 0x1000;
        // Store at +8, call a stripped helper, store at +16, then tail-call the same helper.
        let words = [
            0xd100_83ffu32,
            0xa901_7bfd,
            0xf900_03f3,
            0xaa00_03f3,
            0xf900_0401,
            0x9400_0006,
            0xf900_0a7f,
            0xf940_03f3,
            0xa941_7bfd,
            0x9100_83ff,
            0x1400_0001,
            0xd65f_03c0,
        ];
        let decompile = |words: [u32; 12], executable_end| {
            let bytes = words.into_iter().flat_map(u32::to_le_bytes).collect();
            let mut program = Program::from_raw_bytes(bytes, "AARCH64:LE:64:v8A", address).unwrap();
            install_name(&mut program, address, "store_twice").unwrap();
            decompiled(
                &mut program,
                "store_twice",
                Some(address),
                Some(0),
                Some(MethodBounds {
                    arch: Architecture::Aarch64,
                    thumb: false,
                    length: 44,
                    known_entries: &BTreeSet::from([address]),
                    executable_ranges: std::slice::from_ref(&(address..executable_end)),
                }),
            )
        };
        let row = decompile(words, address + 48);
        let code = row.code.as_deref().unwrap();
        assert_eq!(row.range, Some("metadata"), "{code}");
        assert!(
            code.contains(" + 8)") && code.contains(" + 0x10)"),
            "{code}"
        );
        assert!(!code.contains("Changing call to branch"), "{code}");

        let unmapped = decompile(words, address + 44);
        assert_eq!(unmapped.range, Some("control-flow"));

        let mut mismatched_frame = words;
        mismatched_frame[8] = 0xa940_7bfd; // Restore LR from a different stack slot.
        let mismatched_frame = decompile(mismatched_frame, address + 48);
        assert_eq!(mismatched_frame.range, Some("control-flow"));

        let mut absent_call = words;
        absent_call[5] = 0xd503_201f; // NOP in place of BL.
        let absent_call = decompile(absent_call, address + 48);
        assert_eq!(absent_call.range, Some("control-flow"));
    }

    #[test]
    fn aggregate_return_preserves_components_from_a_typed_callee() {
        let entry = 0x1000;
        let callee = entry + 24;
        // ARM64 caller returns the sum and difference of its callee's s2 and s3 outputs.
        let words = [
            0xa9bf_7bfdu32,
            0x9400_0005,
            0x1e23_2840,
            0x1e22_3861,
            0xa8c1_7bfd,
            0xd65f_03c0,
            0x1e2e_1000,
            0x1e20_1001,
            0x1e21_1002,
            0x1e22_1003,
            0xd65f_03c0,
        ];
        let bytes = words.into_iter().flat_map(u32::to_le_bytes).collect();
        let mut program = Program::from_raw_bytes(bytes, "AARCH64:LE:64:v8A", entry).unwrap();
        let entry_symbol = install_name(&mut program, entry, "get_size").unwrap();
        let callee_symbol = install_name(&mut program, callee, "get_rect").unwrap();
        let architecture = program.architecture();
        let size = HfaReturn::Vector2.output(architecture).unwrap();
        let rect = HfaReturn::Rect.output(architecture).unwrap();
        crate::deep_types::lock_output(architecture, entry_symbol, &size).unwrap();
        crate::deep_types::lock_output(architecture, callee_symbol, &rect).unwrap();
        let code = decompile_named(
            &mut program,
            entry,
            Some(MethodBounds {
                arch: Architecture::Aarch64,
                thumb: false,
                length: 24,
                known_entries: &BTreeSet::from([entry, callee]),
                executable_ranges: &[],
            }),
            Some(24),
        )
        .unwrap()
        .code;
        assert!(code.contains("Vector2 get_size"), "{code}");
        assert!(code.contains(".width"), "{code}");
        assert!(code.contains(".height"), "{code}");
        assert!(code.contains(" + ") && code.contains(" - "), "{code}");
    }

    #[test]
    fn arm32_and_thumb_methods_decompile_with_tmode_and_parameter_capture() {
        let arm_addr = 0x1000u64;
        // ARM32: add r0, r0, #1; bx lr
        let arm_bytes: Vec<u8> = [0xe280_0001u32, 0xe12f_ff1e]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect();
        let mut arm_prog =
            Program::from_raw_bytes(arm_bytes, "ARM:LE:32:v8:default", arm_addr).unwrap();
        install_name(&mut arm_prog, arm_addr, "inc_arm").unwrap();
        let arm_entries = BTreeSet::from([arm_addr]);
        let arm_row = interactive_row(
            &mut arm_prog,
            "inc_arm",
            arm_addr,
            Some(0),
            Some(MethodBounds {
                arch: Architecture::Arm,
                thumb: false,
                length: 8,
                known_entries: &arm_entries,
                executable_ranges: &[],
            }),
        );
        let arm_code = arm_row.code.as_deref().unwrap();
        assert!(
            arm_code.contains("return") && arm_code.contains("+ 1"),
            "{arm_code}"
        );
        assert!(
            arm_row.integer_parameters.contains_key("r0"),
            "{:?}",
            arm_row.integer_parameters
        );

        let thumb_addr = 0x2000u64;
        // Thumb-2: adds r0, #1 (0x3001); bx lr (0x4770)
        let thumb_bytes: Vec<u8> = [0x3001u16, 0x4770]
            .into_iter()
            .flat_map(u16::to_le_bytes)
            .collect();
        let mut thumb_prog =
            Program::from_raw_bytes(thumb_bytes, "ARM:LE:32:v8:default", thumb_addr).unwrap();
        install_name(&mut thumb_prog, thumb_addr, "inc_thumb").unwrap();
        let thumb_entries = BTreeSet::from([thumb_addr]);
        let thumb_row = interactive_row(
            &mut thumb_prog,
            "inc_thumb",
            thumb_addr,
            Some(0),
            Some(MethodBounds {
                arch: Architecture::Arm,
                thumb: true,
                length: 4,
                known_entries: &thumb_entries,
                executable_ranges: &[],
            }),
        );
        let thumb_code = thumb_row.code.as_deref().unwrap();
        assert!(
            thumb_code.contains("return") && thumb_code.contains("+ 1"),
            "{thumb_code}"
        );
        assert!(
            thumb_row.integer_parameters.contains_key("r0"),
            "{:?}",
            thumb_row.integer_parameters
        );
    }
}
