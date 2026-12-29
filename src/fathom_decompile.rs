//! `decompile`: index the build, run the ARM64 engine over the selected bodies,
//! format each one with the facts the index proves, and write the listings.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt::Write as _;
use std::io::{IsTerminal, Write};
use std::path::{Path, PathBuf};
use std::time::Instant;

use fathom_readable::{CodeAnchor, Field, Input, ResolvedCall, ResolvedSwitch};
use serde::{Deserialize, Serialize};

use crate::fathom::{self, Body, Options};
use crate::fathom_input::{self, Part};
use crate::il2cpp_index::{Index, Kind, MethodInfo, Shape, TypeInfo};
use crate::inspect::Result;

/// UnityEngine structs the engine can return in float registers when told the type.
const FLOAT_RETURNS: &[&str] = &[
    "Vector2",
    "Vector3",
    "Vector4",
    "Quaternion",
    "Rect",
    "Color",
];
const MAX_FILE_NAME_BYTES: usize = 180;

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct EngineRow {
    file_offset: String,
    code: Option<String>,
    error: Option<String>,
    #[serde(default)]
    integer_parameters: BTreeMap<String, String>,
    #[serde(default)]
    float_parameters: BTreeMap<String, String>,
    #[serde(default)]
    resolved_calls: Vec<ResolvedCall>,
    resolved_switch: Option<ResolvedSwitch>,
    #[serde(default)]
    code_anchors: Vec<CodeAnchor>,
    control_flow: Option<EngineFlow>,
}

#[derive(Deserialize)]
struct EngineFlow {
    #[serde(default)]
    incomplete: bool,
    #[serde(default)]
    calls: Vec<EngineCall>,
    #[serde(default, rename = "unreachedCalls")]
    unreached_calls: Vec<EngineCall>,
    /// Calls and jumps out of unreached code that may reach managed code
    /// and that `unreached_calls` does not name.
    #[serde(default, rename = "unreachedOtherCalls")]
    unreached_other_calls: usize,
    /// The landing pads the method's exception table lists.
    #[serde(default, rename = "landingPads")]
    landing_pads: usize,
}

#[derive(Deserialize)]
struct EngineCall {
    name: Option<String>,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct OutputRow<'a> {
    address: String,
    file_offset: String,
    length: u64,
    assembly: &'a str,
    #[serde(rename = "type")]
    type_name: &'a str,
    method: &'a str,
    signature: &'a str,
    symbol: &'a str,
    #[serde(skip_serializing_if = "Option::is_none")]
    instance: Option<&'a str>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    shared_with: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    code: Option<&'a str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    raw: Option<&'a str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    error: Option<&'a str>,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    structured_switch: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    anchors: Option<&'a [CodeAnchor]>,
    #[serde(skip_serializing_if = "Option::is_none")]
    resolved_calls: Option<&'a serde_json::Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    control_flow: Option<&'a serde_json::Value>,
}

/// What the index proves about one method, in the shape the formatter takes.
pub(crate) struct Context {
    pub(crate) fields: BTreeMap<u64, Field>,
    pub(crate) argument_names: BTreeMap<String, String>,
}

struct Rendered {
    code: Option<String>,
    raw: Option<String>,
    error: Option<String>,
    structured_switch: bool,
    anchors: Vec<CodeAnchor>,
    resolved_calls: usize,
    evidence: Option<(serde_json::Value, serde_json::Value)>,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct Summary<'a> {
    tool: &'static str,
    version: &'static str,
    library: &'a str,
    metadata: &'a str,
    metadata_version: u32,
    assemblies: Vec<&'a str>,
    types: usize,
    methods: usize,
    recovered: usize,
    failed: usize,
    structured_switches: usize,
    resolved_interface_calls: usize,
    seconds: Seconds,
}

#[derive(Serialize)]
struct Seconds {
    index: f64,
    decompile: f64,
    format: f64,
    write: f64,
    total: f64,
}

pub(crate) fn run(options: &Options, out: &mut dyn Write) -> Result<()> {
    let started = Instant::now();
    let to_stdout = options.output.is_none() && options.selection.narrowed();
    let progress = !options.quiet && std::io::stderr().is_terminal();
    let note = |text: &str| {
        if !options.quiet {
            eprintln!("{text}");
        }
    };

    let (game, index) = fathom::load_index(options)?;
    let bodies = fathom::collect_bodies(&index, &options.selection);
    let targets: Vec<&Body> = bodies.values().filter(|body| body.selected).collect();
    if index.encrypted {
        return Err(format!(
            "No pseudocode for this build: {}. decompile without --pseudocode writes its types, fields and method signatures",
            fathom_il2cpp::ENCRYPTED
        )
        .into());
    }
    if targets.is_empty() {
        return Err("Nothing selected: no method with a native body matches. Try `info` to see the assemblies, or --all".into());
    }
    let index_seconds = started.elapsed().as_secs_f64();
    note(&format!(
        "indexed {} types and {} methods in {:.2} s; selected native bodies: {}",
        index.types.len(),
        index.methods.len(),
        index_seconds,
        targets.len()
    ));

    let output = match (&options.output, to_stdout) {
        (_, true) => None,
        (Some(path), _) => Some(path.clone()),
        (None, _) => Some(default_output(&options.inputs)),
    };
    if let Some(directory) = &output {
        prepare_output(directory, "code")?;
    }

    let fathom_input::Game { library, metadata } = game;
    let library_origin = library.origin.clone();
    let metadata_origin = metadata.origin.clone();
    let symbols = symbols(&index, &bodies);
    let decompile_started = Instant::now();
    let lines = engine(
        &index, &bodies, &targets, &symbols, library, metadata, progress,
    )?;
    let decompile_seconds = decompile_started.elapsed().as_secs_f64();

    let format_started = Instant::now();
    let lines: Vec<&[u8]> = lines
        .split(|&byte| byte == b'\n')
        .filter(|line| !line.is_empty())
        .collect();
    if lines.len() != targets.len() {
        return Err("The engine did not return one row per selected method".into());
    }
    let rendered = render_all(&index, &targets, &lines, options)?;
    let format_seconds = format_started.elapsed().as_secs_f64();

    let write_started = Instant::now();
    let recovered = rendered.iter().filter(|row| row.code.is_some()).count();
    let mut selected_types = 0;
    if let Some(directory) = &output {
        selected_types = write_output(
            directory, &index, &bodies, &targets, &rendered, &symbols, options,
        )?;
    } else {
        for (body, row) in targets.iter().zip(&rendered) {
            let (method, _) = primary(&index, body);
            match (&row.code, &row.error) {
                (Some(code), _) => writeln!(out, "{}\n", code.trim_end())?,
                (None, error) => writeln!(
                    out,
                    "// {}\n// not recovered: {}\n",
                    method.signature,
                    commented(error.as_deref())
                )?,
            }
        }
    }
    let seconds = Seconds {
        index: index_seconds,
        decompile: decompile_seconds,
        format: format_seconds,
        write: write_started.elapsed().as_secs_f64(),
        total: started.elapsed().as_secs_f64(),
    };
    note(&format!(
        "recovered {} of {} in {:.1} s (index {:.2}, decompile {:.1}, format {:.2}){}",
        recovered,
        targets.len(),
        seconds.total,
        seconds.index,
        seconds.decompile,
        seconds.format,
        output
            .as_ref()
            .map_or_else(String::new, |directory| format!(
                " -> {}",
                directory.display()
            ))
    ));
    if let Some(directory) = &output {
        let mut assemblies: Vec<&str> = targets
            .iter()
            .map(|body| {
                let (method, _) = primary(&index, body);
                index.assemblies[index.types[method.owner as usize].assembly]
                    .name
                    .as_str()
            })
            .collect();
        assemblies.sort_unstable();
        assemblies.dedup();
        let summary = Summary {
            tool: "fathom",
            version: env!("CARGO_PKG_VERSION"),
            library: &library_origin,
            metadata: &metadata_origin,
            metadata_version: index.metadata_version,
            assemblies,
            types: selected_types,
            methods: targets.len(),
            recovered,
            failed: targets.len() - recovered,
            structured_switches: rendered.iter().filter(|row| row.structured_switch).count(),
            resolved_interface_calls: rendered.iter().map(|row| row.resolved_calls).sum(),
            seconds,
        };
        let mut text = serde_json::to_string_pretty(&summary)?;
        text.push('\n');
        std::fs::write(directory.join("summary.json"), text)?;
    }
    Ok(())
}

/// Runs the ARM64 engine over `targets`: one JSON row per target, in order.
fn engine(
    index: &Index,
    bodies: &BTreeMap<u64, Body>,
    targets: &[&Body],
    symbols: &HashMap<u64, String>,
    library: Part,
    metadata: Part,
    progress: bool,
) -> Result<Vec<u8>> {
    // The engine reopens the library, the metadata and the method table by path.
    let work = WorkDirectory::create()?;
    let table_path = work.path.join("methods.tsv");
    let called = direct_targets(index, targets, &library.bytes);
    std::fs::write(&table_path, method_table(index, bodies, symbols, &called))?;
    let library_path = on_disk(&library, &work.path.join("libil2cpp.so"))?;
    let metadata_path = on_disk(&metadata, &work.path.join("global-metadata.dat"))?;
    drop(metadata);
    let mut sink = Progress {
        bytes: Vec::new(),
        done: 0,
        total: targets.len(),
        shown: Instant::now(),
        enabled: progress,
    };
    crate::deep::decompile_map(
        library.bytes,
        &library_path,
        &table_path,
        Some(&metadata_path),
        &mut sink,
    )?;
    sink.finish();
    drop(work);
    Ok(sink.bytes)
}

/// How long [`pseudocode`] lets one body take, in seconds.
const PSEUDOCODE_METHOD_SECONDS: u64 = 600;
/// The most instructions a body [`pseudocode`] writes may have: 24 KB of
/// ARM64, as much as the lifter takes on. Past it one body can take longer
/// than the rest of the game, and nothing is written until all are done.
const PSEUDOCODE_INSTRUCTIONS: u32 = (fathom_il2cpp::lift::MAX_CODE / 4) as u32;

/// Limits every body [`pseudocode_in`] decompiles as [`pseudocode`] does:
/// by its length, and by wall-clock time only as a last resort, so that two
/// runs write the same however busy the machine is.
pub(crate) fn set_pseudocode_limits() {
    crate::deep_pool::set_method_timeout(PSEUDOCODE_METHOD_SECONDS);
    crate::deep::set_max_instructions(PSEUDOCODE_INSTRUCTIONS);
}

/// A managed method to write as pseudocode.
pub struct PseudocodeRequest {
    /// Its native body, when the caller knows it; otherwise the method's
    /// own body, or its first instantiation's.
    pub address: Option<u64>,
    /// The length of that body in bytes, when the caller knows it: for a
    /// body the index does not list (shared generic code, say).
    pub length: Option<u64>,
    /// The assembly's name without `.dll`, and the method's token in it.
    pub assembly: String,
    pub token: u32,
}

/// The pseudocode of the requested methods of an IL2CPP build, as
/// `fathom decompile` writes it (with managed names), in request order; or
/// why there is none.
///
/// `inputs` are what `fathom decompile` takes: the library and its
/// metadata, an APK, or a folder of them. The engine runs in worker
/// processes of the current executable, started with `--decompile-worker`
/// as their first argument: a program that calls this hands such a command
/// line to [`crate::run_cli`].
pub fn pseudocode(
    inputs: &[PathBuf],
    requests: &[PseudocodeRequest],
) -> std::result::Result<Vec<std::result::Result<String, String>>, Box<dyn std::error::Error>> {
    set_pseudocode_limits();
    let game = fathom_input::load(inputs)?;
    let index = Index::build(&game.library.bytes, &game.metadata.bytes)?;
    pseudocode_in(game, &index, requests)
}

/// [`pseudocode`] for a build already loaded and indexed. Each body may
/// take up to [`PSEUDOCODE_METHOD_SECONDS`], when the caller set that
/// limit (see [`set_pseudocode_limits`]).
pub(crate) fn pseudocode_in(
    game: fathom_input::Game,
    index: &Index,
    requests: &[PseudocodeRequest],
) -> std::result::Result<Vec<std::result::Result<String, String>>, Box<dyn std::error::Error>> {
    let mut by_token: HashMap<(&str, u32), u32> = HashMap::new();
    for (number, method) in index.methods.iter().enumerate() {
        let assembly = &index.assemblies[index.types[method.owner as usize].assembly].name;
        by_token.insert((assembly.as_str(), method.token), number as u32);
    }
    let everything = fathom::Selection {
        all: true,
        ..fathom::Selection::default()
    };
    let mut bodies = fathom::collect_bodies(&index, &everything);
    for body in bodies.values_mut() {
        body.selected = false;
    }
    // Each request's body and method.
    let mut chosen: Vec<std::result::Result<(u64, u32), String>> =
        Vec::with_capacity(requests.len());
    for request in requests {
        let Some(&number) = by_token.get(&(request.assembly.as_str(), request.token)) else {
            chosen.push(Err("the metadata has no such method".to_owned()));
            continue;
        };
        let method = &index.methods[number as usize];
        let address = request
            .address
            .or(method.address)
            .or_else(|| method.instances.first().map(|instance| instance.address));
        let Some(address) = address else {
            chosen.push(Err("no native code".to_owned()));
            continue;
        };
        // Code the index lists for no method (code generic instances
        // share, say): read as the requested method.
        let body = bodies.entry(address).or_insert_with(|| Body {
            address,
            length: request.length.unwrap_or_else(|| index.length(address)),
            owners: Vec::new(),
            selected: false,
        });
        if body.owners.iter().all(|owner| owner.method != number) {
            body.owners.push(fathom::BodyOwner {
                method: number,
                instance: None,
                returns: None,
            });
        }
        body.selected = true;
        if let Some(at) = body.owners.iter().position(|owner| owner.method == number) {
            let owner = body.owners.remove(at);
            body.owners.insert(0, owner);
        }
        chosen.push(Ok((body.address, number)));
    }
    let targets: Vec<&Body> = bodies.values().filter(|body| body.selected).collect();
    let mut found: HashMap<(u64, u32), std::result::Result<String, String>> = HashMap::new();
    if !targets.is_empty() {
        let symbols = symbols(&index, &bodies);
        let fathom_input::Game { library, metadata } = game;
        let lines = engine(
            &index, &bodies, &targets, &symbols, library, metadata, false,
        )?;
        let lines: Vec<&[u8]> = lines
            .split(|&byte| byte == b'\n')
            .filter(|line| !line.is_empty())
            .collect();
        if lines.len() != targets.len() {
            return Err("The engine did not return one row per selected method".into());
        }
        let options = Options {
            inputs: Vec::new(),
            selection: fathom::Selection::default(),
            output: None,
            json: false,
            raw: false,
            evidence: false,
            quiet: true,
            pseudocode: true,
            dlls: false,
            stat: false,
        };
        // Each requested method is rendered as its body's first owner: two
        // methods may share code (folded, or shared generic code), and the
        // rendering takes the method's signature and names from that owner.
        let line_at: HashMap<u64, &[u8]> = targets
            .iter()
            .map(|body| body.address)
            .zip(lines.iter().copied())
            .collect();
        let mut wanted: Vec<(u64, u32)> = chosen.iter().filter_map(|c| c.clone().ok()).collect();
        wanted.sort_unstable();
        wanted.dedup();
        let views: Vec<Body> = wanted
            .iter()
            .map(|&(address, number)| {
                let mut body = bodies[&address].clone();
                if let Some(at) = body.owners.iter().position(|owner| owner.method == number) {
                    let owner = body.owners.remove(at);
                    body.owners.insert(0, owner);
                }
                body
            })
            .collect();
        let view_refs: Vec<&Body> = views.iter().collect();
        let view_lines: Vec<&[u8]> = wanted.iter().map(|(address, _)| line_at[address]).collect();
        let rendered = render_all(&index, &view_refs, &view_lines, &options)?;
        for (&key, row) in wanted.iter().zip(rendered) {
            found.insert(
                key,
                match (row.code, row.error) {
                    (Some(code), _) => Ok(code),
                    (None, error) => Err(error.unwrap_or_else(|| "no method body".to_owned())),
                },
            );
        }
    }
    Ok(chosen
        .into_iter()
        .map(|key| key.and_then(|key| found[&key].clone()))
        .collect())
}

fn primary<'a>(index: &'a Index, body: &'a Body) -> (&'a MethodInfo, Option<&'a str>) {
    let owner = &body.owners[0];
    (
        &index.methods[owner.method as usize],
        owner.instance.as_deref(),
    )
}

pub(crate) fn default_output(inputs: &[PathBuf]) -> PathBuf {
    let stem = inputs
        .first()
        .and_then(|input| {
            let input = input.canonicalize().unwrap_or_else(|_| input.clone());
            let name = if input.is_dir() {
                input.file_name()
            } else {
                input.file_stem()
            }?;
            Some(name.to_string_lossy().into_owned())
        })
        .unwrap_or_else(|| "game".to_owned());
    PathBuf::from(format!("{stem}.fathom"))
}

/// A fresh directory, or a previous run's: anything else is left alone.
/// An earlier run's listings (`code`, `cs`) go; `folder` is made.
pub(crate) fn prepare_output(directory: &Path, folder: &str) -> Result<()> {
    if directory.exists() {
        let empty = std::fs::read_dir(directory)?.next().is_none();
        let ours = std::fs::read_to_string(directory.join("summary.json"))
            .is_ok_and(|text| text.contains("\"tool\": \"fathom\""));
        if !empty && !ours {
            return Err(format!(
                "{} exists and is not a fathom output folder; choose another with -o",
                directory.display()
            )
            .into());
        }
        for listing in ["code", "cs", "dll"] {
            let path = directory.join(listing);
            if ours && path.is_dir() {
                std::fs::remove_dir_all(path)?;
            }
        }
    }
    std::fs::create_dir_all(directory.join(folder))?;
    Ok(())
}

struct WorkDirectory {
    path: PathBuf,
}

impl WorkDirectory {
    fn create() -> Result<Self> {
        let nonce = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0, |elapsed| elapsed.as_nanos());
        let path = std::env::temp_dir().join(format!("fathom-{}-{nonce}", std::process::id()));
        let mut builder = std::fs::DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            builder.mode(0o700);
        }
        builder.create(&path)?;
        Ok(Self { path })
    }
}

impl Drop for WorkDirectory {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.path);
    }
}

fn on_disk(part: &Part, fallback: &Path) -> Result<PathBuf> {
    if let Some(path) = &part.path {
        return Ok(path.clone());
    }
    std::fs::write(fallback, &part.bytes)?;
    Ok(fallback.to_owned())
}

struct Progress {
    bytes: Vec<u8>,
    done: usize,
    total: usize,
    shown: Instant,
    enabled: bool,
}

impl Progress {
    fn finish(&self) {
        if self.enabled {
            eprint!("\r\x1b[K");
        }
    }
}

impl Write for Progress {
    fn write(&mut self, buffer: &[u8]) -> std::io::Result<usize> {
        self.done += buffer.iter().filter(|&&byte| byte == b'\n').count();
        self.bytes.extend_from_slice(buffer);
        if self.enabled && self.shown.elapsed().as_millis() >= 100 {
            self.shown = Instant::now();
            eprint!("\rdecompiling {}/{}", self.done, self.total);
        }
        Ok(buffer.len())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

/// One C identifier per native body. A name two bodies would share gets its address.
fn symbols(index: &Index, bodies: &BTreeMap<u64, Body>) -> HashMap<u64, String> {
    let mut names: HashMap<u64, String> = HashMap::with_capacity(bodies.len());
    let mut uses: HashMap<String, u32> = HashMap::new();
    for body in bodies.values() {
        let (method, _) = primary(index, body);
        let name = fathom::symbol(&index.types[method.owner as usize].full_name, &method.name);
        *uses.entry(name.clone()).or_default() += 1;
        names.insert(body.address, name);
    }
    for (address, name) in &mut names {
        if uses[name.as_str()] > 1 {
            let _ = write!(name, "_{address:x}");
        }
    }
    names
}

/// The return type the engine needs to read a float-struct return from registers.
fn float_return(index: &Index, body: &Body) -> Option<&'static str> {
    let mut agreed = None;
    for owner in &body.owners {
        let name = owner
            .returns
            .and_then(|definition| index.types.get(definition as usize))
            .filter(|info| {
                info.namespace == "UnityEngine"
                    && !info.nested
                    && matches!(
                        index.assemblies[info.assembly].name.as_str(),
                        "UnityEngine.CoreModule" | "UnityEngine"
                    )
            })
            .and_then(|info| FLOAT_RETURNS.iter().find(|name| **name == info.name))?;
        // Bodies shared by several methods need one agreeing layout.
        if agreed
            .replace(*name)
            .is_some_and(|previous| previous != *name)
        {
            return None;
        }
    }
    agreed
}

/// Addresses the selected bodies call or branch to directly.
fn direct_targets(index: &Index, targets: &[&Body], library: &[u8]) -> HashSet<u64> {
    let mut called = HashSet::new();
    for body in targets {
        let code = index
            .file_offset(body.address)
            .and_then(|offset| usize::try_from(offset).ok())
            .and_then(|start| library.get(start..start.checked_add(body.length as usize)?));
        if index.is_32bit() {
            if index.is_thumb(body.address) {
                continue;
            }
            for (position, word) in code.unwrap_or_default().chunks_exact(4).enumerate() {
                let word = u32::from_le_bytes(word.try_into().expect("word"));
                let is_arm_branch = (word >> 28 != 0xf && (word & 0x0e00_0000) == 0x0a00_0000)
                    || (word & 0xfe00_0000) == 0xfa00_0000;
                if is_arm_branch
                    && let Some(target) = crate::deep_flow::arm32_direct_branch_target(
                        word,
                        body.address + position as u64 * 4,
                    )
                {
                    called.insert(target & !1);
                }
            }
            continue;
        }
        for (position, word) in code.unwrap_or_default().chunks_exact(4).enumerate() {
            let word = u32::from_le_bytes(word.try_into().expect("word"));
            if matches!(word & 0xfc00_0000, 0x9400_0000 | 0x1400_0000)
                && let Some(target) =
                    crate::deep_flow::direct_branch_target(word, body.address + position as u64 * 4)
            {
                called.insert(target);
            }
        }
    }
    called
}

/// The engine's method table: every selected body, and the names of the rest so
/// callees read by name. An unselected generic instantiation is listed only when
/// selected code calls it, which keeps the table to what a worker can use.
fn method_table(
    index: &Index,
    bodies: &BTreeMap<u64, Body>,
    symbols: &HashMap<u64, String>,
    called: &HashSet<u64>,
) -> String {
    let mut table = String::with_capacity(bodies.len() * 72);
    for body in bodies.values() {
        let instantiation = body.owners.iter().all(|owner| owner.instance.is_some());
        if !body.selected && instantiation && !called.contains(&body.address) {
            continue;
        }
        let Some(offset) = index.file_offset(body.address) else {
            continue;
        };
        let _ = write!(
            table,
            "{offset:#x}\t{}\t{}\t{}",
            symbols[&body.address],
            u8::from(body.selected),
            body.length
        );
        if index.is_32bit() {
            if index.is_thumb(body.address) {
                table.push_str("\tthumb");
            }
        } else if let Some(name) = float_return(index, body) {
            let _ = write!(table, "\tUnityEngine.{name}");
        }
        table.push('\n');
    }
    table
}

/// Field and argument names for a method, when its owner has a fixed class layout.
pub(crate) fn context(index: &Index, method: &MethodInfo, length: u64) -> Context {
    let mut context = Context {
        fields: BTreeMap::new(),
        argument_names: BTreeMap::new(),
    };
    let owner = &index.types[method.owner as usize];
    if owner.kind != Kind::Class || length == 0 {
        return context;
    }
    // A generic class lays its fields out per instantiation, so it yields none here.
    for (offset, field) in index.instance_fields(method.owner) {
        let (byte_width, ty, enum_values) = match field.shape {
            Shape::Integer(width) => (usize::from(width), field.type_name.clone(), BTreeMap::new()),
            Shape::Single => (4, field.type_name.clone(), BTreeMap::new()),
            Shape::Double => (8, field.type_name.clone(), BTreeMap::new()),
            Shape::Pointer => (
                index.pointer_size() as usize,
                field.type_name.clone(),
                BTreeMap::new(),
            ),
            Shape::Enum(definition) => {
                let Some(info) = index.types.get(definition as usize) else {
                    continue;
                };
                // A value two members share has no single label.
                let mut labels: BTreeMap<i64, Option<&str>> = BTreeMap::new();
                for (label, value) in &info.enum_values {
                    labels
                        .entry(*value)
                        .and_modify(|entry| *entry = None)
                        .or_insert(Some(label));
                }
                let values = labels
                    .into_iter()
                    .filter_map(|(value, label)| Some((value, label?.to_owned())))
                    .collect();
                (usize::from(info.enum_width), info.name.clone(), values)
            }
            Shape::Other => continue,
        };
        let name = field
            .name
            .strip_prefix('<')
            .and_then(|name| name.strip_suffix(">k__BackingField"))
            .filter(|name| identifier(name))
            .unwrap_or(&field.name);
        context.fields.insert(
            offset,
            Field {
                name: name.to_owned(),
                ty,
                byte_width,
                enum_values,
            },
        );
    }

    let mut integer_lane = usize::from(!method.is_static);
    let mut float_lane = 0;
    let mut used: HashSet<&str> = HashSet::new();
    if !method.is_static {
        used.insert("this");
    }
    if index.is_32bit() {
        // AAPCS32 softfp (Android armeabi-v7a): 32-bit scalars and pointers take r0..r3 in order.
        // Keyed as x0..x3 so fathom_readable matches them against remapped integer_parameters.
        for parameter in &method.parameters {
            if !identifier(&parameter.name) || !used.insert(&parameter.name) {
                break;
            }
            let fits_word = match parameter.shape {
                Shape::Integer(width) => width <= 4,
                Shape::Single | Shape::Pointer => true,
                Shape::Enum(definition) => index
                    .types
                    .get(definition as usize)
                    .is_some_and(|info| info.enum_width <= 4),
                _ => false,
            };
            if !fits_word || integer_lane >= 4 {
                break;
            }
            let register = format!("x{integer_lane}");
            integer_lane += 1;
            context
                .argument_names
                .insert(register, parameter.name.clone());
        }
        return context;
    }

    // AAPCS64: integers and pointers take x0..x7 in order, floats take v0..v7.
    // A parameter of a generic type ends the walk like any other struct-shaped one.
    for parameter in &method.parameters {
        if !identifier(&parameter.name) || !used.insert(&parameter.name) {
            break;
        }
        let register = match parameter.shape {
            Shape::Single if float_lane < 8 => {
                float_lane += 1;
                format!("s{}", float_lane - 1)
            }
            Shape::Double if float_lane < 8 => {
                float_lane += 1;
                format!("d{}", float_lane - 1)
            }
            Shape::Integer(width) if integer_lane < 8 => {
                integer_lane += 1;
                format!("{}{}", if width <= 4 { 'w' } else { 'x' }, integer_lane - 1)
            }
            Shape::Pointer if integer_lane < 8 => {
                integer_lane += 1;
                format!("x{}", integer_lane - 1)
            }
            Shape::Enum(definition) if integer_lane < 8 => {
                let wide = index
                    .types
                    .get(definition as usize)
                    .is_some_and(|info| info.enum_width > 4);
                integer_lane += 1;
                format!("{}{}", if wide { 'x' } else { 'w' }, integer_lane - 1)
            }
            // A struct can take several registers, so later lanes are unknown.
            _ => break,
        };
        context
            .argument_names
            .insert(register, parameter.name.clone());
    }
    context
}

fn identifier(text: &str) -> bool {
    let mut characters = text.chars();
    characters
        .next()
        .is_some_and(|first| first.is_ascii_alphabetic() || first == '_')
        && characters.all(|character| character.is_ascii_alphanumeric() || character == '_')
}

/// The compact switch needs each arm's interface method declared the way the engine saw it.
pub(crate) fn supports_switch(
    index: &Index,
    shape: &ResolvedSwitch,
    calls: &[ResolvedCall],
    caller: &MethodInfo,
) -> bool {
    shape.cases.iter().all(|arm| {
        let mut targets = calls.iter().filter(|call| call.address == arm.call_address);
        let (Some(target), None) = (targets.next(), targets.next()) else {
            return false;
        };
        let Some(interface) = index
            .type_named(&target.interface_name)
            .map(|definition| &index.types[definition as usize])
            .filter(|info| info.kind == Kind::Interface)
        else {
            return false;
        };
        let mut methods = index.methods[interface.methods.clone()]
            .iter()
            .filter(|method| method.name == target.method_name);
        let (Some(method), None) = (methods.next(), methods.next()) else {
            return false;
        };
        if arm.return_field_offset.is_some() {
            method.returns_single() && method.parameters.is_empty()
        } else {
            method.returns_void()
                && matches!(method.parameters.as_slice(), [only] if only.type_def == Some(caller.owner))
        }
    })
}

fn render_all(
    index: &Index,
    targets: &[&Body],
    lines: &[&[u8]],
    options: &Options,
) -> Result<Vec<Rendered>> {
    let threads = std::thread::available_parallelism()
        .map_or(1, std::num::NonZeroUsize::get)
        .min(8)
        .min(targets.len().max(1));
    let chunk = targets.len().div_ceil(threads).max(1);
    let results: Vec<std::result::Result<Vec<Rendered>, String>> = std::thread::scope(|scope| {
        let workers: Vec<_> = targets
            .chunks(chunk)
            .zip(lines.chunks(chunk))
            .map(|(bodies, lines)| {
                scope.spawn(move || {
                    bodies
                        .iter()
                        .zip(lines)
                        .map(|(body, line)| render_one(index, body, line, options))
                        .collect::<std::result::Result<Vec<_>, String>>()
                })
            })
            .collect();
        workers
            .into_iter()
            .map(|worker| {
                worker
                    .join()
                    .unwrap_or_else(|_| Err("A formatting thread stopped unexpectedly".to_owned()))
            })
            .collect()
    });
    let mut rendered = Vec::with_capacity(targets.len());
    for part in results {
        rendered.extend(part?);
    }
    Ok(rendered)
}

fn render_one(
    index: &Index,
    body: &Body,
    line: &[u8],
    options: &Options,
) -> std::result::Result<Rendered, String> {
    let row: EngineRow = serde_json::from_slice(line)
        .map_err(|error| format!("Unreadable engine row for {:#x}: {error}", body.address))?;
    let offset = index.file_offset(body.address).unwrap_or(body.address);
    if crate::deep::number(&row.file_offset).ok() != Some(offset) {
        return Err(format!(
            "The engine returned rows out of order at {:#x}",
            body.address
        ));
    }
    let (method, _) = primary(index, body);
    let raw = row.code.filter(|code| !code.trim().is_empty());
    let mut rendered = Rendered {
        code: None,
        error: row.error.or_else(|| {
            raw.is_none()
                .then(|| "The engine returned no method body".to_owned())
        }),
        raw: None,
        structured_switch: false,
        anchors: Vec::new(),
        resolved_calls: row.resolved_calls.len(),
        evidence: None,
    };
    if let Some(raw) = raw {
        let context = context(index, method, body.length);
        let switch = row
            .resolved_switch
            .as_ref()
            .filter(|shape| supports_switch(index, shape, &row.resolved_calls, method));
        let remapped_integers: BTreeMap<String, String>;
        let integer_parameters = if index.is_32bit() {
            remapped_integers = row
                .integer_parameters
                .iter()
                .map(|(register, name)| {
                    let mapped = match register.as_bytes() {
                        [b'r', lane @ b'0'..=b'3'] => format!("x{}", *lane as char),
                        _ => register.clone(),
                    };
                    (mapped, name.clone())
                })
                .collect();
            &remapped_integers
        } else {
            &row.integer_parameters
        };
        let output = fathom_readable::render(&Input {
            raw: &raw,
            signature: Some(&method.signature),
            integer_parameters,
            float_parameters: &row.float_parameters,
            fields: &context.fields,
            argument_names: &context.argument_names,
            resolved_calls: &row.resolved_calls,
            resolved_switch: switch,
            anchors: &row.code_anchors,
        });
        let mut code = output.code;
        if let Some(note) = row.control_flow.as_ref().and_then(handler_note) {
            code.push_str(&note);
        }
        rendered.code = Some(code);
        rendered.structured_switch = output.structured_switch;
        rendered.anchors = output.anchors;
        if options.raw {
            rendered.raw = Some(raw);
        }
    } else if let Some(error) = &mut rendered.error
        && let Some(flow) = &row.control_flow
    {
        error.push_str(&called(flow));
    }
    if options.evidence {
        let mut value: serde_json::Value = serde_json::from_slice(line)
            .map_err(|error| format!("Unreadable engine row for {:#x}: {error}", body.address))?;
        rendered.evidence = Some((value["resolvedCalls"].take(), value["controlFlow"].take()));
    }
    Ok(rendered)
}

/// Why a method has no pseudocode, to stand after `// `.
fn commented(error: Option<&str>) -> String {
    error.unwrap_or("no method body").replace('\n', "\n// ")
}

/// Runtime functions every method calls, which say nothing about it.
const PLUMBING: &[&str] = &[
    "il2cpp_codegen_initialize_runtime_metadata",
    "il2cpp_codegen_runtime_class_init",
    "il2cpp_codegen_write_barrier",
    "il2cpp_codegen_raise_",
    "il2cpp_codegen_object_new",
    "il2cpp_codegen_class_is_assignable_from",
    "il2cpp_codegen_null_check",
    "il2cpp_codegen_memory_barrier",
    "il2cpp_codegen_initialize_method_rgctx",
    "__cxa_",
    "__stack_chk_fail",
    "_Unwind_",
];

/// The names of `calls` in order, each once, without the runtime's own.
fn managed_calls(calls: &[EngineCall]) -> Vec<&str> {
    let mut names: Vec<&str> = Vec::new();
    for name in calls.iter().filter_map(|call| call.name.as_deref()) {
        if !PLUMBING.iter().any(|prefix| name.starts_with(prefix)) && !names.contains(&name) {
            names.push(name);
        }
    }
    names
}

/// What a method without pseudocode calls: often enough to tell what it does.
fn called(flow: &EngineFlow) -> String {
    let names = managed_calls(&flow.calls);
    if names.is_empty() {
        return String::new();
    }
    let all = if flow.incomplete {
        ", among others"
    } else {
        ""
    };
    let mut text = format!("\nIn address order it calls{all}:");
    for name in names {
        let _ = write!(text, "\n  {name}");
    }
    text
}

/// The pseudocode follows normal control flow, so a catch or finally handler is not in
/// it. This names what such a handler calls, which is often the whole failure path.
fn handler_note(flow: &EngineFlow) -> Option<String> {
    let names: Vec<&str> = flow
        .unreached_calls
        .iter()
        .filter_map(|call| call.name.as_deref())
        .collect();
    // Each catch or finally handler starts by taking the exception.
    let handlers = names
        .iter()
        .filter(|name| name.starts_with("__cxa_begin_catch"))
        .count();
    let handler = handlers > 0;
    let calls = managed_calls(&flow.unreached_calls);
    if calls.is_empty() {
        // Handlers whose own code calls no managed method (a `catch` that
        // swallows the exception, the entry of a `finally`), when the
        // exception table has landing pads and every call and jump out of
        // the code no path reaches is runtime code.
        let proven =
            handler && flow.landing_pads > 0 && !flow.incomplete && flow.unreached_other_calls == 0;
        if !proven {
            return None;
        }
        return Some(if handlers == 1 {
            "\n\n// Not shown above: an exception handler (catch or finally) that calls no managed \
             method. It may go on into code shown above."
                .to_owned()
        } else {
            format!(
                "\n\n// Not shown above: {handlers} exception handlers (catch or finally) that call \
                 no managed method. Each may go on into code shown above."
            )
        });
    }
    // IL2CPP compiles `finally` as a catch-all that rethrows, so the two look alike here.
    let what = if handler {
        "an exception handler (catch or finally)"
    } else {
        "code that no normal path reaches"
    };
    let mut note = format!("\n\n// Not shown above: {what}. In address order it calls:");
    for name in calls {
        let _ = write!(note, "\n//   {name}");
    }
    Some(note)
}

fn is_windows_reserved_name(stem: &str) -> bool {
    let first = stem.split('.').next().unwrap_or(stem);
    let upper = first.to_ascii_uppercase();
    matches!(
        upper.as_str(),
        "CON"
            | "PRN"
            | "AUX"
            | "NUL"
            | "COM1"
            | "COM2"
            | "COM3"
            | "COM4"
            | "COM5"
            | "COM6"
            | "COM7"
            | "COM8"
            | "COM9"
            | "LPT1"
            | "LPT2"
            | "LPT3"
            | "LPT4"
            | "LPT5"
            | "LPT6"
            | "LPT7"
            | "LPT8"
            | "LPT9"
    )
}

fn sanitize_path_component(raw: &str, max_bytes: usize) -> String {
    let mut name: String = raw
        .chars()
        .map(|character| match character {
            '<' | '>' | '|' | ':' | '"' | '/' | '\\' | '?' | '*' => '_',
            character if character.is_control() => '_',
            character => character,
        })
        .collect();
    while name.len() > max_bytes {
        name.pop();
    }
    let trimmed = name.trim_end_matches(['.', ' ']);
    let mut safe = if trimmed.is_empty() || trimmed == "." || trimmed == ".." {
        "_".to_owned()
    } else {
        trimmed.to_owned()
    };
    if is_windows_reserved_name(&safe) {
        safe.insert(0, '_');
    }
    safe
}

pub(crate) fn dir_name(name: &str) -> String {
    sanitize_path_component(name, MAX_FILE_NAME_BYTES)
}

pub(crate) fn file_name(full_name: &str, taken: &mut HashSet<String>, extension: &str) -> String {
    let name = sanitize_path_component(full_name, MAX_FILE_NAME_BYTES);
    // File systems that fold case must not merge two types into one file.
    let mut candidate = name.clone();
    let mut copy = 2;
    while !taken.insert(candidate.to_lowercase()) {
        candidate = format!("{name}~{copy}");
        copy += 1;
    }
    format!("{candidate}.{extension}")
}

/// Writes the listings and the row file; returns how many types got a listing.
fn write_output(
    directory: &Path,
    index: &Index,
    bodies: &BTreeMap<u64, Body>,
    targets: &[&Body],
    rendered: &[Rendered],
    symbols: &HashMap<u64, String>,
    options: &Options,
) -> Result<usize> {
    let position: HashMap<u64, usize> = targets
        .iter()
        .enumerate()
        .map(|(position, body)| (body.address, position))
        .collect();
    let method_label = |method: &MethodInfo| {
        format!(
            "{}.{}",
            index.types[method.owner as usize].full_name, method.name
        )
    };

    let mut rows = std::io::BufWriter::new(std::fs::File::create(directory.join("methods.jsonl"))?);
    for (body, row) in targets.iter().zip(rendered) {
        let (method, instance) = primary(index, body);
        let owner = &index.types[method.owner as usize];
        let evidence = row.evidence.as_ref();
        serde_json::to_writer(
            &mut rows,
            &OutputRow {
                address: format!("{:#x}", body.address),
                file_offset: format!("{:#x}", index.file_offset(body.address).unwrap_or(0)),
                length: body.length,
                assembly: &index.assemblies[owner.assembly].name,
                type_name: &owner.full_name,
                method: &method.name,
                signature: &method.signature,
                symbol: &symbols[&body.address],
                instance,
                shared_with: body.owners[1..]
                    .iter()
                    .map(|other| method_label(&index.methods[other.method as usize]))
                    .collect(),
                code: row.code.as_deref(),
                raw: row.raw.as_deref(),
                error: row.error.as_deref(),
                structured_switch: row.structured_switch,
                anchors: evidence.map(|_| row.anchors.as_slice()),
                resolved_calls: evidence
                    .map(|(calls, _)| calls)
                    .filter(|calls| !calls.is_null()),
                control_flow: evidence
                    .map(|(_, flow)| flow)
                    .filter(|flow| !flow.is_null()),
            },
        )?;
        rows.write_all(b"\n")?;
    }
    rows.flush()?;

    let mut written = 0;
    let mut taken: HashMap<usize, HashSet<String>> = HashMap::new();
    for info in &index.types {
        if !options.selection.type_selected(index, info) {
            continue;
        }
        let mut text = String::new();
        for method_index in info.methods.clone() {
            let method = &index.methods[method_index];
            if !options.selection.method_selected(info, method) {
                continue;
            }
            for owner in fathom::bodies(method) {
                let address = owner.address;
                let (Some(body), Some(&at)) = (bodies.get(&address), position.get(&address)) else {
                    continue;
                };
                let instance = owner
                    .instance
                    .map_or_else(String::new, |arguments| format!("<{arguments}>"));
                let _ = writeln!(
                    text,
                    "/* {address:#x}  {}{instance}  {} bytes */",
                    method_label(method),
                    body.length
                );
                let first = body.owners[0].method;
                let row = &rendered[at];
                if first as usize != method_index {
                    // Identical code is compiled once; the listing lives with its first owner.
                    let _ = writeln!(
                        text,
                        "// {}\n// shares its native body with {}\n",
                        method.signature,
                        method_label(&index.methods[first as usize])
                    );
                } else if let Some(code) = &row.code {
                    let _ = writeln!(text, "{}\n", code.trim_end());
                } else {
                    let _ = writeln!(
                        text,
                        "// {}\n// not recovered: {}\n",
                        method.signature,
                        commented(row.error.as_deref())
                    );
                }
            }
        }
        if text.is_empty() {
            continue;
        }
        let assembly = &index.assemblies[info.assembly].name;
        let folder = directory.join("code").join(dir_name(assembly));
        let names = taken.entry(info.assembly).or_insert_with(|| {
            let _ = std::fs::create_dir_all(&folder);
            HashSet::new()
        });
        let path = folder.join(file_name(&info.full_name, names, "c"));
        std::fs::write(path, type_header(index, info, assembly) + &text)?;
        written += 1;
    }
    Ok(written)
}

fn type_header(index: &Index, info: &TypeInfo, assembly: &str) -> String {
    let mut text = format!(
        "// {} {}  ({assembly})\n",
        info.kind.label(),
        info.full_name
    );
    if let Some(parent) = info
        .parent
        .and_then(|parent| index.types.get(parent as usize))
    {
        let _ = writeln!(text, "// base {}", parent.full_name);
    }
    let fields: Vec<_> = info
        .fields
        .iter()
        .filter(|field| !(info.kind == Kind::Enum && field.is_const))
        .collect();
    if !fields.is_empty() {
        text.push_str("//\n");
    }
    for field in fields {
        let place = match (field.is_const, field.is_static, field.offset) {
            (true, ..) => "const ".to_owned(),
            (_, true, _) => "static".to_owned(),
            (_, _, Some(offset)) => format!("{offset:#06x}"),
            _ => "      ".to_owned(),
        };
        let _ = writeln!(text, "//   {place}  {} {}", field.type_name, field.name);
    }
    for (label, value) in &info.enum_values {
        let _ = writeln!(text, "//   {label} = {value}");
    }
    text.push('\n');
    text
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::il2cpp_index::fixtures::{RETURNS_SINGLE, field, method, parameter, type_info};
    use fathom_readable::SwitchCase;

    fn names(context: &Context) -> Vec<(&str, &str)> {
        context
            .argument_names
            .iter()
            .map(|(register, name)| (register.as_str(), name.as_str()))
            .collect()
    }

    #[test]
    fn arguments_take_integer_and_float_lanes_in_declaration_order() {
        let mut state = type_info("Game.State", Kind::Enum, 0..0);
        state.enum_values = vec![
            ("Idle".into(), 0),
            ("Busy".into(), 1),
            ("Working".into(), 1),
        ];
        let mut wide = type_info("Game.Mask", Kind::Enum, 0..0);
        wide.enum_width = 8;
        let owner = type_info("Game.Bee", Kind::Class, 0..2);
        let instance = method(
            0,
            "Move",
            false,
            vec![
                parameter("speed", Shape::Single, None),
                parameter("count", Shape::Integer(4), None),
                parameter("target", Shape::Pointer, None),
                parameter("precise", Shape::Double, None),
                parameter("state", Shape::Enum(1), Some(1)),
                parameter("mask", Shape::Enum(2), Some(2)),
                parameter("position", Shape::Other, None),
                parameter("after", Shape::Integer(4), None),
            ],
        );
        let fixed = method(
            0,
            "Create",
            true,
            vec![
                parameter("id", Shape::Integer(8), None),
                parameter("id", Shape::Integer(4), None),
            ],
        );
        let index = Index::for_tests(vec![owner, state, wide], vec![instance, fixed]);

        // `this` holds x0, and the struct ends the walk before `after`.
        assert_eq!(
            names(&context(&index, &index.methods[0], 64)),
            [
                ("d1", "precise"),
                ("s0", "speed"),
                ("w1", "count"),
                ("w3", "state"),
                ("x2", "target"),
                ("x4", "mask"),
            ]
        );
        // A static method starts at x0, and a repeated name ends the walk.
        assert_eq!(
            names(&context(&index, &index.methods[1], 64)),
            [("x0", "id")]
        );
        // Without a known extent the engine cannot bind registers to the method.
        assert!(names(&context(&index, &index.methods[0], 0)).is_empty());
    }

    #[test]
    fn fields_carry_widths_backing_names_and_unambiguous_enum_labels() {
        let mut state = type_info("Game.State", Kind::Enum, 0..0);
        state.enum_values = vec![
            ("Idle".into(), 0),
            ("Busy".into(), 1),
            ("Working".into(), 1),
        ];
        state.enum_width = 1;
        let mut owner = type_info("Game.Bee", Kind::Class, 0..1);
        owner.fields = vec![
            field("<Phase>k__BackingField", "State", 0x10, Shape::Enum(1)),
            field("_speed", "float", 0x14, Shape::Single),
            field("_home", "Hive", 0x18, Shape::Pointer),
            field("_position", "Vector3", 0x20, Shape::Other),
        ];
        let value = type_info("Game.Point", Kind::Struct, 1..2);
        let index = Index::for_tests(
            vec![owner, state, value],
            vec![
                method(0, "Tick", false, Vec::new()),
                method(2, "Length", false, Vec::new()),
            ],
        );

        let context = context(&index, &index.methods[0], 32);
        let phase = &context.fields[&0x10];
        assert_eq!(
            (phase.name.as_str(), phase.ty.as_str(), phase.byte_width),
            ("Phase", "State", 1)
        );
        assert_eq!(phase.enum_values, BTreeMap::from([(0, "Idle".to_owned())]));
        assert_eq!(context.fields[&0x14].byte_width, 4);
        assert_eq!(context.fields[&0x18].byte_width, 8);
        // A struct field has no single scalar at its offset.
        assert!(!context.fields.contains_key(&0x20));
        // A struct's `this` is a pointer into storage the caller owns.
        assert!(
            super::context(&index, &index.methods[1], 32)
                .fields
                .is_empty()
        );
    }

    #[test]
    fn compact_switch_needs_the_declared_interface_shape() {
        let caller = type_info("Game.Bee", Kind::Class, 0..1);
        let world = type_info("Game.IWorld", Kind::Interface, 1..4);
        let mut duration = method(1, "get_Duration", false, Vec::new());
        duration.return_kind = RETURNS_SINGLE;
        let deliver = method(
            1,
            "Deliver",
            false,
            vec![parameter("bee", Shape::Pointer, Some(0))],
        );
        let wrong = method(
            1,
            "Reject",
            false,
            vec![parameter("other", Shape::Pointer, Some(1))],
        );
        let index = Index::for_tests(
            vec![caller, world],
            vec![
                method(0, "Advance", false, Vec::new()),
                duration,
                deliver,
                wrong,
            ],
        );
        let call = |address: &str, name: &str| -> ResolvedCall {
            serde_json::from_value(serde_json::json!({
                "blockAddress": address, "address": address,
                "interfaceName": "Game.IWorld", "methodName": name, "slot": 0,
            }))
            .unwrap()
        };
        let shape = |second: &str| ResolvedSwitch {
            field_offset: 0x10,
            null_handler: "0x2000".into(),
            cases: vec![
                SwitchCase {
                    value: 0,
                    assigned_value: 1,
                    call_address: "0x1010".into(),
                    return_field_offset: Some(0x14),
                },
                SwitchCase {
                    value: 2,
                    assigned_value: 3,
                    call_address: second.into(),
                    return_field_offset: None,
                },
            ],
        };
        let calls = [
            call("0x1010", "get_Duration"),
            call("0x1020", "Deliver"),
            call("0x1030", "Reject"),
        ];
        let caller = &index.methods[0];
        assert!(supports_switch(&index, &shape("0x1020"), &calls, caller));
        // The callback must take the caller's own type.
        assert!(!supports_switch(&index, &shape("0x1030"), &calls, caller));
        // An arm without a proven call site cannot be written as a call.
        assert!(!supports_switch(&index, &shape("0x1040"), &calls, caller));
    }

    #[test]
    fn a_method_without_pseudocode_names_what_it_calls() {
        let flow = |json: &str| serde_json::from_str::<EngineFlow>(json).unwrap();
        let calls = r#"[{"name": "Bee__Tick"}, {}, {"name": "__stack_chk_fail"},
                        {"name": "Hive__Add"}, {"name": "Bee__Tick"}]"#;
        let text = called(&flow(&format!(r#"{{"calls": {calls}}}"#)));
        assert_eq!(
            commented(Some(&format!("too long{text}"))),
            "too long\n// In address order it calls:\n//   Bee__Tick\n//   Hive__Add"
        );
        let text = called(&flow(&format!(
            r#"{{"incomplete": true, "calls": {calls}}}"#
        )));
        assert!(text.contains("it calls, among others:"), "{text}");
        assert_eq!(called(&flow("{}")), "");
    }

    #[test]
    fn handler_note_names_what_a_catch_block_calls() {
        let flow = |names: &[&str]| -> EngineFlow {
            serde_json::from_value(serde_json::json!({
                "unreachedCalls": names.iter().map(|name| serde_json::json!({"name": name})).collect::<Vec<_>>()
            }))
            .unwrap()
        };
        let note = handler_note(&flow(&[
            "__cxa_begin_catch@plt",
            "il2cpp_codegen_initialize_runtime_metadata_inline",
            "UnityEngine_Debug__LogError",
            "Game_Events_LevelFailedEvent__LevelFailedEvent",
            "UnityEngine_Debug__LogError",
            "__cxa_end_catch@plt",
        ]))
        .unwrap();
        assert_eq!(
            note,
            "\n\n// Not shown above: an exception handler (catch or finally). In address order it calls:\n//   UnityEngine_Debug__LogError\n//   Game_Events_LevelFailedEvent__LevelFailedEvent"
        );
        // Runtime plumbing alone is not worth a line, unless the exception
        // table proves handlers are there.
        assert!(handler_note(&flow(&["il2cpp_codegen_raise_null_reference_exception"])).is_none());
        assert!(handler_note(&flow(&["__cxa_begin_catch@plt", "__cxa_end_catch@plt"])).is_none());
        let with = |catches: usize, pads: usize, other: usize, incomplete: bool| -> EngineFlow {
            let mut calls = Vec::new();
            for _ in 0..catches {
                calls.push(serde_json::json!({"name": "__cxa_begin_catch@plt"}));
                calls.push(serde_json::json!({"name": "__cxa_end_catch@plt"}));
            }
            serde_json::from_value(serde_json::json!({
                "incomplete": incomplete,
                "unreachedCalls": calls,
                "unreachedOtherCalls": other,
                "landingPads": pads,
            }))
            .unwrap()
        };
        assert_eq!(
            handler_note(&with(1, 2, 0, false)).unwrap(),
            "\n\n// Not shown above: an exception handler (catch or finally) that calls no managed method. It may go on into code shown above."
        );
        assert!(
            handler_note(&with(3, 22, 0, false))
                .unwrap()
                .starts_with("\n\n// Not shown above: 3 exception handlers (catch or finally) that call no managed method.")
        );
        // Not proven: no landing pad in the exception table, a call or
        // jump that may reach managed code, or a flow left incomplete.
        assert!(handler_note(&with(1, 0, 0, false)).is_none());
        assert!(handler_note(&with(1, 2, 1, false)).is_none());
        assert!(handler_note(&with(1, 2, 0, true)).is_none());
        assert!(
            handler_note(&flow(&["System_IDisposable__Dispose"]))
                .unwrap()
                .contains("no normal path reaches")
        );
        assert!(handler_note(&flow(&[])).is_none());
    }

    #[test]
    fn listing_names_stay_distinct_on_case_folding_file_systems() {
        let mut taken = HashSet::new();
        assert_eq!(file_name("Game.Bee", &mut taken, "c"), "Game.Bee.c");
        assert_eq!(file_name("Game.bee", &mut taken, "cs"), "Game.bee~2.cs");
        assert_eq!(
            file_name("Bootstrap.<Run>d__4", &mut taken, "c"),
            "Bootstrap._Run_d__4.c"
        );
        assert_eq!(file_name("CON", &mut taken, "cs"), "_CON.cs");
        assert_eq!(file_name("nul.Inner", &mut taken, "cs"), "_nul.Inner.cs");
        assert_eq!(file_name("COM1", &mut taken, "c"), "_COM1.c");
        assert_eq!(file_name("Trailing. ", &mut taken, "cs"), "Trailing.cs");
        assert_eq!(dir_name("Assembly:Bad/Name."), "Assembly_Bad_Name");
        assert_eq!(dir_name("AUX"), "_AUX");
    }
}
