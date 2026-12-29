//! `decompile`: the selected types as C#, each method's body lifted
//! from its ARM64 code where the lifter models everything it does, and its
//! native pseudocode, in a comment, where not.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::io::Write;
use std::path::Path;
use std::time::Instant;

use fathom_il2cpp::csharp::{self, Files, Lift};
use serde::Serialize;

use crate::fathom::{self, Options};
use crate::fathom_decompile::{self, PseudocodeRequest};
use crate::il2cpp_index::MethodInfo;
use crate::inspect::Result;

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct MethodRow<'a> {
    assembly: &'a str,
    #[serde(rename = "type")]
    type_name: &'a str,
    method: &'a str,
    signature: &'a str,
    token: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    address: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    file_offset: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    length: Option<u64>,
    /// The C# file, relative to the output folder.
    #[serde(skip_serializing_if = "Option::is_none")]
    file: Option<&'a str>,
    /// The first line of the member that holds the method, from 1: its
    /// first attribute or, without one, its declaration.
    #[serde(skip_serializing_if = "Option::is_none")]
    line: Option<usize>,
    /// The last line of the member that holds the method, from 1 (inclusive).
    #[serde(skip_serializing_if = "Option::is_none")]
    end_line: Option<usize>,
    /// For a method written inside another's member (a lambda, a local
    /// function, a state machine's method), that method's token.
    #[serde(skip_serializing_if = "Option::is_none")]
    inside: Option<String>,
    /// `lifted` or `not_lifted`.
    csharp: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    reason: Option<&'a str>,
    /// For a method not lifted: whether its native pseudocode is shown.
    #[serde(skip_serializing_if = "Option::is_none")]
    pseudocode: Option<bool>,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct Summary<'a> {
    tool: &'static str,
    version: &'static str,
    language: &'static str,
    library: &'a str,
    metadata: &'a str,
    metadata_version: u32,
    assemblies: Vec<&'a str>,
    all_assemblies: Vec<&'a str>,
    types: usize,
    methods: usize,
    /// The code is encrypted (an App Store copy): declarations only.
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    encrypted: bool,
    lifted: usize,
    not_lifted: usize,
    /// Methods not lifted whose native pseudocode is shown.
    pseudocode: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    lift_error: Option<&'a str>,
    /// Why methods did not lift (the reason's first 60 characters), most
    /// common first.
    reasons: Vec<(String, usize)>,
    seconds: Seconds,
}

#[derive(Serialize)]
struct Seconds {
    index: f64,
    lift: f64,
    csharp: f64,
    pseudocode: f64,
    write: f64,
    total: f64,
}

/// One method of the output, with where it is.
struct Row<'a> {
    module: usize,
    method: &'a csharp::Method,
    info: &'a MethodInfo,
    selected: bool,
}

pub(crate) fn run(options: &Options, out: &mut dyn Write) -> Result<()> {
    let started = Instant::now();
    let selection = &options.selection;
    let to_stdout = options.output.is_none() && selection.narrowed();
    let note = |text: &str| {
        if !options.quiet {
            eprintln!("{text}");
        }
    };

    let (game, index) = fathom::load_index(options)?;
    // The types to write: the selected ones, with a selected method when
    // methods are named. Each goes with its outermost declaring type.
    let wanted: Vec<bool> = index
        .types
        .iter()
        .map(|info| {
            selection.type_selected(&index, info)
                && (selection.methods.is_empty()
                    || index.methods[info.methods.clone()]
                        .iter()
                        .any(|method| selection.method_selected(info, method)))
        })
        .collect();
    let assemblies: BTreeSet<&str> = index
        .types
        .iter()
        .zip(&wanted)
        .filter(|(_, wanted)| **wanted)
        .map(|(info, _)| index.assemblies[info.assembly].name.as_str())
        .collect();
    if assemblies.is_empty() {
        return Err(
            "Nothing selected: no type or method matches. Try `info` to see the assemblies, or --all"
                .into(),
        );
    }
    let index_seconds = started.elapsed().as_secs_f64();
    note(&format!(
        "indexed {} types and {} methods in {:.2} s; selected types: {} in {} assemblies",
        index.types.len(),
        index.methods.len(),
        index_seconds,
        wanted.iter().filter(|wanted| **wanted).count(),
        assemblies.len()
    ));

    if index.encrypted {
        note(&format!(
            "{}: writing types, fields and method signatures without bodies",
            fathom_il2cpp::ENCRYPTED
        ));
    }

    let output = match (&options.output, to_stdout) {
        (_, true) => None,
        (Some(path), _) => Some(path.clone()),
        (None, _) => Some(fathom_decompile::default_output(&options.inputs)),
    };
    if let Some(directory) = &output {
        fathom_decompile::prepare_output(directory, "cs")?;
    }

    let lift_started = Instant::now();
    // The build keeps the metadata it reads; the game goes to the engine.
    let metadata = game.metadata.bytes.clone();
    let accept = |t: u32| wanted.get(t as usize).copied().unwrap_or(false);
    let lift = if selection.narrowed() {
        Lift::Types(&accept)
    } else {
        Lift::TypesClosed(&accept)
    };
    let build = csharp::build(&game.library.bytes, &metadata, lift).map_err(|error| {
        format!("No C# for this build: {error}. decompile --pseudocode writes pseudocode")
    })?;
    let lift_seconds = lift_started.elapsed().as_secs_f64();
    if let Some(error) = &build.lift_error
        && !index.encrypted
    {
        note(&format!("nothing lifted: {error}"));
    }
    note(&format!(
        "lifted {} of {} methods in {:.1} s",
        build.outcomes.values().filter(|o| o.is_none()).count(),
        build.outcomes.len(),
        lift_seconds
    ));

    let library_origin = game.library.origin.clone();
    let metadata_origin = game.metadata.origin.clone();
    let mut game = Some(game);
    let images = |name: &str| assemblies.contains(name);
    let written = build.csharp(
        &csharp::Write {
            images: &images,
            stubs: false,
            readable: Some(Files::Types),
        },
        &mut |requests| {
            let game = game
                .take()
                .ok_or("the pseudocode engine ran once already")?;
            let requests: Vec<PseudocodeRequest> = requests
                .iter()
                .map(|request| PseudocodeRequest {
                    address: request.address,
                    length: request.length,
                    assembly: request.assembly.clone(),
                    token: request.token,
                })
                .collect();
            fathom_decompile::set_pseudocode_limits();
            fathom_decompile::pseudocode_in(game, &index, &requests).map_err(|e| e.to_string())
        },
    );
    let csharp_seconds: f64 = written
        .modules
        .iter()
        .filter_map(|module| module.readable_stats.as_ref())
        .map(|(_, took)| took.as_secs_f64())
        .sum();
    let pseudocode_seconds = written.pseudocode_elapsed.as_secs_f64();

    let write_started = Instant::now();
    // Each method's row: by (assembly, token), as the index names it.
    let mut by_token: HashMap<(&str, u32), &MethodInfo> = HashMap::new();
    for method in &index.methods {
        let assembly = &index.assemblies[index.types[method.owner as usize].assembly].name;
        by_token.insert((assembly.as_str(), method.token), method);
    }
    let mut rows: Vec<Row> = Vec::new();
    for (number, module) in written.modules.iter().enumerate() {
        for method in &module.methods {
            let Some(&info) = by_token.get(&(module.name.as_str(), method.token)) else {
                continue;
            };
            let owner = &index.types[info.owner as usize];
            let selected = selection.methods.is_empty()
                || (selection.type_selected(&index, owner)
                    && selection.method_selected(owner, info));
            rows.push(Row {
                module: number,
                method,
                info,
                selected,
            });
        }
    }
    rows.retain(|row| row.selected);

    let mut paths: Vec<Vec<String>> = Vec::new();
    for module in &written.modules {
        let mut taken = HashSet::new();
        paths.push(
            module
                .files
                .iter()
                .map(|file| {
                    let full = if file.namespace.is_empty() {
                        file.name.clone()
                    } else {
                        format!("{}.{}", file.namespace, file.name)
                    };
                    format!(
                        "cs/{}/{}",
                        fathom_decompile::dir_name(&module.name),
                        fathom_decompile::file_name(&full, &mut taken, "cs")
                    )
                })
                .collect(),
        );
    }
    // The first line of the member each method is written in.
    let mut member_line: HashMap<(usize, u32), (usize, usize)> = HashMap::new();
    // The method whose member each method written inside one is in.
    let mut inside: HashMap<(usize, u32), u32> = HashMap::new();
    for (number, module) in written.modules.iter().enumerate() {
        for (file, text) in module.files.iter().enumerate() {
            for (k, member) in text.members.iter().enumerate() {
                for &method in &member.methods {
                    member_line.entry((number, method)).or_insert((file, k));
                }
                if let Some(&host) = member.methods.first() {
                    for &method in &member.inside {
                        inside.entry((number, method)).or_insert(host);
                    }
                }
            }
        }
    }
    let token_of: HashMap<(usize, u32), u32> = written
        .modules
        .iter()
        .enumerate()
        .flat_map(|(number, module)| {
            module
                .methods
                .iter()
                .map(move |method| ((number, method.index), method.token))
        })
        .collect();

    let lifted = rows
        .iter()
        .filter(|row| row.method.not_lifted.is_none())
        .count();
    let shown = rows
        .iter()
        .filter(|row| row.method.not_lifted.is_some() && row.method.pseudocode)
        .count();
    let mut files_written = 0;
    if let Some(directory) = &output {
        if options.dlls {
            let dll_dir = directory.join("dll");
            std::fs::create_dir_all(&dll_dir)?;
            for assembly in &build.assemblies {
                let file = fathom_decompile::dir_name(&assembly.name);
                std::fs::write(dll_dir.join(file), &assembly.bytes)?;
            }
        }
        for (number, module) in written.modules.iter().enumerate() {
            if module.files.is_empty() {
                continue;
            }
            std::fs::create_dir_all(
                directory
                    .join("cs")
                    .join(fathom_decompile::dir_name(&module.name)),
            )?;
            for (file, path) in module.files.iter().zip(&paths[number]) {
                std::fs::write(directory.join(path), &file.text)?;
                files_written += 1;
            }
        }
        let mut sink =
            std::io::BufWriter::new(std::fs::File::create(directory.join("methods.jsonl"))?);
        for row in &rows {
            let module = &written.modules[row.module];
            let owner = &index.types[row.info.owner as usize];
            let address = row.info.address;
            let at = member_line.get(&(row.module, row.method.index));
            serde_json::to_writer(
                &mut sink,
                &MethodRow {
                    assembly: &module.name,
                    type_name: &owner.full_name,
                    method: &row.info.name,
                    signature: &row.info.signature,
                    token: format!("{:#x}", row.info.token),
                    address: address.map(|address| format!("{address:#x}")),
                    file_offset: address
                        .and_then(|address| index.file_offset(address))
                        .map(|offset| format!("{offset:#x}")),
                    length: address.map(|address| index.length(address)),
                    file: row.method.file.map(|file| paths[row.module][file].as_str()),
                    line: at.map(|&(file, k)| module.files[file].members[k].lines.start + 1),
                    end_line: at.map(|&(file, k)| module.files[file].members[k].lines.end),
                    inside: match at {
                        Some(_) => None,
                        None => inside
                            .get(&(row.module, row.method.index))
                            .and_then(|host| token_of.get(&(row.module, *host)))
                            .map(|token| format!("{token:#x}")),
                    },
                    csharp: if row.method.not_lifted.is_none() {
                        "lifted"
                    } else {
                        "not_lifted"
                    },
                    reason: row.method.not_lifted.as_deref(),
                    pseudocode: row
                        .method
                        .not_lifted
                        .as_ref()
                        .map(|_| row.method.pseudocode),
                },
            )?;
            sink.write_all(b"\n")?;
        }
        sink.flush()?;
    } else if selection.methods.is_empty() {
        // Types named: their files.
        for (number, module) in written.modules.iter().enumerate() {
            for (file, path) in module.files.iter().zip(&paths[number]) {
                writeln!(out, "// {path}\n{}", file.text)?;
            }
        }
    } else {
        // Methods named: the members they are written in.
        let mut printed: HashSet<(usize, usize, usize)> = HashSet::new();
        for row in &rows {
            let module = &written.modules[row.module];
            let owner = &index.types[row.info.owner as usize];
            let label = format!("{}.{}", owner.full_name, row.info.name);
            match member_line.get(&(row.module, row.method.index)) {
                Some(&(file, k)) => {
                    if !printed.insert((row.module, file, k)) {
                        continue;
                    }
                    let text = &module.files[file];
                    let lines: Vec<&str> = text.text.lines().collect();
                    let member = &text.members[k];
                    let chosen = &lines
                        [member.lines.start.min(lines.len())..member.lines.end.min(lines.len())];
                    let indent = chosen
                        .iter()
                        .filter(|line| !line.trim().is_empty())
                        .map(|line| line.len() - line.trim_start().len())
                        .min()
                        .unwrap_or(0);
                    writeln!(out, "// {label}  ({})", paths[row.module][file])?;
                    let first = chosen
                        .iter()
                        .position(|line| !line.trim().is_empty())
                        .unwrap_or(chosen.len());
                    let last = chosen
                        .iter()
                        .rposition(|line| !line.trim().is_empty())
                        .map_or(first, |at| at + 1);
                    for line in &chosen[first..last.max(first)] {
                        writeln!(out, "{}", line.get(indent..).unwrap_or("").trim_end())?;
                    }
                    writeln!(out)?;
                }
                None => {
                    let place = row
                        .method
                        .file
                        .map_or("", |file| paths[row.module][file].as_str());
                    writeln!(
                        out,
                        "// {label}  ({place})\n// {}\n// written inside another member (a lambda, local function or state machine)\n",
                        row.info.signature
                    )?;
                }
            }
        }
    }

    let seconds = Seconds {
        index: index_seconds,
        lift: lift_seconds,
        csharp: csharp_seconds,
        pseudocode: pseudocode_seconds,
        write: write_started.elapsed().as_secs_f64(),
        total: started.elapsed().as_secs_f64(),
    };
    note(&format!(
        "C#: {} of {} methods lifted, {} not lifted ({} with pseudocode) in {:.1} s (index {:.2}, lift {:.1}, C# {:.1}, pseudocode {:.1}){}",
        lifted,
        rows.len(),
        rows.len() - lifted,
        shown,
        seconds.total,
        seconds.index,
        seconds.lift,
        seconds.csharp,
        seconds.pseudocode,
        output
            .as_ref()
            .map_or_else(String::new, |directory| format!(
                " -> {}",
                directory.display()
            ))
    ));
    if let Some(directory) = &output {
        let mut reasons: BTreeMap<String, usize> = BTreeMap::new();
        for row in &rows {
            if let Some(reason) = &row.method.not_lifted {
                *reasons
                    .entry(reason.chars().take(60).collect())
                    .or_default() += 1;
            }
        }
        let mut reasons: Vec<(String, usize)> = reasons.into_iter().collect();
        reasons.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
        let summary = Summary {
            tool: "fathom",
            version: env!("CARGO_PKG_VERSION"),
            language: "csharp",
            encrypted: index.encrypted,
            library: &library_origin,
            metadata: &metadata_origin,
            metadata_version: index.metadata_version,
            assemblies: written
                .modules
                .iter()
                .filter(|module| !module.files.is_empty())
                .map(|module| module.name.as_str())
                .collect(),
            all_assemblies: index
                .assemblies
                .iter()
                .map(|assembly| assembly.name.as_str())
                .collect(),
            types: files_written,
            methods: rows.len(),
            lifted,
            not_lifted: rows.len() - lifted,
            pseudocode: shown,
            lift_error: build.lift_error.as_deref(),
            reasons,
            seconds,
        };
        write_summary(directory, &summary)?;
    }
    Ok(())
}

fn write_summary(directory: &Path, summary: &Summary) -> Result<()> {
    let mut text = serde_json::to_string_pretty(summary)?;
    text.push('\n');
    std::fs::write(directory.join("summary.json"), text)?;
    Ok(())
}
