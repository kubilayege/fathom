//! The game-level commands: describe an IL2CPP build, list what it holds, decompile it.

use std::collections::{BTreeMap, HashMap};
use std::ffi::OsString;
use std::io::Write;
use std::path::PathBuf;

use serde::Serialize;

use crate::fathom_input;
use crate::il2cpp_index::{Index, Kind, MethodInfo, TypeInfo};
use crate::inspect::Result;

/// Assemblies of the runtime and the engine, never the studio's own code.
const LIBRARY_ASSEMBLIES: &[&str] = &[
    "mscorlib",
    "netstandard",
    "System",
    "System.*",
    "Mono.*",
    "Microsoft.*",
    "UnityEngine",
    "UnityEngine.*",
    "UnityEditor",
    "UnityEditor.*",
    "Unity.*",
    "Newtonsoft.Json",
    "Newtonsoft.Json.*",
    "nunit.*",
    "__Generated",
];

/// Namespace roots of libraries and SDKs a build bundles as source.
const LIBRARY_NAMESPACES: &[&str] = &[
    "System",
    "Microsoft",
    "Mono",
    "Unity",
    "UnityEngine",
    "UnityEditor",
    "TMPro",
    "DG",
    "Spine",
    "Cinemachine",
    "Coffee",
    "I2",
    "Sirenix",
    "Google",
    "GoogleMobileAds",
    "GooglePlayGames",
    "Firebase",
    "Facebook",
    "AppLovin",
    "MaxSdk",
    "AppsFlyer",
    "AppsFlyerSDK",
    "com",
    "Adjust",
    "AdjustSdk",
    "GameAnalytics",
    "Helpshift",
    "Newtonsoft",
    "MessagePack",
    "Sentry",
    "Acornima",
    "Jint",
    "Esprima",
    "Cysharp",
    "UniRx",
    "UniTask",
    "R3",
    "VContainer",
    "Zenject",
    "ObservableCollections",
    "Polly",
    "Serilog",
    "Grpc",
    "ProtoBuf",
    "Nakama",
    "Hiro",
    "PlayFab",
    "Photon",
    "ExitGames",
    "Lofelt",
    "MoreMountains",
    "Febucci",
    "Doozy",
    "Animancer",
    "Rewired",
    "IngameDebugConsole",
    "SRDebugger",
    "OneSignal",
    "Singular",
    "Tenjin",
    "IronSource",
    "Bytedance",
    "ByteDance",
    "Pangle",
    "Mintegral",
    "Vungle",
    "Liftoff",
    "Chartboost",
    "InMobi",
    "Moloco",
    "Fyber",
    "Amazon",
    "Yandex",
    "Kochava",
    "Braze",
    "Appodeal",
    "LevelPlay",
    "Metica",
    "NativeGallery",
    "Voxel",
    "VoxelPlay",
    "Lean",
    "CW",
    "Obi",
    "Shapes",
    "AmplifyShaderEditor",
    "Kino",
    "EasyMobile",
    "SA",
    "StansAssets",
    "LionStudios",
    "Homa",
    "Voodoo",
    "Kwalee",
    "Supersonic",
    "JetBrains",
    "NUnit",
    "Mirror",
    "Fusion",
    "Pathfinding",
    "BehaviorDesigner",
    "HutongGames",
    "NodeCanvas",
    "ParadoxNotion",
    "Ludiq",
    "Bolt",
    "ICSharpCode",
    "SharpZipLib",
    "ZXing",
    "LitJson",
    "SimpleJSON",
    "MiniJSON",
    "HSMiniJSON",
    "EnhancedUI",
    "LeTai",
];

#[derive(Default)]
pub(crate) struct Selection {
    pub(crate) assemblies: Vec<String>,
    pub(crate) types: Vec<String>,
    pub(crate) methods: Vec<String>,
    pub(crate) all: bool,
}

impl Selection {
    pub(crate) fn narrowed(&self) -> bool {
        !self.types.is_empty() || !self.methods.is_empty()
    }

    fn assembly(&self, name: &str) -> bool {
        if !self.assemblies.is_empty() {
            return self.assemblies.iter().any(|pattern| glob(pattern, name));
        }
        // An SDK ships as an assembly named after its namespace root.
        let root = name.split('.').next().unwrap_or(name);
        self.all
            || !(LIBRARY_ASSEMBLIES.iter().any(|pattern| glob(pattern, name))
                || LIBRARY_NAMESPACES.contains(&root))
    }

    pub(crate) fn type_selected(&self, index: &Index, info: &TypeInfo) -> bool {
        if !self.assembly(&index.assemblies[info.assembly].name) {
            return false;
        }
        // Naming assemblies or types is a request for exactly those.
        if !self.all && self.assemblies.is_empty() && self.types.is_empty() {
            let root = info.namespace.split('.').next().unwrap_or("");
            if LIBRARY_NAMESPACES.contains(&root) {
                return false;
            }
        }
        self.types.is_empty()
            || self
                .types
                .iter()
                .any(|pattern| glob(pattern, &info.full_name))
    }

    pub(crate) fn method_selected(&self, info: &TypeInfo, method: &MethodInfo) -> bool {
        self.methods.is_empty()
            || self.methods.iter().any(|pattern| {
                glob(pattern, &method.name)
                    || glob(pattern, &format!("{}.{}", info.full_name, method.name))
                    // `Type.Method`, without the namespace.
                    || info
                        .full_name
                        .strip_prefix(info.namespace.as_str())
                        .and_then(|name| name.strip_prefix('.'))
                        .is_some_and(|name| glob(pattern, &format!("{name}.{}", method.name)))
            })
    }
}

/// `*` matches any run of characters; everything else matches itself.
pub(crate) fn glob(pattern: &str, text: &str) -> bool {
    let mut parts = pattern.split('*');
    let Some(first) = parts.next() else {
        return text.is_empty();
    };
    let Some(mut rest) = text.strip_prefix(first) else {
        return false;
    };
    let mut parts: Vec<&str> = parts.collect();
    let Some(last) = parts.pop() else {
        return rest.is_empty();
    };
    for part in parts {
        match rest.find(part) {
            Some(position) => rest = &rest[position + part.len()..],
            None => return false,
        }
    }
    rest.ends_with(last)
}

pub(crate) struct Options {
    pub(crate) inputs: Vec<PathBuf>,
    pub(crate) selection: Selection,
    pub(crate) output: Option<PathBuf>,
    pub(crate) json: bool,
    pub(crate) raw: bool,
    pub(crate) evidence: bool,
    pub(crate) quiet: bool,
    /// decompile: pseudocode listings instead of C#.
    pub(crate) pseudocode: bool,
    /// decompile: also write rebuilt .NET assemblies under DIR/dll.
    pub(crate) dlls: bool,
    /// diff: only what changed, one line each.
    pub(crate) stat: bool,
}

pub(crate) const OPTIONS_HELP: &str = "Options:
  -o, --output DIR      Where decompile writes (default: <input name>.fathom)
  -a, --assembly NAME   Only these assemblies; repeatable, * matches any text
  -t, --type NAME       Only these types by full name; repeatable, * matches any text
  -m, --method NAME     Only these methods, as Method or Type.Method; repeatable, * allowed
      --all             Include engine, runtime and bundled library code
      --json            methods, types, info, diff: JSON Lines instead of text
      --stat            diff: only what changed, one line each (A added, D removed, M changed)
      --dlls            decompile: also write rebuilt .NET assemblies under DIR/dll
      --pseudocode      decompile: pseudocode listings under DIR/code instead of C#
      --raw             decompile --pseudocode: also keep the unformatted pseudocode
      --evidence        decompile --pseudocode: also keep line anchors, control flow and proven calls
  -q, --quiet           No progress on stderr";

pub(crate) fn parse_options(args: impl Iterator<Item = OsString>) -> Result<Options> {
    let mut options = Options {
        inputs: Vec::new(),
        selection: Selection::default(),
        output: None,
        json: false,
        raw: false,
        evidence: false,
        quiet: false,
        pseudocode: false,
        dlls: false,
        stat: false,
    };
    let mut csharp = false;
    let mut args = args;
    while let Some(arg) = args.next() {
        let Some(text) = arg.to_str() else {
            options.inputs.push(PathBuf::from(arg));
            continue;
        };
        let mut value = |name: &str| -> Result<String> {
            args.next()
                .and_then(|value| value.into_string().ok())
                .ok_or_else(|| format!("{name} needs a value").into())
        };
        match text {
            "-o" | "--output" => options.output = Some(PathBuf::from(value(text)?)),
            "-a" | "--assembly" => {
                let name = value(text)?;
                options
                    .selection
                    .assemblies
                    .push(name.strip_suffix(".dll").unwrap_or(&name).to_owned());
            }
            "-t" | "--type" => options.selection.types.push(value(text)?),
            "-m" | "--method" => options.selection.methods.push(value(text)?),
            "--all" => options.selection.all = true,
            "--json" => options.json = true,
            "--pseudocode" => options.pseudocode = true,
            "--raw" => options.raw = true,
            "--evidence" => options.evidence = true,
            // The default now; scripts written before still say it.
            "--csharp" => csharp = true,
            "--dlls" => options.dlls = true,
            "--stat" => options.stat = true,
            "-q" | "--quiet" => options.quiet = true,
            _ if text.starts_with('-') && text.len() > 1 => {
                return Err(format!("Unknown option {text}").into());
            }
            _ => options.inputs.push(PathBuf::from(text)),
        }
    }
    if options.pseudocode && (csharp || options.dlls) {
        return Err("--pseudocode does not go with --csharp or --dlls".into());
    }
    if (options.raw || options.evidence) && !options.pseudocode {
        return Err("--raw and --evidence need --pseudocode".into());
    }
    Ok(options)
}

pub(crate) fn load_index(options: &Options) -> Result<(fathom_input::Game, Index)> {
    let game = fathom_input::load(&options.inputs)?;
    let index = Index::build(&game.library.bytes, &game.metadata.bytes)?;
    Ok((game, index))
}

/// A managed method compiled into a native body.
pub(crate) struct Owner<'a> {
    pub(crate) address: u64,
    /// Type arguments, for an instantiation of generic code.
    pub(crate) instance: Option<&'a str>,
    /// The struct type it returns by value, if any.
    pub(crate) returns: Option<u32>,
}

/// The native bodies a method has: its own, or one per generic instantiation.
pub(crate) fn bodies(method: &MethodInfo) -> impl Iterator<Item = Owner<'_>> {
    let own = method.address.map(|address| Owner {
        address,
        instance: None,
        returns: method
            .return_type_def
            .filter(|_| method.returns_value_type()),
    });
    own.into_iter()
        .chain(method.instances.iter().map(|instance| Owner {
            address: instance.address,
            instance: Some(instance.arguments.as_str()),
            returns: instance.return_type_def,
        }))
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct AssemblyRow<'a> {
    assembly: &'a str,
    types: usize,
    methods: usize,
    native_bodies: usize,
    selected_bodies: usize,
}

pub(crate) fn info(options: &Options, out: &mut dyn Write) -> Result<()> {
    let (game, index) = load_index(options)?;
    let mut rows = Vec::new();
    for assembly in &index.assemblies {
        let mut row = AssemblyRow {
            assembly: &assembly.name,
            types: assembly.types.len(),
            methods: 0,
            native_bodies: 0,
            selected_bodies: 0,
        };
        for info in &index.types[assembly.types.clone()] {
            let selected = options.selection.type_selected(&index, info);
            for method in &index.methods[info.methods.clone()] {
                let count = bodies(method).count();
                row.methods += 1;
                row.native_bodies += count;
                if selected && options.selection.method_selected(info, method) {
                    row.selected_bodies += count;
                }
            }
        }
        rows.push(row);
    }
    if options.json {
        for row in &rows {
            serde_json::to_writer(&mut *out, row)?;
            out.write_all(b"\n")?;
        }
        return Ok(());
    }
    writeln!(out, "library   {}", game.library.origin)?;
    writeln!(
        out,
        "metadata  {} (version {})",
        game.metadata.origin, index.metadata_version
    )?;
    writeln!(
        out,
        "contents  {} assemblies, {} types, {} methods, {} native bodies",
        index.assemblies.len(),
        index.types.len(),
        index.methods.len(),
        rows.iter().map(|row| row.native_bodies).sum::<usize>()
    )?;
    if index.encrypted {
        writeln!(
            out,
            "code      {}: types, fields and signatures only",
            fathom_il2cpp::ENCRYPTED
        )?;
    }
    writeln!(
        out,
        "selected  {} native bodies in {} assemblies\n",
        rows.iter().map(|row| row.selected_bodies).sum::<usize>(),
        rows.iter().filter(|row| row.selected_bodies > 0).count()
    )?;
    writeln!(
        out,
        "{:>9} {:>9} {:>7}  assembly",
        "selected", "bodies", "types"
    )?;
    rows.sort_by(|a, b| {
        (b.selected_bodies, b.native_bodies, a.assembly).cmp(&(
            a.selected_bodies,
            a.native_bodies,
            b.assembly,
        ))
    });
    for row in rows {
        writeln!(
            out,
            "{:>9} {:>9} {:>7}  {}",
            row.selected_bodies, row.native_bodies, row.types, row.assembly
        )?;
    }
    Ok(())
}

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
    length: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    instance: Option<&'a str>,
}

pub(crate) fn methods(options: &Options, out: &mut dyn Write) -> Result<()> {
    let (_, index) = load_index(options)?;
    for info in &index.types {
        if !options.selection.type_selected(&index, info) {
            continue;
        }
        let assembly = index.assemblies[info.assembly].name.as_str();
        for method in &index.methods[info.methods.clone()] {
            if !options.selection.method_selected(info, method) {
                continue;
            }
            let mut emit = |address: Option<u64>, instance: Option<&str>| -> Result<()> {
                let length = address.map(|address| index.length(address));
                if options.json {
                    serde_json::to_writer(
                        &mut *out,
                        &MethodRow {
                            assembly,
                            type_name: &info.full_name,
                            method: &method.name,
                            signature: &method.signature,
                            token: format!("{:#x}", method.token),
                            address: address.map(|address| format!("{address:#x}")),
                            length,
                            instance,
                        },
                    )?;
                    out.write_all(b"\n")?;
                } else if let Some(address) = address {
                    writeln!(
                        out,
                        "{address:#x}\t{}\t{}.{}\t{}{}",
                        length.unwrap_or(0),
                        info.full_name,
                        method.name,
                        method.signature,
                        instance.map_or_else(String::new, |arguments| format!("\t<{arguments}>"))
                    )?;
                }
                Ok(())
            };
            let mut any = false;
            for owner in bodies(method) {
                any = true;
                emit(Some(owner.address), owner.instance)?;
            }
            // Abstract, interface and never-instantiated generic methods have no body.
            if !any && options.json {
                emit(None, None)?;
            }
        }
    }
    Ok(())
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct FieldRow<'a> {
    name: &'a str,
    #[serde(rename = "type")]
    type_name: &'a str,
    #[serde(skip_serializing_if = "Option::is_none")]
    offset: Option<String>,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    is_static: bool,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    is_const: bool,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct TypeRow<'a> {
    assembly: &'a str,
    #[serde(rename = "type")]
    type_name: &'a str,
    kind: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    base: Option<&'a str>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    fields: Vec<FieldRow<'a>>,
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    values: BTreeMap<&'a str, i64>,
    methods: usize,
}

pub(crate) fn types(options: &Options, out: &mut dyn Write) -> Result<()> {
    let (_, index) = load_index(options)?;
    for info in &index.types {
        if !options.selection.type_selected(&index, info) {
            continue;
        }
        let assembly = index.assemblies[info.assembly].name.as_str();
        let base = info
            .parent
            .and_then(|parent| index.types.get(parent as usize))
            .map(|parent| parent.full_name.as_str());
        if options.json {
            let enumeration = info.kind == Kind::Enum;
            serde_json::to_writer(
                &mut *out,
                &TypeRow {
                    assembly,
                    type_name: &info.full_name,
                    kind: info.kind.label(),
                    base,
                    fields: info
                        .fields
                        .iter()
                        .filter(|field| !(enumeration && field.is_const))
                        .map(|field| FieldRow {
                            name: &field.name,
                            type_name: &field.type_name,
                            offset: field.offset.map(|offset| format!("{offset:#x}")),
                            is_static: field.is_static,
                            is_const: field.is_const,
                        })
                        .collect(),
                    values: info
                        .enum_values
                        .iter()
                        .map(|(name, value)| (name.as_str(), *value))
                        .collect(),
                    methods: info.methods.len(),
                },
            )?;
            out.write_all(b"\n")?;
        } else {
            writeln!(
                out,
                "{}\t{}\t{}\t{}",
                info.kind.label(),
                assembly,
                info.full_name,
                base.unwrap_or("")
            )?;
        }
    }
    Ok(())
}

/// The C identifier a method takes in pseudocode: `Type__Method`, as Sonar names them.
pub(crate) fn symbol(type_name: &str, method: &str) -> String {
    let word = |text: &str| -> String {
        text.chars()
            .map(|character| {
                if character.is_ascii_alphanumeric() || character == '_' {
                    character
                } else {
                    '_'
                }
            })
            .collect()
    };
    let mut name = format!("{}__{}", word(type_name), word(method));
    name.truncate(400);
    name
}

/// One native function and the managed methods compiled into it.
#[derive(Clone)]
pub(crate) struct Body {
    pub(crate) address: u64,
    pub(crate) length: u64,
    /// Methods sharing these bytes, selected ones first, then in metadata order.
    pub(crate) owners: Vec<BodyOwner>,
    pub(crate) selected: bool,
}

#[derive(Clone)]
pub(crate) struct BodyOwner {
    pub(crate) method: u32,
    pub(crate) instance: Option<String>,
    pub(crate) returns: Option<u32>,
}

/// Every native body the index names, keyed by address.
pub(crate) fn collect_bodies(index: &Index, selection: &Selection) -> BTreeMap<u64, Body> {
    let mut found: BTreeMap<u64, Body> = BTreeMap::new();
    let mut chosen: HashMap<u64, usize> = HashMap::new();
    for info in &index.types {
        let type_selected = selection.type_selected(index, info);
        for method_index in info.methods.clone() {
            let method = &index.methods[method_index];
            let selected = type_selected && selection.method_selected(info, method);
            for owner in bodies(method) {
                let body = found.entry(owner.address).or_insert_with(|| Body {
                    address: owner.address,
                    length: index.length(owner.address),
                    owners: Vec::new(),
                    selected: false,
                });
                let entry = BodyOwner {
                    method: method_index as u32,
                    instance: owner.instance.map(str::to_owned),
                    returns: owner.returns,
                };
                if selected {
                    let at = chosen.entry(owner.address).or_insert(0);
                    body.owners.insert(*at, entry);
                    *at += 1;
                    body.selected = true;
                } else {
                    body.owners.push(entry);
                }
            }
        }
    }
    found
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::il2cpp_index::fixtures::{method, type_info};

    #[test]
    fn glob_matches_runs_of_any_text() {
        assert!(glob("Game.Bee", "Game.Bee"));
        assert!(!glob("Game.Bee", "Game.BeeView"));
        assert!(glob("Game.*", "Game.Colony.Bee"));
        assert!(glob("*Bee*", "Game.Colony.BeeView"));
        assert!(glob("Game.*.Bee", "Game.Colony.Bee"));
        assert!(!glob("Game.*.Bee", "Game.Bee"));
        assert!(glob("*", ""));
        assert!(!glob("a*a", "a"));
    }

    #[test]
    fn symbols_are_c_identifiers_built_from_type_and_method() {
        assert_eq!(
            symbol("Game.Pool`1.<>c", "<Run>b__0"),
            "Game_Pool_1___c___Run_b__0"
        );
        assert_eq!(symbol(&"T".repeat(500), "M").len(), 400);
    }

    #[test]
    fn default_selection_is_the_studios_own_code() {
        let mut index = Index::for_tests(
            vec![
                type_info("Game.Bee", Kind::Class, 0..1),
                type_info("Spine.Bone", Kind::Class, 0..0),
                type_info("Loose", Kind::Class, 0..0),
            ],
            vec![method(0, "Tick", false, Vec::new())],
        );
        let own = Selection::default();
        let picked = |selection: &Selection, index: &Index| -> Vec<bool> {
            index
                .types
                .iter()
                .map(|info| selection.type_selected(index, info))
                .collect()
        };
        // A library dropped into the game's assembly as source is still a library.
        assert_eq!(picked(&own, &index), [true, false, true]);
        let everything = Selection {
            all: true,
            ..Selection::default()
        };
        assert_eq!(picked(&everything, &index), [true, true, true]);
        let narrowed = Selection {
            types: vec!["Spine.*".into()],
            methods: vec!["Game.Bee.Tick".into()],
            ..Selection::default()
        };
        assert_eq!(picked(&narrowed, &index), [false, true, false]);
        assert!(narrowed.method_selected(&index.types[0], &index.methods[0]));
        for (pattern, expected) in [
            ("Bee.Tick", true),
            ("Bee.T*", true),
            ("Game.Tick", false),
            ("ee.Tick", false),
        ] {
            let named = Selection {
                methods: vec![pattern.into()],
                ..Selection::default()
            };
            assert_eq!(
                named.method_selected(&index.types[0], &index.methods[0]),
                expected,
                "{pattern}"
            );
        }
        assert!(
            Selection {
                methods: vec!["T*".into()],
                ..Selection::default()
            }
            .method_selected(&index.types[0], &index.methods[0])
        );

        // An engine or SDK assembly is out unless it is named.
        for (name, expected) in [
            ("UnityEngine.CoreModule", false),
            ("MaxSdk.Scripts", false),
            ("Game.Core", true),
        ] {
            index.assemblies[0].name = name.to_owned();
            assert_eq!(
                own.type_selected(&index, &index.types[2]),
                expected,
                "{name}"
            );
        }
        let named = Selection {
            assemblies: vec!["UnityEngine.*".into()],
            ..Selection::default()
        };
        index.assemblies[0].name = "UnityEngine.CoreModule".to_owned();
        assert!(named.type_selected(&index, &index.types[2]));
    }

    #[test]
    fn options_collect_inputs_and_repeatable_filters() {
        let options = parse_options(
            [
                "game",
                "-o",
                "out",
                "-t",
                "Game.*",
                "--type",
                "Loose",
                "-m",
                "Tick",
                "-a",
                "Game.dll",
                "--raw",
                "--pseudocode",
                "split.apk",
            ]
            .into_iter()
            .map(OsString::from),
        )
        .unwrap();
        assert_eq!(
            options.inputs,
            [PathBuf::from("game"), PathBuf::from("split.apk")]
        );
        assert_eq!(options.output, Some(PathBuf::from("out")));
        assert_eq!(options.selection.types, ["Game.*", "Loose"]);
        assert_eq!(options.selection.assemblies, ["Game"]);
        assert!(options.raw && !options.evidence && options.selection.narrowed());
        assert!(options.pseudocode && !options.dlls);
        let parse = |args: &[&str]| parse_options(args.iter().map(OsString::from));
        assert!(!parse(&["game"]).unwrap().pseudocode);
        assert!(parse(&["game", "--csharp", "--dlls"]).unwrap().dlls);
        assert!(parse(&["game", "--pseudocode", "--csharp"]).is_err());
        assert!(parse(&["game", "--pseudocode", "--dlls"]).is_err());
        assert!(parse(&["game", "--evidence"]).is_err());
        assert!(parse_options(["--nope"].into_iter().map(OsString::from)).is_err());
        assert!(parse_options(["-o"].into_iter().map(OsString::from)).is_err());
    }
}
