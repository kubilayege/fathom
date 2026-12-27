//! End-to-end checks against a real IL2CPP build. They need a game on disk, so they
//! are ignored by default:
//!
//! ```sh
//! FATHOM_GAME=/path/to/apks-or-library-folder cargo test --release -- --ignored
//! ```

use std::path::PathBuf;
use std::process::Command;

fn game() -> PathBuf {
    PathBuf::from(std::env::var_os("FATHOM_GAME").expect("set FATHOM_GAME to an IL2CPP game"))
}

fn fathom(arguments: &[&std::ffi::OsStr]) -> std::process::Output {
    let output = Command::new(env!("CARGO_BIN_EXE_fathom"))
        .args(arguments)
        .output()
        .expect("run fathom");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    output
}

#[test]
#[ignore = "needs FATHOM_GAME"]
fn decompiles_the_game_the_same_way_twice() {
    let game = game();
    let root = std::env::temp_dir().join(format!("fathom-test-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let mut rows = Vec::new();
    for run in ["first", "second"] {
        let output = root.join(run);
        fathom(&[
            "decompile".as_ref(),
            game.as_os_str(),
            "--pseudocode".as_ref(),
            "-o".as_ref(),
            output.as_os_str(),
            "-q".as_ref(),
        ]);
        let summary: serde_json::Value =
            serde_json::from_slice(&std::fs::read(output.join("summary.json")).unwrap()).unwrap();
        assert!(summary["methods"].as_u64().unwrap() > 0);
        assert_eq!(summary["failed"], 0, "{summary}");
        assert_eq!(summary["methods"], summary["recovered"]);
        assert!(output.join("code").read_dir().unwrap().next().is_some());
        rows.push(std::fs::read(output.join("methods.jsonl")).unwrap());
    }
    assert!(rows[0] == rows[1], "two runs wrote different methods.jsonl");
    let _ = std::fs::remove_dir_all(&root);
}

#[test]
#[ignore = "needs FATHOM_GAME"]
fn lists_every_selected_method_with_an_address_and_a_signature() {
    let output = fathom(&["methods".as_ref(), game().as_os_str(), "--json".as_ref()]);
    let mut bodies = 0;
    for line in output
        .stdout
        .split(|&byte| byte == b'\n')
        .filter(|line| !line.is_empty())
    {
        let row: serde_json::Value = serde_json::from_slice(line).unwrap();
        assert!(
            row["signature"]
                .as_str()
                .is_some_and(|text| text.contains('(')),
            "{row}"
        );
        if let Some(address) = row["address"].as_str() {
            assert!(address.starts_with("0x"), "{row}");
            bodies += 1;
        }
    }
    assert!(bodies > 0);
}

/// Every file under `root`, by path relative to it, with its bytes.
fn tree(root: &std::path::Path) -> std::collections::BTreeMap<String, Vec<u8>> {
    let mut found = std::collections::BTreeMap::new();
    let mut pending = vec![root.to_path_buf()];
    while let Some(folder) = pending.pop() {
        for entry in std::fs::read_dir(&folder).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                pending.push(path);
            } else {
                let name = path
                    .strip_prefix(root)
                    .unwrap()
                    .to_string_lossy()
                    .into_owned();
                found.insert(name, std::fs::read(&path).unwrap());
            }
        }
    }
    found
}

/// The C# of the game's `Assembly-CSharp` (FATHOM_ASSEMBLY to pick
/// another), written twice: the same bytes, no `throw null`, a file for
/// every method's type, and, next to a `tools/corpus` run of the same game
/// (`<game>/../lift.log`), the lifter's counts of that run.
#[test]
#[ignore = "needs FATHOM_GAME"]
fn writes_csharp_the_same_way_twice() {
    let game = game();
    let assembly = std::env::var("FATHOM_ASSEMBLY").unwrap_or_else(|_| "Assembly-CSharp".into());
    let root = std::env::temp_dir().join(format!("fathom-cs-test-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let mut runs = Vec::new();
    for run in ["first", "second"] {
        let output = root.join(run);
        fathom(&[
            "decompile".as_ref(),
            game.as_os_str(),
            "-a".as_ref(),
            assembly.as_ref(),
            "-o".as_ref(),
            output.as_os_str(),
            "-q".as_ref(),
        ]);
        runs.push(output);
    }
    let first = tree(&runs[0].join("cs"));
    assert!(
        first == tree(&runs[1].join("cs")),
        "two runs wrote different C#"
    );
    let rows = std::fs::read(runs[0].join("methods.jsonl")).unwrap();
    assert!(
        rows == std::fs::read(runs[1].join("methods.jsonl")).unwrap(),
        "two runs wrote different methods.jsonl"
    );
    let summary: serde_json::Value =
        serde_json::from_slice(&std::fs::read(runs[0].join("summary.json")).unwrap()).unwrap();
    assert_eq!(summary["language"], "csharp");
    assert_eq!(summary["types"].as_u64().unwrap() as usize, first.len());

    for (path, bytes) in &first {
        let text = String::from_utf8(bytes.clone()).unwrap();
        assert!(path.ends_with(".cs"), "{path}");
        assert!(!text.contains("throw null"), "{path} has a throw null");
        assert!(
            !text.contains("throw (global::System.Exception)(null)"),
            "{path} has a throw null"
        );
        assert!(
            !text.contains("//@fathom-fallback"),
            "{path} keeps a marker"
        );
    }
    let (mut lifted, mut not_lifted, mut writer) = (0, 0, 0);
    let all: Vec<serde_json::Value> = rows
        .split(|&byte| byte == b'\n')
        .filter(|line| !line.is_empty())
        .map(|line| serde_json::from_slice(line).unwrap())
        .collect();
    // Every body is written: a member of its own, with its line, or inside
    // the member of a method that has one (a lambda, a local function, a
    // state machine's methods). Only the constructors of a generated class
    // whose lambdas are all written in place are in neither.
    let by_token: std::collections::HashMap<&str, &serde_json::Value> = all
        .iter()
        .map(|row| (row["token"].as_str().unwrap(), row))
        .collect();
    let mut nowhere = Vec::new();
    for row in &all {
        let mut at = row;
        for _ in 0..8 {
            match at["inside"].as_str() {
                Some(host) if at["line"].is_null() => at = by_token[host],
                _ => break,
            }
        }
        // (A constructor is named after its type.)
        let ty = row["type"].as_str().unwrap();
        let plumbing = ty.contains('<') && ty.rsplit('.').next() == row["method"].as_str();
        if at["line"].is_null() && !plumbing {
            nowhere.push(format!("{} {}", row["type"], row["method"]));
        }
    }
    assert!(nowhere.is_empty(), "written nowhere: {nowhere:#?}");
    // A line is its member's first: an attribute or the declaration (or
    // the comment a member left out is written as).
    for row in &all {
        let Some(line) = row["line"].as_u64() else {
            continue;
        };
        let file = row["file"].as_str().unwrap().strip_prefix("cs/").unwrap();
        let text = std::str::from_utf8(&first[file]).unwrap();
        let head = text.lines().nth(line as usize - 1).unwrap_or("").trim();
        assert!(
            !head.is_empty() && head != "{" && head != "}",
            "{row}: line {line} is {head:?}"
        );
    }
    for row in &all {
        let file = row["file"].as_str().expect("every method has a file");
        let relative = file.strip_prefix("cs/").unwrap();
        assert!(first.contains_key(relative), "{row}");
        // A type lives in the file of its outermost declaring type.
        let stem = relative.rsplit('/').next().unwrap().trim_end_matches(".cs");
        let stem = stem.split('~').next().unwrap();
        let sanitized: String = row["type"]
            .as_str()
            .unwrap()
            .chars()
            .map(|c| if "<>|:\"/\\?*".contains(c) { '_' } else { c })
            .collect();
        assert!(sanitized.starts_with(stem), "{row}");
        match row["csharp"].as_str().unwrap() {
            "lifted" => lifted += 1,
            "not_lifted" => {
                not_lifted += 1;
                let reason = row["reason"].as_str().unwrap();
                if reason.starts_with("the C# writer cannot write it") {
                    writer += 1;
                }
            }
            other => panic!("csharp is {other}"),
        }
    }
    assert_eq!(summary["lifted"], lifted);
    assert_eq!(summary["notLifted"], not_lifted);

    // The corpus runner's counts, when it ran on this game.
    if let Ok(log) = std::fs::read_to_string(game.join("../lift.log"))
        && assembly == "Assembly-CSharp"
        && let Some(line) = log.lines().find(|line| line.starts_with("lifted "))
    {
        let numbers: Vec<u64> = line
            .split(|c: char| !c.is_ascii_digit())
            .filter_map(|word| word.parse().ok())
            .collect();
        let [corpus_lifted, failed, uncompiled] = numbers[..] else {
            panic!("{line}");
        };
        assert_eq!(lifted + writer, corpus_lifted, "{line}");
        assert_eq!(
            lifted + not_lifted,
            corpus_lifted + failed + uncompiled,
            "{line}"
        );
    }
    let _ = std::fs::remove_dir_all(&root);
}
