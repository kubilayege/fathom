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
