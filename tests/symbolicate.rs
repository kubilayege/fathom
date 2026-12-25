//! CLI integration tests for `fathom symbolicate` and index validation.

use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use serde_json::{Value, json};

static SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        let id = SEQ.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "fathom-sym-cli-{label}-{}-{id}",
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

fn run_fathom(args: &[&str], stdin_data: Option<&[u8]>) -> std::process::Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_fathom"));
    cmd.args(args);
    if stdin_data.is_some() {
        cmd.stdin(Stdio::piped());
    }
    cmd.stdout(Stdio::piped()).stderr(Stdio::piped());
    let mut child = cmd.spawn().expect("spawn fathom");
    if let Some(data) = stdin_data {
        child.stdin.take().unwrap().write_all(data).unwrap();
    }
    child.wait_with_output().expect("wait fathom")
}

fn sample_android_index_json() -> Value {
    json!({
        "schemaVersion": 1,
        "format": "fathom-il2cpp-symbol-index",
        "fathomVersion": "0.2.0",
        "binary": {
            "format": "elf",
            "arch": "aarch64",
            "abi": "arm64-v8a",
            "pointerSize": 8,
            "module": "libil2cpp.so",
            "buildId": "fdd14f1a9ea251ce3c1d03d34239da26d42673ad",
            "buildIdKind": "gnu_build_id",
            "preferredImageBase": "0x0",
            "libraryOrigin": "libil2cpp.so",
            "metadataOrigin": "global-metadata.dat",
            "metadataVersion": 31,
            "segments": [
                {
                    "vmaddr": "0x0",
                    "vmsize": 38909500,
                    "fileOffset": "0x0",
                    "fileSize": 38909500,
                    "executable": false,
                    "writable": false,
                    "align": 16384
                },
                {
                    "vmaddr": "0x251f640",
                    "vmsize": 56305408,
                    "fileOffset": "0x251b640",
                    "fileSize": 56305408,
                    "executable": true,
                    "writable": false,
                    "align": 16384
                }
            ],
            "codeSections": [
                {
                    "name": ".text",
                    "start": "0x251f640",
                    "end": "0x298f9fc",
                    "fileOffset": "0x251b640"
                },
                {
                    "name": "il2cpp",
                    "start": "0x298f9fc",
                    "end": "0x58cf818",
                    "fileOffset": "0x298b9fc"
                }
            ]
        },
        "bounds": {
            "strategy": "debug_symbol",
            "counts": {
                "debugSymbol": 2,
                "dsymSymtab": 0,
                "elfEhFrame": 0,
                "machoFunctionStarts": 0,
                "armExidx": 0,
                "il2cppNextStartEstimate": 1,
                "unknown": 1
            }
        },
        "selection": { "all": true },
        "warnings": [],
        "stats": {
            "assemblies": 2,
            "types": 3,
            "methods": 5,
            "bodies": 4,
            "sharedBodies": 1
        },
        "bodies": [
            {
                "address": "0x2cc87a0",
                "length": 64,
                "boundsSource": "debug_symbol",
                "candidates": [
                    {
                        "assembly": "Assembly-CSharp",
                        "type": "Game.Colony.Simulation.Bee",
                        "method": "AdvancePhase",
                        "signature": "public void AdvancePhase()",
                        "token": "0x6000123"
                    }
                ]
            },
            {
                "address": "0x2cc8900",
                "length": 96,
                "boundsSource": "debug_symbol",
                "candidates": [
                    {
                        "assembly": "mscorlib",
                        "type": "System.Collections.Generic.List`1",
                        "method": "Add",
                        "signature": "public void Add(T item)",
                        "token": "0x6001001",
                        "instance": "Bee"
                    },
                    {
                        "assembly": "mscorlib",
                        "type": "System.Collections.Generic.List`1",
                        "method": "Add",
                        "signature": "public void Add(T item)",
                        "token": "0x6001001",
                        "instance": "Hive"
                    }
                ]
            },
            {
                "address": "0x2cc8a00",
                "length": 128,
                "boundsSource": "il2cpp_next_start_estimate",
                "candidates": [
                    {
                        "assembly": "Assembly-CSharp",
                        "type": "Game.Colony.Simulation.Hive",
                        "method": "Tick",
                        "signature": "private void Tick(float dt)",
                        "token": "0x6000200"
                    }
                ]
            },
            {
                "address": "0x2cc8b00",
                "boundsSource": "unknown",
                "candidates": [
                    {
                        "assembly": "Assembly-CSharp",
                        "type": "Game.Colony.Simulation.Hive",
                        "method": "UnknownTail",
                        "signature": "private void UnknownTail()",
                        "token": "0x6000201"
                    }
                ]
            }
        ]
    })
}

fn sample_ios_static_index_json() -> Value {
    json!({
        "schemaVersion": 1,
        "format": "fathom-il2cpp-symbol-index",
        "fathomVersion": "0.2.0",
        "binary": {
            "format": "mach-o",
            "arch": "aarch64",
            "abi": "arm64",
            "pointerSize": 8,
            "module": "GameApp",
            "buildId": "D40A1B24-21B8-3538-AF58-5A827B4244F4",
            "buildIdKind": "macho_uuid",
            "preferredImageBase": "0x100000000",
            "libraryOrigin": "Game.ipa!Payload/GameApp.app/GameApp",
            "metadataOrigin": "Game.ipa!Payload/GameApp.app/Data/Managed/Metadata/global-metadata.dat",
            "metadataVersion": 31,
            "segments": [
                {
                    "name": "__TEXT",
                    "vmaddr": "0x100000000",
                    "vmsize": 16777216,
                    "fileOffset": "0x0",
                    "fileSize": 16777216,
                    "executable": true,
                    "writable": false,
                    "align": 16384
                }
            ],
            "codeSections": [
                {
                    "name": "__TEXT,il2cpp",
                    "start": "0x100100000",
                    "end": "0x100800000",
                    "fileOffset": "0x100000"
                }
            ]
        },
        "bounds": {
            "strategy": "dsym_symtab",
            "counts": {
                "debugSymbol": 0,
                "dsymSymtab": 1,
                "elfEhFrame": 0,
                "machoFunctionStarts": 0,
                "armExidx": 0,
                "il2cppNextStartEstimate": 0,
                "unknown": 0
            }
        },
        "selection": { "all": true },
        "warnings": [],
        "stats": {
            "assemblies": 1,
            "types": 1,
            "methods": 1,
            "bodies": 1,
            "sharedBodies": 0
        },
        "bodies": [
            {
                "address": "0x100200000",
                "length": 64,
                "boundsSource": "dsym_symtab",
                "candidates": [
                    {
                        "assembly": "Assembly-CSharp",
                        "type": "Game.Main",
                        "method": "Start",
                        "signature": "private void Start()",
                        "token": "0x6000010"
                    }
                ]
            }
        ]
    })
}

#[test]
fn cli_symbolicate_single_and_multi_frame_and_boundaries() {
    let dir = TempDir::new("android-cli");
    let idx_path = dir.0.join("build.json");
    std::fs::write(&idx_path, serde_json::to_vec(&sample_android_index_json()).unwrap()).unwrap();
    let idx_str = idx_path.to_str().unwrap();

    // Target CLI example: fathom symbolicate --index build.json --address 0x2CC87A0
    let out = run_fathom(
        &[
            "symbolicate",
            "--index",
            idx_str,
            "--build-id",
            "fdd14f1a9ea251ce3c1d03d34239da26d42673ad",
            "--module",
            "libil2cpp.so",
            "--arch",
            "arm64-v8a",
            "--address",
            "0x2CC87A0",
            "--address",
            "0x2CC87DC", // last 4-byte instruction inside [0x2cc87a0, 0x2cc87e0)
            "--address",
            "0x2CC87E0", // exact end boundary -> gap -> unknown
            "--address",
            "0x2CC8908", // shared generic body interior -> ambiguous
            "--address",
            "0x2CC8A20", // estimated next-start interior -> estimated/low
            "--address",
            "0x2CC8B08", // unknown-length method interior -> unknown
            "--address",
            "0x2520000", // inside .text before il2cpp -> unknown
            "--address",
            "0x1000", // non-executable segment -> out_of_range
            "--file-offset",
            "0x2CC47A0", // ELF file offset (0x2cc87a0 - 0x4000 shift) -> exact start!
        ],
        None,
    );
    assert!(
        out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let doc: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(doc["schemaVersion"], 1);
    assert_eq!(doc["verification"]["buildIdStatus"], "verified");
    assert_eq!(doc["verification"]["moduleStatus"], "verified");
    assert_eq!(doc["verification"]["archStatus"], "verified");

    let results = doc["results"].as_array().unwrap();
    assert_eq!(results.len(), 9);

    // 0: exact start
    assert_eq!(results[0]["status"], "resolved");
    assert_eq!(results[0]["matchKind"], "exact_start");
    assert_eq!(results[0]["confidence"], "exact");
    assert_eq!(results[0]["estimated"], false);
    assert_eq!(results[0]["assembly"], "Assembly-CSharp");
    assert_eq!(results[0]["type"], "Game.Colony.Simulation.Bee");
    assert_eq!(results[0]["method"], "AdvancePhase");
    assert_eq!(results[0]["offset"], 0);
    assert_eq!(results[0]["length"], 64);
    assert_eq!(results[0]["resolvedAddress"]["fileOffset"], "0x2cc47a0");

    // 1: in-method debug symbol
    assert_eq!(results[1]["status"], "resolved");
    assert_eq!(results[1]["matchKind"], "in_method");
    assert_eq!(results[1]["confidence"], "high");
    assert_eq!(results[1]["estimated"], false);
    assert_eq!(results[1]["offset"], 0x3c);

    // 2: gap after debug symbol end
    assert_eq!(results[2]["status"], "unknown");
    assert!(results[2].get("method").is_none());

    // 3: shared generic body -> ambiguous, lists both generic candidates
    assert_eq!(results[3]["status"], "ambiguous");
    assert_eq!(results[3]["confidence"], "ambiguous");
    assert!(results[3].get("method").is_none());
    assert_eq!(results[3]["candidates"].as_array().unwrap().len(), 2);

    // 4: estimated next-start interior -> estimated/low
    assert_eq!(results[4]["status"], "estimated");
    assert_eq!(results[4]["confidence"], "low");
    assert_eq!(results[4]["estimated"], true);
    assert_eq!(results[4]["boundsSource"], "il2cpp_next_start_estimate");
    assert_eq!(results[4]["method"], "Tick");

    // 5: unknown length interior -> unknown
    assert_eq!(results[5]["status"], "unknown");

    // 6: native .text section -> unknown with section ".text"
    assert_eq!(results[6]["status"], "unknown");
    assert_eq!(results[6]["section"], ".text");

    // 7: non-executable segment -> out_of_range
    assert_eq!(results[7]["status"], "out_of_range");

    // 8: ELF file-offset mapped through PT_LOAD shift back to 0x2cc87a0
    assert_eq!(results[8]["status"], "resolved");
    assert_eq!(results[8]["method"], "AdvancePhase");
    assert_eq!(results[8]["offset"], 0);
}

#[test]
fn cli_symbolicate_ios_aslr_batch_stdin_and_non_zero_base() {
    let dir = TempDir::new("ios-cli");
    let idx_path = dir.0.join("ios-build.json");
    std::fs::write(&idx_path, serde_json::to_vec(&sample_ios_static_index_json()).unwrap()).unwrap();
    let idx_str = idx_path.to_str().unwrap();

    // Batch envelope over stdin with UUID (lowercase without dashes), ASLR loadAddress,
    // module offset, static VA below preferred base (must NOT guess!), and PC below loadAddress.
    let batch = json!({
        "uuid": "d40a1b2421b83538af585a827b4244f4",
        "module": "GameApp",
        "arch": "arm64",
        "loadAddress": "0x104abc000",
        "frames": [
            { "frameIndex": 0, "runtimePc": "0x104cbc000" }, // loadAddress + 0x200000 -> 0x100200000 exact start
            { "frameIndex": 1, "runtimePc": "0x104cbc014" }, // in-method +0x14 (dsym_symtab -> estimated/medium)
            { "frameIndex": 2, "offset": "0x200000" },       // explicit module offset -> 0x100200000
            { "frameIndex": 3, "address": "0x200000", "kind": "va" }, // static VA < 0x100000000 -> out_of_range!
            { "frameIndex": 4, "runtimePc": "0x100000000" }  // below loadAddress -> out_of_range
        ]
    });

    let out = run_fathom(
        &["symbolicate", "--index", idx_str, "--frames", "-"],
        Some(&serde_json::to_vec(&batch).unwrap()),
    );
    assert!(
        out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let doc: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(doc["verification"]["buildIdStatus"], "verified");
    let results = doc["results"].as_array().unwrap();
    assert_eq!(results.len(), 5);

    assert_eq!(results[0]["status"], "resolved");
    assert_eq!(results[0]["confidence"], "exact");
    assert_eq!(results[0]["method"], "Start");
    assert_eq!(results[0]["resolvedAddress"]["staticVa"], "0x100200000");
    assert_eq!(results[0]["resolvedAddress"]["moduleOffset"], "0x200000");

    assert_eq!(results[1]["status"], "estimated");
    assert_eq!(results[1]["confidence"], "medium");
    assert_eq!(results[1]["estimated"], true);
    assert_eq!(results[1]["offset"], 0x14);

    assert_eq!(results[2]["status"], "resolved");
    assert_eq!(results[2]["method"], "Start");

    // Must not silently guess that static VA 0x200000 was meant as a module offset.
    assert_eq!(results[3]["status"], "out_of_range");
    assert_eq!(results[4]["status"], "out_of_range");
}

#[test]
fn cli_rejects_mismatched_build_malformed_addresses_and_corrupt_indexes() {
    let dir = TempDir::new("errors");
    let idx_path = dir.0.join("build.json");
    std::fs::write(&idx_path, serde_json::to_vec(&sample_android_index_json()).unwrap()).unwrap();
    let idx_str = idx_path.to_str().unwrap();

    // Wrong build ID rejected
    let bad_build = run_fathom(
        &[
            "symbolicate",
            "--index",
            idx_str,
            "--build-id",
            "0000000000000000000000000000000000000000",
            "--address",
            "0x2CC87A0",
        ],
        None,
    );
    assert!(!bad_build.status.success());
    assert!(
        String::from_utf8_lossy(&bad_build.stderr).contains("build ID mismatch"),
        "{}",
        String::from_utf8_lossy(&bad_build.stderr)
    );

    // Bare hex without 0x rejected (no silent guessing)
    let bad_hex = run_fathom(
        &["symbolicate", "--index", idx_str, "--address", "2CC87A0"],
        None,
    );
    assert!(!bad_hex.status.success());

    // Runtime PC without --load-address or --slide rejected
    let no_aslr = run_fathom(
        &["symbolicate", "--index", idx_str, "--runtime-pc", "0x7b12cc87a0"],
        None,
    );
    assert!(!no_aslr.status.success());

    // Both --load-address and --slide rejected
    let both_aslr = run_fathom(
        &[
            "symbolicate",
            "--index",
            idx_str,
            "--load-address",
            "0x7b10000000",
            "--slide",
            "0x1000",
            "--address",
            "0x7b12cc87a0",
        ],
        None,
    );
    assert!(!both_aslr.status.success());

    // Conflicting --address-kind module-offset with --slide rejected
    let conflict = run_fathom(
        &[
            "symbolicate",
            "--index",
            idx_str,
            "--address-kind",
            "module-offset",
            "--slide",
            "0x1000",
            "--address",
            "0x2cc87a0",
        ],
        None,
    );
    assert!(!conflict.status.success());

    // Unknown field in --frames JSON rejected
    let bad_frames = run_fathom(
        &["symbolicate", "--index", idx_str, "--frames", "-"],
        Some(br#"[{"address":"0x2cc87a0","bogusField":true}]"#),
    );
    assert!(!bad_frames.status.success());

    // Corrupt index JSON rejected
    let bad_idx = dir.0.join("corrupt.json");
    std::fs::write(&bad_idx, b"{not json").unwrap();
    let corrupt_out = run_fathom(
        &[
            "symbolicate",
            "--index",
            bad_idx.to_str().unwrap(),
            "--address",
            "0x2cc87a0",
        ],
        None,
    );
    assert!(!corrupt_out.status.success());

    // Unsupported schemaVersion rejected
    let mut future = sample_android_index_json();
    future["schemaVersion"] = json!(2);
    let future_idx = dir.0.join("future.json");
    std::fs::write(&future_idx, serde_json::to_vec(&future).unwrap()).unwrap();
    let future_out = run_fathom(
        &[
            "symbolicate",
            "--index",
            future_idx.to_str().unwrap(),
            "--address",
            "0x2cc87a0",
        ],
        None,
    );
    assert!(!future_out.status.success());
}

#[test]
fn cli_return_addresses_resolve_the_call_not_the_next_method() {
    let dir = TempDir::new("return-address");
    let idx_path = dir.0.join("build.json");
    let mut index = sample_android_index_json();
    // The next method starts right where AdvancePhase ends.
    let mut next = index["bodies"][0].clone();
    next["address"] = json!("0x2cc87e0");
    next["candidates"][0]["method"] = json!("Next");
    index["bodies"].as_array_mut().unwrap().insert(1, next);
    std::fs::write(&idx_path, serde_json::to_vec(&index).unwrap()).unwrap();
    let idx_str = idx_path.to_str().unwrap();
    let run = |args: &[&str], stdin: Option<Value>| -> Value {
        let mut all = vec!["symbolicate", "--index", idx_str];
        all.extend(args);
        let bytes = stdin.map(|v| serde_json::to_vec(&v).unwrap());
        let out = run_fathom(&all, bytes.as_deref());
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        serde_json::from_slice(&out.stdout).unwrap()
    };

    // A plain PC there is the next method, with a warning about the ambiguity.
    let doc = run(&["--address", "0x2CC87E0"], None);
    assert_eq!(doc["results"][0]["method"], "Next");
    assert!(
        doc["results"][0]["warnings"][0]
            .as_str()
            .unwrap()
            .contains("--return-address")
    );

    let doc = run(&["--return-address", "--address", "0x2CC87E0"], None);
    assert_eq!(doc["results"][0]["method"], "AdvancePhase");
    assert_eq!(doc["results"][0]["offset"], 0x3c);
    assert_eq!(doc["results"][0]["input"]["returnAddress"], true);

    // The envelope sets the default, a frame overrides it, and `moduleOffset`
    // (the name results use) is accepted for `offset`.
    let doc = run(
        &["--frames", "-"],
        Some(json!({
            "returnAddress": true,
            "frames": [
                { "moduleOffset": "0x2cc87e0", "returnAddress": false },
                { "moduleOffset": "0x2cc87e0" }
            ]
        })),
    );
    assert_eq!(doc["results"][0]["method"], "Next");
    assert_eq!(doc["results"][1]["method"], "AdvancePhase");

    // An unknown field is named in the error.
    let out = run_fathom(
        &["symbolicate", "--index", idx_str, "--frames", "-"],
        Some(br#"{"frames":[{"modOffset":"0x10"}]}"#),
    );
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("modOffset"));
}
