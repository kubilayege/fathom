# Binary Inspector

A read-only Rust command-line tool that lists binary sections and disassembles one code section at a time. It accepts single-architecture, 64-bit little-endian Mach-O, ELF, and PE files for AArch64 and x86-64 up to 512 MiB. It reads regular files and emits machine-readable output.

```bash
cargo build --locked --release
target/release/binary-inspector sections ./program
target/release/binary-inspector disasm ./program '__TEXT,__text'
target/release/binary-inspector disasm ./program.elf .text
```

`sections` emits a JSON document with the architecture, entry address, and section names, sizes, and addresses. `disasm` emits one JSON object per line with a section-relative `offset`, virtual `address`, hex `bytes`, `mnemonic`, and `operands`. Use `SEGMENT,SECTION` to disambiguate a Mach-O section name. The decoder sweeps the selected executable section in address order. It emits `.byte` records for undecodable bytes, including trailing partial AArch64 instructions. Add `--max-bytes N` after the section to disassemble a prefix, with a positive multiple of four for AArch64.

## ARM64 ELF pseudocode

`functions FILE` lists defined executable ELF function symbols. `decompile FILE ADDRESS` takes a virtual address. `decompile-offset FILE OFFSET NAME [RETURN_TYPE] [--length N] [--il2cpp-metadata FILE]` maps a file offset to an executable section and uses the supplied method name. Supply `--length` when the matching method metadata gives the byte extent. Addresses, offsets and lengths accept decimal or `0x` hex.

With the matching IL2CPP v31 metadata and a known method length, `decompile-offset` adds `resolvedCalls` when supported ARM64 interface dispatch can be identified. Each record gives the virtual address of the call and its entry block, plus the declared interface, member name, and slot. `directArgumentCount` is present when the metadata arity and native register setup agree on zero or one managed arguments before the hidden `MethodInfo` pointer.

`resolvedSwitch` is emitted for the supported two-case state transition layout when the bounded method proof covers both state writes, interface calls, optional result store, the default exit and a verified non-returning null handler. It supplies a state field offset and cases for readable rendering. The `code` field retains native pseudocode.

Single-method output can also include `integerParameters`, which maps ARM64 input registers such as `x0` to the corresponding parameter names in the raw pseudocode. The bindings come from the recovered prototype's storage.

```sh
target/release/binary-inspector functions libexample.so
target/release/binary-inspector decompile libexample.so 0x102c4
target/release/binary-inspector decompile-map libil2cpp.so methods.tsv > methods.jsonl
```

`decompile-map` accepts the Sonar method table, one tab-separated row per file offset, name, target flag (1 to recover or 0 for naming), and byte length (0 if unknown). The output uses the same image for the selected methods and records either pseudocode or a per-method failure in JSON Lines. The [Ghidra decompiler Rust port](https://crates.io/crates/ghidra-decompiler) handles pseudocode recovery. ELF inputs are read as data.

An optional fifth column supplies a fully qualified `RETURN_TYPE` for a selected method or named callee. The supported values are `UnityEngine.Vector2`, `UnityEngine.Vector3`, `UnityEngine.Vector4`, `UnityEngine.Quaternion`, `UnityEngine.Rect`, and `UnityEngine.Color`. Supply the type only when the method metadata confirms it. Omit the column or leave it empty to infer the return type.

Batch workers release transient analysis storage between methods and run in supervised processes with a 30-second method budget. On macOS and Linux, supervision also monitors per-worker and aggregate memory. Verified ARM64 tail transfers and calls to proven non-returning helpers stop analysis at the correct boundary.

Use `decompile-map FILE METHODS.tsv --il2cpp-metadata FILE` with matching IL2CPP metadata to include Readable proof facts. Successful rows can include observed `integerParameters`, verified `resolvedCalls`, and a `resolvedSwitch` when the entire switch shape is proven. Each worker resolves metadata and relocations once for the union of its candidate call sites. The output still includes the original `code`.

## Benchmark

The benchmark builds two synthetic ARM64 Mach-O executables from generated C with `clang -O2`. It disassembles all of `__TEXT,__text` with the Rust CLI and Xcode's `llvm-objdump`. Use `--binary /path/to/lib.so` to benchmark an existing ARM64 ELF library instead. All tools process the first 512 KiB of its executable `.text` section or the entire section when smaller. The report includes the measured and full section sizes. When given a Ghidra launcher, the runner imports the binary in a new read-only headless project with auto-analysis disabled. The Java adapter uses Ghidra's `PseudoDisassembler` to decode the same range and prints addresses, bytes, mnemonics, and operands.

Every timed sample must produce one decoded four-byte instruction at every address in the section. The harness compares all bytes with LLVM's output, checks the Rust offsets, and rejects undecoded records. Each engine renders assembly with its own operand formatting and mnemonic aliases. The validated result measures instruction coverage and byte agreement.

The clock spans each fresh tool process from launch through output capture. One untimed parity pass warms the filesystem caches, and Rust and LLVM alternate launch order. Validation runs after the timer stops. Ghidra's measured time includes JVM and application launch, project import, and script execution. This measures a standalone section-disassembly workflow. The `p95` is calculated by nearest rank.

Measured on November 24, 2026 on an Apple M5 with 24 GiB of memory and macOS 26.5.1. The run used Rust 1.96.0, Apple LLVM 21.0.0, and Ghidra 12.2 with Oracle JDK 25.0.5.1. Rust and LLVM each ran 21 times per fixture. Ghidra ran 7 times per fixture.

| Fixture | Instructions | Rust median / p95 | LLVM median / p95 | Ghidra headless median / p95 |
| --- | ---: | ---: | ---: | ---: |
| Small | 413 | 4.24 / 5.75 ms | 4.50 / 7.72 ms | 4,416.36 / 6,193.74 ms |
| Large | 104,302 | 87.87 / 102.51 ms | 119.66 / 147.46 ms | 5,473.78 / 7,556.33 ms |

The Rust CLI used 27% less wall time than LLVM at the median on the larger fixture. The comparison with Ghidra covers a single use case with a fresh process and project for every sample. The [raw results](bench/results.json) include every timing sample, fixture checksums, and tool versions.

Run on macOS with Xcode command-line tools and Python 3.9 or newer.

```bash
cargo build --locked --release
python3 bench/benchmark.py --output /tmp/binary-inspector-results.json
```

Add Ghidra 12.2 and its JDK 25 for the headless comparison.

```bash
JAVA_HOME=/path/to/jdk-25/Contents/Home python3 bench/benchmark.py \
  --ghidra /path/to/ghidra/support/analyzeHeadless \
  --output /tmp/binary-inspector-results.json
```
