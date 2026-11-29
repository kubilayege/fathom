# Fathom

A command-line decompiler for Unity IL2CPP games. Point it at an APK and it writes readable ARM64 pseudocode for the game's own methods, with managed names for methods, fields, enum values and arguments. It is one self-contained Rust binary: it reads the APK, builds the method and type index from `global-metadata.dat` and `libil2cpp.so` itself, decompiles with the [Ghidra decompiler Rust port](https://crates.io/crates/ghidra-decompiler), and formats the result. It needs no Cpp2IL, Il2CppDumper, Ghidra or Java.

```sh
cargo install --locked --path .
fathom decompile game.apk split_config.arm64_v8a.apk -o out
```

The install adds two commands with the same program behind them: `fathom`, and `binary-inspector` for tools that call it by its older name.

## Decompile a game

```sh
fathom info INPUT...                       # what the build holds and what would be decompiled
fathom decompile INPUT... -o out           # the studio's own code, one listing per type
fathom decompile INPUT... -m Bee.Tick      # print the matching methods instead
fathom methods INPUT... [--json]           # address, length, type, method and signature
fathom types INPUT... --json               # fields with offsets, enum values, base class
```

`INPUT` is any of:

- an APK, or the base APK plus the `arm64-v8a` split of a split install
- a folder that holds those APKs, or an XAPK or APKS bundle of them
- `libil2cpp.so` together with its `global-metadata.dat`, or a folder with both

`decompile` writes into the output folder (`<input name>.fathom` when `-o` is absent):

| Path | Contents |
| --- | --- |
| `code/<Assembly>/<Type>.c` | The type's fields with their offsets, then each method's pseudocode under a `/* address  Type.Method  length */` line |
| `methods.jsonl` | One JSON row per native body: `address`, `fileOffset`, `length`, `assembly`, `type`, `method`, `signature`, `symbol`, `code` or `error`, and `sharedWith` for methods compiled into the same bytes |
| `summary.json` | Inputs, selected assemblies, counts and stage timings |

It refuses to write into a folder that has other content and replaces the `code` folder of an earlier run.

### Selection

Without options, `decompile`, `methods` and `types` take the studio's own code. That is every assembly except the runtime and the engine (`mscorlib`, `System.*`, `UnityEngine.*`, `Unity.*` and similar) and assemblies named after a known SDK, minus types in a known library namespace such as `Spine` or `TMPro`. `fathom info` shows the count per assembly.

| Option | Effect |
| --- | --- |
| `-a, --assembly NAME` | Only these assemblies, every type in them |
| `-t, --type NAME` | Only these types by full name, such as `Game.Colony.Bee` |
| `-m, --method NAME` | Only these methods, as `Method` or `Type.Method` |
| `--all` | Every assembly and namespace |
| `--raw` | Keep the unformatted pseudocode in `methods.jsonl` as `raw` |
| `--evidence` | Keep line-to-instruction anchors, control flow and proven interface calls |
| `--json` | `info`, `methods`, `types`: JSON Lines |
| `-q, --quiet` | No progress on stderr |

Filters repeat, and `*` in a name matches any text. A method on a generic type or a generic method has one body per instantiation the build compiled. Each is listed with its type arguments.

### What the listing names

- **Methods.** Every call to a method the index knows reads as `Namespace_Type__Method`. A name two bodies would share ends in the body's address.
- **Fields.** `this->_speed` for instance fields of the method's class and its base classes, when the field is a scalar, a reference or an enum. Struct-typed fields and fields of generic classes stay as offsets.
- **Enum values and floats.** A constant compared with or stored to an enum field prints as `BeePhase.Prying`. A constant stored to a `float` field prints as `0.38f` when that text round-trips to the same bits.
- **Arguments.** Declared parameter names replace `param_N` for scalars, references and enums, up to the first struct-typed parameter.
- **Interface calls.** A call through an interface slot reads as `receiver.Method(arguments)` when the metadata and the ARM64 argument setup agree.
- **Constants.** A value loaded from a read-only section prints as the value, so a float literal reads `0.9` and not as the address it was loaded from.
- **Exception handlers.** Pseudocode follows normal control flow, so `catch` and `finally` bodies are not in it. When the bytes no path reaches call named methods, the listing ends with a comment that lists them, such as the `Debug.LogError` a `catch` runs.
- **Runtime helpers and imports.** Stock IL2CPP helpers such as `il2cpp_codegen_object_new` and PLT imports such as `memcpy@plt` are named from machine-code fingerprints and the relocation table.

Each of these comes from a fact checked against the binary. Where the check fails, the listing keeps the decompiler's own text.

### Limits

- ARM64 only (`lib/arm64-v8a/libil2cpp.so`). A build with only 32-bit ARM or x86 libraries is rejected with a message that says so.
- IL2CPP metadata version 31 only (Unity 2022.3 and Unity 6000). Other versions are rejected with their version number.
- Plain `RELA` relocations. `RELR` is read from the file bytes and has not been tried on a real build. Android packed relocations (`DT_ANDROID_RELA`) are rejected.
- An encrypted or obfuscated `global-metadata.dat` is not recovered.
- Mono builds have no `libil2cpp.so` and are out of scope.
- The helper fingerprints were taken from Unity 6000.0.68f1. On other Unity versions a helper that does not match stays an unnamed `func_0x…` call.

### Measured

Bee Colony 1.0.4 (Unity 6000.0.68f1, 103 MiB `libil2cpp.so`, 123,130 methods in 105 assemblies), on an Apple M5 with 24 GiB, November 27, 2026:

| Step | Result |
| --- | --- |
| `fathom info`, from the APK folder | 0.34 s |
| `fathom decompile`, default selection, from the APK folder | 6,952 of 6,952 bodies recovered in 12.6 s, 12.7 s and 18.4 s over three runs |
| The same, one method (`-m Game.Colony.Simulation.Bee.AdvancePhase`) | 1.2 s |
| Two full runs compared | `methods.jsonl` byte-identical |

The index agrees with a Cpp2IL dump of the same build on all 118,962 method addresses, on 118,961 of 118,962 method lengths, and on 121,718 of 123,130 signatures as text. Of the rest, 1,000 differ only where Cpp2IL prints `UnityEngine.Object` as `object`, marks by-ref generics with `&`, or keeps one arity digit on generics of ten or more parameters.

For scale, an archived Ghidra 12.1.4 headless run over 5,890 of these methods took 613 s and recovered 5,778 of them. That run started from a method table Cpp2IL had already produced, and the two runs did not cover the same method set, so the times are not a like-for-like benchmark.

`bench/agents` asks coding agents the same 15 questions about this game over Ghidra's listing and over Fathom's, and grades the answers against the game's source. Its first run exposed three defects in Fathom's output: two are fixed and the third, missing exception handlers, is now flagged in the listing. See [the agent benchmark](bench/agents/README.md) for the results and how to regenerate its report.

To rerun the end-to-end checks on a game of your own:

```sh
FATHOM_GAME=/path/to/apk-folder cargo test --release --test game -- --ignored
```

## Binary-level commands

The same program lists binary sections and disassembles one code section at a time. It accepts single-architecture, 64-bit little-endian Mach-O, ELF, and PE files for AArch64 and x86-64 up to 512 MiB. It reads regular files and emits machine-readable output.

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
