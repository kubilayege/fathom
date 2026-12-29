# Fathom

A command-line decompiler for Unity IL2CPP games. Point it at an APK and it writes the game's own code as C#, lifted from the machine code, with readable pseudocode for the methods that do not lift. With `--pseudocode` it writes pseudocode for every method instead, with managed names for methods, fields, enum values and arguments. It is one self-contained Rust binary: it reads the APK, builds the method and type index from `global-metadata.dat` and `libil2cpp.so` itself, decompiles with the [Ghidra decompiler Rust port](https://crates.io/crates/ghidra-decompiler), and formats the result. It needs no Cpp2IL, Il2CppDumper, Ghidra or Java.

Download the binary for Windows, macOS or Linux from [Releases](https://github.com/kubilayege/fathom/releases) and unpack it, or build it:

```sh
cargo install --locked --path .
```

Then:

```sh
fathom decompile game.apk split_config.arm64_v8a.apk -o out
```

The macOS binary is not signed. If macOS blocks a downloaded one, run `xattr -d com.apple.quarantine fathom`. The install from source adds two commands with the same program behind them: `fathom`, and `binary-inspector` for tools that call it by its older name.

## Decompile a game

```sh
fathom info INPUT...                       # what the build holds and what would be decompiled
fathom decompile INPUT... -o out           # the studio's own code as C#, one file per type
fathom decompile INPUT... -m Bee.Tick      # print the matching methods instead
fathom decompile INPUT... --pseudocode -o out  # pseudocode, one listing per type
fathom methods INPUT... [--json]           # address, length, type, method and signature
fathom types INPUT... --json               # fields with offsets, enum values, base class
fathom diff OLD NEW                        # what changed between two builds (see "Compare two builds")
fathom symbol-index INPUT... -o build.json # reusable versioned method index for crash symbolication
fathom symbolicate --index build.json --address 0x2CC87A0
```

`INPUT` is any of:

- an Android APK, an Android App Bundle (`.aab`), or the base APK plus the `arm64-v8a` / `armeabi-v7a` split of a split install
- a folder that holds those APKs, or an XAPK or APKS bundle of them
- an iOS `.ipa` archive, an `.xcarchive`, an extracted `.app` bundle, or `UnityFramework` together with `global-metadata.dat`
- `libil2cpp.so` (ARM64 or `armeabi-v7a`) together with its `global-metadata.dat`, or a folder with both

`decompile` writes into the output folder (`<input name>.fathom` when `-o` is absent). "C# output" below says what is in it. With `--pseudocode` it is:

| Path | Contents |
| --- | --- |
| `code/<Assembly>/<Type>.c` | The type's fields with their offsets, then each method's pseudocode under a `/* address  Type.Method  length */` line |
| `methods.jsonl` | One JSON row per native body: `address`, `fileOffset`, `length`, `assembly`, `type`, `method`, `signature`, `symbol`, `code` or `error`, and `sharedWith` for methods compiled into the same bytes |
| `summary.json` | Inputs, selected assemblies, counts and stage timings |

It refuses to write into a folder that has other content and replaces the `code` or `cs` folder of an earlier run.

### Selection

Without options, `decompile`, `methods` and `types` take the studio's own code. That is every assembly except the runtime and the engine (`mscorlib`, `System.*`, `UnityEngine.*`, `Unity.*` and similar) and assemblies named after a known SDK, minus types in a known library namespace such as `Spine` or `TMPro`. `fathom info` shows the count per assembly.

| Option | Effect |
| --- | --- |
| `-a, --assembly NAME` | Only these assemblies, every type in them |
| `-t, --type NAME` | Only these types by full name, such as `Game.Colony.Bee` |
| `-m, --method NAME` | Only these methods, as `Method` or `Type.Method`, with or without the namespace |
| `--all` | Every assembly and namespace |
| `--dlls` | Also write the rebuilt .NET assemblies under `dll` |
| `--pseudocode` | Pseudocode for every method instead of C# |
| `--raw` | With `--pseudocode`: keep the unformatted pseudocode in `methods.jsonl` as `raw` |
| `--evidence` | With `--pseudocode`: keep line-to-instruction anchors, control flow and proven interface calls |
| `--json` | `info`, `methods`, `types`: JSON Lines |
| `-q, --quiet` | No progress on stderr |

Filters repeat, and `*` in a name matches any text. A method on a generic type or a generic method has one body per instantiation the build compiled. Each is listed with its type arguments.

### What the pseudocode names

- **Methods.** Every call to a method the index knows reads as `Namespace_Type__Method`. A name two bodies would share ends in the body's address.
- **Fields.** `this->_speed` for instance fields of the method's class and its base classes, when the field is a scalar, a reference or an enum. Struct-typed fields and fields of generic classes stay as offsets.
- **Enum values and floats.** A constant compared with or stored to an enum field prints as `BeePhase.Prying`. A constant stored to a `float` field prints as `0.38f` when that text round-trips to the same bits.
- **Arguments.** Declared parameter names replace `param_N` for scalars, references and enums, up to the first struct-typed parameter.
- **Interface calls.** A call through an interface slot reads as `receiver.Method(arguments)` when the metadata and the ARM64 argument setup agree.
- **Constants.** A value loaded from a read-only section prints as the value, so a float literal reads `0.9` and not as the address it was loaded from.
- **Exception handlers.** Pseudocode follows normal control flow, so `catch` and `finally` bodies are not in it. When the bytes no path reaches call named methods, the listing ends with a comment that lists them, such as the `Debug.LogError` a `catch` runs. When they call none, and the method's exception table (`.gcc_except_table`) has landing pads and every call and jump out of those bytes goes to the runtime's code (outside the `il2cpp` section), the comment says how many handlers there are and that they call no managed method: a `catch` that swallows the exception, or the entry of a `finally` (a `foreach`'s, say) whose code is shared with the normal path above. A handler that calls code no table names, or makes an indirect call, gets no comment.
- **Runtime helpers and imports.** Stock IL2CPP helpers such as `il2cpp_codegen_object_new` and PLT imports such as `memcpy@plt` are named from machine-code fingerprints and the relocation table.

Each of these comes from a fact checked against the binary. Where the check fails, the listing keeps the decompiler's own text.

### Limits

- Android ARM64 (`lib/arm64-v8a/libil2cpp.so`), Android 32-bit ARM / Thumb-2 (`lib/armeabi-v7a/libil2cpp.so`, used automatically when `arm64-v8a` is absent or passed directly), and iOS ARM64 Mach-O (`UnityFramework` / thin or universal `.ipa` and `.app` bundles, including `LC_DYLD_CHAINED_FIXUPS` and `LC_DYLD_INFO_ONLY`). x86/x86_64 builds are rejected with a message that says so.
- IL2CPP metadata versions 24 (24.0–24.5, Unity 2019–2020.1), 27 (27.0–27.2, Unity 2020.2–2021.1), 29 (29.0–29.1, Unity 2021.3–2022.2), 31 (Unity 2022.3 and 6000.0), 39 (Unity 6000.1 and later), and 107 (Unity 6000.5, checked on one game). Other versions are rejected with their version number. On v24/v27, custom attributes are recovered from metadata attribute-type tables and ARM64 `customAttributeGenerators` callbacks (on `armeabi-v7a`, parameterless constructors are recovered from metadata). Inline pseudocode interface-call naming supports v29, v31, v39, and v107 (plus v27 where layouts match).
- ELF relocations: `DT_RELA`, `DT_REL` (ARM32), `DT_RELR` / `DT_ANDROID_RELR` / `SHT_RELR`, and Android `APS2` packed relocations (`DT_ANDROID_RELA` / `DT_ANDROID_REL`).
- The code of an iOS app downloaded from the App Store is encrypted (`LC_ENCRYPTION_INFO_64`), and Fathom does not decrypt it. Its type tables are not encrypted: `decompile` writes every type with its fields and method signatures, without bodies, `--dlls` writes the assemblies, and `summary.json` says `"encrypted": true`. `--pseudocode` has nothing to read there. Field offsets and type sizes are missing.
- An encrypted or obfuscated `global-metadata.dat` is not recovered.
- Mono builds have no `libil2cpp.so` and are out of scope.
- Runtime helpers are named from code fingerprints and, failing that, through the exports of `libil2cpp` they are wrapped by. A helper neither finds stays an unnamed `func_0x…` call.

### Measured

Bee Colony 1.0.4 (Unity 6000.0.68f1, 103 MiB `libil2cpp.so`, 123,130 methods in 105 assemblies), on an Apple M5 with 24 GiB, November 27, 2026:

| Step | Result |
| --- | --- |
| `fathom info`, from the APK folder | 0.34 s |
| `fathom decompile --pseudocode`, default selection, from the APK folder | 6,952 of 6,952 bodies recovered in 12.6 s, 12.7 s and 18.4 s over three runs |
| The same, one method (`-m Game.Colony.Simulation.Bee.AdvancePhase`) | 1.2 s |
| Two full runs compared | `methods.jsonl` byte-identical |

The index agrees with a Cpp2IL dump of the same build on all 118,962 method addresses, on 118,961 of 118,962 method lengths, and on 121,718 of 123,130 signatures as text. Of the rest, 1,000 differ only where Cpp2IL prints `UnityEngine.Object` as `object`, marks by-ref generics with `&`, or keeps one arity digit on generics of ten or more parameters.

For scale, an archived Ghidra 12.1.4 headless run over 5,890 of these methods took 613 s and recovered 5,778 of them. That run started from a method table Cpp2IL had already produced, and the two runs did not cover the same method set, so the times are not a like-for-like benchmark.

To rerun the end-to-end checks on a game of your own:

```sh
FATHOM_GAME=/path/to/apk-folder cargo test --release --test game -- --ignored
```

## C# output

```sh
fathom decompile INPUT... -o out                # the studio's own code as C#, one file per type
fathom decompile INPUT... -m Bee.AdvancePhase   # print the C# of the matching methods
fathom decompile INPUT... -t Game.Colony.Bee    # print the C# files of the matching types
```

`decompile` rebuilds the build's .NET assemblies from `global-metadata.dat` and lifts each selected method's body from its ARM64 code to C#. [crates/il2cpp/README.md](crates/il2cpp/README.md) explains how lifting works and what it models. It needs only the inputs: no Unity install, no reference assemblies and no environment variables. Two runs on the same machine write the same bytes.

A method the lifter does not model keeps its C# signature and gets a body of comments: `// fathom: not lifted: <reason>`, then its native pseudocode in a `/* ... */` block. That is the same text the pseudocode listing has for it. No body in the output is a `throw null` stub. Where lifted code needs a `throw` only to end a path after a call that never returns, the line reads `// fathom: not reached (the code before it never returns)`.

It takes the same selection as the listing (default studio code, `-a`, `-t`, `-m`, `--all`). Lifting is per top-level type: every method of a selected type is lifted, nested types included, so a lambda, a local function or an async or iterator state machine is written back into the method it belongs to. With `-m`, only the types that hold a matching method are lifted. A single method therefore takes a few seconds, not the time of a whole assembly.

Two limits keep one method from holding up a game, and neither depends on how fast the machine is, so a second run gives up on the same methods. A method whose values take more than 400 million steps to work out is not lifted (one method in the 30 games below). A body of more than 6,144 instructions (24 KB) gets neither C# nor pseudocode: the comment says so and names the methods it calls. Only the last resorts go by the clock: the pseudocode of one method is stopped after 30 seconds, or after 600 beside C#.

30 games outside the 18 of [docs/LIFT_STATUS.md](docs/LIFT_STATUS.md), each with at most 20,000 studio methods, all finish: 17 seconds to 3.8 minutes, a median of 88 seconds, and at most 8.1 GB at the peak, on the M5 above. 93.4% of their 252,313 methods lift, which is 71.2% of the bytes of their code, since long methods fail more often.

| Path | Contents |
| --- | --- |
| `cs/<Assembly>/<Namespace.Type>.cs` | One top-level type per file, with its nested types inside it. Each file has the `#define` lines the assembly needs, the `using` directives this file needs, then the type in its namespace: attributes, fields, properties, events and methods. File names follow the listing's rules (`<`, `>` and the like become `_`, and `~2` keeps two names apart on a case-insensitive file system). |
| `cs/<Assembly>/__FathomRuntime.cs` | A small helper class that code reading static field data calls, when the assembly needs it |
| `methods.jsonl` | One JSON row per method with a body: `assembly`, `type`, `method`, `signature`, `token`, and `address`, `fileOffset` and `length` when it has a native body of its own. Then `file` and `line` (the first line of its member, from 1: its first attribute or, without one, its declaration), `inside` for a method written inside another's member (that method's token), and `csharp`: `lifted` or `not_lifted`. A method that is not lifted also has `reason` and `pseudocode` (whether its pseudocode is shown). |
| `summary.json` | Inputs, `"language": "csharp"`, the assemblies, counts (`types` for files, `methods`, `lifted`, `notLifted`, `pseudocode`), `reasons` (each not-lifted reason's first 60 characters with its count), and the stage timings in `seconds` (`index`, `lift`, `csharp`, `pseudocode`, `write`, `total`) |

A lambda, local function or state machine method that lifted is written inside the method that makes it, so its row has no `line` but has `inside`. When that method's body is not C# (its pseudocode is shown instead), the lambda or local function is written as a method of its own class with its C# body, and the state machine as its class, so every lifted body is in the output once. With `-m` or `-t` and no `-o`, the C# is printed instead. For `-m` that is the member (method, property or event) each match is written in, and for `-t` the whole files. With `-m` and `-o`, the files of the types holding the matches are written, and `methods.jsonl` has rows only for the matches.

The files of an assembly compile together once each not-lifted body gets a `throw null;` back. `tools/corpus/compile-cli-cs.sh` does that and runs Roslyn against Unity 6000.0's reference assemblies and the build's other assemblies. Bee Colony's `Assembly-CSharp` (680 files) compiles with no errors.

Compiling does not show that the code is right, so [tools/difftest](tools/difftest/README.md) runs a method's ARM64 code and its lifted code on the same inputs and compares the calls, memory, results and exceptions. Over `Assembly-CSharp` of the 18 corpus games (December 27, 2026, 32 to 256 runs per method), 109,855 of 115,221 methods behaved the same, 15 differed and 1,973 could not be compared. In the other 3,378 nothing differed either, but the inputs reached less than half of the code. Of the 3,926 with exception handlers, run with each call throwing in turn, 3,814 behaved the same and 2 differed. [docs/LIFT_STATUS.md](docs/LIFT_STATUS.md) lists each difference and what is known of it.

### What "not lifted" means

The lifter reads a method's ARM64 code back as typed IL. Where it meets something it does not model, it stops for that method instead of guessing, and the method falls back to pseudocode. The reason is in the comment, in `methods.jsonl` and, counted, in `summary.json`. The most common reasons are inlined base-library code that uses private fields of another assembly, loads and stores through addresses the lifter cannot type, structs whose bytes are merged or packed, and exception handlers. Three other cases say so in their reason:

- `the C# writer cannot write it: ...`: the body lifted, but the C# writer has no C# for a shape in it.
- `metadata usage encrypted by PairIP`: see Limits.
- `no code: the build never compiled this generic definition`: a generic method or type that the build never instantiated. It has no native code, so it has no pseudocode either.

A lifter failure on one method, a panic included, affects only that method. If the lifter cannot start on a build at all, every method says why and shows its pseudocode, and `summary.json` has `liftError`.

### Limits

- Everything in the listing's Limits applies. The C# writer needs the same metadata versions as the listing.
- In builds protected by Google Play PairIP, the metadata usages a method reads (string literals, classes, fields) are encrypted on disk. Those methods are not lifted and show pseudocode with the usages unnamed. In the first ten games of the corpus this covers 3,559 methods in four games.
- Lifting is the slow part. It runs in parallel on all cores, and which bodies lift is decided per worker thread, so a machine with a different core count can lift a different handful of methods.
- Exception handlers are lifted to `try`/`catch`/`finally` only where their landing pads have a shape the lifter models. Other methods with handlers fall back to pseudocode (`exception handling not supported`).

### Measured

On an Apple M5 with 24 GiB (10 cores), December 5, 2026, from the extracted APKs, default selection (the studio's own code):

| Game | Assemblies | Files | Methods | Lifted | Not lifted (with pseudocode) | Wall time |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Bee Colony 1.0.4 | 6 | 765 | 6,819 | 5,559 (81.5%) | 1,260 (1,260) | 53.2 s, 53.4 s |
| Gift Sort | 284 | 3,622 | 25,322 | 22,868 (90.3%) | 2,454 (2,441) | 171 s |
| Cat Block Jam | 9 | 3,075 | 32,996 | 31,864 (96.6%) | 1,132 (1,126) | 508 s |

Lifting takes most of the time: 43 s of Bee Colony's 53 s, and 471 s of Cat Block Jam's 508 s. Writing the C# takes 2 to 10 s and the pseudocode for the methods that do not lift 8 to 29 s. Bee Colony's default selection includes PrimeTween, whose struct-heavy code accounts for 750 of its 1,260 methods that do not lift. Its `Assembly-CSharp` alone (`-a Assembly-CSharp`) lifts 4,549 of 5,007 methods (90.9%).

A single method (`-m`) takes 2.9 s for `Game.Colony.Simulation.Bee.AdvancePhase` in Bee Colony, and 1.7 s and 3.6 s for one method each in Gift Sort and Cat Block Jam. Two runs write byte-identical `cs` folders and `methods.jsonl`: checked for Bee Colony's default selection, and for the `Assembly-CSharp` of Bee Colony and Pile Pop. For `Assembly-CSharp`, the lifter's counts equal those of `tools/corpus/run.sh` on the same game. `FATHOM_GAME=... cargo test --release --test game -- --ignored` checks this, and passes on Bee Colony (version 31) and Pile Pop (version 39, PairIP).

## Compare two builds

```sh
fathom diff old.apk new.apk                # the changed methods, as C#
fathom diff old.apk new.apk --stat         # only their names
fathom diff old.apk new.apk --json         # one JSON row per difference
fathom diff old.apk new.apk -t Game.Shop   # one type
```

`diff` takes two builds of one game, each any `INPUT` above that is one path. It compares the selected types (the same `-a`, `-t`, `-m` and `--all` as `decompile`) and prints the types and methods that were added (`A`), removed (`D`) or changed (`M`), with the fields and the C# as a line diff.

Methods whose machine code is the same once the addresses in it are replaced by what they point to did not change. That is most of them, and only the rest are lifted, in both builds. A method that was compiled differently from the same C# (a field that moved, another register) is not reported. The names of locals, lambdas and state machines are matched first, so a new local does not rename the others in the diff.

Limits:

- Only ARM64 code is recognised as the same. In an `armeabi-v7a` build every method is lifted, which takes as long as decompiling both builds.
- Methods are matched by type, name and signature. A renamed method shows as one removed and one added, and names an obfuscator changes in each build match nothing.
- Methods that do not lift are compared as pseudocode, which can differ for reasons the source does not have.
- When two fields of a type trade places, its own methods are compared as C#. Code of other types that reads them has the same machine code and is not reported.

## Crash symbolication

Build a reusable, versioned (`schemaVersion: 1`) IL2CPP method index once at build time, then resolve single or batched crash addresses deterministically without re-parsing the binary:

```sh
# Build once at build time (Android APK/AAB or iOS IPA/.app/.xcarchive)
fathom symbol-index game.aab -o build-arm64.json --symbols game-IL2CPP.symbols.zip
fathom symbol-index game.aab --abi armeabi-v7a -o build-arm32.json --symbols game-IL2CPP.symbols.zip
fathom symbol-index Game.app -o build-ios.json --symbols UnityFramework.framework.dSYM

# Single static virtual address (or module offset when preferredImageBase is 0x0)
fathom symbolicate --index build-arm64.json --address 0x2CC87A0

# Runtime PC with ASLR load address (or --slide) and Build ID / UUID verification
fathom symbolicate --index build-ios.json \
  --uuid D40A1B24-21B8-3538-AF58-5A827B4244F4 \
  --module UnityFramework --arch arm64 \
  --load-address 0x104abc000 --address 0x1078dc790

# Caller frames of an iOS or Sentry report hold return addresses
fathom symbolicate --index build-ios.json --load-address 0x104abc000 --return-address --address 0x1078dc790

# Multi-frame batch via stdin or JSON file
fathom symbolicate --index build-arm64.json --frames frames.json
```

### Build identity and verification

Each index records the binary's format (`elf` / `mach-o`), architecture and ABI (`aarch64`/`arm64-v8a`, `arm`/`armeabi-v7a`, `aarch64`/`arm64`), module name (`DT_SONAME` / `LC_ID_DYLIB`), GNU Build ID (`NT_GNU_BUILD_ID`) or Mach-O `LC_UUID`, preferred image base, load segments, and executable code sections.

- Passing `--build-id` (or `--uuid`), `--module`, or `--arch` to `symbolicate` rejects mismatched or unverifiable indexes with a non-zero exit code instead of silently resolving against the wrong build.
- Passing `--symbols` to `symbol-index` verifies the Build ID / UUID match between the binary and the debug symbols before using them.
- If a binary has no GNU Build ID or `LC_UUID`, the index sets `buildId: null`, `buildIdKind: "missing"`, and adds an explicit warning.

### Supported address formats and conversions

Addresses must be `0x`-prefixed hex or non-negative decimal integers. Bare hex without `0x`, negative values, trailing characters, overflow, and conflicting flags (`--load-address` with `--slide`, `--runtime-pc` without an ASLR base/slide, `--offset` with `--slide`) are rejected rather than guessed.

| Input form | Meaning | Conversion to `staticVa` |
| --- | --- | --- |
| `--address ADDR` (default) | Static virtual address (or runtime PC when paired with `--load-address` / `--slide`) | `ADDR` (or ASLR conversion) |
| `--offset ADDR` / `--address-kind module-offset` | Module-relative offset from loaded image base (`imageOffset` / `rel_pc`) | `preferredImageBase + ADDR` |
| `--runtime-pc ADDR` + `--load-address BASE` | Runtime PC with ASLR load base | `preferredImageBase + (ADDR - BASE)` |
| `--runtime-pc ADDR` + `--slide SLIDE` | Runtime PC with ASLR slide / ELF load bias | `ADDR - SLIDE` |
| `--file-offset ADDR` | Raw binary file offset | Mapped through `PT_LOAD` / `LC_SEGMENT_64` (`seg.vmaddr + (ADDR - seg.fileOffset)`) |

In `--frames` input the fields are `address`, `offset` (or `moduleOffset`), `runtimePc` and `fileOffset`.

A caller frame's address is a return address: the instruction after the call. When a method ends in a call that never returns (a null-reference or bounds-check throw), that is already the next method's first instruction. Pass `--return-address`, or set `returnAddress: true` on the frame or the envelope, for every frame except the crashing one in reports that hold raw return addresses (Apple crash reports, Sentry). Fathom then looks up the call itself, and `resolvedAddress` and `offset` describe that. Android tombstones already point at the call. Without the option, an address where one method ends and the next starts resolves to the next method, with a warning.

On binaries with a non-zero `preferredImageBase` (such as static iOS executables at `0x100000000`), passing a small offset with `--address` (static VA) is reported as `out_of_range` instead of guessing it was a module offset. On ARM32 (`armeabi-v7a`), Thumb bit 0 is normalized for lookup and reported in `input.thumbBitSet` and `thumb`.

### Provenance, bounds, confidence, and generic sharing

Every frame result reports `status` (`resolved`, `estimated`, `ambiguous`, `unknown`, `out_of_range`), `matchKind` (`exact_start`, `in_method`, `none`), `confidence` (`exact`, `high`, `medium`, `low`, `ambiguous`, `none`), `estimated`, `evidenceSource`, `boundsSource`, `resolvedAddress`, and `candidates`.

- **Exact bounds (`debug_symbol`)**: When matched ELF `.symtab` `STT_FUNC` sizes are provided via `--symbols`, interior offsets inside `[start, start + st_size)` report `status: "resolved"`, `confidence: "high"`, `estimated: false`; addresses past `start + st_size` fall cleanly into `unknown` gaps.
- **Estimated bounds**: Without exact ELF symbol sizes, `symbol-index` tightens ranges with binary-internal tables where available (`elf_eh_frame` on stripped Android ARM64, `macho_function_starts` on stripped iOS ARM64, `arm_exidx` on stripped Android ARM32, or `dsym_symtab` when a Mach-O `.dSYM` is supplied) before falling back to `il2cpp_next_start_estimate` (the next registered IL2CPP method start). Interior matches using non-exact bounds are always marked `status: "estimated"`, `estimated: true` (`confidence: "medium"` for unwind/function-start/dSYM tables, `"low"` for raw next-IL2CPP-start estimates). Fathom never presents heuristic bounds or decompiled lines as C# source lines.
- **Shared bodies and generics**: Multiple methods sharing an address (ICF), multiple `MethodSpec` instantiations sharing a body (`sharedGenericInstances`), and Unity Full Generic Sharing placeholder bodies (`__Il2CppFullySharedGenericType` / `__Il2CppFullySharedGenericStructType`) report `status: "ambiguous"`, `confidence: "ambiguous"`, and `genericSharing`. Canonical `Object` reference-type generic bodies include `genericSharing: "canonical_object"` with an explicit warning.
- **Limits**: OS/system library symbols (Android `libc`/`libart`, Apple `UIKit`/`Foundation`), inlined C++/managed callees within a function body, C# source file/line mapping, and encrypted `global-metadata.dat` builds are out of scope. On stripped ARM32 builds without `--symbols`, `.ARM.exidx` omits small leaf/veneer functions so post-end gap misattribution remains possible (all such interior hits stay marked `estimated`).

### Independent validation harness

`tools/verify-symbolication.py` cross-checks `fathom symbol-index` and `fathom symbolicate` against independent toolchain symbols (`llvm-nm -S`, `llvm-readelf`, `nm`, `dwarfdump`) across start addresses, interior offsets, post-end gaps, and non-managed native functions inside the `il2cpp` section:

```sh
python3 tools/verify-symbolication.py --fathom ./target/release/fathom android \
  --input /path/to/app.aab --symbols /path/to/IL2CPP.symbols.zip --abi arm64-v8a

python3 tools/verify-symbolication.py --fathom ./target/release/fathom ios \
  --input /path/to/App.app --dsym /path/to/UnityFramework.framework.dSYM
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

With the matching IL2CPP v31 or v39 metadata and a known method length, `decompile-offset` adds `resolvedCalls` when supported ARM64 interface dispatch can be identified. Each record gives the virtual address of the call and its entry block, plus the declared interface, member name, and slot. `directArgumentCount` is present when the metadata arity and native register setup agree on zero or one managed arguments before the hidden `MethodInfo` pointer.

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
