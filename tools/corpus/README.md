# Corpus Runner and Bee Colony Fidelity Harness

Tools for lifting, compiling, diffing, and measuring method-level fidelity on
the Android IL2CPP game corpus.

## Corpus layout

Default root: `$FATHOM_CORPUS` (defaults to `~/.cache/fathom/corpus`).

The 18 games are listed in `games.txt` as `<group> <package>`:
- `corpus31`: 11 Unity metadata v31 games (including `com.joygame.beecolony` and `com.joygame.packwars`)
- `corpus39`: 7 Unity metadata v39 games

Each game's extracted APK inputs live under:
```
$FATHOM_CORPUS/<group>/<package>/in/
  lib/arm64-v8a/libil2cpp.so
  assets/bin/Data/Managed/Metadata/global-metadata.dat
```

`populate.sh APK_ROOT` writes these from downloaded APKs
(`APK_ROOT/<package>/*.apk` or `APK_ROOT/<package>/apk/*.apk`).

## Scripts

- `populate.sh APK_ROOT` — (re)builds the inputs above for the games in
  `games.txt`. The APKs decide the game versions, so compare counts only
  between runs whose `in/SHA256SUMS` match. Env vars: `FATHOM_CORPUS`,
  `GAMES`, `FORCE=1` to replace existing files.
- `games.txt` — canonical list of corpus games (`<group> <package>`).
- `run.sh` — lifts `Assembly-CSharp` for every game in `games.txt` and compiles
  it with Roslyn via `compile-il2cs.sh`. `il2cs` runs with
  `FATHOM_CS_MODE=both`: `lift/cs` keeps `throw null` stubs for methods
  that do not lift (what Roslyn compiles and the other tools read), and
  `lift/readable` has their native pseudocode instead. The log line ends
  with the time the pseudocode took.
  - Env vars: `FATHOM_CORPUS`, `UNITY_CONTENTS`, `IL2CS_BIN`, `OUT_ROOT`,
    `GAMES` (optional space-separated filter of packages or groups).
- `compile-il2cs.sh OUT_DIR NAME [UNITY_CONTENTS]` — compiles
  `OUT_DIR/cs/NAME.cs` with Roslyn (`csc.dll`) against Unity reference
  assemblies and `OUT_DIR/dll/*.dll`.
- `compile-cli-cs.sh FATHOM_OUT ASSEMBLY DLL_DIR [UNITY_CONTENTS]` — compiles
  the per-type files `fathom decompile --csharp` wrote for ASSEMBLY
  (`FATHOM_OUT/cs/ASSEMBLY/*.cs`) together with Roslyn, against the same
  references as `compile-il2cs.sh` (DLL_DIR is the build's assemblies, such
  as `<game>/lift/dll` from `run.sh`). Each not-lifted body (a comment) gets a
  `throw null;` back first, in a copy under `FATHOM_OUT/build`.
- `diff-cs.py` — compares lifted `Assembly-CSharp.cs` method bodies against a
  previous snapshot directory (`--corpus`, `--prev`, `--show`, `--list`,
  `--games`).
- `fidelity.sh` — end-to-end Bee Colony (`com.joygame.beecolony` 1.0.4 vs
  `cube-colony` at `1cfb17f0`) per-method fidelity harness:
  1. Exports `cube-colony` at `1cfb17f0` (plus the `Assets/LiveEvents`
     submodule at its gitlink commit) without touching that repo's working tree.
  2. Builds `il2cs` and `csmethods` into `$FIDELITY_WORK/target` (unless
     `IL2CS_BIN` and `CSMETHODS_BIN` are supplied).
  3. Runs `il2cs` to produce stub reference DLLs and lifted `Assembly-CSharp.dll`.
  4. Compiles original `Assembly-CSharp.dll` with Roslyn (`-optimize+`,
     `-langversion:9.0`, Android/IL2CPP player defines).
  5. Decompiles every method with an IL body on both sides via `csmethods`
     (`crates/csharp/examples/csmethods.rs`, using `BodyWriter::translate`)
     and compares per method after whitespace and generated-local normalization.
  6. Writes `$FIDELITY_WORK/{fidelity.json,summary.txt,diffs/*.diff}` and
     re-checks `fidelity-triage.json`, flagging any triaged methods whose
     status or lifted body changed.
- `fidelity-packwars.sh` — end-to-end Pack Wars (`com.joygame.packwars` vs
  `pack-wars-io` at `5e603f07`) per-method fidelity harness (same pipeline as
  `fidelity.sh`).
- `bugshapes.py` — corpus-wide lint over every game's lifted
  `Assembly-CSharp.cs` for known miscompile shapes: (a) a zeroed field
  place used as a call receiver before reassignment, (b) a `default` local
  used as a call receiver before assignment, (c) a Boolean flowing into an
  enum, (d) an `async` method that never reads a parameter but reads a
  same-typed `default` local, (e) a shift by 32 or more of a 32-bit value
  (or a 32-bit cast of such a left shift), (f) a `throw null` stub in the
  readable output (`lift/readable`), which must be 0, (g) an ordered or
  `==` comparison with a NaN constant (always false: an integer test of a
  float's bits lifted as a float comparison). Calls on some fieldless
  awaitables (`YieldAwaitable`, `SwitchToThreadPoolAwaitable.Awaiter`) are
  counted separately as benign; `UniTaskVoid.Forget()` on a `default` is
  not, since the lifter passes it the result it was given. Run it at
  every checkpoint; the counts must not increase.
  `uv run tools/corpus/bugshapes.py` (or `python3` with `tree_sitter` and
  `tree_sitter_c_sharp` importable; `--json OUT` for a full report).
- `lostvalues.py OUT_ROOT` — two signs of a value the lifter lost: IL locals
  read before anything set them, and C# locals that read a field for nothing.
  Neither is always a bug, so compare two runs (`--list` names the methods):
  the counts must not increase.
- `../difftest/corpus.sh OUT_ROOT` — runs every game's lifted methods and the
  machine code they came from on the same inputs and compares what they do
  (see `../difftest/README.md`).
- `fidelity-triage.json` — seeded random sample of `differs` methods triaged as
  `equivalent`, `wrong`, or `unclear` with one-line reasons, root-cause groups,
  and normalized lifted body hashes.

## Quick start

```sh
# Fill the corpus from downloaded APKs
tools/corpus/populate.sh /path/to/games

# Lift and compile one game
IL2CS_BIN=./target/release/examples/il2cs GAMES=com.joygame.beecolony tools/corpus/run.sh

# Run the Bee Colony fidelity harness end to end
tools/corpus/fidelity.sh
```
