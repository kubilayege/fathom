#!/usr/bin/env bash
# End-to-end Bee Colony fidelity harness:
#   1. Exports cube-colony at 1cfb17f0 (plus Assets/LiveEvents submodule at its gitlink commit)
#   2. Builds release il2cs and csmethods (unless IL2CS_BIN / CSMETHODS_BIN are provided)
#   3. Runs il2cs on com.joygame.beecolony (stubs for references + lifted Assembly-CSharp)
#   4. Compiles original Assembly-CSharp with Roslyn (-optimize+, -langversion:9.0, player defines)
#   5. Decompiles both DLLs via csmethods and compares per method
#   6. Reports headline counts and re-checks tools/corpus/fidelity-triage.json
#
# Environment variables:
#   FATHOM_CORPUS   Corpus root (default: ~/.cache/fathom/corpus)
#   UNITY_CONTENTS  Unity.app/Contents (default: /Applications/Unity/Hub/Editor/6000.0.68f1/Unity.app/Contents)
#   CUBE_COLONY     Path to cube-colony git repo (default: ~/Joygame/cube-colony)
#   CUBE_COMMIT     Git commit for Bee Colony 1.0.4 (default: 1cfb17f0)
#   FIDELITY_WORK   Working/output directory (default: ~/.cache/fathom/work/fidelity)
#   IL2CS_BIN       Optional prebuilt il2cs binary
#   CSMETHODS_BIN   Optional prebuilt csmethods binary
set -euo pipefail

SCRIPT_DIR=$(cd "$(dirname "$0")" && pwd)
REPO_ROOT=$(cd "$SCRIPT_DIR/../.." && pwd)

FATHOM_CORPUS=${FATHOM_CORPUS:-"$HOME/.cache/fathom/corpus"}
UNITY_CONTENTS=${UNITY_CONTENTS:-"/Applications/Unity/Hub/Editor/6000.0.68f1/Unity.app/Contents"}
CUBE_COLONY=${CUBE_COLONY:-"$HOME/Joygame/cube-colony"}
CUBE_COMMIT=${CUBE_COMMIT:-"1cfb17f0"}
FIDELITY_WORK=${FIDELITY_WORK:-"$HOME/.cache/fathom/work/fidelity"}

IN_DIR="$FATHOM_CORPUS/corpus31/com.joygame.beecolony/in"
LIB_SO="$IN_DIR/lib/arm64-v8a/libil2cpp.so"
META_DAT="$IN_DIR/assets/bin/Data/Managed/Metadata/global-metadata.dat"

if [ ! -f "$LIB_SO" ] || [ ! -f "$META_DAT" ]; then
  echo "error: Bee Colony corpus inputs not found under $IN_DIR" >&2
  exit 1
fi
if [ ! -d "$CUBE_COLONY/.git" ]; then
  echo "error: cube-colony git repo not found at $CUBE_COLONY" >&2
  exit 1
fi

mkdir -p "$FIDELITY_WORK"

# 1. Build binaries into FIDELITY_WORK/target unless caller supplied paths
if [ -z "${IL2CS_BIN:-}" ] || [ -z "${CSMETHODS_BIN:-}" ]; then
  CARGO_TARGET_DIR="$FIDELITY_WORK/target" \
    cargo build --manifest-path "$REPO_ROOT/Cargo.toml" --release \
      -p fathom-il2cpp --example il2cs \
      -p fathom-csharp --example csmethods >&2
  IL2CS_BIN=${IL2CS_BIN:-"$FIDELITY_WORK/target/release/examples/il2cs"}
  CSMETHODS_BIN=${CSMETHODS_BIN:-"$FIDELITY_WORK/target/release/examples/csmethods"}
fi

# 2. Export cube-colony source at CUBE_COMMIT (read-only on repo working tree)
rm -rf "$FIDELITY_WORK/src"
mkdir -p "$FIDELITY_WORK/src"
git -C "$CUBE_COLONY" archive "$CUBE_COMMIT" | tar -x -C "$FIDELITY_WORK/src"

sub_sha=$(git -C "$CUBE_COLONY" ls-tree "$CUBE_COMMIT" Assets/LiveEvents | awk '{print $3}')
if [ -n "$sub_sha" ] && [ -e "$CUBE_COLONY/Assets/LiveEvents/.git" ]; then
  mkdir -p "$FIDELITY_WORK/src/Assets/LiveEvents"
  git -C "$CUBE_COLONY/Assets/LiveEvents" archive "$sub_sha" | tar -x -C "$FIDELITY_WORK/src/Assets/LiveEvents"
fi

# 3. Emit stub reference DLLs (without lifting) and lifted Assembly-CSharp
rm -rf "$FIDELITY_WORK/stubs" "$FIDELITY_WORK/lifted"
# (Only the DLLs are compared: the C# keeps its stubs, which is quicker.)
FATHOM_CS_MODE=compile "$IL2CS_BIN" "$LIB_SO" "$META_DAT" "$FIDELITY_WORK/stubs" Assembly-CSharp > "$FIDELITY_WORK/stubs.log" 2>&1
FATHOM_CS_MODE=compile FATHOM_LIFT=Assembly-CSharp "$IL2CS_BIN" "$LIB_SO" "$META_DAT" "$FIDELITY_WORK/lifted" Assembly-CSharp > "$FIDELITY_WORK/lift.log" 2>&1

# 4. Compile original Assembly-CSharp, decompile both with csmethods, compare & check triage
python3 "$SCRIPT_DIR/fidelity_compare.py" \
  --src "$FIDELITY_WORK/src" \
  --stubs-dll "$FIDELITY_WORK/stubs/dll" \
  --lifted-dll "$FIDELITY_WORK/lifted/dll" \
  --unity "$UNITY_CONTENTS" \
  --csproj "$CUBE_COLONY/Assembly-CSharp.csproj" \
  --csmethods "$CSMETHODS_BIN" \
  --out "$FIDELITY_WORK" \
  --triage "$SCRIPT_DIR/fidelity-triage.json"
