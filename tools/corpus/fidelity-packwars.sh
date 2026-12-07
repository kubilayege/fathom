#!/usr/bin/env bash
# End-to-end Pack Wars fidelity harness:
#   1. Exports pack-wars-io at 5e603f07 (plus Assets/SDK and Assets/Plugins/Shared submodules)
#   2. Builds release il2cs and csmethods (unless IL2CS_BIN / CSMETHODS_BIN are provided)
#   3. Runs il2cs on com.joygame.packwars (stubs for references + lifted Assembly-CSharp)
#   4. Compiles original Assembly-CSharp with Roslyn (-optimize+, -langversion:9.0, player defines)
#   5. Decompiles both DLLs via csmethods and compares per method
#
# Environment variables:
#   FATHOM_CORPUS    Corpus root (default: ~/.cache/fathom/corpus)
#   UNITY_CONTENTS   Unity.app/Contents (default: /Applications/Unity/Hub/Editor/6000.0.68f1/Unity.app/Contents)
#   PACK_WARS        Path to pack-wars-io git repo (default: ~/Joygame/pack-wars-io)
#   PACK_WARS_COMMIT Git commit for the APK build (default: 5e603f07)
#   FIDELITY_WORK    Working/output directory (default: ~/.cache/fathom/work/fidelity-packwars)
#   IL2CS_BIN        Optional prebuilt il2cs binary
#   CSMETHODS_BIN    Optional prebuilt csmethods binary
set -euo pipefail

SCRIPT_DIR=$(cd "$(dirname "$0")" && pwd)
REPO_ROOT=$(cd "$SCRIPT_DIR/../.." && pwd)

FATHOM_CORPUS=${FATHOM_CORPUS:-"$HOME/.cache/fathom/corpus"}
UNITY_CONTENTS=${UNITY_CONTENTS:-"/Applications/Unity/Hub/Editor/6000.0.68f1/Unity.app/Contents"}
PACK_WARS=${PACK_WARS:-"$HOME/Joygame/pack-wars-io"}
PACK_WARS_COMMIT=${PACK_WARS_COMMIT:-"5e603f07"}
FIDELITY_WORK=${FIDELITY_WORK:-"$HOME/.cache/fathom/work/fidelity-packwars"}

IN_DIR="$FATHOM_CORPUS/corpus31/com.joygame.packwars/in"
LIB_SO="$IN_DIR/lib/arm64-v8a/libil2cpp.so"
META_DAT="$IN_DIR/assets/bin/Data/Managed/Metadata/global-metadata.dat"

if [ ! -f "$LIB_SO" ] || [ ! -f "$META_DAT" ]; then
  echo "error: Pack Wars corpus inputs not found under $IN_DIR" >&2
  exit 1
fi
if [ ! -d "$PACK_WARS/.git" ]; then
  echo "error: pack-wars-io git repo not found at $PACK_WARS" >&2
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

# 2. Export pack-wars-io source at PACK_WARS_COMMIT (read-only on repo working tree)
rm -rf "$FIDELITY_WORK/src"
mkdir -p "$FIDELITY_WORK/src"
git -C "$PACK_WARS" archive "$PACK_WARS_COMMIT" | tar -x -C "$FIDELITY_WORK/src"

for sub in Assets/SDK Assets/Plugins/Shared; do
  sub_sha=$(git -C "$PACK_WARS" ls-tree "$PACK_WARS_COMMIT" "$sub" | awk '{print $3}')
  if [ -n "$sub_sha" ] && [ -e "$PACK_WARS/$sub/.git" ]; then
    mkdir -p "$FIDELITY_WORK/src/$sub"
    git -C "$PACK_WARS/$sub" archive "$sub_sha" | tar -x -C "$FIDELITY_WORK/src/$sub"
  fi
done

# 3. Emit stub reference DLLs (without lifting) and lifted Assembly-CSharp
rm -rf "$FIDELITY_WORK/stubs" "$FIDELITY_WORK/lifted"
FATHOM_CS_MODE=compile "$IL2CS_BIN" "$LIB_SO" "$META_DAT" "$FIDELITY_WORK/stubs" Assembly-CSharp > "$FIDELITY_WORK/stubs.log" 2>&1
FATHOM_CS_MODE=compile FATHOM_LIFT=Assembly-CSharp "$IL2CS_BIN" "$LIB_SO" "$META_DAT" "$FIDELITY_WORK/lifted" Assembly-CSharp > "$FIDELITY_WORK/lift.log" 2>&1

# 4. Compile original Assembly-CSharp, decompile both with csmethods, and compare
python3 "$SCRIPT_DIR/fidelity_compare.py" \
  --src "$FIDELITY_WORK/src" \
  --stubs-dll "$FIDELITY_WORK/stubs/dll" \
  --lifted-dll "$FIDELITY_WORK/lifted/dll" \
  --unity "$UNITY_CONTENTS" \
  --csproj "$PACK_WARS/Assembly-CSharp.csproj" \
  --csmethods "$CSMETHODS_BIN" \
  --out "$FIDELITY_WORK" \
  --title "Pack Wars (com.joygame.packwars vs pack-wars-io@$PACK_WARS_COMMIT) Fidelity Summary"
