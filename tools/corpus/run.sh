#!/usr/bin/env bash
# Lifts Assembly-CSharp of the corpus games listed in games.txt and compiles
# each with Roslyn against Unity's reference assemblies.
#
# il2cs writes two C# files per game (FATHOM_CS_MODE=both): lift/cs, where a
# method that does not lift keeps a `throw null` stub (what Roslyn compiles
# and diff-cs.py, bugshapes.py and fidelity.sh read), and lift/readable,
# where it shows its native pseudocode instead (bugshapes.py shape f).
#
# Environment variables:
#   FATHOM_CORPUS   Root containing <group>/<pkg>/in/ (default: ~/.cache/fathom/corpus)
#   UNITY_CONTENTS  Unity.app/Contents path (default: /Applications/Unity/Hub/Editor/6000.0.68f1/Unity.app/Contents)
#   IL2CS_BIN       Path to the release il2cs binary (default: <repo>/target/release/examples/il2cs)
#   OUT_ROOT        Where to write <group>/<pkg>/{lift,lift.log} (default: $FATHOM_CORPUS)
#   GAMES           Optional space-separated filter of package names or groups (e.g. "corpus31" or "com.joygame.beecolony")
set -euo pipefail

SCRIPT_DIR=$(cd "$(dirname "$0")" && pwd)
REPO_ROOT=$(cd "$SCRIPT_DIR/../.." && pwd)

FATHOM_CORPUS=${FATHOM_CORPUS:-"$HOME/.cache/fathom/corpus"}
UNITY_CONTENTS=${UNITY_CONTENTS:-"/Applications/Unity/Hub/Editor/6000.0.68f1/Unity.app/Contents"}
IL2CS_BIN=${IL2CS_BIN:-"$REPO_ROOT/target/release/examples/il2cs"}
OUT_ROOT=${OUT_ROOT:-"$FATHOM_CORPUS"}
GAMES_LIST="$SCRIPT_DIR/games.txt"

if [ ! -x "$IL2CS_BIN" ]; then
  echo "error: il2cs binary not found or not executable at: $IL2CS_BIN" >&2
  echo "build it with: cargo build --release -p fathom-il2cpp --example il2cs" >&2
  exit 1
fi

matches_filter() {
  local grp=$1 pkg=$2
  [ -z "${GAMES:-}" ] && return 0
  for tok in $GAMES; do
    if [ "$tok" = "$pkg" ] || [ "$tok" = "$grp" ]; then
      return 0
    fi
  done
  return 1
}

while read -r grp pkg _rest; do
  [ -z "$grp" ] && continue
  case "$grp" in \#*) continue ;; esac
  matches_filter "$grp" "$pkg" || continue

  in_dir="$FATHOM_CORPUS/$grp/$pkg/in"
  out_dir="$OUT_ROOT/$grp/$pkg"
  if [ ! -d "$in_dir" ]; then
    echo "== $pkg ($grp): MISSING $in_dir"
    continue
  fi

  mkdir -p "$out_dir"
  rm -rf "$out_dir/lift"
  s=$(date +%s)
  FATHOM_CS_MODE=both FATHOM_LIFT=Assembly-CSharp "$IL2CS_BIN" \
    "$in_dir/lib/arm64-v8a/libil2cpp.so" \
    "$in_dir/assets/bin/Data/Managed/Metadata/global-metadata.dat" \
    "$out_dir/lift" Assembly-CSharp > "$out_dir/lift.log" 2>&1 || true
  elapsed=$(( $(date +%s) - s ))
  lifted_line=$(grep '^lifted' "$out_dir/lift.log" || echo "FAILED (see $out_dir/lift.log)")
  pseudocode_line=$(grep '^pseudocode:' "$out_dir/lift.log" || true)
  echo "== $pkg ($grp): $lifted_line in ${elapsed}s${pseudocode_line:+ ($pseudocode_line)}"
  if [ -f "$out_dir/lift/cs/Assembly-CSharp.cs" ]; then
    "$SCRIPT_DIR/compile-il2cs.sh" "$out_dir/lift" Assembly-CSharp "$UNITY_CONTENTS" 2>&1 | head -4
    grep -o "error CS[0-9]*: .*" "$out_dir/lift/build/Assembly-CSharp.log" 2>/dev/null | head -5 || true
  fi
done < "$GAMES_LIST"
