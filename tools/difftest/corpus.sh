#!/usr/bin/env bash
# Runs difftest on every game a tools/corpus/run.sh run lifted.
#
# Usage: corpus.sh OUT_ROOT
#
# Environment variables:
#   FATHOM_CORPUS  Corpus root (default: ~/.cache/fathom/corpus)
#   DIFFTEST_BIN   The release binary (default: target/release/difftest here)
#   UNICORN_LIB    Unicorn's dynamic library
#   GAMES          Optional space-separated filter of package names
#   JOBS, SEEDS    Default: all cores but one, and 32 (up to 256 where
#                  branches are left to reach)
#                  (4 seeds missed 23 methods that differ)
set -euo pipefail

HERE=$(cd "$(dirname "$0")" && pwd)
OUT_ROOT=${1:?usage: corpus.sh OUT_ROOT}
FATHOM_CORPUS=${FATHOM_CORPUS:-"$HOME/.cache/fathom/corpus"}
BIN=${DIFFTEST_BIN:-"$HERE/target/release/difftest"}
CORES=$(getconf _NPROCESSORS_ONLN)
: "${UNICORN_LIB:?set UNICORN_LIB to libunicorn (see README.md)}"
export UNICORN_LIB

for dir in "$OUT_ROOT"/corpus*/*/; do
  dir=${dir%/}
  game=$(basename "$dir")
  group=$(basename "$(dirname "$dir")")
  if [ -n "${GAMES:-}" ]; then
    case " $GAMES " in *" $game "*) ;; *) continue ;; esac
  fi
  in_dir="$FATHOM_CORPUS/$group/$game/in"
  "$BIN" "$in_dir/lib/arm64-v8a/libil2cpp.so" \
    "$in_dir/assets/bin/Data/Managed/Metadata/global-metadata.dat" \
    "$dir/lift/dll" Assembly-CSharp \
    --seeds "${SEEDS:-32}" --jobs "${JOBS:-$((CORES > 1 ? CORES - 1 : 1))}" \
    > "$dir/difftest.txt" 2>&1 || true
  echo "== $game: $(tail -1 "$dir/difftest.txt")"
  grep '^differs' "$dir/difftest.txt" || true
done
