#!/usr/bin/env bash
# Fills the corpus from downloaded APKs: for every game in games.txt, takes
# libil2cpp.so (arm64-v8a) and global-metadata.dat out of its APKs.
#
# Usage: populate.sh APK_ROOT
#   APK_ROOT holds <package>/*.apk or <package>/apk/*.apk (base and splits).
#
# Environment variables:
#   FATHOM_CORPUS   Corpus root to write (default: ~/.cache/fathom/corpus)
#   GAMES           Optional space-separated filter of package names or groups
#   FORCE           Set to 1 to replace files that are already there
#
# The APKs decide the game versions, so counts are comparable only between
# runs over the same files; each game's hashes are in in/SHA256SUMS.
set -euo pipefail

SCRIPT_DIR=$(cd "$(dirname "$0")" && pwd)
APK_ROOT=${1:?usage: populate.sh APK_ROOT}
FATHOM_CORPUS=${FATHOM_CORPUS:-"$HOME/.cache/fathom/corpus"}
LIBRARY=lib/arm64-v8a/libil2cpp.so
METADATA=assets/bin/Data/Managed/Metadata/global-metadata.dat

missing=0
while read -r grp pkg _rest; do
  case "$grp" in ''|\#*) continue ;; esac
  if [ -n "${GAMES:-}" ]; then
    case " $GAMES " in *" $pkg "*|*" $grp "*) ;; *) continue ;; esac
  fi
  in_dir="$FATHOM_CORPUS/$grp/$pkg/in"
  if [ -z "${FORCE:-}" ] && [ -f "$in_dir/$LIBRARY" ] && [ -f "$in_dir/$METADATA" ]; then
    echo "== $pkg ($grp): already there"
    continue
  fi
  found=0
  for member in "$LIBRARY" "$METADATA"; do
    for apk in "$APK_ROOT/$pkg"/*.apk "$APK_ROOT/$pkg"/apk/*.apk; do
      [ -f "$apk" ] || continue
      unzip -Z1 "$apk" "$member" >/dev/null 2>&1 || continue
      mkdir -p "$in_dir/$(dirname "$member")"
      unzip -p "$apk" "$member" > "$in_dir/$member.part"
      mv "$in_dir/$member.part" "$in_dir/$member"
      found=$((found + 1))
      break
    done
  done
  if [ "$found" -ne 2 ]; then
    echo "== $pkg ($grp): MISSING (no arm64 library or metadata under $APK_ROOT/$pkg)" >&2
    missing=$((missing + 1))
    continue
  fi
  (cd "$in_dir" && shasum -a 256 "$LIBRARY" "$METADATA" > SHA256SUMS)
  echo "== $pkg ($grp): ready"
done < "$SCRIPT_DIR/games.txt"
[ "$missing" -eq 0 ]
