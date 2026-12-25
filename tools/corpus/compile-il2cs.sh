#!/bin/sh
# compile-il2cs.sh OUT_DIR NAME [UNITY_CONTENTS]: compile OUT_DIR/cs/NAME.cs.
# With a Unity editor's Contents folder (argument 3 or $UNITY_CONTENTS), the
# engine and the base library come from its reference assemblies and only the
# other assemblies from OUT_DIR/dll; without one, every reference comes from
# OUT_DIR/dll.
set -eu
out=$1
name=$2
unity=${3:-${UNITY_CONTENTS:-}}
sdk_root=$(dotnet --list-sdks | tail -1 | sed 's/.*\[\(.*\)\]$/\1/')
sdk=$(dotnet --list-sdks | tail -1 | sed 's/^\([^ ]*\).*/\1/')
csc="$sdk_root/$sdk/Roslyn/bincore/csc.dll"
mkdir -p "$out/build"
{
  if [ -n "$unity" ]; then
    echo "-r:$unity/NetStandard/ref/2.1.0/netstandard.dll"
    # OWN_ENGINE=1: the engine modules come from OUT_DIR/dll (a newer Unity
    # than the editor's), only the base library from the editor.
    for f in "$unity"/NetStandard/compat/2.1.0/shims/netfx/*.dll; do echo "-r:$f"; done
    # In neither profile's reference assemblies, but some packages use it.
    echo "-r:$unity/UnityReferenceAssemblies/unity-4.8-api/System.ComponentModel.DataAnnotations.dll"
    [ -z "${OWN_ENGINE:-}" ] && for f in "$unity"/Managed/UnityEngine/*.dll; do echo "-r:$f"; done
  fi
  for f in "$out"/dll/*.dll; do
    b=$(basename "$f" .dll)
    [ "$b" = "$name" ] && continue
    if [ -n "$unity" ]; then
      case "$b" in mscorlib|netstandard|System|System.*|Mono.*|__Generated) continue;; esac
      [ -z "${OWN_ENGINE:-}" ] && [ -e "$unity/Managed/UnityEngine/$b.dll" ] && continue
    fi
    echo "-r:$f"
  done
  echo "-nologo -noconfig -nostdlib+ -langversion:latest -nullable:disable -unsafe+ -target:library"
  echo "-nowarn:CS0162,CS0164,CS0168,CS0219,CS0414,CS0649,CS0169,CS0067,CS1701,CS1702 -out:$out/build/$name.dll $out/cs/$name.cs"
} > "$out/build/$name.rsp"
if dotnet "$csc" @"$out/build/$name.rsp" > "$out/build/$name.log" 2>&1; then
  echo "compiled $name"
else
  echo "$name: $(grep -c 'error CS' "$out/build/$name.log") errors"
  grep 'error CS' "$out/build/$name.log" | sed 's/.*error \(CS[0-9]*\).*/\1/' | sort | uniq -c | sort -rn | head -8
fi
