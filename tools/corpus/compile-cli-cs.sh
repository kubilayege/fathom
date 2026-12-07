#!/bin/sh
# compile-cli-cs.sh FATHOM_OUT ASSEMBLY DLL_DIR [UNITY_CONTENTS]: compile the
# per-type C# files `fathom decompile --csharp` wrote for ASSEMBLY
# (FATHOM_OUT/cs/ASSEMBLY/*.cs) together, as one assembly, with Roslyn.
#
# A body that did not lift is a comment (why, then its pseudocode), which
# does not compile in a method that returns a value; so is a `throw null`
# lifted code needs only to end a path after code that never returns. Each
# gets its `throw null;` back first, in a copy under FATHOM_OUT/build.
# DLL_DIR holds the build's other assemblies (il2cs writes them to
# OUT_DIR/dll; tools/corpus/run.sh to <game>/lift/dll). The references are
# the ones compile-il2cs.sh uses.
set -eu
out=$1
name=$2
dlls=$(cd "$3" && pwd)
unity=${4:-${UNITY_CONTENTS:-/Applications/Unity/Hub/Editor/6000.0.68f1/Unity.app/Contents}}
build="$out/build/$name"
rm -rf "$build"
mkdir -p "$build/cs" "$build/dll"
for f in "$out/cs/$name"/*.cs; do
  perl -pe 's{^(\s*)// fathom: not lifted: .*$}{$&\n$1throw null;}; s{^(\s*)// fathom: not reached \(the code before it never returns\)$}{$1throw null;}' \
    "$f" > "$build/cs/$(basename "$f")"
done
# compile-il2cs.sh takes one file; the copies go in through a response file.
for f in "$dlls"/*.dll; do ln -sf "$f" "$build/dll/"; done
sdk_root=$(dotnet --list-sdks | tail -1 | sed 's/.*\[\(.*\)\]$/\1/')
sdk=$(dotnet --list-sdks | tail -1 | sed 's/^\([^ ]*\).*/\1/')
csc="$sdk_root/$sdk/Roslyn/bincore/csc.dll"
{
  api="$unity/UnityReferenceAssemblies/unity-4.8-api"
  for f in "$api"/*.dll "$api"/Facades/*.dll; do echo "-r:$f"; done
  for f in "$unity"/Managed/UnityEngine/*.dll; do echo "-r:$f"; done
  for f in "$build"/dll/*.dll; do
    b=$(basename "$f" .dll)
    [ "$b" = "$name" ] && continue
    [ "$b" = "__Generated" ] && continue
    [ -e "$api/$b.dll" ] && continue
    [ -e "$api/Facades/$b.dll" ] && continue
    [ -e "$unity/Managed/UnityEngine/$b.dll" ] && continue
    echo "-r:$f"
  done
  echo "-nologo -noconfig -nostdlib+ -langversion:latest -nullable:disable -unsafe+ -target:library"
  echo "-nowarn:CS0162,CS0164,CS0168,CS0219,CS0414,CS0649,CS0169,CS0067,CS1701,CS1702 -out:$build/$name.dll"
  for f in "$build"/cs/*.cs; do echo "\"$f\""; done
} > "$build/$name.rsp"
count=$(ls "$build"/cs/*.cs | wc -l | tr -d ' ')
if dotnet "$csc" @"$build/$name.rsp" > "$build/$name.log" 2>&1; then
  echo "compiled $name from $count files"
else
  echo "$name: $(grep -c 'error CS' "$build/$name.log") errors in $count files"
  grep 'error CS' "$build/$name.log" | sed 's/.*error \(CS[0-9]*\).*/\1/' | sort | uniq -c | sort -rn | head -8
fi
