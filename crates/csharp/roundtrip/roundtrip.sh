#!/bin/sh
# Round-trip test of the C# backend, the way ILSpy's correctness tests work:
# compile each test program with Roslyn and run it, decompile the binary with
# Fathom, compile the decompiled C# and run it, and compare the two outputs.
#
#   roundtrip.sh TESTS_DIR WORK_DIR
#
# TESTS_DIR holds *.cs programs with a Main method. Needs the .NET 10 SDK.
# Prints one line per test and a summary; details are under WORK_DIR.
set -u
# OPTIMIZE=- tests debug builds, whose IL keeps every local and nop.
optimize=${OPTIMIZE:-+}
here=$(cd "$(dirname "$0")" && pwd)
tests=$(cd "$1" && pwd)
work=$2
mkdir -p "$work"
work=$(cd "$work" && pwd)
sdk=$(dotnet --list-sdks | tail -1 | sed 's/ \[\(.*\)\]$//; s/^\([^ ]*\).*/\1/')
sdk_root=$(dotnet --list-sdks | tail -1 | sed 's/.*\[\(.*\)\]$/\1/')
csc="$sdk_root/$sdk/Roslyn/bincore/csc.dll"
ref=$(ls -d "$sdk_root"/../packs/Microsoft.NETCore.App.Ref/*/ref/net10.0 | tail -1)
refs=$(for f in "$ref"/*.dll; do printf -- '-r:%s ' "$f"; done)

build() { # SOURCE OUT.dll
  dotnet "$csc" -nologo -noconfig -nostdlib+ -langversion:latest -nullable:disable -unsafe+ -optimize$optimize \
    -define:ROSLYN,ROSLYN2,ROSLYN3,ROSLYN4,CS60,CS70,CS71,CS72,CS73,CS80,CS90,CS100,CS110,CS120,OPT,NET40,NETCORE \
    -nowarn:CS0162,CS0168,CS0219,CS0649,CS0169,CS0414,CS8321,CS0618,CS1998,CS0164,CS0659,CS0660,CS0661,CS0108,CS0114 \
    -target:exe $refs -out:"$2" "$1" > "$2.log" 2>&1 || return 1
  printf '{"runtimeOptions":{"tfm":"net10.0","framework":{"name":"Microsoft.NETCore.App","version":"10.0.0"}}}\n' \
    > "${2%.dll}.runtimeconfig.json"
}

run() { # DLL OUT
  dotnet "$1" > "$2" 2>&1
  echo "exit $?" >> "$2"
}

cargo build --release -q -p fathom-csharp --example csdecompile --manifest-path "$here/../Cargo.toml" || exit 1
decompile=$(cd "$here/../../.." && pwd)/target/release/examples/csdecompile

pass=0; total=0
for source in "$tests"/*.cs; do
  name=$(basename "$source" .cs)
  dir="$work/$name"
  mkdir -p "$dir"
  total=$((total + 1))
  if ! build "$source" "$dir/original.dll"; then
    echo "SKIP     $name (the original does not compile)"; total=$((total - 1)); continue
  fi
  run "$dir/original.dll" "$dir/expected.txt"
  "$decompile" "$dir/original.dll" "$dir/decompiled.cs" "$ref" 2> "$dir/decompile.log"
  unsupported=$(head -1 "$dir/decompile.log" | sed 's/.*unsupported \([0-9]*\).*/\1/')
  if ! build "$dir/decompiled.cs" "$dir/decompiled.dll"; then
    errors=$(grep -c "error CS" "$dir/decompiled.dll.log")
    echo "NOBUILD  $name ($errors compile errors, $unsupported unsupported) $(grep -m1 'error CS' "$dir/decompiled.dll.log" | sed 's/.*error //' | cut -c1-110)"
    continue
  fi
  run "$dir/decompiled.dll" "$dir/actual.txt"
  if cmp -s "$dir/expected.txt" "$dir/actual.txt"; then
    echo "PASS     $name ($unsupported unsupported)"; pass=$((pass + 1))
  else
    echo "DIFFER   $name ($unsupported unsupported) $(diff "$dir/expected.txt" "$dir/actual.txt" | grep -m1 '^[<>]' | cut -c1-100)"
  fi
done
echo "$pass of $total pass"
