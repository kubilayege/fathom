#!/bin/sh
# IL2CPP round trip: build every TESTS_DIR/*.cs program into one Android
# IL2CPP player with Unity, lift the test assemblies back to C# from the
# ARM64 code, compile that C# with Roslyn for .NET 10, run it, and compare
# what it prints with what the original program prints on .NET 10.
#
#   roundtrip.sh TESTS_DIR WORK_DIR
#
# Needs a Unity 6000.0 editor with Android support (UNITY, default the Hub
# install of 6000.0.68f1) and the .NET 10 SDK. Unity only runs when a test
# changed since the last build.
#
# TESTS_DIR/lib/*.cs are libraries every test references, each its own
# assembly (Fathom.Lib.NAME), so a test can use types IL2CPP inlines across
# an assembly boundary. They are not lifted: the lifted test is compiled and
# run against the original library. A file TESTS_DIR/codegen holding
# OptimizeSize builds with IL2CPP's full generic sharing ("Faster (smaller)
# builds") instead of the default code generation.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
tests=$(cd "$1" && pwd); mkdir -p "$2"; work=$(cd "$2" && pwd)
unity=${UNITY:-/Applications/Unity/Hub/Editor/6000.0.68f1/Unity.app/Contents/MacOS/Unity}
project=$work/project

# The Unity project: one assembly per test and library, all kept by the
# linker.
mkdir -p "$project/Assets/Editor" "$project/Assets/Tests" "$project/ProjectSettings"
cp "$here/Builder.cs" "$project/Assets/Editor/Builder.cs"
echo "m_EditorVersion: 6000.0.68f1" > "$project/ProjectSettings/ProjectVersion.txt"
libs=$(for f in "$tests"/lib/*.cs; do [ -f "$f" ] && basename "$f" .cs; done; true)
refs=$(for l in $libs; do printf '"Fathom.Lib.%s",' "$l"; done)
{ echo "<linker>"
  for f in "$tests"/*.cs; do echo "  <assembly fullname=\"Fathom.Tests.$(basename "$f" .cs)\" preserve=\"all\"/>"; done
  for l in $libs; do echo "  <assembly fullname=\"Fathom.Lib.$l\" preserve=\"all\"/>"; done
  echo "</linker>"; } > "$project/Assets/link.xml"
changed=0
for f in "$tests"/*.cs; do
  name=$(basename "$f" .cs); dir="$project/Assets/Tests/$name"; mkdir -p "$dir"
  if ! cmp -s "$f" "$dir/$name.cs"; then cp "$f" "$dir/$name.cs"; changed=1; fi
  asmdef="{ \"name\": \"Fathom.Tests.$name\", \"references\": [${refs%,}], \"allowUnsafeCode\": true }"
  if [ "$(cat "$dir/Fathom.Tests.$name.asmdef" 2>/dev/null)" != "$asmdef" ]; then echo "$asmdef" > "$dir/Fathom.Tests.$name.asmdef"; changed=1; fi
done
for l in $libs; do
  dir="$project/Assets/Libs/$l"; mkdir -p "$dir"
  if ! cmp -s "$tests/lib/$l.cs" "$dir/$l.cs"; then cp "$tests/lib/$l.cs" "$dir/$l.cs"; changed=1; fi
  echo "{ \"name\": \"Fathom.Lib.$l\", \"allowUnsafeCode\": true }" > "$dir/Fathom.Lib.$l.asmdef"
done
codegen=$(cat "$tests/codegen" 2>/dev/null || true)
if [ "$codegen" != "$(cat "$project/codegen" 2>/dev/null || true)" ]; then echo "$codegen" > "$project/codegen"; changed=1; fi
if [ $changed = 1 ] || [ ! -f "$project/Build/tests.apk" ]; then
  echo "building the IL2CPP player..."
  FATHOM_IL2CPP_CODEGEN=$codegen "$unity" -batchmode -nographics -projectPath "$project" -buildTarget Android \
    -executeMethod Builder.Build -logFile "$work/unity.log" > /dev/null 2>&1 || { grep -E "error|Error" "$work/unity.log" | head; exit 1; }
fi
rm -rf "$work/apk"; mkdir -p "$work/apk"
(cd "$work/apk" && unzip -o -q "$project/Build/tests.apk" lib/arm64-v8a/libil2cpp.so assets/bin/Data/Managed/Metadata/global-metadata.dat)

# Lift.
cargo build --release -q -p fathom-il2cpp --example il2cs --manifest-path "$root/Cargo.toml"
names=$(for f in "$tests"/*.cs; do printf "Fathom.Tests.%s," "$(basename "$f" .cs)"; done)
rm -rf "$work/out"
FATHOM_CS_MODE=compile FATHOM_LIFT=${names%,} "${CARGO_TARGET_DIR:-$root/target}/release/examples/il2cs" "$work/apk/lib/arm64-v8a/libil2cpp.so" \
  "$work/apk/assets/bin/Data/Managed/Metadata/global-metadata.dat" "$work/out" $(echo "${names%,}" | tr ',' ' ') \
  > "$work/lift.log" 2>&1 || { tail -5 "$work/lift.log"; exit 1; }
grep -E "^lifted" "$work/lift.log" || true

sdk_root=$(dotnet --list-sdks | tail -1 | sed 's/.*\[\(.*\)\]$/\1/')
sdk=$(dotnet --list-sdks | tail -1 | sed 's/^\([^ ]*\).*/\1/')
csc="$sdk_root/$sdk/Roslyn/bincore/csc.dll"
ref=$(ls -d "$sdk_root"/../packs/Microsoft.NETCore.App.Ref/*/ref/net10.0 | tail -1)
rm -rf "$work/lib"; mkdir -p "$work/lib"
for l in $libs; do # each library against the ones before it
  { for r in "$ref"/*.dll "$work"/lib/*.dll; do [ -f "$r" ] && echo "-r:$r"; done
    echo "-nologo -noconfig -nostdlib+ -langversion:latest -nullable:disable -unsafe+ -target:library"
    echo "-out:$work/lib/Fathom.Lib.$l.dll $tests/lib/$l.cs"; } > "$work/lib/$l.rsp"
  dotnet "$csc" @"$work/lib/$l.rsp" > "$work/lib/$l.log" 2>&1 || { echo "LIBRARY $l does not build"; exit 1; }
done
run() { # SOURCE OUT_DIR
  mkdir -p "$2"
  for r in "$work"/lib/*.dll; do [ -f "$r" ] && cp "$r" "$2/"; done
  { for r in "$ref"/*.dll "$work"/lib/*.dll; do [ -f "$r" ] && echo "-r:$r"; done
    echo "-nologo -noconfig -nostdlib+ -langversion:latest -nullable:disable -unsafe+ -target:exe -main:Program"
    echo "-nowarn:CS0162,CS0164,CS0168,CS0219,CS0414,CS0649,CS0169,CS0067 -out:$2/test.dll $1"; } > "$2/build.rsp"
  dotnet "$csc" @"$2/build.rsp" > "$2/build.log" 2>&1 || return 2
  printf '{"runtimeOptions":{"tfm":"net10.0","framework":{"name":"Microsoft.NETCore.App","version":"10.0.0"}}}\n' > "$2/test.runtimeconfig.json"
  (cd "$2" && perl -e 'alarm 20; exec @ARGV' dotnet test.dll > output.txt 2>&1; echo "exit $?" >> output.txt)
}
pass=0; total=0
for f in "$tests"/*.cs; do
  name=$(basename "$f" .cs); total=$((total + 1))
  run "$f" "$work/$name/original" || { echo "ORIGINAL $name does not build"; continue; }
  lifted=$(grep -E "^lift .*Fathom.Tests.$name" "$work/lift.log" | head -1)
  if ! run "$work/out/cs/Fathom.Tests.$name.cs" "$work/$name/lifted"; then
    echo "NOBUILD  $name ($(grep -c 'error CS' "$work/$name/lifted/build.log") errors) $(grep -m1 'error CS' "$work/$name/lifted/build.log" | sed 's/.*error //' | cut -c1-120)"
    continue
  fi
  if cmp -s "$work/$name/original/output.txt" "$work/$name/lifted/output.txt"; then
    echo "PASS     $name"; pass=$((pass + 1))
  else
    echo "DIFFER   $name: $(diff "$work/$name/original/output.txt" "$work/$name/lifted/output.txt" | head -3 | tr '\n' ' ' | cut -c1-160)"
  fi
done
echo "$pass of $total pass"
