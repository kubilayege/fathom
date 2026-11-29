#!/bin/sh
# Library round trip: decompile LIBRARY.dll, recompile the C# as a library of
# the same name, then build TEST.cs once against the original and once against
# the recompiled library and compare what the two programs print.
#
#   library.sh LIBRARY.dll TEST.cs WORK_DIR
#
# The library's references resolve from the .NET 10 reference pack. Needs the
# .NET 10 SDK.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
library=$1; test_source=$2; work=$3
mkdir -p "$work/original" "$work/recompiled"
work=$(cd "$work" && pwd)
name=$(basename "$library" .dll)
sdk_root=$(dotnet --list-sdks | tail -1 | sed 's/.*\[\(.*\)\]$/\1/')
sdk=$(dotnet --list-sdks | tail -1 | sed 's/^\([^ ]*\).*/\1/')
csc="$sdk_root/$sdk/Roslyn/bincore/csc.dll"
ref=$(ls -d "$sdk_root"/../packs/Microsoft.NETCore.App.Ref/*/ref/net10.0 | tail -1)
references() { for f in "$ref"/*.dll; do echo "-r:$f"; done; }

cargo build --release -q -p fathom-csharp --example csdecompile --manifest-path "$here/../Cargo.toml"
"$(cd "$here/../../.." && pwd)/target/release/examples/csdecompile" "$library" "$work/$name.cs" "$ref"
{ references; echo "-nologo -noconfig -nostdlib+ -langversion:latest -nullable:disable -unsafe+ -target:library"
  echo "-nowarn:CS0162,CS0164,CS0168,CS0219 -out:$work/recompiled/$name.dll $work/$name.cs"; } > "$work/library.rsp"
dotnet "$csc" @"$work/library.rsp" > "$work/library.log" 2>&1 || { grep -c "error CS" "$work/library.log"; exit 1; }
cp "$library" "$work/original/$name.dll"
for side in original recompiled; do
  { references; echo "-r:$work/$side/$name.dll -nologo -noconfig -nostdlib+ -target:exe -out:$work/$side/Test.dll $test_source"; } > "$work/test.rsp"
  dotnet "$csc" @"$work/test.rsp" > "$work/$side/test.log" 2>&1
  printf '{"runtimeOptions":{"tfm":"net10.0","framework":{"name":"Microsoft.NETCore.App","version":"10.0.0"}}}\n' > "$work/$side/Test.runtimeconfig.json"
  (cd "$work/$side" && dotnet Test.dll > output.txt 2>&1; echo "exit $?" >> output.txt)
done
if cmp -s "$work/original/output.txt" "$work/recompiled/output.txt"; then
  echo "same output ($(wc -l < "$work/original/output.txt" | tr -d ' ') lines)"
else
  diff "$work/original/output.txt" "$work/recompiled/output.txt" | head -20; exit 1
fi
