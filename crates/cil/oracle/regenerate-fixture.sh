#!/bin/sh
# Rebuilds tests/fixture/Fixture.dll and its expected dump. The expected dump is
# printed by this oracle (System.Reflection.Metadata), not by fathom-cil, so the
# checked-in test compares the Rust reader against an independent reader.
# Needs the .NET 10 SDK.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
dotnet build "$here/Oracle.csproj" -c Release -o "$build/oracle" -nologo -v q
dotnet build "$here/../tests/fixture/Fixture.csproj" -c Release -o "$build/fixture" -nologo -v q
cp "$build/fixture/Fixture.dll" "$here/../tests/fixture/Fixture.dll"
"$build/oracle/Oracle" "$here/../tests/fixture/Fixture.dll" > "$here/../tests/fixture/Fixture.expected.txt"
echo "wrote tests/fixture/Fixture.dll and Fixture.expected.txt"
