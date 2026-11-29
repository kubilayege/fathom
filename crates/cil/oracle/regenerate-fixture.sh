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
dotnet build "$here/../tests/consumer/Consumer.csproj" -c Release -o "$build/consumer" -nologo -v q
dotnet build "$here/ilspy/IlSpyOracle.csproj" -c Release -o "$build/ilspy" -nologo -v q
cp "$build/fixture/Fixture.dll" "$here/../tests/fixture/Fixture.dll"
cp "$build/consumer/Consumer.dll" "$here/../tests/consumer/Consumer.dll"
"$build/oracle/Oracle" "$here/../tests/fixture/Fixture.dll" > "$here/../tests/fixture/Fixture.expected.txt"
# The universe test loads Fixture.dll and Consumer.dll and nothing else, so
# references to the .NET libraries stay unresolved on both sides.
printf '%s\n%s\n' "$here/../tests/fixture/Fixture.dll" "$here/../tests/consumer/Consumer.dll" > "$build/list.txt"
"$build/ilspy/IlSpyOracle" "$build/list.txt" "$build/resolved"
cp "$build/resolved/0.txt" "$here/../tests/fixture/Fixture.resolved.txt"
cp "$build/resolved/1.txt" "$here/../tests/consumer/Consumer.resolved.txt"
echo "wrote the fixtures and their expected dumps"
