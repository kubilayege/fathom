#!/bin/sh
# Dumps every assembly under the given folders with fathom-cil and with
# System.Reflection.Metadata, then reports how many dumps differ.
#   oracle/compare-corpus.sh WORKDIR FOLDER...
# Needs the .NET 10 SDK. WORKDIR receives the file list, both dumps and the
# list of differing files (diffs.txt); it can grow to tens of gigabytes.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
work=$1; shift
mkdir -p "$work"
for folder in "$@"; do
  find "$folder" -type f \( -iname '*.dll' -o -iname '*.exe' -o -iname '*.winmd' -o -iname '*.netmodule' \)
done | sort -u > "$work/corpus.txt"
dotnet build "$here/Oracle.csproj" -c Release -o "$work/oracle" -nologo -v q > /dev/null
cargo build --release -q -p fathom-cil --example cildump --manifest-path "$here/../Cargo.toml"
target=$(cd "$here/../../.." && pwd)/target/release/examples/cildump
rm -rf "$work/rust" "$work/dotnet"
"$target" --list "$work/corpus.txt" "$work/rust"
"$work/oracle/Oracle" --list "$work/corpus.txt" "$work/dotnet"
total=$(wc -l < "$work/corpus.txt" | tr -d ' ')
: > "$work/diffs.txt"
index=0
while [ "$index" -lt "$total" ]; do
  cmp -s "$work/rust/$index.txt" "$work/dotnet/$index.txt" || echo "$index" >> "$work/diffs.txt"
  index=$((index + 1))
done
managed=$(find "$work/dotnet" -name '*.txt' -exec awk 'FNR == 1' {} + | grep -cvx -E 'notpe|notmanaged|unreadable')
echo "$total files, $managed managed, $(wc -l < "$work/diffs.txt" | tr -d ' ') differ (see $work/diffs.txt)"
