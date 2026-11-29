# Reference reader for fathom-cil tests

`Oracle` prints an assembly with .NET's own System.Reflection.Metadata, in the
same text form as `fathom_cil::dump` (`cargo run -p fathom-cil --example cildump FILE`).
Equal output means both readers decoded the same tables, heaps, signatures,
member lists, lookups, method bodies, exception clauses and IL instructions.
It is a test tool only; Fathom never runs .NET.

- `regenerate-fixture.sh` rebuilds `tests/fixture/Fixture.dll` from
  `Fixture.cs` and writes `Fixture.expected.txt` with this oracle. `cargo test`
  compares against that file without needing .NET.
- `compare-corpus.sh WORKDIR FOLDER...` compares the two readers on every
  `.dll`, `.exe`, `.winmd` and `.netmodule` under the folders.

Both need the .NET 10 SDK.

## Last corpus run (2026-11-29)

21,948 files from Unity 6000.0.68f1 and 2022.3.62f3, the .NET 10 SDK and Mono:
21,865 managed assemblies and 83 native PE files. Every dump was identical,
about 316 million lines in total, including 243 million IL instruction lines.
The only signature both readers reject is a `StandAloneSig` whose blob is a
field signature, which System.Reflection.Metadata does not decode either.

On 5,000 mutated assemblies (byte flips, overwritten words, truncation) the
reader returned errors without panics or hangs.

## The importer (`fathom_cil::Importer`)

`cargo run --release -p fathom-cil --example cilimport LIST FAILURES` imports
every IL body of the assemblies in LIST and checks each graph's invariants and
that its deepest stack never exceeds the declared `maxstack`.

`ilverify/` runs .NET's ILVerify (the `Microsoft.ILVerification` package) over
the same assemblies; `compare-ilverify.py FAILURES ILVERIFY_OUT` compares the
methods the importer rejects with the methods ILVerify reports stack or
control-flow errors for.

Last run (2026-11-29), same corpus as above:

- 15,731,682 IL bodies; 15,637,658 imported in 16 seconds. Every graph passes
  its invariant check, and the computed stack depth never exceeds `maxstack`
  (it equals it in 96.7% of fat headers).
- All 94,024 rejected bodies are Unity reference stubs: a non-void method whose
  body is a single `ret`. No incompatible stack merges remain.
- On the 10,052 distinct assemblies, ILVerify reports `ReturnMissing` for every
  method the importer rejects, and no structural error the importer misses
  except 48 `StackUnderflow` reports: 47 mcs filters that branch to their
  `endfilter`, and one F# filter. Tracing them by hand shows a consistent
  stack on every path, and the assemblies (Mono's System.Data, the F#
  compiler) run in production, where the JIT would reject a real underflow.
  ILVerify could not load 159 assemblies, which are not compared.
- 5,000 mutated assemblies import with errors but no panics.

## The universe (`fathom_cil::Universe`)

`cargo run --release -p fathom-cil --example cilresolve LIST OUT` loads every
assembly in LIST into one universe and prints what each TypeRef and MemberRef
resolves to, and whether each TypeDef is a value type, its enum underlying type
and its base type. `ilspy/` prints the same with ILSpy 11.2's type system
(`ICSharpCode.Decompiler`), using the same rule to pick an assembly by name:
the highest version among the loaded files. `compare-ilspy.py` compares them.

Last run (2026-11-29) on five self-contained sets: the .NET 10 shared
framework, Unity 6000.0's Mono 4.5 profile, the Unity editor and engine
assemblies with the unityjit profile, the unityaot profile IL2CPP builds use,
and the system Mono 4.5 profile:

- 95,288 TypeRefs, 435,071 MemberRefs and 147,686 TypeDefs: every line agrees.
  1,238 references are unresolved on both sides because the set lacks the
  assembly they name.
- ILSpy maps System.IntPtr to `nint` and invents a minimal core library when
  none is loaded; the oracle turns both off so it reports metadata definitions.
- Three ILSpy behaviours beyond ECMA-335 are matched on purpose: a type whose
  assembly is missing is looked up by name in every loaded module; types that
  do not resolve compare by full name in signatures; and value types are
  recognised by the name of their base type, which needs no other assembly.

With the universe, the importer resolves the stack category of types from other
assemblies: on the same five sets, values of unknown category that are not
generic parameters drop from about 183,000 to 75, all of types whose assembly
is missing.
