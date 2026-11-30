# fathom-il2cpp

Rebuilds the .NET assemblies an IL2CPP build was made from, so the managed
decompiler (`fathom-csharp`) reads an Android IL2CPP game the way it reads any
assembly.

IL2CPP keeps the definitions of every assembly it compiled in
`global-metadata.dat` and the code, compiled to ARM64, in `libil2cpp.so`. This
crate reads both, with no Il2CppDumper or Cpp2IL. It writes one ECMA-335 image
per assembly with `fathom_cil::write`:

- types, in their original token order, with nesting, generic parameters and
  constraints, interfaces and base types
- fields with constants, `[FieldOffset]` for explicit layouts, and the initial
  data of `<PrivateImplementationDetails>` fields
- methods with parameters, default values and P/Invoke rows
- properties and events, including the ones the Unity linker stripped while it
  kept their accessors
- custom attributes, decoded from IL2CPP's own encoding (metadata version 29
  and later)
- explicit interface implementations, recovered from the vtable and, for
  interfaces, from the `Namespace.IFace.Method` names the compiler gives them
- `modreq(InAttribute)` on the `in` parameters of virtual methods, which IL2CPP
  does not keep
- public keys, so references by key token resolve

Method bodies are `throw null` for now. The next step lifts the ARM64 code
back into IL.

```sh
cargo run --release -p fathom-il2cpp --example il2cs -- \
    lib/arm64-v8a/libil2cpp.so assets/bin/Data/Managed/Metadata/global-metadata.dat out Assembly-CSharp
```

This writes every assembly to `out/dll` and the C# of `Assembly-CSharp` to
`out/cs`.

## Checked

`FATHOM_IL2CPP=<folder with both files> cargo test -p fathom-il2cpp --release -- --ignored`
writes every assembly of a build and checks the following:

- every image parses
- each one keeps its type count
- every TypeRef resolves
- the game's assemblies decompile

The C# of a build's assemblies was also compiled with Roslyn against Unity
6000.0's reference assemblies, with the generated DLLs standing in for the
game's other assemblies. Measured on November 30, 2026, with metadata version
31, the version Unity 2022.3 and 6000.0 write:

- **Bee Colony 1.0.4:** 105 assemblies are written in about a second. All 25
  that are not the base library or the engine compile:
  - `Assembly-CSharp` and `Assembly-CSharp-firstpass`
  - 23 third-party assemblies, among them UniTask, VContainer, PrimeTween,
    Newtonsoft.Json, Firebase and the Facebook SDK
- **The 22 version-31 games of a 65-game Android sample:** 21 could be
  tried. Wild Rift could not, because its `libil2cpp.so` is not in the arm64
  split. `Assembly-CSharp` compiles for 17 of the 21, Bee Colony included.
  Three of the other four fail only where the build and the reference
  assemblies disagree:
  - Two games built with older Unity versions use the old `PhysicMaterial`,
    which Unity 6000 marks obsolete as an error.
  - Royal Match (12,494 types, 100k methods, declared in 3.3 s) misses
    members of a Unity interface. The linker removed them; the reference
    assemblies still have them.

  The fourth needs `System.ComponentModel.DataAnnotations`, which the
  reference set used for the check lacks.

## Limits

- Metadata version 31 only. Of the 65 Android games in the sample:
  - 22 are version 31.
  - 25 are version 39 (Unity 6000.1 and later).
  - 1 is version 29.
  - The rest have encrypted metadata or keep it elsewhere.
- Method bodies are not lifted yet.
- Attributes on generic parameters and return values are not written yet.
  Marshalling information is not in the metadata.
