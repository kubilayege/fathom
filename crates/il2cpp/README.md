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
- custom attributes, decoded from IL2CPP's own encoding on metadata version 29
  and later, and recovered from `attributesInfo`/`attributeTypes` + ARM64
  `customAttributeGenerators` callbacks on versions 24 and 27
- explicit interface implementations, recovered from the vtable and, for
  interfaces, from the `Namespace.IFace.Method` names the compiler gives them
- `modreq(InAttribute)` on the `in` parameters of virtual methods, which IL2CPP
  does not keep
- public keys, so references by key token resolve

Method bodies are `throw null` unless they are lifted (below). The one
exception: when this build's code proves them, Cysharp UniTask's
`GetAwaiter()` (as `new Awaiter(in this)`) and `Awaiter.IsCompleted` (as
`task.Status != Pending`), for `UniTask` and `UniTask<T>`, get those bodies.
The C# writer re-sugars an inlined UniTask await into `await` only when they
are there (`lift/unitask.rs`).

```sh
cargo run --release -p fathom-il2cpp --example il2cs -- \
    lib/arm64-v8a/libil2cpp.so assets/bin/Data/Managed/Metadata/global-metadata.dat out Assembly-CSharp
```

This writes every assembly to `out/dll` and the C# of `Assembly-CSharp` to
`out/cs`.

In the C#, a lifted assembly's method whose body does not lift, or that the
C# writer cannot write, keeps its signature and gets a body of comments:
`// fathom: not lifted: <reason>`, then the method's native pseudocode with
managed names as `fathom decompile` prints it, in a block comment (with
`*/` written `*\/`). PairIP-encrypted methods get it too, their encrypted
usages left unnamed. A generic definition the build never compiled says so
and has no pseudocode. The engine runs once for all such bodies of a run,
in worker processes of `il2cs` itself. Such bodies do not compile, so
`FATHOM_CS_MODE` picks what is written:

| `FATHOM_CS_MODE` | `out/cs` | `out/readable` |
| --- | --- | --- |
| `readable` (default) | pseudocode bodies | - |
| `compile` | `throw null` stubs, which compile | - |
| `both` | `throw null` stubs | pseudocode bodies |

The assemblies in `out/dll` keep a stub (`throw null`) in IL either way.

A compiler-generated class (an async state machine, a closure class) stays in
the readable C# when a body in it shows pseudocode, even if nothing else
refers to it: when an async method's `MoveNext` does not lift, that is where
the method's code is. It also stays, with the lambda, local function or
`MoveNext` written as a method of its own, when that code lifted but the
method that makes it did not: the C# is not written inside pseudocode.

`il2cs` is a thin wrapper over the library entry point `fathom_il2cpp::csharp`:
`csharp::build` rebuilds the assemblies and lifts the chosen bodies (whole
images, or every method of chosen top-level types with their nested types),
and `Build::csharp` writes the C#, one file per assembly or one per top-level
type, with the pseudocode of the bodies that do not lift from an engine the
caller passes in. `fathom decompile --csharp` uses the same entry point with
`binary-inspector`'s pseudocode engine; the root [README](../../README.md#c-output)
describes its output.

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

## Lifting method bodies (in progress)

`FATHOM_LIFT=Assembly-CSharp il2cs …` lifts the bodies of the named
assemblies from their ARM64 code (`src/lift`):

1. Ghidra's decompiler analyses each method, bounded to its code, with the
   prototypes the metadata gives it and its callees.
2. Tail branches out of the method are calls, and raisers never return.
3. `translate` reads the SSA p-code back as IL. Registers that merges and
   calls tie together become one variable. Addresses off typed objects,
   statics and arrays become field, static and element accesses, and
   pointers stepping through an array become an index. Calls to managed
   code become calls, vtable loads become virtual calls (their arguments
   placed by the registers the call's prototype assigns), and usage
   variables become string literals, classes and field handles.
4. The null, bounds, class-initialisation and metadata-initialisation checks
   are dropped, together with the branches that lead to them. A null or
   bounds check stays where the code makes it (`if (x == null) throw new
   NullReferenceException();`, `if ((uint)i >= (uint)a.Length) throw new
   IndexOutOfRangeException();`) when, on some path after it, the code does
   something observable (a call, a store outside the stack, a return,
   another exception) before it reads or writes through the value, or the
   element at the same index (any element for index 0, whose check is the
   length compared with 0) (`translate/checks.rs`): the compiler moved the
   access, or inlined the call that made it. A load through another value
   whose own check comes after this one natively counts as another
   exception when a null object or a bad index would throw a different one
   there first.

What Clang's whole-program optimisation did to the code is undone where the
metadata says how:

- A constructor inlined into `new` leaves the allocation, its field stores
  and a call of the base constructor. Each constructor of the class is read
  into a template, and the sequence matching one becomes `newobj`.
- An argument the callee never reads is often left unset. A receiver left
  unset is the value the code just checked for null, or `this`; any other
  such argument is its type's default.
- A base class's constructor inlined into a derived one leaves a call of
  the grandparent's; the same templates turn it back into `base(...)`.
- A call to code no method is registered at may be a copy of a method that
  Clang outlined into the caller's translation unit. When the copy's
  instructions match a registered body, it calls that method. A copy that
  was register-allocated or scheduled differently, or that reaches its
  metadata by `adrp + add` instead of the GOT, is checked against the
  registered bodies that call the same code and use the same metadata.
  Both are analysed under the method's prototype and reduced to their
  ordered side effects per block, in a layout-independent block order,
  with every operand as an expression tree. The copy calls the method only
  when the two are the same (`outlined.rs`).
- Private members that inlined code reaches from another class of the same
  assembly are widened to `internal` (or `protected internal`). Nothing runs
  differently. A private field of another assembly is read through the
  getter whose whole code returns it (`string.Length`), and written
  through the setter whose whole code stores it; a static one through the
  static getter whose code, past initialising its metadata and class,
  returns it (`Vector3.one`, `Task.CompletedTask`).
- `is`, `as` and casts come back from `Object::IsInst` calls and from the
  type-hierarchy test IL2CPP inlines: the object's class's ancestor at the
  tested class's depth compared with the class. A cast is an `IsInst` whose
  null result raises `InvalidCastException`. After a test, the object is
  read as the tested class. An inlined test that raises is a cast checked
  where the test is (`_ = (K)x;`), before the code after it runs, unless the
  same cast of the same variable always follows with only loads between.
- Generic methods whose reference-type instances share one body (including
  generic methods on generic classes) are called through it with the
  instance's MethodInfo, which names the method. That body is also what the
  generic definition is lifted from: what it reads from the MethodInfo's
  (`MethodInfo->rgctx_data`) or declaring class's
  (`MethodInfo->klass->rgctx_data`) runtime generic context comes from the
  code generator's RGCTX definitions for the method and class (`T`'s class,
  generic method specs, static fields of generic instances). Generic virtual
  and generic interface calls (`Runtime::GetGenericVirtualMethod` and
  `GetInterfaceInvokeDataFromVTableSlowPath`, discovered from
  `il2cpp_object_get_virtual_method`) lift to `callvirt` of the generic
  method spec, and receivers typed as constrained generic parameters follow
  their base-class or interface constraints.
- Inlined `Array.Empty<T>()` reads (`System.EmptyArray<T>.Value`, an internal
  type of `mscorlib`) are rewritten to `System.Array.Empty<T>()`, and
  external-assembly accessibility checks reject references to internal or
  private types of other assemblies.
- `il2cpp_value_box(klass, &value)` boxes a copy of what is kept at the
  address: `box` of the class's type, with the stack slot typed by it.
- Absolute values, square roots and float rounding instructions (`frint*`,
  `fcvt*`) are decoded from the ARM64 instruction word (since Ghidra's
  AArch64 SLEIGH lowers all of them to `FloatTrunc`) and lifted to
  `Math.Abs`, `Math.Sqrt`, `Math.Floor`, `Math.Ceiling`, `Math.Round`,
  `Math.Truncate` and signed/unsigned integer conversions (a single's square
  root is the double's rounded: the double has more than twice the
  precision). Calls to `libm` through ELF `.plt` stubs (`fmod`/`fmodf`,
  trig, `pow`, `atan2`, `exp`, `log`, `log10`, `modf`/`modff`,
  `sincos`/`sincosf`) become CIL `rem` and `System.Math` calls.
- A float moved to an integer register or the other way (`fmov w0, s0`,
  a float loaded from an integer's place, a register merged from both) is
  its bits, never a numeric conversion, which the code makes with its own
  instructions: `BitConverter.SingleToInt32Bits`, `Int32BitsToSingle` and
  the 64-bit pair, which the metadata has when the source called them (a
  bit cast by pointer or union without them fails). Integer operations on
  a float (a sign test, an exponent mask) read its bits, and an argument
  of the other kind of number is passed, not taken for one the caller
  left unset.
- 64-bit atomic compare-exchange helpers (outline `__aarch64_cas8_acq_rel`
  discovered from `Interlocked.CompareExchange`, inline LL/SC
  `ldaxr`/`stlxr`, and LSE `casal`) lift to `Interlocked.CompareExchange`,
  recovering C# `event` `add`/`remove` accessors and direct CAS calls.
- `new D(obj.M)` is an allocation of a delegate class and a call of the
  runtime's delegate constructor with the target and M's MethodInfo:
  `ldftn M; newobj D::.ctor` for direct methods, and `dup; ldvirtftn M;
  newobj D::.ctor` when M's MethodInfo is loaded from `obj`'s vtable,
  interface slot, or generic virtual lookup. Invoking a delegate is inlined
  as a call of its `invoke_impl` with its `method_code` and `method` (fields
  found by name): `D.Invoke`.

Helpers are found without fingerprints. The library's exported API wraps
the same internal functions the generated code calls. The static fields
offset is read from `il2cpp_class_get_static_field_data`, the vtable offset
from `Object::GetVirtualMethod`, the base library's class table from
`il2cpp_get_corlib`. `Object::IsInst` is the function that asks the internal
`il2cpp_class_is_assignable_from` about a non-null object's class.
`MetadataCache::InitializeRuntimeMetadata` is recognised by the bitfield
extractions that decode a usage slot's kind and index, so it keeps its
single-pointer prototype even when floating-point registers are live at its
call site. Single-instruction Cortex-A53 erratum 843419 linker veneers are
restored in place before analysis so bounded flow stays inside each method.
Raisers are found by the exception names they look up.

Structs are followed where they sit in memory: a field of a struct kept in
an object, a static, an array element or behind a `ref` parameter (a struct
method's `this` among them) is `ldflda`/`ldelema` and the field. A struct
and its first field share an address; the callee's type says which one a
call's receiver is.

Structs passed and returned by value follow AAPCS64 (`lift/abi.rs`). Ghidra
is given each struct's fields, so its prototypes place a struct of up to
four floats of one size in float registers, any other struct of up to 16
bytes in one or two integer registers, and a bigger one in memory: a copy
the caller makes for a parameter, and memory the caller passes in `x8` for
a result. A virtual call that passes or returns a struct is analysed again
with its method's prototype on the call. What the code then does with a
struct's bytes is taken apart field by field (`translate/parts.rs`):

- A register or load that holds several fields is *packed*. Its shifts,
  masks, ors and pieces are followed back to the field, value or constant
  each byte range is, and only whole fields are read. An arithmetic shift
  that brings a signed field down reads it sign-extended, and a struct of
  several fields kept whole in a variable (a merge of an `int?` and null)
  is read the same way, by the field at the shifted offset. The upper
  bytes of a frame slot as the method found it, which Ghidra keeps in
  place when the code stores fewer bytes (and no call it gives the slot's
  address can write them), are 0, not another variable; a
  store, load or box of a value wider than its slot's variable fails.
- A store of several fields is a store per field. A struct passed, returned
  or given to a variable is the struct its fields come from when they all
  come from one, or a new local with its fields set.
- A stack area is a struct local when a struct method's receiver, a `ref`
  or copied argument, a result's memory or a struct value's bytes are kept
  there.
- A struct with no instance fields (`UniTaskVoid`, `ValueTuple`, empty tag
  structs), which IL2CPP lays out as a 1-byte dummy member under AAPCS64,
  lifts to `default(T)` (`initobj`) on loads, stores, returns, and packed
  values. A value of it that is a call's result, a parameter or a variable
  and is stored on the stack is copied there, so the struct a call then
  gets by reference is that value (`StartLevel(n).Forget()`, not
  `default(UniTaskVoid).Forget()`).
- Readonly fields this code writes outside a constructor lose `initonly`,
  as IL allows: C# would make copies the code does not. A field of a
  struct behind an auto-property is changed through a copy of the
  property's value, which is then written back.

Generic instances are laid out the way the runtime lays them out
(`lift/layout.rs`), since the registration has offsets only for type
definitions: fields in order, each aligned to its size (or the packing),
after the base type's, the size rounded up to the largest alignment. For
every non-generic type of the sample games this gives the registration's
offsets, except fixed buffers and explicit layouts, which the registration
has. Generic class methods are lifted from the code their reference-type
instances share, and calls of generic instances get prototypes with their
type arguments put in. Calls to fully shared generic bodies
(`_gshared` / `__Il2CppFullySharedGeneric*`) lift using the full-sharing
ABI: value-type arguments for generic parameters are read through their
passed-by-address pointers while reference-type arguments pass directly,
and generic return values are stored into the `il2cppRetVal` output
buffer placed immediately before `MethodInfo*` (widening reused return
stack slots across reference types). A generic struct goes through a
pointer only when its size depends on a type parameter, through one of
its instance fields (libil2cpp's `HasVariableRuntimeSizeWhenFullyShared`);
`TaskAwaiter<T>` (a `Task<T>`) or a struct of a `List<T>` and an int is
passed and returned in registers like any struct.

Interface calls are dispatched inline: the code walks the object's class
for the interface's offset and asks the runtime when it finds none. The
merge of the two answers is the interface's slot in the object's class
(`translate/dispatch.rs`); the walk's branches go to the runtime's path,
the runtime call is dropped, and the call is a `callvirt` of the
interface method.

Private fields of other assemblies that inlined code reads are read
through an accessor this class can call (public, or protected in a derived
class) whose whole code loads the same field into the result registers;
writes go through a setter that stores its argument registers there.
Static fields go through a static getter: `Arch::static_getter` follows
its code forward (only forward branches, every path merged) from the
usage variable of its class to the static fields and the loads from them,
allowing calls that initialise its metadata or the class. Accessors whose code matches do the same, so the first one serves. A struct
whose fields C# cannot set one by one (read-only, or private to another
assembly) that gets all its bytes at once is copied whole, zeroed via
`default` (`initobj`), constructed via an accessible leaf constructor
(`Arch::struct_ctor_stores`, plus `Nullable<T>` constructor/getter fallbacks
when inlined), or filled through public setters; multi-op writes to such
structs (split `Store`s, stack `Copy`/`Piece`/`Subpiece` sequences, and
folded `Indirect`s, skipping GC write barriers and Ghidra stack
self-view `Subpiece`/`Piece` ops while tracking disjoint-field aliasing)
coalesce into one `default`, whole-struct copy, or constructor
assignment; wide loads of such structs snapshot the whole struct into a
local, and zero-stores into layout padding are dropped. Outlined `NullCheck` helpers (`cbz`/`cbnz` to
`NullReferenceException`) are recognised structurally and dropped like
inline null checks. String-literal merges also fold `string` static and
field addresses (such as `string.Empty` via `il2cpp_defaults`); conditional
field offsets (`cond ? obj.a : obj.b`) expand to guarded field loads/stores;
bounded `.rodata` / `PT_GNU_RELRO` string and scalar lookup tables lift to
CIL `switch` dispatch; combined scalar stack `Piece` writes split back into
their individual stack locals; and incoming AAPCS64 stack parameters (scalars, references, `ref`/`out`, by-value
structs, indirect structs, and trailing `MethodInfo*`) resolve directly from
their stack offsets; reference-type merges widen locals to a common class or
interface supertype with `castclass` downcasts on reads (copying rewritten
`this` or narrowed parameters into a local at entry); and class-hierarchy depth
guards fold across twin pure fail-arms (`csel` for `x as T`), non-branching
`cset` tests (`x is T`), and tail-duplicated returns; recovered ARM64
jump tables (`Branchind`) lift to CIL `switch` (dense 0-based or offset-based,
unwrapping 8-byte `IntZext`/`IntSext` of 4-byte switch values) or equality
chains (sparse or 64-bit); and ELF `.eh_frame` / `.gcc_except_table` landing
pads are analysed alongside normal flow and lowered to ECMA-335 `try`/`catch`
and `try`/`finally` clauses (`leave`, `endfinally`, `rethrow`, and
clang-duplicated `finally` cleanup), failing closed whenever an exception
handler cannot be modelled soundly. A `try` holds only what its call-site
ranges cover: calls that start its first block before the range stay
before it, a block whose call throws to the handler of a `try` around it
stays out of it (in a loop, the inner `try`'s blocks reach it and it
reaches them back), and a call or raiser in it that the ranges list with
no handler (a call in no range does not throw) fails closed.

Values are written as expressions where the compiled code computes them
for one later use in the same block: the value stays on the IL stack, as
compiled C# leaves it, and the backend nests it into its use. A use that
does not take its operands in the order they were pushed, or code emitted
between, gets the value stored after all, at the place it was computed, so
the evaluation order is the machine code's (`Translator::store`). A bool
kept as its low bit (`b & 1`) is the bool.

Lifting runs in two passes. Worker threads, one decompiler each, first
find out in parallel which bodies lift, taking the longest code first;
then the assemblies are written in order and only those bodies are
analysed again. Bodies whose code is longer than 24 KiB
(`FATHOM_LIFT_MAX_CODE`) are not analysed: the decompiler's time grows
faster than the code, to minutes for one body. `FATHOM_LIFT_TIMES=1`
prints where the time goes.

Version 39 metadata (Unity 6000.1 and later) gives each section a row
count and writes type, type definition, generic container and parameter
indices as narrow as their tables allow (1, 2 or 4 bytes; a type index as
wide as a parameter row beyond its name and token). It drops a type
definition's element type (an enum keeps its underlying type where its base
type would be, System.Enum then being the base), a string literal's length
(the next one's start ends it), and adds a module token to an assembly. The
row sizes are checked for every table of every sample game. The code
registration has two fields fewer before the generic method pointers in
some builds; the generic method table says which layout fits.

A method that uses something the lifter does not model fails and keeps
its native pseudocode (a `throw null` stub in IL and with
`FATHOM_CS_MODE=compile`), rather than being written with code that
guesses.

`roundtrip/roundtrip.sh` builds the programs in `roundtrip/tests` into an
Android IL2CPP player with Unity, lifts them back, and compares what the
recompiled C# prints with the original. The programs in a test folder's
`lib` are libraries every test there references, each its own assembly,
so a test can await types IL2CPP inlines across an assembly boundary;
they run unlifted. `roundtrip/tests-shared` holds a `codegen` file asking
for IL2CPP's full generic sharing ("Faster (smaller) builds"), for the
code of generic value-type instances a build shares:
**`SharedStructAbi.cs`** (`TaskAwaiter<T>` from a fully shared
`GetAwaiter`, structs over a list or an array of `T` returned and passed
in registers, structs holding a `T` through the return buffer) passes.
**`EnumeratorSlots.cs`**, the same file as in `tests`, does not: ten of its
methods do not lift there.

Status on December 5, 2026:

- **`Basics.cs`**, **`Objects.cs`** (type tests, casts, `out` parameters),
  **`Delegates.cs`**, **`Generics.cs`** (generic methods lifted from shared
  code), **`Structs.cs`** (structs of floats, of ints and too big for
  registers, as parameters, results, locals and fields) and
  **`StructUses.cs`** (a readonly struct, a struct auto-property changed
  through a copy, an `out` struct, a virtual call with structs, an array of
  structs) and **`GenericLayouts.cs`** (fields of generic classes over
  references, ints and longs, generic structs by value, `List<T>` and
  `Dictionary<K, V>` enumerators) and **`Interfaces.cs`** (interface
  methods and properties, a generic interface, an interface extending
  another, an explicit implementation, `IList<T>`, `IDisposable`) and
  **`Ordering.cs`** (reads around calls that change them, operand and
  nested call order, swaps through temporaries, `&&` with side effects),
  **`Accessors.cs`**, **`Floats.cs`**, **`RareInputs.cs`** (NaN, large
  numbers and nulls where few inputs reach), **`Boxing.cs`**, **`Merges.cs`**
  (string literals and constructed objects merged across branches and loops,
  metadata initialisation with live floats, dead merges across class
  initialisation, zero-extended packed struct field reads and scalar-part
  packed merges), **`NestedStructs.cs`** (nested struct receivers and
  returns, wide loads on struct `this`, interface dispatch on a stack
  enumerator's `Current`, call-clobbered dead arguments) and
  **`EventsAndMath.cs`** (instance and static C# events,
  `Interlocked.CompareExchange`, `fmod`/`sincos`/`pow`/`atan2`/`modf`,
  `Math.Floor`/`Ceiling`/`Round`), **`GenericDispatch.cs`** (generic
  virtual and generic interface dispatch, generic methods on generic
  classes, class RGCTX static fields, constrained generic receivers,
  `Array.Empty<T>()`, hoisted array loop indexing, inline metadata
  initialisation), **`ReadonlyStructs.cs`** (read-only and private-field
  struct zeroing, copying, leaf constructors, `Nullable<T>` accessors and
  merges, `TimeSpan` single-field merges, padding zero-store elision),
  **`TablesAndMerges.cs`** (`string.Empty`/static-field merges with string
  literals, conditional field offsets, `.rodata` string and scalar lookup
  tables, combined scalar stack `Piece` writes), **`StackParams.cs`**
  (AAPCS64 incoming stack parameters for scalars, HFAs, `ref`/`out`, and
  indirect structs), **`ClassMergesAndCasts.cs`** (reference-type merges
  across base classes, interfaces, and sibling/unrelated classes; `x as T`,
  `this as T`, and `x is T` depth-guard fail-arms and tail-duplicated returns),
  **`UpperHalves.cs`** (the upper 32 bits of a long, a ulong, a double's
  bits and an 8-byte slot a call writes through `out`),
  **`Switches.cs`** (ARM64 jump-table switches on dense integers, enums,
  negative bases, and non-zero offsets), **`EmptyStructs.cs`** (empty
  value types such as `UniTaskVoid`-like tokens, `ValueTuple`, empty struct
  fields, returns, and structs containing empty struct fields; a returned
  token and a returned struct passed by `in` or `ref` to a method or an
  extension) and
  **`AbstractVirtuals.cs`** (abstract classes, multi-level abstract
  hierarchies, generic abstract classes, `is`-narrowed abstract calls, and
  `System.Type.Name` resolved via tag-0 and tag-6 vtable slots) and
  **`Exceptions.cs`** (swallowing, typed, and nested `try`/`catch`, bare
  `throw;`, `try`/`finally` with ref-parameter updates, `using` disposal,
  `foreach` enumerator disposal, and static class/metadata init inside `try`
  blocks on both normal and exception paths) and **`Collections.cs`**
  (inlined `List<T>.Add` and `List<T>.Clear` recovery across reference types,
  primitives, 12-byte mixed structs, and 24-byte indirect structs, including
  escaping `Count` reads and tail-return clears, plus `foreach` over `List<T>`,
  `Dictionary<K, V>`, and `HashSet<T>` with `Dispose()`) and
  **`AsyncTasks.cs`**, **`AwaitInTry.cs`**, **`AsyncParams.cs`** (async
  methods, awaits inside `try`, parameters carried across awaits),
  **`Coroutines.cs`** (iterators), **`PackedLanes.cs`**, **`VirtualHfa.cs`**,
  **`Division.cs`** (`smulh` division by constants), **`TypeOf.cs`**,
  **`ArrayLoops.cs`**, **`CastOrder.cs`**, **`NullCheckOrder.cs`** (casts,
  null and bounds checks that fail before later side effects),
  **`CheckCoverage.cs`** (a bounds or null check followed by a load
  through another object or array checked after it, and checks of index
  0),
  **`InterfaceResultArgs.cs`**, **`TryBounds.cs`** (a `try` covering only
  its call-site ranges), **`NestedTry.cs`** (a call only an outer `try`
  covers, in a loop with an inner `try`), **`SingleMath.cs`** (single-precision libm calls)
  and **`BitCasts.cs`** (bit casts both ways, 32 and 64 bit, from
  parameters, locals, fields, array elements, a union and a pointer, and
  integer tests of a float's bits), **`StructMergeShifts.cs`** (an
  `int?`, a pair of ints and a pair of floats merged across branches and
  read field by field), **`LostValues.cs`** and **`LateSlots.cs`** (values
  and call results read long after they were made), **`ListIdioms.cs`**
  (`List<T>` code as games write it, sharing values with the code around it)
  and **`AwaitedStructs.cs`** (`await` on a task struct of another assembly,
  such as UniTask's; `tests/lib` holds the small library it uses) and
  **`AwaitedValues.cs`** (the same, using the awaited result) and
  **`ThrowsInTry.cs`** (calls and null checks that throw inside a `try`,
  and what its handlers then read). 52 of
  the 57 recompiled programs print the same as the originals. In the
  other five some methods do not lift, each with a reason:
  **`EnumeratorSlots.cs`** (several loops in one method, whose
  enumerators share stack slots; only `Price`, which Clang gives a stack
  protector, does not lift),
  **`CalledTwice.cs`** (one null test before several inlined calls),
  **`EmptyStructs.cs`** (an empty struct used as a value),
  **`AwaitedMore.cs`** (awaited results in loops, in a `try` and in one
  of two branches) and **`NotYet.cs`** (single shapes taken from the
  other tests).
- **`Assembly-CSharp` of ten games** (five version 31, five version 39;
  `tools/corpus` lifts and checks them): the lifted C# compiles with Roslyn
  against Unity 6000.0's reference assemblies. The one exception is 2
  CS1615 errors in Pile Pop: the game's own (newer) UnityEngine marks
  `Vector3.SmoothDamp`'s first two parameters `in`, and the 6000.0
  reference assemblies the check compiles against do not.

  | Game | Version | Methods lifted | Of |
  | --- | ---: | ---: | ---: |
  | Bee Colony | 31 | 4,553 | 5,007 |
  | Gift Sort | 31 | 8,280 | 8,940 |
  | Color Grass | 31 | 13,793 | 16,143 |
  | Cat Block Jam | 31 | 31,455 | 32,536 |
  | Tap Arrow | 31 | 215 | 237 |
  | Cube Blast | 39 | 5,879 | 6,333 |
  | Pile Pop | 39 | 3,031 | 4,638 |
  | Can Knockdown 3 | 39 | 1,761 | 2,836 |
  | Tidy Up | 39 | 591 | 724 |
  | Block Order | 39 | 46 | 54 |
  | **Total** | | **69,604** | **77,448** |

  That is 89.9% of all methods. 3,559 of the methods that do not lift use
  metadata usages that PairIP encrypts (Color Grass, Pile Pop, Can
  Knockdown 3, Tidy Up; see Limits); without them, 94.2% lift. Most of the
  rest have inlined base library code that uses private fields, structs
  whose bytes merge or pack across operations, or calls into code shared
  in ways not modelled yet. Each run writes its top failure reasons to
  stderr.

  How right the lifted bodies are is measured two ways:
  - `tools/corpus/fidelity.sh` compares each lifted Bee Colony method with
    the C# compiled from the game's original source; 100 methods that
    differ in text are triaged by hand in `tools/corpus/fidelity-triage.json`.
  - Independent audits judge a uniform random sample of lifted methods from
    the other games against the native code. Every method an audit found
    wrong has been fixed at its root cause, with a round-trip test where C#
    can express the shape, but one, which is lifted as its source wrote
    it: Audit 7's Color Grass `HoleSpinFx.Yaw`, whose `atan2f` differs in
    the last bit from the rounded double `atan2` for some inputs. The
    build's metadata has no `MathF.Atan2`, and IL2CPP keeps the metadata
    of every method the IL calls, so the source called `(float)Math.Atan2`
    on widened floats (as `UnityEngine.Mathf` does) and Clang narrowed it
    to `atan2f`; the lift is that `(float)Math.Atan2`, which on .NET
    rounds the double result. `tools/corpus/bugshapes.py` looks for known
    wrong shapes in the output.

## Limits

- Metadata versions 24 (24.0–24.5), 27 (27.0–27.2), 29 (29.0–29.1), 31, and 39,
  all verified against real ARM64 Android builds.
  - On versions 24 and 27, custom attributes are recovered from metadata
    attribute-type tables and ARM64 `customAttributeGenerators` callbacks (fixed
    arguments, named fields/properties, and parameterless constructors; complex
    generator expressions that cannot be decoded statically are skipped rather
    than fabricated).
- In some builds of both versions, Google Play PairIP adds a dependency on
  `libpairipcore.so`. It encrypts `0xc7b0` bytes of metadata usage variables
  on disk. A `DT_INIT` stub calls PairIP to decrypt them at load time.
  The files do not contain the keys. Methods that need the encrypted usages
  fail closed (`metadata usage encrypted by PairIP`) and are shown as native
  pseudocode; Fathom does not try to decrypt them.
- Method bodies are lifted only on request (`FATHOM_LIFT`, or `fathom decompile --csharp`), and only
  where the lifter models everything the method does.
- Generic-parameter custom attributes and marshalling information are not stored in IL2CPP's `global-metadata.dat` (`fathom-csharp` writes generic-parameter attributes when present in managed assemblies, and `fathom-il2cpp` writes return-value attributes from `MethodDef.return_parameter_token`).
