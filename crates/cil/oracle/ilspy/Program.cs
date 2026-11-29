// Usage: IlSpyOracle LIST OUT
// Every assembly in LIST forms the universe; references resolve by simple name
// to the highest version among them, as in fathom-cil. For each listed file,
// OUT/<line>.txt receives the resolution of every TypeRef and MemberRef and
// the value-type, enum and base-type facts of every TypeDef, read with ILSpy's
// type system.
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Reflection.PortableExecutable;
using System.Text;
using ICSharpCode.Decompiler.Metadata;
using ICSharpCode.Decompiler.TypeSystem;

var paths = File.ReadAllLines(args[0]);
var output = args[1];
Directory.CreateDirectory(output);
var files = new Dictionary<string, PEFile>();
foreach (var path in paths)
{
    try
    {
        var file = new PEFile(path, File.OpenRead(path), PEStreamOptions.PrefetchEntireImage);
        _ = file.Metadata;
        files[path] = file;
    }
    catch { }
}
var resolver = new NameResolver(files.Values);
int done = 0;
Parallel.For(0, paths.Length, new ParallelOptions { MaxDegreeOfParallelism = Environment.ProcessorCount }, index =>
{
    string text;
    if (!files.TryGetValue(paths[index], out var file)) text = "notloaded\n";
    else
    {
        try { text = Dump(file, resolver); }
        catch (Exception e) { text = "CRASH " + e.GetType().Name + "\n"; }
    }
    File.WriteAllText(Path.Combine(output, index + ".txt"), text);
    var n = Interlocked.Increment(ref done);
    if (n % 200 == 0) Console.Error.WriteLine($"{n}/{paths.Length}");
});

// Without a core library ILSpy invents a minimal one whose types have no
// metadata token; those count as unresolved.
static string Def(IEntity e) =>
    $"{e.ParentModule.AssemblyName}:0x{MetadataTokens.GetToken(e.MetadataToken):x8}";

static string Dump(PEFile file, IAssemblyResolver resolver)
{
    // Native integer mapping turns System.IntPtr into `nint`, which has no
    // definition; resolve the plain metadata types instead.
    var options = TypeSystemOptions.Default & ~(TypeSystemOptions.NativeIntegers | TypeSystemOptions.NativeIntegersWithoutAttribute);
    var ts = new DecompilerTypeSystem(file, resolver, options);
    var m = ts.MainModule;
    var md = file.Metadata;
    var sb = new StringBuilder();
    for (int i = 1; i <= md.GetTableRowCount(TableIndex.TypeRef); i++)
    {
        string r;
        try
        {
            var d = m.ResolveType(MetadataTokens.TypeReferenceHandle(i), default).GetDefinition();
            r = d == null || d.MetadataToken.IsNil ? "ERR" : Def(d);
        }
        catch { r = "ERR"; }
        sb.Append($"typeref {i} {r}\n");
    }
    for (int i = 1; i <= md.GetTableRowCount(TableIndex.MemberRef); i++)
    {
        string r;
        try
        {
            var e = m.ResolveEntity(MetadataTokens.MemberReferenceHandle(i), default);
            if (e is IMember member)
            {
                var definition = member.MemberDefinition;
                if (member.DeclaringType?.Kind == TypeKind.Array) r = "array";
                else if (definition.MetadataToken.IsNil || definition.ParentModule == null) r = "ERR";
                else r = (definition is IField ? "field " : "method ") + Def(definition);
            }
            else r = "ERR";
        }
        catch { r = "ERR"; }
        sb.Append($"memberref {i} {r}\n");
    }
    for (int i = 1; i <= md.GetTableRowCount(TableIndex.TypeDef); i++)
    {
        var td = m.GetDefinition(MetadataTokens.TypeDefinitionHandle(i));
        string value, underlying, @base;
        try { value = td.IsReferenceType switch { false => "1", true => "0", null => "ERR" }; } catch { value = "ERR"; }
        try { underlying = td.Kind == TypeKind.Enum ? td.EnumUnderlyingType.FullName : "-"; } catch { underlying = "ERR"; }
        try
        {
            var b = td.DirectBaseTypes.FirstOrDefault(t => t.Kind != TypeKind.Interface);
            if (b == null || td.Kind == TypeKind.Interface) @base = "-";
            else { var d = b.GetDefinition(); @base = d == null || d.MetadataToken.IsNil ? "ERR" : Def(d); }
        }
        catch { @base = "ERR"; }
        sb.Append($"typedef {i} value={value} enum={underlying} base={@base}\n");
    }
    return sb.ToString();
}

sealed class NameResolver : IAssemblyResolver
{
    readonly Dictionary<string, PEFile> byName = new(StringComparer.OrdinalIgnoreCase);
    readonly IEnumerable<PEFile> all;

    public NameResolver(IEnumerable<PEFile> files)
    {
        all = files;
        foreach (var f in files)
        {
            var md = f.Metadata;
            string name; Version version;
            if (md.IsAssembly) { var a = md.GetAssemblyDefinition(); name = md.GetString(a.Name); version = a.Version; }
            else { name = md.GetString(md.GetModuleDefinition().Name); version = new Version(0, 0, 0, 0); }
            if (!byName.TryGetValue(name, out var existing) || Version(existing) < version) byName[name] = f;
        }
    }

    static Version Version(PEFile f) =>
        f.Metadata.IsAssembly ? f.Metadata.GetAssemblyDefinition().Version : new Version(0, 0, 0, 0);

    public MetadataFile Resolve(IAssemblyReference reference) =>
        byName.TryGetValue(reference.Name, out var f) ? f : null;

    public MetadataFile ResolveModule(MetadataFile mainModule, string moduleName) =>
        all.FirstOrDefault(f => Path.GetDirectoryName(f.FileName) == Path.GetDirectoryName(mainModule.FileName)
            && string.Equals(Path.GetFileName(f.FileName), moduleName, StringComparison.OrdinalIgnoreCase));

    public IDisposable BeginSnapshot() => null;

    public Task<MetadataFile> ResolveAsync(IAssemblyReference reference) => Task.FromResult(Resolve(reference));
    public Task<MetadataFile> ResolveModuleAsync(MetadataFile mainModule, string moduleName) =>
        Task.FromResult(ResolveModule(mainModule, moduleName));
}
