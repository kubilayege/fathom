// Usage: IlVerifyOracle LIST OUT [REFERENCE_FOLDER...]
// For each assembly in LIST, runs ILVerify on every method and prints
// path<TAB>method token<TAB>error code for every error. References resolve from
// the assembly's own folder, then from the extra folders given.
using System.Collections.Concurrent;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Reflection.PortableExecutable;
using ILVerify;

var paths = File.ReadAllLines(args[0]);
var extra = args.Skip(2).ToArray();
var output = new ConcurrentBag<string>();
int done = 0;
Parallel.ForEach(paths, new ParallelOptions { MaxDegreeOfParallelism = Environment.ProcessorCount }, path =>
{
    try
    {
        var resolver = new FolderResolver(new[] { Path.GetDirectoryName(path)! }.Concat(extra).ToArray());
        using var pe = new PEReader(File.OpenRead(path));
        var md = pe.GetMetadataReader();
        bool mono = md.AssemblyReferences.Any(h => md.GetString(md.GetAssemblyReference(h).Name) == "mscorlib")
            || (md.IsAssembly && md.GetString(md.GetAssemblyDefinition().Name) == "mscorlib");
        var verifier = new Verifier(resolver, new VerifierOptions { SanityChecks = false });
        verifier.SetSystemModuleName(new AssemblyNameInfo(mono ? "mscorlib" : "System.Private.CoreLib"));
        foreach (var r in verifier.Verify(pe))
        {
            if (r.Method.IsNil) continue;
            output.Add($"{path}\t0x{MetadataTokens.GetToken(r.Method):x8}\t{r.Code}");
        }
    }
    catch (Exception e) { output.Add($"{path}\t-\tCRASH {e.GetType().Name}"); }
    var n = Interlocked.Increment(ref done);
    if (n % 500 == 0) Console.Error.WriteLine($"{n}/{paths.Length}");
});
File.WriteAllLines(args[1], output.OrderBy(x => x, StringComparer.Ordinal));

sealed class FolderResolver(string[] folders) : IResolver
{
    readonly ConcurrentDictionary<string, PEReader> cache = new();
    public PEReader ResolveAssembly(AssemblyNameInfo name) => Find(name.Name + ".dll");
    public PEReader ResolveModule(AssemblyNameInfo referencingAssembly, string fileName) => Find(fileName);
    PEReader Find(string file) => cache.GetOrAdd(file, f =>
    {
        foreach (var folder in folders)
        {
            var candidate = Path.Combine(folder, f);
            if (File.Exists(candidate)) return new PEReader(File.OpenRead(candidate));
        }
        return null;
    });
}
