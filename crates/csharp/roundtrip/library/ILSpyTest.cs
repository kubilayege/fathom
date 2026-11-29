// Library round trip for ICSharpCode.Decompiler (ILSpy's engine): the
// recompiled decompiler must decompile as the original does. It decompiles
// this program's own module, printed in full, and types of System.Linq from
// the running framework, printed as line counts and hashes.
//
//   library.sh ~/.nuget/packages/icsharpcode.decompiler/<version>/lib/netstandard2.0/ICSharpCode.Decompiler.dll \
//       crates/csharp/roundtrip/library/ILSpyTest.cs WORK_DIR
using System;
using System.Collections.Generic;
using System.Linq;
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.TypeSystem;

public static class Program
{
    static ulong Hash(string text)
    {
        ulong hash = 14695981039346656037;
        foreach (char c in text)
        {
            hash ^= c;
            hash *= 1099511628211;
        }
        return hash;
    }

    public static int Main()
    {
        var own = new CSharpDecompiler(typeof(Program).Assembly.Location, new DecompilerSettings());
        Console.WriteLine(own.DecompileWholeModuleAsString());

        var linq = new CSharpDecompiler(typeof(Enumerable).Assembly.Location, new DecompilerSettings());
        var types = linq.TypeSystem.MainModule.TypeDefinitions
            .Where(t => t.DeclaringTypeDefinition == null)
            .OrderBy(t => t.FullName, StringComparer.Ordinal)
            .Take(60)
            .ToList();
        foreach (var type in types)
        {
            string text;
            try
            {
                text = linq.DecompileTypeAsString(type.FullTypeName);
            }
            catch (Exception e)
            {
                text = "error " + e.GetType().Name;
            }
            Console.WriteLine($"{type.FullName} {text.Split('\n').Length} {Hash(text):x16}");
        }
        return 0;
    }
}

public class Sample
{
    private int count;

    public int Sum(int[] items)
    {
        int total = 0;
        foreach (var item in items)
        {
            if (item > count)
                total += item;
        }
        Func<int, int> twice = x => x * 2 + count;
        return twice(total);
    }

    public IEnumerable<string> Names()
    {
        yield return "a";
        if (count > 0)
            yield return "b";
    }

    public async System.Threading.Tasks.Task<int> Later(int x)
    {
        await System.Threading.Tasks.Task.Yield();
        return x + count;
    }

    public string Describe(object o) => o switch
    {
        int i when i > 3 => "big",
        int => "int",
        string s => s,
        _ => "other",
    };
}
