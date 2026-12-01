// IL2CPP round-trip test: merging string literals with other literals,
// variables and null (including ARM64 CSEL branches), merging freshly
// constructed objects with existing values, metadata initialisation in
// methods with live floating-point parameters, and dead register merges
// across class initialisation.
using System;
using System.Collections.Generic;
using System.Runtime.CompilerServices;

public class Box
{
    public static int Created;
    public int Value;

    public Box(int value)
    {
        Value = value;
        Created++;
    }
}

public static class Config
{
    public static int Seed = 7;

    [MethodImpl(MethodImplOptions.NoInlining)]
    public static int Helper()
    {
        return Seed * 3;
    }

    // ClassInit before a zero-argument static call leaves a mixed merge
    // in x0 (the class on one path, clobbered on the other) passed only
    // as the unused MethodInfo argument.
    [MethodImpl(MethodImplOptions.NoInlining)]
    public static int ReadSeed()
    {
        return Helper();
    }
}

public static class Program
{
    [MethodImpl(MethodImplOptions.NoInlining)]
    static string PickLiteral(bool flag)
    {
        return flag ? "alpha" : "beta";
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static string DefaultName(string name)
    {
        string chosen = string.IsNullOrEmpty(name) ? "$default" : name;
        return "[" + chosen + "]";
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static string JoinNames(string[] items)
    {
        string text = "";
        for (int i = 0; i < items.Length; i++)
        {
            text += items[i];
        }
        return text;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static string MaybeNull(bool flag)
    {
        string s = flag ? "present" : null;
        return s ?? "none";
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static Box GetOrCreate(Box existing, int fallback)
    {
        if (existing == null)
        {
            existing = new Box(fallback);
        }
        return existing;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static Box LookupOrCreate(Dictionary<string, Box> map, string key, int value)
    {
        string k = string.IsNullOrEmpty(key) ? "$default" : key;
        Box found;
        if (!map.TryGetValue(k, out found))
        {
            found = new Box(value);
            map.Add(k, found);
        }
        return found;
    }

    // Live float parameters across metadata initialisation: the init helper
    // must keep its single-pointer prototype so live float registers do not
    // turn into bogus arguments.
    [MethodImpl(MethodImplOptions.NoInlining)]
    static float ScaleWithInit(float x, float y, bool flag)
    {
        Box b = new Box(flag ? 2 : 5);
        return (x + y) * b.Value;
    }

    public static void Main()
    {
        Console.WriteLine(PickLiteral(true) + "/" + PickLiteral(false));
        Console.WriteLine(DefaultName(null) + " " + DefaultName("") + " " + DefaultName("bee"));
        Console.WriteLine(JoinNames(new[] { "a", "b", "c" }));
        Console.WriteLine(MaybeNull(true) + "/" + MaybeNull(false));

        Box existing = new Box(10);
        Console.WriteLine(GetOrCreate(existing, 99).Value);
        Console.WriteLine(GetOrCreate(null, 42).Value);

        var map = new Dictionary<string, Box>();
        Console.WriteLine(LookupOrCreate(map, null, 11).Value);
        Console.WriteLine(LookupOrCreate(map, "", 22).Value);
        Console.WriteLine(LookupOrCreate(map, "k", 33).Value);
        Console.WriteLine(LookupOrCreate(map, "k", 44).Value);

        Console.WriteLine(ScaleWithInit(1.5f, 2.5f, true));
        Console.WriteLine(ScaleWithInit(1.5f, 2.5f, false));
        Console.WriteLine(Config.ReadSeed());
        Console.WriteLine(Box.Created);
    }
}
