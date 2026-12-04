// IL2CPP round-trip test: Unity-style coroutines (IEnumerator methods).
// Clang merges the iterator's `return true` and `return false` into one
// `return state == 0`-like flag, and a yield's state store with the end's
// into one block, so the C# backend works the flags out per path. Covers a
// single `yield return null`, yields in a loop and under a condition, yields
// of values, and an early `yield break`.
using System;
using System.Collections;
using System.Collections.Generic;
using System.Runtime.CompilerServices;

public class CoroutineHost
{
    public int Count;
    public string Name = "host";
    private readonly List<string> log = new List<string>();

    public string Log => string.Join(",", log);

    // (Not inlined: Clang's inlined List<T>.Add in some coroutines is a
    // shape the lifter refuses, which is not what this test is about.)
    [MethodImpl(MethodImplOptions.NoInlining)]
    private void Note(string s)
    {
        log.Add(s);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public IEnumerator Once()
    {
        yield return null;
        if (!string.IsNullOrEmpty(Name))
        {
            log.Add("once:" + Name);
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public IEnumerator Repeat(int n)
    {
        for (int i = 0; i < n; i++)
        {
            Count += i;
            yield return i;
        }
        Note("repeat:" + Count);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public IEnumerator Maybe(bool twice)
    {
        Note("maybe");
        yield return "a";
        if (!twice)
        {
            yield break;
        }
        yield return "b";
        Note("twice");
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public IEnumerator Single(object value)
    {
        yield return value;
    }
}

public static class Program
{
    static string Drain(IEnumerator e)
    {
        var parts = new List<string>();
        for (int i = 0; i < 20 && e.MoveNext(); i++)
        {
            parts.Add(e.Current == null ? "null" : e.Current.ToString());
        }
        return string.Join("|", parts);
    }

    public static void Main()
    {
        var h = new CoroutineHost();
        Console.WriteLine(Drain(h.Once()));
        h.Name = "";
        Console.WriteLine(Drain(h.Once()));
        Console.WriteLine(Drain(h.Repeat(4)));
        Console.WriteLine(Drain(h.Repeat(0)));
        Console.WriteLine(Drain(h.Maybe(false)));
        Console.WriteLine(Drain(h.Maybe(true)));
        Console.WriteLine(Drain(h.Single(42)));
        Console.WriteLine(Drain(h.Single(null)));
        Console.WriteLine(h.Log + " " + h.Count);
    }
}
