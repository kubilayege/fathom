// IL2CPP round-trip test: fields of generic types, whose offsets the
// runtime works out per instance: a generic class over a reference, an
// int and a long, a class deriving from a generic instance, generic
// structs passed and returned by value, and the struct enumerators of
// List<T> and Dictionary<K, V>.
using System;
using System.Collections.Generic;
using System.Runtime.CompilerServices;

public class Box<T>
{
    public T Value;
    public int Count;

    public Box(T value)
    {
        Value = value;
        Count = 1;
    }
}

public class Named : Box<string>
{
    public long Id;

    public Named(string name, long id) : base(name)
    {
        Id = id;
    }
}

public class Node<T> where T : class
{
    public T Item;
    public Node<T> Next;
}

public struct Pair<A, B>
{
    public A First;
    public B Second;

    public Pair(A first, B second)
    {
        First = first;
        Second = second;
    }
}

public static class Program
{
    [MethodImpl(MethodImplOptions.NoInlining)]
    static int Sum(Box<int> b)
    {
        return b.Value + b.Count;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static string Text(Box<string> b)
    {
        return b.Value + b.Count;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static long Weigh(Box<long> b)
    {
        b.Count++;
        return b.Value * b.Count;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static long Describe(Named n)
    {
        return n.Id + n.Count + n.Value.Length;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static int Walk(Node<string> n)
    {
        int length = 0;
        while (n != null)
        {
            length += n.Item.Length;
            n = n.Next;
        }
        return length;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static Pair<int, double> Make(int a, double b)
    {
        return new Pair<int, double>(a, b);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static double Add(Pair<int, double> p)
    {
        return p.First + p.Second;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static Pair<byte, long> Wide(byte a, long b)
    {
        return new Pair<byte, long>(a, b);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static string Join(Pair<string, string> p)
    {
        return p.First + p.Second;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static int Names(List<string> names)
    {
        int total = 0;
        foreach (var n in names)
            total += n.Length;
        return total;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static int Values(Dictionary<string, int> d)
    {
        int total = 0;
        foreach (var kv in d)
            total += kv.Key.Length * kv.Value;
        return total;
    }

    public static int Main()
    {
        Console.WriteLine(Sum(new Box<int>(41)));
        Console.WriteLine(Text(new Box<string>("box")));
        Console.WriteLine(Weigh(new Box<long>(1L << 40)));
        Console.WriteLine(Describe(new Named("seven", 100)));
        var list = new Node<string> { Item = "ab", Next = new Node<string> { Item = "cde" } };
        Console.WriteLine(Walk(list));
        var p = Make(3, 0.25);
        Console.WriteLine(p.First + " " + p.Second + " " + Add(p));
        var w = Wide(200, -5);
        Console.WriteLine(w.First + " " + w.Second);
        // References share one compiled Pair constructor, which stands for
        // the generic definition.
        Console.WriteLine(Join(new Pair<string, string>("x", "y")));
        // Built without List<T>.Add, whose inlined code reads private
        // fields.
        Console.WriteLine(Names(new List<string>(new[] { "one", "three", "five" })));
        var d = new Dictionary<string, int>();
        d["a"] = 2;
        d["bb"] = 3;
        Console.WriteLine(Values(d));
        return 0;
    }
}
