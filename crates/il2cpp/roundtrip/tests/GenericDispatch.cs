using System;
using System.Collections.Generic;
using System.Runtime.CompilerServices;

public interface IBus
{
    string Dispatch<T>(T item);
}

public interface IPairBox<T>
{
    string Combine<U>(T first, U second);
}

public class BaseNode
{
    public string Tag;
    public BaseNode(string tag) { Tag = tag; }
    public virtual string Format<T>(T value) => Tag + ":" + value;
}

public class SubNode : BaseNode, IBus
{
    public SubNode(string tag) : base(tag) { }

    public override string Format<T>(T value) => "[" + Tag + "=" + value + "]";

    public string Dispatch<T>(T item) => Tag + "->" + item;
}

public class EchoBus : IBus
{
    public string Dispatch<T>(T item) => "echo:" + item;
}

public class PairBox<T> : IPairBox<T>
{
    public string Combine<U>(T first, U second) => first + "+" + second;
}

public class SharedCache<T> where T : class
{
    public static int Hits;
    public static T Last;

    [MethodImpl(MethodImplOptions.NoInlining)]
    public static bool Update(ref T slot, T next)
    {
        if (slot != null && slot.Equals(next))
            return false;
        slot = next;
        Last = next;
        Hits++;
        return true;
    }
}

public static class Program
{
    [MethodImpl(MethodImplOptions.NoInlining)]
    static string Send(IBus bus, string a, int b)
    {
        return bus.Dispatch<string>(a) + "|" + bus.Dispatch<int>(b);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static string FormatNode(BaseNode node, string s, int n)
    {
        return node.Format<string>(s) + "|" + node.Format<int>(n);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static string RunBox(IPairBox<string> box, string a, int b, string c)
    {
        return box.Combine<int>(a, b) + "|" + box.Combine<string>(a, c);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static string ReadNode<T>(T node) where T : BaseNode
    {
        return node.Tag + "/" + node.Format<int>(7);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static string EmptyLengths()
    {
        var a = Array.Empty<string>();
        var b = Array.Empty<int>();
        return a.Length + "," + b.Length;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static string JoinNodes(BaseNode[] nodes)
    {
        string acc = "";
        for (int i = 0; i < nodes.Length; i++)
        {
            if (nodes[i] != null)
            {
                if (acc.Length > 0) acc += ";";
                acc += nodes[i].Tag;
            }
        }
        return acc;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static string LookupOrThrow(BaseNode[] nodes, int id)
    {
        if (id >= 0 && id < nodes.Length)
            return nodes[id].Tag;
        throw new ArgumentOutOfRangeException("id", string.Format("bad:{0}", id));
    }

    public static void Main()
    {
        var sub = new SubNode("S");
        var baseNode = new BaseNode("B");
        Console.WriteLine(Send(sub, "hi", 42));
        Console.WriteLine(Send(new EchoBus(), "ok", 9));
        Console.WriteLine(FormatNode(baseNode, "x", 1));
        Console.WriteLine(FormatNode(sub, "y", 2));
        Console.WriteLine(RunBox(new PairBox<string>(), "L", 5, "R"));
        Console.WriteLine(ReadNode(sub));
        Console.WriteLine(EmptyLengths());
        Console.WriteLine(JoinNodes(new BaseNode[] { baseNode, null, sub }));

        string cur = "a";
        bool c1 = SharedCache<string>.Update(ref cur, "a");
        bool c2 = SharedCache<string>.Update(ref cur, "b");
        Console.WriteLine(c1 + " " + c2 + " " + cur + " " + SharedCache<string>.Last + " " + SharedCache<string>.Hits);
        Console.WriteLine(LookupOrThrow(new BaseNode[] { baseNode }, 0));
    }
}
