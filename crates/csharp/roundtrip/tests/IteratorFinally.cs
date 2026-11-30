// Round-trip test for iterators with try/finally around yields: using,
// foreach over an enumerable, nested try statements, yield break and
// early exits from inside them, try/catch without yields, disposing an
// iterator halfway, which must run the finally blocks, a struct's iterator
// reading its copy of the struct, and a conditional stored in a variable
// the iterator keeps.
using System;
using System.Collections.Generic;
using System.Linq;

public class Resource : IDisposable
{
    private readonly string name;
    public static List<string> Log = new List<string>();

    public Resource(string name)
    {
        this.name = name;
        Log.Add("open " + name);
    }

    public void Dispose()
    {
        Log.Add("close " + name);
    }
}

public struct Interval
{
    public int Start;
    public int End;

    public IEnumerable<int> Range()
    {
        for (int i = Start; i < End; i++)
            yield return i;
    }
}

public class Node
{
    public Node Parent;
    public string Name;

    public IEnumerable<string> Ancestors(bool self)
    {
        for (Node current = self ? this : Parent; current != null; current = current.Parent)
            yield return current.Name;
    }
}

public class Holder
{
    private int bias = 2;

    public IEnumerable<int> Guarded(int n)
    {
        Resource.Log.Add("start");
        try
        {
            for (int i = 0; i < n; i++)
                yield return i + bias;
        }
        finally
        {
            Resource.Log.Add("finally " + n);
        }
        Resource.Log.Add("end");
    }
}

public static class Program
{
    static IEnumerable<string> Using(string name)
    {
        using (var r = new Resource(name))
        {
            yield return name + "1";
            yield return name + "2";
        }
        yield return "after";
    }

    static IEnumerable<T> Each<T>(IEnumerable<T> items)
    {
        foreach (var item in items)
        {
            if (item == null)
                yield break;
            yield return item;
        }
    }

    static IEnumerable<int> Nested(int stop)
    {
        try
        {
            yield return 1;
            try
            {
                yield return 2;
                if (stop == 2)
                    yield break;
                yield return 3;
            }
            finally
            {
                Resource.Log.Add("inner");
            }
            yield return 4;
        }
        finally
        {
            Resource.Log.Add("outer");
        }
    }

    static IEnumerable<int> Caught(string[] texts)
    {
        foreach (var text in texts)
        {
            int value;
            try
            {
                value = int.Parse(text);
            }
            catch (FormatException)
            {
                value = -1;
            }
            yield return value;
        }
    }

    static IEnumerable<string> Lines(Dictionary<string, int> map)
    {
        foreach (var pair in map)
        {
            using (new Resource(pair.Key))
                yield return pair.Key + "=" + pair.Value;
        }
    }

    public static int Main()
    {
        Console.WriteLine(string.Join(",", new Holder().Guarded(3)));
        Console.WriteLine(string.Join(",", Using("u")));
        Console.WriteLine(string.Join(",", Using("v").Take(1)));
        Console.WriteLine(string.Join(",", Each(new[] { "a", "b", null, "c" })));
        Console.WriteLine(string.Join(",", Nested(0)));
        Console.WriteLine(string.Join(",", Nested(2)));
        Console.WriteLine(string.Join(",", Nested(0).Take(2)));
        Console.WriteLine(string.Join(",", Caught(new[] { "1", "x", "3" })));
        Console.WriteLine(string.Join(",", Lines(new Dictionary<string, int> { ["p"] = 1, ["q"] = 2 })));
        Console.WriteLine(string.Join(",", Lines(new Dictionary<string, int> { ["p"] = 1, ["q"] = 2 }).First()));
        Console.WriteLine(string.Join(",", new Interval { Start = 3, End = 6 }.Range()));
        var leaf = new Node { Name = "leaf", Parent = new Node { Name = "root" } };
        Console.WriteLine(string.Join(",", leaf.Ancestors(true)) + " " + string.Join(",", leaf.Ancestors(false)));
        foreach (var line in Resource.Log)
            Console.WriteLine(line);
        return 0;
    }
}
