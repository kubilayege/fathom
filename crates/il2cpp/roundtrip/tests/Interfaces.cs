// IL2CPP round-trip test: calls through interfaces, which the generated
// code dispatches by walking the object's interface offsets: a plain
// interface, a property, a generic interface over a reference and an int,
// an interface that extends another, an explicit implementation, and the
// base library's IList<T> and IDisposable.
using System;
using System.Collections.Generic;
using System.Runtime.CompilerServices;

public interface IShape
{
    float Area();
    string Name { get; }
}

public interface ISolid : IShape
{
    float Volume(float depth);
}

public interface IStore<T>
{
    T Get(int index);
    void Put(T item);
    int Count { get; }
}

public class Square : ISolid
{
    public float Side;

    public Square(float side)
    {
        Side = side;
    }

    public float Area()
    {
        return Side * Side;
    }

    public string Name
    {
        get { return "square"; }
    }

    public float Volume(float depth)
    {
        return Area() * depth;
    }
}

public class Circle : IShape
{
    public float Radius;

    float IShape.Area()
    {
        return 3f * Radius * Radius;
    }

    string IShape.Name
    {
        get { return "circle"; }
    }
}

// Generic classes read their type arguments from the class's runtime
// generic context, which the lifter does not model yet: the stores are
// not generic.
public class Names : IStore<string>
{
    string[] items = new string[4];
    int count;

    public string Get(int index)
    {
        return items[index];
    }

    public void Put(string item)
    {
        items[count++] = item;
    }

    public int Count
    {
        get { return count; }
    }
}

public class Numbers : IStore<int>
{
    int[] items = new int[4];
    int count;

    public int Get(int index)
    {
        return items[index];
    }

    public void Put(int item)
    {
        items[count++] = item;
    }

    public int Count
    {
        get { return count; }
    }
}

public class Counter : IDisposable
{
    public static int Disposed;

    public void Dispose()
    {
        Disposed++;
    }
}

public static class Program
{
    [MethodImpl(MethodImplOptions.NoInlining)]
    static string Describe(IShape s)
    {
        return s.Name + " " + s.Area();
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static float Fill(ISolid s, float depth)
    {
        return s.Volume(depth) + s.Area();
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static string Last(IStore<string> store)
    {
        return store.Get(store.Count - 1);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static int Sum(IStore<int> store)
    {
        int total = 0;
        for (int i = 0; i < store.Count; i++)
            total += store.Get(i);
        return total;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static void Add(IStore<int> store, int n)
    {
        store.Put(n);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static string First(IList<string> list)
    {
        return list[0] + list.Count;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static void Close(IDisposable d)
    {
        d.Dispose();
    }

    // An interface call on what another interface call returns: the
    // second walks the class of the object the first gave.
    [MethodImpl(MethodImplOptions.NoInlining)]
    static int Chain(IEnumerable<IShape> shapes)
    {
        IEnumerator<IShape> e = shapes.GetEnumerator();
        int total = 0;
        while (e.MoveNext())
        {
            total = total * 10 + e.Current.Name.Length;
        }
        e.Dispose();
        return total;
    }

    public static int Main()
    {
        Console.WriteLine(Chain(new IShape[] { new Square(1), new Circle() }));
        Console.WriteLine(Describe(new Square(2)));
        Console.WriteLine(Describe(new Circle { Radius = 1 }));
        Console.WriteLine(Fill(new Square(3), 2));
        var names = new Names();
        names.Put("a");
        names.Put("b");
        Console.WriteLine(Last(names));
        var numbers = new Numbers();
        Add(numbers, 4);
        Add(numbers, 5);
        Console.WriteLine(Sum(numbers));
        Console.WriteLine(First(new[] { "x", "y" }));
        Close(new Counter());
        Console.WriteLine(Counter.Disposed);
        return 0;
    }
}
