// Round-trip test for expression trees built by the compiler: members the
// lambda reads (fields, captured variables, properties), methods and
// constructors it calls, which IL names by their handles and the
// decompiled code finds by reflection.
using System;
using System.Collections.Generic;
using System.Linq.Expressions;

public class Box
{
    public int Size = 3;
    public static int Twice(int x) => x * 2;
    public int Grow(int by) => Size + by;
    public Box() { }
    public Box(int size) { Size = size; }
}

public static class Program
{
    public static int Main()
    {
        int captured = 5;
        Expression<Func<string, int>> length = s => s.Length + Math.Max(captured, 2);
        Console.WriteLine(length.Compile()("abcd"));
        Expression<Func<Box, int>> calls = b => Box.Twice(b.Size) + b.Grow(1);
        Console.WriteLine(calls.Compile()(new Box()));
        Expression<Func<int, Box>> make = n => new Box(n);
        Console.WriteLine(make.Compile()(7).Size);
        Expression<Func<List<int>>> list = () => new List<int> { 1, 2, 3 };
        Console.WriteLine(list.Compile()().Count);
        Console.WriteLine(length.ToString().Contains("Length"));
        return 0;
    }
}
