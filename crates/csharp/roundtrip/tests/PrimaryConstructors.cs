// Round-trip test for primary constructors whose parameters only
// initialize fields, which C# compilers set before the base constructor
// runs, and whose parameters are captured for members.
using System;

public abstract class Visitor
{
    protected Visitor(string name) { Console.WriteLine("Visitor " + name + " sees " + Describe()); }
    protected abstract string Describe();
}

public sealed class Counter(int start, string label) : Visitor(label)
{
    private readonly int first = start * 2;
    private readonly string text = label.ToUpper();
    protected override string Describe() => first + ":" + text;
    public int First => first;
}

public class Plain(int a, int b)
{
    public int Sum = a + b;
    public Plain(int a) : this(a, 100) { }
}

public class Captured(int seed)
{
    public int Next() => ++seed;
}

public static class Program
{
    public static int Main()
    {
        var c = new Counter(5, "abc");
        Console.WriteLine(c.First);
        Console.WriteLine(new Plain(1, 2).Sum + " " + new Plain(7).Sum);
        var k = new Captured(10);
        k.Next();
        Console.WriteLine(k.Next());
        return 0;
    }
}
