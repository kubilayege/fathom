// IL2CPP round-trip test: arithmetic, branches and loops, instance and
// static fields, objects and constructors, strings, virtual calls and
// arrays, with no exception handling.
using System;

public class Counter
{
    public static int Created;
    private int value;
    private readonly int step;

    public Counter(int start, int step)
    {
        value = start;
        this.step = step;
        Created++;
    }

    public int Next()
    {
        value += step;
        return value;
    }

    public virtual string Describe()
    {
        return "Counter at " + value;
    }
}

public class Doubler : Counter
{
    public Doubler(int start) : base(start, 2) { }

    public override string Describe()
    {
        return "Doubler, " + base.Describe();
    }
}

public static class Program
{
    static int Add(int a, int b) => a + b;

    static long Mix(int a, long b, short c) => a * b - c;

    static double Average(int[] items)
    {
        if (items.Length == 0)
            return 0;
        long sum = 0;
        for (int i = 0; i < items.Length; i++)
            sum += items[i];
        return (double)sum / items.Length;
    }

    static int Classify(int x)
    {
        if (x < 0)
            return -1;
        if (x == 0)
            return 0;
        return x > 100 ? 2 : 1;
    }

    static int Collatz(long n)
    {
        int steps = 0;
        while (n != 1)
        {
            n = (n & 1) == 0 ? n / 2 : 3 * n + 1;
            steps++;
        }
        return steps;
    }

    static float Scale(float x, float factor) => x * factor + 0.5f;

    static string Label(bool flag, string name) => flag ? name.ToUpper() : name;

    static int[] Squares(int count)
    {
        var result = new int[count];
        for (int i = 0; i < count; i++)
            result[i] = i * i;
        return result;
    }

    public static int Main()
    {
        Console.WriteLine(Add(2, 3));
        Console.WriteLine(Mix(7, 1000000000000L, 5));
        Console.WriteLine(Average(new[] { 1, 2, 3, 4 }));
        Console.WriteLine(Classify(-5) + " " + Classify(0) + " " + Classify(7) + " " + Classify(700));
        Console.WriteLine(Collatz(27));
        Console.WriteLine(Scale(1.5f, 3f));
        Console.WriteLine(Label(true, "abc") + Label(false, "Def"));
        var squares = Squares(5);
        Console.WriteLine(squares[4] + squares.Length);
        var counter = new Counter(10, 3);
        counter.Next();
        Console.WriteLine(counter.Next());
        Counter doubler = new Doubler(1);
        doubler.Next();
        Console.WriteLine(doubler.Describe());
        Console.WriteLine(counter.Describe());
        Console.WriteLine(Counter.Created);
        return 0;
    }
}
