// Round-trip test for lambdas: static ones (cached delegates), closures
// over locals and parameters, per-iteration captures in loops, captures
// modified after the lambda is made, nested lambdas, `this` captures, and
// lambdas in generic methods.
using System;
using System.Collections.Generic;
using System.Linq;

public class Counter
{
    private int count;
    public Func<int> Incrementer() => () => ++count;
    public Action<int> Adder(int scale) => n => count += n * scale;
    public int Count => count;
}

// A delegate over a base class method: bound without virtual dispatch.
public class Animal
{
    public virtual string Speak() => "...";
}

public class Dog : Animal
{
    public override string Speak()
    {
        Func<string> inherited = base.Speak;
        return "woof/" + inherited();
    }
}

public static class Program
{
    static int Apply(Func<int, int> f, int x) => f(x);

    static List<Func<int>> PerIteration()
    {
        var list = new List<Func<int>>();
        for (int i = 0; i < 3; i++)
        {
            int copy = i * 10;
            list.Add(() => copy + 1);
        }
        foreach (var word in new[] { "a", "bb", "ccc" })
        {
            list.Add(() => word.Length);
        }
        return list;
    }

    static Func<int> Modified()
    {
        int value = 1;
        Func<int> read = () => value;
        value = 42;
        return read;
    }

    static Func<int, Func<int, int>> Curried(int bias) => a => b => a * b + bias;

    // A captured parameter changed after the lambda is made.
    static Func<int> ParameterModified(int p)
    {
        Func<int> read = () => p;
        p += 5;
        return read;
    }

    // Closures at three levels, each lambda reading all of them.
    static int Levels(int x)
    {
        int local = x * 2;
        Func<int, int> outer = y =>
        {
            int inner = y + local;
            Func<int, int> deepest = z => z + inner + local + x;
            return deepest(1);
        };
        return outer(2);
    }

    static IEnumerable<T> Where<T>(IEnumerable<T> items, Func<T, bool> keep)
    {
        var result = new List<T>();
        foreach (var item in items) if (keep(item)) result.Add(item);
        return result;
    }

    static string Generic<T>(T[] items, T skip) where T : IEquatable<T>
        => string.Join(",", Where(items, x => !x.Equals(skip)));

    public static int Main()
    {
        Console.WriteLine(Apply(x => x * x, 7));
        Console.WriteLine(string.Join(",", PerIteration().Select(f => f())));
        Console.WriteLine(Modified()());
        Console.WriteLine(Curried(3)(4)(5));
        Console.WriteLine(ParameterModified(1)());
        Console.WriteLine(Levels(10));
        Console.WriteLine(new Dog().Speak());
        Console.WriteLine(Generic(new[] { 1, 2, 3, 2 }, 2));
        var counter = new Counter();
        var inc = counter.Incrementer();
        inc(); inc();
        counter.Adder(10)(2);
        Console.WriteLine(counter.Count);
        int total = 0;
        Action<int> add = delegate (int n) { total += n; };
        for (int i = 1; i <= 4; i++) add(i);
        Console.WriteLine(total);
        Func<int, int> fact = null;
        fact = n => n <= 1 ? 1 : n * fact(n - 1);
        Console.WriteLine(fact(6));
        var words = new[] { "pear", "fig", "banana" }.OrderBy(w => w.Length).ThenBy(w => w).ToArray();
        Console.WriteLine(string.Join(" ", words));
        return 0;
    }
}
