// Round-trip test for local functions: ones that capture nothing, ones
// capturing locals and parameters (passed to them in a struct), ones
// capturing `this`, ones also used as delegates (kept in a class), recursive
// and generic ones, two with the same name in different methods, ones
// capturing a variable of a loop body, async ones and iterators.
using System;
using System.Collections.Generic;
using System.Linq;

public class Calculator
{
    private int offset = 10;

    public int Apply(int x)
    {
        return Twice(x) + Shift(x);

        int Twice(int v) => v * 2;
        int Shift(int v) => v + offset;
    }

    public int Sum(int[] items, int bonus)
    {
        int total = 0;
        foreach (var item in items)
            Add(item);
        return total;

        void Add(int v)
        {
            total += v + bonus;
        }
    }
}

public static class Program
{
    static int Factorial(int n)
    {
        return Go(n);

        static int Go(int k) => k <= 1 ? 1 : k * Go(k - 1);
    }

    static List<string> Labels(IEnumerable<int> numbers, string prefix)
    {
        return numbers.Select(Label).ToList();

        string Label(int n) => prefix + n;
    }

    static T Pick<T>(T a, T b, bool first)
    {
        return Choose(first);

        T Choose(bool which) => which ? a : b;
    }

    static int Count(string text)
    {
        int vowels = 0;
        int others = 0;
        foreach (char c in text)
            Visit(c);
        return vowels * 100 + others;

        void Visit(char c)
        {
            if ("aeiou".IndexOf(c) >= 0)
                vowels++;
            else
                others++;
        }
    }

    static int Rows(int[] widths)
    {
        int sum = 0;
        foreach (var w in widths)
        {
            int scaled = w * 10;
            sum += Pad(1) + Pad(2);

            int Pad(int extra) => scaled + extra;
        }
        return sum;
    }

    static async System.Threading.Tasks.Task<int> Later(int x)
    {
        return await Add(1) + await Add(2);

        async System.Threading.Tasks.Task<int> Add(int y)
        {
            await System.Threading.Tasks.Task.Yield();
            return x + y;
        }
    }

    static System.Threading.Tasks.Task<int> Start(int x)
    {
        return Run();

        async System.Threading.Tasks.Task<int> Run()
        {
            await System.Threading.Tasks.Task.Yield();
            return x * 3;
        }
    }

    static int Evens(int limit)
    {
        return Generate().Sum();

        IEnumerable<int> Generate()
        {
            for (int i = 0; i < limit; i += 2)
                yield return i;
        }
    }

    static int Other()
    {
        return Twice(4);

        static int Twice(int v) => v + v;
    }

    public static int Main()
    {
        var calc = new Calculator();
        Console.WriteLine(calc.Apply(3));
        Console.WriteLine(calc.Sum(new[] { 1, 2, 3 }, 1));
        Console.WriteLine(Factorial(5));
        Console.WriteLine(string.Join(",", Labels(new[] { 1, 2 }, "n")));
        Console.WriteLine(Pick("a", "b", false));
        Console.WriteLine(Count("decompiler"));
        Console.WriteLine(Other());
        Console.WriteLine(Rows(new[] { 1, 2, 3 }));
        Console.WriteLine(Later(5).Result);
        Console.WriteLine(Evens(9));
        Console.WriteLine(Start(4).Result);
        return 0;
    }
}
