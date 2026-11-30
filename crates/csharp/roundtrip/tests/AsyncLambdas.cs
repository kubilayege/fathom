// Round-trip test for async lambdas and local functions, and iterator
// local functions: static ones, closures over locals and parameters, `this`
// captures, generic local functions, and lambdas returning values.
using System;
using System.Collections.Generic;
using System.Linq;
using System.Threading.Tasks;

public class Worker
{
    private int scale = 3;

    public async Task<int> Run(int x)
    {
        Func<int, Task<int>> times = async y =>
        {
            await Task.Yield();
            return y * scale;
        };
        int a = await times(x);
        int b = await Twice(a);
        return a + b;

        async Task<int> Twice(int v)
        {
            await Task.Delay(1);
            return v * 2 + x;
        }
    }
}

public static class Program
{
    static IEnumerable<int> Evens(int limit)
    {
        return Generate();

        IEnumerable<int> Generate()
        {
            for (int i = 0; i < limit; i += 2)
                yield return i;
        }
    }

    static List<int> Above(int[] items, int floor)
    {
        var seen = new List<int>();
        foreach (var x in Pick(items))
            seen.Add(x);
        return seen;

        IEnumerable<int> Pick(int[] source)
        {
            foreach (var item in source)
                if (item > floor)
                    yield return item;
        }
    }

    static IEnumerable<T> Repeat<T>(T value, int count)
    {
        IEnumerable<T> Inner()
        {
            for (int i = 0; i < count; i++)
                yield return value;
        }
        return Inner();
    }

    public static async Task<int> Main()
    {
        Func<Task> say = async () =>
        {
            await Task.Delay(1);
            Console.WriteLine("said");
        };
        await say();
        int total = 0;
        Func<int, Task> add = async n =>
        {
            await Task.Yield();
            total += n;
        };
        await add(4);
        await add(5);
        Console.WriteLine(total);
        Console.WriteLine(await new Worker().Run(2));
        Console.WriteLine(string.Join(",", Evens(7)));
        Console.WriteLine(string.Join(",", Repeat("z", 3)));
        Console.WriteLine(string.Join(",", Above(new[] { 1, 5, 2, 8 }, 2)));
        var results = await Task.WhenAll(new[] { 1, 2, 3 }.Select(async i =>
        {
            await Task.Delay(i);
            return i * i;
        }));
        Console.WriteLine(string.Join(",", results));
        return 0;
    }
}
