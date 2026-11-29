// Round-trip test for iterators written back with yield: instance and
// static iterators, arguments changed in the body, yield break, early
// exits, IEnumerator and non-generic IEnumerable iterators, generic
// iterators, and enumerating one twice.
using System;
using System.Collections;
using System.Collections.Generic;
using System.Linq;

public class Holder
{
    private int bias = 3;

    public IEnumerable<int> Range(int start, int count)
    {
        for (int i = 0; i < count; i++)
        {
            if (i == 5)
                yield break;
            yield return start + i + bias;
        }
        yield return -1;
    }

    public IEnumerator<string> GetLetters()
    {
        yield return "x";
        bias++;
        yield return "y" + bias;
    }
}

public static class Program
{
    static IEnumerable<string> Words()
    {
        yield return "a";
        yield return "b";
    }

    static IEnumerable<T> Twice<T>(IEnumerable<T> items, Func<T, bool> keep)
    {
        foreach (var item in items.ToArray())
        {
            if (!keep(item))
                continue;
            yield return item;
            yield return item;
        }
    }

    static IEnumerable Halve(int n)
    {
        while (n > 1)
        {
            n /= 2;
            yield return n;
        }
    }

    static IEnumerable<int> Empty(bool stop)
    {
        if (stop)
            yield break;
        yield return 1;
    }

    public static int Main()
    {
        var holder = new Holder();
        var range = holder.Range(10, 8);
        Console.WriteLine(string.Join(",", range));
        Console.WriteLine(string.Join(",", range));
        Console.WriteLine(string.Join(",", Words()));
        Console.WriteLine(string.Join(",", Twice(new[] { 1, 2, 3, 4 }, x => x % 2 == 0)));
        Console.WriteLine(string.Join(",", Halve(50).Cast<int>()));
        Console.WriteLine(Empty(true).Count() + " " + Empty(false).Count());
        var e = holder.GetLetters();
        while (e.MoveNext())
            Console.WriteLine(e.Current);
        return 0;
    }
}
