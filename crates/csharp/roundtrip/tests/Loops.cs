// Round-trip test for loops: for loops (with break, continue, nested,
// counters used after the loop, steps other than one), foreach over arrays
// and strings (with break and continue), compound assignments, returns
// from inside foreach and using bodies, and a finally that changes the
// variable returned after it.
using System;
using System.Collections.Generic;

public static class Program
{
    static int SumArray(int[] items)
    {
        int total = 0;
        foreach (int item in items)
            total += item;
        return total;
    }

    static int CountVowels(string text)
    {
        int count = 0;
        foreach (char c in text)
        {
            if ("aeiou".IndexOf(c) < 0)
                continue;
            count++;
        }
        return count;
    }

    static string FirstLong(string[] words)
    {
        foreach (var word in words)
        {
            if (word.Length > 3)
                return word;
        }
        return "-";
    }

    static int Grid(int n)
    {
        int cells = 0;
        for (int i = 0; i < n; i++)
        {
            for (int j = i; j < n; j += 2)
            {
                if (j == 5)
                    break;
                if ((i + j) % 3 == 0)
                    continue;
                cells += i * j;
            }
        }
        return cells;
    }

    static int LastIndex(int[] items, int value)
    {
        int i;
        for (i = items.Length - 1; i >= 0; i--)
        {
            if (items[i] == value)
                break;
        }
        return i;
    }

    static int Compound(int x)
    {
        x *= 3;
        x -= 2;
        x <<= 1;
        x ^= 5;
        x %= 7;
        x -= x - 1;
        return x;
    }

    static int FirstOver(List<int> items, int limit)
    {
        foreach (var item in items)
        {
            if (item > limit)
                return item;
        }
        return -1;
    }

    static string ReadFirst(string text)
    {
        using (var reader = new System.IO.StringReader(text))
        {
            string line = reader.ReadLine();
            if (line == null)
                return "<empty>";
            return line.ToUpperInvariant();
        }
    }

    static int Overwritten()
    {
        int x = 1;
        try
        {
            x = 5;
            goto done;
        }
        finally
        {
            x = 6;
        }
    done:
        return x;
    }

    public static int Main()
    {
        Console.WriteLine(FirstOver(new List<int> { 1, 5, 9 }, 4) + " " + FirstOver(new List<int> { 1 }, 4));
        Console.WriteLine(ReadFirst("ab\ncd") + " " + ReadFirst(""));
        Console.WriteLine(Overwritten());
        Console.WriteLine(SumArray(new[] { 1, 2, 3, 4 }));
        Console.WriteLine(CountVowels("decompiler"));
        Console.WriteLine(FirstLong(new[] { "a", "bb", "cccc", "ddddd" }));
        Console.WriteLine(Grid(8));
        Console.WriteLine(LastIndex(new[] { 4, 5, 4, 6 }, 4) + " " + LastIndex(new[] { 1 }, 9));
        Console.WriteLine(Compound(10));
        var list = new List<int>();
        for (int k = 10; k > 0; k -= 3)
            list.Add(k);
        Console.WriteLine(string.Join(",", list));
        return 0;
    }
}
