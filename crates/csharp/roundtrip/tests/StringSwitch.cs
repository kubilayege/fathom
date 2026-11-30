// Round-trip test for switches on strings, which the compiler turns into a
// decision tree on the length and characters (or the hash) before
// comparing whole strings: many cases, cases sharing code, `case null`,
// switches in loops with break and continue, two-case switches the
// compiler writes as plain comparisons, and sections that only break
// beside a default that throws (on strings and on integers).
using System;
using System.Collections.Generic;

public static class Program
{
    static int Small(string s)
    {
        switch (s)
        {
            case "a": return 1;
            case "b": return 2;
            default: return 0;
        }
    }

    static string Big(string s)
    {
        switch (s)
        {
            case "alpha": return "A";
            case "beta": return "B";
            case "gamma": return "G";
            case "delta": return "D";
            case "epsilon": return "E";
            case "zeta": return "Z";
            case "eta": case "theta": return "H";
            case null: return "null";
            default: return "?";
        }
    }

    static int Count(IEnumerable<string> words)
    {
        int score = 0;
        foreach (var w in words)
        {
            switch (w)
            {
                case "one": score += 1; break;
                case "two": score += 2; break;
                case "three": score += 3; break;
                case "four": score += 4; break;
                case "five": score += 5; break;
                case "six": score += 6; break;
                case "skip": continue;
                case "stop": return score;
                default: score += 100; break;
            }
            score *= 2;
        }
        return score;
    }

    static int Kind(int k, int v)
    {
        switch (k)
        {
            case 0: v += 1; break;
            case 1: v *= 2; break;
            case 2: break;
            case 3: v -= 3; break;
            default: throw new ArgumentException("k");
        }
        return v;
    }

    static int Unit(string unit, int v)
    {
        switch (unit)
        {
            case "kilo": v *= 1000; break;
            case "mega": v *= 1000000; break;
            case "one": break;
            case "milli": v /= 1000; break;
            case "centi": v /= 100; break;
            case "deci": v /= 10; break;
            case "hecto": v *= 100; break;
            case "giga": v *= 1000000000; break;
            default: throw new ArgumentException(unit);
        }
        return v;
    }

    public static int Main()
    {
        Console.WriteLine(Kind(0, 5) + " " + Kind(1, 5) + " " + Kind(2, 5) + " " + Kind(3, 5));
        Console.WriteLine(Unit("kilo", 7) + " " + Unit("one", 7) + " " + Unit("deci", 70));
        try { Kind(9, 1); } catch (ArgumentException) { Console.WriteLine("bad kind"); }
        try { Unit("x", 1); } catch (ArgumentException) { Console.WriteLine("bad unit"); }
        Console.WriteLine(Small("a") + Small("b") + Small("c"));
        foreach (var s in new[] { "alpha", "beta", "gamma", "delta", "epsilon", "zeta", "eta", "theta", null, "x", "" })
            Console.WriteLine(Big(s));
        Console.WriteLine(Count(new[] { "one", "skip", "two", "x", "six", "five", "four", "three" }));
        Console.WriteLine(Count(new[] { "two", "stop", "one" }));
        return 0;
    }
}
