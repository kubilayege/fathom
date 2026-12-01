// IL2CPP round-trip test: evaluation order. The lifter leaves values on
// the IL stack for the expressions that use them, so reads must stay
// before the calls that change what they read, operands in their order,
// and swaps through temporaries intact.
using System;
using System.Runtime.CompilerServices;

public class Counter
{
    public int Value;
    public Counter Next;

    [MethodImpl(MethodImplOptions.NoInlining)]
    public int Bump()
    {
        Value++;
        return Value;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public Counter Add(int by)
    {
        Value += by;
        return this;
    }
}

public struct Two
{
    public long A;
    public long B;
}

public static class Program
{
    static string trace = "";

    [MethodImpl(MethodImplOptions.NoInlining)]
    static int Log(string tag, int value)
    {
        trace += tag;
        return value;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static int Combine(int a, int b, int c)
    {
        return a * 100 + b * 10 + c;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static int ReadAroundBump(Counter c)
    {
        int before = c.Value;
        int bumped = c.Bump();
        int after = c.Value;
        return Combine(before, bumped, after);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static int Operands(Counter c)
    {
        return Log("a", c.Value) - Log("b", c.Bump()) * Log("c", c.Value);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static int Nested(Counter c)
    {
        return Combine(Log("d", c.Value), Combine(Log("e", c.Bump()), 0, Log("f", c.Value)), c.Bump());
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static Two Swap(Two t)
    {
        Two r;
        r.A = t.B * 3;
        r.B = t.A - t.B;
        return r;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static long Rotate(long a, long b, long c)
    {
        long t = a;
        a = b;
        b = c;
        c = t;
        return a * 100 + b * 10 + c;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static bool Both(Counter c)
    {
        return Log("g", c.Value) > 0 && Log("h", c.Bump()) > 3;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static int Chain(Counter c)
    {
        return c.Add(1).Add(c.Value).Add(2).Value;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static int Linked(Counter c)
    {
        Counter next = c.Next;
        c.Next = null;
        return next.Value + (c.Next == null ? 1 : 0);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static int Elements(int[] a, int i)
    {
        int old = a[i];
        a[i] = a[i + 1];
        a[i + 1] = old;
        return a[i] * 10 + a[i + 1];
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static void Measure(int k, out int w, out int h, out int d, out int e)
    {
        w = k;
        h = k * 2;
        d = k * 3;
        e = k * 4;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static int Pick(int a, int b)
    {
        return a * 10 + b;
    }

    // Out variables the compiler keeps side by side in one stack word.
    [MethodImpl(MethodImplOptions.NoInlining)]
    static int Outs(int k)
    {
        Measure(k, out int w, out int h, out int d, out int e);
        return Pick(w, h) * 1000 + Pick(e, d);
    }

    public static int Main()
    {
        var c = new Counter { Value = 1 };
        Console.WriteLine(ReadAroundBump(c));
        Console.WriteLine(Operands(c) + " " + trace);
        trace = "";
        Console.WriteLine(Nested(c) + " " + trace);
        var t = Swap(new Two { A = 2, B = 5 });
        Console.WriteLine(t.A + " " + t.B);
        Console.WriteLine(Rotate(1, 2, 3));
        trace = "";
        Console.WriteLine(Both(c) + " " + trace);
        Console.WriteLine(Chain(new Counter { Value = 3 }));
        Console.WriteLine(Linked(new Counter { Next = new Counter { Value = 7 } }));
        Console.WriteLine(Elements(new[] { 1, 2, 3 }, 1));
        Console.WriteLine(Outs(2));
        return 0;
    }
}
