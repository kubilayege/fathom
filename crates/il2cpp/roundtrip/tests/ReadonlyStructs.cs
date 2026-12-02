using System;
using System.Collections.Generic;
using System.Runtime.CompilerServices;
using System.Threading;

public readonly struct PairVal
{
    public readonly int A;
    public readonly long B;
    public PairVal(int a, long b)
    {
        A = a;
        B = b;
    }
}

public class Holder
{
    public DateTime Stamp;
    public TimeSpan Delay;
    public CancellationToken Token;
    public int? Maybe;
    public PairVal Pair;
}

public static class Program
{
    [MethodImpl(MethodImplOptions.NoInlining)]
    static TimeSpan GetSpan(int sec) => TimeSpan.FromSeconds(sec);

    [MethodImpl(MethodImplOptions.NoInlining)]
    static long ChooseSpanTicks(bool empty, int sec)
    {
        TimeSpan ts = empty ? TimeSpan.Zero : GetSpan(sec);
        return ts.Ticks;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static string FormatNullable(int? x)
    {
        return x.HasValue + ":" + x.GetValueOrDefault();
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static int? MakeNullable(bool ok, int v)
    {
        return ok ? new int?(v) : default(int?);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static void ResetHolder(Holder h)
    {
        h.Stamp = default(DateTime);
        h.Delay = default(TimeSpan);
        h.Token = default(CancellationToken);
        h.Maybe = default(int?);
        h.Pair = default(PairVal);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static void FillHolder(Holder h, long ticks, int val)
    {
        h.Stamp = new DateTime(ticks);
        h.Delay = new TimeSpan(ticks);
        h.Maybe = new int?(val);
        h.Pair = new PairVal(val, ticks);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static string ReadKvp(string k, int v)
    {
        var kv = new KeyValuePair<string, int>(k, v);
        var empty = default(KeyValuePair<string, int>);
        return kv.Key + "=" + kv.Value + "|" + (empty.Key == null) + ":" + empty.Value;
    }

    public static void Main()
    {
        Console.WriteLine(ChooseSpanTicks(true, 5));
        Console.WriteLine(ChooseSpanTicks(false, 5));
        Console.WriteLine(FormatNullable(MakeNullable(false, 10)));
        Console.WriteLine(FormatNullable(MakeNullable(true, 42)));

        var h = new Holder();
        FillHolder(h, 1234567L, 9);
        Console.WriteLine(h.Stamp.Ticks + " " + h.Delay.Ticks + " " + FormatNullable(h.Maybe) + " " + h.Pair.A + "," + h.Pair.B);
        ResetHolder(h);
        Console.WriteLine(h.Stamp.Ticks + " " + h.Delay.Ticks + " " + FormatNullable(h.Maybe) + " " + h.Pair.A + "," + h.Pair.B);
        Console.WriteLine(ReadKvp("score", 77));
    }
}
