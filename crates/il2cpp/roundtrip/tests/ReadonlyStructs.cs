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

public readonly struct PairWrapper
{
    readonly PairVal _inner;
    public PairWrapper(in PairVal inner)
    {
        _inner = inner;
    }
    [MethodImpl(MethodImplOptions.NoInlining)]
    public long Total() => _inner.A + _inner.B;
}

public class Holder
{
    public static readonly DateTime Epoch = new DateTime(1970, 1, 1, 0, 0, 0, DateTimeKind.Utc);
    public DateTime Stamp;
    public TimeSpan Delay;
    public CancellationToken Token;
    public int? Maybe;
    public long? BigMaybe;
    public KeyValuePair<string, int> Entry;
    public Guid? OptGuid;
    public PairVal Pair;
    public DateTime ReadOnlyStamp { get; }

    public Holder()
    {
        ReadOnlyStamp = new DateTime(2025, 6, 15, 12, 0, 0, DateTimeKind.Utc);
    }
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
        h.BigMaybe = default(long?);
        h.Entry = default(KeyValuePair<string, int>);
        h.OptGuid = default(Guid?);
        h.Pair = default(PairVal);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static void FillHolder(Holder h, long ticks, int val, string label, Guid? g)
    {
        h.Stamp = new DateTime(ticks);
        h.Delay = new TimeSpan(ticks);
        h.Maybe = new int?(val);
        h.BigMaybe = new long?(ticks);
        h.Entry = new KeyValuePair<string, int>(label, val);
        h.OptGuid = g;
        h.Pair = new PairVal(val, ticks);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static Guid? MakeOptGuid(bool has, int seed)
    {
        return has ? new Guid?(new Guid(seed, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11)) : default(Guid?);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static string ConsumeOptGuid(Guid? g)
    {
        return g.HasValue ? g.Value.ToString() : "none";
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static string ForwardOptGuid(bool has, int seed)
    {
        Guid? g = MakeOptGuid(has, seed);
        Guid? copy = g;
        return ConsumeOptGuid(copy);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static string ReadKvp(string k, int v)
    {
        var kv = new KeyValuePair<string, int>(k, v);
        var empty = default(KeyValuePair<string, int>);
        return kv.Key + "=" + kv.Value + "|" + (empty.Key == null) + ":" + empty.Value;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static DateTime ReadStamp(Holder h) => h.ReadOnlyStamp;

    [MethodImpl(MethodImplOptions.NoInlining)]
    static double SecondsSinceEpoch(Holder h) => (h.Stamp - Holder.Epoch).TotalSeconds;

    [MethodImpl(MethodImplOptions.NoInlining)]
    static bool IsAfterMin(Holder h) => h.Stamp > DateTime.MinValue;

    [MethodImpl(MethodImplOptions.NoInlining)]
    static CancellationToken ReadToken(Holder h) => h.Token;

    [MethodImpl(MethodImplOptions.NoInlining)]
    static bool ForwardToken(Holder h) => CheckCancelled(h.Token);

    [MethodImpl(MethodImplOptions.NoInlining)]
    static bool CheckCancelled(CancellationToken ct) => ct.IsCancellationRequested;

    [MethodImpl(MethodImplOptions.NoInlining)]
    static long WrapPair(Holder h)
    {
        PairVal p = h.Pair;
        var w = new PairWrapper(in p);
        return w.Total();
    }

    public static void Main()
    {
        Console.WriteLine(ChooseSpanTicks(true, 5));
        Console.WriteLine(ChooseSpanTicks(false, 5));
        Console.WriteLine(FormatNullable(MakeNullable(false, 10)));
        Console.WriteLine(FormatNullable(MakeNullable(true, 42)));

        var h = new Holder();
        Guid? g = MakeOptGuid(true, 7);
        FillHolder(h, 1234567L, 9, "tag", g);
        Console.WriteLine(h.Stamp.Ticks + " " + h.Delay.Ticks + " " + FormatNullable(h.Maybe) + " " + h.BigMaybe.GetValueOrDefault() + " " + h.Entry.Key + "=" + h.Entry.Value + " " + ConsumeOptGuid(h.OptGuid) + " " + h.Pair.A + "," + h.Pair.B);
        Console.WriteLine(ReadStamp(h).Ticks + " " + IsAfterMin(h) + " " + WrapPair(h));
        h.Stamp = new DateTime(1970, 1, 1, 0, 1, 40, DateTimeKind.Utc);
        Console.WriteLine((long)SecondsSinceEpoch(h) + " " + ReadToken(h).IsCancellationRequested + " " + ForwardToken(h));
        var cts = new CancellationTokenSource();
        cts.Cancel();
        h.Token = cts.Token;
        Console.WriteLine(ReadToken(h).IsCancellationRequested + " " + ForwardToken(h));
        cts.Dispose();
        ResetHolder(h);
        Console.WriteLine(h.Stamp.Ticks + " " + h.Delay.Ticks + " " + FormatNullable(h.Maybe) + " " + h.BigMaybe.HasValue + " " + (h.Entry.Key == null) + ":" + h.Entry.Value + " " + ConsumeOptGuid(h.OptGuid) + " " + h.Pair.A + "," + h.Pair.B);
        Console.WriteLine(ForwardOptGuid(true, 99));
        Console.WriteLine(ForwardOptGuid(false, 99));
        Console.WriteLine(ReadKvp("score", 77));
    }
}
