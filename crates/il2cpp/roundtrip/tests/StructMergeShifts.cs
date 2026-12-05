// IL2CPP round-trip test: structs of several fields merged across branches
// (a `Nullable<int>` that is null on one path, a pair of ints, a pair of
// floats) whose fields the code reads from the merged register by shifts
// and by its low bytes. Each read is the field, sign- or zero-extended as
// the shift is, never the struct shifted as a number.
using System;
using System.Collections.Generic;
using System.Runtime.CompilerServices;

public struct Pair
{
    public int Low;
    public int High;
}

public struct Lanes
{
    public float X;
    public float Y;
}

public sealed class Claim
{
    public List<int> Claimed;
}

public sealed class Entity
{
    public Claim FreeClaim;
    public Claim PassClaim;
    public long Coins;
}

public readonly struct EventEnd
{
    public readonly string Name;
    public readonly long Id, Total, Free, Pass, Coins;

    public EventEnd(string name, long id, long total, long free, long pass, long coins)
    {
        Name = name;
        Id = id;
        Total = total;
        Free = free;
        Pass = pass;
        Coins = coins;
    }
}

public static class Program
{
    [MethodImpl(MethodImplOptions.NoInlining)]
    static EventEnd RollOver(Entity entity, int id, long total)
    {
        // Two `int?` from nested null-conditionals, read back as longs.
        int? free = entity.FreeClaim?.Claimed?.Count;
        int? pass = entity.PassClaim?.Claimed?.Count;
        return new EventEnd("end", id, total, free.GetValueOrDefault(), pass.GetValueOrDefault(), entity.Coins);
    }

    static string Text(EventEnd e) => e.Name + " " + e.Id + " " + e.Total + " " + e.Free + " " + e.Pass + " " + e.Coins;

    [MethodImpl(MethodImplOptions.NoInlining)]
    static void Report(string what, long a, long b)
    {
        Console.WriteLine(what + ": " + a + " " + b);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static void Counts(List<int> first, List<int> second)
    {
        int? a = first == null ? null : first.Count;
        int? b = null;
        if (second != null)
        {
            b = second.Count - 3;
        }
        Report("counts", a.GetValueOrDefault(), b ?? 0);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static void Pairs(bool left, int x, int y)
    {
        Pair p;
        if (left)
        {
            p.Low = x;
            p.High = -y;
        }
        else
        {
            p.Low = -x;
            p.High = y;
        }
        Report("pairs", p.Low, p.High);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static Lanes Make(float x, float y)
    {
        Lanes l;
        l.X = x;
        l.Y = y;
        return l;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static void Floats(bool flip, float x, float y)
    {
        Lanes l = flip ? Make(y, x) : Make(x, y);
        Report("lanes", BitConverter.SingleToInt32Bits(l.X), BitConverter.SingleToInt32Bits(l.Y));
        Console.WriteLine("lanes: " + l.X + " " + l.Y);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static List<int> Of(params int[] items) => new List<int>(items);

    public static void Main()
    {
        Counts(Of(1, 2, 3), Of(4));
        Counts(null, Of());
        Counts(Of(), null);
        Pairs(true, 7, 9);
        Pairs(false, 7, 9);
        Pairs(true, int.MinValue + 1, int.MaxValue);
        Floats(false, 1.5f, -2.25f);
        Floats(true, 1.5f, -2.25f);
        var entity = new Entity { FreeClaim = new Claim { Claimed = Of(1, 2) }, PassClaim = new Claim(), Coins = -40 };
        Console.WriteLine(Text(RollOver(entity, 3, 1L << 40)));
        entity.PassClaim.Claimed = Of(5, 6, 7);
        entity.FreeClaim = null;
        Console.WriteLine(Text(RollOver(entity, -1, -2)));
    }
}
