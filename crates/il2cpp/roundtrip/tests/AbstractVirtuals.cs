using System;
using System.Runtime.CompilerServices;

public abstract class SyncBase
{
    public abstract string Kind { get; }
    public abstract int Sync(int input);
    public abstract void Notify(string tag);
}

public abstract class TimedSync : SyncBase
{
    public abstract int TimeoutMs();
}

public class FastSync : TimedSync
{
    public int Hits;
    public override string Kind => "fast";

    [MethodImpl(MethodImplOptions.NoInlining)]
    public override int Sync(int input)
    {
        Hits++;
        return input * 2;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public override void Notify(string tag)
    {
        Console.WriteLine("fast:" + tag);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public override int TimeoutMs() => 250;
}

public class SlowSync : TimedSync
{
    public override string Kind => "slow";

    [MethodImpl(MethodImplOptions.NoInlining)]
    public override int Sync(int input) => input + 10;

    [MethodImpl(MethodImplOptions.NoInlining)]
    public override void Notify(string tag)
    {
        Console.WriteLine("slow:" + tag);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public override int TimeoutMs() => 1000;
}

public struct Pair3F
{
    public float X;
    public float Y;
    public float Z;
}

public struct Wide3L
{
    public long A;
    public long B;
    public long C;
}

public abstract class GenericBox<T>
{
    public abstract T Value { get; }
    public abstract string Describe(T extra);

    [MethodImpl(MethodImplOptions.NoInlining)]
    public virtual Pair3F OffsetPoint(Pair3F p, float dx)
    {
        return new Pair3F { X = p.X + dx, Y = p.Y, Z = p.Z };
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public virtual Wide3L BumpWide(Wide3L w, long d)
    {
        return new Wide3L { A = w.A + d, B = w.B + d, C = w.C + d };
    }
}

public class StringBox : GenericBox<string>
{
    private readonly string _v;
    public StringBox(string v) => _v = v;
    public override string Value => _v;

    [MethodImpl(MethodImplOptions.NoInlining)]
    public override string Describe(string extra) => _v + ":" + extra;
}

public class IntBox : GenericBox<int>
{
    private readonly int _v;
    public IntBox(int v) => _v = v;
    public override int Value => _v;

    [MethodImpl(MethodImplOptions.NoInlining)]
    public override string Describe(int extra) => (_v + extra).ToString();
}

public static class Program
{
    [MethodImpl(MethodImplOptions.NoInlining)]
    static int RunBase(SyncBase s, int x)
    {
        s.Notify(s.Kind);
        return s.Sync(x);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static int RunTimed(TimedSync t, int x)
    {
        return t.Sync(x) + t.TimeoutMs();
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static string RunGeneric<T>(GenericBox<T> box, T extra)
    {
        return box.Describe(extra) + "|" + box.Value;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static int RunNarrowed(object o, int x)
    {
        if (o is TimedSync ts)
            return ts.TimeoutMs() + ts.Sync(x);
        return -1;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static string TypeNameOf(Type t)
    {
        return t.Name;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static Pair3F RunGenericPoint(GenericBox<string> box, Pair3F p, float dx)
    {
        return box.OffsetPoint(p, dx);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static Wide3L RunGenericWide(GenericBox<int> box, Wide3L w, long d)
    {
        return box.BumpWide(w, d);
    }

    public static void Main()
    {
        FastSync f = new FastSync();
        SlowSync s = new SlowSync();
        Console.WriteLine(RunBase(f, 5));
        Console.WriteLine(RunBase(s, 5));
        Console.WriteLine(RunTimed(f, 3));
        Console.WriteLine(RunTimed(s, 3));
        Console.WriteLine("hits:" + f.Hits);

        GenericBox<string> sb = new StringBox("hi");
        GenericBox<int> ib = new IntBox(40);
        Console.WriteLine(sb.Describe("there") + "/" + sb.Value);
        Console.WriteLine(ib.Describe(2) + "/" + ib.Value);
        Console.WriteLine(RunGeneric(sb, "gen"));
        var pt = RunGenericPoint(sb, new Pair3F { X = 1.0f, Y = 2.0f, Z = 3.0f }, 4.0f);
        Console.WriteLine(pt.X + "," + pt.Y + "," + pt.Z);
        var wd = RunGenericWide(ib, new Wide3L { A = 1, B = 2, C = 3 }, 10);
        Console.WriteLine(wd.A + "," + wd.B + "," + wd.C);

        Console.WriteLine(RunNarrowed(f, 4));
        Console.WriteLine(RunNarrowed("nope", 4));
        Console.WriteLine(TypeNameOf(f.GetType()));
    }
}
