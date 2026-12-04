// IL2CPP round-trip test: C# events (Interlocked.CompareExchange<T> in
// add/remove accessors), direct Interlocked.CompareExchange on references
// and longs, and libm PLT math calls (fmod/fmodf, sin/cos/sincos, pow,
// atan2, exp, log, floor, ceiling, and banker's rounding via modf).
using System;
using System.Runtime.CompilerServices;
using System.Threading;

public class Emitter
{
    public event Action<int> Fired;
    public static event Action<string> GlobalFired;

    [MethodImpl(MethodImplOptions.NoInlining)]
    public void Raise(int value)
    {
        var h = Fired;
        if (h != null)
            h(value);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public static void RaiseGlobal(string msg)
    {
        var h = GlobalFired;
        if (h != null)
            h(msg);
    }
}

public class AtomicBox
{
    public string Label;
    public long Counter;

    [MethodImpl(MethodImplOptions.NoInlining)]
    public string SwapLabel(string expected, string next)
    {
        return Interlocked.CompareExchange(ref Label, next, expected);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public long SwapCounter(long expected, long next)
    {
        return Interlocked.CompareExchange(ref Counter, next, expected);
    }
}

public static class Program
{
    static int sum;
    static string log = "";

    [MethodImpl(MethodImplOptions.NoInlining)]
    static void AddOne(int x)
    {
        sum += x;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static void AddTen(int x)
    {
        sum += x * 10;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static void Record(string s)
    {
        log = log + s + ";";
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static float FloatRem(float a, float b)
    {
        return a % b;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static double DoubleRem(double a, double b)
    {
        return a % b;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static double TrigPair(double angle)
    {
        double s = Math.Sin(angle);
        double c = Math.Cos(angle);
        return Math.Round(s * s + c * c, 4);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static float TrigPairF(float angle)
    {
        float s = (float)Math.Sin(angle);
        float c = (float)Math.Cos(angle);
        return (float)Math.Round(s * s + c * c);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static double PowAndAtan(double x, double y)
    {
        return Math.Round(Math.Pow(x, 3.0) + Math.Atan2(y, x) * 0.0 + Math.Log10(1000.0) + Math.Exp(0.0));
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static string Rounding(double a, double b, double c, double d)
    {
        return Math.Floor(a) + " " + Math.Ceiling(a) + " "
            + Math.Round(b) + " " + Math.Round(c) + " " + Math.Round(d);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static int ClampInt(int v, int lo, int hi)
    {
        return Math.Clamp(v, lo, hi);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static long ClampLong(long v, long lo, long hi)
    {
        return Math.Clamp(v, lo, hi);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static float ClampFloat(float v, float lo, float hi)
    {
        return Math.Clamp(v, lo, hi);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static string ClampInvalidInt(int v, int lo, int hi)
    {
        try
        {
            return Math.Clamp(v, lo, hi).ToString();
        }
        catch (ArgumentException)
        {
            return "argex";
        }
    }

    public static void Main()
    {
        var e = new Emitter();
        e.Fired += AddOne;
        e.Fired += AddTen;
        e.Raise(3);
        e.Fired -= AddOne;
        e.Raise(2);
        Console.WriteLine(sum);

        Emitter.GlobalFired += Record;
        Emitter.RaiseGlobal("hi");
        Emitter.GlobalFired -= Record;
        Emitter.RaiseGlobal("skip");
        Console.WriteLine(log);

        var box = new AtomicBox { Label = "old", Counter = 10 };
        Console.WriteLine(box.SwapLabel("wrong", "nope") + " " + box.Label);
        Console.WriteLine(box.SwapLabel("old", "new") + " " + box.Label);
        Console.WriteLine(box.SwapCounter(10, 42) + " " + box.Counter);

        Console.WriteLine(FloatRem(7.5f, 2.0f));
        Console.WriteLine(DoubleRem(-7.5, 2.0));
        Console.WriteLine(TrigPair(0.7));
        Console.WriteLine(TrigPairF(1.1f));
        Console.WriteLine(PowAndAtan(2.0, 1.0));
        Console.WriteLine(Rounding(2.3, 2.5, 3.5, -2.5));

        Console.WriteLine(ClampInt(-5, 1, 10) + " " + ClampInt(5, 1, 10) + " " + ClampInt(25, 1, 10));
        Console.WriteLine(ClampLong(-100L, 0L, 50L) + " " + ClampLong(25L, 0L, 50L) + " " + ClampLong(99L, 0L, 50L));
        Console.WriteLine(ClampFloat(-1.5f, 0.0f, 1.0f) + " " + ClampFloat(0.5f, 0.0f, 1.0f) + " " + ClampFloat(2.5f, 0.0f, 1.0f));
        Console.WriteLine(ClampInvalidInt(5, 10, 1));
    }
}
