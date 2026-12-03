// IL2CPP round-trip test: boxing. IL2CPP boxes a copy of the value kept
// at an address (on the stack, or in a field); the lifter boxes what is
// kept there.
using System;
using System.Runtime.CompilerServices;

public enum Shade
{
    Light,
    Dark,
}

public struct Point
{
    public int X;
    public int Y;

    public override string ToString()
    {
        return X + "," + Y;
    }
}

public class Holder
{
    public Point Where;
    public long Count;
    public Shade Tone;
}

public class Worker
{
    public int Scale;

    [MethodImpl(MethodImplOptions.NoInlining)]
    public int IgnoreThis(int x)
    {
        return x * 3 + 1;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public int UseThis(int x)
    {
        return x + Scale;
    }
}

public class Panel
{
    public Worker Helper;

    [MethodImpl(MethodImplOptions.NoInlining)]
    public int Run(int x)
    {
        int a = Helper.IgnoreThis(x);
        int b = Helper.UseThis(a);
        return a + b;
    }
}

public static class Program
{
    [MethodImpl(MethodImplOptions.NoInlining)]
    static string Describe(bool flag, int number, Shade shade)
    {
        return string.Format("{0} {1} {2}", flag, number, shade);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static object[] Pack(double d, Point p)
    {
        return new object[] { d, p };
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static string FromFields(Holder h)
    {
        object where = h.Where;
        object count = h.Count;
        return where + "/" + count;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static string EnumOps(Holder a, Holder b)
    {
        return a.Tone.ToString() + ":" + b.Tone.ToString() + ":" + a.Tone.CompareTo(b.Tone);
    }

    public static void Main()
    {
        Console.WriteLine(Describe(true, 42, Shade.Dark));
        object[] packed = Pack(2.5, new Point { X = 3, Y = 4 });
        Console.WriteLine(packed[0] + " " + packed[1]);
        Console.WriteLine(FromFields(new Holder { Where = new Point { X = 7, Y = 8 }, Count = 9 }));
        Console.WriteLine(EnumOps(new Holder { Tone = Shade.Dark }, new Holder { Tone = Shade.Light }));
        Console.WriteLine(new Panel { Helper = new Worker { Scale = 10 } }.Run(4));
    }
}
