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

    public static void Main()
    {
        Console.WriteLine(Describe(true, 42, Shade.Dark));
        object[] packed = Pack(2.5, new Point { X = 3, Y = 4 });
        Console.WriteLine(packed[0] + " " + packed[1]);
        Console.WriteLine(FromFields(new Holder { Where = new Point { X = 7, Y = 8 }, Count = 9 }));
    }
}
