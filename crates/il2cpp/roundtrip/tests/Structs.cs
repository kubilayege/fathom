// IL2CPP round-trip test: structs as locals, fields, parameters and
// results: one of floats (passed in floating-point registers), one of
// ints (in one integer register), one of two integer registers, one with
// a reference, and one too big for registers (passed by address). The
// helpers are kept out of line so the values cross calls.
using System;
using System.Runtime.CompilerServices;

public struct Vec3
{
    public float X;
    public float Y;
    public float Z;

    public Vec3(float x, float y, float z)
    {
        X = x;
        Y = y;
        Z = z;
    }

    public float Dot(Vec3 other)
    {
        return X * other.X + Y * other.Y + Z * other.Z;
    }

    public static Vec3 Add(Vec3 a, Vec3 b)
    {
        return new Vec3(a.X + b.X, a.Y + b.Y, a.Z + b.Z);
    }

    public override string ToString()
    {
        return "(" + X + ", " + Y + ", " + Z + ")";
    }
}

public struct Point
{
    public int X;
    public int Y;
}

public struct Big
{
    public long A;
    public long B;
    public long C;
}

public struct Pair
{
    public long A;
    public long B;
}

public struct Named
{
    public string Name;
    public int Id;
}

public struct Line
{
    public Vec3 From;
    public Vec3 To;
}

public class Body
{
    public Vec3 Position;
    public Point Cell;

    public void Move(Vec3 by)
    {
        Position = Vec3.Add(Position, by);
    }
}

public static class Calls
{
    [MethodImpl(MethodImplOptions.NoInlining)]
    public static Vec3 Scale(Vec3 v, float k)
    {
        return new Vec3(v.X * k, v.Y * k, v.Z * k);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public static Point Flip(Point p)
    {
        Point q;
        q.X = p.Y;
        q.Y = p.X;
        return q;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public static Pair Twice(Pair p)
    {
        Pair q;
        q.A = p.A * 2;
        q.B = p.B + p.A;
        return q;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public static Named Rename(Named n, string name)
    {
        n.Name = name + n.Id;
        return n;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public static Big Grow(Big b, long by)
    {
        b.A += by;
        b.C -= by;
        return b;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public static float Length(Line l)
    {
        return l.To.X - l.From.X + l.To.Y - l.From.Y + l.To.Z - l.From.Z;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public static Vec3 Sum(Vec3[] items)
    {
        var total = new Vec3(0, 0, 0);
        for (int i = 0; i < items.Length; i++)
            total = Vec3.Add(total, items[i]);
        return total;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public static void Shift(Vec3[] items, Vec3 by)
    {
        for (int i = 0; i < items.Length; i++)
            items[i] = Vec3.Add(items[i], by);
    }

    public static void Run()
    {
        var v = Scale(new Vec3(1, 2, 3), 2);
        Console.WriteLine(v.ToString());
        var p = Flip(new Point { X = 3, Y = 4 });
        Console.WriteLine(p.X + " " + p.Y);
        var q = Twice(new Pair { A = 5, B = 6 });
        Console.WriteLine(q.A + " " + q.B);
        var n = Rename(new Named { Name = "a", Id = 7 }, "b");
        Console.WriteLine(n.Name + " " + n.Id);
        var g = Grow(new Big { A = 1, B = 2, C = 3 }, 10);
        Console.WriteLine(g.A + " " + g.B + " " + g.C);
        var line = new Line { From = new Vec3(1, 1, 1), To = v };
        Console.WriteLine(Length(line));
        var items = new[] { new Vec3(1, 0, 0), new Vec3(0, 1, 0), v };
        Shift(items, new Vec3(1, 1, 1));
        Console.WriteLine(Sum(items).ToString());
    }
}

public static class Program
{
    static Point Swap(Point p)
    {
        return new Point { X = p.Y, Y = p.X };
    }

    static long Sum(Big b)
    {
        return b.A + b.B + b.C;
    }

    static Big Make(long a)
    {
        Big b;
        b.A = a;
        b.B = a * 2;
        b.C = a * 3;
        return b;
    }

    public static int Main()
    {
        var a = new Vec3(1, 2, 3);
        var b = new Vec3(4, 5, 6);
        Console.WriteLine(a.Dot(b));
        Console.WriteLine(Vec3.Add(a, b).ToString());
        var body = new Body();
        body.Move(a);
        body.Move(b);
        Console.WriteLine(body.Position.ToString());
        var p = Swap(new Point { X = 7, Y = 9 });
        body.Cell = p;
        Console.WriteLine(body.Cell.X + " " + body.Cell.Y);
        Console.WriteLine(Sum(Make(5)));
        Calls.Run();
        return 0;
    }
}
