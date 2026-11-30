// IL2CPP round-trip test: structs as locals, fields, parameters and
// results: one of floats (passed in floating-point registers), one of
// ints (in one integer register), and one too big for registers.
using System;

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

public class Body
{
    public Vec3 Position;
    public Point Cell;

    public void Move(Vec3 by)
    {
        Position = Vec3.Add(Position, by);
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
        return 0;
    }
}
