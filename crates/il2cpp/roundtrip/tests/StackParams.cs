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

    [MethodImpl(MethodImplOptions.NoInlining)]
    public float Dot(Vec3 other)
    {
        return X * other.X + Y * other.Y + Z * other.Z;
    }
}

public struct Vec4
{
    public float X;
    public float Y;
    public float Z;
    public float W;

    public Vec4(float x, float y, float z, float w)
    {
        X = x;
        Y = y;
        Z = z;
        W = w;
    }
}

public struct Big5
{
    public long A;
    public long B;
    public long C;
    public long D;
    public long E;
}

public static class Program
{
    [MethodImpl(MethodImplOptions.NoInlining)]
    static int ManyInts(int a, int b, int c, int d, int e, int f, int g, int h, int i, int j, string tag)
    {
        if (i < 0)
            i = -i;
        return a + b * 2 + c * 3 + d * 4 + e * 5 + f * 6 + g * 7 + h * 8 + i * 9 + j * 10 + tag.Length;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static float TwoVec4AndFloat(Vec4 a, Vec4 b, float scale)
    {
        if (scale < 0.5f)
            return a.X + b.W;
        return (a.X + a.Y + a.Z + a.W + b.X + b.Y + b.Z + b.W) * scale;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static float FiveVec3(Vec3 a, Vec3 b, Vec3 c, Vec3 d, Vec3 e)
    {
        return a.X + b.Y + c.Z + d.Dot(e) + c.X * 2f + e.Y * 3f;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static long StackRefAndBig(int a, int b, int c, int d, int e, int f, int g, int h, Big5 big, ref int acc, out int doubled)
    {
        acc += (int)(big.A + big.E);
        doubled = acc * 2;
        return a + b + c + d + e + f + g + h + big.B + big.C + big.D;
    }

    public static void Main()
    {
        Console.WriteLine(ManyInts(1, 2, 3, 4, 5, 6, 7, 8, -9, 10, "hi"));
        Console.WriteLine(TwoVec4AndFloat(new Vec4(1, 2, 3, 4), new Vec4(5, 6, 7, 8), 0.25f));
        Console.WriteLine(TwoVec4AndFloat(new Vec4(1, 2, 3, 4), new Vec4(5, 6, 7, 8), 2.0f));
        Console.WriteLine(FiveVec3(
            new Vec3(1, 2, 3),
            new Vec3(4, 5, 6),
            new Vec3(7, 8, 9),
            new Vec3(10, 11, 12),
            new Vec3(13, 14, 15)));
        var big = new Big5 { A = 100, B = 200, C = 300, D = 400, E = 500 };
        int acc = 7;
        long sum = StackRefAndBig(1, 2, 3, 4, 5, 6, 7, 8, big, ref acc, out int doubled);
        Console.WriteLine(sum + ":" + acc + ":" + doubled);
    }
}
