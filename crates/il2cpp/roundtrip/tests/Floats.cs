// IL2CPP round-trip test: floating-point operations the processor does in
// one instruction (absolute value, square root), which come back as the
// base library calls that compute the same.
using System;
using System.Runtime.CompilerServices;

public static class Program
{
    [MethodImpl(MethodImplOptions.NoInlining)]
    static float Distance(float x, float y)
    {
        return (float)Math.Sqrt(x * x + y * y);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static double Hypot(double x, double y)
    {
        return Math.Sqrt(x * x + y * y);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static bool Near(float a, float b)
    {
        return Math.Abs(a - b) < 0.01f;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static double Spread(double a, double b)
    {
        return Math.Abs(a) + Math.Abs(b);
    }

    public static void Main()
    {
        Console.WriteLine(Distance(3f, 4f));
        Console.WriteLine(Distance(1f, 1f).ToString("R"));
        Console.WriteLine(Hypot(5, 12));
        Console.WriteLine(Near(1.001f, 1.002f));
        Console.WriteLine(Near(1f, 2f));
        Console.WriteLine(Spread(-2.5, 1.25));
    }
}
