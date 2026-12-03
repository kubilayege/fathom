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

    [MethodImpl(MethodImplOptions.NoInlining)]
    static int BranchClassifyFloat(float x, float y)
    {
        int mask = 0;
        if (x < y) mask |= 1 << 0;
        if (x <= y) mask |= 1 << 1;
        if (x > y) mask |= 1 << 2;
        if (x >= y) mask |= 1 << 3;
        if (!(x < y)) mask |= 1 << 4;
        if (!(x <= y)) mask |= 1 << 5;
        if (!(x > y)) mask |= 1 << 6;
        if (!(x >= y)) mask |= 1 << 7;
        if (x == y) mask |= 1 << 8;
        if (x != y) mask |= 1 << 9;
        return mask;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static int BranchClassifyDouble(double x, double y)
    {
        int mask = 0;
        if (x < y) mask |= 1 << 0;
        if (x <= y) mask |= 1 << 1;
        if (x > y) mask |= 1 << 2;
        if (x >= y) mask |= 1 << 3;
        if (!(x < y)) mask |= 1 << 4;
        if (!(x <= y)) mask |= 1 << 5;
        if (!(x > y)) mask |= 1 << 6;
        if (!(x >= y)) mask |= 1 << 7;
        if (x == y) mask |= 1 << 8;
        if (x != y) mask |= 1 << 9;
        return mask;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static bool RetLt(float a, float b) => a < b;
    [MethodImpl(MethodImplOptions.NoInlining)]
    static bool RetLe(float a, float b) => a <= b;
    [MethodImpl(MethodImplOptions.NoInlining)]
    static bool RetGt(float a, float b) => a > b;
    [MethodImpl(MethodImplOptions.NoInlining)]
    static bool RetGe(float a, float b) => a >= b;
    [MethodImpl(MethodImplOptions.NoInlining)]
    static bool RetNotLt(float a, float b) => !(a < b);
    [MethodImpl(MethodImplOptions.NoInlining)]
    static bool RetNotLe(float a, float b) => !(a <= b);
    [MethodImpl(MethodImplOptions.NoInlining)]
    static bool RetNotGt(float a, float b) => !(a > b);
    [MethodImpl(MethodImplOptions.NoInlining)]
    static bool RetNotGe(float a, float b) => !(a >= b);
    [MethodImpl(MethodImplOptions.NoInlining)]
    static bool RetEq(float a, float b) => a == b;
    [MethodImpl(MethodImplOptions.NoInlining)]
    static bool RetNe(float a, float b) => a != b;

    [MethodImpl(MethodImplOptions.NoInlining)]
    static int CsetClassify(float a, float b)
    {
        int mask = 0;
        if (RetLt(a, b)) mask |= 1 << 0;
        if (RetLe(a, b)) mask |= 1 << 1;
        if (RetGt(a, b)) mask |= 1 << 2;
        if (RetGe(a, b)) mask |= 1 << 3;
        if (RetNotLt(a, b)) mask |= 1 << 4;
        if (RetNotLe(a, b)) mask |= 1 << 5;
        if (RetNotGt(a, b)) mask |= 1 << 6;
        if (RetNotGe(a, b)) mask |= 1 << 7;
        if (RetEq(a, b)) mask |= 1 << 8;
        if (RetNe(a, b)) mask |= 1 << 9;
        return mask;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static float LaunchScaleLike(float spawnScale, float duration)
    {
        if (duration <= 0f)
        {
            return -1f;
        }
        float absScale = spawnScale < 0f ? -spawnScale : spawnScale;
        float maxScale = absScale > 1f ? absScale : 1f;
        float eps = maxScale * 1e-6f;
        float floorEps = 1e-5f;
        float tol = eps > floorEps ? eps : floorEps;
        float diff = 1f - spawnScale;
        float absDiff = diff < 0f ? -diff : diff;
        if (absDiff < tol)
        {
            return -2f;
        }
        return spawnScale;
    }

    private static int _leftLane;
    private static int _rightLane;

    [MethodImpl(MethodImplOptions.NoInlining)]
    static int LanePickWithDiv(float side, int count)
    {
        int cur = side < 0f ? _leftLane : _rightLane;
        int idx = cur % count;
        int next = (idx + 1) % count;
        if (side < 0f)
        {
            _leftLane = next;
        }
        else
        {
            _rightLane = next;
        }
        return idx * 100 + _leftLane * 10 + _rightLane;
    }

    public static void Main()
    {
        Console.WriteLine(Distance(3f, 4f));
        Console.WriteLine(Distance(1f, 1f).ToString("R"));
        Console.WriteLine(Hypot(5, 12));
        Console.WriteLine(Near(1.001f, 1.002f));
        Console.WriteLine(Near(1f, 2f));
        Console.WriteLine(Near(float.NaN, 1f));
        Console.WriteLine(Spread(-2.5, 1.25));

        float[] fvals = { -1f, 0f, 1f, float.NaN };
        foreach (float a in fvals)
        {
            Console.WriteLine("bf:" + BranchClassifyFloat(a, 0f) + "/" + BranchClassifyFloat(0f, a));
            Console.WriteLine("cs:" + CsetClassify(a, 0f) + "/" + CsetClassify(0f, a));
        }
        Console.WriteLine("bfnn:" + BranchClassifyFloat(float.NaN, float.NaN) + "/" + CsetClassify(float.NaN, float.NaN));

        double[] dvals = { -1.0, 0.0, 1.0, double.NaN };
        foreach (double a in dvals)
        {
            Console.WriteLine("bd:" + BranchClassifyDouble(a, 0.0) + "/" + BranchClassifyDouble(0.0, a));
        }
        Console.WriteLine("bdnn:" + BranchClassifyDouble(double.NaN, double.NaN));

        Console.WriteLine("ls:" + LaunchScaleLike(0.5f, 0f) + "," + LaunchScaleLike(0.5f, 1f) + "," + LaunchScaleLike(1f, 1f) + "," + LaunchScaleLike(0.5f, float.NaN) + "," + LaunchScaleLike(float.NaN, 1f));

        _leftLane = 1;
        _rightLane = 2;
        Console.WriteLine("ln:" + LanePickWithDiv(-1f, 5) + "," + LanePickWithDiv(1f, 5) + "," + LanePickWithDiv(float.NaN, 5));
    }
}
