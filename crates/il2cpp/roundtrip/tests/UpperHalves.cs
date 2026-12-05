using System;
using System.Runtime.CompilerServices;

// The upper 32 bits of 64-bit values: `(int)(x >> 32)` of a long, a
// ulong and a double's bits, and of a stack slot a call wrote all 8 bytes
// of through `out`, or the second int of an `out` struct (not what the
// slot held when the method began).

public struct Two
{
    public int A;
    public int B;
}

public static class Program
{
    [MethodImpl(MethodImplOptions.NoInlining)]
    static int HighOfLong(long x) => (int)(x >> 32);

    [MethodImpl(MethodImplOptions.NoInlining)]
    static uint HighOfULong(ulong x) => (uint)(x >> 32);

    [MethodImpl(MethodImplOptions.NoInlining)]
    static int HighOfDouble(double d) => (int)(BitConverter.DoubleToInt64Bits(d) >> 32);

    [MethodImpl(MethodImplOptions.NoInlining)]
    static void Make(long seed, out long x) => x = seed * 0x100000001L + 7;

    // The slot `out` writes, all 8 bytes, read in halves.
    [MethodImpl(MethodImplOptions.NoInlining)]
    static int HighOfOut(long seed)
    {
        Make(seed, out long x);
        return (int)(x >> 32);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static int HalvesOfOut(long seed)
    {
        Make(seed, out long x);
        return (int)x - (int)(x >> 32);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static void MakeTwo(int seed, out Two t)
    {
        t.A = seed;
        t.B = seed * 3 + 1;
    }

    // The upper 4 bytes of an 8-byte slot an `out` struct fills.
    [MethodImpl(MethodImplOptions.NoInlining)]
    static int SecondOfOut(int seed)
    {
        MakeTwo(seed, out Two t);
        return t.B;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static int BothOfOut(int seed)
    {
        MakeTwo(seed, out Two t);
        return t.A * 1000 + t.B;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static long Swap(long x) => (long)(((ulong)x >> 32) | ((ulong)x << 32));

    public static void Main()
    {
        long[] longs = { 0x123456789abcdefL, -2L, long.MinValue, 0x7fffffff00000001L };
        foreach (long v in longs)
        {
            Console.WriteLine("long " + HighOfLong(v) + " " + HighOfULong((ulong)v) + " " + Swap(v));
            Console.WriteLine("out " + HighOfOut(v) + " " + HalvesOfOut(v));
        }
        for (int i = -2; i < 3; i++)
            Console.WriteLine("two " + SecondOfOut(i) + " " + BothOfOut(i));
        foreach (double d in new[] { 1.5, -0.0, double.MaxValue, 3.0e-310 })
            Console.WriteLine("double " + HighOfDouble(d));
    }
}
