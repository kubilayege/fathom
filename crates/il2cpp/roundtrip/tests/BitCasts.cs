// IL2CPP round-trip test: bit casts between floating-point and integer
// values (BitConverter.SingleToInt32Bits and back, the 64-bit pair, an
// explicit-layout union and a pointer cast), from parameters, locals,
// static and instance fields and array elements. A bit cast keeps the bits:
// it is not a numeric conversion, and its value is never a constant.
using System;
using System.Globalization;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;

[StructLayout(LayoutKind.Explicit)]
public struct FloatBits
{
    [FieldOffset(0)] public float Single;
    [FieldOffset(0)] public int Int;
}

public sealed class Holder
{
    public float Single;
    public int Int;
    public double Double;
    public long Long;
}

public static class Program
{
    // Inputs in fields and arrays, so no compiler folds the casts.
    static readonly int[] IntBits = { 0x3f800000, unchecked((int)0xc0490fdb), 0x00000001, 0x7f7fffff, unchecked((int)0x80000000), 0x40490fdb };
    static readonly long[] LongBits = { 0x3ff0000000000000, unchecked((long)0xc00921fb54442d18), 1, 0x7fefffffffffffff };
    static readonly float[] Singles = { 1.5f, -3.25f, 1e-40f, 123456.789f, -0f };
    static readonly double[] Doubles = { 1.5, -3.25, 1e-310, 123456.789, -0.0 };
    static int staticInt = 0x41200000;
    static float staticSingle = 2.75f;
    static long staticLong = 0x4024000000000000;
    static double staticDouble = -6.5;

    [MethodImpl(MethodImplOptions.NoInlining)]
    static int FromParameter(float value) => BitConverter.SingleToInt32Bits(value);

    [MethodImpl(MethodImplOptions.NoInlining)]
    static float ToParameter(int bits) => BitConverter.Int32BitsToSingle(bits);

    [MethodImpl(MethodImplOptions.NoInlining)]
    static long FromParameter64(double value) => BitConverter.DoubleToInt64Bits(value);

    [MethodImpl(MethodImplOptions.NoInlining)]
    static double ToParameter64(long bits) => BitConverter.Int64BitsToDouble(bits);

    [MethodImpl(MethodImplOptions.NoInlining)]
    static string Hex(float value) => BitConverter.SingleToInt32Bits(value).ToString("x8");

    [MethodImpl(MethodImplOptions.NoInlining)]
    static string Hex64(double value) => BitConverter.DoubleToInt64Bits(value).ToString("x16");

    [MethodImpl(MethodImplOptions.NoInlining)]
    static float FromElement(int index) => BitConverter.Int32BitsToSingle(IntBits[index]);

    [MethodImpl(MethodImplOptions.NoInlining)]
    static double FromElement64(int index) => BitConverter.Int64BitsToDouble(LongBits[index]);

    [MethodImpl(MethodImplOptions.NoInlining)]
    static int ToElement(int index) => BitConverter.SingleToInt32Bits(Singles[index]);

    [MethodImpl(MethodImplOptions.NoInlining)]
    static long ToElement64(int index) => BitConverter.DoubleToInt64Bits(Doubles[index]);

    [MethodImpl(MethodImplOptions.NoInlining)]
    static float Statics()
    {
        float a = BitConverter.Int32BitsToSingle(staticInt);
        staticInt = BitConverter.SingleToInt32Bits(staticSingle);
        return a;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static double Statics64()
    {
        double a = BitConverter.Int64BitsToDouble(staticLong);
        staticLong = BitConverter.DoubleToInt64Bits(staticDouble);
        return a;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static void Fields(Holder h)
    {
        int i = BitConverter.SingleToInt32Bits(h.Single);
        h.Single = BitConverter.Int32BitsToSingle(h.Int);
        h.Int = i;
        long l = BitConverter.DoubleToInt64Bits(h.Double);
        h.Double = BitConverter.Int64BitsToDouble(h.Long);
        h.Long = l;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static float NextUp(float value)
    {
        // A local computed from the bits, then cast back.
        int bits = BitConverter.SingleToInt32Bits(value);
        bits += value >= 0 ? 1 : -1;
        return BitConverter.Int32BitsToSingle(bits);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static double Half(double value)
    {
        long bits = BitConverter.DoubleToInt64Bits(value);
        bits -= 1L << 52;
        return BitConverter.Int64BitsToDouble(bits);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static float Sum(int[] bits)
    {
        float sum = 0;
        for (int i = 0; i < bits.Length; i++)
        {
            float v = BitConverter.Int32BitsToSingle(bits[i]);
            if (!float.IsNaN(v) && !float.IsInfinity(v)) sum += v;
        }
        return sum;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static int Union(float value)
    {
        FloatBits u = default;
        u.Single = value;
        return u.Int;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static float UnionBack(int value)
    {
        FloatBits u = default;
        u.Int = value;
        return u.Single;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static unsafe int Pointer(float value) => *(int*)&value;

    [MethodImpl(MethodImplOptions.NoInlining)]
    static unsafe float PointerBack(int value) => *(float*)&value;

    [MethodImpl(MethodImplOptions.NoInlining)]
    static int Mixed(float value)
    {
        // The bits and the numeric conversion next to each other.
        return BitConverter.SingleToInt32Bits(value) ^ (int)value;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static uint Exponent(float value)
    {
        return ((uint)BitConverter.SingleToInt32Bits(value) >> 23) & 0xff;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static bool SignBit(float value)
    {
        // An integer comparison of the bits: true for -0 and a negative NaN,
        // which no float comparison is.
        return BitConverter.SingleToInt32Bits(value) < 0;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static bool PlusZero(double value)
    {
        return BitConverter.DoubleToInt64Bits(value) == 0;
    }

    static string Text(double value) => value.ToString("R", CultureInfo.InvariantCulture);

    public static void Main()
    {
        for (int i = 0; i < Singles.Length; i++)
        {
            float s = Singles[i];
            Console.WriteLine("single " + i + ": " + FromParameter(s).ToString("x8") + " " + Hex(s) + " " + ToElement(i).ToString("x8")
                + " " + SignBit(s) + " " + PlusZero(s) + " " + Union(s).ToString("x8") + " " + Pointer(s).ToString("x8") + " " + Mixed(s) + " " + Exponent(s) + " " + Hex(NextUp(s)));
        }
        for (int i = 0; i < Doubles.Length; i++)
        {
            double d = Doubles[i];
            Console.WriteLine("double " + i + ": " + FromParameter64(d).ToString("x16") + " " + Hex64(d) + " " + ToElement64(i).ToString("x16") + " " + Text(Half(d)));
        }
        for (int i = 0; i < IntBits.Length; i++)
        {
            int b = IntBits[i];
            Console.WriteLine("bits " + i + ": " + Text(ToParameter(b)) + " " + Text(FromElement(i)) + " " + Text(UnionBack(b)) + " " + Text(PointerBack(b)));
        }
        for (int i = 0; i < LongBits.Length; i++)
        {
            Console.WriteLine("bits64 " + i + ": " + Text(ToParameter64(LongBits[i])) + " " + Text(FromElement64(i)));
        }
        Console.WriteLine("sum: " + Text(Sum(IntBits)));
        float nan = BitConverter.Int32BitsToSingle(IntBits[2] | unchecked((int)0xffc00000));
        Console.WriteLine("nan: " + SignBit(nan) + " " + PlusZero(nan) + " " + PlusZero(-0.0 * Doubles[0]));
        Console.WriteLine("statics: " + Text(Statics()) + " " + staticInt.ToString("x8") + " " + Text(Statics64()) + " " + staticLong.ToString("x16"));
        var h = new Holder { Single = 0.1f, Int = 0x3e800000, Double = 0.1, Long = 0x3fd0000000000000 };
        Fields(h);
        Console.WriteLine("fields: " + Text(h.Single) + " " + h.Int.ToString("x8") + " " + Text(h.Double) + " " + h.Long.ToString("x16"));
    }
}
