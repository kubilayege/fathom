// IL2CPP round-trip test: single-precision math functions (sinf, atan2f,
// powf, ...). Each is not the double function rounded to float: for the
// inputs below the two differ in the last bit, so a lift through
// System.Math and a float conversion prints other digits than System.MathF.
// Square root, floor, ceiling and truncation are exact either way.
using System;
using System.Globalization;
using System.Runtime.CompilerServices;

public static class Program
{
    // Inputs in arrays, so no compiler folds the calls.
    static readonly float[] Unary =
    {
        3.51813078f, // sin
        7.5813055f, // cos
        1.09939218f, // tan
        -0.52937746f, // asin
        0.879595518f, // acos
        2.50232816f, // atan
        4.32691193f, // sinh
        3.99020386f, // cosh
        -0.749790072f, // tanh
        -4.86083031f, // exp
        93.6775513f, // log
        1.00695539f, // log10
        100f, // sqrt
        -99.5f, // floor
    };

    static readonly float[] Binary =
    {
        1.98826325f, 3.76420856f, // pow
        -1.57159746f, 4.90648317f, // atan2
        0.155273438f, -2f, // atan2(0x1.3ep-3, -2), an audit's input
    };

    [MethodImpl(MethodImplOptions.NoInlining)]
    static float Apply(int index, float x)
    {
        switch (index)
        {
            case 0: return MathF.Sin(x);
            case 1: return MathF.Cos(x);
            case 2: return MathF.Tan(x);
            case 3: return MathF.Asin(x);
            case 4: return MathF.Acos(x);
            case 5: return MathF.Atan(x);
            case 6: return MathF.Sinh(x);
            case 7: return MathF.Cosh(x);
            case 8: return MathF.Tanh(x);
            case 9: return MathF.Exp(x);
            case 10: return MathF.Log(x);
            case 11: return MathF.Log10(x);
            case 12: return MathF.Sqrt(x);
            default: return MathF.Floor(x);
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static float Pow(float x, float y)
    {
        return MathF.Pow(x, y);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static float Atan2(float y, float x)
    {
        return MathF.Atan2(y, x);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static float Wave(float t)
    {
        // A float function next to the double one it is not.
        return MathF.Sin(t) + (float)Math.Sin(t);
    }

    // Every float is a double exactly; "R" prints the double's exact value.
    static string Text(float value)
    {
        return ((double)value).ToString("R", CultureInfo.InvariantCulture);
    }

    public static void Main()
    {
        for (int i = 0; i < Unary.Length; i++)
        {
            Console.WriteLine(i + ": " + Text(Apply(i, Unary[i])));
        }
        Console.WriteLine("pow: " + Text(Pow(Binary[0], Binary[1])));
        Console.WriteLine("atan2: " + Text(Atan2(Binary[2], Binary[3])));
        Console.WriteLine("atan2: " + Text(Atan2(Binary[4], Binary[5])));
        Console.WriteLine("wave: " + Text(Wave(Unary[0])));
    }
}
