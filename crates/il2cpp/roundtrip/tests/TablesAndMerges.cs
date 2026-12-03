using System;
using System.Runtime.CompilerServices;

public class DualBox
{
    public string Left;
    public string Right;
    public int A;
    public int B;
    public static string Fallback = "fb";

    public DualBox(string l, string r, int a, int b)
    {
        Left = l;
        Right = r;
        A = a;
        B = b;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public string PickText(bool useLeft)
    {
        return useLeft ? Left : Right;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public int PickNum(bool useA)
    {
        return useA ? A : B;
    }
}

public static class Program
{
    [MethodImpl(MethodImplOptions.NoInlining)]
    static string MaybeLabel(bool show)
    {
        return show ? "visible" : string.Empty;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static string MaybeFallback(bool literal)
    {
        return literal ? "lit" : DualBox.Fallback;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static string SwitchName(int code)
    {
        switch (code)
        {
            case 0: return "alpha";
            case 1: return "beta";
            case 2: return "gamma";
            case 3: return "delta";
            case 4: return "epsilon";
            default: return "unknown";
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static int SwitchScore(int code)
    {
        switch (code)
        {
            case 0: return 10;
            case 1: return 25;
            case 2: return 50;
            case 3: return 100;
            case 4: return 250;
            case 5: return 500;
            default: return -1;
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static float SwitchWeight(int code)
    {
        switch (code)
        {
            case 0: return 0.5f;
            case 1: return 1.25f;
            case 2: return 2.5f;
            case 3: return 4.0f;
            case 4: return 8.75f;
            default: return 0.0f;
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static float FloatBias(float dy)
    {
        float scale = dy > 0f ? 0.6f : 0.55f;
        return dy / scale;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static float MaskWeight(int x)
    {
        switch (x & 3)
        {
            case 0: return 1.5f;
            case 1: return 2.25f;
            case 2: return 3.75f;
            default: return 5.5f;
        }
    }

    public static void Main()
    {
        var box = new DualBox("L", "R", 11, 22);
        Console.WriteLine(box.PickText(true) + "," + box.PickText(false) + "," + box.PickNum(true) + "," + box.PickNum(false));
        Console.WriteLine("[" + MaybeLabel(true) + "][" + MaybeLabel(false) + "]");
        Console.WriteLine(MaybeFallback(true) + "/" + MaybeFallback(false));
        for (int i = -1; i <= 6; i++)
        {
            Console.WriteLine(i + ":" + SwitchName(i) + ":" + SwitchScore(i) + ":" + SwitchWeight(i));
        }
        Console.WriteLine(Math.Round(FloatBias(0.3f), 3) + ":" + Math.Round(FloatBias(-0.275f), 3));
        Console.WriteLine(MaskWeight(0) + "," + MaskWeight(1) + "," + MaskWeight(2) + "," + MaskWeight(7));
    }
}
