using System;
using System.Runtime.CompilerServices;

public struct QuadColor
{
    public float R;
    public float G;
    public float B;
    public float A;
}

public struct PaddedAnim
{
    public string State;
    public float Blend;
}

public class DualBox
{
    public string Left;
    public string Right;
    public int A;
    public int B;
    public int C;
    public QuadColor Primary;
    public QuadColor Secondary;
    public PaddedAnim Idle;
    public PaddedAnim Walk;
    public PaddedAnim Run;
    public string[] Items;
    public string DefaultItem;
    public static string Fallback = "fb";

    public DualBox(string l, string r, int a, int b)
    {
        Left = l;
        Right = r;
        A = a;
        B = b;
        C = a + b;
        Items = new string[] { "i0", null, "i2" };
        DefaultItem = "def";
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

    [MethodImpl(MethodImplOptions.NoInlining)]
    public int PickThree(int mode)
    {
        return mode <= 0 ? A : (mode == 1 || mode == 3 ? B : C);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public QuadColor PickColor(bool primary)
    {
        return primary ? Primary : Secondary;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public PaddedAnim PickAnim(int phase)
    {
        return phase == 1 || phase == 2 ? Walk : (phase == 3 ? Run : Idle);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public string PickItem(int index)
    {
        if (index >= 0 && Items != null && index < Items.Length && Items[index] != null)
        {
            return Items[index];
        }
        return DefaultItem;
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

    [MethodImpl(MethodImplOptions.NoInlining)]
    static int PickNullable(DualBox maybe, DualBox fallback)
    {
        return maybe != null ? maybe.A : fallback.B;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static void TestMergedPlaces(DualBox box)
    {
        Console.WriteLine(box.PickThree(0) + "," + box.PickThree(1) + "," + box.PickThree(2) + "," + box.PickThree(3));
        var c1 = box.PickColor(true);
        var c2 = box.PickColor(false);
        Console.WriteLine(c1.R + "," + c1.G + "," + c1.B + "," + c1.A + "|" + c2.R + "," + c2.G + "," + c2.B + "," + c2.A);
        for (int p = 0; p <= 3; p++)
        {
            var a = box.PickAnim(p);
            Console.WriteLine(p + ":" + a.State + ":" + a.Blend);
        }
        Console.WriteLine(box.PickItem(-1) + "," + box.PickItem(0) + "," + box.PickItem(1) + "," + box.PickItem(2) + "," + box.PickItem(5));
        Console.WriteLine(PickNullable(box, box) + "," + PickNullable(null, box));
    }

    public static void Main()
    {
        var box = new DualBox("L", "R", 11, 22);
        box.Primary.R = 1f;
        box.Primary.G = 0.5f;
        box.Primary.B = 0.25f;
        box.Primary.A = 1f;
        box.Secondary.R = 0.2f;
        box.Secondary.G = 0.4f;
        box.Secondary.B = 0.6f;
        box.Secondary.A = 0.8f;
        box.Idle.State = "idle";
        box.Idle.Blend = 0.1f;
        box.Walk.State = "walk";
        box.Walk.Blend = 0.25f;
        box.Run.State = "run";
        box.Run.Blend = 0.5f;
        Console.WriteLine(box.PickText(true) + "," + box.PickText(false) + "," + box.PickNum(true) + "," + box.PickNum(false));
        TestMergedPlaces(box);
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
