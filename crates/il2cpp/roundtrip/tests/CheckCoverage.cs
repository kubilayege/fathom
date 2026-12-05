using System;
using System.Runtime.CompilerServices;

// A bounds check is covered only by an access that fails whenever the
// check would: the same index, not another element of the array; and an
// access that may throw another exception first (a null object's field,
// another array's element) does not cover it. A check of index 0 is the
// length compared with zero (`cbz`).

public class Other
{
    public int Perms;
}

public class Grid
{
    public int First;
    public int Painted;
    public int Last;

    // values[i] is read only in one branch, so its load sinks there, past
    // the division; values[0] is read before the division.
    [MethodImpl(MethodImplOptions.NoInlining)]
    public void OtherElement(int[] values, int i, int d, bool use)
    {
        int v = values[i];
        int z = values[0];
        int q = 100 / d;
        Last = use ? v + q + z : q + z;
    }

    // Index 0: `cbz length, raise`.
    [MethodImpl(MethodImplOptions.NoInlining)]
    public void Zero(int[] values, int d, bool use)
    {
        int v = values[0];
        int q = 100 / d;
        Last = use ? v + q : q;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public void ThenOther(int[] values, int i, Other other, bool use)
    {
        int v = values[i];
        int w = other.Perms;
        if (use)
            Last = v + w;
        else
            Last = w;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public void ThenOtherArray(int[] values, int i, int[] more, int j, bool use)
    {
        int v = values[i];
        int w = more[j];
        if (use)
            Last = v + w;
        else
            Last = w;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public void NullThenElement(Other other, int[] more, int j, bool use)
    {
        int v = other.Perms;
        int w = more[j];
        if (use)
            Last = v + w;
        else
            Last = w;
    }
}

public static class Program
{
    static void Run(string name, Grid g, Action a)
    {
        try
        {
            a();
            Console.WriteLine(name + " ok");
        }
        catch (NullReferenceException)
        {
            Console.WriteLine(name + " threw NullReferenceException");
        }
        catch (IndexOutOfRangeException)
        {
            Console.WriteLine(name + " threw IndexOutOfRangeException");
        }
        catch (DivideByZeroException)
        {
            Console.WriteLine(name + " threw DivideByZeroException");
        }
        Console.WriteLine("  first " + g.First + " painted " + g.Painted + " last " + g.Last);
    }

    public static void Main()
    {
        var g = new Grid();
        Run("OtherElement(values, 1, 5, true)", g, () => g.OtherElement(new[] { 4, 5 }, 1, 5, true));
        Run("OtherElement(values, 5, 0, false)", g, () => g.OtherElement(new[] { 7 }, 5, 0, false));
        Run("Zero(values, 5, true)", g, () => g.Zero(new[] { 3 }, 5, true));
        Run("Zero(empty, 0, false)", g, () => g.Zero(new int[0], 0, false));
        Run("ThenOther(values, 0, other, true)", g, () => g.ThenOther(new[] { 1 }, 0, new Other { Perms = 2 }, true));
        Run("ThenOther(values, 3, null, false)", g, () => g.ThenOther(new[] { 1 }, 3, null, false));
        Run("ThenOtherArray(values, 0, more, 0, true)", g, () => g.ThenOtherArray(new[] { 1 }, 0, new[] { 6 }, 0, true));
        Run("ThenOtherArray(values, 3, null, 0, false)", g, () => g.ThenOtherArray(new[] { 1 }, 3, null, 0, false));
        Run("ThenOtherArray(values, 3, more, 4, false)", g, () => g.ThenOtherArray(new[] { 1 }, 3, new[] { 6 }, 4, false));
        Run("NullThenElement(null, more, 4, false)", g, () => g.NullThenElement(null, new[] { 6 }, 4, false));
    }
}
