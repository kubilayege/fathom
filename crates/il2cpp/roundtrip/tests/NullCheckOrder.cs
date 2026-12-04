using System;
using System.Collections.Generic;
using System.Runtime.CompilerServices;

// A null or bounds check IL2CPP makes must fail before what the code does
// after it, even when the compiler moves the access it guards past that
// code, or inlines the call that dereferences.

public class Detail
{
    public int Perms;
}

public class State
{
    public int Value;

    // Inlined into the caller: its receiver's null check is all that is
    // left of the call.
    public string Serialize() => Format(this);

    [MethodImpl(MethodImplOptions.NoInlining)]
    public static string Format(object o) => o == null ? "" : "state";
}

public class Panel
{
    public bool CanReview;
    public int Painted;
    public string Saved;
    public List<int> Released = new List<int>();
    public bool Cancelled = true;

    [MethodImpl(MethodImplOptions.NoInlining)]
    static bool Has(int mask, int bit) => (mask & bit) != 0;

    // The shape of Color Grass's TeamDetailPanel.PaintMemberActions: the
    // load of `detail.Perms` is only needed in one branch.
    [MethodImpl(MethodImplOptions.NoInlining)]
    public void Paint(Detail detail, bool member)
    {
        int perms = detail.Perms;
        bool canEdit = member && Has(perms, 1);
        bool canReview = member && Has(perms, 2);
        CanReview = canReview;
        Painted++;
        Console.WriteLine("paint " + canEdit);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public void Save(State state)
    {
        Saved = state.Serialize();
        Painted++;
    }

    public int Last;

    // The element is only needed in one branch.
    [MethodImpl(MethodImplOptions.NoInlining)]
    public void Pick(int[] values, int i, bool use)
    {
        int v = values[i];
        Painted++;
        if (use)
            Last = v;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public void Sample(List<int> released)
    {
        released.Clear();
        Cancelled = false;
        Painted++;
    }
}

public static class Program
{
    static void Run(string name, Panel p, Action a)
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
        Console.WriteLine("  review " + p.CanReview + " painted " + p.Painted + " saved " + (p.Saved ?? "-") + " cancelled " + p.Cancelled);
    }

    public static void Main()
    {
        var p = new Panel();
        p.CanReview = true;
        Run("Paint(detail, true)", p, () => p.Paint(new Detail { Perms = 3 }, true));
        Run("Paint(detail, false)", p, () => p.Paint(new Detail { Perms = 3 }, false));
        p.CanReview = true;
        Run("Paint(null, false)", p, () => p.Paint(null, false));
        Run("Paint(null, true)", p, () => p.Paint(null, true));
        Run("Save(state)", p, () => p.Save(new State()));
        p.Saved = null;
        Run("Save(null)", p, () => p.Save(null));
        Run("Pick(values, 1, true)", p, () => p.Pick(new[] { 1, 2, 3 }, 1, true));
        Run("Pick(values, 5, false)", p, () => p.Pick(new[] { 1, 2, 3 }, 5, false));
        Run("Pick(null, 0, false)", p, () => p.Pick(null, 0, false));
        Console.WriteLine("  last " + p.Last);
        Run("Sample(list)", p, () => p.Sample(new List<int> { 1 }));
        p.Cancelled = true;
        Run("Sample(null)", p, () => p.Sample(null));
    }
}
