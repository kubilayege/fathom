// IL2CPP round-trip test: several loops over lists in one method, with
// throws inside them. Clang puts the record C++ keeps for a loop's
// `finally` (the exception in flight and the enumerator's address) where
// the enumerator `GetEnumerator` returned was, once it has copied it. Also
// structs that see the same bytes in two ways (a union of channels, `decimal`) as
// arguments and results, and lists cleared after a loop emptied them. Built
// with full generic sharing too, where `Current` copies by the size of the
// element and a nullable field's flag is found by its address.
using System;
using System.Collections.Generic;
using System.Runtime.CompilerServices;
using System.Text;

public class Pick
{
    public int Id;
    public string Name;
    public bool Seen;
    public DateTime? Due;
}

public class EnumeratorSlots
{
    public List<Pick> Picks = new List<Pick>();
    public List<int> Numbers = new List<int>();
    public List<Spot> Points = new List<Spot>();
    public StringBuilder Log = new StringBuilder();
    public int FailAt = -1;

    [MethodImpl(MethodImplOptions.NoInlining)]
    public int Check(int n)
    {
        if (n == FailAt)
        {
            throw new InvalidOperationException("check " + n);
        }
        return n * 3;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public int MarkThenCount(int id)
    {
        foreach (Pick p in Picks)
        {
            p.Seen = p.Id == id;
        }
        int seen = 0;
        foreach (Pick p in Picks)
        {
            if (p.Seen)
            {
                seen += Check(p.Id);
            }
        }
        foreach (int n in Numbers)
        {
            seen += Check(n);
        }
        return seen;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public int Nested()
    {
        int total = 0;
        foreach (int n in Numbers)
        {
            foreach (Pick p in Picks)
            {
                if (p.Id > n)
                {
                    total += Check(p.Id - n);
                    break;
                }
            }
            Log.Append(n).Append(';');
        }
        return total;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public Spot Sum(Spot from)
    {
        foreach (Spot v in Points)
        {
            from += v * Check((int)v.x);
        }
        foreach (Spot v in Points)
        {
            from -= v;
        }
        return from;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public Pick Find(int id)
    {
        foreach (Pick p in Picks)
        {
            if (Check(p.Id) == id * 3)
            {
                return p;
            }
        }
        return null;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public int Drain()
    {
        int n = 0;
        for (int i = Picks.Count - 1; i >= 0; i--)
        {
            n += Check(Picks[i].Id);
            Picks.RemoveAt(i);
        }
        Picks.Clear();
        return n;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public Tint Darker(Tint c, byte by)
    {
        return new Tint((byte)(c.r - by), (byte)(c.g - by), c.b, 255);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public Tint Pass(bool dark, Tint c)
    {
        return dark ? Darker(c, 9) : c;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public decimal Price(bool sale, decimal full, decimal reduced)
    {
        Log.Append(sale);
        return sale ? reduced : full;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public bool Late(int i, DateTime now)
    {
        if (Picks[i].Due.HasValue)
        {
            Log.Append('d');
            if (Picks[i].Due < now)
            {
                return true;
            }
        }
        return false;
    }

    public EnumeratorSlots Fill()
    {
        for (int i = 1; i < 5; i++)
        {
            Picks.Add(new Pick { Id = i * 2, Name = "p" + i });
            Numbers.Add(i);
            Points.Add(new Spot(i, i * 0.5f, -i));
        }
        return this;
    }
}

public static class Program
{
    static void Try(string name, Func<object> f)
    {
        try
        {
            Console.WriteLine(name + ": " + f());
        }
        catch (Exception e)
        {
            Console.WriteLine(name + ": " + e.GetType().Name + " " + e.Message);
        }
    }

    static string Show(Spot v)
    {
        return v.x.ToString("R") + "," + v.y.ToString("R") + "," + v.z.ToString("R");
    }

    static string Show(Tint c)
    {
        return c.r + "," + c.g + "," + c.b + "," + c.a;
    }

    public static void Main()
    {
        for (int fail = -1; fail < 9; fail++)
        {
            EnumeratorSlots s = new EnumeratorSlots { FailAt = fail }.Fill();
            Try("mark " + fail, () => s.MarkThenCount(4));
            Try("nested " + fail, () => s.Nested() + " " + s.Log);
            Try("sum " + fail, () => Show(s.Sum(new Spot(1, 2, 3))));
            Try("find " + fail, () => s.Find(6)?.Name);
            Try("drain " + fail, () => s.Drain());
            Try("left " + fail, () => s.Picks.Count);
        }
        EnumeratorSlots e = new EnumeratorSlots { Picks = null, Numbers = null };
        Try("null", () => e.MarkThenCount(1));
        Try("null", () => e.Nested());
        Try("null", () => e.Drain());
        EnumeratorSlots d = new EnumeratorSlots().Fill();
        d.Picks[1].Due = new DateTime(2020, 1, 1);
        d.Picks[2].Due = new DateTime(2030, 1, 1);
        for (int i = 0; i < 4; i++)
        {
            Try("late " + i, () => d.Late(i, new DateTime(2025, 1, 1)) + " " + d.Log);
        }
        Try("dark", () => Show(e.Pass(true, new Tint(10, 20, 30, 40))));
        Try("same", () => Show(e.Pass(false, new Tint(10, 20, 30, 40))));
        Try("price", () => e.Price(false, 1.25m, 0.5m));
        Try("price", () => e.Price(true, 1.25m, 99999999999.99m));
    }
}
