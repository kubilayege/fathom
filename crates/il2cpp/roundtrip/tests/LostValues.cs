using System;
using System.Collections.Generic;
using System.Runtime.CompilerServices;

// Values and exceptions a lift can lose without failing: results of several
// calls written to one reused stack slot, half of a wide load, a raise on a
// path where the compiler knew the reference to be null, overflow checks, the
// width of float arithmetic, and `(x as T).M()` on another type.

public class Gate { public int Team; }
public class Service { public Gate Gate; }
public class Shape { public int Id; public virtual int Sides() { return 0; } }
public class Square : Shape { public int Edge = 4; public int Area() { return Edge * Edge; } }
public class Circle : Shape { public int Radius = 3; }
public struct Step { public string Name; public int Needed; }
public struct Tier { public string Shop; public int Needed; public int[] Rewards; }
public struct Theme { public string Id; public string Popup; public object Icon; public Tier[] Tiers; public int[] Rivals; }
public struct Wide { public float A, B, C, D, E; }

public class Lost
{
    public int Last;
    public long Total;
    public Step[] Steps;
    public string Log = "";

    [MethodImpl(MethodImplOptions.NoInlining)]
    public bool Find(int key, out int value) { value = key * 10 + 1; Last++; return true; }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public int Use(int a, int b, int c) { return a * 10000 + b * 100 + c; }

    // One slot, three results.
    [MethodImpl(MethodImplOptions.NoInlining)]
    public int ThreeOuts(int k)
    {
        Find(k, out int a);
        Find(k + 1, out int b);
        Find(k + 2, out int c);
        return Use(a, b, c);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public int ThreeLookups(Dictionary<int, int> map, int k)
    {
        map.TryGetValue(k, out int a);
        map.TryGetValue(k + 1, out int b);
        map.TryGetValue(k + 2, out int c);
        return Use(a, b, c);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public void Paint(string name, int needed, bool done) { Log += name + ":" + needed + ":" + done + ";"; }

    // A pointer and an int loaded together.
    [MethodImpl(MethodImplOptions.NoInlining)]
    public void PaintSteps(int points)
    {
        for (int i = 0; i < Steps.Length; i++)
        {
            Step step = Steps[i];
            bool done = points >= step.Needed;
            Paint(step.Name, step.Needed, done);
            Total += step.Needed;
        }
    }

    // The same with an int between two references, copied out of a struct's
    // array and passed on twice.
    [MethodImpl(MethodImplOptions.NoInlining)]
    public void PayStep(int view, Tier tier, bool done) { Log += view + tier.Shop + tier.Needed + (tier.Rewards == null ? 0 : tier.Rewards.Length) + done + ";"; }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public static Theme Current() { return new Theme { Id = "t", Tiers = new[] { new Tier { Shop = "s", Needed = 7, Rewards = new int[2] }, new Tier { Shop = "u", Needed = 90 } } }; }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public void PayTiers(int claimed)
    {
        Theme theme = Current();
        int count = theme.Tiers == null ? 0 : theme.Tiers.Length;
        for (int i = 0; i < 3; i++)
        {
            if (i < count)
            {
                Tier tier = theme.Tiers[i];
                bool done = i < claimed;
                int left = count - i;
                Paint(left.ToString(), left, done);
                PayStep(i, tier, done);
                PayStep(-i, tier, !done);
            }
            else
                Paint("off", i, false);
        }
    }

    // Three results of shared generic code, each returned in one slot.
    [MethodImpl(MethodImplOptions.NoInlining)]
    public void Flood(List<int> corners, bool[] marks)
    {
        bool changed = true;
        while (changed)
        {
            changed = false;
            for (int i = 0; i + 2 < corners.Count; i += 3)
            {
                int a = corners[i];
                int b = corners[i + 1];
                int c = corners[i + 2];
                if (marks[a] == marks[b] && marks[b] == marks[c])
                    continue;
                marks[a] = marks[b] = marks[c] = true;
                changed = true;
            }
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public static bool IsOwn(Gate gate, int id) { return gate == null ? id > 5 : gate.Team == id; }

    // `gate` is known to be null where `service` is.
    [MethodImpl(MethodImplOptions.NoInlining)]
    public int Resolve(Service service, int id)
    {
        Gate gate = service?.Gate;
        if (IsOwn(gate, id))
            return gate.Team;
        return -1;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public int CountIfWon(List<int> list, bool won)
    {
        if (list == null)
            Log += "none;";
        if (won && list.Count > 0)
            return list[0];
        return -1;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public int Earn(int have, int more) { return checked(have + more); }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public int Narrow(long value) { return checked((int)value * 2); }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public long Animate(float t, long from, long to) { return (long)((double)t * (to - from) + from + 0.1); }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public double Rounded(int i) { float f = i; return f; }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public int AreaOf(Shape shape) { return (shape as Square).Area(); }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public int EdgeOf(Shape shape) { return (shape as Square).Edge; }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public float Nine(int a, int b, int c, int d, int e, int f, int g, Wide w) { return a + b + c + d + e + f + g + w.A + w.B * 2 + w.C * 3 + w.D * 4 + w.E * 5; }

    // A struct passed on the stack, filled on one path only in part.
    [MethodImpl(MethodImplOptions.NoInlining)]
    public float Merge(bool full, float x)
    {
        Wide w = default;
        w.A = x;
        if (full) { w.B = x + 1; w.C = x + 2; w.D = x + 3; }
        w.E = x + 4;
        return Nine(1, 2, 3, 4, 5, 6, 7, w);
    }

    // Index checks of other forms than `i < array.Length`: each comes before the
    // write of Last. (No division by zero: IL2CPP leaves that check out.)
    [MethodImpl(MethodImplOptions.NoInlining)]
    public int Twice(int[] values, int i, int d) { int v = values[i * 2 + 1]; Last = d; return v + d; }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public int Pair(int[] values, int i, int d) { int v = values[i]; int w = values[i + 1]; Last = d; return v * w + d; }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public int Unused(int[] values, int i, int d) { _ = values[i]; Last = d; return d; }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public int First4(int[] values, int d) { int v = values[0] + values[1] + values[2] + values[3]; Last = d; return v + d; }
}

public static class Program
{
    static void Try(string name, Func<object> f)
    {
        string text;
        try { text = "" + f(); }
        catch (Exception e) { text = e.GetType().Name; }
        Console.WriteLine(name + " " + text);
    }

    public static void Main()
    {
        var l = new Lost { Steps = new[] { new Step { Name = "a", Needed = 5 }, new Step { Name = "b", Needed = 70 } } };
        var map = new Dictionary<int, int> { { 1, 11 }, { 2, 22 }, { 3, 33 } };
        Try("outs", () => l.ThreeOuts(1));
        Try("lookups", () => l.ThreeLookups(map, 1));
        Try("steps", () => { l.PaintSteps(9); return l.Log + l.Total; });
        Try("tiers", () => { l.Log = ""; l.PayTiers(1); return l.Log; });
        Try("flood", () => { var m = new bool[7]; m[4] = true; l.Flood(new List<int>(new[] { 0, 1, 2, 2, 3, 4, 5, 6, 5 }), m); return string.Join(",", m); });
        var service = new Service { Gate = new Gate { Team = 3 } };
        foreach (int id in new[] { 3, 4, 9 }) { Try("resolve", () => l.Resolve(service, id)); Try("resolve null", () => l.Resolve(null, id)); }
        foreach (bool won in new[] { false, true }) { Try("won", () => l.CountIfWon(new List<int>(new[] { 8 }), won)); Try("won null", () => l.CountIfWon(null, won)); }
        Try("earn", () => l.Earn(1, 2)); Try("earn max", () => l.Earn(int.MaxValue, 1));
        Try("narrow", () => l.Narrow(21)); Try("narrow big", () => l.Narrow(1L << 40)); Try("narrow twice", () => l.Narrow(1L << 30));
        Try("animate", () => l.Animate(0.37f, 123456789, 987654321)); Try("rounded", () => l.Rounded(16777217));
        foreach (Shape s in new Shape[] { new Square(), new Circle(), null }) { Try("area", () => l.AreaOf(s)); Try("edge", () => l.EdgeOf(s)); }
        Try("merge", () => l.Merge(true, 1.5f)); Try("merge part", () => l.Merge(false, 1.5f));
        var v = new[] { 1, 2, 3, 4, 5 };
        foreach (int d in new[] { 5, 8 })
        {
            foreach (int i in new[] { 1, 2, 4, -1 })
            {
                Try("twice", () => l.Twice(v, i, d)); Console.WriteLine(l.Last); Try("pair", () => l.Pair(v, i, d)); Console.WriteLine(l.Last); Try("unused", () => l.Unused(v, i, d)); Console.WriteLine(l.Last);
            }
            Try("first4", () => l.First4(v, d)); Console.WriteLine(l.Last); Try("first4 short", () => l.First4(new int[2], d)); Console.WriteLine(l.Last);
        }
    }
}
