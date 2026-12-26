// IL2CPP round-trip test: awaited results in shapes that do not lift yet:
// awaits in a loop and in a row, a bool worked out after the await, a class
// kept over a loop's awaits, a dictionary filled by awaits inside a try, and
// one of two awaits.
using System;
using System.Collections.Generic;
using System.Runtime.CompilerServices;
using Fathom.MiniTasks;

public class Score { public string Name; public int Points; }

public class Flow
{
    public string Log = "";
    public int Total;
    void Note(string s) { Log += s + ";"; }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public async MiniTask<int> Number(int x)
    {
        int y = await MiniTask.After(x + 1);
        Total += y;
        return y * 2;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public async MiniTask Many(int n)
    {
        for (int i = 0; i < n; i++) { Note("i" + i); await MiniTask.Yield(); }
        await MiniTask.Yield();
        await MiniTask.Yield();
        Total += n;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public async MiniTask<string> Text(string s)
    {
        if (string.IsNullOrEmpty(s)) return "none";
        string t = await MiniTask.After(s + "!");
        return t + t.Length;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public async MiniTask<bool> Ask(int x) { await MiniTask.Yield(); return x > 3; }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public async MiniTask<Score> Best(List<Score> all)
    {
        Score best = null;
        foreach (var s in all)
        {
            int p = await MiniTask.After(s.Points);
            if (best == null || p > best.Points) best = s;
        }
        return best;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public async MiniTask<Dictionary<string, int>> Table(string[] names)
    {
        try
        {
            var d = new Dictionary<string, int>();
            foreach (var n in names) d[n] = await Number(n.Length);
            return d;
        }
        catch (InvalidOperationException e) { Note(e.Message); return null; }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public async MiniTask Either(bool b, string s) { string a = b ? await MiniTask.After(s) : await Text(s); Note(a); }
}

public static class Program
{
    // One for each result type: nothing here is shared generic code.
    [MethodImpl(MethodImplOptions.NoInlining)]
    static string Told(string name, Flow f, string end, int turns)
    {
        return name + " " + end + " " + f.Log + " " + f.Total + " " + turns;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static void Show(string name, Flow f, MiniTask t)
    {
        string end = "";
        Pump.Watch(t, () => end = "ok", e => end = e);
        int turns = Pump.Run();
        Console.WriteLine(Told(name, f, end, turns));
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static void Show(string name, Flow f, MiniTask<bool> t)
    {
        string end = "";
        Pump.Watch(t, x => end = x ? "T" : "F", e => end = e);
        int turns = Pump.Run();
        Console.WriteLine(Told(name, f, end, turns));
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static void Show(string name, Flow f, MiniTask<Score> t)
    {
        string end = "";
        Pump.Watch(t, x => end = x == null ? "null" : x.Name + x.Points, e => end = e);
        int turns = Pump.Run();
        Console.WriteLine(Told(name, f, end, turns));
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static void Show(string name, Flow f, MiniTask<Dictionary<string, int>> t)
    {
        string end = "";
        Pump.Watch(t, x => end = x == null ? "null" : x.Count + ":" + x["x"] + "," + x["yyy"], e => end = e);
        int turns = Pump.Run();
        Console.WriteLine(Told(name, f, end, turns));
    }

    public static void Main()
    {
        var all = new List<Score>();
        for (int i = 0; i < 3; i++) all.Add(new Score { Name = "n" + i, Points = i == 0 ? 3 : 8 });
        Flow f;
        f = new Flow(); Show("many", f, f.Many(3));
        f = new Flow(); Show("many", f, f.Many(0));
        f = new Flow(); Show("ask", f, f.Ask(4));
        f = new Flow(); Show("ask", f, f.Ask(3));
        f = new Flow(); Show("best", f, f.Best(all));
        f = new Flow(); Show("best", f, f.Best(new List<Score>()));
        f = new Flow(); Show("table", f, f.Table(new[] { "x", "yyy" }));
        f = new Flow(); Show("either", f, f.Either(true, "s"));
        f = new Flow(); Show("either", f, f.Either(false, "s"));
    }
}
