// IL2CPP round-trip test: like AwaitedStructs, where the awaited task's
// result is used after a possible suspension: the resumed way brings the
// awaiter in registers next to the stack slot. Not all of it lifts yet.
using System;
using System.Collections.Generic;
using System.Runtime.CompilerServices;
using Fathom.MiniTasks;

public class Score { public string Name; public int Points; }

public class Flow
{
    public string Log = "";
    public int Total;
    public bool Open;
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
    public async MiniTask<int> Sum(int a, int b) { return await Number(a) + await Number(b); }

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
    public async MiniTask<int> Fails(int x)
    {
        if (x < 0) throw new ArgumentException("negative");
        return await MiniTask.FailWith<int>("late " + x);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public async MiniTask Outer(int x)
    {
        try { Total = await Fails(x); }
        catch (InvalidOperationException e) { Note("outer " + e.Message); }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public async MiniTask Said(string s) { Note(await MiniTask.After(s)); }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public async MiniTask Kept(int x) { Total = await MiniTask.After(x); }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public async MiniTask Took(Score s) { Score t = await MiniTask.After(s); Total += t.Points; Note(t.Name); }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public async MiniTask If(bool b) { if (await MiniTask.After(b)) Note("then"); }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public async MiniTask Both(string s) { string a = await MiniTask.After(s); string b = await MiniTask.After(a + "2"); Note(a + b); }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public async MiniTask Either(bool b, string s) { string a = b ? await MiniTask.After(s) : await Text(s); Note(a); }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public async MiniTask Guarded(string s) { try { Note(await MiniTask.FailWith<string>(s)); } catch (Exception e) { Note("no " + e.Message); } }
}

public static class Program
{
    // One for each result type: nothing here is shared generic code.
    [MethodImpl(MethodImplOptions.NoInlining)]
    static string Told(string name, Flow f, string end, int turns)
    {
        return name + " " + end + " " + f.Log + " " + f.Total + " " + f.Open + " " + turns;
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
    static void Show(string name, Flow f, MiniTask<int> t)
    {
        string end = "";
        Pump.Watch(t, x => end = x.ToString(), e => end = e);
        int turns = Pump.Run();
        Console.WriteLine(Told(name, f, end, turns));
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static void Show(string name, Flow f, MiniTask<string> t)
    {
        string end = "";
        Pump.Watch(t, x => end = x ?? "null", e => end = e);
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
        f = new Flow(); Show("number", f, f.Number(4));
        f = new Flow(); Show("many", f, f.Many(3));
        f = new Flow(); Show("many", f, f.Many(0));
        f = new Flow(); Show("sum", f, f.Sum(4, 9));
        f = new Flow(); Show("text", f, f.Text("hey"));
        f = new Flow(); Show("text", f, f.Text(""));
        f = new Flow(); Show("ask", f, f.Ask(4));
        f = new Flow(); Show("ask", f, f.Ask(3));
        f = new Flow(); Show("best", f, f.Best(all));
        f = new Flow(); Show("best", f, f.Best(new List<Score>()));
        f = new Flow(); Show("table", f, f.Table(new[] { "x", "yyy" }));
        f = new Flow(); Show("fails", f, f.Fails(-1));
        f = new Flow(); Show("fails", f, f.Fails(2));
        f = new Flow(); Show("outer", f, f.Outer(2));
        f = new Flow(); Show("outer", f, f.Outer(-2));
        f = new Flow(); Show("said", f, f.Said("s"));
        f = new Flow(); Show("kept", f, f.Kept(6));
        f = new Flow(); Show("took", f, f.Took(all[1]));
        f = new Flow(); Show("if", f, f.If(true));
        f = new Flow(); Show("if", f, f.If(false));
        f = new Flow(); Show("both", f, f.Both("s"));
        f = new Flow(); Show("either", f, f.Either(true, "s"));
        f = new Flow(); Show("either", f, f.Either(false, "s"));
        f = new Flow(); Show("guarded", f, f.Guarded("s"));
    }
}
