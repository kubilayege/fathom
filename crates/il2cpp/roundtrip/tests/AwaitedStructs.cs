// IL2CPP round-trip test: await on a task struct of another assembly, whose
// IsCompleted, GetResult, SetResult and SetException are inlined and end in
// one interface call each.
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
    public async MiniTask Plain() { Note("a"); await MiniTask.Yield(); Note("b"); }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public async MiniTask Twice(bool first)
    {
        if (first) { await MiniTask.Yield(); Note("first"); }
        else { Open = true; await Plain(); }
        Note(first ? "1" : "2");
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public async MiniTask Careful(bool fail)
    {
        try
        {
            if (fail) await MiniTask.Fail("broken");
            else await MiniTask.Yield();
            Note("fine");
        }
        catch (InvalidOperationException e) { Note("caught " + e.Message); }
        finally { Note("done"); }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public async MiniTask<string> Named(string s) { await MiniTask.Yield(); Note(s); return Log; }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public async MiniTask<bool> Flag(bool b) { await MiniTask.Yield(); Open = b; return b; }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public async MiniTask<Score> Made(int n) { await Plain(); return new Score { Name = "m" + n, Points = n }; }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public async MiniTask<int> Count(int n) { int k = 0; while (k < n) { await MiniTask.Yield(); k++; } return k; }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public async MiniTask Choose(int x)
    {
        if (await Flag(x > 3)) Note("yes");
        else Note("no");
        if (!await MiniTask.FromResult(x == 5)) return;
        Note("five");
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public async MiniTask Close()
    {
        if (!Open) return;
        Open = false;
        await MiniTask.Yield();
        Note("closed");
    }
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

    public static void Main()
    {
        Flow f;
        f = new Flow(); Show("plain", f, f.Plain());
        f = new Flow(); Show("twice", f, f.Twice(true));
        f = new Flow(); Show("twice", f, f.Twice(false));
        f = new Flow(); Show("careful", f, f.Careful(false));
        f = new Flow(); Show("careful", f, f.Careful(true));
        f = new Flow(); Show("named", f, f.Named("s"));
        f = new Flow(); Show("flag", f, f.Flag(true));
        f = new Flow(); Show("made", f, f.Made(3));
        f = new Flow(); Show("count", f, f.Count(3));
        f = new Flow(); Show("count", f, f.Count(0));
        f = new Flow(); Show("choose", f, f.Choose(1));
        f = new Flow(); Show("choose", f, f.Choose(4));
        f = new Flow(); Show("choose", f, f.Choose(5));
        f = new Flow(); Show("close", f, f.Close());
        f = new Flow(); f.Open = true; Show("close", f, f.Close());
    }
}
