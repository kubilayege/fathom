// IL2CPP round-trip test: results of calls left in one stack slot and read
// late, and stack arguments that differ by path.
using System;
using System.Collections.Generic;
using System.Runtime.CompilerServices;

public struct Quad { public float X, Y, Z, W; }
public struct Pose { public Quad Turn; public float A, B, C; }
public class Animal { public string Name = "animal"; }
public class Dog : Animal { public int Age = 3; [MethodImpl(MethodImplOptions.NoInlining)] public int Bark(int n) { return this == null ? -n : n * 2; } }
public class Cat : Animal { }

public class Slots
{
    public string Log = "";
    public int Field = 5;

    [MethodImpl(MethodImplOptions.NoInlining)]
    public Pose Make(float seed) { return new Pose { Turn = new Quad { X = seed, Y = seed + 1, Z = seed + 2, W = seed + 3 }, A = seed * 2, B = seed * 3, C = seed * 4 }; }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public void Note(string s) { Log += s + ";"; }

    // Two results in one slot; the first is read after a call and a branch.
    [MethodImpl(MethodImplOptions.NoInlining)]
    public float Late(bool second)
    {
        Pose p = Make(1);
        Note("first");
        float kept = p.Turn.Z;
        if (second) { p = Make(10); Note("second"); }
        Note("late" + p.C);
        return kept * 1000 + p.Turn.W + p.B;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public float LateLoop(int n)
    {
        float sum = 0;
        Pose last = default;
        for (int i = 0; i < n; i++)
        {
            Pose p = Make(i);
            Note("n");
            sum += p.A - last.C;
            last = p;
        }
        return sum + last.Turn.Y;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public int LateOut(Dictionary<string, int> map)
    {
        bool a = map.TryGetValue("a", out int x);
        Note("x");
        int y = 0;
        bool b = a && map.TryGetValue("b", out y);
        Note("y");
        return (a ? x : -1) * 100 + (b ? y : -1);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public float Many(int a, int b, int c, int d, int e, int f, int g, int h, string s, float x, int last) { return a + b + c + d + e + f + g + h * 2 + s.Length * 3 + x * 5 + last * 7; }

    // The ninth argument and the last go on the stack, from different paths.
    [MethodImpl(MethodImplOptions.NoInlining)]
    public float StackPaths(int mode, string s)
    {
        string t; int last;
        if (mode == 0) { t = s; last = 1; }
        else if (mode == 1) { t = s + "xx"; last = Field; Note(t); }
        else { t = "none"; last = mode * 3; }
        return Many(1, 2, 3, 4, 5, 6, 7, mode, t, mode + 0.5f, last);
    }

    // A call on `x as C`, where the call itself does not fail on null.
    [MethodImpl(MethodImplOptions.NoInlining)]
    public int BarkOf(Animal a, int n) { var d = a as Dog; Note(a == null ? "null" : a.Name); return d.Bark(n); }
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
        var s = new Slots();
        Try("late", () => s.Late(false)); Try("late2", () => s.Late(true)); Try("loop", () => s.LateLoop(4));
        Try("out", () => s.LateOut(new Dictionary<string, int> { { "a", 4 }, { "b", 9 } }));
        Try("out1", () => s.LateOut(new Dictionary<string, int> { { "a", 4 } }));
        Try("out0", () => s.LateOut(new Dictionary<string, int>()));
        for (int i = 0; i < 4; i++) { int m = i; Try("stack", () => s.StackPaths(m, "abc")); }
        foreach (Animal a in new Animal[] { new Dog(), new Cat(), new Animal(), null }) { if (a == null || a is Dog) Try("bark", () => s.BarkOf(a, 6)); }
        Console.WriteLine(s.Log);
    }
}
