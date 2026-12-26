// IL2CPP round-trip test: an inlined method that does nothing on a null field, called more than once on one struct.
// The compiler tests the field once and sends null past all of the calls, so the way without the call is not the
// code after the first one. Methods refused for that (Twice, Thrice, Both) print an exception, never a wrong count.
using System;
using System.Runtime.CompilerServices;
using Fathom.MiniTasks;

public sealed class Pool : IMiniOwner
{
    public int Released;
    public string Log = "";
    public void Release(short token) { Released++; Log += "r" + token; }
    public int Left(short token) { return token - Released; }
}

public sealed class Slot
{
    public MiniHandle Handle;
    public int Count;

    [MethodImpl(MethodImplOptions.NoInlining)]
    public void Both() { Handle.Release(); Handle.Release(); }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public void Counted() { Handle.Release(); Count++; Handle.Release(); Count += 10; }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public void Maybe(bool again) { Handle.Release(); if (again) Handle.Release(); Count++; }
}

public static class Program
{
    [MethodImpl(MethodImplOptions.NoInlining)]
    static void Twice(ref MiniHandle h) { h.Release(); h.Release(); }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static void Thrice(ref MiniHandle h) { h.Release(); h.Release(); h.Release(); }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static void Once(ref MiniHandle h) { h.Release(); }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static void Show(string name, Pool p, int n) { Console.WriteLine(name + " " + p.Released + " " + p.Log + " " + n); }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static void Refs(Pool p, int which)
    {
        MiniHandle h = MiniHandle.Of(p, 3);
        if (which == 0) Once(ref h); else if (which == 1) Twice(ref h); else Thrice(ref h);
        Show("ref" + which, p, which);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static void Fields(Pool p, Pool owner, int which)
    {
        var s = new Slot();
        s.Handle = MiniHandle.Of(owner, 4);
        if (which == 0) s.Both(); else if (which == 1) s.Counted(); else s.Maybe(which == 2);
        Show("field" + which, p, s.Count);
    }

    static void Try(string name, Action a) { try { a(); } catch (Exception e) { Console.WriteLine(name + " " + e.GetType().Name); } }

    public static void Main()
    {
        for (int i = 0; i < 3; i++) { int w = i; Try("ref" + i, () => Refs(new Pool(), w)); }
        for (int i = 0; i < 4; i++)
        {
            int w = i;
            Try("field" + i, () => { var p = new Pool(); Fields(p, p, w); });
            Try("field" + i, () => Fields(new Pool(), null, w));
        }
    }
}
