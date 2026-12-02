using System;
using System.Runtime.CompilerServices;

public readonly struct EmptyToken
{
    [MethodImpl(MethodImplOptions.NoInlining)]
    public void Forget()
    {
    }
}

public struct EmptyEvent
{
}

public struct WithEmpty
{
    public int Code;
    public EmptyEvent Evt;
}

public class Listener
{
    public int Count;
    public EmptyEvent Last;

    [MethodImpl(MethodImplOptions.NoInlining)]
    public virtual EmptyToken Handle(EmptyEvent evt, int delta)
    {
        Count += delta;
        Last = evt;
        return default(EmptyToken);
    }
}

public class SubListener : Listener
{
    [MethodImpl(MethodImplOptions.NoInlining)]
    public override EmptyToken Handle(EmptyEvent evt, int delta)
    {
        Count += delta * 2;
        Last = evt;
        return default(EmptyToken);
    }
}

public static class Program
{
    [MethodImpl(MethodImplOptions.NoInlining)]
    static EmptyToken RunAndReturn(Listener l, int x)
    {
        l.Handle(default(EmptyEvent), x).Forget();
        return default(EmptyToken);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static ValueTuple MakeUnit(int x)
    {
        Console.WriteLine("unit:" + x);
        return default(ValueTuple);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static WithEmpty Bump(WithEmpty w, int by)
    {
        return new WithEmpty { Code = w.Code + by, Evt = w.Evt };
    }

    public static void Main()
    {
        Listener a = new Listener();
        Listener b = new SubListener();
        RunAndReturn(a, 3).Forget();
        RunAndReturn(b, 4).Forget();
        Console.WriteLine(a.Count + "," + b.Count);
        var u = MakeUnit(7);
        Console.WriteLine(u.ToString());
        var w = Bump(new WithEmpty { Code = 10, Evt = a.Last }, 5);
        Console.WriteLine("w:" + w.Code);
    }
}
