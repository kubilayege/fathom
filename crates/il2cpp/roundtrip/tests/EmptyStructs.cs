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

// A struct with no fields whose method reads `this`, a struct with a
// state, and extensions that take a struct a call returned by `in` or
// `ref` (`StartLevel(n).Forget()` on UniTask's `UniTaskVoid`).
public struct EmptyTicket
{
    [MethodImpl(MethodImplOptions.NoInlining)]
    public void Forget()
    {
        TokenExtensions.Last = this;
        Console.WriteLine("forget");
    }
}

public struct Ticket
{
    public int Id;
    public int Status;
}

public static class TokenExtensions
{
    public static EmptyTicket Last;

    [MethodImpl(MethodImplOptions.NoInlining)]
    public static void Observe(in this EmptyTicket token)
    {
        Last = token;
        Console.WriteLine("observe");
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public static void Observe(in this Ticket ticket)
    {
        Console.WriteLine("ticket:" + ticket.Id + "/" + ticket.Status);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public static void Close(ref this Ticket ticket)
    {
        ticket.Status = 9;
        Console.WriteLine("closed:" + ticket.Id);
    }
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

    [MethodImpl(MethodImplOptions.NoInlining)]
    static EmptyTicket Start(int level)
    {
        Console.WriteLine("start:" + level);
        return default(EmptyTicket);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static Ticket Issue(int id)
    {
        return new Ticket { Id = id, Status = id * 3 };
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static void Play(bool ready, int level)
    {
        if (ready)
        {
            Start(level).Forget();
            Start(level + 1).Observe();
            Issue(level).Observe();
            Ticket t = Issue(level + 2);
            t.Close();
            t.Observe();
        }
    }

    public static void Main()
    {
        Play(true, 3);
        Play(false, 4);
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
