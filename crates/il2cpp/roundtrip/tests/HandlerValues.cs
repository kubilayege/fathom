// IL2CPP round-trip test: what a `catch` reads when it differs by the call
// that threw. The native code keeps such a variable in a register, so the
// handler gets a merge over the exception edges, set in landing pads. Throws
// before, inside and after each call that changes the variable, from null
// receivers and interface calls too, in loops, with constants and with
// several variables at once.
using System;
using System.Runtime.CompilerServices;

public interface IValueStep
{
    string Next(string s);
}

public class ValueStep : IValueStep
{
    public int FailAt;
    public int Count;

    [MethodImpl(MethodImplOptions.NoInlining)]
    public string Next(string s)
    {
        Count++;
        if (Count == FailAt)
        {
            throw new InvalidOperationException("step" + Count);
        }
        return s + Count;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public void Check(string s)
    {
        Count++;
        if (Count == FailAt)
        {
            throw new ArgumentException("check" + s);
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public int Number(int n)
    {
        Count++;
        if (Count == FailAt)
        {
            throw new InvalidOperationException("number" + n);
        }
        return n * 3 + 1;
    }
}

public static class HandlerValueCases
{
    [MethodImpl(MethodImplOptions.NoInlining)]
    public static string Reassigned(ValueStep w, string name)
    {
        try
        {
            name = w.Next(name);
            w.Check(name);
            name = w.Next(name);
            w.Check(name);
            return "ok:" + name;
        }
        catch (Exception e)
        {
            return name + "|" + e.Message;
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public static string Stages(ValueStep w, int n)
    {
        int stage = 0;
        try
        {
            n = w.Number(n);
            stage = 1;
            n = w.Number(n);
            stage = 2;
            w.Check("s");
            stage = 5;
            n += w.Number(n);
        }
        catch (InvalidOperationException e)
        {
            return stage + "/" + n + "|" + e.Message;
        }
        catch (ArgumentException e)
        {
            return "arg" + stage + "/" + n + "|" + e.Message;
        }
        return "ok" + stage + "/" + n;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public static string Loop(ValueStep w, int count)
    {
        string last = "none";
        int done = 0;
        try
        {
            for (int i = 0; i < count; i++)
            {
                string next = w.Next(last);
                w.Check(next);
                last = next;
                done = i + 1;
            }
        }
        catch (Exception e)
        {
            return done + ":" + last + "|" + e.GetType().Name;
        }
        return "ok:" + done + ":" + last;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public static string NullReceiver(IValueStep a, IValueStep b, string s)
    {
        string at = "a";
        try
        {
            s = a.Next(s);
            at = "b" + s;
            s = b.Next(s);
            at = "c";
            s += s.Length;
            s = a.Next(s);
        }
        catch (NullReferenceException)
        {
            return at + "|" + s + "|null";
        }
        catch (InvalidOperationException e)
        {
            return at + "|" + s + "|" + e.Message;
        }
        return "ok|" + at + "|" + s;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public static bool Branches(ValueStep w, bool first, out string seen)
    {
        string which;
        seen = "";
        which = "start";
        try
        {
            if (first)
            {
                which = w.Next("x");
                w.Check(which);
            }
            else
            {
                w.Check(which);
                which = "other";
                w.Number(4);
            }
            seen = which;
            return true;
        }
        catch (Exception)
        {
            seen = "failed " + which;
            return false;
        }
    }
}

public static class Program
{
    public static void Main()
    {
        for (int fail = 0; fail <= 5; fail++)
        {
            Console.WriteLine(HandlerValueCases.Reassigned(new ValueStep { FailAt = fail }, "n"));
            Console.WriteLine(HandlerValueCases.Stages(new ValueStep { FailAt = fail }, 2));
            Console.WriteLine(HandlerValueCases.Loop(new ValueStep { FailAt = fail }, 3));
            for (int k = 0; k < 4; k++)
            {
                IValueStep a = (k & 1) != 0 ? null : new ValueStep { FailAt = fail };
                IValueStep b = (k & 2) != 0 ? null : new ValueStep { FailAt = fail };
                Console.WriteLine(HandlerValueCases.NullReceiver(a, b, "q"));
            }
            string seen;
            bool ok = HandlerValueCases.Branches(new ValueStep { FailAt = fail }, true, out seen);
            Console.WriteLine(ok + " " + seen);
            ok = HandlerValueCases.Branches(new ValueStep { FailAt = fail }, false, out seen);
            Console.WriteLine(ok + " " + seen);
        }
        Console.WriteLine(HandlerValueCases.Reassigned(null, "n"));
    }
}
