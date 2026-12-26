// Where an exception leaves a `try`, and what its handlers and the code
// after them then read.
using System;
using System.Collections.Generic;
using System.Runtime.CompilerServices;

public class Reply
{
    public int Level;
    public void Touch() { }
}

public class Work
{
    public int FailAt;
    public int Count;
    public int Open;
    public bool Joining;

    [MethodImpl(MethodImplOptions.NoInlining)]
    public void Step(string s)
    {
        Count++;
        if (Count == FailAt) throw new InvalidOperationException(s);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public bool Done(string s)
    {
        Count++;
        if (Count == FailAt) throw new InvalidOperationException(s);
        return s.Length == 3;
    }

    // Only the null check of `r` is left of the call.
    [MethodImpl(MethodImplOptions.NoInlining)]
    public void Join(Reply r)
    {
        try
        {
            r.Touch();
            Joining = false;
        }
        catch (Exception)
        {
            Console.WriteLine("join failed");
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public int Checked(Reply r)
    {
        int n = 1;
        try
        {
            Joining = r.Level > 3;
            n = 2;
        }
        catch (NullReferenceException)
        {
            n += 10;
        }
        return n;
    }

    // A state the finally tests, changed between the calls of a `try` whose
    // own `catch` goes on.
    [MethodImpl(MethodImplOptions.NoInlining)]
    public void Nested(int state)
    {
        Open++;
        try
        {
            try
            {
                Step("a");
                state = 0;
                Step("b");
                state = -1;
                Step("c");
            }
            catch (Exception e)
            {
                Console.WriteLine("inner " + e.Message);
                Step("d");
            }
        }
        finally
        {
            if (state < 0) Open--;
        }
        Console.WriteLine("open " + Open);
    }

    // The state changes on one way on from a call the branch tests.
    [MethodImpl(MethodImplOptions.NoInlining)]
    public void Tested(int state, string s)
    {
        Open++;
        try
        {
            try
            {
                Step("a");
                if (!Done(s))
                {
                    state = 0;
                    Step("b");
                    return;
                }
                Step("c");
            }
            catch (Exception e)
            {
                Console.WriteLine("inner " + e.Message);
                Step("d");
            }
        }
        finally
        {
            if (state < 0) Open--;
        }
        Console.WriteLine("open " + Open);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public int AfterCatch(int n)
    {
        try
        {
            Step("a");
            n = 5;
            Step("b");
            n = 7;
            if (!Done("xx"))
            {
                n = 9;
                Step("c");
            }
        }
        catch (Exception)
        {
            Console.WriteLine("caught");
        }
        return n;
    }
}

public static class Program
{
    static void Try(string name, Work w, Action a)
    {
        try { a(); }
        catch (Exception e) { Console.WriteLine(name + " threw " + e.GetType().Name + " " + e.Message.Length); }
        Console.WriteLine(name + " " + w.Count + " " + w.Open + " " + w.Joining);
    }

    public static void Main()
    {
        Work j = new Work { Joining = true };
        Try("join", j, () => j.Join(new Reply()));
        Try("join null", j, () => j.Join(null));
        Try("checked", j, () => Console.WriteLine(j.Checked(new Reply { Level = 4 })));
        Try("checked null", j, () => Console.WriteLine(j.Checked(null)));
        for (int k = 0; k < 7; k++)
        {
            Work w = new Work { FailAt = k };
            Try("nested " + k, w, () => w.Nested(-1));
            Work t = new Work { FailAt = k };
            Try("tested " + k, t, () => t.Tested(-1, "xyz"));
            Work u = new Work { FailAt = k };
            Try("tested2 " + k, u, () => u.Tested(-1, "x"));
            Work v = new Work { FailAt = k };
            Try("after " + k, v, () => Console.WriteLine(v.AfterCatch(3)));
        }
    }
}
