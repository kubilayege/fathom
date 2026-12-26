// IL2CPP round-trip test: `finally` blocks large enough, and left in enough
// ways, that clang keeps them in functions of their own. The exception in
// flight goes through a variable there, and leaves the function past the
// registers it saved, which the handler around the call reads. Throws
// before, inside and after each call of the `try`, and in the `finally`.
using System;
using System.Collections.Generic;
using System.Runtime.CompilerServices;

public class FinallyLog
{
    public int FailAt;
    public int Count;
    public List<string> Lines = new List<string>();
    public Dictionary<string, int> Totals = new Dictionary<string, int>();
    public bool Open;

    [MethodImpl(MethodImplOptions.NoInlining)]
    public int Do(string what, int n)
    {
        Count++;
        if (Count == FailAt)
        {
            throw new InvalidOperationException(what + n);
        }
        Lines.Add(what);
        return n + Count;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public int ManyExits(int kind, int n)
    {
        Open = true;
        int total = n;
        try
        {
            total = Do("start", total);
            if (kind == 0)
            {
                return total;
            }
            total += Do("one", total);
            if (kind == 1)
            {
                return total * 2;
            }
            for (int i = 0; i < kind; i++)
            {
                total += Do("loop", i);
                if (total > 40)
                {
                    return -total;
                }
            }
            Do("end", total);
        }
        finally
        {
            Open = false;
            Lines.Add("closed" + total);
            int old;
            Totals.TryGetValue("t", out old);
            Totals["t"] = old + total;
            if (Lines.Count > 3)
            {
                Lines.RemoveAt(0);
                Totals["removed"] = Lines.Count;
            }
            for (int i = 0; i < Lines.Count; i++)
            {
                Totals[Lines[i]] = Lines[i].Length;
            }
        }
        return total + 1000;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public string Around(int kind, string name)
    {
        string at = name;
        int n = kind;
        try
        {
            at = name + "1";
            try
            {
                n = Do("in", n);
                if (kind == 0)
                {
                    return at + n;
                }
                at = name + "2";
                n = Do("in2", n);
                if (kind == 1)
                {
                    return at + "x" + n;
                }
                n += Do("in3", n);
            }
            finally
            {
                Open = !Open;
                Lines.Add(at);
                Totals[at] = n;
                n = Do("finally", n);
                if (Totals.ContainsKey("in"))
                {
                    Totals.Remove("in");
                    Lines.Clear();
                }
                for (int i = 0; i < Lines.Count; i++)
                {
                    n += Lines[i].Length;
                }
            }
            at = name + "3";
            Do("after", n);
        }
        catch (InvalidOperationException e)
        {
            return "caught " + at + " " + n + " " + name + " " + e.Message;
        }
        return "end " + at + n;
    }

    public void Show(string head)
    {
        List<string> keys = new List<string>(Totals.Keys);
        keys.Sort(string.CompareOrdinal);
        string s = head + " " + Open + " " + string.Join(",", Lines.ToArray());
        foreach (string k in keys)
        {
            s += " " + k + "=" + Totals[k];
        }
        Console.WriteLine(s);
    }
}

public static class Program
{
    public static void Main()
    {
        for (int kind = 0; kind < 5; kind++)
        {
            for (int fail = 0; fail < 8; fail++)
            {
                FinallyLog a = new FinallyLog { FailAt = fail };
                string head;
                try
                {
                    head = "r" + a.ManyExits(kind, 3);
                }
                catch (Exception e)
                {
                    head = e.Message;
                }
                a.Show(kind + "." + fail + " " + head);
                FinallyLog b = new FinallyLog { FailAt = fail };
                b.Show(kind + "." + fail + " " + b.Around(kind, "k"));
            }
        }
    }
}
