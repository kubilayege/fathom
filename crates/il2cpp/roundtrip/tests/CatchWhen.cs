// IL2CPP round-trip test: `catch ... when` filters and typed catches that
// share code. The native code tests the type and the filter in the landing
// pad and throws a copy of the exception when neither handles it, and an
// exception inside a filter counts as `false`.
using System;
using System.Runtime.CompilerServices;

public class FilterWorker
{
    public int Log;
    public bool FilterThrows;

    [MethodImpl(MethodImplOptions.NoInlining)]
    public int Work(int kind, int n)
    {
        Log = Log * 3 + 1;
        switch (kind)
        {
            case 1: throw new InvalidOperationException("i" + n);
            case 2: throw new ArgumentNullException("a" + n);
            case 3: throw new ArgumentException("b" + n);
            case 4: throw new FormatException("f" + n);
            default: return n + 1;
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public bool Wants(int n)
    {
        Log = Log * 3 + 2;
        if (FilterThrows)
        {
            throw new NotSupportedException();
        }
        return n > 2;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public int Filtered(int kind, int n)
    {
        int r = n;
        try
        {
            r = Work(kind, n);
            r += Work(0, r);
        }
        catch (InvalidOperationException) when (Wants(n))
        {
            r = -r;
            Log += 100;
        }
        catch (ArgumentException e) when (e.Message.Length > 0 && n > 1)
        {
            r = e.Message.Length;
        }
        return r;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public int Shared(int kind, int n)
    {
        int r = 7;
        try
        {
            r = Work(kind, n);
        }
        catch (InvalidOperationException e)
        {
            r += e.Message.Length;
            Log += 1000;
        }
        catch (FormatException e)
        {
            r += e.Message.Length * 2;
            Log += 1000;
        }
        catch (Exception)
        {
            Log += 1000;
        }
        return r + Log;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public string Outer(int kind, int n)
    {
        try
        {
            return "v" + Filtered(kind, n);
        }
        catch (FormatException)
        {
            return "format";
        }
        catch (Exception e)
        {
            return e.GetType().Name;
        }
    }
}

public static class Program
{
    public static void Main()
    {
        for (int kind = 0; kind < 5; kind++)
        {
            for (int n = 0; n < 5; n++)
            {
                for (int t = 0; t < 2; t++)
                {
                    FilterWorker w = new FilterWorker { FilterThrows = t == 1 };
                    string s = w.Outer(kind, n);
                    Console.WriteLine(kind + " " + n + " " + t + " " + s + " " + w.Log);
                }
                FilterWorker q = new FilterWorker();
                Console.WriteLine(q.Shared(kind, n) + " " + q.Log);
            }
        }
    }
}
