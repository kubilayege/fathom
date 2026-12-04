// IL2CPP round-trip test: `await` inside `try` regions. Roslyn gives each
// `try` a single entry with a state switch inside it; Clang jump-threads the
// outer state dispatch straight to the resume point, so the native `try` is
// entered at several blocks and the lift needs a single-entry dispatcher.
// Covers try/catch, try/finally, nested try, a loop inside a try, and
// faulting as well as successful resumes.
using System;
using System.Runtime.CompilerServices;
using System.Threading.Tasks;

public class AwaitTryWorker
{
    private int log;

    private void Note(int v)
    {
        log = log * 7 + v;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static async Task<int> ValueAsync(int v, bool fail)
    {
        await Task.Delay(1);
        if (fail)
        {
            throw new InvalidOperationException("v" + v);
        }
        return v * 2;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public async Task<int> CatchAsync(int v, bool fail)
    {
        int r = 1;
        try
        {
            r = await ValueAsync(v, fail);
            Note(r);
        }
        catch (InvalidOperationException e)
        {
            Note(e.Message.Length);
            r = -1;
        }
        return r;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public async Task<int> FinallyAsync(int v, bool fail)
    {
        int r = 0;
        try
        {
            r = await ValueAsync(v, fail);
            Note(3);
        }
        finally
        {
            Note(5);
        }
        return r + 1;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public async Task<int> NestedAsync(int v, bool failInner, bool failOuter)
    {
        int r = 0;
        try
        {
            Note(1);
            try
            {
                r = await ValueAsync(v, failInner);
                Note(2);
            }
            catch (InvalidOperationException)
            {
                r = 100;
            }
            r += await ValueAsync(r, failOuter);
        }
        finally
        {
            Note(9);
        }
        return r;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public async Task<int> LoopAsync(int n, int failAt)
    {
        int sum = 0;
        try
        {
            for (int i = 0; i < n; i++)
            {
                sum += await ValueAsync(i, i == failAt);
            }
        }
        catch (InvalidOperationException)
        {
            sum = -sum;
        }
        return sum;
    }

    public int Log => log;
}

public static class Program
{
    static string Run(Func<Task<int>> f)
    {
        try
        {
            return f().GetAwaiter().GetResult().ToString();
        }
        catch (Exception e)
        {
            return e.GetType().Name + ":" + e.Message;
        }
    }

    public static void Main()
    {
        var w = new AwaitTryWorker();
        Console.WriteLine("catch:" + Run(() => w.CatchAsync(4, false)) + ":" + Run(() => w.CatchAsync(4, true)));
        Console.WriteLine("finally:" + Run(() => w.FinallyAsync(5, false)) + ":" + Run(() => w.FinallyAsync(5, true)));
        Console.WriteLine("nested:" + Run(() => w.NestedAsync(6, false, false)) + ":" + Run(() => w.NestedAsync(6, true, false))
            + ":" + Run(() => w.NestedAsync(6, false, true)));
        Console.WriteLine("loop:" + Run(() => w.LoopAsync(4, -1)) + ":" + Run(() => w.LoopAsync(4, 2)));
        Console.WriteLine("log:" + w.Log);
    }
}
