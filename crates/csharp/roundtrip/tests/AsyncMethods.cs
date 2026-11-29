// Round-trip test for async methods written back with await: values and
// no values, ConfigureAwait, awaits in loops, in try/catch/finally and in
// using, generic async methods, ValueTask, async void, and exceptions
// that must surface from the awaiting method (stack traces name it).
using System;
using System.IO;
using System.Threading.Tasks;

public class Worker
{
    private int bias = 2;

    public async Task<int> Compute(int x)
    {
        int a = await Task.FromResult(x + bias);
        await Task.Yield();
        return a * 2;
    }

    public async Task<int> Sum(int n)
    {
        int total = 0;
        for (int i = 0; i < n; i++)
            total += await Task.FromResult(i).ConfigureAwait(false);
        return total;
    }

    public async Task<string> Guarded(Task<int> task)
    {
        string log = "";
        try
        {
            log += await task;
            throw new InvalidOperationException("boom");
        }
        catch (InvalidOperationException e)
        {
            log += " caught " + e.Message;
        }
        finally
        {
            log += " finally";
        }
        using (var writer = new StringWriter())
        {
            await writer.WriteAsync("w");
            log += " " + writer;
        }
        return log;
    }

    public static async Task<T> Echo<T>(T value)
    {
        await Task.Delay(1);
        return value;
    }

    public static async ValueTask<int> Twice(int x) => await Task.FromResult(x) * 2;
}

public static class Program
{
    static int fired;

    static async void Fire() { await Task.Yield(); fired++; }

    static async Task Fails()
    {
        await Task.Yield();
        throw new ArgumentException("bad");
    }

    static async Task Run()
    {
        var w = new Worker();
        Console.WriteLine(await w.Compute(5));
        Console.WriteLine(await w.Sum(5));
        Console.WriteLine(await w.Guarded(Task.FromResult(7)));
        Console.WriteLine(await Worker.Echo("echo") + await Worker.Echo(3));
        Console.WriteLine(await Worker.Twice(21));
        try { await Fails(); }
        catch (ArgumentException e) { Console.WriteLine(e.Message + " from " + e.TargetSite.Name); }
    }

    public static int Main()
    {
        Run().GetAwaiter().GetResult();
        Fire();
        System.Threading.Thread.Sleep(50);
        Console.WriteLine(fired);
        return 0;
    }
}
