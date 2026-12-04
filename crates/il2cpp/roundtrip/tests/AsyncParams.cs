// IL2CPP round-trip test: async methods whose parameters live in the state
// machine. IL2CPP's kickoff copies a reference argument into the state
// machine through a local (for the write barrier), which the async
// re-sugaring has to follow back to the parameter: a parameter it misses
// becomes a local of the method that is read as its default.
using System;
using System.Runtime.CompilerServices;
using System.Threading.Tasks;

public struct ParamPair
{
    public int A;
    public string B;
}

public class AsyncParamsWorker
{
    private string log = "";

    [MethodImpl(MethodImplOptions.NoInlining)]
    public async Task NoteAsync(string text)
    {
        log = log + "[" + text + "]";
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public async Task<string> JoinAsync(string topic, string action, object payload, int timeout)
    {
        return topic + "/" + action + "/" + (payload == null ? "null" : payload.ToString()) + "/" + timeout;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public static async Task<int> MeasureAsync(string text, ParamPair pair)
    {
        if (text == null)
        {
            return -1;
        }
        return text.Length * 100 + pair.A + (pair.B == null ? 0 : pair.B.Length);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public async Task<int> CatchAsync(string text)
    {
        try
        {
            return int.Parse(text);
        }
        catch (FormatException)
        {
            return text.Length;
        }
    }

    public string Log => log;
}

public static class Program
{
    public static void Main()
    {
        var worker = new AsyncParamsWorker();
        worker.NoteAsync("one").Wait();
        worker.NoteAsync("two").Wait();
        Console.WriteLine("note:" + worker.Log);
        Console.WriteLine("join:" + worker.JoinAsync("t", "a", 42, 7).Result);
        Console.WriteLine("join:" + worker.JoinAsync("x", null, null, 0).Result);
        var pair = new ParamPair { A = 3, B = "four" };
        Console.WriteLine("measure:" + AsyncParamsWorker.MeasureAsync("hello", pair).Result);
        Console.WriteLine("measure:" + AsyncParamsWorker.MeasureAsync(null, pair).Result);
        Console.WriteLine("catch:" + worker.CatchAsync("123").Result);
        Console.WriteLine("catch:" + worker.CatchAsync("abcde").Result);
    }
}
