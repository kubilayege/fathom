// IL2CPP round-trip test, built with full generic sharing (codegen): the
// value-type instances of generic code run its fully shared body, which
// takes and returns a value of a type parameter through a pointer. A
// generic struct over a type parameter goes that way only when its size
// depends on the parameter (a field of the parameter's type, directly or in
// a nested struct); one whose fields have a fixed size (a reference, an
// int) is passed and returned in registers like any struct: TaskAwaiter<T>
// from Task<T>.GetAwaiter() in an async method, and structs over a list or
// an array of T from generic code of another assembly. An awaited
// interface result and a parsed class result that fully shared code
// returns through one stack slot are both passed on.
using System;
using System.Runtime.CompilerServices;
using System.Threading.Tasks;
using Fathom.Lib.SharedGenerics;

public class Loader
{
    private int total;

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static Task<Reading> ReadAsync(int v)
    {
        return Task.FromResult(new Reading { Value = v, Scale = 0.5f });
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static Task<Mode> ModeAsync(int v)
    {
        return Task.FromResult((Mode)(v % 3));
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public async Task LoadAsync(int v)
    {
        Reading r = await ReadAsync(v);
        total += r.Value + (int)(r.Scale * 10f);
        Mode m = await ModeAsync(v);
        if (m == Mode.Auto)
        {
            total += 1000;
        }
        else
        {
            total += (int)m * 100;
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static Task<IReply> FetchAsync(string what)
    {
        return Task.FromResult<IReply>(new Reply { Payload = what + "!" });
    }

    // The awaited reply and the parsed result go through one result slot.
    [MethodImpl(MethodImplOptions.NoInlining)]
    public async Task<Rank> RankAsync(string what)
    {
        IReply reply = await FetchAsync(what);
        return Parser.Parse<Rank>(reply.Payload);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public async Task<Note> NoteAsync(string what)
    {
        IReply reply = await FetchAsync(what);
        return Parser.Parse<Note>(reply.Payload);
    }

    public int Total => total;
}

public static class Program
{
    static Reading first;
    static Reading second;

    [MethodImpl(MethodImplOptions.NoInlining)]
    static string Bags(int a, int b)
    {
        Bag<int> ints = Shared.MakeBag(a, b);
        Bag<Reading> reads = Shared.MakeBag(first, second);
        int w = Shared.Weigh(ints, 3) + Shared.Weigh(reads, 5);
        return ints.Items[1] + "," + reads.Items[0].Value + "," + ints.Count + "," + w;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static string Pairs(int a)
    {
        Pairing<int> p = Shared.Pair(a, "p");
        Pairing<Mode> q = Shared.Pair(Mode.On, "qq");
        return p.Name + p.Left[1] + q.Name + (int)q.Left[0] + Shared.Width(p) + "," + Shared.Width(q);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static int Held(int a)
    {
        Holder<int> h = Shared.Hold(a, 7);
        return h.Item * 10 + h.Tag;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static long Wrapped(int a)
    {
        Outer<long> o = Shared.Wrap((long)a * 3, 4);
        return o.Inner.Item * 1000 + o.Inner.Tag * 10 + o.Extra;
    }

    // A task's result, read without the generic Task<T> code.
    [MethodImpl(MethodImplOptions.NoInlining)]
    static object ResultOf(Task task)
    {
        return task.GetType().GetProperty("Result").GetValue(task);
    }

    static int delegateSum;
    static Action<int> onStep;

    [MethodImpl(MethodImplOptions.NoInlining)]
    static void AddStep(int step)
    {
        delegateSum += step;
    }

    // Generic delegate Invoke under full generic sharing passes value-type
    // arguments by stack address; calling with constants on different branches
    // exercises both pointer-unwrapping and dead-stack-write preservation.
    [MethodImpl(MethodImplOptions.NoInlining)]
    static void NotifyStep(bool second, int extra)
    {
        Action<int> cb = onStep;
        if (second)
        {
            if (cb != null)
            {
                cb.Invoke(2);
            }
            return;
        }
        if (cb != null)
        {
            cb.Invoke(1);
        }
        if (cb != null)
        {
            cb.Invoke(extra);
        }
    }

    public static void Main()
    {
        var loader = new Loader();
        loader.LoadAsync(4).GetAwaiter().GetResult();
        loader.LoadAsync(5).GetAwaiter().GetResult();
        Console.WriteLine("load:" + loader.Total);
        Task<Rank> rank = loader.RankAsync("rank");
        rank.Wait();
        Rank r = (Rank)ResultOf(rank);
        Console.WriteLine("rank:" + (r == null ? "null" : r.Value + r.Source));
        Task<Note> note = loader.NoteAsync("note");
        note.Wait();
        Note n = (Note)ResultOf(note);
        Console.WriteLine("note:" + (n == null ? "null" : n.Text));
        first.Value = 3;
        second.Value = 9;
        second.Scale = 1.5f;
        Console.WriteLine("bags:" + Bags(3, 9));
        Console.WriteLine("pairs:" + Pairs(6));
        Console.WriteLine("held:" + Held(5));
        Console.WriteLine("wrapped:" + Wrapped(5));
        onStep = AddStep;
        NotifyStep(false, 4);
        NotifyStep(true, 9);
        Console.WriteLine("step:" + delegateSum);
    }
}
