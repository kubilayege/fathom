// IL2CPP round-trip test: async Task / Task<T> kickoffs (outer-first
// AsyncTaskMethodBuilder coalescing), zero-await async with inner try/catch,
// covariant static getters (StringComparer.Ordinal / OrdinalIgnoreCase),
// System.String.CreateString -> new string(...), primitive-arg delegate
// prototypes, and struct constructors wrapping read-only structs.
using System;
using System.Collections.Generic;
using System.Runtime.CompilerServices;
using System.Threading.Tasks;

public readonly struct StampedSlot
{
    public readonly int Id;
    public readonly TimeSpan Offset;
    public readonly DateTime Created;

    [MethodImpl(MethodImplOptions.NoInlining)]
    public StampedSlot(int id, TimeSpan offset, DateTime created)
    {
        Id = id;
        Offset = offset;
        Created = created;
    }
}

public class AsyncWorker
{
    private int total;

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static async Task<int> ComputeAsync(int a, int b)
    {
        int x = await Task.FromResult(a * 3);
        await Task.Delay(1);
        return x + b;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public async Task AccumulateAsync(int a, int b)
    {
        int v = await ComputeAsync(a, b);
        total += v;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public async Task ZeroAwaitTryAsync(bool fail)
    {
        try
        {
            if (fail)
            {
                throw new InvalidOperationException("boom");
            }
            total += 100;
        }
        catch (InvalidOperationException)
        {
            total += 7;
        }
    }

    public int Total => total;
}

public static class Program
{
    [MethodImpl(MethodImplOptions.NoInlining)]
    static int Combine3(int a, int b, int c)
    {
        return a * 100 + b * 10 + c;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static int Invoke3(Func<int, int, int, int> fn, int a, int b, int c)
    {
        if (fn == null)
        {
            return -1;
        }
        return fn(a, b, c);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static string BuildStrings(char ch, int n, char[] buf)
    {
        string rep = new string(ch, n);
        string full = new string(buf);
        string slice = new string(buf, 1, 2);
        return rep + "|" + full + "|" + slice;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static int CompareKeys(string a, string b)
    {
        StringComparer ord = StringComparer.Ordinal;
        StringComparer ic = StringComparer.OrdinalIgnoreCase;
        var map = new Dictionary<string, int>(ic);
        map[a] = 11;
        map[b] = 22;
        return (ord.Equals(a, b) ? 1 : 0) + map[a] * 10 + map.Count;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static StampedSlot[] MakeSlots(long ticks)
    {
        var arr = new StampedSlot[2];
        arr[0] = new StampedSlot(1, TimeSpan.FromSeconds(5), new DateTime(ticks));
        arr[1] = new StampedSlot(2, TimeSpan.FromSeconds(9), new DateTime(ticks + 1000));
        return arr;
    }

    public static void Main()
    {
        var worker = new AsyncWorker();
        worker.AccumulateAsync(4, 5).GetAwaiter().GetResult();
        worker.ZeroAwaitTryAsync(false).GetAwaiter().GetResult();
        worker.ZeroAwaitTryAsync(true).GetAwaiter().GetResult();
        Console.WriteLine("async:" + worker.Total);

        Console.WriteLine("del:" + Invoke3(Combine3, 2, 3, 4));
        var buf = new char[4];
        buf[0] = 'a';
        buf[1] = 'b';
        buf[2] = 'c';
        buf[3] = 'd';
        Console.WriteLine("str:" + BuildStrings('*', 4, buf));
        Console.WriteLine("cmp:" + CompareKeys("Foo", "foo") + ":" + CompareKeys("Bar", "Baz"));

        var slots = MakeSlots(123456);
        Console.WriteLine("slot0:" + slots[0].Id + ":" + slots[0].Offset.Ticks + ":" + slots[0].Created.Ticks);
        Console.WriteLine("slot1:" + slots[1].Id + ":" + slots[1].Offset.Ticks + ":" + slots[1].Created.Ticks);
    }
}
