// IL2CPP round-trip test: base library accessors IL2CPP inlines. Their
// code reads fields this assembly cannot name (a property's private
// backing field, a static one behind a class initialiser), which the
// lifter reads back through the accessor whose code does just that.
using System;
using System.Collections.Generic;
using System.Collections.ObjectModel;
using System.Runtime.CompilerServices;
using System.Threading;
using System.Threading.Tasks;

public class Bag : Collection<int>
{
    // `Items` is a protected property over a private field of the base
    // library.
    [MethodImpl(MethodImplOptions.NoInlining)]
    public int Inner()
    {
        return Items.Count * 10;
    }
}

public static class Program
{
    [MethodImpl(MethodImplOptions.NoInlining)]
    static Task Done()
    {
        return Task.CompletedTask;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static bool SameDone()
    {
        return Task.CompletedTask == Done();
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static long Ticks(TimeSpan span)
    {
        return span.Ticks + TimeSpan.Zero.Ticks;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static bool Cancellable(CancellationToken token)
    {
        CancellationToken copy = token;
        return copy.CanBeCanceled;
    }

    public static void Main()
    {
        Console.WriteLine(Done().IsCompleted);
        Console.WriteLine(SameDone());
        Console.WriteLine(Ticks(TimeSpan.FromTicks(77)));
        Console.WriteLine(Cancellable(CancellationToken.None));
        Bag bag = new Bag();
        bag.Add(1);
        bag.Add(2);
        Console.WriteLine(bag.Inner());
    }
}
