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

public struct SmallPair
{
    public int A;
    public int B;
}

public class Bag : Collection<int>
{
    // `Items` is a protected property over a private field of the base
    // library.
    [MethodImpl(MethodImplOptions.NoInlining)]
    public int Inner()
    {
        return Items.Count * 10;
    }

    // A nested helper / closure inside a derived class accessing a protected
    // base-library property on the enclosing class instance.
    [MethodImpl(MethodImplOptions.NoInlining)]
    public int InnerFromNested()
    {
        return new NestedReader(this).Read();
    }

    private sealed class NestedReader
    {
        private readonly Bag owner;

        public NestedReader(Bag owner)
        {
            this.owner = owner;
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        public int Read()
        {
            return owner.Items.Count * 100;
        }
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

    [MethodImpl(MethodImplOptions.NoInlining)]
    static int PairListCount(List<SmallPair> list)
    {
        return list.Count;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static string UpdateNode(LinkedListNode<string> node, string next)
    {
        node.Value = next;
        return node.Value;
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
        Console.WriteLine(bag.InnerFromNested());
        List<SmallPair> pairs = new List<SmallPair>(new SmallPair[]
        {
            new SmallPair { A = 1, B = 2 },
            new SmallPair { A = 3, B = 4 },
            new SmallPair { A = 5, B = 6 },
        });
        Console.WriteLine(PairListCount(pairs));
        LinkedListNode<string> node = new LinkedListNode<string>("init");
        Console.WriteLine(UpdateNode(node, "updated"));
    }
}
