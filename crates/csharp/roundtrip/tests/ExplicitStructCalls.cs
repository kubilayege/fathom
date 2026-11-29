// Round-trip test for interface methods a struct implements explicitly,
// called on the struct in place (no boxing): struct enumerators with an
// explicit Dispose, as System.Reflection.Metadata has, and a mutating
// explicit method whose effect must stay on the original variable.
using System;
using System.Collections;
using System.Collections.Generic;

public interface ICounter
{
    int Next();
}

public struct Counter : ICounter
{
    public int Value;
    int ICounter.Next() => ++Value;
}

public struct Range : IEnumerable<int>
{
    private readonly int count;
    public Range(int count) { this.count = count; }
    public Enumerator GetEnumerator() => new Enumerator(count);
    IEnumerator<int> IEnumerable<int>.GetEnumerator() => GetEnumerator();
    IEnumerator IEnumerable.GetEnumerator() => GetEnumerator();

    public struct Enumerator : IEnumerator<int>
    {
        private readonly int count;
        private int current;
        public static int Disposed;
        public Enumerator(int count) { this.count = count; current = -1; }
        public int Current => current;
        object IEnumerator.Current => current;
        public bool MoveNext() => ++current < count;
        void IEnumerator.Reset() => current = -1;
        void IDisposable.Dispose() => Disposed++;
    }
}

public static class Program
{
    static int Bump<T>(ref T counter) where T : ICounter => counter.Next();

    static int FirstOver(Range range, int limit)
    {
        foreach (var item in range)
        {
            if (item > limit)
                return item;
        }
        return -1;
    }

    public static int Main()
    {
        int sum = 0;
        foreach (var item in new Range(5))
            sum += item;
        Console.WriteLine(sum + " " + Range.Enumerator.Disposed);
        Console.WriteLine(FirstOver(new Range(10), 6) + " " + Range.Enumerator.Disposed);
        var counter = new Counter();
        Bump(ref counter);
        Bump(ref counter);
        Console.WriteLine(counter.Value);
        return 0;
    }
}
