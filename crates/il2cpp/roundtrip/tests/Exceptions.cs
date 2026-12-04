// IL2CPP round-trip test: try/catch, typed catches, rethrow, try/finally,
// using disposal, and foreach enumerator disposal on both normal and
// exception paths.
using System;
using System.Collections;
using System.Collections.Generic;
using System.Runtime.CompilerServices;

public sealed class TrackedResource : IDisposable
{
    public readonly string Name;
    public int DisposeCount;

    [MethodImpl(MethodImplOptions.NoInlining)]
    public TrackedResource(string name)
    {
        Name = name;
        Console.WriteLine("open:" + name);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public int Use(int mode)
    {
        Console.WriteLine("use:" + Name + ":" + mode);
        if (mode < 0)
        {
            throw new InvalidOperationException("bad-" + Name);
        }
        return mode * 10;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public void Dispose()
    {
        DisposeCount++;
        Console.WriteLine("dispose:" + Name + ":" + DisposeCount);
    }
}

public sealed class TrackedRange : IEnumerable<int>
{
    private readonly string name;
    private readonly int count;

    public TrackedRange(string name, int count)
    {
        this.name = name;
        this.count = count;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public IEnumerator<int> GetEnumerator()
    {
        return new Enumerator(name, count);
    }

    IEnumerator IEnumerable.GetEnumerator()
    {
        return GetEnumerator();
    }

    private sealed class Enumerator : IEnumerator<int>
    {
        private readonly string name;
        private readonly int count;
        private int index = -1;

        public Enumerator(string name, int count)
        {
            this.name = name;
            this.count = count;
            Console.WriteLine("enum-open:" + name);
        }

        public int Current => index;
        object IEnumerator.Current => index;

        [MethodImpl(MethodImplOptions.NoInlining)]
        public bool MoveNext()
        {
            index++;
            return index < count;
        }

        public void Reset()
        {
            index = -1;
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        public void Dispose()
        {
            Console.WriteLine("enum-dispose:" + name + ":" + index);
        }
    }
}

public static class InitHolder
{
    public static string[] Labels = { "x", "y", "z" };
    public static int Calls;

    [MethodImpl(MethodImplOptions.NoInlining)]
    public static string Format(string s, int n)
    {
        Calls++;
        return s + ":" + n;
    }
}

public static class Program
{
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static int MaybeThrow(int kind)
    {
        if (kind == 1)
        {
            throw new InvalidOperationException("inv-op");
        }
        if (kind == 2)
        {
            throw new ArgumentException("bad-arg");
        }
        if (kind == 3)
        {
            throw new FormatException("bad-fmt");
        }
        return kind + 100;
    }

    // 1. Swallowing catch returning a fallback value.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static int SwallowFallback(int kind)
    {
        try
        {
            return MaybeThrow(kind);
        }
        catch
        {
            return -1;
        }
    }

    // 2. Typed multi-catch with non-matching exception propagating out.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static string TypedCatch(int kind)
    {
        try
        {
            int v = MaybeThrow(kind);
            return "ok:" + v;
        }
        catch (InvalidOperationException ex)
        {
            return "inv:" + ex.Message;
        }
        catch (ArgumentException ex)
        {
            return "arg:" + ex.Message;
        }
    }

    // 3. Bare rethrow preserving exception type and message.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static int LogAndRethrow(int kind)
    {
        try
        {
            return MaybeThrow(kind);
        }
        catch (Exception ex)
        {
            Console.WriteLine("saw:" + ex.Message);
            throw;
        }
    }

    // 4. try/finally updating observable state on both normal and throwing paths.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static int TryFinallyValue(int kind, ref int log)
    {
        try
        {
            log += 1;
            int v = MaybeThrow(kind);
            log += 2;
            return v;
        }
        finally
        {
            log += 10;
            Console.WriteLine("finally:" + log);
        }
    }

    // 5. using statement on normal exit, early return, and exception exit.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static int UsingResource(string name, int mode)
    {
        using (var r = new TrackedResource(name))
        {
            if (mode == 0)
            {
                return 7;
            }
            return r.Use(mode);
        }
    }

    // 6. foreach over IDisposable enumerator with normal exit, early break, and throw.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static int SumRange(string name, int count, int breakAt, int throwAt)
    {
        int sum = 0;
        foreach (int x in new TrackedRange(name, count))
        {
            if (x == breakAt)
            {
                break;
            }
            if (x == throwAt)
            {
                throw new InvalidOperationException("boom@" + x);
            }
            sum += x;
        }
        return sum;
    }

    // 7. Outer catch wrapper to test propagated exceptions cleanly.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static void RunProtected(string tag, Action action)
    {
        try
        {
            action();
            Console.WriteLine(tag + ":done");
        }
        catch (FormatException ex)
        {
            Console.WriteLine(tag + ":fmt:" + ex.Message);
        }
        catch (InvalidOperationException ex)
        {
            Console.WriteLine(tag + ":inv:" + ex.Message);
        }
        catch (Exception ex)
        {
            Console.WriteLine(tag + ":other:" + ex.Message);
        }
    }

    // 8. Multi-branch try/catch where distinct calls share the same exit block
    //    (causing Ghidra to tail-merge synthetic EH branches via Multiequal).
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static int MultiBranchCatch(int branch, int kind)
    {
        try
        {
            if (branch == 0)
            {
                return MaybeThrow(kind) + 1;
            }
            if (branch == 1)
            {
                return MaybeThrow(kind) + 2;
            }
            return MaybeThrow(kind) + 3;
        }
        catch (Exception ex)
        {
            Console.WriteLine("multi:" + ex.Message);
            return -branch - 10;
        }
    }

    // 9. foreach over an interface-typed IEnumerable with calls inside the loop
    //    body, spilling the enumerator local across the finally landing pad.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static int SumInterfaceEnumerable(IEnumerable<int> seq, int scale)
    {
        int total = 0;
        foreach (int x in seq)
        {
            int v = MaybeThrow(x == 2 && scale < 0 ? 1 : x + 10);
            total += v * scale;
        }
        return total;
    }

    // 10. Static class/metadata init inside a try block (where synthetic EH
    //     branches split the init slow path across multiple blocks) and a
    //     post-class_init static field reload.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static string InitInsideTry(int idx, int kind)
    {
        try
        {
            int v = MaybeThrow(kind);
            if (idx >= 0 && idx < InitHolder.Labels.Length)
            {
                return InitHolder.Format(InitHolder.Labels[idx], v);
            }
            return "oob:" + v;
        }
        catch (Exception ex)
        {
            return "err:" + ex.Message;
        }
    }

    // 11. Nested try/catch (inner typed catch inside outer catch-all, with
    //     handled inner exceptions, unmatched inner exceptions rethrown to
    //     the outer catch, and throwing calls inside the inner catch).
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static string NestedTryCatch(int innerKind, int catchKind)
    {
        try
        {
            try
            {
                int v = MaybeThrow(innerKind);
                return "inner-ok:" + v;
            }
            catch (InvalidOperationException ex)
            {
                Console.WriteLine("inner-caught:" + ex.Message);
                int r = MaybeThrow(catchKind);
                return "inner-recovered:" + r;
            }
        }
        catch (Exception ex)
        {
            return "outer-caught:" + ex.GetType().Name + ":" + ex.Message;
        }
    }

    // 12. 3-level nested using (stacked try/finally with return value):
    //     exercises nested finally continuation chasing so leave exits all
    //     enclosing finally handlers cleanly.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static int StackedUsings(int mode)
    {
        using (var r1 = new TrackedResource("u1"))
        {
            using (var r2 = new TrackedResource("u2"))
            {
                using (var r3 = new TrackedResource("u3"))
                {
                    return r1.Use(mode) + r2.Use(mode + 1) + r3.Use(mode + 2);
                }
            }
        }
    }

    // 13. Sequential struct-enumerator foreach loops whose duplicated
    //     finally cleanup handlers share a single Raise tail (`DupFin`
    //     synth_rethrows).
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static int TwoRangeForeaches(int countA, int countB, int throwOn)
    {
        int sum = 0;
        foreach (int x in new TrackedRange("t1", countA))
        {
            if (x == throwOn)
            {
                throw new InvalidOperationException("a:" + x);
            }
            sum += x;
        }
        foreach (int y in new TrackedRange("t2", countB))
        {
            if (y == throwOn)
            {
                throw new InvalidOperationException("b:" + y);
            }
            sum += y * 10;
        }
        return sum;
    }

    // 14. Empty inner catch inside outer try/catch (where the only call inside
    //     the inner catch is `__cxa_end_catch`, testing `nested_edges` before
    //     `step17`).
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static string EmptyInnerCatch(int kind)
    {
        try
        {
            try
            {
                return "ok:" + MaybeThrow(kind);
            }
            catch (InvalidOperationException)
            {
            }
            return "swallowed";
        }
        catch (Exception ex)
        {
            return "outer:" + ex.GetType().Name + ":" + ex.Message;
        }
    }

    public static void Main()
    {
        Console.WriteLine("swallow0=" + SwallowFallback(0));
        Console.WriteLine("swallow1=" + SwallowFallback(1));
        Console.WriteLine("swallow3=" + SwallowFallback(3));

        Console.WriteLine("typed0=" + TypedCatch(0));
        Console.WriteLine("typed1=" + TypedCatch(1));
        Console.WriteLine("typed2=" + TypedCatch(2));
        RunProtected("typed3", () => Console.WriteLine(TypedCatch(3)));

        Console.WriteLine("rethrow0=" + LogAndRethrow(0));
        RunProtected("rethrow1", () => LogAndRethrow(1));
        RunProtected("rethrow3", () => LogAndRethrow(3));

        int log = 0;
        Console.WriteLine("fin0=" + TryFinallyValue(0, ref log) + ",log=" + log);
        int log2 = 0;
        RunProtected("fin1", () => TryFinallyValue(1, ref log2));
        Console.WriteLine("fin1.log=" + log2);

        Console.WriteLine("using0=" + UsingResource("a", 0));
        Console.WriteLine("using2=" + UsingResource("b", 2));
        RunProtected("using-1", () => UsingResource("c", -1));

        Console.WriteLine("foreach-all=" + SumRange("r1", 4, -1, -1));
        Console.WriteLine("foreach-brk=" + SumRange("r2", 5, 3, -1));
        RunProtected("foreach-err", () => SumRange("r3", 5, -1, 2));

        Console.WriteLine("multi0=" + MultiBranchCatch(0, 0));
        Console.WriteLine("multi1=" + MultiBranchCatch(1, 1));
        Console.WriteLine("multi2=" + MultiBranchCatch(2, 0));
        Console.WriteLine("multi2e=" + MultiBranchCatch(2, 2));

        Console.WriteLine("iface-ok=" + SumInterfaceEnumerable(new TrackedRange("i1", 3), 2));
        RunProtected("iface-err", () => SumInterfaceEnumerable(new TrackedRange("i2", 4), -1));

        Console.WriteLine("init0=" + InitInsideTry(1, 0));
        Console.WriteLine("init1=" + InitInsideTry(5, 0));
        Console.WriteLine("init2=" + InitInsideTry(0, 1));
        Console.WriteLine("init-calls=" + InitHolder.Calls);

        Console.WriteLine("nest0=" + NestedTryCatch(0, 0));
        Console.WriteLine("nest1=" + NestedTryCatch(1, 0));
        Console.WriteLine("nest2=" + NestedTryCatch(1, 2));
        Console.WriteLine("nest3=" + NestedTryCatch(2, 0));

        Console.WriteLine("stack0=" + StackedUsings(1));
        RunProtected("stack-1", () => StackedUsings(-1));

        Console.WriteLine("two0=" + TwoRangeForeaches(4, 3, 99));
        RunProtected("two1", () => TwoRangeForeaches(4, 3, 2));
        RunProtected("two2", () => TwoRangeForeaches(2, 4, 3));

        Console.WriteLine("empty0=" + EmptyInnerCatch(0));
        Console.WriteLine("empty1=" + EmptyInnerCatch(1));
        Console.WriteLine("empty2=" + EmptyInnerCatch(2));
    }
}
