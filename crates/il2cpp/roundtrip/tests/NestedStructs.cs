// IL2CPP round-trip test: nested struct receivers and returns (where the
// inner struct starts at a non-zero offset inside the outer struct, as in
// async state machines), interface dispatch on a reference field inside a
// stack-allocated struct (such as an enumerator's Current), and call
// arguments left clobbered in a register when the callee does not read them.
using System;
using System.Collections.Generic;
using System.Runtime.CompilerServices;

public interface IJob
{
    int Run();
}

public class ConstantJob : IJob
{
    readonly int value;

    public ConstantJob(int value)
    {
        this.value = value;
    }

    public int Run()
    {
        return value;
    }
}

public struct InnerCounter
{
    public int Sum;
    public int Steps;

    [MethodImpl(MethodImplOptions.NoInlining)]
    public void Add(int delta)
    {
        Sum += delta;
        Steps++;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public int Score()
    {
        return Sum * 10 + Steps;
    }
}

public struct BigBlock
{
    public long A;
    public long B;
    public long C;
    public long D;
}

public struct OuterMachine
{
    public int State;
    public InnerCounter Builder;
    public BigBlock Payload;

    [MethodImpl(MethodImplOptions.NoInlining)]
    public void Step(int delta)
    {
        State++;
        Builder.Add(delta);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public int Summary()
    {
        return State * 1000 + Builder.Score();
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public void LoadPayload(long seed)
    {
        Payload = Program.MakeBlock(seed);
    }
}

public class PathHelper
{
    [MethodImpl(MethodImplOptions.NoInlining)]
    string Root()
    {
        return "root";
    }

    // Calls an instance method that ignores `this` right after metadata
    // initialisation for string literals, letting Clang leave `this`
    // clobbered on the init path.
    [MethodImpl(MethodImplOptions.NoInlining)]
    public string BuildPath(string name)
    {
        string r = Root();
        string file = string.Concat(name, ".dat");
        return string.Concat(r, "/", file);
    }
}

public static class Program
{
    [MethodImpl(MethodImplOptions.NoInlining)]
    public static BigBlock MakeBlock(long seed)
    {
        return new BigBlock
        {
            A = seed,
            B = seed + 1,
            C = seed + 2,
            D = seed + 3,
        };
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static void BumpByRef(ref InnerCounter c, int delta)
    {
        c.Add(delta);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static int RunAll(List<IJob> jobs)
    {
        int total = 0;
        var e = jobs.GetEnumerator();
        while (e.MoveNext())
        {
            total += e.Current.Run();
        }
        e.Dispose();
        return total;
    }

    public static void Main()
    {
        OuterMachine m = default;
        m.Step(4);
        m.Step(6);
        BumpByRef(ref m.Builder, 5);
        Console.WriteLine(m.Summary());

        m.LoadPayload(10);
        Console.WriteLine(m.Payload.A + " " + m.Payload.D);

        var jobs = new List<IJob>(new IJob[]
        {
            new ConstantJob(3),
            new ConstantJob(7),
            new ConstantJob(11),
        });
        Console.WriteLine(RunAll(jobs));

        var helper = new PathHelper();
        Console.WriteLine(helper.BuildPath("save"));
    }
}
