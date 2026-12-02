// IL2CPP round-trip test: delegates of static and instance methods,
// invoked directly and combined.
using System;
using System.Runtime.CompilerServices;

public interface IPing
{
    string Ping(string msg);
}

public abstract class WorkerBase : IPing
{
    protected readonly string tag;

    protected WorkerBase(string tag)
    {
        this.tag = tag;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public virtual int Compute(int x)
    {
        return x + 1;
    }

    protected abstract void OnStep();

    [MethodImpl(MethodImplOptions.NoInlining)]
    public virtual string Ping(string msg)
    {
        return tag + ":" + msg;
    }
}

public class FastWorker : WorkerBase
{
    public int Steps;

    public FastWorker(string tag) : base(tag) { }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public override int Compute(int x)
    {
        return x * 3;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    protected override void OnStep()
    {
        Steps++;
        Console.WriteLine("step:" + tag + ":" + Steps);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public Action MakeStepDelegate()
    {
        // Delegate to a protected abstract/virtual base method on `this`.
        return OnStep;
    }
}

public abstract class GenericHandler<T>
{
    public abstract string Handle(T value);
}

public class StringHandler : GenericHandler<string>
{
    [MethodImpl(MethodImplOptions.NoInlining)]
    public override string Handle(string value)
    {
        return "[" + value + "]";
    }
}

public class Greeter
{
    private readonly string name;

    public Greeter(string name)
    {
        this.name = name;
    }

    public string Greet(string who)
    {
        return name + " greets " + who;
    }

    public void Shout()
    {
        Console.WriteLine(name.ToUpper());
    }
}

public static class Program
{
    static int calls;

    static int Twice(int x)
    {
        return x * 2;
    }

    static void Count()
    {
        calls++;
    }

    static int Apply(Func<int, int> f, int x)
    {
        return f(x);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static Func<int, int> BindCompute(WorkerBase w)
    {
        return w.Compute;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static Func<string, string> BindPing(IPing p)
    {
        return p.Ping;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static Func<string, string> BindGeneric(GenericHandler<string> h)
    {
        return h.Handle;
    }

    public static int Main()
    {
        Func<int, int> twice = Twice;
        Console.WriteLine(Apply(twice, 21));
        var greeter = new Greeter("Ann");
        Func<string, string> greet = greeter.Greet;
        Console.WriteLine(greet("Bob"));
        Action action = Count;
        action += Count;
        action += greeter.Shout;
        action();
        Console.WriteLine(calls);

        var worker = new FastWorker("fw");
        var compute = BindCompute(worker);
        Console.WriteLine(compute(7));
        var step = worker.MakeStepDelegate();
        step();
        step();
        var ping = BindPing(worker);
        Console.WriteLine(ping("ok"));
        var handler = BindGeneric(new StringHandler());
        Console.WriteLine(handler("abc"));
        return 0;
    }
}
