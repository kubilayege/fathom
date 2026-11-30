// IL2CPP round-trip test: delegates of static and instance methods,
// invoked directly and combined.
using System;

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
        return 0;
    }
}
