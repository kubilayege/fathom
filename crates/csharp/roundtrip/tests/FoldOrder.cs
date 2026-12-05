// Round-trip test for values moved into the statement that uses them: a
// value the IL computes before the statement's other operands must still
// run first when it is written inside that statement (array and index
// reads, member chains before it, arguments before it), and an array
// filled in a try must stay partly filled when an element throws.
using System;

public class Target
{
    public int Value;
    public int Calls;
    public string Name = "t";
    public void Use(int v) { Calls += v; Console.WriteLine("Use " + Name + " " + v); }
}

public class Holder
{
    public Target target = new Target { Name = "first" };
    public int prop = 1;
    public int Prop { get { Console.WriteLine("Prop " + prop); return prop; } }

    public int Mutate()
    {
        target = new Target { Name = "second" };
        prop = 2;
        return 7;
    }

    static int Id(int x) { Console.WriteLine("Id " + x); return x; }
    static void Two(int a, int b) { Console.WriteLine("Two " + a + " " + b); }

    public void StoreThroughChain()
    {
        Target before = target;
        int t = Mutate();
        target.Value = t;
        Console.WriteLine("chain " + before.Value + " " + target.Value);
    }

    public void CallThroughChain()
    {
        int t = Mutate();
        target.Use(t);
    }

    public void ArgumentBefore()
    {
        int t = Mutate();
        Two(Prop, Id(t));
    }
}

public static class Program
{
    static int Next(ref int i) { i += 2; return i * 10; }

    static void ElementStore()
    {
        int[] a = new int[4];
        int i = 0;
        int t = Next(ref i);
        a[i] = t;
        Console.WriteLine("element " + string.Join(",", a));
    }

    static void Resize(ref int[] a) { a = new int[3]; }

    static int Grow(ref int[] a) { Resize(ref a); return 5; }

    static void ArrayReplaced()
    {
        int[] a = new int[2];
        int[] old = a;
        int t = Grow(ref a);
        a[1] = t;
        Console.WriteLine("replaced " + string.Join(",", old) + " / " + string.Join(",", a));
    }

    static void PartlyFilled(Target target)
    {
        string[] a = null;
        try
        {
            try
            {
                a = new string[2];
                a[0] = "ok";
                a[1] = target.Name;
            }
            finally
            {
                Console.WriteLine("finally " + (a == null ? "null" : a[0]));
            }
        }
        catch (NullReferenceException)
        {
            Console.WriteLine("caught");
        }
    }

    public static int Main()
    {
        ElementStore();
        ArrayReplaced();
        new Holder().StoreThroughChain();
        new Holder().CallThroughChain();
        new Holder().ArgumentBefore();
        PartlyFilled(null);
        PartlyFilled(new Target());
        return 0;
    }
}
