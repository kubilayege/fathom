// Round-trip test for constructor shapes: field initializers that run before
// the base constructor, initializer arguments with control flow (`??`, `?:`,
// throw expressions, switch expressions), constructor chaining and out/ref
// arguments in initializers.
using System;

public class Base
{
    public readonly string Text;
    public Base(string text)
    {
        Text = text;
        Console.WriteLine("Base(" + text + ") sees " + Describe());
    }
    public Base(string text, int extra) : this(text + "/" + extra) { }
    protected virtual string Describe() => "base";
}

public class Derived : Base
{
    private int number = 42;
    private string label = "label-" + DateTime.MinValue.Year;
    private static int created;

    public Derived(string text) : base(text ?? "null text")
    {
        created++;
        Console.WriteLine("Derived body " + number + " " + label);
    }

    public Derived(int value, bool flag) : base(flag ? "yes " + value : "no", value > 10 ? value * 2 : -value)
    {
        number = value;
    }

    public Derived(object maybe) : base(maybe?.ToString() ?? throw new ArgumentNullException(nameof(maybe)))
    {
    }

    public Derived(int kind) : base(kind switch { 0 => "zero", 1 => "one", _ => "many " + kind })
    {
    }

    public Derived() : this(Parse("17", out int parsed) ? parsed : -1, true)
    {
        Console.WriteLine("chained default");
    }

    static bool Parse(string s, out int value) => int.TryParse(s, out value);

    protected override string Describe() => "derived number=" + number + " label=" + label;

    public static int Created => created;
}

public class Initialized : Base
{
    static int counter;
    static readonly Func<int, int> twice = x => x * 2;
    private readonly int id = counter++;
    private readonly int next = ++counter;
    private readonly int[] table = { 1, 1, 2, 3, 5, 8 };
    private readonly System.Collections.Generic.List<string> names = new System.Collections.Generic.List<string> { "a", "b" };
    private readonly System.Collections.Generic.Dictionary<string, int> map = new System.Collections.Generic.Dictionary<string, int> { { "x", 1 }, { "y", 2 } };
    private readonly System.Collections.Generic.Dictionary<string, int> indexed = new System.Collections.Generic.Dictionary<string, int> { ["z"] = 3 };
    private readonly Holder holder = new Holder { Value = 7, Inner = new Holder { Value = 8 } };
    private readonly Func<int, int> square = x => x * x;
    private readonly Func<int> fromParameter;

    public Initialized(int seed) : base("init " + twice(seed))
    {
        fromParameter = () => seed + id;
    }

    protected override string Describe() => "initialized id=" + id + " next=" + next + " table=" + (table == null ? "null" : table.Length.ToString());

    public override string ToString() =>
        id + " " + next + " " + string.Join(",", table) + " " + string.Join(",", names) + " " + map["x"] + map["y"] + indexed["z"]
        + " " + holder.Value + holder.Inner.Value + " " + square(5) + " " + fromParameter();

    public class Holder { public int Value; public Holder Inner; }
}

public struct Point
{
    public int X, Y;
    public Point(int x) : this(x, x * 2) { }
    public Point(int x, int y) { X = x; Y = y; }
    public Point(string s) : this() { X = s.Length; }
    public override string ToString() => X + "," + Y;
}

public static class Program
{
    public static int Main()
    {
        Console.WriteLine(new Derived("hello").Text);
        Console.WriteLine(new Derived((string)null).Text);
        Console.WriteLine(new Derived(5, true).Text);
        Console.WriteLine(new Derived(50, false).Text);
        Console.WriteLine(new Derived((object)3.5).Text);
        try { new Derived((object)null); } catch (ArgumentNullException e) { Console.WriteLine("threw " + e.ParamName); }
        Console.WriteLine(new Derived(0).Text + " " + new Derived(1).Text + " " + new Derived(7).Text);
        Console.WriteLine(new Derived().Text);
        Console.WriteLine("created " + Derived.Created);
        Console.WriteLine(new Initialized(4));
        Console.WriteLine(new Initialized(5));
        Console.WriteLine(new Point(3) + " " + new Point("abcd") + " " + new Point(1, 2));
        return 0;
    }
}
