// Round-trip test: inside generic class `Holder<T>`, a static call to the
// non-generic sibling class `Holder.All(...)` must keep the `Holder.`
// qualifier instead of shortening it to bare `All(...)`.
using System;

public class Holder
{
    public static int All(int x) => x + 100;
}

public class Holder<T>
{
    public static int All(string s) => s.Length;

    public int Run(int x, string s)
    {
        return Holder.All(x) + All(s);
    }
}

public static class Program
{
    public static int Main()
    {
        Console.WriteLine(new Holder<int>().Run(7, "abc"));
        return 0;
    }
}
