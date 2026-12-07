// Round-trip test for casting an unconstrained type parameter to a concrete
// reference or value type, which C# requires to pass through `object`.
using System;

public class Box
{
    public int Value;
    public Box(int value) { Value = value; }
}

public static class Program
{
    static int Unwrap<T>(T item)
    {
        if (item is Box)
        {
            return ((Box)(object)item).Value;
        }
        if (item is int)
        {
            return (int)(object)item;
        }
        return -1;
    }

    public static int Main()
    {
        Console.WriteLine(Unwrap(new Box(42)));
        Console.WriteLine(Unwrap(7));
        Console.WriteLine(Unwrap("other"));
        return 0;
    }
}
