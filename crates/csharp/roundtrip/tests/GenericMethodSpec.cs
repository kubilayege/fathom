// Round-trip test for calling a generic method on a generic type whose type
// argument is the caller's own method type parameter (Var(0) -> MVar(0),
// while the callee's MVar(0) -> concrete Writer): simultaneous substitution
// avoids capturing MVar(0) into Writer.
using System;

public struct Writer
{
    public int Tag;
}

public class Serializer<T>
{
    public string Write<TWriter>(TWriter writer, T item)
    {
        return writer.ToString() + ":" + item.ToString();
    }
}

public static class Program
{
    static string Emit<T>(Serializer<T> serializer, T item)
    {
        return serializer.Write<Writer>(new Writer { Tag = 9 }, item);
    }

    public static int Main()
    {
        Console.WriteLine(Emit(new Serializer<string>(), "hello"));
        Console.WriteLine(Emit(new Serializer<int>(), 42));
        return 0;
    }
}
