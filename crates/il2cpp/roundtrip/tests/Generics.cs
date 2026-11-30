// IL2CPP round-trip test: generic methods whose reference-type instances
// share one body, which reads its type arguments from the MethodInfo the
// caller passes.
using System;

public class Animal
{
    public string Name;

    public Animal(string name)
    {
        Name = name;
    }
}

public class Cat : Animal
{
    public Cat(string name) : base(name) { }
}

public static class Program
{
    static T Pick<T>(object[] items, int index) where T : class
    {
        return (T)items[index];
    }

    static T FirstOf<T>(object[] items) where T : class
    {
        for (int i = 0; i < items.Length; i++)
        {
            var found = items[i] as T;
            if (found != null)
                return found;
        }
        return null;
    }

    public static int Main()
    {
        object[] things = { new Animal("Rex"), "text", new Cat("Tom") };
        Console.WriteLine(Pick<Cat>(things, 2).Name);
        Console.WriteLine(Pick<string>(things, 1).Length);
        Console.WriteLine(FirstOf<Cat>(things).Name);
        Console.WriteLine(FirstOf<string>(things));
        return 0;
    }
}
