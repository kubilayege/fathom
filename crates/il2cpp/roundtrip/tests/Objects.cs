// IL2CPP round-trip test: type tests and casts, and out parameters
// passed on.
using System;

public class Animal
{
    public string Name;

    public Animal(string name)
    {
        Name = name;
    }

    public virtual string Sound()
    {
        return "...";
    }
}

public class Dog : Animal
{
    public Dog(string name) : base(name) { }

    public override string Sound()
    {
        return "woof";
    }

    public string Fetch()
    {
        return Name + " fetches";
    }
}

public class Cat : Animal
{
    public Cat(string name) : base(name) { }

    public override string Sound()
    {
        return "meow";
    }
}

public static class Program
{
    static string Describe(object o)
    {
        if (o is Dog dog)
            return dog.Fetch();
        var animal = o as Animal;
        if (animal != null)
            return animal.Name + " says " + animal.Sound();
        return "not an animal";
    }

    static Dog AsDog(Animal a)
    {
        return (Dog)a;
    }

    static bool TryName(object[] items, int index, out string name)
    {
        var animal = items[index] as Animal;
        if (animal == null)
        {
            name = null;
            return false;
        }
        name = animal.Name;
        return true;
    }

    static bool TryFirstName(object[] items, out string name)
    {
        return TryName(items, 0, out name);
    }

    public static int Main()
    {
        object[] things = { new Dog("Rex"), new Cat("Tom"), "text", new Dog("Ace") };
        for (int i = 0; i < things.Length; i++)
            Console.WriteLine(Describe(things[i]));
        Console.WriteLine(AsDog((Animal)things[3]).Fetch());
        Console.WriteLine(((Cat)things[1]).Sound());
        Console.WriteLine(((string)things[2]).Length);
        string name;
        Console.WriteLine(TryFirstName(things, out name) + " " + name);
        Console.WriteLine(TryName(things, 2, out name) + " " + (name == null));
        return 0;
    }
}
