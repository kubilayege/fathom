using System;
using System.Collections.Generic;
using System.Runtime.CompilerServices;

public interface IGreeter
{
    string Greet();
}

public class DefaultGreeter : IGreeter
{
    public string Prefix;
    public DefaultGreeter(string p) { Prefix = p; }
    public string Greet() => Prefix + ":default";
}

public class CustomGreeter : IGreeter
{
    public string Name;
    public CustomGreeter(string n) { Name = n; }
    public string Greet() => "custom:" + Name;
}

public class Entity
{
    public string Id;
    public Entity(string id) { Id = id; }
    public virtual string Describe() => "E:" + Id;
    [MethodImpl(MethodImplOptions.NoInlining)]
    public Dog AsDog() => this as Dog;
}

public class Living : Entity
{
    public int Hp;
    public Living(string id, int hp) : base(id) { Hp = hp; }
    public override string Describe() => "L:" + Id + ":" + Hp;
}

public class Dog : Living
{
    public int Barks;
    [MethodImpl(MethodImplOptions.NoInlining)]
    public Dog(string id, int hp, int barks) : base(id, hp) { Barks = barks; }
    public override string Describe() => "D:" + Id + ":" + Hp + ":" + Barks;
}

public class Cat : Living
{
    public int Lives;
    [MethodImpl(MethodImplOptions.NoInlining)]
    public Cat(string id, int hp, int lives) : base(id, hp) { Lives = lives; }
    public override string Describe() => "C:" + Id + ":" + Hp + ":" + Lives;
}

public static class Program
{
    private static IGreeter _greeter;

    [MethodImpl(MethodImplOptions.NoInlining)]
    static void SetGreeter(IGreeter g)
    {
        if (g == null)
        {
            var d = new DefaultGreeter("auto");
            d.Prefix = "fallback";
            g = d;
        }
        _greeter = g;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static string PickAnimal(bool wantDog, Living existing)
    {
        Living chosen;
        if (wantDog)
        {
            var dog = new Dog("rex", 10, 3);
            dog.Barks += 1;
            chosen = dog;
        }
        else
        {
            chosen = existing;
        }
        return chosen.Describe();
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static string PickSibling(bool wantDog)
    {
        Living chosen = wantDog ? (Living)new Dog("fido", 8, 2) : new Cat("mimi", 6, 9);
        return chosen.Describe();
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static string PickUnrelated(bool wantText)
    {
        object chosen = wantText ? (object)"hello" : new Dog("spot", 5, 1);
        return chosen.ToString();
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static Dog CastAsDog(Entity e)
    {
        return e as Dog;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static int CheckAndReadDog(Entity e)
    {
        var d = e as Dog;
        if (d != null)
            return d.Barks;
        return -1;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static bool IsDogValue(Entity e)
    {
        return e is Dog;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static string AcceptDog(Dog d)
    {
        return d != null ? ("dog:" + d.Id + ":" + d.Barks) : "dog:null";
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static string PassAsDog(object o)
    {
        return AcceptDog(o as Dog);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static string PassMergedAsDog(bool useExisting, Dog existing, object o)
    {
        Dog chosen = useExisting ? existing : (o as Dog);
        return AcceptDog(chosen);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static int CountDict(Dictionary<string, object> dict)
    {
        return dict != null ? dict.Count : -1;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static int PassAsDict(object o)
    {
        return CountDict(o as Dictionary<string, object>);
    }

    public static void Main()
    {
        SetGreeter(null);
        Console.WriteLine(_greeter.Greet());
        SetGreeter(new CustomGreeter("bob"));
        Console.WriteLine(_greeter.Greet());

        var cat = new Cat("whiskers", 7, 9);
        Console.WriteLine(PickAnimal(true, cat));
        Console.WriteLine(PickAnimal(false, cat));
        Console.WriteLine(PickSibling(true));
        Console.WriteLine(PickSibling(false));
        Console.WriteLine(PickUnrelated(true));
        Console.WriteLine(PickUnrelated(false) != null);

        Entity e0 = null;
        Entity e1 = new Entity("plain");
        Entity e2 = new Cat("nyan", 3, 9);
        Entity e3 = new Dog("buddy", 12, 5);
        foreach (var e in new[] { e0, e1, e2, e3 })
        {
            var asDog = CastAsDog(e);
            var selfDog = e != null ? e.AsDog() : null;
            Console.WriteLine((asDog != null ? asDog.Id : "null") + ":" + (selfDog != null ? selfDog.Id : "null") + ":" + CheckAndReadDog(e) + ":" + IsDogValue(e));
        }

        Console.WriteLine(PassAsDog(null) + "|" + PassAsDog(e2) + "|" + PassAsDog(e3));
        var extraDog = new Dog("bolt", 9, 4);
        Console.WriteLine(PassMergedAsDog(true, extraDog, e2) + "|" + PassMergedAsDog(false, extraDog, e2) + "|" + PassMergedAsDog(false, extraDog, e3));
        var d = new Dictionary<string, object>();
        d["a"] = 1;
        d["b"] = "two";
        Console.WriteLine(PassAsDict(null) + ":" + PassAsDict("nope") + ":" + PassAsDict(d));
    }
}
