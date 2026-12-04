// IL2CPP round-trip test: `typeof(X)`. IL2CPP passes the type's
// Il2CppType* (a metadata usage) as the RuntimeTypeHandle argument of
// Type.GetTypeFromHandle; the lifter writes `ldtoken X` for it.
using System;
using System.Collections.Generic;
using System.Runtime.CompilerServices;

public class Weapon { }
public class Sword : Weapon { }
public struct Coin { public int Value; }
public enum Suit { Hearts, Spades }

public static class Registry
{
    static readonly Dictionary<Type, string> names = new Dictionary<Type, string>();

    [MethodImpl(MethodImplOptions.NoInlining)]
    public static void Register()
    {
        names[typeof(Weapon)] = "weapon";
        names[typeof(Sword)] = "sword";
        names[typeof(Coin)] = "coin";
        names[typeof(Suit)] = "suit";
        names[typeof(List<int>)] = "ints";
        names[typeof(int[])] = "int array";
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public static string NameOf(object o) => names.TryGetValue(o.GetType(), out var n) ? n : "?";

    [MethodImpl(MethodImplOptions.NoInlining)]
    public static bool IsWeapon(Type t) => typeof(Weapon).IsAssignableFrom(t);
}

public static class Program
{
    public static void Main()
    {
        Registry.Register();
        object[] things = { new Weapon(), new Sword(), new Coin(), Suit.Spades, new List<int>(), new int[2], "text" };
        foreach (var o in things)
            Console.WriteLine($"{Registry.NameOf(o)} {Registry.IsWeapon(o.GetType())}");
    }
}
