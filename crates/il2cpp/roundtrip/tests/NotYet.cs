// IL2CPP round-trip test: code from the other tests that does not lift yet,
// each refused with a reason. One that starts to lift moves to its own test.
using System;
using System.Collections;
using System.Collections.Generic;
using System.Runtime.CompilerServices;

public class Animal { public string Name = "animal"; }
public class Dog : Animal { public int Age = 3; [MethodImpl(MethodImplOptions.NoInlining)] public int Bark(int n) { return this == null ? -n : n * 2; } }
public class Cat : Animal { }
public class Item { public int Id; public List<int> Tags = new List<int>(); }

public class Slots
{
    public string Log = "";
    public int Field = 5;
    public List<Item> Items = new List<Item>();
    public Dictionary<int, Item> ById = new Dictionary<int, Item>();
    public static List<string> Shared = new List<string>();

    [MethodImpl(MethodImplOptions.NoInlining)]
    public void Note(string s) { Log += s + ";"; }

    // The iterator object is made in place.
    public IEnumerator Steps(int n, string s) { for (int i = 0; i < n; i++) { yield return s + i + Field; } }
    public static IEnumerable<int> Evens(int n) { for (int i = 0; i < n; i += 2) yield return i; }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public int RunSteps(bool go)
    {
        int c = 0;
        IEnumerator e = go ? Steps(3, "a") : Steps(2, "b");
        while (e.MoveNext()) { Note((string)e.Current); c++; }
        foreach (int i in Evens(7)) c += i;
        return c;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public int AgeOf(Animal a) { if (a is Dog d) return d.Age + d.Bark(4); if (a is Cat) return -1; return -2; }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public int ClearAll(List<int> also)
    {
        int had = Items.Count + also.Count;
        if (Items.Count > 0) Items.Clear();
        Shared.Clear();
        also.Clear();
        if (had > 2) also.Add(had);
        ById.Clear();
        return had;
    }

    // An interface enumerator, whose Dispose is looked up in a finally.
    [MethodImpl(MethodImplOptions.NoInlining)]
    public static string Ids(IEnumerable<Item> l) { var s = ""; foreach (var i in l) s += (i == null ? "null" : i.Id + ":" + i.Tags.Count) + ","; return s; }
}

public static class Program
{
    static void Try(string name, Func<object> f)
    {
        string text;
        try { text = "" + f(); }
        catch (Exception e) { text = e.GetType().Name; }
        Console.WriteLine(name + " " + text);
    }

    public static void Main()
    {
        var s = new Slots();
        Try("steps", () => s.RunSteps(true)); Try("steps", () => s.RunSteps(false));
        foreach (Animal a in new Animal[] { new Dog(), new Cat(), new Animal(), null }) Try("age", () => s.AgeOf(a));
        s.Items.Add(new Item { Id = 4 }); s.Items.Add(null);
        Try("ids", () => Slots.Ids(s.Items));
        var also = new List<int> { 3 }; Slots.Shared.Add("x"); s.ById[2] = s.Items[0];
        Try("clear all", () => s.ClearAll(also) + ":" + also.Count + s.Items.Count + s.ById.Count + Slots.Shared.Count);
        Try("clear all null", () => s.ClearAll(null));
        Console.WriteLine(s.Log);
    }
}
