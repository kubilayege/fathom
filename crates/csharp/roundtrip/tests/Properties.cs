// Round-trip test for auto-properties written as { get; set; }: with
// initializers, private and init setters, get-only ones set in
// constructors, static ones, ones a struct holds, and a backing field
// passed by ref (which must stay a field).
using System;
using System.Threading;

public class Person
{
    public string Name { get; set; } = "nobody";
    public int Age { get; private set; }
    public string Id { get; }
    public DateTime Born { get; init; }
    public static int Count { get; set; }
    public int Visits { get; set; }

    public Person(string id)
    {
        Id = id;
        Count++;
    }

    public void Birthday() => Age++;
}

public struct Pair
{
    public int Left { get; set; }
    public int Right { get; }
    public Pair(int left, int right) { Left = left; Right = right; }
    public int Sum => Left + Right;
}

public class Counter
{
    private int hits;
    public int Hits => hits;
    public void Hit() => Interlocked.Increment(ref hits);
}

public static class Program
{
    public static int Main()
    {
        var p = new Person("p1") { Name = "Ada", Born = new DateTime(1815, 12, 10) };
        p.Birthday();
        p.Birthday();
        p.Visits += 3;
        Console.WriteLine(p.Name + " " + p.Age + " " + p.Id + " " + p.Born.Year + " " + Person.Count + " " + p.Visits);
        var q = new Person("p2");
        Console.WriteLine(q.Name + " " + Person.Count);
        var pair = new Pair(3, 4);
        pair.Left = 10;
        Console.WriteLine(pair.Sum);
        var c = new Counter();
        c.Hit();
        c.Hit();
        Console.WriteLine(c.Hits);
        return 0;
    }
}
