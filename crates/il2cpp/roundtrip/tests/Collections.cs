// IL2CPP round-trip test: inlined System.Collections.Generic.List<T>.Add
// across reference types, primitives, 12-byte mixed structs, and 24-byte
// structs (exercising both fast-path store and AddWithResize slow path).
using System;
using System.Collections.Generic;
using System.Runtime.CompilerServices;

public struct PointerEntry
{
    public int Id;
    public float X;
    public float Y;
}

public struct BigRecord
{
    public long A;
    public long B;
    public long C;
}

public class ListBench
{
    public List<string> Names = new List<string>();
    public List<int> Numbers = new List<int>();
    public List<PointerEntry> Pointers = new List<PointerEntry>();
    public List<BigRecord> Records = new List<BigRecord>();

    [MethodImpl(MethodImplOptions.NoInlining)]
    public void AddName(string s)
    {
        Names.Add(s);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public void AddManyInts(int count)
    {
        for (int i = 0; i < count; i++)
        {
            Numbers.Add(i * 3 + 1);
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public void AddPointer(int id, float x, float y)
    {
        PointerEntry p;
        p.Id = id;
        p.X = x;
        p.Y = y;
        Pointers.Add(p);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public void AddRecord(long a, long b, long c)
    {
        BigRecord r;
        r.A = a;
        r.B = b;
        r.C = c;
        Records.Add(r);
    }
}

public static class Program
{
    public static void Main()
    {
        var b = new ListBench();
        b.AddName("alpha");
        b.AddName("beta");
        b.AddName("gamma");
        b.AddName("delta");
        b.AddName("epsilon");
        var names = b.Names.ToArray();
        Console.WriteLine(names.Length + ":" + names[0] + "," + names[4]);

        b.AddManyInts(10);
        var nums = b.Numbers.ToArray();
        int sum = 0;
        for (int i = 0; i < nums.Length; i++)
            sum += nums[i];
        Console.WriteLine(nums.Length + ":" + sum);

        for (int i = 0; i < 6; i++)
            b.AddPointer(i - 1, i * 1.5f, i * 2.5f);
        var ptrs = b.Pointers.ToArray();
        Console.WriteLine(ptrs.Length + ":" + ptrs[0].Id + "," + ptrs[5].Id + "," + ptrs[5].X + "," + ptrs[5].Y);

        for (int i = 0; i < 5; i++)
            b.AddRecord(i * 10L, i * 100L, i * 1000L);
        var recs = b.Records.ToArray();
        Console.WriteLine(recs.Length + ":" + recs[4].A + "," + recs[4].B + "," + recs[4].C);
    }
}
