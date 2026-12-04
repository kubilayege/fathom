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
    public Dictionary<string, int> Scores = new Dictionary<string, int>();
    public Dictionary<string, BigRecord> RecordMap = new Dictionary<string, BigRecord>();
    public HashSet<int> Seen = new HashSet<int>();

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
    [MethodImpl(MethodImplOptions.NoInlining)]
    public int AddNameAndReturnIndex(string s)
    {
        int idx = Names.Count;
        Names.Add(s);
        return idx;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public void ClearAll()
    {
        Names.Clear();
        Numbers.Clear();
        Pointers.Clear();
        Records.Clear();
    }
    [MethodImpl(MethodImplOptions.NoInlining)]
    public int SumAndClearNames()
    {
        int total = 0;
        for (int i = 0; i < Names.Count; i++)
        {
            total += Names[i].Length;
        }
        Names.Clear();
        return total;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public void ClearNamesTail()
    {
        for (int i = 0; i < Names.Count; i++)
        {
            if (Names[i].Length == 0)
                return;
        }
        Names.Clear();
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public int ForeachListNames()
    {
        int acc = 0;
        foreach (string s in Names)
        {
            if (s != null)
                acc += s.Length;
        }
        return acc;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public int ForeachDict()
    {
        int acc = 0;
        foreach (KeyValuePair<string, int> kv in Scores)
        {
            acc += kv.Key.Length + kv.Value;
        }
        return acc;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public int ForeachHashSet()
    {
        int acc = 0;
        foreach (int x in Seen)
        {
            acc += x;
        }
        return acc;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public int ForeachInts()
    {
        int acc = 0;
        foreach (int n in Numbers)
        {
            acc += n;
        }
        return acc;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public long ForeachBigRecords()
    {
        long acc = 0;
        foreach (BigRecord r in Records)
        {
            acc += r.A + r.B + r.C;
        }
        return acc;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public long ForeachBigDict()
    {
        long acc = 0;
        foreach (KeyValuePair<string, BigRecord> kv in RecordMap)
        {
            acc += kv.Key.Length + kv.Value.A + kv.Value.C;
        }
        return acc;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public int ForeachNamesAndClear()
    {
        int acc = 0;
        foreach (string s in Names)
        {
            if (s != null)
                acc += s.Length;
        }
        Names.Clear();
        return acc;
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
        int lastIdx = b.AddNameAndReturnIndex("epsilon");
        var names = b.Names.ToArray();
        Console.WriteLine(names.Length + ":" + names[0] + "," + names[4] + "@" + lastIdx);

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

        int lenSum = b.SumAndClearNames();
        Console.WriteLine("lenSum:" + lenSum + ",rem:" + b.Names.Count);
        b.AddName("one");
        b.AddName("two");
        b.ClearNamesTail();
        Console.WriteLine("tailCleared:" + b.Names.Count);

        b.ClearAll();
        Console.WriteLine("cleared:" + b.Names.Count + "," + b.Numbers.Count + "," + b.Pointers.Count + "," + b.Records.Count);
        b.ClearAll();
        b.AddName("after");
        b.AddManyInts(3);
        Console.WriteLine("reused:" + b.Names.Count + "," + b.Names.ToArray()[0] + "," + b.Numbers.Count);

        b.AddName("more");
        b.Scores["red"] = 10;
        b.Scores["blue"] = 25;
        b.Seen.Add(3);
        b.Seen.Add(7);
        b.Seen.Add(11);
        Console.WriteLine(
            "foreach:" + b.ForeachListNames() + "," + b.ForeachInts() + "," + b.ForeachDict() + "," + b.ForeachHashSet()
        );
        b.AddRecord(1L, 2L, 3L);
        b.AddRecord(4L, 5L, 6L);
        b.RecordMap["k1"] = new BigRecord { A = 10L, B = 20L, C = 30L };
        b.RecordMap["k22"] = new BigRecord { A = 40L, B = 50L, C = 60L };
        Console.WriteLine("big:" + b.ForeachBigRecords() + "," + b.ForeachBigDict());
        int clearedLen = b.ForeachNamesAndClear();
        Console.WriteLine("clearedLen:" + clearedLen + ",rem:" + b.Names.Count);
    }
}
