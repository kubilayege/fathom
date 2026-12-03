// IL2CPP round-trip test: structs where C# limits what code may do with
// them: a readonly struct, a struct-typed auto-property changed through a
// copy, an `out` struct, structs passed to and returned from a virtual
// method, a big result stored in a field, and an array of structs.
using System;
using System.Runtime.CompilerServices;

public readonly struct Id
{
    public readonly int Value;

    public Id(int value)
    {
        Value = value;
    }

    public override string ToString()
    {
        return "#" + Value;
    }
}

public struct Mixed
{
    public int A;
    public float B;
}

public struct Quad
{
    public float X;
    public float Y;
    public float Z;
    public float W;
}

public struct Wide
{
    public long A;
    public long B;
    public long C;
    public long D;
}

public struct StateBag
{
    public int State;
    public object Owner;
    public bool Fast;
    public byte Nibble;
    public bool Odd;
    public int Id;
}

public class Holder
{
    public Quad Rotation { get; set; }
    public Id Current;
    public Mixed[] Items = new Mixed[3];
    public Wide Large;

    public virtual Quad Turn(Quad q, float by)
    {
        return new Quad { X = q.X + by, Y = q.Y, Z = q.Z, W = q.W };
    }
}

public class Turner : Holder
{
    public override Quad Turn(Quad q, float by)
    {
        return new Quad { X = q.X, Y = q.Y + by, Z = q.Z, W = q.W };
    }
}

public static class Program
{
    [MethodImpl(MethodImplOptions.NoInlining)]
    static bool TryMake(int v, out Mixed m)
    {
        if (v < 0)
        {
            m = default;
            return false;
        }
        m.A = v;
        m.B = v / 2f;
        return true;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static Id Next(Id id)
    {
        return new Id(id.Value + 1);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static Wide Load(long x)
    {
        return new Wide { A = x, B = x + 1, C = x + 2, D = x + 3 };
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static void Fill(Holder h, int n)
    {
        for (int i = 0; i < h.Items.Length; i++)
        {
            h.Items[i].A = n + i;
            h.Items[i].B = i * 0.5f;
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static float Total(Holder h)
    {
        float t = 0;
        foreach (var m in h.Items)
            t += m.A + m.B;
        return t;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static void Spin(Holder h)
    {
        var r = h.Rotation;
        r.Z = 9;
        h.Rotation = r;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static string ConsumeBag(ref StateBag bag)
    {
        return bag.State + ":" + bag.Id + ":" + bag.Fast + ":" + bag.Nibble + ":" + bag.Odd + ":" + (bag.Owner != null);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static string PackFlags(object owner, int id, bool fast, int n)
    {
        StateBag bag = default;
        bag.Owner = owner;
        bag.Id = id;
        bag.Fast = fast;
        bag.Nibble = (byte)(n & 0x0f);
        bag.Odd = (n & 1) != 0;
        bag.State = -1;
        return ConsumeBag(ref bag);
    }

    public static int Main()
    {
        var h = new Holder();
        h.Rotation = new Quad { X = 1, Y = 2, Z = 3, W = 4 };
        Spin(h);
        Console.WriteLine(h.Rotation.X + " " + h.Rotation.Z);
        Holder turner = new Turner();
        var t = turner.Turn(h.Rotation, 0.5f);
        Console.WriteLine(t.X + " " + t.Y);
        h.Current = Next(new Id(4));
        Console.WriteLine(h.Current.ToString());
        Console.WriteLine(TryMake(6, out var m) + " " + m.A + " " + m.B);
        Console.WriteLine(TryMake(-1, out m) + " " + m.A);
        h.Large = Load(10);
        Console.WriteLine(h.Large.D);
        Fill(h, 3);
        Console.WriteLine(Total(h));
        Console.WriteLine(PackFlags(h, 7, true, 0x35));
        Console.WriteLine(PackFlags(null, 8, false, 0x24));
        return 0;
    }
}
