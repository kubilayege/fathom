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

public struct HandleBox
{
    public IntPtr Handle;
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

public struct BigTheme
{
    public Quad A;
    public Quad B;
    public Quad C;
}

public struct Coord3
{
    public int X;
    public int Y;
    public int Z;

    [MethodImpl(MethodImplOptions.NoInlining)]
    public int Mix(int seed)
    {
        return X * 31 + Y * 7 + Z + seed;
    }
}

public class Holder
{
    public Quad Rotation { get; set; }
    public Id Current;
    public Mixed[] Items = new Mixed[3];
    public Coord3[] Coords = new Coord3[4];
    public Wide Large;
    public Coord3? Selected;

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

    [MethodImpl(MethodImplOptions.NoInlining)]
    static BigTheme MakeTheme(float baseVal)
    {
        return new BigTheme
        {
            A = new Quad { X = baseVal, Y = baseVal + 1, Z = baseVal + 2, W = baseVal + 3 },
            B = new Quad { X = baseVal + 4, Y = baseVal + 5, Z = baseVal + 6, W = baseVal + 7 },
            C = new Quad { X = baseVal + 8, Y = baseVal + 9, Z = baseVal + 10, W = baseVal + 11 },
        };
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static float UseTheme(BigTheme t)
    {
        return t.A.X + t.B.Y + t.C.W;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static long UseWide(Wide w)
    {
        return w.A + w.B + w.C + w.D;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static string ReuseSlots(Holder h, long x, float f)
    {
        BigTheme theme = MakeTheme(f);
        float sum = UseTheme(theme);
        Wide w = Load(x);
        h.Large = w;
        long wsum = UseWide(w);
        return sum + ":" + wsum + ":" + h.Large.C;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static int UpdateAndSumCoords(Holder h, int delta)
    {
        for (int i = 0; i < h.Coords.Length; i++)
        {
            h.Coords[i].X = i + delta;
            h.Coords[i].Y = i * 2 + delta;
            h.Coords[i].Z = i * 3 + delta;
        }
        int sum = 0;
        for (int i = 0; i < h.Coords.Length; i++)
        {
            sum += h.Coords[i].X * 100 + h.Coords[i].Y * 10 + h.Coords[i].Z;
        }
        return sum;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static float[] BuildCoordLengths(Holder h)
    {
        var result = new float[h.Coords.Length];
        for (int i = 0; i < h.Coords.Length; i++)
        {
            var c = h.Coords[i];
            result[i] = (float)Math.Sqrt(c.X * c.X + c.Y * c.Y + c.Z * c.Z);
        }
        return result;
    }

    static readonly Coord3[] UnitSteps = new Coord3[]
    {
        new Coord3 { X = 1, Y = 0, Z = 0 },
        new Coord3 { X = 0, Y = 1, Z = 0 },
    };

    [MethodImpl(MethodImplOptions.NoInlining)]
    static int HashCoord(Coord3 cell, int seed)
    {
        return cell.Mix(seed) + UnitSteps.Length;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static int ReadOptionalCoord(Holder h)
    {
        Coord3? sel = h.Selected;
        if (!sel.HasValue)
            return -1;
        Coord3 c = sel.Value;
        return c.X * 100 + c.Y * 10 + c.Z;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static DateTime PickTimestamp(DateTime input, bool useFallback, long fallbackTicks)
    {
        return useFallback ? new DateTime(fallbackTicks, DateTimeKind.Utc) : input;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static int FillRawHandle(int seed, out IntPtr raw)
    {
        raw = new IntPtr(seed * 17 + 3);
        return seed + 1;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static int GetHandleBox(int seed, out HandleBox box)
    {
        return FillRawHandle(seed, out box.Handle);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static void BumpFirst(ref int value)
    {
        value += 10;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static void BumpMixedFirst(ref Mixed m)
    {
        BumpFirst(ref m.A);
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
        Console.WriteLine(ReuseSlots(h, 20, 1.5f));
        Console.WriteLine(UpdateAndSumCoords(h, 5));
        var lens = BuildCoordLengths(h);
        Console.WriteLine((int)lens[0] + " " + (int)lens[1] + " " + (int)lens[2] + " " + (int)lens[3]);
        Console.WriteLine(HashCoord(h.Coords[2], 13));
        Console.WriteLine(ReadOptionalCoord(h));
        h.Selected = new Coord3 { X = 2, Y = 4, Z = 6 };
        Console.WriteLine(ReadOptionalCoord(h));
        var dt0 = new DateTime(1000000L, DateTimeKind.Utc);
        Console.WriteLine(PickTimestamp(dt0, false, 2000000L).Ticks + " " + PickTimestamp(dt0, true, 2000000L).Ticks);
        Console.WriteLine(GetHandleBox(5, out var box) + " " + box.Handle.ToInt64());
        var mx = new Mixed { A = 4, B = 1.5f };
        BumpMixedFirst(ref mx);
        Console.WriteLine(mx.A + " " + mx.B);
        return 0;
    }
}
