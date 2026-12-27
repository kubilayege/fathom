using System;
using System.Collections.Generic;

/// Shapes that only went wrong on inputs a program rarely has: NaN in a loop
/// condition, in a clamp and where one compare is read twice, a null object, numbers past 32 bits, and arrays
/// that fail one check but not the next.
public class Program
{
    struct Cell
    {
        public int X, Y;
        public Cell(int x, int y) { X = x; Y = y; }
    }

    class Ad
    {
        public string Unit;
        public double Revenue;
    }

    class Offer
    {
        public long Ends;
        public ulong Seen;
    }

    static readonly Cell s_up = new Cell(0, 1);
    static readonly Cell s_down = new Cell(0, -1);
    static readonly Cell s_left = new Cell(-1, 0);
    static readonly Cell s_right = new Cell(1, 0);
    static float[] s_wall = { 1f, 2f, 3f };
    static float[] s_cut = { 4f, 5f, 6f };

    /// One load of eight bytes behind an address that four ways choose.
    static Cell Direction(int kind)
    {
        if (kind == 1) return s_left;
        if (kind == 2) return s_right;
        if (kind == 3) return s_down;
        return s_up;
    }

    /// An address of a field or of a literal, then one load.
    static string UnitOf(Ad ad, List<string> log)
    {
        string unit = ad == null ? "" : ad.Unit;
        log.Add(unit);
        double revenue = ad == null ? 0.0 : ad.Revenue;
        return unit + "/" + revenue;
    }

    /// Only the low half is loaded, and the difference wraps.
    static long Left(Offer offer, int now)
    {
        return (int)offer.Ends - now;
    }

    static uint SeenAfter(Offer offer, uint more)
    {
        return ((uint)offer.Seen + more) / 3;
    }

    static int NextAbove(double[] values, double limit, int start)
    {
        int high = values.Length - 1;
        int at = start;
        if (values[at] > limit)
        {
            do
            {
                at = at == high ? 0 : at + 1;
            }
            while (at != start && values[at] > limit);
            if (at == start) return -1;
        }
        return at;
    }

    static float Project(float x, float half)
    {
        float t = Math.Min(x / half, 1f);
        return Math.Max(t, -1f) * half;
    }

    static int Half(float x, int width)
    {
        bool left = x < width * 0.5f;
        bool far = !(x >= width);
        return (left ? 1 : 0) + (far ? 2 : 0);
    }

    static float Boundary(int kind, int layer, int point)
    {
        float wall = s_wall[layer];
        float cut = s_cut[layer];
        if (kind == 2)
        {
            if (point == 0) return wall;
            return point == 2 ? cut : wall - cut;
        }
        return kind == 1 ? wall * 0.25f : 0f;
    }

    abstract class Count
    {
        public abstract long Value { get; }
    }

    class Fixed : Count
    {
        public long N;
        public override long Value { get { return N; } }
    }

    /// A 64-bit result, of which only the low half is compared and kept.
    static int Reached(Count count, int last)
    {
        return Math.Min((int)count.Value, last);
    }

    /// A clamp to 0 and 1, whose two halves read one compare.
    static float Unit(float x)
    {
        if (x > 1f) x = 1f;
        else if (x < 0f) x = 0f;
        return x * 2f;
    }

    /// Both must hold, and the second is only compared after the first.
    static float Fits(float top, float bottom, float height, float from, float to)
    {
        bool above = top + height <= to || bottom - height < from;
        return above ? top * 0.5f : bottom * 0.25f;
    }

    static float Raise(float speed, float least)
    {
        speed = Math.Max(speed, least);
        return speed * 3f;
    }

    /// Two compares joined, then a value chosen and a flag set.
    static float Clear(float[] lows, float[] highs, float edge, float gap, bool up)
    {
        bool moved = false;
        for (int i = 0; i < lows.Length; i++)
        {
            float low = lows[i], high = highs[i];
            if (up)
            {
                if (!(high <= edge) && !(low >= edge + gap)) { edge = high; moved = true; }
            }
            else if (!(low >= edge) && !(high <= edge - gap)) { edge = low; moved = true; }
        }
        return moved ? edge : -edge;
    }

    static string Try(Func<object> f)
    {
        try
        {
            return f().ToString();
        }
        catch (Exception e)
        {
            return e.GetType().Name;
        }
    }

    public static void Main()
    {
        for (int i = 0; i < 5; i++)
        {
            Cell c = Direction(i);
            Console.WriteLine("dir:" + c.X + "," + c.Y);
        }

        var log = new List<string>();
        Console.WriteLine("ad:" + Try(() => UnitOf(null, log)));
        Console.WriteLine("ad:" + Try(() => UnitOf(new Ad { Unit = "u", Revenue = 0.5 }, log)));
        Console.WriteLine("log:" + string.Join("|", log));

        foreach (long ends in new[] { 0L, 5L, int.MinValue, int.MaxValue, 0x1_0000_0007L, -0x1_0000_0001L })
        {
            var offer = new Offer { Ends = ends, Seen = (ulong)ends };
            Console.WriteLine("left:" + Left(offer, 3) + "," + Left(offer, -3) + "," + SeenAfter(offer, 9));
        }

        double nan = double.NaN;
        Console.WriteLine("next:" + NextAbove(new[] { 3.0, 4.0, 1.0 }, 2, 0));
        Console.WriteLine("next:" + NextAbove(new[] { nan, 4.0, 1.0 }, 2, 0));
        Console.WriteLine("next:" + NextAbove(new[] { 3.0, nan, 1.0 }, 2, 0));
        Console.WriteLine("next:" + NextAbove(new[] { 3.0, 4.0, 5.0 }, 2, 1));
        Console.WriteLine("next:" + NextAbove(new[] { 3.0, 4.0, 5.0 }, nan, 1));

        foreach (float x in new[] { -9f, 0.5f, 9f, float.NaN, float.PositiveInfinity, float.NegativeInfinity })
        {
            Console.WriteLine("project:" + Project(x, 2f) + "," + Project(x, float.NaN));
            Console.WriteLine("half:" + Half(x, 4));
            Console.WriteLine("unit:" + Unit(x) + "," + Unit(x / 18f));
            foreach (float y in new[] { 1f, float.NaN, -1f })
            {
                Console.WriteLine("fits:" + Fits(x, y, 1f, 0f, 2f) + "," + Fits(y, x, 1f, 0f, 2f) + "," + Fits(y, 3f, x, 0f, 2f));
                Console.WriteLine("raise:" + Raise(x, y) + "," + Raise(y, x));
                float[] lows = { x, 0f }, highs = { y, 2f };
                Console.WriteLine("clear:" + Clear(lows, highs, 0.5f, 1f, true) + "," + Clear(lows, highs, 0.5f, 1f, false)
                    + "," + Clear(highs, lows, y, 1f, true) + "," + Clear(highs, lows, y, 1f, false));
            }
        }
        foreach (long n in new[] { 3L, 9L, -1L, 0x1_0000_0002L, 0x8000_0000L, -0x1_0000_0000L })
            Console.WriteLine("reached:" + Reached(new Fixed { N = n }, 5));

        float[] three = s_wall, two = { 7f, 8f };
        foreach (float[] wall in new[] { three, two, null })
        {
            foreach (float[] cut in new[] { three, two, null })
            {
                s_wall = wall;
                s_cut = cut;
                for (int kind = 0; kind < 3; kind++)
                {
                    Console.WriteLine("bound:" + Try(() => Boundary(kind, 2, 0)) + "," + Try(() => Boundary(kind, 1, 2)));
                }
            }
        }
    }
}
