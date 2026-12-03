// IL2CPP round-trip test: merging string literals with other literals,
// variables and null (including ARM64 CSEL branches), merging freshly
// constructed objects with existing values, metadata initialisation in
// methods with live floating-point parameters, and dead register merges
// across class initialisation.
using System;
using System.Collections.Generic;
using System.Runtime.CompilerServices;

public class Box
{
    public static int Created;
    public int Value;

    public Box(int value)
    {
        Value = value;
        Created++;
    }
}

public static class Config
{
    public static int Seed = 7;

    [MethodImpl(MethodImplOptions.NoInlining)]
    public static int Helper()
    {
        return Seed * 3;
    }

    // ClassInit before a zero-argument static call leaves a mixed merge
    // in x0 (the class on one path, clobbered on the other) passed only
    // as the unused MethodInfo argument.
    [MethodImpl(MethodImplOptions.NoInlining)]
    public static int ReadSeed()
    {
        return Helper();
    }
}

public static class Program
{
    [MethodImpl(MethodImplOptions.NoInlining)]
    static string PickLiteral(bool flag)
    {
        return flag ? "alpha" : "beta";
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static string DefaultName(string name)
    {
        string chosen = string.IsNullOrEmpty(name) ? "$default" : name;
        return "[" + chosen + "]";
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static string JoinNames(string[] items)
    {
        string text = "";
        for (int i = 0; i < items.Length; i++)
        {
            text += items[i];
        }
        return text;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static string MaybeNull(bool flag)
    {
        string s = flag ? "present" : null;
        return s ?? "none";
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static Box GetOrCreate(Box existing, int fallback)
    {
        if (existing == null)
        {
            existing = new Box(fallback);
        }
        return existing;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static Box LookupOrCreate(Dictionary<string, Box> map, string key, int value)
    {
        string k = string.IsNullOrEmpty(key) ? "$default" : key;
        Box found;
        if (!map.TryGetValue(k, out found))
        {
            found = new Box(value);
            map.Add(k, found);
        }
        return found;
    }

    // Live float parameters across metadata initialisation: the init helper
    // must keep its single-pointer prototype so live float registers do not
    // turn into bogus arguments.
    [MethodImpl(MethodImplOptions.NoInlining)]
    static float ScaleWithInit(float x, float y, bool flag)
    {
        Box b = new Box(flag ? 2 : 5);
        return (x + y) * b.Value;
    }

    public struct Pair2F
    {
        public float X;
        public float Y;
        public Pair2F(float x, float y) { X = x; Y = y; }
    }

    public enum Mode { None = 0, Fast = 1, Turbo = 4 }

    static Mode? _armed;

    [MethodImpl(MethodImplOptions.NoInlining)]
    static Pair2F MakePair(float x, float y)
    {
        return new Pair2F(x, y);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static void Touch(int n)
    {
        Box.Created += n;
    }

    // Zero-extended packed field reads (`HasValue` + `GetValueOrDefault()`
    // from an 8-byte `Nullable<Mode>` load) and merging a scalar field read
    // from a packed struct on one branch with a scalar value on another
    // (including across an intervening call).
    [MethodImpl(MethodImplOptions.NoInlining)]
    static int CheckArmed(Mode expected)
    {
        Mode? m = _armed;
        if (m.HasValue && m.GetValueOrDefault() == expected)
        {
            return (int)m.GetValueOrDefault() + 10;
        }
        return -1;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static float MergePackedScalars(bool usePair, bool doTouch, float a, float b)
    {
        float x;
        float y;
        if (usePair)
        {
            Pair2F p = MakePair(a, b);
            x = p.X;
            y = p.Y;
            if (doTouch)
            {
                Touch(1);
            }
        }
        else
        {
            x = 0.5f;
            y = 1.5f;
        }
        return x * 10.0f + y;
    }

    private enum SlotState
    {
        Locked = 0,
        Claimable = 1,
        Claimed = 2,
        Expired = 3,
    }

    private sealed class SlotSink
    {
        public SlotState Last;

        [MethodImpl(MethodImplOptions.NoInlining)]
        public void SetState(SlotState state)
        {
            Last = state;
        }
    }

    private static SlotState ResolveSlot(bool reached, bool claimed, bool unlocked)
    {
        if (claimed)
        {
            return SlotState.Claimed;
        }
        return (reached && unlocked) ? SlotState.Claimable : SlotState.Locked;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static int UpdateSlots(SlotSink freeSlot, SlotSink otherSlot, bool reached, bool freeClaimed, bool useFallback, SlotState fallback)
    {
        freeSlot.SetState(ResolveSlot(reached, freeClaimed, true));
        otherSlot.SetState(useFallback ? fallback : (reached ? SlotState.Claimable : SlotState.Locked));
        return (int)freeSlot.Last * 10 + (int)otherSlot.Last;
    }

    public static void Main()
    {
        Console.WriteLine(PickLiteral(true) + "/" + PickLiteral(false));
        Console.WriteLine(DefaultName(null) + " " + DefaultName("") + " " + DefaultName("bee"));
        Console.WriteLine(JoinNames(new[] { "a", "b", "c" }));
        Console.WriteLine(MaybeNull(true) + "/" + MaybeNull(false));

        Box existing = new Box(10);
        Console.WriteLine(GetOrCreate(existing, 99).Value);
        Console.WriteLine(GetOrCreate(null, 42).Value);

        var map = new Dictionary<string, Box>();
        Console.WriteLine(LookupOrCreate(map, null, 11).Value);
        Console.WriteLine(LookupOrCreate(map, "", 22).Value);
        Console.WriteLine(LookupOrCreate(map, "k", 33).Value);
        Console.WriteLine(LookupOrCreate(map, "k", 44).Value);

        Console.WriteLine(ScaleWithInit(1.5f, 2.5f, true));
        Console.WriteLine(ScaleWithInit(1.5f, 2.5f, false));
        Console.WriteLine(Config.ReadSeed());
        _armed = null;
        Console.WriteLine(CheckArmed(Mode.Turbo));
        _armed = Mode.Fast;
        Console.WriteLine(CheckArmed(Mode.Turbo));
        _armed = Mode.Turbo;
        Console.WriteLine(CheckArmed(Mode.Turbo));
        Console.WriteLine(MergePackedScalars(true, false, 2.0f, 3.0f));
        Console.WriteLine(MergePackedScalars(true, true, 4.0f, 5.0f));
        Console.WriteLine(MergePackedScalars(false, false, 9.0f, 9.0f));
        var freeSlot = new SlotSink();
        var otherSlot = new SlotSink();
        Console.WriteLine(UpdateSlots(freeSlot, otherSlot, false, false, false, SlotState.Expired));
        Console.WriteLine(UpdateSlots(freeSlot, otherSlot, true, false, false, SlotState.Expired));
        Console.WriteLine(UpdateSlots(freeSlot, otherSlot, false, true, true, SlotState.Expired));
        Console.WriteLine(UpdateSlots(freeSlot, otherSlot, true, true, true, SlotState.Claimed));
        Console.WriteLine(Box.Created);
    }
}
