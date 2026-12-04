// IL2CPP round-trip test: 64-bit division and remainder by constants.
// Clang divides a `long` by a constant with `smulh` (a signed 64x64->128
// multiply keeping the high half) and shifts; Ghidra sometimes leaves the
// 128-bit product unfolded and reads its high bytes at several offsets
// (bits 72.., 96.., or the whole high half shifted again). Those bytes
// have to come from the exact high half, not from a 32-bit product.
using System;
using System.Runtime.CompilerServices;

public static class Durations
{
    [MethodImpl(MethodImplOptions.NoInlining)]
    public static string DaysHoursMinutes(long ms)
    {
        long abs = ms < 0 ? -ms : ms;
        long minutes = abs / 60000;
        long inDay = minutes % 1440;
        string text = abs < 86400000
            ? string.Format("{0}h {1:00}m", inDay / 60, minutes % 60)
            : string.Format("{0}d {1}h {2:00}m", abs / 86400000, inDay / 60, minutes % 60);
        return ms < 0 ? "-" + text : text;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public static string Offset(long totalSeconds)
    {
        if (totalSeconds == 0)
            return "0";
        long days = totalSeconds / 86400;
        long hours = (totalSeconds % 86400) / 3600;
        int minutes = (int)(totalSeconds % 3600) / 60;
        return string.Format("{0}d {1}h {2}m", days, hours, minutes);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public static long Mix(long a, ulong b)
    {
        long q = a / 1000003;
        long r = a % 7919;
        ulong u = b / 1000000007UL;
        ulong v = b % 86400UL;
        return q * 31 + r * 17 + (long)(u ^ v);
    }
}

public static class Program
{
    public static void Main()
    {
        long[] samples =
        {
            0, 1, 59999, 60000, 60001, 3599999, 3600000, 86399999, 86400000, 86400001,
            -1, -60000, -86400001, 123456789012, -123456789012, long.MaxValue / 2,
            long.MinValue / 2, 9223372036854775807, -9223372036854775807,
        };
        foreach (long s in samples)
        {
            Console.WriteLine(Durations.DaysHoursMinutes(s));
            Console.WriteLine(Durations.Offset(s));
            Console.WriteLine(Durations.Mix(s, unchecked((ulong)s * 2654435761UL)));
        }
        long x = 1;
        for (int i = 0; i < 200; i++)
        {
            x = x * 6364136223846793005L + 1442695040888963407L;
            Console.WriteLine(Durations.DaysHoursMinutes(x) + " " + Durations.Offset(x >> 9) + " " + Durations.Mix(x, (ulong)x));
        }
    }
}
