// Round-trip test for constructs that need more than plain C# statements:
// exception filters, function pointers, managed pointer arithmetic, unaligned
// access, field data (ReadOnlySpan over constants), stackalloc and fixed.
using System;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;

public static unsafe class Program
{
    static int filterCalls;

    static bool Log(string what, bool result)
    {
        filterCalls++;
        Console.WriteLine("filter " + what + " -> " + result);
        return result;
    }

    static string Filters(int mode)
    {
        int local = mode * 10;
        try
        {
            try
            {
                if (mode == 0) throw new InvalidOperationException("short");
                if (mode == 1) throw new InvalidOperationException("a long message");
                if (mode == 2) throw new ArgumentException("arg");
                return "none";
            }
            catch (InvalidOperationException e) when (Log("ioe", e.Message.Length > 5 && local < 100))
            {
                return "filtered " + e.Message + " " + local;
            }
            catch (Exception e) when (e is ArgumentException a && Log("arg", a.Message == "arg"))
            {
                local++;
                return "argument " + local;
            }
            finally
            {
                Console.WriteLine("inner finally " + local);
            }
        }
        catch (Exception e) when (Log("outer", true))
        {
            return "outer " + e.GetType().Name;
        }
    }

    static int Twice(int x) => x * 2;
    static long Add(long a, long b) => a + b;

    static int FunctionPointers()
    {
        delegate*<int, int> twice = &Twice;
        delegate*<long, long, long> add = &Add;
        return twice(21) + (int)add(1, 2);
    }

    static ReadOnlySpan<byte> Bytes => new byte[] { 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16 };
    static ReadOnlySpan<int> Ints => new int[] { 100, -200, 300, int.MaxValue };

    static int Spans()
    {
        int sum = 0;
        foreach (byte b in Bytes) sum += b;
        foreach (int i in Ints) sum ^= i;
        return sum + Bytes[15] * 1000;
    }

    static int Refs()
    {
        int[] array = { 10, 20, 30, 40 };
        ref int first = ref array[0];
        ref int third = ref Unsafe.Add(ref first, 2);
        third += 5;
        bool after = Unsafe.IsAddressGreaterThan(ref third, ref first);
        nint distance = Unsafe.ByteOffset(ref first, ref third);
        ref int none = ref Unsafe.NullRef<int>();
        return array[2] + (after ? 1 : 0) + (int)distance + (Unsafe.IsNullRef(ref none) ? 1000 : 0);
    }

    [StructLayout(LayoutKind.Sequential, Pack = 1)]
    struct Packed { public byte Tag; public long Value; }

    static long Unaligned()
    {
        byte* buffer = stackalloc byte[32];
        for (int i = 0; i < 32; i++) buffer[i] = (byte)i;
        long read = Unsafe.ReadUnaligned<long>(buffer + 3);
        Unsafe.WriteUnaligned(buffer + 5, 0x1122334455667788L);
        Packed p = new Packed { Tag = 7, Value = read };
        return read ^ Unsafe.ReadUnaligned<long>(buffer + 5) ^ p.Value + p.Tag;
    }

    static int Fixed()
    {
        int[] data = { 1, 2, 3, 4, 5 };
        string text = "hello";
        int sum = 0;
        fixed (int* p = data)
        {
            for (int i = 0; i < 5; i++) sum += p[i] * (i + 1);
        }
        fixed (char* c = text)
        {
            sum += c[1] + c[4];
        }
        fixed (int* q = &data[2])
        {
            *q = 99;
        }
        return sum + data[2];
    }

    public static int Main()
    {
        for (int mode = 0; mode < 4; mode++) Console.WriteLine(Filters(mode));
        Console.WriteLine("filter calls " + filterCalls);
        Console.WriteLine("function pointers " + FunctionPointers());
        Console.WriteLine("spans " + Spans());
        Console.WriteLine("refs " + Refs());
        Console.WriteLine("unaligned " + Unaligned());
        Console.WriteLine("fixed " + Fixed());
        return 0;
    }
}
