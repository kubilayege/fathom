// Round-trip test for the shapes Roslyn gives `fixed` statements: arrays,
// strings, spans, fields, nesting, early exits, loops, try/finally, and
// pointers kept after the statement. Each result is printed, and a forced GC
// runs while pinned so a missing pin could show.
using System;
using System.Runtime.CompilerServices;

public static unsafe class Program
{
    struct Pair { public int A; public long B; }
    class Holder { public int Value = 5; public Pair Pair; public int[] Numbers = { 3, 1, 4, 1, 5, 9, 2, 6 }; }

    static void Churn()
    {
        for (int i = 0; i < 50; i++) _ = new byte[1000];
        GC.Collect(2, GCCollectionMode.Forced, blocking: true, compacting: true);
    }

    // Whether the object under a pointer taken while pinned is still there.
    static string Moved(void* before, ref int now) => before == Unsafe.AsPointer(ref now) ? "" : " MOVED";
    static string Moved(void* before, ref char now) => before == Unsafe.AsPointer(ref now) ? "" : " MOVED";

    static string pinReport = "";

    static int SumArray(int[] data)
    {
        int sum = 0;
        fixed (int* p = data)
        {
            Churn();
            if (p != null) pinReport += Moved(p, ref data[0]);
            if (p == null) return -1;
            for (int i = 0; i < data.Length; i++) sum += p[i];
        }
        return sum;
    }

    static int StringChars(string text)
    {
        int sum = 0;
        if (text.Length > 1)
        {
            fixed (char* c = text)
            {
                Churn();
                pinReport += Moved(c, ref Unsafe.AsRef(in text.GetPinnableReference()));
                for (char* q = c; *q != '\0'; q++) sum = sum * 31 + *q;
            }
        }
        return sum;
    }

    static int NullString(string text)
    {
        fixed (char* c = text)
        {
            return c == null ? -1 : c[0];
        }
    }

    static int SpanSum(Span<int> span)
    {
        int sum = 0;
        fixed (int* p = span)
        {
            Churn();
            for (int i = 0; i < span.Length; i++) sum += p[i] * (i + 1);
        }
        return sum;
    }

    static long Fields(Holder holder)
    {
        fixed (int* v = &holder.Value)
        fixed (long* b = &holder.Pair.B)
        {
            Churn();
            *v += 10;
            *b = *v * 1000L;
        }
        return holder.Value + holder.Pair.B;
    }

    static int Nested(int[] a, string s)
    {
        int total = 0;
        fixed (int* pa = a)
        {
            fixed (char* ps = s)
            {
                Churn();
                for (int i = 0; i < a.Length && i < s.Length; i++) total += pa[i] * ps[i];
            }
            total += pa[0];
        }
        return total;
    }

    static int EarlyExit(int[] data, int stop)
    {
        int index = 0;
        fixed (int* p = data)
        {
            while (true)
            {
                if (index >= data.Length) break;
                if (p[index] == stop) return index * 100;
                index++;
            }
        }
        return -index;
    }

    static int InLoop(int[][] arrays)
    {
        int sum = 0;
        foreach (int[] array in arrays)
        {
            if (array == null) continue;
            fixed (int* p = array)
            {
                if (array.Length == 0) continue;
                sum += p[array.Length - 1];
                if (sum > 1000) break;
            }
        }
        return sum;
    }

    static string WithFinally(string text)
    {
        string result = "";
        try
        {
            fixed (char* c = text)
            {
                Churn();
                result = new string(c, 0, Math.Min(3, text.Length));
            }
        }
        finally
        {
            result += "!";
        }
        return result;
    }

    static int Throwing(int[] data)
    {
        try
        {
            fixed (int* p = data)
            {
                if (p[0] < 0) throw new InvalidOperationException("negative");
                return p[0];
            }
        }
        catch (InvalidOperationException e)
        {
            return e.Message.Length;
        }
    }

    static int* KeepPointer(int[] data)
    {
        fixed (int* p = &data[1])
        {
            return p;
        }
    }

    static int ByteBuffer(byte[] bytes)
    {
        fixed (byte* b = bytes)
        {
            return Unsafe.ReadUnaligned<int>(b + 1);
        }
    }

    public static int Main()
    {
        object[] gap = new object[100];
        for (int i = 0; i < gap.Length; i++) gap[i] = new byte[100];
        var holder = new Holder();
        gap = null;
        Console.WriteLine("array " + SumArray(holder.Numbers) + " " + SumArray(new int[0]) + " " + SumArray(null));
        Console.WriteLine("string " + StringChars(new string('f', 1) + "athom") + " " + StringChars("x"));
        Console.WriteLine("null string " + NullString(null) + " " + NullString("A"));
        Console.WriteLine("span " + SpanSum(holder.Numbers) + " " + SpanSum(default));
        Console.WriteLine("fields " + Fields(holder));
        Console.WriteLine("nested " + Nested(new[] { 1, 2, 3 }, "abc"));
        Console.WriteLine("early " + EarlyExit(holder.Numbers, 9) + " " + EarlyExit(holder.Numbers, 7));
        Console.WriteLine("loop " + InLoop(new[] { new[] { 1, 2 }, null, new int[0], new[] { 700 }, new[] { 400 }, new[] { 5 } }));
        Console.WriteLine("finally " + WithFinally("decompiler") + " " + WithFinally("x"));
        Console.WriteLine("throwing " + Throwing(new[] { 4 }) + " " + Throwing(new[] { -4 }));
        int[] kept = { 10, 20, 30 };
        Console.WriteLine("kept " + (KeepPointer(kept) != null));
        Console.WriteLine("bytes " + ByteBuffer(new byte[] { 1, 2, 0, 0, 0, 9 }));
        Console.WriteLine("pins" + pinReport);
        return 0;
    }
}
