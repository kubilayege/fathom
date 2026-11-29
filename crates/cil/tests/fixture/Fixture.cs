// Test input for fathom-cil: each member exercises a metadata table, signature
// form or IL encoding that the reader must decode exactly like
// System.Reflection.Metadata does.
using System;
using System.Collections.Generic;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Threading.Tasks;

namespace Fixture
{
    [AttributeUsage(AttributeTargets.All, AllowMultiple = true)]
    public sealed class NoteAttribute : Attribute
    {
        public NoteAttribute(string text, int level, Type type, params object[] extra) { Text = text; }
        public string Text { get; }
        public Kind Named;
    }

    [Flags]
    public enum Kind : ushort { None = 0, Worker = 1, Drone = 2, Queen = 0x8000 }

    public interface IShape<T> where T : struct
    {
        T Area { get; }
        event EventHandler Changed;
        void Scale<U>(U factor) where U : IComparable<U>;
    }

    [StructLayout(LayoutKind.Explicit, Size = 16, Pack = 4)]
    public struct Overlay
    {
        [FieldOffset(0)] public long Whole;
        [FieldOffset(0)] public int Low;
        [FieldOffset(4)] public float High;
    }

    public unsafe struct Buffer
    {
        public fixed byte Bytes[12];
        public delegate* unmanaged[Cdecl]<int, void> Callback;
        public delegate*<ref int, out string, in double, int*> Managed;
    }

    [Note("square é世😀", -3, typeof(Dictionary<,>), 1, "two", Kind.Queen, Named = Kind.Drone)]
    public class Square<T> : IShape<double>, IDisposable where T : class, new()
    {
        public const double Pi = 3.14159;
        public const string Name = "sq\"uare\n";
        public const long Big = -9_000_000_000L;
        public static readonly byte[] Table = { 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17 };
        private double _side;
        private T _tag = new T();
        private int[,] _grid = new int[3, 4];
        private List<KeyValuePair<string, T[]>>[] _jagged;

        public event EventHandler Changed;
        public double Area => _side * _side;
        double IShape<double>.Area => -1;
        public T this[int index, string key] { get => _tag; set => _tag = value; }

        static Square() { Console.WriteLine("cctor"); }

        public void Scale<U>(U factor) where U : IComparable<U>
        {
            if (factor.CompareTo(default) > 0) _side *= 2.5f;
            Changed?.Invoke(this, EventArgs.Empty);
        }

        void IDisposable.Dispose() { }

        public ref int Cell(int x, int y) => ref _grid[x, y];

        public static int Classify(int value, ref long total, out string label, in Overlay overlay)
        {
            label = null;
            switch (value)
            {
                case 0: label = "zero"; break;
                case 1: case 2: label = "small"; break;
                case 7: label = "seven"; break;
                case 1000: label = "big"; break;
                default: label = value < 0 ? "negative" : "other"; break;
            }
            total += overlay.Whole + (long)value * 3_000_000_000L;
            return label.Length;
        }

        public static string Dense(int day)
        {
            switch (day)
            {
                case 0: return "sun";
                case 1: return "mon";
                case 2: return "tue";
                case 3: return "wed";
                case 4: return "thu";
                case 5: return "fri";
                default: return "sat";
            }
        }

        public static string Guard(Func<int> work)
        {
            try
            {
                try { return work().ToString(); }
                catch (InvalidOperationException e) when (e.Message.Length > 3) { return "filtered"; }
                catch (Exception) { return "caught"; }
            }
            finally { Console.WriteLine("finally"); }
        }

        public static IEnumerable<int> Count(int limit)
        {
            for (int i = 0; i < limit; i++) yield return i * i;
        }

        public static async Task<int> LaterAsync(int x)
        {
            await Task.Yield();
            return x + 1;
        }

        public static Func<int, int> Adder(int bias) => n => n + bias;

        public static unsafe int Pointers(int* p, Buffer* b, void** slots)
        {
            int[] boxed = { *p + b->Bytes[3] };
            fixed (int* pinned = boxed) { return *pinned + (int)(long)slots[1]; }
        }


        public static T2 Make<T1, T2>(T1 a) where T2 : new() => new T2();

        public static object Generic() => Make<string, List<int>>("x");

        public static float Floats(double d) => (float)d * 1.5f + (float)Math.PI;

        [MethodImpl(MethodImplOptions.NoInlining)]
        public static decimal Money([Optional, DefaultParameterValue(5)] int count, decimal price = 9.99m) => count * price;
    }

    public static class Native
    {
        public static int Sum(__arglist)
        {
            var args = new ArgIterator(__arglist);
            int sum = 0;
            while (args.GetRemainingCount() > 0) sum += __refvalue(args.GetNextArg(), int);
            return sum;
        }

        public static int CallVarargs() => Sum(__arglist(1, 2, 3));

        public static int Deref(int x)
        {
            TypedReference r = __makeref(x);
            return __refvalue(r, int);
        }

        [DllImport("libc", EntryPoint = "strlen", CharSet = CharSet.Ansi, SetLastError = true)]
        public static extern int Length([MarshalAs(UnmanagedType.LPStr)] string text);

        [DllImport("kernel32")]
        [return: MarshalAs(UnmanagedType.Bool)]
        public static extern bool Beep(uint frequency, [MarshalAs(UnmanagedType.U4)] uint duration);
    }

    public class Outer
    {
        public class Middle<TM>
        {
            protected internal class Inner : Middle<TM[]> { public TM[] Values; }
        }
    }
}
