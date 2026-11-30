// Decompiled by Fathom.
#pragma warning disable


namespace Fixture
{

    public unsafe sealed class NoteAttribute : global::System.Attribute
    {
        public global::Fixture.Kind Named;

        public NoteAttribute(string text, int level, global::System.Type type, params object[] extra) : base()
        {
            this.Text = text;
            return;
        }

        public string Text { get; }
    }

    [global::System.Flags]
    public enum Kind : ushort
    {
        None = unchecked((ushort)((ushort)0)),
        Worker = unchecked((ushort)((ushort)1)),
        Drone = unchecked((ushort)((ushort)2)),
        Queen = unchecked((ushort)((ushort)32768)),
    }

    public unsafe interface IShape<T>
        where T : struct
    {

        void Scale<U>(U factor) where U : global::System.IComparable<U>;

        T Area
        {
            get;
        }

        event global::System.EventHandler Changed;
    }

    [global::System.Runtime.InteropServices.StructLayout(global::System.Runtime.InteropServices.LayoutKind.Explicit, Pack = 4, Size = 16)]
    public unsafe struct Overlay
    {
        [global::System.Runtime.InteropServices.FieldOffset(0)]
        public long Whole;
        [global::System.Runtime.InteropServices.FieldOffset(0)]
        public int Low;
        [global::System.Runtime.InteropServices.FieldOffset(4)]
        public float High;
    }

    public unsafe struct Buffer
    {
        public global::Fixture.Buffer.___Bytes_e__FixedBuffer Bytes;
        public delegate* unmanaged[Cdecl]<int, void> Callback;
        public delegate*<ref int, ref string, ref double, int*> Managed;

        [global::System.Runtime.InteropServices.StructLayout(global::System.Runtime.InteropServices.LayoutKind.Sequential, Size = 12)]
        public unsafe struct ___Bytes_e__FixedBuffer
        {
            public byte FixedElementField;
        }
    }

    [global::Fixture.Note("square \u00e9\u4e16\ud83d\ude00", -3, typeof(global::System.Collections.Generic.Dictionary<,>), new object[] { (object)1, "two", (object)(global::Fixture.Kind)(ushort)32768 }, Named = (global::Fixture.Kind)(ushort)2)]
    public class Square<T> : global::Fixture.IShape<double>, global::System.IDisposable
        where T : class, new()
    {
        public const double Pi = unchecked((double)((3.14159d)));
        public const string Name = "sq\"uare\u000a";
        public const long Big = -9000000000L;
        public unsafe static byte[] Table;
        private unsafe double _side;
        private unsafe T _tag = global::System.Activator.CreateInstance<T>();
        private unsafe int[,] _grid = new int[3, 4];
        private unsafe global::System.Collections.Generic.List<global::System.Collections.Generic.KeyValuePair<string, T[]>>[] _jagged;
        private unsafe global::System.EventHandler Changed__field;

        unsafe static Square()
        {
            global::Fixture.Square<T>.Table = new byte[] { 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17 };
            global::System.Console.WriteLine("cctor");
            return;
        }

        public unsafe void Scale<U>(U factor) where U : global::System.IComparable<U>
        {
            ref U u = ref global::System.Runtime.CompilerServices.Unsafe.NullRef<U>();
            ref U u2 = ref global::System.Runtime.CompilerServices.Unsafe.NullRef<U>();
            U u3 = default(U);
            if ((object)((object)(u3)) != null)
            {
                u2 = ref factor;
            }
            else
            {
                u = ref factor;
                u3 = u;
                u2 = ref u3;
            }
            if (!((u2.CompareTo(default(U))) <= 0))
            {
                this._side *= 2.5d;
            }
            global::System.EventHandler changed__field = this.Changed__field;
            if ((object)(changed__field) != null)
            {
                global::System.EventHandler eventHandler = changed__field;
                ((global::System.EventHandler)(eventHandler)).Invoke((object)(this), global::System.EventArgs.Empty);
                return;
            }
            global::System.EventHandler eventHandler2 = changed__field;
            return;
        }

        unsafe void global::System.IDisposable.Dispose()
        {
            return;
        }

        public unsafe ref int Cell(int x, int y)
        {
            return ref this._grid[x, y];
        }

        public unsafe static int Classify(int value, ref long total, out string label, in global::Fixture.Overlay overlay)
        {
            ref string text = ref global::System.Runtime.CompilerServices.Unsafe.NullRef<string>();
            ref string text2 = ref global::System.Runtime.CompilerServices.Unsafe.NullRef<string>();
            ref string text3 = ref global::System.Runtime.CompilerServices.Unsafe.NullRef<string>();
            string text4 = default;
            global::System.Runtime.CompilerServices.Unsafe.SkipInit(out label);
            label = (string)null;
            if (value > 2)
            {
                if (value == 7)
                {
                    label = "seven";
                    goto L_0056;
                }
                if (value == 1000)
                {
                    label = "big";
                    goto L_0056;
                }
            }
            else
            {
                if (!(value != 0))
                {
                    label = "zero";
                    goto L_0056;
                }
                if (((uint)((value - 1))) <= 1u)
                {
                    label = "small";
                    goto L_0056;
                }
            }
            ref string text5 = ref label;
            if (value < 0)
            {
                text2 = ref text5;
                string text6 = "negative";
                text3 = ref text2;
                text4 = text6;
            }
            else
            {
                text = ref text5;
                string text7 = "other";
                text3 = ref text;
                text4 = text7;
            }
            text3 = text4;
            L_0056: ;
            total += (overlay.Whole + (((long)value) * (unchecked((long)(unchecked((ulong)unchecked((uint)((-1294967296)))))))));
            return label.get_Length();
        }

        public unsafe static string Dense(int day)
        {
            switch (day)
            {
                case 0:
                    return "sun";
                case 1:
                    return "mon";
                case 2:
                    return "tue";
                case 3:
                    return "wed";
                case 4:
                    return "thu";
                case 5:
                    return "fri";
                default:
                    return "sat";
            }
        }

        public unsafe static string Guard(global::System.Func<int> work)
        {
            string text = default;
            object obj = default;
            global::System.InvalidOperationException invalidOperationException = default;
            global::System.InvalidOperationException invalidOperationException2 = default;
            int num = default;
            try
            {
                try
                {
                    text = work.Invoke().ToString();
                }
                catch (global::System.Exception ex) when (__filter1(ex))
                {
                    object obj2 = ex;
                    text = "filtered";
                }
                catch (global::System.Exception ex2)
                {
                    global::System.Exception exception2 = ex2;
                    text = "caught";
                }
            }
            finally
            {
                global::System.Console.WriteLine("finally");
            }
            return text;

            bool __filter1(object exception)
            {
                obj = exception;
                object obj3 = obj is global::System.InvalidOperationException invalidOperationException3 ? (object)invalidOperationException3 : null;
                if ((object)(obj3) != null)
                {
                    invalidOperationException2 = (global::System.InvalidOperationException)(obj3);
                    bool flag = ((uint)(((((((global::System.Exception)((object)(invalidOperationException2))).get_Message()).get_Length()) > 3) ? 1 : 0))) > 0u;
                    num = flag ? 1 : 0;
                }
                else
                {
                    invalidOperationException = (global::System.InvalidOperationException)(obj3);
                    num = 0;
                }
                return num != 0;
            }
        }

        public unsafe static global::System.Collections.Generic.IEnumerable<int> Count(int limit)
        {
            for (int i = 0; i < limit; i++)
            {
                yield return (i * i);
            }
        }

        public static async global::System.Threading.Tasks.Task<int> LaterAsync(int x)
        {
            await global::System.Threading.Tasks.Task.Yield();
            return x + 1;
        }

        public unsafe static global::System.Func<int, int> Adder(int bias)
        {
            return new global::System.Func<int, int>((int n) => n + bias);
        }

        public unsafe static int Pointers(int* p, global::Fixture.Buffer* b, void** slots)
        {
            int* ptr = default;
            int[] array = new int[1];
            array[0] = (*(int*)(p)) + ((int)(global::System.Runtime.CompilerServices.Unsafe.AddByteOffset<byte>(ref (*(global::Fixture.Buffer*)(b)).Bytes.FixedElementField, ((nint)3))));
            int[] array2 = array;
            int[] array3 = (int[])(array);
            fixed (byte* __pin0 = &global::__FathomRuntime.PinTarget(array2))
            {
                if ((object)(array3) != null && array2.Length != 0)
                {
                    ptr = (int*)(((nuint)((nint)global::System.Runtime.CompilerServices.Unsafe.AsPointer<int>(ref array2[0]))));
                    goto L_0031;
                }
                ptr = (int*)(unchecked((nuint)0u));
                L_0031: ;
                return (*(int*)(ptr)) + ((int)((long)(((ulong)((nuint)((*(nint*)((((nint)(slots)) + (unchecked((nint)(sizeof(void*)))))))))))));
            }
        }

        public unsafe static T2 Make<T1, T2>(T1 a) where T2 : new()
        {
            return global::System.Activator.CreateInstance<T2>();
        }

        public unsafe static object Generic()
        {
            return (object)(global::Fixture.Square<T>.Make<string, global::System.Collections.Generic.List<int>>("x"));
        }

        public unsafe static float Floats(double d)
        {
            return (((float)d) * 1.5f) + 3.1415927f;
        }

        public unsafe static global::System.Decimal Money([global::System.Runtime.InteropServices.Optional, global::System.Runtime.InteropServices.DefaultParameterValue((int)((5)))] int count, [global::System.Runtime.InteropServices.Optional] global::System.Decimal price)
        {
            return global::System.Decimal.op_Multiply(global::System.Decimal.op_Implicit(count), price);
        }

        public unsafe Square() : base()
        {
            return;
        }

        public unsafe double Area
        {
            get
            {
                return this._side * this._side;
            }
        }

        double global::Fixture.IShape<double>.Area
        {
            get
            {
                return -1.0d;
            }
        }

        public unsafe T this[int index, string key]
        {
            get
            {
                return this._tag;
            }
            set
            {
                this._tag = value;
                return;
            }
        }

        public unsafe event global::System.EventHandler Changed
        {
            add
            {
                global::System.EventHandler changed__field = this.Changed__field;
                while (true)
                {
                    global::System.EventHandler eventHandler = changed__field;
                    global::System.EventHandler eventHandler2 = (global::System.EventHandler)((global::System.EventHandler)((global::System.Delegate.Combine((global::System.Delegate)(eventHandler), (global::System.Delegate)(value)))));
                    ref global::System.EventHandler eventHandler3 = ref this.Changed__field;
                    changed__field = global::System.Threading.Interlocked.CompareExchange<global::System.EventHandler>(ref eventHandler3, eventHandler2, eventHandler);
                    if ((object)(changed__field) == (object)(eventHandler))
                    {
                        return;
                    }
                }
            }
            remove
            {
                global::System.EventHandler changed__field = this.Changed__field;
                while (true)
                {
                    global::System.EventHandler eventHandler = changed__field;
                    global::System.EventHandler eventHandler2 = (global::System.EventHandler)((global::System.EventHandler)((global::System.Delegate.Remove((global::System.Delegate)(eventHandler), (global::System.Delegate)(value)))));
                    ref global::System.EventHandler eventHandler3 = ref this.Changed__field;
                    changed__field = global::System.Threading.Interlocked.CompareExchange<global::System.EventHandler>(ref eventHandler3, eventHandler2, eventHandler);
                    if ((object)(changed__field) == (object)(eventHandler))
                    {
                        return;
                    }
                }
            }
        }
    }

    public unsafe static class Native
    {

        public static int Sum(__arglist)
        {
            global::System.ArgIterator argIterator = new global::System.ArgIterator(__arglist);
            int num = 0;
            while ((argIterator.GetRemainingCount()) > 0)
            {
                num += (__refvalue(argIterator.GetNextArg(), int));
            }
            return num;
        }

        public static int CallVarargs()
        {
            return global::Fixture.Native.Sum(__arglist(1, 2, 3));
        }

        public static int Deref(int x)
        {
            return __refvalue(__makeref(x), int);
        }

        [global::System.Runtime.InteropServices.DllImport("libc", EntryPoint = "strlen", CharSet = global::System.Runtime.InteropServices.CharSet.Ansi, SetLastError = true)]
        public static extern int Length(string text);

        [global::System.Runtime.InteropServices.DllImport("kernel32", EntryPoint = "Beep")]
        public static extern bool Beep(uint frequency, uint duration);
    }

    public unsafe class Outer
    {

        public Outer() : base()
        {
            return;
        }

        public unsafe class Middle<TM>
        {

            public Middle() : base()
            {
                return;
            }

            protected internal unsafe class Inner : global::Fixture.Outer.Middle<TM[]>
            {
                public TM[] Values;

                public Inner() : base()
                {
                    return;
                }
            }
        }
    }
}

internal static class __FathomRuntime
{
    // Keeps field data where a pointer to it stays valid, as data in the image does.
    internal static byte[] Pin(byte[] data)
    {
        global::System.Runtime.InteropServices.GCHandle.Alloc(data, global::System.Runtime.InteropServices.GCHandleType.Pinned);
        return data;
    }

    internal sealed class RawData
    {
        public byte Data;
    }

    // The first byte of an object's data: a fixed statement over it pins the object, as a pinned local holding the object does.
    internal static ref byte PinTarget(object value)
    {
        if (value is null)
        {
            return ref global::System.Runtime.CompilerServices.Unsafe.NullRef<byte>();
        }
        return ref global::System.Runtime.CompilerServices.Unsafe.As<RawData>(value).Data;
    }
}
