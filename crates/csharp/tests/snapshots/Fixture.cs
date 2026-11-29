// Decompiled by Fathom.
#pragma warning disable


internal unsafe sealed class ___PrivateImplementationDetails_
{
    internal static readonly byte[] A9CE213E0C75B432A9E5C166E4F38E661EC95A3370CD111C72688ECB4B503205__data = global::__FathomRuntime.Pin(new byte[] { 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17 });

    [global::System.Runtime.InteropServices.StructLayout(global::System.Runtime.InteropServices.LayoutKind.Explicit, Pack = 1, Size = 17)]
    internal unsafe struct ____StaticArrayInitTypeSize_17
    {
    }
}

namespace Fixture
{

    public unsafe sealed class NoteAttribute : global::System.Attribute
    {
        private string ___Text_k__BackingField;
        public global::Fixture.Kind Named;

        public NoteAttribute(string text, int level, global::System.Type type, params object[] extra) : base()
        {
            this.___Text_k__BackingField = text;
            return;
        }

        public string Text
        {
            get
            {
                return this.___Text_k__BackingField;
            }
        }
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

    public unsafe class Square<T> : global::Fixture.IShape<double>, global::System.IDisposable
        where T : class, new()
    {
        public const double Pi = unchecked((double)((3.14159d)));
        public const string Name = "sq\"uare\u000a";
        public const long Big = unchecked((long)((-9000000000L)));
        public static byte[] Table;
        private double _side;
        private T _tag;
        private int[,] _grid;
        private global::System.Collections.Generic.List<global::System.Collections.Generic.KeyValuePair<string, T[]>>[] _jagged;
        private global::System.EventHandler Changed__field;

        static Square()
        {
            byte[] v1 = new byte[17];
            global::System.Buffer.BlockCopy(new byte[] { 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17 }, 0, v1, 0, 17);
            global::Fixture.Square<T>.Table = v1;
            global::System.Console.WriteLine("cctor");
            return;
        }

        public void Scale<U>(U factor) where U : global::System.IComparable<U>
        {
            U l0 = default;
            U l1 = default;
            ref U s12_0 = ref global::System.Runtime.CompilerServices.Unsafe.NullRef<U>();
            ref U s1a_0 = ref global::System.Runtime.CompilerServices.Unsafe.NullRef<U>();
            global::System.EventHandler s50_0 = default;
            global::System.EventHandler s52_0 = default;
            l0 = default(U);
            if ((object)((object)(l0)) != null)
            {
                s1a_0 = ref factor;
            }
            else
            {
                s12_0 = ref factor;
                l0 = s12_0;
                s1a_0 = ref l0;
            }
            if (!((s1a_0.CompareTo(default(U))) <= 0))
            {
                this._side = unchecked(this._side * 2.5d);
            }
            global::System.EventHandler v18 = this.Changed__field;
            if ((object)(v18) != null)
            {
                s52_0 = v18;
                ((global::System.EventHandler)(s52_0)).Invoke((object)(this), global::System.EventArgs.Empty);
                return;
            }
            s50_0 = v18;
            return;
        }

        void global::System.IDisposable.Dispose()
        {
            return;
        }

        public ref int Cell(int x, int y)
        {
            return ref this._grid[x, y];
        }

        public static int Classify(int value, ref long total, out string label, ref global::Fixture.Overlay overlay)
        {
            ref string s49_0 = ref global::System.Runtime.CompilerServices.Unsafe.NullRef<string>();
            ref string s50_0 = ref global::System.Runtime.CompilerServices.Unsafe.NullRef<string>();
            ref string s55_0 = ref global::System.Runtime.CompilerServices.Unsafe.NullRef<string>();
            string s55_1 = default;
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
                if (unchecked((uint)(unchecked(value - 1))) <= unchecked((uint)(1)))
                {
                    label = "small";
                    goto L_0056;
                }
            }
            ref string v21 = ref label;
            if (value < 0)
            {
                s50_0 = ref v21;
                string v27 = "negative";
                s55_0 = ref s50_0;
                s55_1 = v27;
            }
            else
            {
                s49_0 = ref v21;
                string v25 = "other";
                s55_0 = ref s49_0;
                s55_1 = v25;
            }
            s55_0 = s55_1;
            L_0056: ;
            total = unchecked(total + (unchecked(overlay.Whole + (unchecked((unchecked((long)value)) * (unchecked((long)(unchecked((ulong)unchecked((uint)((-1294967296))))))))))));
            return label.get_Length();
        }

        public static string Dense(int day)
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
            }
            return "sat";
        }

        public static string Guard(global::System.Func<int> work)
        {
            int l0 = default;
            string l1 = default;
            object s11_0 = default;
            global::System.InvalidOperationException s19_0 = default;
            global::System.InvalidOperationException s1d_0 = default;
            int s2d_0 = default;
            object s2f_0 = default;
            global::System.Exception s38_0 = default;
            try
            {
                try
                {
                    l0 = work.Invoke();
                    l1 = l0.ToString();
                }
                catch (global::System.Exception e2) when (__filter1(e2))
                {
                    s2f_0 = e2;
                    l1 = "filtered";
                }
                catch (global::System.Exception e3)
                {
                    s38_0 = e3;
                    l1 = "caught";
                }
            }
            finally
            {
                global::System.Console.WriteLine("finally");
            }
            return l1;

            bool __filter1(object exception)
            {
                s11_0 = exception;
                object v5 = (s11_0 is global::System.InvalidOperationException t1 ? (object)t1 : null);
                if ((object)(v5) != null)
                {
                    s1d_0 = (global::System.InvalidOperationException)(v5);
                    bool v14 = (unchecked((uint)((((((((global::System.Exception)((object)(s1d_0))).get_Message()).get_Length()) > 3)) ? 1 : 0))) > unchecked((uint)(0)));
                    s2d_0 = (v14 ? 1 : 0);
                }
                else
                {
                    s19_0 = (global::System.InvalidOperationException)(v5);
                    s2d_0 = 0;
                }
                return (s2d_0 != 0);
            }
        }

        public static global::System.Collections.Generic.IEnumerable<int> Count(int limit)
        {
            global::Fixture.Square<T>.___Count_d__25 v1 = new global::Fixture.Square<T>.___Count_d__25((-2));
            v1.____3__limit = limit;
            return (global::System.Collections.Generic.IEnumerable<int>)(v1);
        }

        public static global::System.Threading.Tasks.Task<int> LaterAsync(int x)
        {
            global::Fixture.Square<T>.___LaterAsync_d__26 l0 = default;
            l0.____t__builder = global::System.Runtime.CompilerServices.AsyncTaskMethodBuilder<int>.Create();
            l0.x = x;
            l0.____1__state = (-1);
            l0.____t__builder.Start<global::Fixture.Square<T>.___LaterAsync_d__26>(ref l0);
            return l0.____t__builder.get_Task();
        }

        public static global::System.Func<int, int> Adder(int bias)
        {
            global::Fixture.Square<T>.____c__DisplayClass27_0 v0 = new global::Fixture.Square<T>.____c__DisplayClass27_0();
            v0.bias = bias;
            return new global::System.Func<int, int>(((global::Fixture.Square<T>.____c__DisplayClass27_0)(v0)).___Adder_b__0);
        }

        public static int Pointers(int* p, global::Fixture.Buffer* b, void** slots)
        {
            int* l0 = default;
            int[] l1 = default;
            int[] s1c_0 = default;
            int[] v1 = new int[1];
            v1[0] = unchecked(((*(int*)(p))) + (unchecked((int)(global::System.Runtime.CompilerServices.Unsafe.AddByteOffset<byte>(ref (*(global::Fixture.Buffer*)(b)).Bytes.FixedElementField, unchecked((nint)(3)))))));
            l1 = v1;
            s1c_0 = (int[])(v1);
            fixed (byte* __pin0 = &global::__FathomRuntime.PinTarget(l1))
            {
                if ((object)(s1c_0) != null)
                {
                    if ((unchecked((int)(unchecked((nint)(l1.Length))))) != 0)
                    {
                        l0 = (int*)(unchecked((nuint)(((nint)global::System.Runtime.CompilerServices.Unsafe.AsPointer<int>(ref l1[0])))));
                        goto L_0031;
                    }
                }
                l0 = (int*)(unchecked((nuint)unchecked((uint)(0))));
                L_0031: ;
                return unchecked(((*(int*)(l0))) + (unchecked((int)(unchecked((long)(unchecked((ulong)unchecked((nuint)((*(nint*)(unchecked(((nint)(slots)) + (unchecked((nint)(sizeof(void*))))))))))))))));
            }
        }

        public static T2 Make<T1, T2>(T1 a) where T2 : new()
        {
            return global::System.Activator.CreateInstance<T2>();
        }

        public static object Generic()
        {
            return (object)(global::Fixture.Square<T>.Make<string, global::System.Collections.Generic.List<int>>("x"));
        }

        public static float Floats(double d)
        {
            return unchecked((unchecked((unchecked((float)d)) * 1.5f)) + 3.1415927f);
        }

        public static global::System.Decimal Money([global::System.Runtime.InteropServices.Optional, global::System.Runtime.InteropServices.DefaultParameterValue((int)((5)))] int count, [global::System.Runtime.InteropServices.Optional] global::System.Decimal price)
        {
            return global::System.Decimal.op_Multiply(global::System.Decimal.op_Implicit(count), price);
        }

        public Square() : base()
        {
            this._tag = global::System.Activator.CreateInstance<T>();
            this._grid = new int[3, 4];
            return;
        }

        public double Area
        {
            get
            {
                return unchecked(this._side * this._side);
            }
        }

        double global::Fixture.IShape<double>.Area
        {
            get
            {
                return (-1.0d);
            }
        }

        public T this[int index, string key]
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

        public event global::System.EventHandler Changed
        {
            add
            {
                global::System.EventHandler l0 = default;
                global::System.EventHandler l1 = default;
                global::System.EventHandler l2 = default;
                l0 = this.Changed__field;
                while (true)
                {
                    l1 = l0;
                    l2 = (global::System.EventHandler)((global::System.EventHandler)((global::System.Delegate.Combine((global::System.Delegate)(l1), (global::System.Delegate)(value)))));
                    ref global::System.EventHandler v8 = ref this.Changed__field;
                    l0 = global::System.Threading.Interlocked.CompareExchange<global::System.EventHandler>(ref v8, l2, l1);
                    if (!((object)(l0) != (object)(l1)))
                    {
                        return;
                    }
                }
            }
            remove
            {
                global::System.EventHandler l0 = default;
                global::System.EventHandler l1 = default;
                global::System.EventHandler l2 = default;
                l0 = this.Changed__field;
                while (true)
                {
                    l1 = l0;
                    l2 = (global::System.EventHandler)((global::System.EventHandler)((global::System.Delegate.Remove((global::System.Delegate)(l1), (global::System.Delegate)(value)))));
                    ref global::System.EventHandler v8 = ref this.Changed__field;
                    l0 = global::System.Threading.Interlocked.CompareExchange<global::System.EventHandler>(ref v8, l2, l1);
                    if (!((object)(l0) != (object)(l1)))
                    {
                        return;
                    }
                }
            }
        }

        private unsafe sealed class ____c__DisplayClass27_0
        {
            public int bias;

            public ____c__DisplayClass27_0() : base()
            {
                return;
            }

            internal int ___Adder_b__0(int n)
            {
                return unchecked(n + this.bias);
            }
        }

        private unsafe sealed class ___Count_d__25 : global::System.Collections.Generic.IEnumerable<int>, global::System.Collections.IEnumerable, global::System.Collections.Generic.IEnumerator<int>, global::System.Collections.IEnumerator, global::System.IDisposable
        {
            private int ____1__state;
            private int ____2__current;
            private int ____l__initialThreadId;
            private int limit;
            public int ____3__limit;
            private int ___i_5__2;

            public ___Count_d__25(int ____1__state) : base()
            {
                this.____1__state = ____1__state;
                this.____l__initialThreadId = global::System.Environment.get_CurrentManagedThreadId();
                return;
            }

            void global::System.IDisposable.Dispose()
            {
                this.____1__state = (-2);
                return;
            }

            bool global::System.Collections.IEnumerator.MoveNext()
            {
                int l0 = default;
                int l1 = default;
                l0 = this.____1__state;
                if (!(l0 != 0))
                {
                    this.____1__state = (-1);
                    this.___i_5__2 = 0;
                }
                else
                {
                    if (!(l0 == 1))
                    {
                        return false;
                    }
                    this.____1__state = (-1);
                    l1 = this.___i_5__2;
                    this.___i_5__2 = unchecked(l1 + 1);
                }
                if (this.___i_5__2 < this.limit)
                {
                    this.____2__current = unchecked(this.___i_5__2 * this.___i_5__2);
                    this.____1__state = 1;
                    return true;
                }
                return false;
            }

            void global::System.Collections.IEnumerator.Reset()
            {
                throw (new global::System.NotSupportedException());
            }

            global::System.Collections.Generic.IEnumerator<int> global::System.Collections.Generic.IEnumerable<int>.GetEnumerator()
            {
                global::Fixture.Square<T>.___Count_d__25 l0 = default;
                if (!(unchecked((uint)(this.____1__state)) != unchecked((uint)((-2)))))
                {
                    if (!(unchecked((uint)(this.____l__initialThreadId)) != unchecked((uint)(global::System.Environment.get_CurrentManagedThreadId()))))
                    {
                        this.____1__state = 0;
                        l0 = this;
                        goto L_0029;
                    }
                }
                l0 = new global::Fixture.Square<T>.___Count_d__25(0);
                L_0029: ;
                l0.limit = this.____3__limit;
                return (global::System.Collections.Generic.IEnumerator<int>)(l0);
            }

            global::System.Collections.IEnumerator global::System.Collections.IEnumerable.GetEnumerator()
            {
                return (global::System.Collections.IEnumerator)(((global::System.Collections.Generic.IEnumerable<int>)(this)).GetEnumerator());
            }

            int global::System.Collections.Generic.IEnumerator<int>.Current
            {
                get
                {
                    return this.____2__current;
                }
            }

            object global::System.Collections.IEnumerator.Current
            {
                get
                {
                    return (object)(this.____2__current);
                }
            }
        }

        private unsafe struct ___LaterAsync_d__26 : global::System.Runtime.CompilerServices.IAsyncStateMachine
        {
            public int ____1__state;
            public global::System.Runtime.CompilerServices.AsyncTaskMethodBuilder<int> ____t__builder;
            public int x;
            private global::System.Runtime.CompilerServices.YieldAwaitable.YieldAwaiter ____u__1;

            void global::System.Runtime.CompilerServices.IAsyncStateMachine.MoveNext()
            {
                int l0 = default;
                int l1 = default;
                global::System.Runtime.CompilerServices.YieldAwaitable.YieldAwaiter l2 = default;
                global::System.Runtime.CompilerServices.YieldAwaitable l3 = default;
                global::System.Exception l4 = default;
                global::System.Exception s6f_0 = default;
                l0 = this.____1__state;
                try
                {
                    if (!(l0 != 0))
                    {
                        l2 = this.____u__1;
                        this.____u__1 = default(global::System.Runtime.CompilerServices.YieldAwaitable.YieldAwaiter);
                        ref global::Fixture.Square<T>.___LaterAsync_d__26 v20 = ref this;
                        l0 = (-1);
                        v20.____1__state = (-1);
                    }
                    else
                    {
                        l3 = global::System.Threading.Tasks.Task.Yield();
                        l2 = l3.GetAwaiter();
                        if (!(l2.get_IsCompleted()))
                        {
                            ref global::Fixture.Square<T>.___LaterAsync_d__26 v8 = ref this;
                            l0 = 0;
                            v8.____1__state = 0;
                            this.____u__1 = l2;
                            this.____t__builder.AwaitUnsafeOnCompleted<global::System.Runtime.CompilerServices.YieldAwaitable.YieldAwaiter, global::Fixture.Square<T>.___LaterAsync_d__26>(ref l2, ref this);
                            goto L_009c;
                        }
                    }
                    l2.GetResult();
                    l1 = unchecked(this.x + 1);
                }
                catch (global::System.Exception e1)
                {
                    s6f_0 = e1;
                    l4 = (global::System.Exception)(s6f_0);
                    this.____1__state = (-2);
                    this.____t__builder.SetException(l4);
                    goto L_009c;
                }
                this.____1__state = (-2);
                this.____t__builder.SetResult(l1);
                L_009c: ;
                return;
            }

            void global::System.Runtime.CompilerServices.IAsyncStateMachine.SetStateMachine(global::System.Runtime.CompilerServices.IAsyncStateMachine stateMachine)
            {
                this.____t__builder.SetStateMachine(stateMachine);
                return;
            }
        }
    }

    public unsafe static class Native
    {

        public static int Sum(__arglist)
        {
            global::System.ArgIterator l0 = default;
            int l1 = default;
            l0 = new global::System.ArgIterator(__arglist);
            l1 = 0;
            while ((l0.GetRemainingCount()) > 0)
            {
                l1 = unchecked(l1 + (__refvalue(l0.GetNextArg(), int)));
            }
            return l1;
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
