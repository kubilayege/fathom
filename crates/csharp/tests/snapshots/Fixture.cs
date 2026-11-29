// Decompiled by Fathom.
#pragma warning disable


internal unsafe sealed class ___PrivateImplementationDetails_
{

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
            L_0000: ;
            this.___Text_k__BackingField = text;
            return;
        }

        public string Text
        {
            get
            {
                L_0000: ;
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
            L_0000: ;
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
            L_0000: ;
            l0 = default(U);
            if ((object)((object)(l0)) != null)
            {
                s1a_0 = ref factor;
                goto L_001a;
            }
            s12_0 = ref factor;
            goto L_0012;
            L_0012: ;
            l0 = s12_0;
            s1a_0 = ref l0;
            goto L_001a;
            L_001a: ;
            if ((s1a_0.CompareTo(default(U))) <= 0)
            {
                goto L_0047;
            }
            goto L_0031;
            L_0031: ;
            this._side = unchecked(this._side * 2.5d);
            goto L_0047;
            L_0047: ;
            global::System.EventHandler v18 = this.Changed__field;
            if ((object)(v18) != null)
            {
                s52_0 = v18;
                goto L_0052;
            }
            s50_0 = v18;
            goto L_0050;
            L_0050: ;
            return;
            L_0052: ;
            ((global::System.EventHandler)(s52_0)).Invoke((object)(this), global::System.EventArgs.Empty);
            return;
        }

        void global::System.IDisposable.Dispose()
        {
            L_0000: ;
            return;
        }

        public ref int Cell(int x, int y)
        {
            L_0000: ;
            return ref this._grid[x, y];
        }

        public static int Classify(int value, ref long total, out string label, ref global::Fixture.Overlay overlay)
        {
            ref string s49_0 = ref global::System.Runtime.CompilerServices.Unsafe.NullRef<string>();
            ref string s50_0 = ref global::System.Runtime.CompilerServices.Unsafe.NullRef<string>();
            ref string s55_0 = ref global::System.Runtime.CompilerServices.Unsafe.NullRef<string>();
            string s55_1 = default;
            global::System.Runtime.CompilerServices.Unsafe.SkipInit(out label);
            L_0000: ;
            label = (string)null;
            if (value > 2)
            {
                goto L_0012;
            }
            goto L_0007;
            L_0007: ;
            if (!(value != 0))
            {
                goto L_0020;
            }
            goto L_000a;
            L_000a: ;
            if (unchecked((uint)(unchecked(value - 1))) <= unchecked((uint)(1)))
            {
                goto L_0029;
            }
            goto L_0010;
            L_0010: ;
            goto L_0044;
            L_0012: ;
            if (value == 7)
            {
                goto L_0032;
            }
            goto L_0016;
            L_0016: ;
            if (value == 1000)
            {
                goto L_003b;
            }
            goto L_001e;
            L_001e: ;
            goto L_0044;
            L_0020: ;
            label = "zero";
            goto L_0056;
            L_0029: ;
            label = "small";
            goto L_0056;
            L_0032: ;
            label = "seven";
            goto L_0056;
            L_003b: ;
            label = "big";
            goto L_0056;
            L_0044: ;
            ref string v21 = ref label;
            if (value < 0)
            {
                s50_0 = ref v21;
                goto L_0050;
            }
            s49_0 = ref v21;
            goto L_0049;
            L_0049: ;
            string v25 = "other";
            s55_0 = ref s49_0;
            s55_1 = v25;
            goto L_0055;
            L_0050: ;
            string v27 = "negative";
            s55_0 = ref s50_0;
            s55_1 = v27;
            goto L_0055;
            L_0055: ;
            s55_0 = s55_1;
            goto L_0056;
            L_0056: ;
            total = unchecked(total + (unchecked(overlay.Whole + (unchecked((unchecked((long)value)) * (unchecked((long)(unchecked((ulong)unchecked((uint)((-1294967296))))))))))));
            return label.get_Length();
        }

        public static string Dense(int day)
        {
            L_0000: ;
            switch (day)
            {
                case 0:
                    goto L_0020;
                case 1:
                    goto L_0026;
                case 2:
                    goto L_002c;
                case 3:
                    goto L_0032;
                case 4:
                    goto L_0038;
                case 5:
                    goto L_003e;
            }
            goto L_001e;
            L_001e: ;
            goto L_0044;
            L_0020: ;
            return "sun";
            L_0026: ;
            return "mon";
            L_002c: ;
            return "tue";
            L_0032: ;
            return "wed";
            L_0038: ;
            return "thu";
            L_003e: ;
            return "fri";
            L_0044: ;
            return "sat";
        }

        public static string Guard(global::System.Func<int> work)
        {
            throw null; // fathom: unsupported: exception filter
        }

        public static global::System.Collections.Generic.IEnumerable<int> Count(int limit)
        {
            L_0000: ;
            global::Fixture.Square<T>.___Count_d__25 v1 = new global::Fixture.Square<T>.___Count_d__25((-2));
            v1.____3__limit = limit;
            return (global::System.Collections.Generic.IEnumerable<int>)(v1);
        }

        public static global::System.Threading.Tasks.Task<int> LaterAsync(int x)
        {
            global::Fixture.Square<T>.___LaterAsync_d__26 l0 = default;
            L_0000: ;
            l0.____t__builder = global::System.Runtime.CompilerServices.AsyncTaskMethodBuilder<int>.Create();
            l0.x = x;
            l0.____1__state = (-1);
            l0.____t__builder.Start<global::Fixture.Square<T>.___LaterAsync_d__26>(ref l0);
            return l0.____t__builder.get_Task();
        }

        public static global::System.Func<int, int> Adder(int bias)
        {
            L_0000: ;
            global::Fixture.Square<T>.____c__DisplayClass27_0 v0 = new global::Fixture.Square<T>.____c__DisplayClass27_0();
            v0.bias = bias;
            return new global::System.Func<int, int>(((global::Fixture.Square<T>.____c__DisplayClass27_0)(v0)).___Adder_b__0);
        }

        public static int Pointers(int* p, global::Fixture.Buffer* b, void** slots)
        {
            throw null; // fathom: unsupported: pinned local
        }

        public static T2 Make<T1, T2>(T1 a) where T2 : new()
        {
            L_0000: ;
            return global::System.Activator.CreateInstance<T2>();
        }

        public static object Generic()
        {
            L_0000: ;
            return (object)(global::Fixture.Square<T>.Make<string, global::System.Collections.Generic.List<int>>("x"));
        }

        public static float Floats(double d)
        {
            L_0000: ;
            return unchecked((unchecked((unchecked((float)d)) * 1.5f)) + 3.1415927f);
        }

        public static global::System.Decimal Money([global::System.Runtime.InteropServices.Optional, global::System.Runtime.InteropServices.DefaultParameterValue((int)((5)))] int count, [global::System.Runtime.InteropServices.Optional] global::System.Decimal price)
        {
            L_0000: ;
            return global::System.Decimal.op_Multiply(global::System.Decimal.op_Implicit(count), price);
        }

        public Square() : base()
        {
            L_0000: ;
            this._tag = global::System.Activator.CreateInstance<T>();
            this._grid = new int[3, 4];
            return;
        }

        public double Area
        {
            get
            {
                L_0000: ;
                return unchecked(this._side * this._side);
            }
        }

        double global::Fixture.IShape<double>.Area
        {
            get
            {
                L_0000: ;
                return (-1.0d);
            }
        }

        public T this[int index, string key]
        {
            get
            {
                L_0000: ;
                return this._tag;
            }
            set
            {
                L_0000: ;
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
                L_0000: ;
                l0 = this.Changed__field;
                goto L_0007;
                L_0007: ;
                l1 = l0;
                l2 = (global::System.EventHandler)((global::System.EventHandler)((global::System.Delegate.Combine((global::System.Delegate)(l1), (global::System.Delegate)(value)))));
                ref global::System.EventHandler v8 = ref this.Changed__field;
                l0 = global::System.Threading.Interlocked.CompareExchange<global::System.EventHandler>(ref v8, l2, l1);
                if ((object)(l0) != (object)(l1))
                {
                    goto L_0007;
                }
                goto L_0028;
                L_0028: ;
                return;
            }
            remove
            {
                global::System.EventHandler l0 = default;
                global::System.EventHandler l1 = default;
                global::System.EventHandler l2 = default;
                L_0000: ;
                l0 = this.Changed__field;
                goto L_0007;
                L_0007: ;
                l1 = l0;
                l2 = (global::System.EventHandler)((global::System.EventHandler)((global::System.Delegate.Remove((global::System.Delegate)(l1), (global::System.Delegate)(value)))));
                ref global::System.EventHandler v8 = ref this.Changed__field;
                l0 = global::System.Threading.Interlocked.CompareExchange<global::System.EventHandler>(ref v8, l2, l1);
                if ((object)(l0) != (object)(l1))
                {
                    goto L_0007;
                }
                goto L_0028;
                L_0028: ;
                return;
            }
        }

        private unsafe sealed class ____c__DisplayClass27_0
        {
            public int bias;

            public ____c__DisplayClass27_0() : base()
            {
                L_0000: ;
                return;
            }

            internal int ___Adder_b__0(int n)
            {
                L_0000: ;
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
                L_0000: ;
                this.____1__state = ____1__state;
                this.____l__initialThreadId = global::System.Environment.get_CurrentManagedThreadId();
                return;
            }

            void global::System.IDisposable.Dispose()
            {
                L_0000: ;
                this.____1__state = (-2);
                return;
            }

            bool global::System.Collections.IEnumerator.MoveNext()
            {
                int l0 = default;
                int l1 = default;
                L_0000: ;
                l0 = this.____1__state;
                if (!(l0 != 0))
                {
                    goto L_0010;
                }
                goto L_000a;
                L_000a: ;
                if (l0 == 1)
                {
                    goto L_003c;
                }
                goto L_000e;
                L_000e: ;
                return (0 != 0);
                L_0010: ;
                this.____1__state = (-1);
                this.___i_5__2 = 0;
                goto L_0053;
                L_0020: ;
                this.____2__current = unchecked(this.___i_5__2 * this.___i_5__2);
                this.____1__state = 1;
                return (1 != 0);
                L_003c: ;
                this.____1__state = (-1);
                l1 = this.___i_5__2;
                this.___i_5__2 = unchecked(l1 + 1);
                goto L_0053;
                L_0053: ;
                if (this.___i_5__2 < this.limit)
                {
                    goto L_0020;
                }
                goto L_0061;
                L_0061: ;
                return (0 != 0);
            }

            void global::System.Collections.IEnumerator.Reset()
            {
                L_0000: ;
                throw (new global::System.NotSupportedException());
            }

            global::System.Collections.Generic.IEnumerator<int> global::System.Collections.Generic.IEnumerable<int>.GetEnumerator()
            {
                global::Fixture.Square<T>.___Count_d__25 l0 = default;
                L_0000: ;
                if (unchecked((uint)(this.____1__state)) != unchecked((uint)((-2))))
                {
                    goto L_0022;
                }
                goto L_000a;
                L_000a: ;
                if (unchecked((uint)(this.____l__initialThreadId)) != unchecked((uint)(global::System.Environment.get_CurrentManagedThreadId())))
                {
                    goto L_0022;
                }
                goto L_0017;
                L_0017: ;
                this.____1__state = 0;
                l0 = this;
                goto L_0029;
                L_0022: ;
                l0 = new global::Fixture.Square<T>.___Count_d__25(0);
                goto L_0029;
                L_0029: ;
                l0.limit = this.____3__limit;
                return (global::System.Collections.Generic.IEnumerator<int>)(l0);
            }

            global::System.Collections.IEnumerator global::System.Collections.IEnumerable.GetEnumerator()
            {
                L_0000: ;
                return (global::System.Collections.IEnumerator)(((global::System.Collections.Generic.IEnumerable<int>)(this)).GetEnumerator());
            }

            int global::System.Collections.Generic.IEnumerator<int>.Current
            {
                get
                {
                    L_0000: ;
                    return this.____2__current;
                }
            }

            object global::System.Collections.IEnumerator.Current
            {
                get
                {
                    L_0000: ;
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
                L_0000: ;
                l0 = this.____1__state;
                goto L_0007_r0;
                L_0007_r0: ;
                try
                {
                    L_0007: ;
                    if (!(l0 != 0))
                    {
                        goto L_0041;
                    }
                    goto L_000a;
                    L_000a: ;
                    l3 = global::System.Threading.Tasks.Task.Yield();
                    l2 = l3.GetAwaiter();
                    if ((l2.get_IsCompleted()))
                    {
                        goto L_005d;
                    }
                    goto L_0021;
                    L_0021: ;
                    ref global::Fixture.Square<T>.___LaterAsync_d__26 v8 = ref this;
                    l0 = 0;
                    v8.____1__state = 0;
                    this.____u__1 = l2;
                    this.____t__builder.AwaitUnsafeOnCompleted<global::System.Runtime.CompilerServices.YieldAwaitable.YieldAwaiter, global::Fixture.Square<T>.___LaterAsync_d__26>(ref l2, ref this);
                    goto L_009c;
                    L_0041: ;
                    l2 = this.____u__1;
                    this.____u__1 = default(global::System.Runtime.CompilerServices.YieldAwaitable.YieldAwaiter);
                    ref global::Fixture.Square<T>.___LaterAsync_d__26 v20 = ref this;
                    l0 = (-1);
                    v20.____1__state = (-1);
                    goto L_005d;
                    L_005d: ;
                    l2.GetResult();
                    l1 = unchecked(this.x + 1);
                    goto L_0088;
                }
                catch (global::System.Exception e1)
                {
                    s6f_0 = e1;
                    L_006f: ;
                    l4 = (global::System.Exception)(s6f_0);
                    this.____1__state = (-2);
                    this.____t__builder.SetException(l4);
                    goto L_009c;
                }
                L_0088: ;
                this.____1__state = (-2);
                this.____t__builder.SetResult(l1);
                goto L_009c;
                L_009c: ;
                return;
            }

            void global::System.Runtime.CompilerServices.IAsyncStateMachine.SetStateMachine(global::System.Runtime.CompilerServices.IAsyncStateMachine stateMachine)
            {
                L_0000: ;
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
            L_0000: ;
            l0 = new global::System.ArgIterator(__arglist);
            l1 = 0;
            goto L_001d;
            L_000d: ;
            l1 = unchecked(l1 + (__refvalue(l0.GetNextArg(), int)));
            goto L_001d;
            L_001d: ;
            if ((l0.GetRemainingCount()) > 0)
            {
                goto L_000d;
            }
            goto L_0027;
            L_0027: ;
            return l1;
        }

        public static int CallVarargs()
        {
            L_0000: ;
            return global::Fixture.Native.Sum(__arglist(1, 2, 3));
        }

        public static int Deref(int x)
        {
            L_0000: ;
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
            L_0000: ;
            return;
        }

        public unsafe class Middle<TM>
        {

            public Middle() : base()
            {
                L_0000: ;
                return;
            }

            protected internal unsafe class Inner : global::Fixture.Outer.Middle<TM[]>
            {
                public TM[] Values;

                public Inner() : base()
                {
                    L_0000: ;
                    return;
                }
            }
        }
    }
}
