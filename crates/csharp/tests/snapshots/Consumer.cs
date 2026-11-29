// Decompiled by Fathom.
#pragma warning disable

namespace Consumer
{

    public unsafe class Deeper : global::Fixture.Outer.Middle<int>
    {
        protected global::Fixture.Outer.Middle<int>.Inner Deep;

        public int Size()
        {
            L_0000: ;
            return unchecked((int)(unchecked((nint)(this.Deep.Values.Length))));
        }

        public Deeper() : base()
        {
            L_0000: ;
            this.Deep = new global::Fixture.Outer.Middle<int>.Inner();
            return;
        }
    }

    public unsafe class Uses : global::Fixture.Square<global::Consumer.Uses>
    {
        public global::Fixture.Kind Role;
        public global::Fixture.Overlay Layout;

        public int Promote(global::Fixture.Kind extra)
        {
            L_0000: ;
            this.Role = unchecked((global::Fixture.Kind)(unchecked((unchecked((int)(this.Role))) | (unchecked((int)(extra))))));
            return unchecked((unchecked((int)(this.Role))) + this.Layout.Low);
        }

        public static string Run(global::Consumer.Uses target, global::System.Func<int> work)
        {
            long l0 = default;
            int l1 = default;
            string l2 = default;
            double l3 = default;
            global::Consumer.Uses l4 = default;
            int l5 = default;
            global::Consumer.Uses s2c_0 = default;
            global::System.EventHandler s2c_1 = default;
            global::Consumer.Uses s43_0 = default;
            object s43_1 = default;
            L_0000: ;
            l0 = unchecked((long)0);
            l1 = global::Fixture.Square<global::Consumer.Uses>.Classify(3, ref l0, out l2, ref target.Layout);
            target.Scale<double>(2.0d);
            global::System.EventHandler v11 = global::Consumer.Uses.____c.____9__3_0;
            if ((object)(v11) != null)
            {
                s43_0 = target;
                s43_1 = (object)(v11);
                goto L_0043;
            }
            s2c_0 = target;
            s2c_1 = v11;
            goto L_002c;
            L_002c: ;
            global::System.EventHandler v16 = new global::System.EventHandler(((global::Consumer.Uses.____c)(global::Consumer.Uses.____c.____9)).___Run_b__3_0);
            global::Consumer.Uses.____c.____9__3_0 = (global::System.EventHandler)(v16);
            s43_0 = s2c_0;
            s43_1 = (object)(v16);
            goto L_0043;
            L_0043: ;
            s43_0.Changed += (global::System.EventHandler)(s43_1);
            l3 = unchecked((((global::Fixture.IShape<double>)(target)).Area) + target.Area);
            l4 = global::Fixture.Square<global::Consumer.Uses>.Make<string, global::Consumer.Uses>("x");
            string[] v27 = new string[7];
            v27[0] = l2;
            v27[1] = l1.ToString();
            v27[2] = l3.ToString();
            v27[3] = global::Fixture.Square<global::Consumer.Uses>.Guard(work);
            l5 = unchecked((int)(unchecked((nint)((global::Fixture.Square<global::Consumer.Uses>.Table).Length))));
            v27[4] = l5.ToString();
            l5 = (new global::Consumer.Deeper()).Size();
            v27[5] = l5.ToString();
            v27[6] = l4.Role.ToString();
            return string.Concat(v27);
        }

        public static int Count()
        {
            L_0000: ;
            return unchecked((global::Fixture.Native.Deref(5)) + (global::Fixture.Native.CallVarargs()));
        }

        public Uses() : base()
        {
            L_0000: ;
            this.Role = unchecked((global::Fixture.Kind)(2));
            return;
        }

        private unsafe sealed class ____c
        {
            public static global::Consumer.Uses.____c ____9;
            public static global::System.EventHandler ____9__3_0;

            static ____c()
            {
                L_0000: ;
                global::Consumer.Uses.____c.____9 = new global::Consumer.Uses.____c();
                return;
            }

            public ____c() : base()
            {
                L_0000: ;
                return;
            }

            internal void ___Run_b__3_0(object sender, global::System.EventArgs args)
            {
                L_0000: ;
                return;
            }
        }
    }
}
