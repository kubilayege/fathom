// Decompiled by Fathom.
#pragma warning disable

namespace Consumer
{

    public unsafe class Deeper : global::Fixture.Outer.Middle<int>
    {
        protected global::Fixture.Outer.Middle<int>.Inner Deep = new global::Fixture.Outer.Middle<int>.Inner();

        public int Size()
        {
            return unchecked((int)(unchecked((nint)(this.Deep.Values.Length))));
        }

        public Deeper() : base()
        {
            return;
        }
    }

    public unsafe class Uses : global::Fixture.Square<global::Consumer.Uses>
    {
        public global::Fixture.Kind Role = unchecked((global::Fixture.Kind)(2));
        public global::Fixture.Overlay Layout;

        public int Promote(global::Fixture.Kind extra)
        {
            this.Role = unchecked((global::Fixture.Kind)(unchecked((unchecked((int)(this.Role))) | (unchecked((int)(extra))))));
            return unchecked((unchecked((int)(this.Role))) + this.Layout.Low);
        }

        public static string Run(global::Consumer.Uses target, global::System.Func<int> work)
        {
            long l0 = unchecked((long)0);
            int l1 = global::Fixture.Square<global::Consumer.Uses>.Classify(3, ref l0, out string l2, ref target.Layout);
            target.Scale<double>(2.0d);
            global::System.EventHandler v16 = new global::System.EventHandler((object sender, global::System.EventArgs args) =>
        {
            return;
        });
            global::Consumer.Uses s43_0 = target;
            object s43_1 = (object)(v16);
            s43_0.Changed += (global::System.EventHandler)(s43_1);
            double l3 = unchecked((((global::Fixture.IShape<double>)(target)).Area) + target.Area);
            global::Consumer.Uses l4 = global::Fixture.Square<global::Consumer.Uses>.Make<string, global::Consumer.Uses>("x");
            string[] v27 = new string[7];
            v27[0] = l2;
            v27[1] = l1.ToString();
            v27[2] = l3.ToString();
            v27[3] = global::Fixture.Square<global::Consumer.Uses>.Guard(work);
            int l5 = unchecked((int)(unchecked((nint)((global::Fixture.Square<global::Consumer.Uses>.Table).Length))));
            v27[4] = l5.ToString();
            l5 = (new global::Consumer.Deeper()).Size();
            v27[5] = l5.ToString();
            v27[6] = l4.Role.ToString();
            return string.Concat(v27);
        }

        public static int Count()
        {
            return unchecked((global::Fixture.Native.Deref(5)) + (global::Fixture.Native.CallVarargs()));
        }

        public Uses() : base()
        {
            return;
        }
    }
}
