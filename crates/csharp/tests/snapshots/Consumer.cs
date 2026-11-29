// Decompiled by Fathom.
#pragma warning disable

namespace Consumer
{

    public unsafe class Deeper : global::Fixture.Outer.Middle<int>
    {
        protected global::Fixture.Outer.Middle<int>.Inner Deep = new global::Fixture.Outer.Middle<int>.Inner();

        public int Size()
        {
            return this.Deep.Values.Length;
        }

        public Deeper() : base()
        {
            return;
        }
    }

    public unsafe class Uses : global::Fixture.Square<global::Consumer.Uses>
    {
        public global::Fixture.Kind Role = ((global::Fixture.Kind)2);
        public global::Fixture.Overlay Layout;

        public int Promote(global::Fixture.Kind extra)
        {
            this.Role = (global::Fixture.Kind)((((int)(this.Role)) | ((int)(extra))));
            return ((int)(this.Role)) + this.Layout.Low;
        }

        public static string Run(global::Consumer.Uses target, global::System.Func<int> work)
        {
            long num = 0L;
            int num2 = global::Fixture.Square<global::Consumer.Uses>.Classify(3, ref num, out string text, ref target.Layout);
            target.Scale<double>(2.0d);
            global::System.EventHandler eventHandler = new global::System.EventHandler((object sender, global::System.EventArgs args) =>
        {
            return;
        });
            global::Consumer.Uses uses = target;
            object obj = (object)(eventHandler);
            uses.Changed += (global::System.EventHandler)(obj);
            double num3 = (((global::Fixture.IShape<double>)(target)).Area) + target.Area;
            global::Consumer.Uses uses2 = global::Fixture.Square<global::Consumer.Uses>.Make<string, global::Consumer.Uses>("x");
            string[] array = new string[7];
            array[0] = text;
            array[1] = num2.ToString();
            array[2] = num3.ToString();
            array[3] = global::Fixture.Square<global::Consumer.Uses>.Guard(work);
            int length = (global::Fixture.Square<global::Consumer.Uses>.Table).Length;
            array[4] = length.ToString();
            length = (new global::Consumer.Deeper()).Size();
            array[5] = length.ToString();
            array[6] = uses2.Role.ToString();
            return string.Concat(array);
        }

        public static int Count()
        {
            return (global::Fixture.Native.Deref(5)) + (global::Fixture.Native.CallVarargs());
        }

        public Uses() : base()
        {
            return;
        }
    }
}
