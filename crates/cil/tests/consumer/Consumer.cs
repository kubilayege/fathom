// Test input for fathom-cil's universe: every member here reaches into
// Fixture.dll through a TypeRef or MemberRef that must resolve to the right
// definition there.
using System;
using Fixture;

namespace Consumer
{
    public class Deeper : Outer.Middle<int>
    {
        protected Inner Deep = new Inner();

        public int Size() => Deep.Values.Length;
    }

    public class Uses : Square<Uses>
    {
        public Kind Role = Kind.Drone;
        public Overlay Layout;

        public int Promote(Kind extra)
        {
            Role |= extra;
            return (int)Role + Layout.Low;
        }

        public static string Run(Uses target, Func<int> work)
        {
            long total = 0;
            int length = Classify(3, ref total, out string label, in target.Layout);
            target.Scale(2.0);
            target.Changed += (sender, args) => { };
            double area = ((IShape<double>)target).Area + target.Area;
            var made = Make<string, Uses>("x");
            return label + length + area + Guard(work) + Square<Uses>.Table.Length + new Deeper().Size() + made.Role;
        }

        public static int Count() => Native.Deref(5) + Native.CallVarargs();
    }
}
