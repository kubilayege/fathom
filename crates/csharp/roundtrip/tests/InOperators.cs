// Round-trip test for user-defined operators taking `in` parameters:
// C# operator syntax passes the operand without an `in` modifier.
using System;

public readonly struct InPair
{
    public readonly int A;
    public readonly int B;

    public InPair(int a, int b)
    {
        A = a;
        B = b;
    }

    public static bool operator ==(in InPair left, in InPair right)
    {
        return left.A == right.A && left.B == right.B;
    }

    public static bool operator !=(in InPair left, in InPair right)
    {
        return !(left == right);
    }

    public static explicit operator int(in InPair value)
    {
        return value.A * 10 + value.B;
    }

    public override bool Equals(object obj) => obj is InPair other && this == other;
    public override int GetHashCode() => A ^ B;
}

public static class Program
{
    static int Check(in InPair x, in InPair y)
    {
        int sum = (int)x + (int)y;
        return (x == y ? 100 : 0) + (x != y ? 1 : 0) + sum;
    }

    public static int Main()
    {
        var p1 = new InPair(2, 3);
        var p2 = new InPair(2, 3);
        var p3 = new InPair(4, 5);
        Console.WriteLine(Check(in p1, in p2));
        Console.WriteLine(Check(in p1, in p3));
        return 0;
    }
}
