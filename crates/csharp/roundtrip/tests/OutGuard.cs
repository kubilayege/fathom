// Round-trip test for out variables declared where they are first passed,
// and for parameters named like keywords (`throwInst`) that must not read
// as a jump.
using System;
public class Node
{
    public Node Inner;
    public int Kind;
    public bool Match(out Node a, out Node b) { a = Inner; b = this; return Inner != null; }
}
public class Leaf : Node { }
public static class Program
{
    static bool Guard(Node inst, out Leaf load, out Node throwInst)
    {
        load = null;
        throwInst = null;
        if (!inst.Match(out var x, out var y))
            return false;
        throwInst = y as Leaf;
        if (throwInst == null)
            return false;
        if (!x.Match(out var p, out var q) || q.Kind == 0 || !(p is Leaf leaf))
            return false;
        if (leaf.Kind != 6)
            return false;
        load = leaf;
        return true;
    }
    static int Count(int returnValue)
    {
        returnValue = returnValue * 2;
        if (returnValue > 4)
            returnValue--;
        return returnValue;
    }

    public static int Main()
    {
        var n = new Node { Inner = new Node { Inner = new Leaf { Kind = 6 }, Kind = 1 } };
        Console.WriteLine(Guard(n, out var l, out var o));
        Console.WriteLine(Guard(new Node(), out l, out o));
        int returned = Count(3);
        Console.WriteLine(returned);
        return 0;
    }
}
