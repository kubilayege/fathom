// IL2CPP round-trip test: array loops whose field is reloaded every
// iteration (a call or a write barrier in the body), where Clang folds the
// array header into the counter (`i = 4; ldr [arr, i, lsl #3]`) instead of
// adding 0x20 to the address.
using System;
using System.Runtime.CompilerServices;

public class ChainNode
{
    public int Value;

    public ChainNode(int value)
    {
        Value = value;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public void Touch(ChainNode other)
    {
        Value += other == null ? 1 : 2;
    }
}

public class Chain
{
    public ChainNode[] Original;
    public ChainNode[] Nodes;
    public float[] Progress;
    public float[] Viewed;
    public long[] Stamps;

    [MethodImpl(MethodImplOptions.NoInlining)]
    public void ResetLayout()
    {
        if (Original == null)
        {
            return;
        }
        for (int i = 0; i < Original.Length; i++)
        {
            ChainNode node = Original[i];
            if (node != null)
            {
                node.Touch(null);
            }
            Nodes[i] = node;
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public bool SameProgress()
    {
        if (Progress == null || Viewed == null || Progress.Length != Viewed.Length)
        {
            return false;
        }
        for (int i = 0; i < Progress.Length; i++)
        {
            if (Math.Abs(Progress[i] - Viewed[i]) > 1e-6f)
            {
                return false;
            }
        }
        return true;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public int TouchAll()
    {
        int total = 0;
        for (int i = 0; i < Nodes.Length; i++)
        {
            Nodes[i].Touch(Nodes[i]);
            total += Nodes[i].Value;
        }
        return total;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public long StampAll(long start)
    {
        for (int i = 0; i < Stamps.Length; i++)
        {
            Stamps[i] = start + i;
            Nodes[0].Touch(null);
        }
        return Stamps[0] + Stamps[1];
    }
}

public static class Program
{
    public static int Main()
    {
        var c = new Chain();
        c.ResetLayout();
        c.Original = new ChainNode[] { new ChainNode(1), null, new ChainNode(3) };
        c.Nodes = new ChainNode[3];
        c.ResetLayout();
        Console.WriteLine(c.Nodes[0].Value + " " + (c.Nodes[1] == null) + " " + c.Nodes[2].Value);
        c.Nodes[1] = new ChainNode(7);
        Console.WriteLine(c.TouchAll());
        c.Progress = new float[] { 1f, 2f, 3f };
        c.Viewed = new float[] { 1f, 2f, 3f };
        Console.WriteLine(c.SameProgress());
        c.Viewed[2] = 4f;
        Console.WriteLine(c.SameProgress());
        c.Viewed = new float[2];
        Console.WriteLine(c.SameProgress());
        c.Stamps = new long[5];
        Console.WriteLine(c.StampAll(100) + " " + c.Nodes[0].Value);
        return 0;
    }
}
