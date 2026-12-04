using System;
using System.Runtime.CompilerServices;

// A cast whose check IL2CPP inlines (the class hierarchy test) must fail
// before what the code does after it, not at the first use that needs the
// class.

public class Item
{
    public bool IsInitialized;
    public static int Created;

    public virtual void OnCreated(Action<Item> onReturn)
    {
        IsInitialized = true;
        Created++;
        Console.WriteLine("OnCreated " + GetType().Name);
    }
}

public class GamePlayItem : Item
{
    public int Prepared;
}

public class WallItem : GamePlayItem
{
    [MethodImpl(MethodImplOptions.NoInlining)]
    public void Prepare(int x)
    {
        Prepared += x;
        Console.WriteLine("Prepare " + x);
    }
}

public sealed class SealedWall : GamePlayItem
{
    public int Height;
}

public class BoxItem : GamePlayItem
{
}

public static class Program
{
    static int _returned;

    [MethodImpl(MethodImplOptions.NoInlining)]
    static Item MakeWall() => new WallItem();

    [MethodImpl(MethodImplOptions.NoInlining)]
    static Item MakeSealed() => new SealedWall();

    [MethodImpl(MethodImplOptions.NoInlining)]
    static Item MakeBox() => new BoxItem();

    [MethodImpl(MethodImplOptions.NoInlining)]
    static Item GetItem(int kind)
    {
        if (kind == 0)
            return MakeWall();
        if (kind == 1)
            return MakeSealed();
        return MakeBox();
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static void ReturnItem(Item item) => _returned++;

    // The shape of Cat Block Jam's ItemFactory.GenerateInnerWallItem.
    [MethodImpl(MethodImplOptions.NoInlining)]
    static WallItem Generate(int kind)
    {
        WallItem item = (WallItem)GetItem(kind);
        if (!item.IsInitialized)
            item.OnCreated(ReturnItem);
        item.Prepare(kind + 1);
        return item;
    }

    // A sealed class: the test compares the object's class itself.
    [MethodImpl(MethodImplOptions.NoInlining)]
    static int GenerateSealed(int kind)
    {
        SealedWall wall = (SealedWall)GetItem(kind);
        wall.OnCreated(ReturnItem);
        wall.Height = 7;
        return wall.Height;
    }

    // The cast's only effect is the check: what follows reads the base class.
    [MethodImpl(MethodImplOptions.NoInlining)]
    static bool CheckOnly(int kind)
    {
        GamePlayItem item = (WallItem)GetItem(kind);
        return item.IsInitialized;
    }

    // The cast is checked before a loop that may run no times.
    [MethodImpl(MethodImplOptions.NoInlining)]
    static int BeforeLoop(int kind, int count)
    {
        WallItem item = (WallItem)GetItem(kind);
        int total = 0;
        for (int i = 0; i < count; i++)
        {
            item.Prepare(i);
            total += item.Prepared;
        }
        return total;
    }

    static void Run(string name, Func<object> f)
    {
        try
        {
            Console.WriteLine(name + " = " + f());
        }
        catch (InvalidCastException)
        {
            Console.WriteLine(name + " threw InvalidCastException");
        }
        Console.WriteLine("  created " + Item.Created + " returned " + _returned);
    }

    public static void Main()
    {
        for (int kind = 0; kind < 3; kind++)
        {
            int k = kind;
            Run("Generate(" + k + ")", () => Generate(k).Prepared);
            Run("GenerateSealed(" + k + ")", () => GenerateSealed(k));
            Run("CheckOnly(" + k + ")", () => CheckOnly(k));
            Run("BeforeLoop(" + k + ", 0)", () => BeforeLoop(k, 0));
            Run("BeforeLoop(" + k + ", 2)", () => BeforeLoop(k, 2));
        }
    }
}
