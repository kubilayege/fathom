using System;

unsafe struct PtrBox<T> where T : unmanaged
{
    public T* Items;
    public int Count;
}

unsafe struct Wrapper
{
    public PtrBox<int> Box;

    public Wrapper(PtrBox<int> box)
    {
        this.Box.Items = box.Items;
        this.Box.Count = box.Count;
    }
}

public static class Program
{
    public static unsafe int Main()
    {
        int x = 42;
        var b = new PtrBox<int> { Items = &x, Count = 1 };
        var w = new Wrapper(b);
        Console.WriteLine(*w.Box.Items);
        Console.WriteLine(w.Box.Count);
        return 0;
    }
}
