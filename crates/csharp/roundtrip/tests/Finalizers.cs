// Round-trip test for finalizers: written as destructors, which add the
// base finalizer call themselves.
using System;
public class Resource
{
    public static int Finalized;
    private bool disposed;
    ~Resource()
    {
        if (!disposed) Finalized++;
    }
    public void Dispose() { disposed = true; GC.SuppressFinalize(this); }
}
public class Derived : Resource
{
    public static int Count;
    ~Derived() { Count++; }
}
public class EarlyExit : Resource
{
    public static int Seen;
    private int mode;
    public EarlyExit(int mode) { this.mode = mode; }
    ~EarlyExit()
    {
        if (mode == 0)
            return;
        try { Seen += mode; }
        catch (InvalidOperationException) { Seen = -1; }
    }
}

public static class Program
{
    static void Make() { new Resource(); new Derived(); var r = new Resource(); r.Dispose(); new EarlyExit(0); new EarlyExit(5); }
    public static int Main()
    {
        Make();
        GC.Collect(); GC.WaitForPendingFinalizers(); GC.Collect(); GC.WaitForPendingFinalizers();
        Console.WriteLine(Resource.Finalized + " " + Derived.Count + " " + EarlyExit.Seen);
        return 0;
    }
}
