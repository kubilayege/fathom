using System;
using System.Runtime.CompilerServices;

// Nested `try`s: a call only the outer `try`'s ranges cover throws to the
// outer handler, also when it sits in a loop with the inner `try` (the
// inner `try`'s blocks reach it, and it reaches them back).

public static class Program
{
    static string log = "";

    [MethodImpl(MethodImplOptions.NoInlining)]
    static void Step(int i, int at)
    {
        log += "s" + i + at + " ";
        if (i == at)
            throw new InvalidOperationException("step " + i);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static void InLoop(int n, int inner, int outer)
    {
        try
        {
            int i = 0;
            do
            {
                try
                {
                    Step(i, inner);
                }
                catch (InvalidOperationException)
                {
                    log += "inner" + i + " ";
                    return;
                }
                Step(i, outer);
                i++;
            } while (i < n);
        }
        catch (Exception e)
        {
            log += "outer " + e.GetType().Name + " ";
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static void Around(int mode)
    {
        try
        {
            Step(1, mode);
            try
            {
                Step(2, mode);
            }
            catch (InvalidOperationException)
            {
                log += "inner ";
            }
            Step(3, mode);
        }
        catch (Exception e)
        {
            log += "outer " + e.GetType().Name + " ";
        }
    }

    public static void Main()
    {
        InLoop(4, 2, 1);
        Console.WriteLine(log); log = "";
        InLoop(4, 1, 3);
        Console.WriteLine(log); log = "";
        InLoop(3, 5, 5);
        Console.WriteLine(log); log = "";
        for (int mode = 0; mode <= 3; mode++)
        {
            Around(mode);
            Console.WriteLine(log); log = "";
        }
    }
}
