using System;
using System.Runtime.CompilerServices;

// A call right before a `try` stays out of it: its exception goes past the
// handler. The shape of Gift Sort's LocalNotificationDailyEvent
// .AddNewNotification, where the compiler puts the call and the first call
// of the `try` in one block.

public class Content
{
    public string TitleKey;
    public string MessageKey;
}

public static class Program
{
    static int _logged;

    [MethodImpl(MethodImplOptions.NoInlining)]
    static string Localize(string key)
    {
        if (key == null)
            throw new ArgumentException("no key");
        return "L:" + key;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static int Offset(int hours)
    {
        if (hours < 0)
            throw new InvalidOperationException("offset");
        return hours * 3600;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static void Schedule(string title, string message, int at) =>
        Console.WriteLine("schedule " + title + " " + message + " " + at);

    [MethodImpl(MethodImplOptions.NoInlining)]
    static void Add(Content content, int hours)
    {
        string title = Localize(content.TitleKey);
        string message = Localize(content.MessageKey);
        try
        {
            int at = Offset(hours) + 14400;
            Schedule(title, message, at);
        }
        catch (Exception e)
        {
            _logged++;
            Console.WriteLine("logged " + e.Message);
        }
    }

    static void Run(string name, Action a)
    {
        try
        {
            a();
            Console.WriteLine(name + " ok");
        }
        catch (ArgumentException e)
        {
            Console.WriteLine(name + " propagated ArgumentException: " + e.Message);
        }
        catch (NullReferenceException)
        {
            Console.WriteLine(name + " propagated NullReferenceException");
        }
        Console.WriteLine("  logged " + _logged);
    }

    public static void Main()
    {
        Run("Add(ok)", () => Add(new Content { TitleKey = "t", MessageKey = "m" }, 1));
        Run("Add(bad offset)", () => Add(new Content { TitleKey = "t", MessageKey = "m" }, -1));
        Run("Add(no message)", () => Add(new Content { TitleKey = "t", MessageKey = null }, 1));
        Run("Add(null)", () => Add(null, 1));
    }
}
