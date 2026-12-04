using System;
using System.Runtime.CompilerServices;

// The result of an interface getter passed on to a static method of a
// class with a static constructor, so its class is initialised between the
// two calls: the shape of Color Grass's CollectionPlayerRowIllustration.Bind.

public interface ICollection
{
    bool IsEnabled { get; }
    string CollectionId { get; }
    string TokenKey { get; }
}

public class Collection : ICollection
{
    public bool IsEnabled => true;
    public string CollectionId => "spring";
    public string TokenKey => "token";
}

public static class Assets
{
    static readonly string Prefix;

    static Assets()
    {
        Prefix = "asset:";
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public static string Visuals(string collectionId) =>
        string.IsNullOrEmpty(collectionId) ? null : Prefix + collectionId;

    [MethodImpl(MethodImplOptions.NoInlining)]
    public static string TokenSprite(string tokenKey) =>
        string.IsNullOrEmpty(tokenKey) ? null : Prefix + tokenKey + ".png";
}

public static class Program
{
    [MethodImpl(MethodImplOptions.NoInlining)]
    static string Bind(ICollection collection, bool wantToken)
    {
        if (collection == null || !collection.IsEnabled)
            return "-";
        string visuals = Assets.Visuals(collection.CollectionId);
        if (wantToken || visuals == null)
            return visuals + "|" + Assets.TokenSprite(collection.TokenKey);
        return visuals;
    }

    public static void Main()
    {
        Console.WriteLine(Bind(new Collection(), false));
        Console.WriteLine(Bind(new Collection(), true));
        Console.WriteLine(Bind(null, true));
    }
}
