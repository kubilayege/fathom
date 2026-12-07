using System;
using System.Reflection;

[AttributeUsage(AttributeTargets.ReturnValue | AttributeTargets.GenericParameter)]
public sealed class TagAttribute : Attribute
{
    public string Value { get; }
    public TagAttribute(string value) { Value = value; }
}

[return: Tag("del-ret")]
public delegate T TaggedFunc<[Tag("del-tp")] out T>();

public class Box<[Tag("type-tp")] T>
{
    private T _value;

    public Box(T value)
    {
        _value = value;
    }

    public T Value
    {
        [return: Tag("prop-ret")]
        get { return _value; }
    }

    [return: Tag("method-ret")]
    public U Convert<[Tag("method-tp")] U>(U input)
    {
        return input;
    }
}

public static class Program
{
    private static string TagOf(ICustomAttributeProvider provider)
    {
        var attrs = provider.GetCustomAttributes(typeof(TagAttribute), false);
        return attrs.Length == 1 ? ((TagAttribute)attrs[0]).Value : "none";
    }

    public static void Main()
    {
        var boxType = typeof(Box<>);
        var boxTp = boxType.GetGenericArguments()[0];
        var convert = boxType.GetMethod("Convert");
        var convertTp = convert.GetGenericArguments()[0];
        var propGet = boxType.GetProperty("Value").GetGetMethod();
        var delType = typeof(TaggedFunc<>);
        var delTp = delType.GetGenericArguments()[0];
        var delInvoke = delType.GetMethod("Invoke");

        Console.WriteLine("type-tp=" + TagOf(boxTp));
        Console.WriteLine("prop-ret=" + TagOf(propGet.ReturnParameter));
        Console.WriteLine("method-ret=" + TagOf(convert.ReturnParameter));
        Console.WriteLine("method-tp=" + TagOf(convertTp));
        Console.WriteLine("del-tp=" + TagOf(delTp));
        Console.WriteLine("del-ret=" + TagOf(delInvoke.ReturnParameter));

        var box = new Box<int>(42);
        Console.WriteLine("val=" + box.Value + " conv=" + box.Convert("ok"));
    }
}
