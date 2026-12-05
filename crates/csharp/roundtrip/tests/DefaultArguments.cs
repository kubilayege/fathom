// Round-trip test for trailing arguments equal to their parameters'
// defaults: left out only where the shorter call binds to the same method
// (overloads of the same arity told apart by an enum, a struct or a class
// argument; one overload's arguments convertible to another's), and never
// for caller information parameters, whose left-out argument the compiler
// fills with something else.
using System;
using System.Runtime.CompilerServices;

public enum Ease { Linear, OutSine, InBack }

public struct Curve
{
    public int Steps;
    public Curve(int steps) { Steps = steps; }
}

public class Shape { public string Name = "shape"; }
public class Circle : Shape { public Circle() { Name = "circle"; } }
public class Label { public string Text = "label"; }

public static class Anim
{
    public static string Move(Shape target, float end, float duration, Ease ease = Ease.Linear,
        int cycles = 1, bool unscaled = false, string tag = null, double delay = 0.5)
        => $"move {target.Name} {end} {duration} {ease} {cycles} {unscaled} {tag ?? "-"} {delay}";

    public static string Move(Shape target, float start, float end, float duration,
        Ease ease = Ease.Linear, int cycles = 1)
        => $"move-from {target.Name} {start} {end} {duration} {ease} {cycles}";

    public static string Move(Label target, float end, float duration, Ease ease = Ease.Linear)
        => $"move-label {target.Text} {end} {duration} {ease}";

    public static string Bend(Shape target, Curve curve, float amount = 1f, char mark = 'x')
        => $"bend {target.Name} {curve.Steps} {amount} {mark}";

    public static string Bend(Shape target, float a, float amount = 1f, char mark = 'x')
        => $"bend-float {target.Name} {a} {amount} {mark}";

    public static string Scale(Shape target, long by = 2L, uint mask = 0xffffffffu, Ease? ease = null)
        => $"scale {target.Name} {by} {mask} {(ease.HasValue ? ease.Value.ToString() : "none")}";

    public static string Where(string text, [CallerMemberName] string member = "",
        [CallerLineNumber] int line = 0)
        => $"{text} in {(member.Length > 0 ? "a member" : "nothing")} {(line > 0 ? "at a line" : "nowhere")}";

    public static string Count(int a, int b = 0, params int[] rest)
        => $"count {a} {b} {rest.Length}";
}

public class Program
{
    public static int Main()
    {
        var shape = new Shape();
        var circle = new Circle();
        Console.WriteLine(Anim.Move(shape, 1f, 2f, Ease.OutSine, 1, false, null, 0.5));
        Console.WriteLine(Anim.Move(circle, 1f, 2f, Ease.Linear, 1, false, null, 0.5));
        Console.WriteLine(Anim.Move(shape, 1f, 2f, Ease.InBack, 3, false, "t", 0.5));
        Console.WriteLine(Anim.Move(shape, 0f, 1f, 2f, Ease.Linear, 1));
        Console.WriteLine(Anim.Move(new Label(), 1f, 2f, Ease.Linear));
        Console.WriteLine(Anim.Bend(shape, new Curve(4), 1f, 'x'));
        Console.WriteLine(Anim.Bend(shape, 3f, 1f, 'x'));
        Console.WriteLine(Anim.Scale(shape, 2L, 0xffffffffu, null));
        Console.WriteLine(Anim.Scale(shape, 3L, 0xffffffffu, Ease.OutSine));
        Console.WriteLine(Anim.Where("call", "", 0));
        Console.WriteLine(Anim.Count(1, 0));
        Console.WriteLine(Anim.Count(1, 0, 5, 6));
        return 0;
    }
}
