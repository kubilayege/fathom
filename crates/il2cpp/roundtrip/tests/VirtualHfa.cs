// IL2CPP round-trip test: virtual calls whose prototype Ghidra has to be
// given. A virtual method returning a struct of 3 or 4 floats returns it in
// s0-s3; until the call's prototype is fixed Ghidra guesses it returns s0
// only, and the other lanes (or float registers still live at a void
// virtual call, which it guesses are arguments) read as coming from the
// method's entry.
using System;
using System.Runtime.CompilerServices;

public struct Vec3
{
    public float X, Y, Z;
    public Vec3(float x, float y, float z) { X = x; Y = y; Z = z; }
}

public struct Box4
{
    public float Left, Top, Width, Height;
}

public abstract class Shape
{
    public abstract Vec3 Center();
    public abstract Box4 Bounds();
    public abstract void Stop();
}

public class Square : Shape
{
    public float Size;
    public int Stops;
    public Square(float size) { Size = size; }
    public override Vec3 Center() => new Vec3(Size / 2, Size / 3, Size / 4);
    public override Box4 Bounds() => new Box4 { Left = -Size, Top = Size, Width = 2 * Size, Height = Size * 1.5f };
    public override void Stop() { Stops++; }
}

public class View
{
    public Shape Shape;
    public float Position;

    [MethodImpl(MethodImplOptions.NoInlining)]
    public static Vec3 Moved(Vec3 v, float by) => new Vec3(v.X + by, v.Y - by, v.Z * by);

    [MethodImpl(MethodImplOptions.NoInlining)]
    public Vec3 GridPoint(float by)
    {
        Vec3 c = Shape.Center();
        return Moved(c, by);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public void ScrollTo(int level)
    {
        float height = Shape.Bounds().Height;
        float top = Shape.Bounds().Top;
        Shape.Stop();
        Position = height <= 0f ? 0f : Math.Clamp((level * 10f - top * 0.5f) / height, 0f, 1f);
    }
}

public static class Program
{
    public static void Main()
    {
        foreach (float size in new[] { 0f, 1f, 2.5f, 40f })
        {
            var square = new Square(size);
            var view = new View { Shape = square };
            Vec3 p = view.GridPoint(1.5f);
            Console.WriteLine($"{p.X} {p.Y} {p.Z}");
            for (int level = 0; level < 4; level++)
            {
                view.ScrollTo(level);
                Console.WriteLine($"{view.Position} {square.Stops}");
            }
        }
    }
}
