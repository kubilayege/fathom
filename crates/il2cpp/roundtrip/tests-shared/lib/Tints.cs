// Structs another assembly has: four channels that a private field sees as
// one number, and three floats.
using System.Runtime.InteropServices;

[StructLayout(LayoutKind.Explicit)]
public struct Tint
{
    [FieldOffset(0)] private int rgba;
    [FieldOffset(0)] public byte r;
    [FieldOffset(1)] public byte g;
    [FieldOffset(2)] public byte b;
    [FieldOffset(3)] public byte a;

    public Tint(byte r, byte g, byte b, byte a)
    {
        rgba = 0;
        this.r = r;
        this.g = g;
        this.b = b;
        this.a = a;
    }
}

public struct Spot
{
    public float x;
    public float y;
    public float z;

    public Spot(float x, float y, float z)
    {
        this.x = x;
        this.y = y;
        this.z = z;
    }

    public static Spot operator +(Spot a, Spot b) { return new Spot(a.x + b.x, a.y + b.y, a.z + b.z); }
    public static Spot operator -(Spot a, Spot b) { return new Spot(a.x - b.x, a.y - b.y, a.z - b.z); }
    public static Spot operator *(Spot a, float k) { return new Spot(a.x * k, a.y * k, a.z * k); }
}
