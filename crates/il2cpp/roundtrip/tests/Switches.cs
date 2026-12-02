using System;
using System.Runtime.CompilerServices;

public enum Mode
{
    M0 = 0, M1 = 1, M2 = 2, M3 = 3, M4 = 4, M5 = 5, M6 = 6,
    M7 = 7, M8 = 8, M9 = 9, M10 = 10, M11 = 11, M12 = 12, M13 = 13,
}

public class SwitchSink
{
    public int Total;
    public int Extra;
    public string Last = "";

    [MethodImpl(MethodImplOptions.NoInlining)]
    public void StepA(int n) { Total += n; Last = "A"; }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public void StepB(int n) { Total *= n; Extra += 1; Last = "B"; }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public void StepC(string s) { Extra += s.Length; Total += 3; Last = s; }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public void StepD(int a, int b) { Total += a - b; Extra += b; Last = "D"; }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public void StepE(int n) { Total ^= n; Extra += n; Last = "E"; }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public void StepF(string s, int n) { Total += n * 2; Last = s + n; }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public void StepG() { int t = Total; Total = Extra + 7; Extra = t; Last = "G"; }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public void StepH(int n) { Extra -= n; Total += Extra; Last = "H"; }
}

public static class Program
{
    [MethodImpl(MethodImplOptions.NoInlining)]
    static void DenseInt(SwitchSink s, int k)
    {
        switch (k)
        {
            case 0: s.StepA(5); s.StepG(); break;
            case 1: s.StepB(2); s.StepA(1); break;
            case 2:
            case 4: s.StepC("two4"); s.StepE(3); break;
            case 3: s.StepD(11, 4); s.StepH(1); break;
            case 5: s.StepE(13); s.StepB(3); break;
            case 6: s.StepF("six", 3); s.StepA(2); break;
            case 7: s.StepG(); s.StepC("sev"); break;
            case 8: s.StepH(2); s.StepD(4, 1); break;
            case 9: s.StepA(9); s.StepF("nine", 1); break;
            case 10: s.StepB(3); s.StepG(); break;
            case 11: s.StepC("el"); s.StepH(4); break;
            case 12: s.StepD(2, 9); s.StepE(6); break;
            default: s.StepA(100); s.StepH(5); break;
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static void EnumSwitch(SwitchSink s, Mode m)
    {
        switch (m)
        {
            case Mode.M0: s.StepA(1); s.StepG(); break;
            case Mode.M1: s.StepB(3); s.StepC("m1"); break;
            case Mode.M2: s.StepC("m2"); s.StepD(3, 1); break;
            case Mode.M4: s.StepD(9, 2); s.StepE(2); break;
            case Mode.M5: s.StepE(7); s.StepF("m5", 2); break;
            case Mode.M6: s.StepF("m6", 4); s.StepG(); break;
            case Mode.M7: s.StepG(); s.StepH(3); break;
            case Mode.M8: s.StepH(5); s.StepA(4); break;
            case Mode.M9: s.StepA(6); s.StepB(2); break;
            case Mode.M10: s.StepB(2); s.StepE(8); break;
            case Mode.M11: s.StepC("m11"); s.StepA(7); break;
            case Mode.M12: s.StepD(5, 9); s.StepG(); break;
            case Mode.M13: s.StepE(11); s.StepH(2); break;
            default: s.StepA(-1); s.StepG(); break;
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static void NegativeBase(SwitchSink s, int k)
    {
        switch (k)
        {
            case -5: s.StepA(2); s.StepG(); break;
            case -4: s.StepB(2); s.StepC("m4"); break;
            case -3: s.StepC("m3"); s.StepD(5, 2); break;
            case -2: s.StepD(8, 3); s.StepE(4); break;
            case -1: s.StepE(5); s.StepF("m1", 1); break;
            case 0: s.StepF("z0", 2); s.StepG(); break;
            case 1: s.StepG(); s.StepH(1); break;
            case 2: s.StepH(1); s.StepA(3); break;
            case 3: s.StepA(4); s.StepB(2); break;
            case 4: s.StepB(3); s.StepE(7); break;
            case 5: s.StepC("p5"); s.StepA(9); break;
            case 6: s.StepD(1, 6); s.StepH(2); break;
            case 7: s.StepE(15); s.StepG(); break;
            case 8: s.StepF("p8", 3); s.StepB(2); break;
            default: s.StepA(50); s.StepG(); break;
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static void OffsetBase(SwitchSink s, int k)
    {
        switch (k)
        {
            case 100: s.StepA(4); s.StepG(); break;
            case 101: s.StepB(2); s.StepC("c1"); break;
            case 102: s.StepC("c2"); s.StepD(6, 2); break;
            case 103: s.StepD(10, 6); s.StepE(3); break;
            case 104: s.StepE(9); s.StepF("c4", 2); break;
            case 105: s.StepF("c5", 1); s.StepG(); break;
            case 106: s.StepG(); s.StepH(2); break;
            case 107: s.StepH(3); s.StepA(5); break;
            case 108: s.StepA(7); s.StepB(2); break;
            case 109: s.StepB(3); s.StepE(4); break;
            case 110: s.StepC("c10"); s.StepH(1); break;
            case 111: s.StepD(3, 8); s.StepA(2); break;
            case 112: s.StepE(12); s.StepG(); break;
            case 113: s.StepF("c13", 4); s.StepB(3); break;
            default: s.StepA(77); s.StepG(); break;
        }
    }

    public static void Main()
    {
        var s = new SwitchSink();
        for (int i = -1; i <= 13; i++)
        {
            DenseInt(s, i);
            Console.WriteLine("D:" + i + ":" + s.Total + ":" + s.Extra + ":" + s.Last);
        }
        for (int i = -1; i <= 14; i++)
        {
            EnumSwitch(s, (Mode)i);
            Console.WriteLine("E:" + i + ":" + s.Total + ":" + s.Extra + ":" + s.Last);
        }
        for (int i = -6; i <= 9; i++)
        {
            NegativeBase(s, i);
            Console.WriteLine("N:" + i + ":" + s.Total + ":" + s.Extra + ":" + s.Last);
        }
        for (int i = 99; i <= 114; i++)
        {
            OffsetBase(s, i);
            Console.WriteLine("O:" + i + ":" + s.Total + ":" + s.Extra + ":" + s.Last);
        }
    }
}
