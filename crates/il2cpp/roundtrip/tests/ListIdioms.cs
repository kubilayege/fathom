// IL2CPP round-trip test: List<T> code as games write it, where the inlined
// Add, Clear, Count and enumerator share values and stack slots with the code
// around them.
using System;
using System.Collections.Generic;
using System.Runtime.CompilerServices;

public struct Cell { public int X, Y; }
public struct Label { public string Text; public int Size; }
public class Item { public int Id; public string Name; public List<int> Tags = new List<int>(); }

public class Lists
{
    public List<int> Numbers = new List<int>();
    public List<Item> Items = new List<Item>();
    public List<Label> Labels = new List<Label>();
    public Dictionary<int, Item> ById = new Dictionary<int, Item>();
    public static List<string> Shared = new List<string>();
    public event Action<int> Changed;
    public event Action<int, bool> Moved;
    public string Log = "";

    [MethodImpl(MethodImplOptions.NoInlining)]
    public void Note(string s) { Log += s + ";"; }
    [MethodImpl(MethodImplOptions.NoInlining)]
    public Item Get(int id) { return id < 0 ? null : new Item { Id = id, Name = "n" + id }; }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public List<int> Three() { return new List<int> { 4, 5, 6 }; }
    [MethodImpl(MethodImplOptions.NoInlining)]
    public List<int> Given(int a, int b) { return new List<int> { a, b, a + b, 9 }; }
    [MethodImpl(MethodImplOptions.NoInlining)]
    public List<string> Texts(string a) { return new List<string> { a, "b", a + "c" }; }
    [MethodImpl(MethodImplOptions.NoInlining)]
    public List<Cell> Cells(int x) { return new List<Cell> { new Cell { X = x, Y = 1 }, new Cell { X = 2, Y = x } }; }
    [MethodImpl(MethodImplOptions.NoInlining)]
    public Item Full(int id) { return new Item { Id = id, Name = "full", Tags = { id, id + 1 } }; }

    // The loop's Count is the size the Add compares.
    [MethodImpl(MethodImplOptions.NoInlining)]
    public bool AddUnique(List<int> list, int value)
    {
        for (int i = 0; i < list.Count; i++)
            if (list[i] == value)
                return false;
        list.Add(value);
        return true;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public static void AddUniqueTail(List<int> list, int value)
    {
        for (int i = 0; i < list.Count; i++)
            if (list[i] == value)
                return;
        list.Add(value);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public void AddEither(bool a, Item x, Item y)
    {
        if (a) Items.Add(x);
        else if (y != null) Items.Add(y);
        else Note("none");
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public int AddIfRoom(int max, int v)
    {
        if (Numbers.Count < max) Numbers.Add(v);
        return Numbers.Count;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public void Split(List<Item> from, List<Item> even, List<Item> odd)
    {
        foreach (Item i in from)
        {
            if (i == null) continue;
            if ((i.Id & 1) == 0) even.Add(i); else odd.Add(i);
        }
    }

    // Clear of a list of references, then more calls.
    [MethodImpl(MethodImplOptions.NoInlining)]
    public void Snapshot(int from, int to)
    {
        Items.Clear();
        for (int i = from; i < to; i++)
        {
            Item item = Get(i);
            if (item != null) Items.Add(item);
        }
        Note("taken" + Items.Count);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public void Refill(IEnumerable<Item> source) { Items.Clear(); Items.AddRange(source); Labels.Clear(); Shared.Clear(); Note("refill"); }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public void ClearInner() { foreach (Item i in Items) { i.Tags.Clear(); i.Tags.Add(i.Id); } if (Shared != null) Shared.Clear(); }

    // The enumerator's slot is used again for later calls' arguments.
    [MethodImpl(MethodImplOptions.NoInlining)]
    public void Select(Item picked)
    {
        foreach (Item i in Items) Note(i == picked ? "on" : "off");
        Changed?.Invoke(picked.Id);
        Moved?.Invoke(picked.Id, picked.Name == null);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public Item FindFirst(int id) { foreach (Item i in Items) if (i.Id == id) return i; return null; }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public int TwoLoops()
    {
        int sum = 0;
        foreach (Item i in Items) sum += i.Id;
        foreach (KeyValuePair<int, Item> p in ById) sum += p.Key * p.Value.Id;
        foreach (Item i in ById.Values) foreach (int t in i.Tags) sum += t;
        foreach (int k in ById.Keys) sum ^= k;
        foreach (Label l in Labels) sum += l.Size + l.Text.Length;
        return sum;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public Item Last() { return Items.Count == 0 ? null : Items[Items.Count - 1]; }
    [MethodImpl(MethodImplOptions.NoInlining)]
    public void Swap(int a, int b) { Item t = Items[a]; Items[a] = Items[b]; Items[b] = t; Numbers[a] += 3; }
    [MethodImpl(MethodImplOptions.NoInlining)]
    public Item Pop() { int last = Items.Count - 1; Item t = Items[last]; Items.RemoveAt(last); return t; }
    [MethodImpl(MethodImplOptions.NoInlining)]
    public void AddLabel(string s, int n) { Labels.Add(new Label { Text = s, Size = n }); Shared.Add(s); }

    // A value picked in the middle of an Add, and a Clear right before one.
    [MethodImpl(MethodImplOptions.NoInlining)]
    public void AddPicked(int a, bool up) { Numbers.Clear(); Numbers.Add(up ? a : -a); Numbers.Add(a > 9 ? 9 : a); Items.Add(up ? Get(a) : null); }
    [MethodImpl(MethodImplOptions.NoInlining)]
    public List<List<int>> Grid(int w, int h)
    {
        var grid = new List<List<int>>();
        for (int y = 0; y < h; y++) { var row = new List<int>(w); for (int x = 0; x < w; x++) row.Add(x * y); grid.Add(row); }
        return grid;
    }
}

public static class Program
{
    static string Ids(List<Item> l) { var s = ""; for (int k = 0; k < l.Count; k++) { Item i = l[k]; s += (i == null ? "null" : i.Id + ":" + i.Tags.Count) + ","; } return s; }
    static void Try(string name, Func<object> f)
    {
        string text;
        try { text = "" + f(); }
        catch (Exception e) { text = e.GetType().Name; }
        Console.WriteLine(name + " " + text);
    }

    public static void Main()
    {
        var l = new Lists();
        Try("three", () => string.Join(",", l.Three())); Try("given", () => string.Join(",", l.Given(1, 2))); Try("texts", () => string.Join(",", l.Texts("a")));
        Try("cells", () => { var c = l.Cells(7); return c.Count + ":" + c[0].X + c[0].Y + c[1].X + c[1].Y; }); Try("full", () => string.Join(",", l.Full(3).Tags));
        var n = new List<int>();
        foreach (int i in new[] { 1, 2, 1, 3, 3, 4, 5 }) Console.WriteLine(l.AddUnique(n, i));
        Lists.AddUniqueTail(n, 5); Lists.AddUniqueTail(n, 6); Try("unique", () => string.Join(",", n)); Try("unique null", () => l.AddUnique(null, 1));
        l.AddEither(true, l.Get(1), null); l.AddEither(false, null, l.Get(2)); l.AddEither(false, null, null); l.AddEither(true, null, null);
        Try("either", () => Ids(l.Items));
        for (int i = 0; i < 4; i++) Console.WriteLine(l.AddIfRoom(3, i));
        var even = new List<Item>(); var odd = new List<Item>();
        l.Split(new List<Item>(new[] { l.Get(1), l.Get(2), null, l.Get(4) }), even, odd); Try("split", () => Ids(even) + "|" + Ids(odd));
        Try("split null", () => { l.Split(new List<Item>(new[] { l.Get(1) }), even, null); return 0; });
        l.Snapshot(-1, 5); Try("snapshot", () => Ids(l.Items)); l.Refill(new[] { l.Get(7), l.Get(8), l.Get(9) }); Try("refill", () => Ids(l.Items));
        l.ClearInner(); Try("inner", () => Ids(l.Items));
        l.Changed += v => l.Note("changed" + v); l.Moved += (v, b) => l.Note("moved" + v + b); l.Select(l.Items[1]); Try("select null", () => { l.Select(null); return 0; });
        Try("find", () => l.FindFirst(9).Name); Try("find none", () => l.FindFirst(1) == null);
        foreach (Item i in l.Items) l.ById[i.Id] = i;
        l.AddLabel("lab", 3); l.AddLabel("el", 4); Try("loops", () => l.TwoLoops());
        Try("last", () => l.Last().Id); l.Swap(0, 2); Try("swap", () => Ids(l.Items)); Try("pop", () => l.Pop().Id); l.Items.Clear(); Try("pop none", () => l.Pop()); Try("last none", () => l.Last() == null);
        l.AddPicked(4, true); l.AddPicked(12, false); Try("picked", () => Ids(l.Items) + string.Join(",", l.Numbers));
        Try("grid", () => { var s = ""; foreach (var r in l.Grid(3, 3)) s += string.Join(",", r) + "/"; return s; });
        Console.WriteLine(l.Log + string.Join(",", l.Numbers) + Lists.Shared.Count);
    }
}
