// Round-trip library (Fathom.Lib.SharedGenerics) for the full generic
// sharing suite: generic code whose value-type instances run its fully
// shared body, and the structs it takes and returns.
using System.Collections.Generic;
using System.Runtime.CompilerServices;

namespace Fathom.Lib.SharedGenerics
{
    public struct Reading
    {
        public int Value;
        public float Scale;
    }

    public enum Mode
    {
        Off,
        On,
        Auto,
    }

    // Fixed size whatever T is: a reference and an int.
    public struct Bag<T>
    {
        public List<T> Items;
        public int Count;
    }

    // Fixed size: two references.
    public struct Pairing<T>
    {
        public T[] Left;
        public string Name;
    }

    // Variable size: holds a T.
    public struct Holder<T>
    {
        public T Item;
        public int Tag;
    }

    // Variable size through a nested struct.
    public struct Outer<T>
    {
        public Holder<T> Inner;
        public int Extra;
    }

    public interface IReply
    {
        string Payload { get; }
    }

    public sealed class Reply : IReply
    {
        public string Payload { get; set; }
    }

    public class Rank
    {
        public int Value;
        public string Source;
    }

    public class Note
    {
        public string Text;
    }

    public static class Parser
    {
        [MethodImpl(MethodImplOptions.NoInlining)]
        public static T Parse<T>(string payload) where T : class, new()
        {
            var t = new T();
            if (t is Rank r)
            {
                r.Value = payload.Length;
                r.Source = payload;
            }
            else if (t is Note n)
            {
                n.Text = payload.ToUpperInvariant();
            }
            return t;
        }
    }

    public static class Shared
    {
        [MethodImpl(MethodImplOptions.NoInlining)]
        public static Bag<T> MakeBag<T>(T a, T b)
        {
            var bag = new Bag<T>();
            bag.Items = new List<T>();
            bag.Items.Add(a);
            bag.Items.Add(b);
            bag.Count = bag.Items.Count;
            return bag;
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        public static int Weigh<T>(Bag<T> bag, int factor)
        {
            return bag.Count * factor + bag.Items.Count;
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        public static Pairing<T> Pair<T>(T x, string name)
        {
            return new Pairing<T> { Left = new T[] { x, x }, Name = name };
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        public static int Width<T>(Pairing<T> p)
        {
            return p.Left.Length * 10 + p.Name.Length;
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        public static Holder<T> Hold<T>(T item, int tag)
        {
            return new Holder<T> { Item = item, Tag = tag };
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        public static Outer<T> Wrap<T>(T item, int extra)
        {
            return new Outer<T> { Inner = Hold(item, extra * 2), Extra = extra };
        }
    }
}
