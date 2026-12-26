// A struct over an interface and a token whose methods do nothing without the interface.
using System.Runtime.CompilerServices;

namespace Fathom.MiniTasks
{
    public interface IMiniOwner { void Release(short token); int Left(short token); }

    public struct MiniHandle
    {
        IMiniOwner owner;
        short token;
        [MethodImpl(MethodImplOptions.NoInlining)]
        public static MiniHandle Of(IMiniOwner owner, short token) { MiniHandle h; h.owner = owner; h.token = token; return h; }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public void Release() { if (owner != null) owner.Release(token); }
    }
}
