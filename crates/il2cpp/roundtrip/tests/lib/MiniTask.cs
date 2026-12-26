// A small awaitable struct with its own method builder: a task is an interface
// and a token, and everything about it is inlined into the state machines of
// other assemblies.
using System;
using System.Collections.Generic;
using System.Runtime.CompilerServices;

namespace Fathom.MiniTasks
{
    public enum MiniStatus { Pending = 0, Succeeded = 1, Faulted = 2 }

    public interface IMiniSource
    {
        MiniStatus GetStatus(short token);
        void OnCompleted(Action continuation, short token);
        void GetResult(short token);
    }

    public interface IMiniSource<out T> : IMiniSource
    {
        new T GetResult(short token);
    }

    /// What completes later, in the order it was asked for.
    public static class Pump
    {
        static readonly Queue<Action> queue = new Queue<Action>();
        public static void Post(Action a) { queue.Enqueue(a); }
        [MethodImpl(MethodImplOptions.NoInlining)]
        public static async void Watch<T>(MiniTask<T> t, Action<T> done, Action<string> failed)
        {
            try { done(await t); } catch (Exception e) { failed(e.Message); }
        }
        [MethodImpl(MethodImplOptions.NoInlining)]
        public static async void Watch(MiniTask t, Action done, Action<string> failed)
        {
            try { await t; done(); } catch (Exception e) { failed(e.Message); }
        }
        public static int Run()
        {
            int n = 0;
            while (queue.Count > 0) { queue.Dequeue()(); n++; }
            return n;
        }
    }

    [AsyncMethodBuilder(typeof(MiniTaskBuilder))]
    public readonly struct MiniTask
    {
        readonly IMiniSource source;
        readonly short token;
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public MiniTask(IMiniSource source, short token) { this.source = source; this.token = token; }

        public MiniStatus Status
        {
            [MethodImpl(MethodImplOptions.AggressiveInlining)]
            get { if (source == null) return MiniStatus.Succeeded; return source.GetStatus(token); }
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public Awaiter GetAwaiter() { return new Awaiter(this); }

        public static MiniTask Yield() { var s = new Later<int>(0, null); return new MiniTask(s, s.Token); }
        public static MiniTask Fail(string why) { var s = new Later<int>(0, why); return new MiniTask(s, s.Token); }
        public static MiniTask<T> After<T>(T value) { var s = new Later<T>(value, null); return new MiniTask<T>(s, s.Token); }
        public static MiniTask<T> FailWith<T>(string why) { var s = new Later<T>(default, why); return new MiniTask<T>(s, s.Token); }
        public static MiniTask<T> FromResult<T>(T value) { return new MiniTask<T>(value); }

        public readonly struct Awaiter : ICriticalNotifyCompletion
        {
            readonly MiniTask task;
            [MethodImpl(MethodImplOptions.AggressiveInlining)]
            public Awaiter(in MiniTask task) { this.task = task; }
            public bool IsCompleted
            {
                [MethodImpl(MethodImplOptions.AggressiveInlining)]
                get { return task.Status != MiniStatus.Pending; }
            }
            [MethodImpl(MethodImplOptions.AggressiveInlining)]
            public void GetResult() { if (task.source == null) return; task.source.GetResult(task.token); }
            public void OnCompleted(Action a) { UnsafeOnCompleted(a); }
            public void UnsafeOnCompleted(Action a) { if (task.source == null) a(); else task.source.OnCompleted(a, task.token); }
        }
    }

    [AsyncMethodBuilder(typeof(MiniTaskBuilder<>))]
    public readonly struct MiniTask<T>
    {
        readonly IMiniSource<T> source;
        readonly T result;
        readonly short token;
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public MiniTask(T result) { source = null; token = 0; this.result = result; }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public MiniTask(IMiniSource<T> source, short token) { this.source = source; this.token = token; result = default; }

        public MiniStatus Status
        {
            [MethodImpl(MethodImplOptions.AggressiveInlining)]
            get { return source == null ? MiniStatus.Succeeded : source.GetStatus(token); }
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public Awaiter GetAwaiter() { return new Awaiter(this); }

        public readonly struct Awaiter : ICriticalNotifyCompletion
        {
            readonly MiniTask<T> task;
            [MethodImpl(MethodImplOptions.AggressiveInlining)]
            public Awaiter(in MiniTask<T> task) { this.task = task; }
            public bool IsCompleted
            {
                [MethodImpl(MethodImplOptions.AggressiveInlining)]
                get { return task.Status != MiniStatus.Pending; }
            }
            [MethodImpl(MethodImplOptions.AggressiveInlining)]
            public T GetResult()
            {
                var s = task.source;
                if (s == null) return task.result;
                return s.GetResult(task.token);
            }
            public void OnCompleted(Action a) { UnsafeOnCompleted(a); }
            public void UnsafeOnCompleted(Action a) { var s = task.source; if (s == null) a(); else s.OnCompleted(a, task.token); }
        }
    }

    /// Completes on the next turn of the pump.
    sealed class Later<T> : IMiniSource<T>
    {
        static short tokens;
        public readonly short Token;
        readonly T value; readonly string why;
        MiniStatus status; Action next;
        public Later(T value, string why)
        {
            this.value = value; this.why = why; Token = ++tokens;
            Pump.Post(() => { status = this.why == null ? MiniStatus.Succeeded : MiniStatus.Faulted; var n = next; next = null; if (n != null) n(); });
        }
        void Check(short token) { if (token != Token) throw new InvalidOperationException("wrong token"); }
        public MiniStatus GetStatus(short token) { Check(token); return status; }
        public void OnCompleted(Action a, short token) { Check(token); if (status != MiniStatus.Pending) a(); else next = a; }
        public T GetResult(short token)
        {
            Check(token);
            if (status == MiniStatus.Pending) throw new InvalidOperationException("not completed");
            if (why != null) throw new InvalidOperationException(why);
            return value;
        }
        void IMiniSource.GetResult(short token) { GetResult(token); }
    }

    interface IRunner
    {
        Action MoveNext { get; }
        MiniTask Task { get; }
        void SetResult();
        void SetException(Exception e);
    }

    interface IRunner<T>
    {
        Action MoveNext { get; }
        MiniTask<T> Task { get; }
        void SetResult(T result);
        void SetException(Exception e);
    }

    sealed class Runner<TStateMachine> : IRunner, IMiniSource where TStateMachine : IAsyncStateMachine
    {
        public TStateMachine Machine;
        MiniStatus status; Exception error; Action next;
        public Action MoveNext { get; }
        public Runner() { MoveNext = () => Machine.MoveNext(); }
        public MiniTask Task { get { return new MiniTask(this, 7); } }
        void Done(MiniStatus s) { status = s; var n = next; next = null; if (n != null) n(); }
        public void SetResult() { Done(MiniStatus.Succeeded); }
        public void SetException(Exception e) { error = e; Done(MiniStatus.Faulted); }
        public MiniStatus GetStatus(short token) { return status; }
        public void OnCompleted(Action a, short token) { if (status != MiniStatus.Pending) a(); else next = a; }
        public void GetResult(short token)
        {
            if (token != 7) throw new InvalidOperationException("wrong token");
            if (error != null) throw new InvalidOperationException(error.Message);
        }
    }

    sealed class Runner<TStateMachine, T> : IRunner<T>, IMiniSource<T> where TStateMachine : IAsyncStateMachine
    {
        public TStateMachine Machine;
        MiniStatus status; T result; Exception error; Action next;
        public Action MoveNext { get; }
        public Runner() { MoveNext = () => Machine.MoveNext(); }
        public MiniTask<T> Task { get { return new MiniTask<T>(this, 7); } }
        void Done(MiniStatus s) { status = s; var n = next; next = null; if (n != null) n(); }
        public void SetResult(T value) { result = value; Done(MiniStatus.Succeeded); }
        public void SetException(Exception e) { error = e; Done(MiniStatus.Faulted); }
        public MiniStatus GetStatus(short token) { return status; }
        public void OnCompleted(Action a, short token) { if (status != MiniStatus.Pending) a(); else next = a; }
        public T GetResult(short token)
        {
            if (token != 7) throw new InvalidOperationException("wrong token");
            if (error != null) throw new InvalidOperationException(error.Message);
            return result;
        }
        void IMiniSource.GetResult(short token) { GetResult(token); }
    }

    sealed class Failed<T> : IMiniSource<T>
    {
        readonly Exception e;
        public Failed(Exception e) { this.e = e; }
        public MiniStatus GetStatus(short token) { return MiniStatus.Faulted; }
        public void OnCompleted(Action a, short token) { a(); }
        public T GetResult(short token) { throw new InvalidOperationException(e.Message); }
        void IMiniSource.GetResult(short token) { GetResult(token); }
    }

    public struct MiniTaskBuilder
    {
        IRunner runner;
        Exception ex;
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static MiniTaskBuilder Create() { return default; }
        public MiniTask Task
        {
            [MethodImpl(MethodImplOptions.AggressiveInlining)]
            get
            {
                if (runner != null) return runner.Task;
                if (ex != null) return new MiniTask(new Failed<int>(ex), 1);
                return default;
            }
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public void SetException(Exception e) { if (runner == null) ex = e; else runner.SetException(e); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public void SetResult() { if (runner != null) runner.SetResult(); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public void Start<TStateMachine>(ref TStateMachine machine) where TStateMachine : IAsyncStateMachine { machine.MoveNext(); }
        public void SetStateMachine(IAsyncStateMachine machine) { }
        public void AwaitOnCompleted<TAwaiter, TStateMachine>(ref TAwaiter awaiter, ref TStateMachine machine)
            where TAwaiter : INotifyCompletion where TStateMachine : IAsyncStateMachine
        {
            if (runner == null) { var r = new Runner<TStateMachine>(); runner = r; r.Machine = machine; }
            awaiter.OnCompleted(runner.MoveNext);
        }
        public void AwaitUnsafeOnCompleted<TAwaiter, TStateMachine>(ref TAwaiter awaiter, ref TStateMachine machine)
            where TAwaiter : ICriticalNotifyCompletion where TStateMachine : IAsyncStateMachine
        {
            if (runner == null) { var r = new Runner<TStateMachine>(); runner = r; r.Machine = machine; }
            awaiter.UnsafeOnCompleted(runner.MoveNext);
        }
    }

    public struct MiniTaskBuilder<T>
    {
        IRunner<T> runner;
        Exception ex;
        T result;
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static MiniTaskBuilder<T> Create() { return default; }
        public MiniTask<T> Task
        {
            [MethodImpl(MethodImplOptions.AggressiveInlining)]
            get
            {
                if (runner != null) return runner.Task;
                if (ex != null) return new MiniTask<T>(new Failed<T>(ex), 1);
                return new MiniTask<T>(result);
            }
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public void SetException(Exception e) { if (runner == null) ex = e; else runner.SetException(e); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public void SetResult(T value) { if (runner == null) result = value; else runner.SetResult(value); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public void Start<TStateMachine>(ref TStateMachine machine) where TStateMachine : IAsyncStateMachine { machine.MoveNext(); }
        public void SetStateMachine(IAsyncStateMachine machine) { }
        public void AwaitOnCompleted<TAwaiter, TStateMachine>(ref TAwaiter awaiter, ref TStateMachine machine)
            where TAwaiter : INotifyCompletion where TStateMachine : IAsyncStateMachine
        {
            if (runner == null) { var r = new Runner<TStateMachine, T>(); runner = r; r.Machine = machine; }
            awaiter.OnCompleted(runner.MoveNext);
        }
        public void AwaitUnsafeOnCompleted<TAwaiter, TStateMachine>(ref TAwaiter awaiter, ref TStateMachine machine)
            where TAwaiter : ICriticalNotifyCompletion where TStateMachine : IAsyncStateMachine
        {
            if (runner == null) { var r = new Runner<TStateMachine, T>(); runner = r; r.Machine = machine; }
            awaiter.UnsafeOnCompleted(runner.MoveNext);
        }
    }
}
