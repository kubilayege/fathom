// IL2CPP round-trip test: adjacent int locals whose addresses are taken
// (`int.ToString()` runs on the local's address). Clang keeps them in one
// 8-byte stack slot and writes them together: the upper one as
// `zext(hi) << 32`, both cleared with one 8-byte zero store, the upper one
// cleared by `and x, #0xffffffff`. Each write has to reach both locals.
using System;
using System.Runtime.CompilerServices;

public class StreakModel
{
    public int Progress;
    public int Best;
}

public class StreakRules
{
    [MethodImpl(MethodImplOptions.NoInlining)]
    public int NextTotal(int progress)
    {
        return progress < 3 ? 3 : progress + 2;
    }
}

public class StreakView
{
    private StreakModel model;
    private StreakRules rules;
    public string Text = "";

    public StreakView(StreakModel model, StreakRules rules)
    {
        this.model = model;
        this.rules = rules;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public void InitProgress()
    {
        int progress = model.Progress;
        string shown = progress.ToString();
        int next = rules.NextTotal(progress);
        Text = shown + "/" + next.ToString();
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    public string Both(int rounds)
    {
        string text = "";
        for (int i = 0; i < rounds; i++)
        {
            int a = model.Progress + i;
            int b = model.Best - i;
            text += a.ToString() + ":" + b.ToString() + ";";
        }
        return text;
    }
}

public static class Program
{
    public static void Main()
    {
        var model = new StreakModel { Progress = 5, Best = 9 };
        var view = new StreakView(model, new StreakRules());
        view.InitProgress();
        Console.WriteLine("init:" + view.Text);
        model.Progress = 1;
        view.InitProgress();
        Console.WriteLine("init:" + view.Text);
        Console.WriteLine("both:" + view.Both(3));
    }
}
