import type { Copy } from "../copy";
import { DURATION, S } from "../timeline";
import type { Layer, Pipeline, View } from "./engine";
import { all } from "./scenes/all";
import { logo, night } from "./scenes/end";
import { csharp, ports, single } from "./scenes/kit";
import { open } from "./scenes/open";
import { read } from "./scenes/read";
import { ramp } from "./util";

export function makeFilm(c: Copy, pipe: Pipeline) {
  const memo = <T>(f: () => T) => { let v: T | null = null; return () => (v ??= f()); };
  const op = memo(() => open(c, pipe)), rd = memo(() => read(c)), al = memo(() => all(c, pipe)), po = memo(() => ports(c)), cs = memo(() => csharp(c)), si = memo(() => single(c)), ni = memo(() => night(c)), lo = memo(() => logo(c));
  const cuts: [number, () => View][] = [[S.game, () => op().game], [S.side, () => op().side], [S.bars, rd], [S.all, () => al().rush], [S.live, () => al().live], [S.ports, po], [S.cs, cs], [S.single, si], [S.night, ni], [S.logo, lo]];
  const find = (t: number) => { let i = 0; while (i + 1 < cuts.length && t >= cuts[i + 1][0] - 1e-6) i++; return i; };
  return {
    layers: (t: number): Layer[] => [{ view: cuts[find(t)][1]() }],
    span: (t: number): [number, number] => { const i = find(t); return [cuts[i][0], cuts[i + 1]?.[0] ?? DURATION]; }, // the blur never reaches across a cut
    fade: (t: number) => 1 - ramp(t, DURATION - 0.4, DURATION - 0.02) ** 2, flash: (_: number) => 0,
  };
}
