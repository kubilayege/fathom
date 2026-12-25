// The soundtrack, made from nothing: every drum, note and strike of metal is computed here and placed on the clock in
// timeline.ts, so picture and sound cannot drift apart. Instruments and mastering come from the Olta ad.
//   bun promo/ad/sound.ts            → promo/ad/build/soundtrack.wav (48 kHz, stereo, about -14 LUFS)
//   bun promo/ad/sound.ts --stems    also writes the buses one by one, to check the mix
import { join } from "node:path";
import { mkdirSync } from "node:fs";
import { tr } from "./copy";
import { A, B, BAR, BEAT, DURATION, K, L, N as NIGHT, P, PICK, S, at } from "./timeline";

const SR = 48000, N = Math.round(SR * DURATION), TAU = Math.PI * 2, dir = join(import.meta.dir, "build"); mkdirSync(dir, { recursive: true });
const hz = (m: number) => 440 * 2 ** ((m - 69) / 12), clamp = (x: number, a = 0, b = 1) => Math.min(b, Math.max(a, x)), lerp = (a: number, b: number, k: number) => a + (b - a) * k, ramp = (x: number, a: number, b: number) => clamp((x - a) / (b - a));
let seed = 1234567; const rnd = () => ((seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0) / 4294967296), noise = () => rnd() * 2 - 1;

// ------------------------------------------------------------------ mixer
type Bus = { L: Float32Array; R: Float32Array }; const mk = (): Bus => ({ L: new Float32Array(N), R: new Float32Array(N) });
const bus = { drums: mk(), bass: mk(), music: mk(), lead: mk(), fx: mk(), amb: mk() }, rev = mk(), dly = mk();
type Put = { g?: number; pan?: number | ((x: number) => number); rev?: number; dly?: number; to?: keyof typeof bus };
/** Adds `dur` seconds of `f` at time t. f gets the seconds since t. */
function put(t: number, dur: number, f: (x: number) => number, o: Put = {}) {
  const b = bus[o.to ?? "fx"], g = o.g ?? 1, i0 = Math.round(t * SR), n = Math.round(dur * SR), pf = typeof o.pan === "function" ? o.pan : null; let a = typeof o.pan === "number" ? o.pan : pf ? pf(0) : 0, l = Math.cos(((a + 1) * Math.PI) / 4) * 1.414, r = Math.sin(((a + 1) * Math.PI) / 4) * 1.414;
  for (let i = 0; i < n; i++) { const j = i0 + i; if (j < 0) continue; if (j >= N) break; const x = i / SR; if (pf && (i & 63) === 0) { a = clamp(pf(x), -1, 1); l = Math.cos(((a + 1) * Math.PI) / 4) * 1.414; r = Math.sin(((a + 1) * Math.PI) / 4) * 1.414; }
    const s = f(x) * g * Math.min(1, (n - i) / 200); if (s !== s) throw new Error(`not a number: sound at ${t} s, ${x} s in`); b.L[j] += s * l; b.R[j] += s * r; if (o.rev) { rev.L[j] += s * l * o.rev; rev.R[j] += s * r * o.rev; } if (o.dly) { dly.L[j] += s * o.dly; } }
}
/** State-variable filter. */
class F { a = 0; b = 0; lp = 0; bp = 0; hp = 0; private fc = -1; private g = 0; run(x: number, fc: number, q = 0.7) { if (Math.abs(fc - this.fc) > fc * 0.002) { this.fc = fc; this.g = Math.tan((Math.PI * Math.min(fc, SR * 0.45)) / SR); } const g = this.g, k = 1 / q, h = 1 / (1 + g * (g + k)); this.hp = (x - (g + k) * this.a - this.b) * h; this.bp = g * this.hp + this.a; this.a = g * this.hp + this.bp; this.lp = g * this.bp + this.b; this.b = g * this.bp + this.lp; return this; } }
/** Saw without the harsh edge (polyBLEP). */
class Saw { p: number; constructor(p = rnd()) { this.p = p; } run(f: number) { const d = f / SR; this.p += d; if (this.p >= 1) this.p -= 1; let v = 2 * this.p - 1; if (this.p < d) { const x = this.p / d; v -= x + x - x * x - 1; } else if (this.p > 1 - d) { const x = (this.p - 1) / d; v -= x * x + x + x + 1; } return v; } }
const sine = () => { let p = 0; return (f: number) => { p += f / SR; return Math.sin(p * TAU); }; };

// ------------------------------------------------------------------ instruments
const kicks: number[] = [];
const kick = (t: number, g = 1) => { kicks.push(t); const o = sine(); put(t, 0.42, (x) => Math.tanh((o(46 + 120 * Math.exp(-x * 34)) * Math.exp(-x * 7.5) + 0.42 * noise() * Math.exp(-x * 330)) * 1.5) * 0.8, { g: 0.64 * g, to: "drums" }); };
const clap = (t: number, g = 1) => { const f = new F(), h = new F(); put(t, 0.35, (x) => { const e = (x < 0.012 ? Math.exp(-x * 300) : x < 0.023 ? Math.exp(-(x - 0.012) * 300) : 0.9 * Math.exp(-(x - 0.023) * 22)); const n = noise(); return (f.run(n, 1500, 1.4).bp * 1.1 + h.run(n, 5200, 0.7).hp * 0.18) * e; }, { g: 0.62 * g, to: "drums", rev: 0.3 }); };
const snare = (t: number, g = 1) => { const f = new F(), o = sine(); put(t, 0.2, (x) => f.run(noise(), 2600, 0.6).bp * Math.exp(-x * 26) + 0.5 * o(190 + 90 * Math.exp(-x * 60)) * Math.exp(-x * 30), { g: 0.42 * g, to: "drums", rev: 0.12 }); };
const hat = (t: number, g = 1, open = false) => { const f = new F(); put(t, open ? 0.24 : 0.07, (x) => f.run(noise(), 8200, 0.8).hp * Math.exp(-x * (open ? 15 : 62)), { g: 0.27 * g, to: "drums", pan: 0.35 }); };
const shaker = (t: number, g = 1) => { const f = new F(); put(t, 0.09, (x) => f.run(noise(), 5600, 1.1).bp * Math.sin(Math.PI * clamp(x / 0.08)) ** 2, { g: 0.4 * g, to: "drums", pan: -0.5 }); };
const crash = (t: number, g = 1) => { const f = new F(), h = new F(); put(t, 2.4, (x) => (f.run(noise(), 6500, 0.5).hp * 0.6 + h.run(noise(), 3800, 2).bp * 0.3) * Math.exp(-x * 2.4), { g: 0.2 * g, to: "drums", rev: 0.3 }); };
const tom = (t: number, m: number, g = 1, pan = 0) => { const o = sine(); put(t, 0.45, (x) => o(hz(m) * (1 + 0.7 * Math.exp(-x * 28))) * Math.exp(-x * 9) + 0.12 * noise() * Math.exp(-x * 120), { g: 0.5 * g, to: "drums", pan, rev: 0.2 }); };
const bass = (t: number, m: number, d: number, g = 1) => { const s = new Saw(0), f = new F(), o = sine(), fr = hz(m); put(t, d + 0.05, (x) => { const e = Math.min(1, x * 300) * (x > d ? Math.exp(-(x - d) * 90) : 1) * (0.75 + 0.25 * Math.exp(-x * 8)); return Math.tanh((f.run(s.run(fr * 2) * 0.55 + s.p * 0, 320 + 2400 * Math.exp(-x * 13), 1.1).lp * 0.95 + o(fr) * 0.72) * 1.3) * e; }, { g: 0.27 * g, to: "bass" }); };
/** A struck wooden bar. */
const marimba = (t: number, m: number, g = 1, pan = 0, o: Put = {}) => { const f = hz(m), a = rnd() * 0.02; put(t, 0.9, (x) => (Math.sin(TAU * f * x) * Math.exp(-x * (5 + f / 260)) + 0.32 * Math.sin(TAU * f * 3.93 * x) * Math.exp(-x * 24) + 0.1 * Math.sin(TAU * f * 9.6 * x) * Math.exp(-x * 60) + a * noise() * Math.exp(-x * 300)) * Math.min(1, x * 900), { g: 0.42 * g, to: "music", pan, rev: 0.16, dly: 0.1, ...o }); };
/** A toy piano: short metal rods. */
const toy = (t: number, m: number, g = 1, pan = 0) => { const f = hz(m); put(t, 1.4, (x) => (Math.sin(TAU * f * x) * Math.exp(-x * 5) + 0.5 * Math.sin(TAU * f * 2.0 * x) * Math.exp(-x * 7) + 0.28 * Math.sin(TAU * f * 2.76 * x) * Math.exp(-x * 13) + 0.18 * Math.sin(TAU * f * 5.4 * x) * Math.exp(-x * 30) + 0.2 * noise() * Math.exp(-x * 500)) * Math.min(1, x * 1500), { g: 0.27 * g, to: "lead", pan, rev: 0.28, dly: 0.22 }); };
/** The coin: a small bright bell. */
const bell = (t: number, m: number, g = 1, pan = 0, d = 7) => { const f = hz(m); put(t, 0.9, (x) => (Math.sin(TAU * f * x + 1.5 * Math.exp(-x * 16) * Math.sin(TAU * f * 3.51 * x)) * Math.exp(-x * d) + 0.22 * Math.sin(TAU * f * 2 * x) * Math.exp(-x * d * 1.6)) * Math.min(1, x * 1200), { g: 0.2 * g, to: "lead", pan, rev: 0.22, dly: 0.2 }); };
/** A plucked line (Karplus-Strong). */
const pluck = (t: number, m: number, g = 1, pan = 0, o: Put & { damp?: number; bright?: number } = {}) => { const f = hz(m), len = SR / f - 0.5, L = Math.floor(len), fr = len - L, b = new Float32Array(L + 2), lp = new F(); for (let i = 0; i < b.length; i++) b[i] = lp.run(noise(), o.bright ?? 5200, 0.6).lp; let i = 0, last = 0; put(t, 1.2, () => { const a = b[i % b.length], c = b[(i + 1) % b.length], v = a * (1 - fr) + c * fr; const y = (v * 0.52 + last * 0.48) * (o.damp ?? 0.993); last = v; b[i % b.length] = y; i++; return v; }, { g: 0.7 * g, to: "music", pan, rev: 0.14, dly: 0.12, ...o }); };
/** Detuned saws through a falling filter: the chord hits. */
const stab = (t: number, ms: number[], d = 0.4, g = 1, cut = 4200) => ms.forEach((m, k) => [-1, 1].forEach((side) => { const s = [new Saw(), new Saw(), new Saw()], f = new F(), fr = hz(m); put(t, d + 0.35, (x) => f.run((s[0].run(fr * 1.0035) + s[1].run(fr * 0.9965) + s[2].run(fr * (1 + 0.007 * side))) / 3, 320 + cut * Math.exp(-x * 6 / Math.max(0.4, d * 1.6)), 0.9).lp * Math.min(1, x * 250) * (x > d ? Math.exp(-(x - d) * 14) : 1), { g: 0.25 * g, to: "music", pan: side * (0.6 + 0.08 * k), rev: 0.24 }); }));
const pad = (t: number, d: number, ms: number[], g = 1, cut = 1100, att = 0.5) => ms.forEach((m, k) => [-1, 1].forEach((side) => { const s = [new Saw(), new Saw()], f = new F(), fr = hz(m), w = rnd() * 6; put(t, d + 0.7, (x) => f.run((s[0].run(fr * (1 + 0.003 * side)) + s[1].run(fr * (1 - 0.0045 * side))) / 2, cut * (0.8 + 0.25 * Math.sin(x * 1.3 + w)), 0.7).lp * Math.min(1, x / att) * (x > d ? Math.exp(-(x - d) * 5) : 1), { g: 0.11 * g, to: "music", pan: side * (0.85 - 0.1 * k), rev: 0.35 }); }));
/** A sung syllable: saw through three formants. */
const VOWEL: Record<string, number[]> = { a: [800, 1250, 2600], e: [480, 1900, 2550], i: [300, 2250, 3000], o: [480, 860, 2500], u: [330, 750, 2350] };
const vox = (t: number, m: number, v: string, g = 1, pan = 0) => { const s = new Saw(0), fs = [new F(), new F(), new F()], fr = hz(m), F0 = VOWEL[v]; put(t, 0.24, (x) => { const y = s.run(fr * (1 - 0.06 * Math.exp(-x * 60) + 0.006 * Math.sin(x * 40))); return (fs[0].run(y, F0[0], 7).bp + 0.6 * fs[1].run(y, F0[1], 9).bp + 0.35 * fs[2].run(y, F0[2], 9).bp) * Math.min(1, x * 160) * Math.exp(-x * 11); }, { g: 0.3 * g, to: "lead", pan, rev: 0.24, dly: 0.2 }); };

const whoosh = (a: number, peak: number, b: number, f0: number, f1: number, g = 1, p0 = 0, p1 = 0) => { const f = new F(), h = new F(), D = b - a; put(a, D, (x) => { const k = a + x, e = k < peak ? ((k - a) / (peak - a)) ** 2.2 : Math.max(0, 1 - (k - peak) / (b - peak)) ** 1.8, c = f0 * (f1 / f0) ** (x / D); const n = noise(); return (f.run(n, c, 1.3).bp + 0.35 * h.run(n, c * 2.6, 1).bp) * e; }, { g: 0.8 * g, pan: (x) => lerp(p0, p1, x / D), rev: 0.18 }); };
const swish = (t: number, g = 1, dirn = 1) => whoosh(t - 0.05, t + 0.03, t + 0.16, 1400, 4200, 0.42 * g, -0.6 * dirn, 0.6 * dirn);
const boom = (t: number, g = 1) => { const o = sine(); put(t, 1.7, (x) => Math.tanh(o(34 + 46 * Math.exp(-x * 5)) * 1.4 * Math.exp(-x * 2.5) * Math.min(1, x * 200)), { g: 0.62 * g }); };
const zip = (a: number, b: number, f0: number, f1: number, g = 1) => { const s = new Saw(0), f = new F(), D = b - a; put(a, D, (x) => { const k = x / D, fr = f0 * (f1 / f0) ** k; return f.run(s.run(fr), fr * 3, 2).bp * (0.3 + 0.7 * k); }, { g: 0.2 * g, rev: 0.2 }); };
const tick = (t: number, g = 1, pan = 0, f = 2900) => { const b = new F(); put(t, 0.03, (x) => b.run(noise(), f, 2.4).bp * Math.exp(-x * 210) + 0.3 * Math.sin(TAU * f * 0.42 * x) * Math.exp(-x * 260), { g: 0.5 * g, pan, rev: 0.05 }); };
const tok = (t: number, m: number, g = 1, pan = 0) => { const f = hz(m); put(t, 0.12, (x) => (Math.sin(TAU * f * x) + 0.6 * Math.sin(TAU * f * 2.71 * x)) * Math.exp(-x * 48) + 0.25 * noise() * Math.exp(-x * 500), { g: 0.3 * g, pan, rev: 0.16 }); };
const riser = (a: number, b: number, g = 1) => { const f = new F(), s = new Saw(0), s2 = new Saw(0.4), h = new F(), D = b - a; put(a, D, (x) => { const k = x / D, fr = 110 * 2 ** (k * 2); return f.run(noise(), 300 * 26 ** k, 1.6).bp * 0.55 * k ** 1.5 + h.run(s.run(fr) + s2.run(fr * 1.006), 250 + 3500 * k * k, 1.2).lp * 0.16 * k; }, { g: 0.7 * g, rev: 0.2 }); };
// ------------------------------------------------------------------ metal: what the blocks sound like
/** A struck bar of steel: partials that don't agree with each other. */
const clang = (t: number, m: number, g = 1, pan = 0, d = 9) => { const f = hz(m), P = [1, 2.76, 5.4, 8.93]; put(t, 0.9, (x) => P.reduce((s, p, i) => s + (Math.sin(TAU * f * p * x) * Math.exp(-x * d * (1 + i * 0.7))) / (1 + i * 0.9), 0) * Math.min(1, x * 1500) + 0.35 * noise() * Math.exp(-x * 260), { g: 0.24 * g, pan, rev: 0.26 }); };
/** Many blocks moving at once; `k` gives how thick the crowd is over its length. */
const swarm = (a: number, b: number, rate: number, g: number, k: (x: number) => number, lo = 74, hi = 98) => { for (let t = a; t < b; t += -Math.log(1 - rnd() * 0.98) / rate) { const e = k(ramp(t, a, b)); if (e > 0.02) clang(t, lerp(lo, hi, rnd()), 0.2 * g * e * (0.4 + 0.6 * rnd()), rnd() * 1.8 - 0.9, 24); } };
/** A picture falls into place. */
const lock = (t: number, g = 1) => { boom(t, 1.15 * g); kick(t, 1.1 * g); tok(t, 48, 1.3 * g); clang(t, 57, 0.7 * g, 0, 6); crash(t, 0.8 * g); swarm(t - 0.5, t, 90, 1.1 * g, (x) => x * x); whoosh(t - 0.7, t - 0.02, t + 0.12, 300, 5200, 1.1 * g, -0.4, 0.2); };
/** The three notes: read, add, write. */
const THREE = [69, 74, 78];
const three = (t: number, step: number, g = 1, up = 0) => THREE.forEach((m, i) => { toy(t + i * step, m + up, 1.15 * g, -0.25 + i * 0.25); bell(t + i * step, m + 12 + up, 0.85 * g, 0.25 - i * 0.25, 5); marimba(t + i * step, m - 12 + up, 0.7 * g); });
const heartbeat = (t: number, g = 1) => { const lub = (a: number, f: number, h: number) => { const o = sine(); put(a, 0.3, (x) => o(f * (1 + 0.8 * Math.exp(-x * 40))) * Math.exp(-x * 15) * Math.min(1, x * 300), { g: 0.8 * h }); }; lub(t, 52, g); lub(t + 0.2, 60, 0.7 * g); };
const drone = (a: number, b: number, m: number, g = 1) => { for (const side of [-1, 1]) { const s = new Saw(), f = new F(), o = sine(); put(a, b - a, (x) => (f.run(s.run(hz(m) * (1 + 0.003 * side)), 260 + 160 * Math.sin(x * 1.1 + side), 1.6).lp + 0.5 * o(hz(m - 12))) * Math.min(1, x / 0.4, (b - a - x) / 0.25), { g: 0.055 * g, pan: side * 0.7, to: "amb" }); } };

// ------------------------------------------------------------------ the score: D major, 112.5 BPM
const CH: Record<string, { r: number; v: number[] }> = { D: { r: 38, v: [57, 62, 66, 69] }, G: { r: 43, v: [59, 62, 67, 71] }, A: { r: 45, v: [57, 61, 64, 69] }, Bm: { r: 35, v: [59, 62, 66, 71] }, Em: { r: 40, v: [59, 64, 67, 71] }, Dm: { r: 38, v: [57, 62, 65, 69] }, Bb: { r: 34, v: [58, 62, 65, 70] } };
const S16 = BEAT / 4;
function groove(from: number, to: number, prog: string[], len: number, o: { kick?: number; clap?: number; hats?: number; bass?: number; chord?: number } = {}) {
  const { kick: K = 1, clap: C = 1, hats: H = 1, bass: Q = 1, chord: X = 1 } = o, n = Math.round((to - from) / S16), b0 = Math.round(from / S16);
  for (let i = 0; i < n; i++) { const t = from + i * S16, s = (b0 + i) % 16, c = CH[prog[Math.floor((t - from) / len + 1e-6) % prog.length]];
    if (K && [0, 4, 8, 12].includes(s)) kick(t, K); if (C && (s === 4 || s === 12)) clap(t, C); if (H) { if (s % 4 === 2) hat(t, 0.9 * H, true); else hat(t, (s % 2 ? 0.4 : 0.65) * H); if (s % 2) shaker(t, 0.55 * H); }
    if (Q && [0, 3, 6, 8, 11, 14].includes(s)) bass(t, c.r + ([6, 14].includes(s) ? 12 : 0), s % 8 ? 0.1 : 0.17, Q); if (X && [0, 3, 6, 10].includes(s)) stab(t, c.v, 0.1, (s ? 0.75 : 0.95) * X, 3800); if (X && [2, 7, 12].includes(s)) c.v.slice(1).forEach((m, k) => pluck(t + k * 0.009, m + 12, 0.24 * X, 0.5 - 0.5 * k)); }
}
const rollTo = (a: number, b: number, g = 1) => { for (let t = a; t < b - 0.01; t += ramp(t, a, b) < 0.5 ? S16 * 2 : S16) snare(t, g * (0.3 + 0.7 * ramp(t, a, b))); };

// the game
groove(0, S.side, ["D", "A"], BEAT * 2, { clap: 0.8 }); for (let i = 0; i < 6; i++) tok(0.06 + i * 0.17, 74 + (i % 2) * 5, 0.5, -0.6 + i * 0.1); zip(PICK - 0.62, PICK - 0.3, 260, 900, 0.8); [66, 69, 74].forEach((m, i) => toy(i * BEAT, m, 0.7)); three(PICK, 0.085, 1.15); whoosh(PICK + 0.1, S.side - 0.02, S.side + 0.05, 5000, 260, 0.8);
// the camera leaves the point
boom(S.side, 1.4); clang(S.side, 45, 1.2, 0, 3); crash(S.side, 0.9); whoosh(S.side, S.side + 0.5, S.side + 2.4, 900, 180, 1.3, -0.6, 0.7); swarm(S.side, S.side + 3.2, 70, 1.3, (x) => (1 - x) ** 1.3 * 0.9 + 0.12); drone(S.side, B.turns[0], 38, 1.2); pad(S.side + 0.3, BAR * 2 - 0.6, [50, 57, 60, 65], 0.9, 900, 0.8);
for (let i = 0; i < 4; i++) heartbeat(S.side + BEAT * (2 + i * 2), 0.5); [69, 73, 80].forEach((m, i) => clang(S.side + BEAT * 5 + i * 0.13, m, 0.5, -0.4 + i * 0.4)); whoosh(S.bars - 0.25, S.bars, S.bars + 0.3, 300, 2600, 0.9);
// the question, the answer
clang(S.bars, 50, 1, 0, 5); [0, 1, 2, 3].forEach((i) => clang(S.bars + BEAT * i + S16, [62, 61, 65, 60][i], 0.55, -0.5 + i * 0.33)); bass(S.bars, 38, 0.5, 0.7); for (let t = S.bars; t < B.answer - 0.3; t += BEAT) tick(t, 0.6, 0.3, 2100); pad(B.ask, BEAT * 3.6, [50, 57, 62, 64], 1, 1000, 0.5);
boom(B.answer, 0.9); kick(B.answer); stab(B.answer, CH.D.v, 0.7, 0.9, 4800); pad(B.answer, BEAT * 2.8, CH.D.v, 1.2, 1800, 0.05); groove(B.answer, B.turns[0], ["D"], BAR, { clap: 0.5, hats: 0.5, chord: 0, bass: 0.7 });
B.turns.forEach((t, i) => { clang(t, 45 + 2 * i, 0.9, -0.3 + 0.3 * i, 7); tom(t, 41 + 2 * i, 0.9); whoosh(t - 0.05, t + 0.06, t + 0.3, 500, 1700, 0.7); const m = THREE[i]; toy(t, m, 1.3); bell(t, m + 12, 0.95, 0, 4); marimba(t, m - 12, 0.9); });
groove(B.turns[0], B.what, ["D", "G", "A"], BEAT, { hats: 0.7, clap: 0.6, chord: 0.6 }); stab(B.what, [57, 61, 64, 67], 0.3, 0.8, 3000); zip(B.what + 0.05, B.what + 0.35, 330, 560, 0.7);
// the names
groove(B.names, B.fly, ["Bm", "G"], BEAT * 2, { chord: 0.6 }); for (let i = 0; i < 8; i++) { const t = B.names + 0.1 + i * 0.165; swish(t, 0.8, -1); tok(t, 62 + [0, 4, 7, 11, 12, 16, 19, 23][i], 0.7, 0.6 - i * 0.15); } whoosh(B.land - 0.45, B.land, B.land + 0.1, 400, 3200, 1); tok(B.land, 50, 1.4); clang(B.land, 62, 0.8, 0, 5); kick(B.land, 1.1); boom(B.land, 0.5); bell(B.land, 90, 0.9, 0.1, 4);
riser(B.fly - 0.2, S.poster - 0.13, 1.1); rollTo(B.fly, S.poster - 0.13, 0.9);
// can += 1
lock(S.poster, 1); stab(S.poster, [50, 57, 62, 66, 69, 74], 1.2, 1.15, 6200); pad(S.poster, BEAT * 4.6, [50, 57, 62, 66, 69], 1.3, 2400, 0.05); three(S.poster, BEAT / 4, 1.2); groove(P.meaning, P.pop, ["D", "G", "A"], BEAT * 2, { chord: 0.55 }); three(P.meaning + BEAT, BEAT / 4, 0.6, 12);
boom(P.pop, 1); three(P.pop, 0.07, 1.1, 12); zip(P.pop, P.pop + 0.35, 180, 900, 1); swarm(P.pop, P.pop + 1, 80, 1.1, (x) => 1 - x); whoosh(P.pop + 0.3, P.pop + 0.78, P.pop + 0.95, 300, 5000, 1.2);
// one command
boom(S.all, 0.8); stab(S.all, CH.Bm.v, 0.5, 0.8, 3000); drone(S.all, A.go, 35, 0.8); groove(at(10), A.go, ["Bm", "G", "Bm", "A"], BEAT * 2, { kick: 0.7, clap: 0, hats: 0.6, chord: 0.25, bass: 0.8 });
{ const n = tr.command.length; [...tr.command].forEach((c, i) => { if (c === " ") return; const t = lerp(A.type, A.typed, i / n) + 0.1; tick(t, 0.85, -0.4 + (0.8 * i) / n, 2100 + 500 * rnd()); tok(t, 74 + [0, 2, 4, 7, 9][i % 5], 0.35, -0.4 + (0.8 * i) / n); }); } rollTo(A.typed, A.go, 0.6);
clang(A.go, 38, 1.4, 0, 4); boom(A.go, 1.1); tom(A.go, 36, 1.1); stab(A.go, CH.G.v, 0.4, 1, 5000); riser(A.go + 0.05, A.lock - 0.13, 1.3); swarm(A.go + 0.1, A.lock - 0.02, 150, 1.3, (x) => 0.25 + 0.75 * x); for (let i = 0; i < 12; i++) if (A.go + i * S16 * 1.25 < A.lock - 0.2) kick(A.go + i * S16 * 1.25, 0.6); rollTo(A.go + BEAT, A.lock - 0.13, 0.9);
// the whole game
lock(A.lock, 1.15); stab(A.lock, [50, 57, 62, 66, 69, 74, 78], 1.3, 1.2, 6500); groove(A.lock + BEAT, S.ports, ["D", "G", "A"], BEAT * 2, {}); three(A.lock + 0.32, 0.085, 1.1); [A.count, A.read, A.time].forEach((t) => { crash(t, 0.4); stab(t, CH.D.v.map((m) => m + 12), 0.2, 0.7, 5000); }); [78, 81, 83, 81, 86, 85, 81, 78, 81, 83, 86, 90].forEach((m, i) => bell(at(13, 1) + i * BEAT * 0.5, m, 0.85, i % 2 ? 0.3 : -0.3));
// Android, iOS
lock(S.ports, 0.7); groove(S.ports, S.night, ["Bm", "G", "D", "A"], BEAT * 4, {}); whoosh(S.ports + 0.8, S.ports + 1.4, K.ios, 400, 3000, 1.2, 0.7, -0.7); swarm(S.ports + 0.8, K.ios - 0.4, 60, 1, (x) => 1 - x); lock(K.ios, 0.8); three(K.ios, 0.085, 0.8); swarm(K.ios + 1.1, S.cs, 60, 0.8, (x) => x);
// C#
for (let i = 0; i < 10; i++) clang(S.cs + 0.1 + i * 0.03, 60 + i, 0.4, -0.8 + i * 0.17, 14); for (let i = 0; i < 8; i++) { const t = K.share - 0.28 + i * 0.0667; clang(t, 66 + [0, 2, 4, 7, 9, 12, 14, 16][i], 0.55, -0.7 + i * 0.2, 10); toy(t, 74 + [0, 2, 4, 7, 9, 12, 14, 16][i], 0.7, -0.7 + i * 0.2); } [0, 0.13].forEach((d, i) => { clang(K.rest + d, 50 - i * 2, 0.8, -0.3 + i * 0.6, 6); tom(K.rest + d, 43 - i * 2, 0.8); });
// a single file
[0, 0.14].forEach((d) => swish(S.single + d, 1)); whoosh(K.one - 0.32, K.one, K.one + 0.05, 2600, 300, 1); boom(K.one, 1); clang(K.one, 41, 1.2, 0, 5); three(K.one + BEAT, 0.085, 0.8);
// quiet
boom(S.night, 0.4); pad(S.night, BEAT * 5.6, [50, 57, 61, 66, 69], 1.6, 1400, 0.5); pad(NIGHT.up, BEAT * 2, [55, 59, 62, 69], 1.4, 1800, 0.4); for (let t = S.night; t < S.logo; t += 1.0667) heartbeat(t, 0.8); [[1, 81], [2, 78], [3, 76], [4, 74], [5, 81]].forEach(([b, m]) => { toy(S.night + BEAT * b, m, 0.75, 0.1); marimba(S.night + BEAT * b, m - 12, 0.5, -0.2, { rev: 0.5 }); });
riser(S.logo - 0.2, L.lock - 0.13, 1.2); swarm(S.logo, L.lock - 0.02, 110, 1.2, (x) => 0.15 + 0.85 * x); rollTo(S.logo + BEAT, L.lock - 0.13, 0.8); drone(S.logo - 0.4, L.lock - 0.1, 33, 1);
// the name
lock(L.lock, 1.2); stab(L.lock, [50, 57, 62, 66, 69, 74, 78], 1.6, 1.2, 6500); pad(L.lock, BEAT * 7, [50, 57, 62, 66, 69, 73], 1.4, 2400, 0.05); three(L.lock, BEAT / 2, 1.3); groove(L.lock + BEAT * 2, L.cat, ["G", "A"], BEAT * 2, { chord: 0.7 }); [L.tag, L.cat].forEach((t) => { crash(t, 0.5); kick(t); }); stab(L.cat, [50, 57, 62, 66, 69, 74], 1.6, 1.1, 5200); bass(L.cat, 38, 1, 1); pad(L.cat, BEAT * 3.2, [50, 57, 62, 66, 69], 1.4, 2000, 0.05); three(L.cat, BEAT / 4, 1, 12); heartbeat(L.cat + BEAT * 2.5, 1);

// ------------------------------------------------------------------ effects and master
/** Echo on dotted eighths, left and right in turn. */
{ const d = Math.round(BEAT * 0.75 * SR), a = new Float32Array(N), b = new Float32Array(N), f = new F(), h = new F(); for (let i = 0; i < N; i++) { const x = dly.L[i], bl = i >= d ? b[i - d] : 0, al = i >= d ? a[i - d] : 0; a[i] = x + f.run(bl, 3800, 0.6).lp * 0.42; b[i] = h.run(al, 3800, 0.6).lp * 0.42; bus.lead.L[i] += al * 0.75; bus.lead.R[i] += bl * 0.75; rev.L[i] += al * 0.1; rev.R[i] += bl * 0.1; } }
/** Room: eight delay lines that feed each other. */
const room = mk(); { const len = [1423, 1877, 2251, 2633, 3089, 3571, 4111, 4657], b = len.map((l) => new Float32Array(l)), lp = new Float32Array(8), v = new Float32Array(8), pre = 900, hp = [new F(), new F()]; for (let i = 0; i < N; i++) { const l = i >= pre ? hp[0].run(rev.L[i - pre], 220, 0.7).hp : 0, r = i >= pre ? hp[1].run(rev.R[i - pre], 220, 0.7).hp : 0; let sum = 0; for (let k = 0; k < 8; k++) { const y = b[k][i % len[k]]; lp[k] += (y - lp[k]) * 0.42; v[k] = lp[k] * (10 ** ((-3 * len[k]) / SR / 1.7)); sum += v[k]; } for (let k = 0; k < 8; k++) b[k][i % len[k]] = v[k] - sum * 0.25 + (k % 2 ? r : l) * 0.5; room.L[i] = (v[0] + v[2] - v[4] + v[6]) * 0.9; room.R[i] = (v[1] - v[3] + v[5] + v[7]) * 0.9; } }

/** How far the music's filter is open: shut among the bytes, open where things can be read. */
const cutoff = (t: number) => { const o = 19000; if (t < S.side) return o; if (t < B.answer) return lerp(520, 900, ramp(t, S.side, B.answer)); if (t < B.turns[0]) return 2400; if (t < S.poster - 0.03) return lerp(2400, 9000, ramp(t, B.turns[0], S.poster)); if (t > S.night && t < L.lock - 0.03) return lerp(1500, 5200, ramp(t, NIGHT.up, L.lock) ** 2); return o; };
const duck = new Float32Array(N); for (const t of kicks) for (let i = 0, j = Math.round(t * SR); i < SR * 0.3 && j < N; i++, j++) duck[j] = Math.max(duck[j], Math.min(1, i / 60) * Math.exp((-i / SR) * 13));
const gate = (t: number) => [S.side, S.poster, A.lock, L.lock].reduce((g, h) => (t > h - 0.13 && t < h - 0.004 ? g * Math.max(0, 1 - (t - h + 0.13) / 0.03) : g), 1); // a held breath before each lock
const outL = new Float32Array(N), outR = new Float32Array(N); { const f = Array.from({ length: 4 }, () => new F()), h = [new F(), new F()], G = { drums: 1, bass: 0.92, music: 0.92, lead: 0.95, fx: 0.86, amb: 2.7 }; let c = 19000;
  for (let i = 0; i < N; i++) { const t = i / SR; c += (cutoff(t) - c) * 0.004; const d = 1 - 0.5 * duck[i], g = gate(t), ml = ((bus.music.L[i] * G.music + bus.lead.L[i] * G.lead) * d + bus.bass.L[i] * G.bass * (1 - 0.62 * duck[i]) + bus.drums.L[i] * G.drums) * g, mr = ((bus.music.R[i] * G.music + bus.lead.R[i] * G.lead) * d + bus.bass.R[i] * G.bass * (1 - 0.62 * duck[i]) + bus.drums.R[i] * G.drums) * g;
    const wet = c < 17000, l = wet ? f[1].run(f[0].run(ml, c, 0.8).lp, c * 1.4, 0.6).lp * 1.12 : (f[0].run(ml, c, 0.8), f[1].run(f[0].lp, 19000, 0.6), ml), r = wet ? f[3].run(f[2].run(mr, c, 0.8).lp, c * 1.4, 0.6).lp * 1.12 : (f[2].run(mr, c, 0.8), f[3].run(f[2].lp, 19000, 0.6), mr);
    const fade = Math.min(1, (DURATION - t) / 0.6) ** 1.5; outL[i] = h[0].run(l + bus.fx.L[i] * G.fx + bus.amb.L[i] * G.amb + room.L[i] * 0.55 * (0.3 + 0.7 * g), 28, 0.7).hp * fade; outR[i] = h[1].run(r + bus.fx.R[i] * G.fx + bus.amb.R[i] * G.amb + room.R[i] * 0.55 * (0.3 + 0.7 * g), 28, 0.7).hp * fade; } }

/** Glue: a slow, gentle compressor over everything. */
{ let e = 0; for (let i = 0; i < N; i++) { const p = Math.max(outL[i] ** 2, outR[i] ** 2); e += (p - e) * (p > e ? 1 / (0.012 * SR) : 1 / (0.16 * SR)); const db = 10 * Math.log10(e + 1e-9), over = Math.max(0, db + 15), g = 10 ** ((-over * 0.42) / 20); outL[i] *= g; outR[i] *= g; } }
/** Loudness as in ITU-R BS.1770 (gated), good enough to set the level; ffmpeg checks it afterwards. */
function lufs(L: Float32Array, R: Float32Array) { const k = (x: Float32Array) => { const y = new Float32Array(N); let a1 = 0, a2 = 0, b1 = 0, b2 = 0, c1 = 0, c2 = 0, d1 = 0, d2 = 0; for (let i = 0; i < N; i++) { const v = x[i], u = 1.53512485958697 * v - 2.69169618940638 * a1 + 1.19839281085285 * a2 + 1.69065929318241 * b1 - 0.73248077421585 * b2; a2 = a1; a1 = v; b2 = b1; b1 = u; const w = u - 2 * c1 + c2 + 1.99004745483398 * d1 - 0.99007225036621 * d2; c2 = c1; c1 = u; d2 = d1; d1 = w; y[i] = w * w; } return y; }, a = k(L), b = k(R), W = 0.4 * SR, H = 0.1 * SR, z: number[] = []; for (let i = 0; i + W <= N; i += H) { let s = 0; for (let j = 0; j < W; j++) s += a[i + j] + b[i + j]; z.push(s / W); } const l = (v: number) => -0.691 + 10 * Math.log10(v + 1e-12), m = (v: number[]) => v.reduce((p, q) => p + q, 0) / v.length, g1 = z.filter((v) => l(v) > -70), rel = l(m(g1)) - 10; return l(m(g1.filter((v) => l(v) > rel))); }
/** Peak limiter with 4 ms of look-ahead; peaks between samples are estimated by interpolation. */
function limit(L: Float32Array, R: Float32Array, gain: number, ceil: number) { const A = Math.round(0.004 * SR), need = new Float32Array(N), l = new Float32Array(N), r = new Float32Array(N); const pk = (x: Float32Array, i: number) => { const a = x[i - 1] ?? 0, b = x[i], c = x[i + 1] ?? 0, d = x[i + 2] ?? 0; let m = Math.abs(b); for (const t of [0.25, 0.5, 0.75]) m = Math.max(m, Math.abs(b + 0.5 * t * (c - a + t * (2 * a - 5 * b + 4 * c - d + t * (3 * (b - c) + d - a))))); return m; }; for (let i = 0; i < N; i++) need[i] = Math.min(1, ceil / (gain * Math.max(pk(L, i), pk(R, i)) + 1e-9)); let g = 1; const q: number[] = []; let head = 0; const smooth: number[] = new Array(A).fill(1); let sum = A;
  for (let i = 0; i < N + A; i++) { const v = i < N ? need[i] : 1; while (q.length > head && need[q[q.length - 1]] >= v) q.pop(); if (i < N) q.push(i); while (q[head] < i - A) head++; const m = q.length > head ? need[q[head]] : 1; g = m < g ? m : g + (m - g) * (1 / (0.09 * SR)); sum += g - smooth[i % A]; smooth[i % A] = g; const j = i - A; if (j >= 0) { const k = gain * (sum / A); l[j] = L[j] * k; r[j] = R[j] * k; } } return [l, r]; }
const TARGET = -14, CEIL = 10 ** (-1.6 / 20); let gain = 10 ** ((TARGET - lufs(outL, outR)) / 20), fin = limit(outL, outR, gain, CEIL); for (let i = 0; i < 3; i++) { gain *= 10 ** ((TARGET - lufs(fin[0], fin[1])) / 20); fin = limit(outL, outR, gain, CEIL); }

const wav = (file: string, L: Float32Array, R: Float32Array) => { const b = Buffer.alloc(44 + N * 6); b.write("RIFF", 0); b.writeUInt32LE(36 + N * 6, 4); b.write("WAVEfmt ", 8); b.writeUInt32LE(16, 16); b.writeUInt16LE(1, 20); b.writeUInt16LE(2, 22); b.writeUInt32LE(SR, 24); b.writeUInt32LE(SR * 6, 28); b.writeUInt16LE(6, 32); b.writeUInt16LE(24, 34); b.write("data", 36); b.writeUInt32LE(N * 6, 40); let over = 0; for (let i = 0; i < N; i++) { for (const [k, x] of [L[i], R[i]].entries()) { if (Math.abs(x) >= 1) over++; b.writeIntLE(Math.round(clamp(x, -1, 1) * 8388607), 44 + i * 6 + k * 3, 3); } } return Bun.write(file, b).then(() => over); };
const clipped = await wav(join(dir, "soundtrack.wav"), fin[0], fin[1]); console.log(`soundtrack.wav · ${lufs(fin[0], fin[1]).toFixed(1)} LUFS · gain ${(20 * Math.log10(gain)).toFixed(1)} dB · samples at full scale: ${clipped}`);
if (process.argv.includes("--stems")) for (const [k, b] of Object.entries({ ...bus, room })) await wav(join(dir, `stem-${k}.wav`), b.L, b.R);
