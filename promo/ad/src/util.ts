// Pure helpers. Everything in the film is a function of time, so nothing here keeps state.
export const clamp = (x: number, a = 0, b = 1) => Math.min(b, Math.max(a, x));
export const lerp = (a: number, b: number, k: number) => a + (b - a) * k;
export const ramp = (t: number, a: number, b: number) => clamp((t - a) / (b - a));
export const smooth = (t: number, a = 0, b = 1) => { const k = ramp(t, a, b); return k * k * (3 - 2 * k); };
export const smoother = (t: number, a = 0, b = 1) => { const k = ramp(t, a, b); return k * k * k * (k * (k * 6 - 15) + 10); };
export const outCubic = (k: number) => 1 - (1 - clamp(k)) ** 3;
export const outQuint = (k: number) => 1 - (1 - clamp(k)) ** 5;
export const outExpo = (k: number) => (k >= 1 ? 1 : k <= 0 ? 0 : 1 - 2 ** (-10 * k));
export const inCubic = (k: number) => clamp(k) ** 3;
export const inOut = (k: number, p = 3) => { k = clamp(k); return k < 0.5 ? 0.5 * (2 * k) ** p : 1 - 0.5 * (2 - 2 * k) ** p; };
export const outBack = (k: number, s = 1.7) => { k = clamp(k) - 1; return 1 + (s + 1) * k ** 3 + s * k * k; };
/** 0 → 1 with a damped overshoot; `t` in seconds since the hit. */
export const spring = (t: number, freq = 3, damp = 6) => (t <= 0 ? 0 : 1 - Math.exp(-damp * t) * Math.cos(freq * 2 * Math.PI * t));
/** A kick that decays back to 0. */
export const ring = (t: number, freq = 3, damp = 5) => (t <= 0 ? 0 : Math.exp(-damp * t) * Math.sin(freq * 2 * Math.PI * t));
export const pulse = (t: number, at: number, dur: number) => { const k = (t - at) / dur; return k < 0 || k > 1 ? 0 : Math.sin(k * Math.PI); };
export const hash = (n: number) => { const s = Math.sin(n * 127.1 + 311.7) * 43758.5453; return s - Math.floor(s); };
export const rng = (seed: number) => { let s = seed >>> 0; return () => { s = (s + 0x6d2b79f5) >>> 0; let t = Math.imul(s ^ (s >>> 15), 1 | s); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; }; };
export const halton = (i: number, b: number) => { let f = 1, r = 0; while (i > 0) { f /= b; r += f * (i % b); i = Math.floor(i / b); } return r; };
/** Smooth noise in −1…1. */
export const vnoise = (x: number) => { const i = Math.floor(x), f = x - i, k = f * f * (3 - 2 * f); return lerp(hash(i), hash(i + 1), k) * 2 - 1; };
