// 32–42.7 s · what it takes and what it gives: Android and iOS, C# where it can, a single file.
import * as THREE from "three";
import type { Copy } from "../../copy";
import { K, S } from "../../timeline";
import { Blocks, cut, poster } from "../blocks";
import { M, View, type Look } from "../engine";
import { CORAL, CREAM, HEART, INK, PLUM, STEEL, SUN, V, fit, pin, turn, type } from "../type";
import { inOut, lerp, ramp, ring, smooth, spring } from "../util";
import { box } from "../world";
import { COLD, wide } from "./open";

export function ports(c: Copy) {
  const v = new View({ ...COLD, top: "#ff9b6a", mid: "#ffc58a", low: "#e8703f", sky: "#ffd9b0" }); const R = 14, F = 36;
  const card = (bg: string, fg: string, big: string, small: string) => poster((x) => { x.fillStyle = bg; x.fillRect(0, 0, 1920, 1080); x.fillStyle = fg; x.textAlign = "center"; x.font = "800 400px Display"; const w = x.measureText(big).width; x.font = `800 ${Math.min(440, (400 * 1500) / w)}px Display`; x.fillText(big, 960, 640); x.font = "700 64px Mono"; x.fillText(small, 960, 800); });
  const mk = (pic: THREE.Texture, pos: THREE.Vector3, seed: number, steel: string) => { const b = new Blocks({ cells: cut(620, 16 / 9, (x, y) => 0.5 + 2.2 * (Math.abs(y + 0.05) < 0.45 && Math.abs(x) < 0.85 ? 1 : 0), seed), pos, look: V(), dist: R, fov: wide(F), near: 0.55, far: 1.65, bevel: 0.0025, len: 1.3, seed, steel }); b.u.uPic.value = pic; v.add(b.mesh); return b; };
  const Ea = V(0, 0, R), Eb = V(R, 0, 0), a = mk(card(SUN, PLUM, c.android, "APK · AAB"), Ea, 3, "#5a4038"), b = mk(card(CREAM, HEART, c.ios, "IPA"), Eb, 8, "#5a4038"); v.sunSize = 16;
  v.update = (t) => {
    const f = inOut(ramp(t, S.ports + 0.85, K.ios - 0.02), 2.6), g = ramp(t, K.ios + 1.1, S.cs) ** 2, an = (f * Math.PI) / 2 + g * 0.5, r = R + 3.2 * Math.sin(f * Math.PI) - 2.5 * g, z = smooth(t, S.ports, S.ports + 0.85) * 0.35; v.cam = { pos: V(Math.sin(an) * (r - (f > 0 ? z * (1 - f) : z)), 2.6 * Math.sin(f * Math.PI) + g, Math.cos(an) * (r - z * (1 - f))), look: V(), fov: F, ap: 0.12 * Math.sin(f * Math.PI), focus: r, roll: 0.1 * Math.sin(f * Math.PI) }; if (f >= 1 && g <= 0) v.cam.pos = Eb.clone();
    a.u.uK.value = smooth(t, S.ports + 0.8, S.ports + 1.25); a.u.uBake.value = 1 - smooth(t, S.ports + 0.85, S.ports + 1.2); a.u.uSize.value = 1 - smooth(f, 0.35, 0.72); a.mesh.visible = f < 0.72;
    b.mesh.visible = f > 0.22; b.u.uSize.value = smooth(f, 0.22, 0.6); b.u.uK.value = 1 - smooth(t, K.ios - 0.16, K.ios + 0.1) * (1 - smooth(g, 0, 0.6)); b.u.uBake.value = smooth(t, K.ios - 0.3, K.ios - 0.02) * (1 - smooth(g, 0, 0.3));
  }; return v;
}

export function csharp(c: Copy) {
  const look: Look = { top: "#ff6a5e", mid: "#ff8f7a", low: "#e8485a", glow: "#fff0dd", glowK: 0.3, sun: "#fff3e2", sunDir: [-0.45, 0.8, 0.6], sunInt: 3.2, sky: "#ffc4b8", skyInt: 1.6, envInt: 0.9, fog: [18, 0.02] }, v = new View(look); v.sunSize = 11; v.sunAt = V(0, 1, 0);
  const floor = new THREE.Mesh(new THREE.PlaneGeometry(200, 120), M({ color: "#f2566a", roughness: 0.75 })); floor.rotation.x = -Math.PI / 2; floor.receiveShadow = true; v.add(floor); const steel = M({ color: STEEL, metalness: 0.65, roughness: 0.34 }), cream = M({ color: CREAM, roughness: 0.32, clearcoat: 0.6 }), ink = M({ color: INK }); void ink;
  const HEXES = ["08 10 40 B9", "E0 03 13 AA", "08 05 00 11", "F4 4F BE A9", "1F 01 09 6B", "C0 03 5F D6", "68 02 40 F9", "28 08 20 1E", "08 10 00 B9", "FD 7B 01 A9"], STAY = [3, 7];
  const cols = HEXES.map((h, i) => { const g = new THREE.Group(), w = 1.06, H = 3.7, b = box(w, H, w, 0.07, steel, 3); g.add(b); h.split(" ").forEach((x, k) => { const q = type(x, { font: "mono", size: 0.36, depth: 0.14, color: "#e9eef7", lift: 0.15 }); q.group.position.set(0, 1.12 - k * 0.86, w / 2 + 0.02); g.add(q.group); });
    const f = new THREE.Group(); f.rotation.y = Math.PI / 2; f.position.x = w / 2; f.add(box(w - 0.08, H - 0.08, 0.08, 0.03, cream, 2)); if (STAY.includes(i)) { f.children[0].visible = false; const q = type(c.restCode, { font: "mono", size: 0.27, depth: 0.16, color: SUN, lift: 0.5 }); q.group.rotation.z = -Math.PI / 2; q.group.position.set(-0.13, 0, 0.03); f.add(q.group); } else { const q = type("C#", { size: 0.44, depth: 0.16, color: HEART, sideColor: PLUM, lift: 0.2 }); q.group.position.set(0, 1.1, 0.06); f.add(q.group); for (let k = 0; k < 5; k++) { const s = box([0.7, 0.5, 0.62, 0.4, 0.55][(k + i) % 5], 0.12, 0.06, 0.03, k % 2 ? M({ color: PLUM }) : M({ color: CORAL }), 2); s.position.set(-0.38 + (s.geometry as any).parameters.width / 2, 0.55 - k * 0.42, 0.06); f.add(s); } } g.add(f); g.position.set((i - 4.5) * 1.22, H / 2, 0); v.add(g); return g; });
  const o = { color: CREAM, sideColor: PLUM, lift: 0.75, depth: 0.32, fogK: 0 }, mk = (s: string, z = 0.95) => { const w = type(s, { ...o, size: fit(s, z, 9) }); v.add(w.group); return w; }, a = mk(c.csharpLine, 0.95), b = mk(c.share), d = mk(c.rest), nt = type(c.csNote, { ...o, size: 0.165, depth: 0.1 }); v.add(nt.group);
  v.update = (t) => {
    const q = t - S.cs, k = smooth(t, K.rest - 0.1, K.rest + 0.7), pos = V(lerp(-2.6, 1.2, smooth(q, 0, 4.2)) + 1.5 * k, 2.9, 14.2 - 0.9 * smooth(q, 0, 3) - 1.4 * k); v.cam = { pos, look: V(0.5 * k, 3.15, 0), fov: 36, ap: 0.08, focus: pos.z };
    cols.forEach((g, i) => { const st = STAY.includes(i), n = [0, 1, 2, -1, 3, 4, 5, -1, 6, 7][i], h = st ? K.rest + (i === 7 ? 0.13 : 0) : K.share - 0.32 + n * 0.0667, e = Math.min(1.1, spring(t - h, 1.6, 7)); g.rotation.y = -(Math.PI / 2) * e; g.position.y = 1.85 + 0.5 * Math.max(0, ring(t - h, 1.6, 7)) * 0.6; const rise = ramp(q, -0.1 + i * 0.03, 0.4 + i * 0.03); g.position.y -= 4 * (1 - rise) ** 3; g.position.z = st ? 1.2 * k : 0; });
    const y = 0.5, z = 9; turn(nt, t, K.share, 1e9, { step: 0.003 }); pin(nt.group, v.cam, 0, -0.9, z); turn(a, t, S.cs + 0.08, K.share); pin(a.group, v.cam, 0, y, z); turn(b, t, K.share, K.rest); pin(b.group, v.cam, 0, y, z); turn(d, t, K.rest, 1e9); pin(d.group, v.cam, 0, y, z);
  }; return v;
}

export function single(c: Copy) {
  const look: Look = { top: "#ffd15c", mid: "#ffe09a", low: "#ffb84a", glow: "#ffffff", glowK: 0.3, sun: "#fff6e4", sunDir: [-0.55, 0.7, 0.5], sunInt: 3.0, sky: "#fff0cf", skyInt: 1.8, envInt: 1, fog: [16, 0.03] }, v = new View(look); v.sunSize = 9; v.sunAt = V(0, 1, 0);
  const floor = new THREE.Mesh(new THREE.PlaneGeometry(200, 120), M({ color: SUN, roughness: 0.8 })); floor.rotation.x = -Math.PI / 2; floor.receiveShadow = true; v.add(floor); const bar = new THREE.Group(), n = type("fathom", { font: "mono", size: 0.8, depth: 0.2, color: CREAM, sideColor: INK, lift: 0.4 }); bar.add(box(6.6, 1.7, 1.7, 0.1, M({ color: STEEL, metalness: 0.65, roughness: 0.32 }), 4), n.group); n.group.position.set(0, -0.38, 0.87); v.add(bar);
  const mk = (s: string) => { const w = type(s, { size: fit(s, 1.15, 9), color: PLUM, sideColor: HEART, lift: 0.05, depth: 0.32, fogK: 0 }); v.add(w.group); return w; }, no = c.noSetup.map(mk), one = mk(c.single);
  v.update = (t) => { const q = t - S.single, y = q < 0.5 ? 0 : 0; void y; const h = ramp(t, K.one - 0.3, K.one); bar.position.set(0, 0.87 + 6.5 * (1 - h * h) + 0.12 * Math.abs(ring(t - K.one, 3, 7)), 0); bar.rotation.set(0, lerp(-0.9, -0.22, h) + 0.12 * q, (1 - h) * 0.2); const pos = V(0.6 - 0.4 * q, 2.5, 13 - 0.3 * q); v.cam = { pos, look: V(0, 2.35, 0), fov: 34, ap: 0.08, focus: 13 }; no.forEach((w, i) => { turn(w, t, K.no[i], K.no[i + 1] ?? K.one, { step: 0.012, dur: 0.26 }); pin(w.group, v.cam, 0, 0.12, 9); }); turn(one, t, K.one, 1e9, { step: 0.014, dur: 0.3 }); pin(one.group, v.cam, 0, 0.36, 9); }; return v;
}
