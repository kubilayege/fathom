// 6.4–21.3 s · three instructions up close. They turn into words, get a name, and with the whole cloud become one sentence.
import * as THREE from "three";
import type { Copy } from "../../copy";
import { B, P, S, BEAT } from "../../timeline";
import { Blocks, cut, poster } from "../blocks";
import { M, View, type Look } from "../engine";
import { CORAL, CREAM, HEART, INK, PLUM, STEEL, SUN, V, fit, pin, turn, type } from "../type";
import { clamp, inOut, lerp, outBack, ramp, ring, smooth, smoother, spring } from "../util";
import { box, heart } from "../world";
import { COLD, wide } from "./open";

/** LDR W8,[X0,#16] · ADD W8,W8,#1 · STR W8,[X0,#16] */
const CODE = [["08", "10", "40", "B9"], ["08", "05", "00", "11"], ["08", "10", "00", "B9"]];
const E1 = V(0, 0, 0), AT = V(-15, 0, -12);
export function read(c: Copy) {
  const look: Look = { ...COLD, sunDir: [-0.62, 0.72, 0.3] }, v = new View(look); v.sunAt = AT.clone(); v.sunSize = 11;
  const pic = poster((x) => { x.fillStyle = CORAL; x.fillRect(0, 0, 1920, 1080); x.fillStyle = CREAM; x.textAlign = "center"; x.textBaseline = "alphabetic"; x.font = "700 330px Mono"; const w = x.measureText(c.sentence).width; x.font = `700 ${(330 * 1480) / w}px Mono`; x.fillText(c.sentence, 960, 590); });
  const cloud = new Blocks({ cells: cut(1100, 16 / 9, (x, y) => 0.5 + 3 * (Math.abs(y) < 0.3 && Math.abs(x) < 0.85 ? 1 : 0), 21), pos: E1, look: V(0, 0, -1), dist: 14, fov: wide(36), near: 0.5, far: 2.1, bevel: 0.0022, len: 1.2, seed: 4 }); cloud.u.uPic.value = pic; v.add(cloud.mesh);
  // the three bars: bytes on the front, words on the next side
  const steel = M({ color: STEEL, metalness: 0.65, roughness: 0.34 }), enamel = M({ color: CORAL, roughness: 0.3, clearcoat: 0.8 }), group = new THREE.Group(); group.position.copy(AT); group.rotation.y = -Math.PI / 2;
  const bars = CODE.map((row, r) => { const g = new THREE.Group(), n = 9.4, h = 1.55; g.add(box(n, h, h, 0.09, steel, 3));
    row.forEach((b, i) => { const w = type(b, { font: "mono", size: 0.78, depth: 0.12, bevel: 0.025, color: "#e9eef7", sideColor: INK, lift: 0.12, fogK: 1 }); w.group.position.set((i - 1.5) * (n / 4), -0.39, h / 2 + 0.03); g.add(w.group); if (i) { const s = box(0.05, h * 0.98, 0.03, 0.01, M({ color: INK }), 1); s.position.set((i - 2) * (n / 4), 0, h / 2); g.add(s); } });
    const f = new THREE.Group(); f.rotation.x = -Math.PI / 2; f.position.y = h / 2; const plate = box(n - 0.12, h - 0.12, 0.08, 0.04, enamel, 2), a = type(c.steps[r][0], { size: 0.8, depth: 0.14, align: "left", sideColor: PLUM, lift: 0.5 }), b = type(c.steps[r][1], { size: 0.92, depth: 0.14, align: "right", color: CREAM, sideColor: PLUM, lift: 0.6 }), hh = heart(0.3); a.group.position.set(-n / 2 + 0.55, -0.4, 0.1); b.group.position.set(n / 2 - 0.5, -0.46, 0.1); hh.scale.setScalar(0.85); hh.position.set(n / 2 - 1.95, 0, 0.12); f.add(plate, a.group, b.group, hh); g.add(f); g.position.y = (1 - r) * 1.72; group.add(g); return g; });
  v.add(group);
  // the names
  const plates = c.names.map((n, i) => { const last = i === c.names.length - 1, w = type(n, { size: last ? 1.15 : 0.8, depth: 0.12, color: last ? CREAM : PLUM, sideColor: last ? PLUM : CREAM, lift: last ? 0.6 : 0.1 }), g = new THREE.Group(), p = box(w.width + 0.9, last ? 2.0 : 1.45, 0.22, 0.1, M({ color: last ? HEART : CREAM, roughness: 0.35, clearcoat: 0.6 }), 3); w.group.position.set(0, last ? -0.55 : -0.38, 0.17); g.add(p, w.group); group.add(g); return { g, last }; });
  const mk = (s: string, size: number, o = {}) => { const w = type(s, { size: fit(s, size, 8.6), depth: 0.3, lift: 0.6, sideColor: HEART, ...o }); v.add(w.group); return w; };
  const ask = mk(c.canYou, 0.72), ans = mk(c.fathomReads, 1.0), what = mk(c.what, 0.95), line = mk(c.namesLine, 0.72), mean = type(c.meaning, { size: 0.5, lift: 0.7, sideColor: PLUM, depth: 0.3, fogK: 0 }), big = heart(0.3); v.add(mean.group, big);
  const front = (d: number, y: number, x = 0) => V(AT.x - d, y, AT.z + x);
  v.update = (t) => {
    const f = inOut(ramp(t, B.fly, S.poster - 0.03), 2.6), back = smoother(t, S.bars + 0.7, B.ask + 0.55), shake = [...B.turns, B.land].reduce((a, h) => a + ring(t - h, 9, 9) * 0.05, 0);
    const p0 = front(lerp(5.2, 13.2, back) - 0.5 * smooth(t, B.ask, B.fly), lerp(0.55, -0.55, back) + shake, lerp(2.9 - 2.1 * ramp(t, S.bars, S.bars + 1.6), 0.1, back)), l0 = V(AT.x, lerp(0, -0.95, back) + shake, AT.z + lerp(1.2 - 1.9 * ramp(t, S.bars, S.bars + 1.6), 0, back));
    const curve = new THREE.CatmullRomCurve3([p0, V(-24, 4.5, -2), V(-9, 4.2, 5), E1]), pos = f > 0 ? (f >= 1 ? E1.clone() : curve.getPoint(f)) : p0, l1 = V(0, 0, -14), k = smoother(f, 0.05, 0.9);
    v.cam = { pos, look: l0.clone().lerp(l1, k), fov: lerp(34, 36, k), ap: 0.16 * (1 - smooth(f, 0.6, 0.95)), focus: lerp(pos.distanceTo(l0), 14, k), roll: 0.12 * Math.sin(f * Math.PI) }; if (f >= 1) { const z = 0.35 * smooth(t, S.poster + 0.1, P.pop + 1); v.cam.pos = V(0, 0, -z); v.cam.look = V(0, 0, -14); }
    v.sunAt.copy(AT).lerp(V(0, 0, -16), k); v.sunSize = lerp(11, 17, k);
    cloud.u.uK.value = 1 - smooth(t, S.poster - 0.16, S.poster + 0.12); cloud.u.uBake.value = smooth(t, S.poster - 0.3, S.poster - 0.02) * (1 - smooth(t, P.pop, P.pop + 0.12));
    bars.forEach((b, i) => { const q = t - B.turns[i], a = q <= 0 ? 0 : Math.min(1.12, spring(q, 1.5, 7)); b.rotation.x = (a * Math.PI) / 2; b.position.z = 0.55 * Math.sin(clamp(q / 0.3) * Math.PI); }); group.visible = f < 0.8;
    plates.forEach(({ g, last }, i) => { const n = plates.length - 1; if (!last) { const q = (t - B.names) / (BEAT * 4) * (n + 4) - i * 1.0; g.visible = t > B.names - 0.4 && t < B.land + 0.2; g.position.set(12.5 - q * 5.2, [1.75, 0.1, -1.55][i % 3], 2.3 + 0.35 * (i % 2)); g.rotation.set(0, 0.12, 0.03 * Math.sin(i * 2)); }
      else { const q = ramp(t, B.land - 0.5, B.land), k2 = q ** 3; g.visible = q > 0; g.position.set(lerp(9, 0, 1 - (1 - q) ** 2), lerp(2.5, 0, k2), lerp(5.5, 1.35, k2) + 0.3 * ring(t - B.land, 5, 9)); g.rotation.set(0, lerp(-0.7, 0, k2), lerp(0.35, 0, k2)); g.scale.setScalar(1.15 + 0.18 * Math.exp(-Math.max(0, t - B.land) * 8) * (q >= 1 ? 1 : 0)); } });
    const cy = -0.71, z = 9.2; for (const [w, a, b, y] of [[ask, B.ask, B.answer, cy], [ans, B.answer, B.turns[0] + 0.05, cy - 0.03], [what, B.what, B.names, cy - 0.03], [line, B.names, B.fly, cy]] as const) { turn(w, t, a, b, { step: 0.02 }); pin(w.group, v.cam, 0, y, z); }
    turn(mean, t, P.meaning, P.pop + 0.15, { step: 0.02 }); pin(mean.group, v.cam, 0, -0.52, 8);
    const q = t - P.pop; big.visible = q > 0; const g = q > 0 ? (q < 0.42 ? 1.2 * outBack(q / 0.42, 2.2) : 1.2 + 9 * ramp(q, 0.42, 0.8) ** 2.4) : 0.001; big.scale.setScalar(Math.max(0.001, g) * 1.3); big.position.set(0, lerp(0.35, 0, ramp(q, 0, 0.8)), lerp(-13, -6, ramp(q, 0, 0.8) ** 2)); big.rotation.y = 0.5 * Math.sin(q * 6);
    cloud.u.uPush.value.set(0, 0.03, q > 0 ? 0.55 * (1 - Math.exp(-q * 9)) + 0.9 * q : 0, 1.5);
  };
  void SUN; return v;
}
