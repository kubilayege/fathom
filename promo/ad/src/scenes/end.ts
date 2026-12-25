// 42.7–53.3 s · a quiet moment with the heart; then the stars turn out to be blocks too, and spell the name.
import * as THREE from "three";
import type { Copy } from "../../copy";
import { DURATION, L, N, S } from "../../timeline";
import { Blocks, cut, poster } from "../blocks";
import { View, flat } from "../engine";
import { CORAL, CREAM, HEART, PLUM, V, fit, pin, turn, type } from "../type";
import { hash, inOut, lerp, ramp, smooth, smoother } from "../util";
import { NIGHT, world } from "../world";
import { wide } from "./open";

export function night(c: Copy) {
  const v = new View(NIGHT), w = world({ night: true }), own = type(c.own, { size: fit(c.own, 0.72, 5.7), lift: 0.8, sideColor: HEART, depth: 0.3, fogK: 0 }); v.add(w.g, own.group); v.sunAt = V(0, 1, 0); v.sunSize = 12; v.bloom = 0.28; v.vignette = 0.35;
  const st = new THREE.InstancedMesh(new THREE.BoxGeometry(1, 1, 1), flat("col.rgb=vec3(1.,.86,.72)*1.5;", {}, { fogK: 0 }), 260), m = new THREE.Matrix4(); for (let i = 0; i < 260; i++) { const s = 0.07 + 0.2 * hash(i) ** 3, x = -45 + 90 * hash(i + 0.3); m.makeScale(s * (1 + 2 * hash(i + 9)), s, s); m.setPosition(x, 8 + 62 * hash(i + 0.7), -34); st.setMatrixAt(i, m); } st.frustumCulled = false; v.add(st);
  v.update = (t) => { w.night(t, S.night); const q = t - S.night, u = inOut(ramp(t, N.up, S.logo + 0.1), 2.4), pos = V(lerp(-1.6, -0.5, smooth(q, 0, 4)), 2.0 + 0.6 * u, 9.6 - 0.75 * smooth(q, 0, 4)); v.cam = { pos, look: V(0.15, 1.95 + 9.5 * u, 0), fov: 34, ap: 0.09 * (1 - u), focus: pos.z - 1.4 }; turn(own, t, N.own, N.up + 0.25, { step: 0.026, dur: 0.55 }); pin(own.group, v.cam, 0, -0.8, 7); }; return v;
}
export function logo(c: Copy) {
  const v = new View({ ...NIGHT, mid: "#3f1840", sunInt: 3.2, sun: "#ffd9c4", sunDir: [-0.4, 0.6, 0.7], sky: "#a0568f", skyInt: 1.1, envInt: 0.7 }); v.bloom = 0.16;
  const pic = poster((x) => { x.fillStyle = "#ff3148"; x.fillRect(0, 0, 1920, 1080); x.fillStyle = CREAM; x.textAlign = "center"; x.font = "800 430px Display"; const w = x.measureText(c.brand).width; x.font = `800 ${(430 * 1420) / w}px Display`; x.fillText(c.brand, 960, 600); });
  const E = V(0, 0, 0), b = new Blocks({ cells: cut(1500, 16 / 9, (x, y) => 0.4 + 3 * (y > -0.2 && y < 0.6 && Math.abs(x) < 0.8 ? 1 : 0), 17), pos: E, look: V(0, 0, -1), dist: 14, fov: wide(36), near: 0.4, far: 3.6, bevel: 0.0022, len: 1, seed: 12 }); b.u.uPic.value = pic; v.add(b.mesh); v.sunAt = V(0, 0, -18); v.sunSize = 24;
  const tag = type(c.tagline, { size: fit(c.tagline, 0.5, 6.4), color: CREAM, sideColor: PLUM, lift: 0.75, depth: 0.28, fogK: 0 }), cat = type(c.category, { size: fit(c.category, 0.25, 6.0), color: CREAM, sideColor: PLUM, lift: 0.75, depth: 0.2, fogK: 0 }); v.add(tag.group, cat.group);
  v.update = (t) => {
    const f = inOut(ramp(t, S.logo - 0.25, L.lock - 0.02), 2.2), curve = new THREE.CatmullRomCurve3([V(21, -9, -30), V(20, 1, -12), V(9, 5, 4), E]), pos = f >= 1 ? E.clone() : curve.getPoint(f), z = 0.3 * smoother(t, L.lock + 0.1, DURATION); if (f >= 1) pos.z = -z; const k = smooth(f, 0.1, 1);
    v.cam = { pos, look: V(lerp(-2, 0, k), lerp(0, 0, k), -16), fov: lerp(46, 36, k), ap: 0.14 * (1 - smooth(f, 0.6, 0.95)), focus: lerp(12, 14, k), roll: 0.2 * (1 - k) }; if (f >= 1) v.cam.look = V(0, 0, -20);
    b.u.uK.value = 1 - smooth(t, L.lock - 0.16, L.lock + 0.12); b.u.uBake.value = smooth(t, L.lock - 0.35, L.lock - 0.02);
    turn(tag, t, L.tag, 1e9, { step: 0.018 }); pin(tag.group, v.cam, 0, -0.44, 8); turn(cat, t, L.cat, 1e9, { step: 0.01 }); pin(cat.group, v.cam, 0, -0.66, 8);
  }; void CORAL; return v;
}
