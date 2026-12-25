// The game in the film, made for the film: a small yellow robot that lives on hearts.
import * as THREE from "three";
import { RoundedBoxGeometry } from "three/examples/jsm/geometries/RoundedBoxGeometry.js";
import { flat, M, type Look } from "./engine";
import { CREAM, HEART, PLUM, SUN, TEAL, V, type, type Word } from "./type";
import { clamp, hash, lerp, pulse, ramp, ring, rng, smooth, spring, vnoise } from "./util";

export const DAY: Look = { top: "#ff8fa3", mid: "#ffc3ae", low: "#ff9d9d", glow: "#fff0c9", glowK: 0.35, sun: "#fff0d8", sunDir: [-0.5, 0.75, 0.62], sunInt: 3.1, sky: "#ffd9d2", skyInt: 1.7, envInt: 0.9, fog: [22, 0.012] };
export const NIGHT: Look = { top: "#1c0b2e", mid: "#5c2350", low: "#2a0f33", glow: "#ff9a7a", glowK: 0.1, sun: "#a9b4ff", sunDir: [0.55, 0.7, 0.4], sunInt: 0.85, sky: "#7a4f8c", skyInt: 0.6, envInt: 0.35, fog: [20, 0.014] };

export function box(w: number, h: number, d: number, r: number, m: THREE.Material, seg = 4) { const x = new THREE.Mesh(new RoundedBoxGeometry(w, h, d, seg, r), m); x.castShadow = x.receiveShadow = true; return x; }
const ball = (r: number, m: THREE.Material, seg = 32) => { const x = new THREE.Mesh(new THREE.SphereGeometry(r, seg, seg / 2), m); x.castShadow = x.receiveShadow = true; return x; };
let hg: THREE.BufferGeometry | null = null;
/** The heart: about 1 wide, centred. */
export function heart(glow = 0.18) {
  if (!hg) { const s = new THREE.Shape(); s.moveTo(0, -0.5); s.bezierCurveTo(-0.16, -0.36, -0.55, -0.1, -0.55, 0.2); s.bezierCurveTo(-0.55, 0.42, -0.4, 0.52, -0.27, 0.52); s.bezierCurveTo(-0.13, 0.52, -0.04, 0.43, 0, 0.33); s.bezierCurveTo(0.04, 0.43, 0.13, 0.52, 0.27, 0.52); s.bezierCurveTo(0.4, 0.52, 0.55, 0.42, 0.55, 0.2); s.bezierCurveTo(0.55, -0.1, 0.16, -0.36, 0, -0.5);
    hg = new THREE.ExtrudeGeometry(s, { depth: 0.1, bevelEnabled: true, bevelThickness: 0.17, bevelSize: 0.13, bevelOffset: -0.13, bevelSegments: 10, curveSegments: 28 }); hg.translate(0, 0, -0.05); }
  const m = new THREE.Mesh(hg, M({ color: HEART, roughness: 0.22, clearcoat: 1, clearcoatRoughness: 0.06, emissive: HEART, emissiveIntensity: glow })); m.castShadow = m.receiveShadow = true; return m;
}
export type Robot = { g: THREE.Group; pose: (p: { run?: number; air?: number; squash?: number; armL?: number; armR?: number; look?: number; tilt?: number; blink?: number; sit?: number; eye?: number }) => void };
export function robot(): Robot {
  const g = new THREE.Group(), body = new THREE.Group(), yel = M({ color: SUN, roughness: 0.32, clearcoat: 0.8, clearcoatRoughness: 0.12 }), dark = M({ color: PLUM, roughness: 0.18, clearcoat: 1 }), white = M({ color: CREAM, roughness: 0.4 }), red = M({ color: HEART, roughness: 0.3, clearcoat: 1 }), lit = M({ color: "#fff6dc", emissive: "#ffeec2", emissiveIntensity: 1.6 });
  const head = new THREE.Group(), h = box(1.25, 1.0, 0.95, 0.26, yel, 6); head.add(h); const face = box(0.98, 0.66, 0.2, 0.09, dark, 5); face.position.set(0.02, -0.02, 0.42); head.add(face);
  const eyes = [-0.22, 0.24].map((x) => { const e = new THREE.Mesh(new THREE.CapsuleGeometry(0.085, 0.12, 6, 16), lit); e.position.set(x, 0, 0.53); e.scale.z = 0.35; head.add(e); return e; });
  const stem = box(0.07, 0.3, 0.07, 0.03, dark, 2), tip = ball(0.12, red, 20); stem.position.y = 0.6; tip.position.y = 0.8; head.add(stem, tip); for (const s of [-1, 1]) { const ear = new THREE.Mesh(new THREE.CylinderGeometry(0.17, 0.17, 0.14, 24), white); ear.rotation.z = Math.PI / 2; ear.position.x = s * 0.66; ear.castShadow = true; head.add(ear); }
  head.position.y = 1.52; const torso = box(0.8, 0.62, 0.62, 0.2, yel, 5); torso.position.y = 0.76; const belly = heart(0.6); belly.scale.setScalar(0.27); belly.position.set(0, 0.79, 0.31); body.add(head, torso, belly);
  const limb = (x: number, y: number, len: number, foot: boolean) => { const p = new THREE.Group(), c = new THREE.Mesh(new THREE.CapsuleGeometry(0.085, len, 5, 14), dark); c.position.y = -len / 2; c.castShadow = true; const e = foot ? box(0.32, 0.22, 0.44, 0.1, white, 4) : ball(0.145, white, 20); e.position.set(0, -len - 0.04, foot ? 0.06 : 0); p.add(c, e); p.position.set(x, y, 0); body.add(p); return p; };
  const aL = limb(-0.5, 0.95, 0.34, false), aR = limb(0.5, 0.95, 0.34, false), lL = limb(-0.2, 0.5, 0.24, true), lR = limb(0.2, 0.5, 0.24, true); g.add(body);
  return { g, pose: ({ run = 0, air = 0, squash = 0, armL = 0, armR = 0, look = 0, tilt = 0, blink = 0, sit = 0, eye = 1 }) => {
    const s = Math.sin(run), ground = 1 - air; lL.rotation.x = -s * 0.95 * ground * (run ? 1 : 0) + air * 0.7 - sit * 1.45; lR.rotation.x = s * 0.95 * ground * (run ? 1 : 0) - air * 0.55 - sit * 1.35; aL.rotation.set(s * 0.9 * ground * (run ? 1 : 0), 0, -0.25 - armL * 2.65); aR.rotation.set(-s * 0.9 * ground * (run ? 1 : 0), 0, 0.25 + armR * 2.65);
    body.position.y = (run ? Math.abs(Math.cos(run)) * 0.12 * ground : 0) + 0.02 - sit * 0.34; body.scale.set(1 + squash * 0.5, 1 - squash, 1 + squash * 0.5); head.rotation.set(-look, 0, tilt); for (const e of eyes) e.scale.y = Math.max(0.08, 1 - blink) * eye; stem.rotation.z = Math.sin(run * 0.5) * 0.2 * (run ? 1 : 0); tip.position.x = -Math.sin(stem.rotation.z) * 0.25;
  } };
}

export type World = { g: THREE.Group; robot: Robot; heart: THREE.Mesh; halo: THREE.Mesh; hud: THREE.Group; play: (t: number, pick: number, o?: { from?: number; count?: [string, string] }) => void; night: (t: number, a: number) => void; lamp: THREE.PointLight };
/** The playfield: x runs along the platform, the heart hangs over x = 0. */
export function world(o: { night?: boolean } = {}): World {
  const g = new THREE.Group(), top = M({ color: CREAM, roughness: 0.55 }), berry = M({ color: "#ff5468", roughness: 0.5 }), deep = M({ color: "#c22e5c", roughness: 0.6 }), teal = M({ color: TEAL, roughness: 0.4, clearcoat: 0.5 }), plum = M({ color: "#6a2350", roughness: 0.6 }), r = rng(5);
  const slab = (x: number, y: number, z: number, w: number, d: number, h = 1.5) => { const a = box(w, 0.42, d, 0.18, top), b = box(w - 0.16, h, d - 0.16, 0.22, berry), c = box(w * 0.82, h, d * 0.7, 0.3, deep); a.position.set(x, y - 0.21, z); b.position.set(x, y - 0.3 - h / 2, z); c.position.set(x, y - 0.7 - h, z); g.add(a, b, c); for (let i = 0; i < w / 1.1; i++) { const s = new THREE.Mesh(new THREE.CylinderGeometry(0.17, 0.17, 0.08, 24), deep); s.rotation.x = Math.PI / 2; s.position.set(x - w / 2 + 0.6 + i * 1.1, y - 0.95, z + d / 2 - 0.06); s.castShadow = true; g.add(s); } };
  slab(-3.4, 0, 0, 12.6, 3.4); slab(7.4, 0.9, 0, 6.4, 3.4); slab(-9.6, 2.6, -5, 5, 3); slab(9.6, 3.6, -7, 4.6, 3); slab(-15, 0.2, -9, 7, 4);
  const tree = (x: number, y: number, z: number, s: number) => { const t = new THREE.Group(), st = box(0.16, 1.2, 0.16, 0.06, plum, 2); st.position.y = 0.6; t.add(st); for (let i = 0; i < 3; i++) { const b = ball(0.62 - i * 0.14, teal, 28); b.position.y = 1.25 + i * 0.55; b.scale.y = 0.82; t.add(b); } t.position.set(x, y, z); t.scale.setScalar(s); g.add(t); };
  tree(-6.9, 0, -0.9, 1.15); tree(-8.3, 0, 0.3, 0.8); tree(8.6, 0.9, -0.7, 1.2); tree(-10.4, 2.6, -5, 1); tree(9.2, 3.6, -7, 1.1); tree(-2.6, 0, -1.2, 0.62);
  // clouds and far islands
  const cloudM = M({ color: "#fff4ec", roughness: 0.9, emissive: "#ffd9d2", emissiveIntensity: o.night ? 0 : 0.25 });
  for (let i = 0; i < 15; i++) { const c = new THREE.Group(), n = 4 + Math.floor(r() * 3), sz = 0.9 + r() * 1.5; for (let k = 0; k < n; k++) { const b = ball(sz * (0.55 + 0.5 * Math.sin((k + 0.7) / n * Math.PI)), cloudM, 24); b.position.set((k - n / 2) * sz * 0.72, b.geometry.parameters.radius * 0.35, (r() - 0.5) * sz * 0.5); b.scale.y = 0.72; b.castShadow = false; c.add(b); } c.position.set(-26 + ((i * 11.3) % 52), -5 + ((i * 7.7) % 15), -13 - r() * 14); c.userData.v = 0.1 + r() * 0.25; c.name = "cloud"; g.add(c); }
  const far = M({ color: o.night ? "#3b1a45" : "#ff8a95", roughness: 0.9 }); for (let i = 0; i < 11; i++) { const w = 3 + r() * 5, h = 5 + r() * 9, b = box(w, h, 4, 0.7, far); b.position.set(-34 + i * 6.8, -8.5 + r() * 3, -30 - r() * 8); g.add(b); }
  const disc = new THREE.Mesh(new THREE.CircleGeometry(5.4, 96), flat(o.night ? "float d=length(vUv-.5)*2.; col.rgb=mix(vec3(1.,.86,.72)*.85,vec3(.95,.62,.55)*.8,vUv.y<.5?.7-vUv.y:.2);" : "col.rgb=mix(vec3(1.,.80,.50),vec3(1.,.93,.70),vUv.y)*1.02;", {}, { fogK: 0 })); disc.position.set(0, 3.7, -24); disc.scale.setScalar(1.55); g.add(disc);
  // hero, heart, pick-up ring
  const bot = robot(), h = heart(o.night ? 0.9 : 0.25), halo = new THREE.Mesh(new THREE.TorusGeometry(1, 0.05, 12, 80), flat("col.rgb=vec3(1.,.97,.9)*1.5;", {}, { fogK: 0, transparent: true })); g.add(bot.g, h, halo); bot.g.scale.setScalar(1.05);
  const spark = M({ color: "#fff4d8", emissive: "#ffd66b", emissiveIntensity: 0.9 }), sparks = Array.from({ length: 22 }, (_, i) => { const s = i % 3 ? ball(0.07 + 0.05 * hash(i), spark, 12) : heart(0.5); if (!(i % 3)) s.scale.setScalar(0.22); g.add(s); return s; });
  const hud = new THREE.Group(), hh = heart(0.35), n0 = type("3", { size: 0.62, lift: 0.7, fogK: 0 }), n1 = type("4", { size: 0.62, lift: 0.7, fogK: 0 }), plus = type("+1", { size: 0.62, lift: 0.8, sideColor: HEART, fogK: 0 }); hh.scale.setScalar(0.84); hh.position.y = 0.3; n0.group.position.x = n1.group.position.x = 0.92; hud.add(hh, n0.group, n1.group); g.add(hud, plus.group);
  const lamp = new THREE.PointLight("#ff5a5a", 0, 14, 1.6); g.add(lamp);
  const clouds = g.children.filter((c) => c.name === "cloud"), cx = clouds.map((c) => c.position.x);
  const jump = (q: number) => clamp(4 * q * (1 - q), 0, 1);
  return { g, robot: bot, heart: h, halo, hud, lamp,
    play(t, pick, { from = -7.4 } = {}) {
      const go = pick - 0.62, x = t < pick ? lerp(from, -0.15, ramp(t, pick - 1.5, pick)) : -0.15 + 1.0 * (1 - Math.exp(-(t - pick) * 1.6)), q = clamp((t - go) / 1.24), y = jump(q) * 2.25, land = go + 1.24;
      bot.g.position.set(x, y, 0.1); bot.g.rotation.set(0, lerp(0.85, 0.25, smooth(t, go, pick)), 0); const air = smooth(t, go, go + 0.12) * (1 - smooth(t, land - 0.08, land));
      bot.pose({ run: t < go || t > land + 0.4 ? 0.01 + (t - pick) * 17 : 0, air, armR: smooth(t, go, pick) * (1 - smooth(t, land, land + 0.4)), armL: air * 0.45, look: 0.28 * air, squash: 0.2 * pulse(t, go - 0.1, 0.14) - 0.1 * pulse(t, go, 0.35) + 0.22 * pulse(t, land - 0.02, 0.24) }); if (t > land + 0.4) bot.g.position.x += (t - land - 0.4) * 4.6;
      const c = Math.max(0, t - pick), pop = t < pick ? 1 : 1 + 0.75 * spring(c, 2.6, 7); h.position.set(0.32 + 0.18 * smooth(c, 0, 0.2), 4.72 + 0.09 * Math.sin(t * 4) + 0.75 * smooth(c, 0, 0.3), 0.15); h.rotation.set(0, t < pick ? Math.sin(t * 2.6) * 0.5 : 0.25 * Math.exp(-c * 6), t < pick ? 0 : -0.1); h.scale.setScalar(1.02 * pop * (c > 1.2 ? Math.max(0.001, 1 - (c - 1.2) * 4) : 1)); h.visible = c < 1.44;
      halo.visible = c > 0 && c < 0.75; halo.position.copy(h.position).setZ(-0.2); halo.scale.setScalar(0.6 + 3.6 * (1 - Math.exp(-c * 4.2))); (halo.material as THREE.ShaderMaterial).opacity = 1;
      sparks.forEach((s, i) => { const a = i * 2.399, v = 2.2 + 2.6 * hash(i + 3), d = (1 - Math.exp(-c * 3.4)) * v * 0.62; s.visible = c > 0 && c < 1.1; s.position.set(h.position.x + Math.cos(a) * d, h.position.y + Math.sin(a) * d - c * c * 1.2, 0.3 + (hash(i) - 0.5) * 2 * d); s.rotation.set(c * 3, a, c * 4); const k = Math.max(0.001, 1 - ramp(c, 0.6, 1.1)); s.scale.setScalar(k * (i % 3 ? 1 : 0.24)); });
      const f = c > 0 ? spring(c, 3.4, 9) : 0; n0.group.visible = c <= 0; n1.group.visible = c > 0; n1.group.scale.setScalar(0.62 * (0.4 + 0.6 * f) * (1 + 0.25 * Math.exp(-c * 5))); hh.scale.setScalar(0.84 * (1 + 0.5 * ring(c, 3, 7)));
      plus.group.visible = c > 0.02 && c < 1.3; plus.group.position.set(h.position.x + 1.55, h.position.y - 0.2 + 0.35 * (1 - Math.exp(-c * 3)), 0.6); plus.group.scale.setScalar(0.72 * Math.max(0.001, spring(c, 3, 8)) * (1 - ramp(c, 1.05, 1.3)));
      clouds.forEach((k, i) => (k.position.x = cx[i] + t * k.userData.v)); lamp.intensity = 0;
    },
    night(t, a) {
      const q = t - a; for (const s of sparks) s.visible = false; plus.group.visible = hud.visible = halo.visible = false; bot.g.position.set(1.1, 0.1, 1.45); bot.g.rotation.set(0, -0.28, 0);
      const beat = Math.exp(-(((q % 1.0667) + 1.0667) % 1.0667) * 7) + 0.6 * Math.exp(-(((q - 0.2) % 1.0667 + 1.0667) % 1.0667) * 8); h.visible = true; h.position.set(-0.75, 1.75 + 0.08 * Math.sin(t * 1.7), 1.5); h.rotation.set(0, 0.35 + Math.sin(t * 0.8) * 0.2, 0); h.scale.setScalar(0.95 + 0.07 * beat); (h.material as THREE.MeshPhysicalMaterial).emissiveIntensity = 0.85 + 0.6 * beat; lamp.position.set(-0.7, 1.75, 2.2); lamp.intensity = 16 + 14 * beat;
      bot.pose({ sit: 1, look: 0.12 + 0.35 * smooth(q, 1.7, 2.6), tilt: 0.1 + 0.03 * Math.sin(t), blink: pulse(q, 0.9, 0.16) + pulse(q, 2.3, 0.16), armL: 0.04 }); clouds.forEach((k, i) => (k.position.x = cx[i] + t * k.userData.v)); void vnoise;
    } };
}
export type { Word };
