// 21.3–32 s · one command, 6,952 methods. Each block is one of them; from the right point they are the whole game.
import * as THREE from "three";
import type { Copy } from "../../copy";
import { A, S } from "../../timeline";
import { Blocks, cut } from "../blocks";
import { M, Targets, View, type Look, type Pipeline } from "../engine";
import { CREAM, HEART, INK, PLUM, STEEL, V, fit, pin, turn, type } from "../type";
import { inOut, lerp, pulse, ramp, smooth } from "../util";
import { DAY, box, world } from "../world";
import { AIM, EYE, FOV, OVER, wide } from "./open";

export const DUSK: Look = { top: "#260c33", mid: "#7d2450", low: "#1d0a28", glow: "#ff7f6e", glowK: 0.25, sun: "#ffe2cc", sunDir: [-0.4, 0.75, 0.55], sunInt: 3.4, sky: "#c0649a", skyInt: 1.2, envInt: 0.9, fog: [18, 0.012] };
const LINES = ["can += 1;", "if (düşman.yakın) Kaç();", "hız = Mathf.Lerp(hız, hedef, t);", "return puan > rekor;", "foreach (var k in kalpler)", "Zıpla(güç * 1.2f);", "süre -= Time.deltaTime;", "kalkan.Aç();", "if (can <= 0) Bitir();", "altın += ödül.miktar;", "robot.Yön = giriş.x;", "ses.Çal(\"kalp\");", "seviye = Yükle(no + 1);", "platform.Kaydır(yol);", "yer = Vector3.zero;", "public void KalpAl()"];
const codeTex = () => { const c = document.createElement("canvas"); c.width = 2048; c.height = 2048; const x = c.getContext("2d")!; x.fillStyle = "#000"; x.fillRect(0, 0, 2048, 2048); x.fillStyle = "#fff"; x.font = "700 40px Mono"; x.textBaseline = "middle"; for (let i = 0; i < 32; i++) x.fillText((LINES[i % 16] + "  " + LINES[(i * 5 + 3) % 16] + "  " + LINES[(i * 7 + 1) % 16]).slice(0, 80), 10, i * 64 + 34); const t = new THREE.CanvasTexture(c); t.flipY = false; t.wrapS = THREE.RepeatWrapping; t.anisotropy = 16; return t; };

export function all(c: Copy, pipe: Pipeline) {
  const w = world(), live = new View(DAY), PICK2 = A.lock + 0.32; w.hud.position.set(-6.5, 5.45, 0); w.hud.scale.setScalar(1.25); live.add(w.g); live.sunAt = V(0, 1.5, 0); live.sunSize = 13; let over = 1;
  const o = { color: PLUM, sideColor: CREAM, lift: 0.05, depth: 0.32, fogK: 0 }, mk = (s: string, size: number, m = 9) => { const x = type(s, { ...o, size: fit(s, size, m) }); live.add(x.group); return x; }, count = mk(c.count, 1.0, 8), read = mk(c.allRead, 1.0, 8), time = mk(c.time, 1.0, 8), note = type(c.note, { size: 0.155, color: CREAM, sideColor: PLUM, lift: 0.8, depth: 0.1, fogK: 0 }); live.add(note.group);
  live.update = (t) => {
    w.play(t, PICK2, { from: -6.4 }); w.heart.visible &&= t < PICK2 + 0.9; const k = smooth(t, S.live, S.ports), pos = EYE.clone().add(V(0.12 * k, 0.05 * k, -0.5 * k)); live.cam = { pos, look: AIM.clone().add(V(0.05 * k, 0, 0)), fov: wide(FOV, over), ap: 0.05, focus: 13.2 };
    const ws = [[count, A.count - 0.1, A.read], [read, A.read, A.time], [time, A.time, 1e9]] as const; for (const [x, a, e] of ws) { turn(x, t, a, e, { step: 0.014, dur: 0.34 }); pin(x.group, live.cam, 0, -0.8, 8.5); }
    turn(note, t, A.count, 1e9, { step: 0.003 }); pin(note.group, live.cam, 0, -0.925, 8.5);
  };
  const T = new Targets(Math.min(2560, pipe.W * 2), Math.min(1440, pipe.H * 2), true); let shot = false;
  // 6,952 blocks, one for each method
  const g = (x: number, y: number, a: number, b: number, r: number) => Math.exp(-(((x - a) * 1.78) ** 2 + (y - b) ** 2) / (r * r)), b = new Blocks({ cells: cut(6952, 16 / 9, (x, y) => 0.6 + 2.5 * g(x, y, 0, 0.45, 0.35) + 2 * g(x, y, -0.1, -0.2, 0.4), 31), pos: EYE, look: AIM, dist: 13.2, fov: wide(FOV), near: 0.32, far: 4.6, bevel: 0.0013, len: 1, seed: 9 });
  b.u.uPic.value = T.acc.texture; b.u.uCode.value = codeTex(); const v = new View(DUSK); v.add(b.mesh); v.sunSize = 30; v.sunAt = V(0, 2, -14);
  v.pre = (_, p) => { if (shot) return; over = OVER; p.offscreen(live, S.live, T, 32, 0); over = 1; shot = true; };
  // the command on its key
  const key = new THREE.Group(), cw = type(c.command, { font: "mono", size: 0.46, depth: 0.16, color: CREAM, sideColor: PLUM, lift: 0.7 }), base = box(cw.width + 1.3, 1.5, 0.9, 0.14, M({ color: STEEL, metalness: 0.6, roughness: 0.34 }), 4), cap = box(cw.width + 1.1, 1.3, 0.3, 0.12, M({ color: HEART, roughness: 0.3, clearcoat: 0.8 }), 4); cap.position.z = 0.55; cw.group.position.set(0, -0.22, 0.78); key.add(base, cap, cw.group); v.add(key);
  const title = type(c.oneCommand, { size: 1.05, lift: 0.6, sideColor: HEART, depth: 0.32 }); v.add(title.group); const n = cw.letters.length, KEY = V(30, 6, -16);
  key.position.copy(KEY); key.rotation.y = 1.15;
  v.update = (t) => {
    const nrm = V(Math.sin(1.15), 0, Math.cos(1.15)), q = t - S.all, d = 13.5 - 0.9 * smooth(q, 0, 4), p0 = KEY.clone().addScaledVector(nrm, d).add(V(0, 0.7, 0)), l0 = KEY.clone().add(V(0, 0.75, 0)), f = inOut(ramp(t, A.go + 0.12, A.lock - 0.02), 2.3);
    const curve = new THREE.CatmullRomCurve3([p0, V(34, 11, -2), V(17, 8, 9), V(3, 3, 15.5), EYE]), pos = f <= 0 ? p0 : f >= 1 ? EYE.clone() : curve.getPoint(f), k = smooth(f, 0, 0.55);
    v.cam = { pos, look: l0.clone().lerp(V(0, 2.4, -12), k).lerp(AIM, smooth(f, 0.55, 1)), fov: lerp(34, FOV, smooth(f, 0, 1)) + 10 * Math.sin(Math.PI * f), ap: 0.12 * (1 - smooth(f, 0.2, 0.9)), focus: lerp(13, 16, k), roll: -0.1 * Math.sin(f * Math.PI) }; if (f >= 1) v.cam.look = AIM.clone();
    b.u.uK.value = 1 - smooth(t, A.lock - 0.16, A.lock + 0.1); b.u.uBake.value = smooth(t, A.lock - 0.45, A.lock - 0.05); b.u.uCodeK.value = 0.9 * (1 - smooth(t, A.lock + 0.08, S.live)); v.sunAt.set(lerp(20, 0, k), 2, -14);
    cw.letters.forEach((l, i) => { const a = lerp(A.type, A.typed, i / n), e = ramp(t, a, a + 0.12); l.obj.visible = e > 0; l.obj.position.z = (1 - e) * 1.6; l.obj.scale.setScalar(0.6 + 0.4 * e); });
    const press = pulse(t, A.go - 0.06, 0.26); cap.position.z = 0.55 - 0.24 * press; cw.group.position.z = 0.78 - 0.24 * press; (cap.material as THREE.MeshPhysicalMaterial).emissive.set(HEART); (cap.material as THREE.MeshPhysicalMaterial).emissiveIntensity = 0.1 + 1.4 * press; title.group.visible = f < 0.25; if (title.group.visible) { turn(title, t, S.all + 0.1, A.go + 0.3); pin(title.group, v.cam, 0, 0.3, 11); }
  };
  void INK; return { rush: v, live };
}
