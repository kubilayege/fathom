// 0–6.4 s · a heart is picked up; then the camera leaves the one point from which it is a heart.
import * as THREE from "three";
import type { Copy } from "../../copy";
import { PICK, S } from "../../timeline";
import { Blocks, cut } from "../blocks";
import { Targets, View, type Look, type Pipeline } from "../engine";
import { pin, type, turn, V, CREAM, HEART, INK, fit } from "../type";
import { clamp, lerp, smooth, smoother } from "../util";
import { DAY, world } from "../world";

export const COLD: Look = { top: "#8d9bb0", mid: "#c3ccd8", low: "#707c90", glow: "#ffffff", glowK: 0.3, sun: "#fff6ea", sunDir: [0.35, 0.8, 0.5], sunInt: 3.6, sky: "#c9d6ea", skyInt: 1.5, envInt: 1, fog: [16, 0.02] };
export const EYE = V(0, 2.4, 13.4), AIM = V(0, 2.4, 0), FOV = 36, OVER = 1.08;
export const wide = (fov: number, k = OVER) => (Math.atan(Math.tan((fov * Math.PI) / 360) * k) * 360) / Math.PI;

export function open(c: Copy, pipe: Pipeline) {
  // the game itself
  const w = world(), game = new View(DAY), line = type(c.you, { size: fit(c.you, 0.86, 10.5), lift: 0.75, sideColor: "#8c1f45", depth: 0.4, fogK: 0 });
  line.group.position.set(0, -1.02, 1.8); w.hud.position.set(-6.5, 5.45, 0); w.hud.scale.setScalar(1.25); game.add(w.g, line.group); game.sunAt = V(0, 1.5, 0); game.sunSize = 13;
  let fovK = 1; const slow = (t: number) => (t < PICK ? t : PICK + 0.34 * (1 - Math.exp(-(t - PICK) / 0.34))); // bullet time after the pick-up
  game.update = (t) => { w.play(slow(t), PICK); turn(line, t, 0.12, 1e9, { step: 0.014, dur: 0.34 }); game.cam = { pos: EYE, look: AIM, fov: wide(FOV, fovK), ap: 0.05, focus: 13.2 }; };
  // the same picture on the fronts of the bars
  const T = new Targets(Math.min(2560, pipe.W * 2), Math.min(1440, pipe.H * 2), true); let shot = -1;
  const near = (x: number, y: number, a: number, b: number, r: number) => Math.exp(-((x - a) ** 2 * 3.1 + (y - b) ** 2) / (r * r));
  const cells = cut(1500, 16 / 9, (x, y) => 0.35 + 5 * near(x, y, 0.06, 0.42, 0.34) + 2.5 * near(x, y, 0.02, 0, 0.4) + 1.4 * near(x, y, 0, -0.75, 0.35) + 1.6 * near(x, y, -0.88, 0.75, 0.22), 11);
  const b = new Blocks({ cells, pos: EYE, look: AIM, dist: 13.2, fov: wide(FOV), near: 0.42, far: 1.75, bevel: 0.0022, len: 1.1 }); b.u.uPic.value = T.acc.texture;
  const side = new View(COLD), phone = type(c.phone, { size: fit(c.phone, 1.05, 6.2), color: CREAM, sideColor: HEART, lift: 0.5, depth: 0.34 });
  side.add(b.mesh, phone.group); side.sunAt = V(0, 2.4, -1); side.sunSize = 15; side.vignette = 0.2;
  side.pre = (_, p) => { if (shot === 1) return; fovK = OVER; const f = game.cam; p.offscreen(game, S.side, T, 32, 0); void f; fovK = 1; shot = 1; };
  const C0 = V(0, 2.4, 0), from = EYE.clone();
  side.update = (t) => {
    const q = t - S.side, k = smoother(q, 0.05, 3.1), a = lerp(0, 1.28, k) + 0.09 * smooth(q, 2.4, 4.4), r = lerp(13.4, 15.5, Math.sin(k * Math.PI * 0.5)), y = 2.4 + 2.4 * Math.sin(k * Math.PI * 0.5);
    const pos = V(Math.sin(a) * r, y, Math.cos(a) * r - 1.2 * k), look = C0.clone().add(V(0.4 * k, -0.2 * k, -3.2 * k)); if (q < 0.05) pos.copy(from);
    b.u.uK.value = q < 0 ? 0 : smooth(q, 0, 0.9); b.u.uBake.value = 1 - smooth(q, 0.25, 1.0);
    side.cam = { pos, look, fov: lerp(FOV, 38, k), ap: 0.09 * smooth(q, 0.5, 1.5), focus: lerp(13.2, 10.5, k), roll: -0.05 * Math.sin(k * Math.PI) };
    turn(phone, t, S.side + 1.35, S.bars - 0.28, { step: 0.03, dur: 0.5 }); pin(phone.group, side.cam, -0.02, -0.62, 7);
  };
  void INK; void clamp; void THREE; return { game, side };
}
