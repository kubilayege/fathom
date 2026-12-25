import * as THREE from "three";
import { M } from "./engine";
import display from "../fonts/display.json";
import mono from "../fonts/mono.json";

export const CREAM = "#fff2df", PLUM = "#2a0d2c", HEART = "#ff1f45", CORAL = "#ff4f5e", SUN = "#ffbe1a", TEAL = "#12b8a6", STEEL = "#4b5160", INK = "#15161c";
export const V = (x = 0, y = 0, z = 0) => new THREE.Vector3(x, y, z);

// Real letters with depth, cut from the font's outlines. Size 1 = cap height 1.
type Font = { cap: number; glyphs: Record<string, { a: number; d: (string | number)[][] }>; kern: Record<string, number> };
const FONTS = { display, mono } as unknown as Record<"display" | "mono", Font>;
const cache = new Map<string, THREE.BufferGeometry>();
function glyph(fam: "display" | "mono", ch: string, depth: number, bevel: number) {
  const key = `${fam}|${ch}|${depth}|${bevel}`; let g = cache.get(key); if (g) return g;
  const F = FONTS[fam], k = F.cap, p = new THREE.ShapePath();
  for (const [op, ...n] of F.glyphs[ch].d as [string, ...number[]][]) { if (op === "M") p.moveTo(n[0], n[1]); else if (op === "L") p.lineTo(n[0], n[1]); else if (op === "Q") p.quadraticCurveTo(n[0], n[1], n[2], n[3]); else if (op === "C") p.bezierCurveTo(n[0], n[1], n[2], n[3], n[4], n[5]); }
  g = new THREE.ExtrudeGeometry(p.toShapes(), { depth: depth * k, bevelEnabled: true, bevelThickness: bevel * k, bevelSize: bevel * k * 0.6, bevelOffset: -bevel * k * 0.4, bevelSegments: 4, curveSegments: 9 });
  g.scale(1 / k, 1 / k, 1 / k); g.translate(0, 0, -depth / 2); cache.set(key, g); return g;
}
export type Letter = { ch: string; x: number; w: number; obj: THREE.Group; mesh: THREE.Mesh | null };
export type Word = { group: THREE.Group; letters: Letter[]; width: number; face: THREE.MeshPhysicalMaterial };
export type TypeOpts = { size?: number; depth?: number; bevel?: number; track?: number; color?: string; sideColor?: string; lift?: number; font?: "display" | "mono"; align?: "center" | "left" | "right"; shadow?: boolean; fogK?: number };
/** Each letter pivots on its own centre, so it can turn from its edge to its face. */
export function type(text: string, o: TypeOpts = {}): Word {
  const { size = 1, depth = 0.26, bevel = 0.03, font = "display", track = font === "mono" ? -0.05 : 0 } = o, F = FONTS[font], color = o.color ?? CREAM;
  const face = M({ color, roughness: 0.35, clearcoat: 0.5, clearcoatRoughness: 0.2, emissive: color, emissiveIntensity: o.lift ?? 0.42, fogK: o.fogK ?? 0.3 }), side = M({ color: o.sideColor ?? INK, roughness: 0.4, metalness: 0.4, fogK: o.fogK ?? 0.3 });
  const group = new THREE.Group(), letters: Letter[] = [], cs = [...text]; let x = 0;
  cs.forEach((ch, i) => {
    const gl = F.glyphs[ch]; if (!gl) throw new Error(`No glyph for "${ch}"`); const w = gl.a / F.cap, obj = new THREE.Group(); let mesh: THREE.Mesh | null = null;
    if (ch !== " ") { mesh = new THREE.Mesh(glyph(font, ch, depth, bevel), [face, side]); mesh.position.set(-w / 2, 0, 0); mesh.castShadow = mesh.receiveShadow = o.shadow ?? true; obj.add(mesh); }
    letters.push({ ch, x: x + w / 2, w, obj, mesh }); group.add(obj); x += w + (F.kern[ch + cs[i + 1]] ?? 0) / F.cap + track;
  });
  const width = x - track, dx = o.align === "left" ? 0 : o.align === "right" ? -width : -width / 2; for (const l of letters) { l.x += dx; l.obj.position.x = l.x; }
  group.scale.setScalar(size); return { group, letters, width: width * size, face };
}
export const measure = (text: string, font: "display" | "mono" = "display", track = font === "mono" ? -0.05 : 0) => { const F = FONTS[font], cs = [...text]; let w = 0; cs.forEach((c, i) => (w += (F.glyphs[c].a + (F.kern[c + cs[i + 1]] ?? 0)) / F.cap + track)); return w - track; };
/** Largest size that keeps the text inside `max` units; other languages reuse the same layouts. */
export const fit = (text: string, size: number, max: number, font: "display" | "mono" = "display") => Math.min(size, max / measure(text, font));

/** The film's way of showing words: every letter starts on its edge at `a`, turns until it can be read, and is gone by `b`. */
export function turn(w: Word, t: number, a: number, b = 1e9, o: { step?: number; dur?: number; dir?: number } = {}) {
  const { step = 0.022, dur = 0.42, dir = 1 } = o, n = w.letters.length; let any = false;
  w.letters.forEach((l, i) => {
    const q = (t - a - i * step) / dur, e = (t - (b - 0.2 - i * 0.004)) / 0.2, k = q <= 0 ? 0 : q >= 1 ? 1 : 1 + 2.2 * (q - 1) ** 3 + 1.2 * (q - 1) ** 2, x = e <= 0 ? 0 : Math.min(1, e) ** 2;
    l.obj.rotation.y = dir * (-(1 - k) * 1.62 + x * 1.62); l.obj.visible = q > 0 && e < 1; if (l.obj.visible) any = true;
  });
  w.group.visible = any;
}

/** Holds a group in front of a camera: x and y in half-frames (−1…1), `z` units away. Words placed this way cannot leave the frame. */
export function pin(g: THREE.Object3D, c: { pos: THREE.Vector3; look: THREE.Vector3; fov: number; roll?: number }, x: number, y: number, z: number) {
  const m = new THREE.Matrix4().lookAt(c.pos, c.look, V(0, 1, 0)), h = Math.tan((c.fov * Math.PI) / 360) * z; g.quaternion.setFromRotationMatrix(m); if (c.roll) g.rotateZ(c.roll);
  g.position.set(x * h * (16 / 9), y * h, -z).applyQuaternion(g.quaternion).add(c.pos); return (h * 32) / 9; // width of the frame there
}
