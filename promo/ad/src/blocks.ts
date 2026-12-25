// The one idea of the film. A picture is cut into blocks and each block is moved along the line of sight of a single
// point (the "eye"). Seen from that point nothing has changed; from anywhere else it is a cloud of metal bars.
// Every bar is one ARM64 instruction: four bytes, stamped on its sides. The picture is only on its front.
import * as THREE from "three";
import { HAZE, M, U } from "./engine";
import { INK, STEEL } from "./type";
import { rng } from "./util";

/** A box whose rounded edge keeps its width however the box is stretched: 4×4 points a side. */
function boxGeo() {
  const pos: number[] = [], off: number[] = [], fn: number[] = [], idx: number[] = [], C = [-1, -1, 1, 1], O = [-1, 0, 0, 1];
  for (let ax = 0; ax < 3; ax++) for (const s of [-1, 1]) {
    const u = (ax + 1) % 3, v = (ax + 2) % 3, base = pos.length / 3;
    for (let j = 0; j < 4; j++) for (let i = 0; i < 4; i++) { const p = [0, 0, 0], o = [0, 0, 0], f = [0, 0, 0]; p[ax] = s; p[u] = C[i]; p[v] = C[j]; o[ax] = s; o[u] = O[i]; o[v] = O[j]; f[ax] = s; const l = Math.hypot(...o); pos.push(...p); off.push(o[0] / l, o[1] / l, o[2] / l); fn.push(...f); }
    for (let j = 0; j < 3; j++) for (let i = 0; i < 3; i++) { const a = base + j * 4 + i, q = s > 0 ? [a, a + 1, a + 5, a, a + 5, a + 4] : [a, a + 5, a + 1, a, a + 4, a + 5]; idx.push(...q); }
  }
  const g = new THREE.InstancedBufferGeometry(); g.setAttribute("position", new THREE.Float32BufferAttribute(pos, 3)); g.setAttribute("normal", new THREE.Float32BufferAttribute(off, 3)); g.setAttribute("aFace", new THREE.Float32BufferAttribute(fn, 3)); g.setIndex(idx); return g;
}
let hexTex: THREE.Texture | null = null;
function hex() {
  if (hexTex) return hexTex; const c = document.createElement("canvas"), n = 128; c.width = c.height = n * 16; const x = c.getContext("2d")!; x.fillStyle = "#000"; x.fillRect(0, 0, c.width, c.height); x.fillStyle = "#fff"; x.font = `700 ${n * 0.6}px Mono`; x.textAlign = "center"; x.textBaseline = "alphabetic";
  for (let i = 0; i < 256; i++) x.fillText(i.toString(16).toUpperCase().padStart(2, "0"), (i % 16) * n + n / 2, (i >> 4) * n + n * 0.74);
  hexTex = new THREE.CanvasTexture(c); hexTex.anisotropy = 16; hexTex.flipY = false; return hexTex;
}
/** Instructions a compiler could have written: loads, stores, adds, calls, branches, compares. */
export function word(r: () => number): number[] {
  const R = () => Math.floor(r() * 24), im = () => Math.floor(r() * 40); let w: number;
  switch (Math.floor(r() * 9)) {
    case 0: w = 0xb9400000 | (im() << 10) | (R() << 5) | R(); break; case 1: w = 0xb9000000 | (im() << 10) | (R() << 5) | R(); break;
    case 2: w = 0xf9400000 | (im() << 10) | (R() << 5) | R(); break; case 3: w = 0x11000000 | (im() << 10) | (R() << 5) | R(); break;
    case 4: w = 0x94000000 | Math.floor(r() * 0x1ffffff); break; case 5: w = 0xb4000000 | (im() << 5) | R(); break;
    case 6: w = 0x6b00001f | (R() << 16) | (R() << 5); break; case 7: w = 0xaa0003e0 | (R() << 16) | R(); break; default: w = 0x1e200800 | (R() << 16) | (R() << 5) | R();
  }
  w >>>= 0; return [w & 255, (w >>> 8) & 255, (w >>> 16) & 255, w >>> 24];
}
export type Cell = { x: number; y: number; w: number; h: number }; // centre and half size, picture = −1…1
/** Cuts the picture into n pieces, smaller where `want` is high. */
export function cut(n: number, aspect: number, want: (x: number, y: number) => number, seed = 1): Cell[] {
  const r = rng(seed), heap: [number, Cell][] = [], sc = (c: Cell) => c.w * c.h * (want(c.x, c.y) + 0.6 * Math.max(want(c.x - c.w * 0.6, c.y), want(c.x + c.w * 0.6, c.y), want(c.x, c.y - c.h * 0.6), want(c.x, c.y + c.h * 0.6))) * (0.7 + 0.6 * r());
  const push = (c: Cell) => { heap.push([sc(c), c]); let i = heap.length - 1; while (i) { const p = (i - 1) >> 1; if (heap[p][0] >= heap[i][0]) break; [heap[p], heap[i]] = [heap[i], heap[p]]; i = p; } };
  const pop = () => { const top = heap[0][1], last = heap.pop()!; if (heap.length) { heap[0] = last; let i = 0; for (;;) { const a = 2 * i + 1, b = a + 1; let m = i; if (a < heap.length && heap[a][0] > heap[m][0]) m = a; if (b < heap.length && heap[b][0] > heap[m][0]) m = b; if (m === i) break; [heap[m], heap[i]] = [heap[i], heap[m]]; i = m; } } return top; };
  push({ x: 0, y: 0, w: 1, h: 1 });
  while (heap.length < n) { const c = pop(), k = 0.36 + 0.28 * r(); if (c.w * aspect * (0.75 + 0.5 * r()) > c.h * 1.25) { push({ ...c, x: c.x - c.w * (1 - k), w: c.w * k }); push({ ...c, x: c.x + c.w * k, w: c.w * (1 - k) }); } else { push({ ...c, y: c.y - c.h * (1 - k), h: c.h * k }); push({ ...c, y: c.y + c.h * k, h: c.h * (1 - k) }); } }
  return heap.map((h) => h[1]);
}
export type BlockOpts = { cells: Cell[]; pos: THREE.Vector3; look: THREE.Vector3; /** distance of the flat picture from the eye, and its vertical field of view */ dist: number; fov: number; aspect?: number; near?: number; far?: number; seed?: number; steel?: string; ink?: string; /** overrides the depth (× dist) of a cell */ depth?: (c: Cell, i: number, r: number) => number; len?: number; bevel?: number; words?: (i: number) => number[] | null };
export class Blocks {
  mesh: THREE.Mesh; u; count: number; frame = new THREE.Matrix4(); depths: Float32Array;
  constructor(public o: BlockOpts) {
    const { cells, dist, fov, aspect = 16 / 9, near = 0.42, far = 2.4, seed = 7 } = o, n = (this.count = cells.length), r = rng(seed), g = boxGeo(), ty = Math.tan((fov * Math.PI) / 360), tx = ty * aspect;
    const a = new Float32Array(n * 4), d = (this.depths = new Float32Array(n * 4)), w = new Float32Array(n * 4);
    cells.forEach((c, i) => {
      a.set([c.x, c.y, c.w, c.h], i * 4); const q = r(), s = o.depth ? o.depth(c, i, q) : near * (far / near) ** q, side = Math.min(c.w * tx, c.h * ty) * 2 * dist;
      d.set([s, Math.max(side * 4 * (o.len ?? 1), dist * 0.06), r(), r()], i * 4); w.set(o.words?.(i) ?? word(r), i * 4);
    });
    g.instanceCount = n; g.setAttribute("aCell", new THREE.InstancedBufferAttribute(a, 4)); g.setAttribute("aDep", new THREE.InstancedBufferAttribute(d, 4)); g.setAttribute("aWord", new THREE.InstancedBufferAttribute(w, 4));
    const black = new THREE.DataTexture(new Uint8Array([0, 0, 0, 255]), 1, 1); black.needsUpdate = true;
    this.u = { uK: { value: 1 }, uTan: { value: new THREE.Vector2(tx, ty) }, uD: { value: dist }, uBev: { value: o.bevel ?? 0.012 }, uPic: { value: black as THREE.Texture }, uBake: { value: 0 }, uHex: { value: hex() }, uSteel: { value: new THREE.Color(o.steel ?? STEEL) }, uInk: { value: new THREE.Color(o.ink ?? "#dfe6f2") }, uInkK: { value: 0.8 }, uStag: { value: 0.35 }, uCode: { value: black as THREE.Texture }, uCodeK: { value: 0 }, uDrop: { value: 0 }, uSize: { value: 1 }, uPush: { value: new THREE.Vector4(0, 0, 0, 0) } };
    const vert = /* glsl */ `
      attribute vec3 aFace; attribute vec4 aCell,aDep,aWord; uniform float uK,uD,uBev,uStag,uDrop,uSize; uniform vec2 uTan; uniform vec4 uPush;
      float bk(){ return clamp(uK*(1.+uStag)-aDep.z*uStag,0.,1.); }
      vec3 bhalf(){ return vec3(aCell.zw*uTan*uD,aDep.y*.5); }
      vec3 blockPos(){ float k=bk(); vec3 h=bhalf(); float b=min(uBev*uD*min(1.,k*3.),min(h.x,h.y)*.45); vec3 q=position*(h-b)+normal*b; float s=mix(1.,aDep.x,k*k*(3.-2.*k)); vec3 c=vec3(aCell.xy*uTan*uD,-uD-h.z);
        vec2 e=aCell.xy-uPush.xy; float pr=length(e*vec2(uTan.x/uTan.y,1.)),pw=uPush.z*exp(-pr*pr*uPush.w); vec3 w=(c+q*uSize)*s; w+=vec3(normalize(e+1e-4)*pw*uD*(.25+.5*aDep.w),pw*uD*(.5+.9*aDep.z)); w.y-=uDrop*uDrop*uD*(.6+1.2*aDep.w); return w; }`;
    const mat = M({ color: "#ffffff", metalness: 0.62, roughness: 0.36, side: THREE.FrontSide }), base = mat.onBeforeCompile.bind(mat);
    mat.onBeforeCompile = (s, rr) => {
      base(s, rr); Object.assign(s.uniforms, this.u);
      s.vertexShader = s.vertexShader.replace("#include <common>", "#include <common>\n varying vec3 vL,vF; varying vec4 vWd,vRnd; varying vec2 vPic; varying vec3 vH; flat varying float vKK;" + vert)
        .replace("#include <begin_vertex>", "vec3 transformed=blockPos();").replace("#include <beginnormal_vertex>", "vec3 objectNormal=normal; vH=bhalf(); { float b=min(uBev*uD*min(1.,bk()*3.),min(vH.x,vH.y)*.45); vL=position*(vH-b)+normal*b; } vF=aFace; vWd=aWord; vRnd=aDep; vKK=bk(); vPic=(aCell.xy+aCell.zw*vL.xy/vH.xy)*.5+.5;");
      s.fragmentShader = s.fragmentShader.replace("#include <common>", `#include <common>
        varying vec3 vL,vF,vH; varying vec4 vWd,vRnd; varying vec2 vPic; flat varying float vKK; uniform sampler2D uPic,uHex,uCode; uniform float uBake,uInkK,uCodeK; uniform vec3 uSteel,uInk; vec3 gPaint; float gFront,gStamp,gGroove;
        float stamp(vec2 g,float b){ vec2 c=vec2(mod(b,16.),floor(b/16.)); vec2 q=clamp(g,0.02,.98); vec2 uv=(c+vec2(q.x,1.-q.y))/16.; return textureGrad(uHex,uv,dFdx(g)/16.,dFdy(g)/16.).r*step(0.,g.x)*step(g.x,1.)*step(0.,g.y)*step(g.y,1.); }`)
        .replace("#include <color_fragment>", `
        gFront=step(.5,vF.z); gPaint=texture2D(uPic,vPic).rgb; gStamp=0.; gGroove=0.; vec3 steel=uSteel*(.72+.6*vRnd.w);
        if(gFront>.5&&uCodeK>0.){ vec2 f=vL.xy/vH.xy*.5+.5; float asp=vH.x/vH.y; float rows=max(1.,floor(2.2/max(asp,.35))); float ln=floor((1.-f.y)*rows); vec2 cu=vec2(f.x*asp*rows*.045+.004,(floor(mod(vRnd.z*97.+ln*7.,32.))+fract((1.-f.y)*rows))/32.); float a=texture2D(uCode,cu).r; gPaint*=mix(1.,mix(.72,1.75,a),uCodeK); }
        if(gFront<.5&&vF.z>-.5){ float al=clamp(.5-vL.z/vH.z*.5,0.,1.); bool sx=abs(vF.x)>.5; float ac=sx?vL.y:vL.x, ha=sx?vH.y:vH.x; if(vF.x<-.5||vF.y>.5) al=1.-al; float seg=al*4.,ix=min(3.,floor(seg)); bool rev=(vF.x<-.5||vF.y>.5); float bi=rev?3.-ix:ix; bi=ix; float L=vH.z*2./4.,qz=min(L,ha*2.)*.92; vec2 g=vec2((fract(seg)-.5)*L/qz+.5,ac/qz+.5); float by=bi<.5?vWd.x:bi<1.5?vWd.y:bi<2.5?vWd.z:vWd.w;
          gStamp=stamp(g,by); float hi=stamp(g+vec2(-.012,.016),by); float ed=(fract(seg)-.5); float gw=L*(.5-abs(ed)); gGroove=(ix>0.&&ed<0.||ix<3.&&ed>0.)?smoothstep(uGw(),0.,gw):0.; steel*=1.-.55*gGroove; steel=mix(steel,uInk,gStamp*uInkK)*(1.-.5*clamp(hi-gStamp,0.,1.)); }
        diffuseColor.rgb=mix(steel,gPaint,gFront);`).replace("float stamp(", "uniform float uD,uBev; float uGw(){ return uD*uBev*1.1; }\n float stamp(")
        .replace("#include <roughnessmap_fragment>", "#include <roughnessmap_fragment>\n roughnessFactor=mix(roughnessFactor+.14*(vRnd.z-.5)+.25*gStamp,.5,gFront);").replace("#include <metalnessmap_fragment>", "#include <metalnessmap_fragment>\n metalnessFactor*=(1.-gFront)*(1.-.8*gStamp*uInkK);")
        .replace(/gl_FragColor\.rgb=haze\(gl_FragColor\.rgb,vWP,[\d.]+\);/, "{ float bk=uBake*gFront; gl_FragColor.rgb=mix(haze(gl_FragColor.rgb,vWP,1.),gPaint,bk); }");
    };
    mat.customProgramCacheKey = () => "blocks";
    const dm = new THREE.MeshDepthMaterial(); dm.onBeforeCompile = (s) => { Object.assign(s.uniforms, this.u); s.vertexShader = s.vertexShader.replace("#include <common>", "#include <common>\n" + vert).replace("#include <begin_vertex>", "vec3 transformed=blockPos();"); }; dm.customProgramCacheKey = () => "blocksd";
    this.mesh = new THREE.Mesh(g, mat); this.mesh.customDepthMaterial = dm; this.mesh.frustumCulled = false; this.mesh.castShadow = this.mesh.receiveShadow = true; this.mesh.matrixAutoUpdate = false;
    this.setEye(o.pos, o.look);
  }
  setEye(pos: THREE.Vector3, look: THREE.Vector3) { const m = new THREE.Matrix4().lookAt(pos, look, new THREE.Vector3(0, 1, 0)); m.setPosition(pos); this.frame.copy(m); this.mesh.matrix.copy(m); this.mesh.matrixWorldNeedsUpdate = true; return this; }
  /** World position of the front of cell i. */
  front(i: number, k = 1) { const c = this.o.cells[i], s = 1 + (this.depths[i * 4] - 1) * k, t = this.u.uTan.value, D = this.o.dist; return new THREE.Vector3(c.x * t.x * D * s, c.y * t.y * D * s, -D * s).applyMatrix4(this.frame); }
}
void U; void HAZE; void INK;
/** A flat picture drawn on a canvas, `draw` works in 1920×1080 units. */
export function poster(draw: (x: CanvasRenderingContext2D) => void, scale = 2) {
  const c = document.createElement("canvas"); c.width = 1920 * scale; c.height = 1080 * scale; const x = c.getContext("2d")!; x.scale(scale, scale); draw(x); const t = new THREE.CanvasTexture(c); t.colorSpace = THREE.SRGBColorSpace; t.anisotropy = 16; return t;
}
