// Frame renderer. Each output frame is the average of many sub-frames, each with its own moment inside the shutter,
// pixel offset, lens position, sun position and sky direction. Motion blur, depth of field, soft shadows and
// ambient occlusion all come out of that average.
import * as THREE from "three";
import { halton } from "./util";

const lin = (hex: string) => { const c = new THREE.Color(hex); return new THREE.Vector3(c.r, c.g, c.b); };
/** Uniforms every material shares: the sky that is also the haze. */
export const U = { uCamP: { value: new THREE.Vector3() }, uTop: { value: lin("#fff") }, uMid: { value: lin("#fff") }, uLow: { value: lin("#fff") }, uGlow: { value: lin("#fff") }, uGlowK: { value: 0 }, uSunD: { value: new THREE.Vector3(0, 1, 0) }, uFog: { value: new THREE.Vector2(20, 0.02) } };
export const HAZE = /* glsl */ `
uniform vec3 uCamP,uTop,uMid,uLow,uGlow,uSunD; uniform float uGlowK; uniform vec2 uFog;
vec3 skyAt(vec3 d){ float y=d.y; vec3 c=y>0.?mix(uMid,uTop,smoothstep(0.,.62,y)):mix(uMid,uLow,smoothstep(0.,.5,-y)); float s=max(dot(d,uSunD),0.); return c+uGlow*uGlowK*(.55*pow(s,5.)+.9*pow(s,60.)); }
vec3 haze(vec3 c,vec3 P,float k){ vec3 D=P-uCamP; float L=length(D); return mix(c,skyAt(D/L),(1.-exp(-max(0.,L-uFog.x)*uFog.y))*k); }
`;

// Reflections only add shine; the sun and the sky light (both with shadows) do the lighting.
THREE.ShaderChunk.envmap_physical_pars_fragment = THREE.ShaderChunk.envmap_physical_pars_fragment.replace("return PI * envMapColor.rgb * envMapIntensity;", "return PI * 0.3 * envMapColor.rgb * envMapIntensity;");

export type MatOpts = THREE.MeshPhysicalMaterialParameters & { /** 0 = untouched by haze */ fogK?: number };
/** Physical material that sits in the haze. */
export function M(o: MatOpts = {}) {
  const { fogK = 1, ...p } = o, m = new THREE.MeshPhysicalMaterial({ roughness: 0.42, metalness: 0, ...p });
  m.onBeforeCompile = (s) => {
    Object.assign(s.uniforms, U);
    s.vertexShader = s.vertexShader.replace("#include <common>", "#include <common>\nvarying vec3 vWP;").replace("#include <project_vertex>", `#include <project_vertex>
      vec4 wpp=vec4(transformed,1.);
      #ifdef USE_INSTANCING
        wpp=instanceMatrix*wpp;
      #endif
      vWP=(modelMatrix*wpp).xyz;`);
    s.fragmentShader = s.fragmentShader.replace("#include <common>", "#include <common>\nvarying vec3 vWP;\n" + HAZE).replace("#include <fog_fragment>", `gl_FragColor.rgb=haze(gl_FragColor.rgb,vWP,${fogK.toFixed(3)});`);
  };
  m.customProgramCacheKey = () => `m${fogK}`;
  return m;
}
/** Unlit shader in the same haze. `body` sets vec4 col. */
export function flat(body: string, uniforms: Record<string, THREE.IUniform> = {}, o: THREE.ShaderMaterialParameters & { fogK?: number; pars?: string } = {}) {
  const { fogK = 1, pars = "", ...rest } = o;
  return new THREE.ShaderMaterial({ ...rest, uniforms: { ...U, ...uniforms } as any,
    vertexShader: "varying vec3 vWP,vN; varying vec2 vUv; void main(){ vUv=uv; mat4 mm=modelMatrix;\n#ifdef USE_INSTANCING\n mm=modelMatrix*instanceMatrix;\n#endif\n vec4 w=mm*vec4(position,1.); vWP=w.xyz; vN=normalize(mat3(mm)*normal); gl_Position=projectionMatrix*viewMatrix*w; }",
    fragmentShader: `varying vec3 vWP,vN; varying vec2 vUv; ${HAZE} ${pars} void main(){ vec4 col=vec4(1.); ${body} col.rgb=haze(col.rgb,vWP,${fogK.toFixed(3)}); gl_FragColor=col; }` });
}

export type Look = { top: string; mid: string; low: string; glow?: string; glowK?: number; sun: string; sunDir: [number, number, number]; sunInt?: number; sky?: string; skyInt?: number; envInt?: number; fog?: [number, number]; exposure?: number };
export type Cam = { pos: THREE.Vector3; look: THREE.Vector3; up?: THREE.Vector3; fov: number; roll?: number; focus?: number; ap?: number; near?: number; far?: number; /** shifts the picture without turning the camera, in half-frames */ shift?: [number, number] };

/** A set: its own scene, light and camera. `update(t)` puts everything where it is at time t. */
export class View {
  scene = new THREE.Scene(); cam: Cam = { pos: new THREE.Vector3(0, 0, 10), look: new THREE.Vector3(), fov: 35 };
  sun = new THREE.DirectionalLight(0xffffff, 3); sky = new THREE.DirectionalLight(0xffffff, 1);
  sunAt = new THREE.Vector3(); sunSize = 12; sunSoft = 0.04; bloom = 0.1; vignette = 0.2; sat = 1.04;
  /** Runs once per frame, before the sub-frames (for pictures inside the picture). */
  pre: ((t: number, p: Pipeline) => void) | null = null;
  dome: THREE.Mesh;
  constructor(public look: Look, public update: (t: number) => void = () => {}) {
    this.dome = new THREE.Mesh(new THREE.SphereGeometry(1, 48, 32), flat("col.rgb=skyAt(normalize(vWP-uCamP));", {}, { side: THREE.BackSide, depthWrite: false, fogK: 0 }));
    this.dome.renderOrder = -100; this.dome.frustumCulled = false; this.dome.scale.setScalar(800); this.scene.add(this.dome);
    for (const l of [this.sun, this.sky]) { l.castShadow = true; l.shadow.mapSize.set(2048, 2048); l.shadow.bias = -0.0004; l.shadow.normalBias = 0.025; this.scene.add(l, l.target); }
    this.sky.shadow.mapSize.set(1024, 1024);
  }
  add(...o: THREE.Object3D[]) { this.scene.add(...o); return this; }
}

export const HF = { type: THREE.HalfFloatType, minFilter: THREE.LinearFilter, magFilter: THREE.LinearFilter, generateMipmaps: false } as const;
function quad(frag: string, uniforms: Record<string, THREE.IUniform>, extra: THREE.ShaderMaterialParameters = {}) {
  const m = new THREE.ShaderMaterial({ uniforms, depthTest: false, depthWrite: false, vertexShader: "varying vec2 v; void main(){ v=uv; gl_Position=vec4(position.xy,0.,1.); }", fragmentShader: "varying vec2 v;\n" + frag, ...extra });
  const mesh = new THREE.Mesh(new THREE.PlaneGeometry(2, 2), m); mesh.frustumCulled = false; const s = new THREE.Scene(); s.add(mesh); return { m, s };
}
/** Buffers for one output size: the film itself, or a picture inside it. */
export class Targets {
  a: THREE.WebGLRenderTarget; acc: THREE.WebGLRenderTarget;
  constructor(public W: number, public H: number, mip = false) {
    this.a = new THREE.WebGLRenderTarget(W, H, { ...HF, depthBuffer: true });
    this.acc = new THREE.WebGLRenderTarget(W, H, { ...HF, type: mip ? THREE.HalfFloatType : THREE.FloatType, depthBuffer: false, ...(mip ? { generateMipmaps: true, minFilter: THREE.LinearMipmapLinearFilter, anisotropy: 8 } : {}) });
  }
}

export type Layer = { view: View; /** weight, for a dissolve */ w?: number };
const envs = new Map<string, THREE.Texture>();

export class Pipeline {
  r: THREE.WebGLRenderer; cam = new THREE.PerspectiveCamera(); qc = new THREE.OrthographicCamera(-1, 1, 1, -1, 0, 1); main: Targets; out: THREE.WebGLRenderTarget; chain: THREE.WebGLRenderTarget[] = []; add; down; up; post; pmrem: THREE.PMREMGenerator;
  constructor(canvas: HTMLCanvasElement, public W: number, public H: number) {
    const r = (this.r = new THREE.WebGLRenderer({ canvas, antialias: false, powerPreference: "high-performance", preserveDrawingBuffer: true }));
    r.setPixelRatio(1); r.setSize(W, H, false); r.toneMapping = THREE.NoToneMapping; r.autoClear = false; r.shadowMap.enabled = true; r.shadowMap.type = THREE.PCFShadowMap; r.shadowMap.autoUpdate = false;
    this.pmrem = new THREE.PMREMGenerator(r); this.main = new Targets(W, H); this.out = new THREE.WebGLRenderTarget(W, H, { depthBuffer: false });
    for (let i = 1; i <= 6; i++) this.chain.push(new THREE.WebGLRenderTarget(Math.max(2, W >> i), Math.max(2, H >> i), { ...HF, depthBuffer: false }));
    this.add = quad("uniform sampler2D a; uniform float w,lift; void main(){ gl_FragColor=vec4(min(texture2D(a,v).rgb,vec3(30.))*lift*w,w); }", { a: { value: null }, w: { value: 1 }, lift: { value: 1 } }, { blending: THREE.CustomBlending, blendSrc: THREE.OneFactor, blendDst: THREE.OneFactor, blendEquation: THREE.AddEquation, transparent: true });
    this.down = quad(`uniform sampler2D a; uniform vec2 px; uniform float first;
      vec3 s(vec2 o){ vec3 c=texture2D(a,v+o*px).rgb; if(first>.5){ float l=max(c.r,max(c.g,c.b)); c*=smoothstep(.95,2.4,l); c=min(c,vec3(10.)); } return c; }
      void main(){ vec3 c=s(vec2(0.))*.25; c+=(s(vec2(1.,1.))+s(vec2(-1.,1.))+s(vec2(1.,-1.))+s(vec2(-1.,-1.)))*.125; c+=(s(vec2(2.,0.))+s(vec2(-2.,0.))+s(vec2(0.,2.))+s(vec2(0.,-2.)))*.0625; gl_FragColor=vec4(c,1.); }`, { a: { value: null }, px: { value: new THREE.Vector2() }, first: { value: 0 } });
    this.up = quad("uniform sampler2D a; uniform vec2 px; void main(){ vec3 c=vec3(0.); for(int j=-1;j<=1;j++)for(int i=-1;i<=1;i++){ float w=(i==0?2.:1.)*(j==0?2.:1.)/16.; c+=w*texture2D(a,v+vec2(i,j)*px).rgb; } gl_FragColor=vec4(c,1.); }", { a: { value: null }, px: { value: new THREE.Vector2() } }, { blending: THREE.AdditiveBlending, transparent: true });
    this.post = quad(`uniform sampler2D a,bl; uniform float bloom,vig,sat,seed,fade,flash; uniform vec2 res;
      vec3 neutral(vec3 c){ float sc=.8-.04,ds=.15; float x=min(c.r,min(c.g,c.b)); float o=x<.08?x-6.25*x*x:.04; c-=o; float pk=max(c.r,max(c.g,c.b)); if(pk<sc) return c; float d=1.-sc; float np=1.-d*d/(pk+d-sc); c*=np/pk; float g=1.-1./(ds*(pk-np)+1.); return mix(c,vec3(np),g); }
      float h(vec2 p){ return fract(sin(dot(p,vec2(12.9898,78.233))+seed)*43758.5453); }
      void main(){ vec2 q=(v-.5)*vec2(res.x/res.y,1.); vec3 c=texture2D(a,v).rgb; c+=texture2D(bl,v).rgb*bloom; c*=1.-vig*smoothstep(.35,1.15,length(q));
        float l=dot(c,vec3(.2126,.7152,.0722)); c=max(vec3(0.),mix(vec3(l),c,sat)); c+=flash; c=neutral(c)*fade;
        c=mix(c*12.92,1.055*pow(max(c,vec3(1e-5)),vec3(1./2.4))-.055,step(.0031308,c));
        float n=h(gl_FragCoord.xy)+h(gl_FragCoord.yx+7.)-1.; c+=n*(1.8/255.); gl_FragColor=vec4(c,1.); }`, { a: { value: this.main.acc.texture }, bl: { value: this.chain[0].texture }, bloom: { value: 0.1 }, vig: { value: 0.2 }, sat: { value: 1 }, seed: { value: 0 }, fade: { value: 1 }, flash: { value: 0 }, res: { value: new THREE.Vector2(W, H) } });
  }
  private draw(q: { s: THREE.Scene }, rt: THREE.WebGLRenderTarget | null, clear = false) { this.r.setRenderTarget(rt); if (clear) this.r.clear(); this.r.render(q.s, this.qc); }
  private apply(v: View) {
    const p = v.look; U.uTop.value.copy(lin(p.top)); U.uMid.value.copy(lin(p.mid)); U.uLow.value.copy(lin(p.low)); U.uGlow.value.copy(lin(p.glow ?? p.sun)); U.uGlowK.value = p.glowK ?? 0; U.uSunD.value.set(...p.sunDir).normalize(); U.uFog.value.set(...(p.fog ?? [20, 0.01]));
    const key = JSON.stringify([p.top, p.mid, p.low, p.sunDir]); let tex = envs.get(key);
    if (!tex) {
      const s = new THREE.Scene(), cp = U.uCamP.value.clone(); U.uCamP.value.set(0, 0, 0); s.add(new THREE.Mesh(new THREE.SphereGeometry(50, 32, 24), v.dome.material));
      const box = (x: number, y: number, z: number, w: number, h: number, k: number) => { const m = new THREE.Mesh(new THREE.PlaneGeometry(w, h), new THREE.MeshBasicMaterial({ color: new THREE.Color(k, k, k), side: THREE.DoubleSide })); m.position.set(x, y, z); m.lookAt(0, 0, 0); s.add(m); };
      box(-14, 15, 13, 12, 7, 7); box(20, 8, 4, 3, 18, 6); box(-20, 5, -6, 3, 16, 4); box(2, 24, -6, 18, 5, 4); box(4, -18, 8, 14, 3, 1.2);
      tex = this.pmrem.fromScene(s, 0.01, 0.1, 100).texture; envs.set(key, tex); U.uCamP.value.copy(cp); this.r.autoClear = false;
    }
    v.scene.environment = tex; v.scene.environmentIntensity = p.envInt ?? 1;
  }

  renderView(v: View, t: number, i: number, n: number, w: number, T: Targets = this.main) {
    v.update(t); this.apply(v); const { r, cam } = this, c = v.cam, asp = T.W / T.H, f = (k: number) => halton(i + 1, k);
    cam.fov = c.fov; cam.aspect = asp; cam.near = c.near ?? 0.1; cam.far = c.far ?? 1000; cam.position.copy(c.pos); cam.up.copy(c.up ?? new THREE.Vector3(0, 1, 0)); cam.lookAt(c.look); if (c.roll) cam.rotateZ(c.roll);
    cam.updateProjectionMatrix(); cam.updateMatrixWorld();
    const e = cam.projectionMatrix.elements, foc = c.focus ?? c.pos.distanceTo(c.look), rad = Math.sqrt(f(5)) * (n > 1 ? c.ap ?? 0 : 0), an = f(7) * Math.PI * 2, lx = Math.cos(an) * rad, ly = Math.sin(an) * rad, jx = (f(2) - 0.5) * 1.2, jy = (f(3) - 0.5) * 1.2;
    cam.position.add(new THREE.Vector3(lx, ly, 0).applyQuaternion(cam.quaternion)); cam.updateMatrixWorld();
    e[8] += (jx * 2) / T.W - (e[0] * lx) / foc + (c.shift?.[0] ?? 0); e[9] += (jy * 2) / T.H - (e[5] * ly) / foc + (c.shift?.[1] ?? 0); cam.projectionMatrixInverse.copy(cam.projectionMatrix).invert();
    U.uCamP.value.copy(cam.position); v.dome.position.copy(cam.position);
    const sd = U.uSunD.value.clone(), tx = new THREE.Vector3(0, 1, 0).cross(sd).normalize(), ty = sd.clone().cross(tx), sr = Math.sqrt(f(11)) * v.sunSoft * 2, sa = f(13) * Math.PI * 2, sj = sd.clone().addScaledVector(tx, Math.cos(sa) * sr).addScaledVector(ty, Math.sin(sa) * sr).normalize();
    const place = (l: THREE.DirectionalLight, d: THREE.Vector3, size: number) => { l.target.position.copy(v.sunAt); l.position.copy(v.sunAt).addScaledVector(d, size * 4); l.target.updateMatrixWorld(); l.updateMatrixWorld(); const s = l.shadow.camera; s.left = s.bottom = -size; s.right = s.top = size; s.near = 0.1; s.far = size * 9; s.updateProjectionMatrix(); l.shadow.normalBias = size * 0.002; };
    place(v.sun, sj, v.sunSize); v.sun.color.set(v.look.sun); v.sun.intensity = v.look.sunInt ?? 3;
    const y = 0.1 + 0.9 * f(17), h = Math.sqrt(1 - y * y), ha = f(19) * Math.PI * 2; place(v.sky, new THREE.Vector3(Math.cos(ha) * h, y, Math.sin(ha) * h), v.sunSize * 1.25); v.sky.color.set(v.look.sky ?? v.look.mid); v.sky.intensity = v.look.skyInt ?? 2;
    r.shadowMap.needsUpdate = true; r.setRenderTarget(T.a); r.clear(); r.render(v.scene, cam);
    const u = this.add.m.uniforms; u.a.value = T.a.texture; u.w.value = w; u.lift.value = v.look.exposure ?? 1; this.draw(this.add, T.acc);
  }
  /** Draws a view into its own buffer. The result is linear light, in `T.acc`. */
  offscreen(v: View, t: number, T: Targets, samples: number, shutter = 0) {
    this.r.setRenderTarget(T.acc); this.r.setClearColor(0x000000, 0); this.r.clear();
    for (let i = 0; i < samples; i++) this.renderView(v, t + ((((i * 7 + 3) % samples) + 0.5) / samples - 0.5) * shutter, i, samples, 1 / samples, T);
  }
  frame(t: number, film: (t: number) => Layer[], o: { samples: number; shutter: number; fps: number; fade?: number; flash?: number; span?: [number, number] }) {
    for (const l of film(t)) l.view.pre?.(t, this);
    this.r.setRenderTarget(this.main.acc); this.r.setClearColor(0x000000, 0); this.r.clear(); let first: View | null = null;
    for (let i = 0; i < o.samples; i++) { // sub-frame times are shuffled against the other sequences, so blur and lens don't correlate
      const st = o.samples > 1 ? (((i * 7 + 3) % o.samples) + 0.5) / o.samples - 0.5 : 0, ts = Math.min(Math.max(o.span?.[0] ?? 0, t + (st * o.shutter) / o.fps), (o.span?.[1] ?? 1e9) - 1e-4);
      const ls = film(ts); first ??= ls[0].view; for (const l of ls) this.renderView(l.view, ts, i, o.samples, (l.w ?? 1) / o.samples);
    }
    let src = this.main.acc.texture; const c = this.chain;
    for (let i = 0; i < c.length; i++) { const u = this.down.m.uniforms, im = src.image as any; u.a.value = src; u.px.value.set(1 / im.width, 1 / im.height); u.first.value = i ? 0 : 1; this.draw(this.down, c[i], true); src = c[i].texture; }
    for (let i = c.length - 1; i > 0; i--) { const u = this.up.m.uniforms; u.a.value = c[i].texture; u.px.value.set(1 / c[i].width, 1 / c[i].height); this.draw(this.up, c[i - 1]); }
    const u = this.post.m.uniforms, v = first!; u.bloom.value = v.bloom; u.vig.value = v.vignette; u.sat.value = v.sat; u.seed.value = (t * 60) % 97; u.fade.value = o.fade ?? 1; u.flash.value = o.flash ?? 0; this.draw(this.post, this.out);
  }
  read(buf: Uint8Array) { this.r.readRenderTargetPixels(this.out, 0, 0, this.W, this.H, buf); }
}
