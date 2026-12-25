// Draws the film frame by frame and hands it to ffmpeg.
//   bun promo/ad/render.ts --stills 3.2,24 --dir /tmp/ad        single frames
//   bun promo/ad/render.ts --from 20 --to 25 --draft --out x.mp4   a fast, small preview
//   options: --samples 12  --lang tr  --scale 1  --silent  --part (near-lossless, for make.ts)
// three and playwright-core are borrowed from another checkout: FATHOM_AD_MODULES=/path/to/node_modules
import { existsSync, mkdirSync } from "node:fs";
import { join } from "node:path";
import { Glob } from "bun";
import { DURATION } from "./timeline";

const HOME = process.env.HOME ?? "", NM = process.env.FATHOM_AD_MODULES ?? join(HOME, "Joygame/olta/node_modules"), { chromium } = await import(join(NM, "playwright-core/index.mjs"));
const args = process.argv.slice(2), has = (k: string) => args.includes(`--${k}`), opt = (k: string, d: string) => { const i = args.indexOf(`--${k}`); return i >= 0 ? args[i + 1] : d; };
const draft = has("draft"), fps = Number(opt("fps", draft ? "30" : "60")), scale = Number(opt("scale", draft ? "0.5" : "1")), samples = Number(opt("samples", draft ? "4" : "12")), lang = opt("lang", "tr");
const from = Number(opt("from", "0")), to = Number(opt("to", String(DURATION))), W = Math.round(960 * scale) * 2, H = Math.round(540 * scale) * 2, dir = import.meta.dir, out = opt("out", join(dir, "fathom-reklam.mp4"));

const three = { name: "three", setup(b: any) { b.onResolve({ filter: /^three(\/|$)/ }, (a: any) => ({ path: a.path === "three" ? join(NM, "three/build/three.module.js") : join(NM, a.path) })); } };
const built = await Bun.build({ entrypoints: [join(dir, "src/main.ts")], target: "browser", format: "esm", plugins: [three] }); if (!built.success) { for (const l of built.logs) console.error(l); process.exit(1); }
const js = await built.outputs[0].text();
let onFrame: ((b: Uint8Array) => Promise<void> | void) | null = null;
const server = Bun.serve({ port: 0, idleTimeout: 120, maxRequestBodySize: 1 << 28, async fetch(q) {
  const p = new URL(q.url).pathname;
  if (p === "/") return new Response(`<!doctype html><meta charset="utf-8"><style>@font-face{font-family:Display;src:url(/display.ttf);font-weight:800}@font-face{font-family:Mono;src:url(/mono.ttf);font-weight:700}body{margin:0;background:#000}</style><canvas id="c"></canvas><script type="module" src="/main.js"></script>`, { headers: { "content-type": "text/html" } });
  if (p === "/main.js") return new Response(js, { headers: { "content-type": "text/javascript" } });
  if (p.endsWith(".ttf")) return new Response(Bun.file(join(dir, "fonts", p)));
  if (p === "/frame") { await onFrame?.(new Uint8Array(await q.arrayBuffer())); return new Response("ok"); }
  return new Response("", { status: p === "/favicon.ico" ? 200 : 404 });
} });
// Any installed Chromium will do; the full browser (not the headless shell) can use the GPU.
let exe = process.env.CHROMIUM ?? ""; const root = join(HOME, "Library/Caches/ms-playwright"); if (!exe && existsSync(root)) for (const f of new Glob("chromium-*/*/*.app/Contents/MacOS/*").scanSync({ cwd: root })) exe = join(root, f);
const browser = await chromium.launch({ ...(exe ? { executablePath: exe } : { channel: "chrome" }), args: ["--headless=new", "--use-angle=metal", "--enable-gpu", "--ignore-gpu-blocklist"] }), page = await browser.newPage({ viewport: { width: 800, height: 450 } });
page.on("pageerror", (e: Error) => console.error("page error:", e.message)); page.on("console", (m: any) => { if (m.type() === "error" || m.type() === "log") console.error("page:", m.text().slice(0, 2500)); });
await page.goto(`http://localhost:${server.port}/`); await page.waitForFunction(() => (window as any).boot); await page.evaluate((o: any) => (window as any).boot(o), { W, H, samples, fps, lang, shutter: Number(opt("shutter", "0.6")) });

const raw = (r: number) => ["-f", "rawvideo", "-pix_fmt", "rgba", "-s", `${W}x${H}`, "-framerate", String(r), "-i", "-"];
if (opt("stills", "")) {
  const d = opt("dir", "/tmp/fathom-ad"); mkdirSync(d, { recursive: true });
  for (const s of opt("stills", "").split(",").map(Number)) { const f = join(d, `t${s.toFixed(2).padStart(6, "0")}.${opt("ext", "png")}`), t0 = Date.now(); onFrame = async (b) => { await Bun.spawn(["ffmpeg", "-y", "-loglevel", "error", ...raw(1), "-vf", "vflip", "-q:v", "3", "-update", "1", f], { stdin: b, stderr: "inherit" }).exited; }; await page.evaluate((t: number) => (window as any).render(t), s); console.log(f, `${Date.now() - t0} ms`); }
} else {
  const a = Math.round(from * fps), b = Math.round(to * fps), wav = join(dir, "build/soundtrack.wav"), sound = !has("silent") && existsSync(wav);
  const ff = Bun.spawn(["ffmpeg", "-y", "-loglevel", "error", ...raw(fps), ...(sound ? ["-ss", String(from), "-t", String(to - from), "-i", wav] : []), "-vf", "vflip,scale=out_color_matrix=bt709:out_range=tv,format=yuv420p", "-c:v", "libx264", "-preset", draft || has("part") ? "veryfast" : "slow", "-crf", draft ? "23" : has("part") ? "8" : "16", "-profile:v", "high", "-g", String(fps * 2), "-colorspace", "bt709", "-color_primaries", "bt709", "-color_trc", "bt709", "-color_range", "tv", ...(sound ? ["-c:a", "aac", "-b:a", "320k", "-ar", "48000", "-shortest"] : []), "-movflags", "+faststart", out], { stdin: "pipe", stdout: "inherit", stderr: "inherit" });
  const t0 = Date.now(); let n = 0; onFrame = async (px) => { ff.stdin.write(px); await ff.stdin.flush(); if (++n % (fps * 2) === 0) console.log(`${((a + n) / fps).toFixed(1)} s · ${n}/${b - a} · ${((Date.now() - t0) / n).toFixed(0)} ms/frame`); };
  await page.evaluate(([a, b]: number[]) => (window as any).range(a, b), [a, b]); await ff.stdin.end(); await ff.exited; console.log(`wrote ${out} in ${((Date.now() - t0) / 1000).toFixed(0)} s`);
}
await browser.close(); server.stop(true);
