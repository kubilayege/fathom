// Makes the finished film: renders it scene by scene (several at once), joins the parts and adds the soundtrack.
//   bun promo/ad/make.ts                       everything → promo/ad/fathom-reklam.mp4
//   bun promo/ad/make.ts --only rush,live       re-render just these scenes, then join
//   bun promo/ad/make.ts --only none           join only (after a change in sound.ts)
//   options: --jobs 3  --samples 8  --lang tr  --out file.mp4
import { join } from "node:path";
import { existsSync, mkdirSync } from "node:fs";
import { DURATION, S } from "./timeline";

const args = process.argv.slice(2), opt = (k: string, d: string) => { const i = args.indexOf(`--${k}`); return i >= 0 ? args[i + 1] : d; };
const dir = import.meta.dir, lang = opt("lang", "tr"), only = opt("only", ""), parts = join(dir, "build", `parts-${lang}`), out = opt("out", join(dir, lang === "tr" ? "fathom-reklam.mp4" : `fathom-reklam-${lang}.mp4`));
mkdirSync(parts, { recursive: true });

const starts: [string, number][] = [["game", S.game], ["side", S.side], ["bars", S.bars], ["poster", S.poster - 1.5], ["rush", S.all], ["live", S.live], ["ports", S.ports], ["cs", S.cs], ["single", S.single], ["night", S.night], ["logo", S.logo]];
const scenes = starts.map(([name, from], i) => ({ name, from, to: starts[i + 1]?.[1] ?? DURATION, file: join(parts, `${String(i).padStart(2, "0")}-${name}.mp4`) }));
const todo = scenes.filter((s) => (only ? only.split(",").includes(s.name) : true)).sort((a, b) => b.to - b.from - (a.to - a.from));

const run = async (cmd: string[], label: string) => { const p = Bun.spawn(cmd, { stdout: "pipe", stderr: "inherit" }); const text = await new Response(p.stdout).text(); if ((await p.exited) !== 0) throw new Error(`${label} failed\n${text}`); return text.trim().split("\n").at(-1); };
await Promise.all(Array.from({ length: Number(opt("jobs", "3")) }, async () => {
  for (let s; (s = todo.shift()); ) console.log(s.name, await run(["bun", join(dir, "render.ts"), "--silent", "--part", "--lang", lang, "--samples", opt("samples", "8"), "--from", String(s.from), "--to", String(s.to), "--out", s.file], s.name));
}));

const missing = scenes.filter((s) => !existsSync(s.file)); if (missing.length) throw new Error(`not rendered yet: ${missing.map((s) => s.name).join(", ")}`);
const list = join(parts, "list.txt"), wav = join(dir, "build/soundtrack.wav"), sound = existsSync(wav); await Bun.write(list, scenes.map((s) => `file '${s.file}'`).join("\n"));
await run(["ffmpeg", "-y", "-loglevel", "error", "-f", "concat", "-safe", "0", "-i", list, ...(sound ? ["-i", wav] : []), "-map", "0:v", ...(sound ? ["-map", "1:a"] : []), "-r", "60", "-frames:v", String(DURATION * 60),
  "-c:v", "libx264", "-preset", "slow", "-crf", "16", "-profile:v", "high", "-pix_fmt", "yuv420p", "-g", "120", "-x264-params", "aq-mode=3:aq-strength=0.9", "-colorspace", "bt709", "-color_primaries", "bt709", "-color_trc", "bt709", "-color_range", "tv",
  ...(sound ? ["-c:a", "aac", "-b:a", "320k", "-ar", "48000"] : []), "-t", String(DURATION), "-movflags", "+faststart", out], "join");
console.log(`wrote ${out}${sound ? "" : " (no soundtrack: run bun promo/ad/sound.ts first)"}`);
