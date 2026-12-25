import { Pipeline } from "./engine";
import { languages } from "../copy";
import { makeFilm } from "./film";

const w = window as any;
w.boot = async (o: { W: number; H: number; samples: number; fps: number; lang: string; shutter: number }) => {
  await Promise.all([document.fonts.load("800 40px Display"), document.fonts.load("700 40px Mono")]); await document.fonts.ready;
  const pipe = new Pipeline(document.getElementById("c") as HTMLCanvasElement, o.W, o.H), film = makeFilm(languages[o.lang], pipe), buf = new Uint8Array(o.W * o.H * 4);
  const draw = (t: number, into: Uint8Array) => { pipe.frame(t, film.layers, { samples: o.samples, shutter: o.shutter, fps: o.fps, fade: film.fade(t), flash: film.flash(t), span: film.span(t) }); pipe.read(into); };
  const send = (b: Uint8Array) => fetch("/frame", { method: "POST", body: b as any });
  w.film = film;
  w.render = async (t: number) => { draw(t, buf); await send(buf); };
  // whole range inside the page: the next frame is drawn while the last one is still on its way to ffmpeg
  w.range = async (a: number, b: number) => {
    const two = [buf, new Uint8Array(buf.length)]; let last: Promise<unknown> = Promise.resolve();
    for (let i = a; i < b; i++) { const into = two[i & 1]; draw(i / o.fps, into); await last; last = send(into); }
    await last;
  };
};
