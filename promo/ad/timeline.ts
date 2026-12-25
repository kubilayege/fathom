// One clock for picture and sound. 112.5 BPM: a beat is 32 frames, a bar 128 frames (2.133 s).
export const BEAT = 32 / 60, BAR = BEAT * 4;
export const at = (bar: number, beat = 0) => bar * BAR + beat * BEAT;
export const DURATION = at(25);
export const S = { game: 0, side: at(1), bars: at(3), poster: at(8), all: at(9, 3), live: at(13, 0.5), ports: at(15), cs: at(17), single: at(19), night: at(20), logo: at(22) };
/** The heart is picked up; three notes, 3 → 4. The same three notes come back for every "understood". */
export const PICK = at(0, 3);
/** The bars: question, answer, three turns, "Neyi?", the names, the right name lands, the camera flies to the point. */
export const B = { ask: at(3, 1.5), answer: at(4, 1), turns: [at(5), at(5, 1), at(5, 2)], what: at(5, 3), names: at(6), land: at(7), fly: at(7, 1.5) };
export const P = { meaning: at(8, 1), pop: at(9, 1.25) };
export const A = { type: at(10, 2), typed: at(11, 2), go: at(12), lock: at(13), count: at(13, 0.75), read: at(13, 3), time: at(14, 1) };
export const K = { ios: at(16), share: at(17, 2), rest: at(18, 1), no: [at(19)], one: at(19, 2) };
export const N = { own: at(20, 1), up: at(21, 2) };
export const L = { lock: at(22, 3), tag: at(23, 1), cat: at(23, 3) };
