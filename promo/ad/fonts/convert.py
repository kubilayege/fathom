# Cuts the static fonts the film uses out of the variable ones and writes their outlines as JSON for 3D letters.
#   uv run --with fonttools --with skia-pathops --with uharfbuzz python convert.py Bricolage.ttf MartianMono.ttf
# Sources: github.com/google/fonts, ofl/bricolagegrotesque and ofl/martianmono (SIL Open Font License).
import json, os, sys
from fontTools.ttLib import TTFont
from fontTools.varLib import instancer
from fontTools.ttLib.removeOverlaps import removeOverlaps
from fontTools.pens.recordingPen import DecomposingRecordingPen
import uharfbuzz as hb

here = os.path.dirname(os.path.abspath(__file__))
CHARS = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789 .,!?:;'’“”-–—_&/+=×%#(){}<>[]·…ÇĞİÖŞÜçğıöşüâîû→"

def cut(src, name, axes):
    f = instancer.instantiateVariableFont(TTFont(src), axes, overlap=False); removeOverlaps(f)
    ttf = os.path.join(here, name + ".ttf"); f.save(ttf); f = TTFont(ttf)
    gs, cmap, upm, glyphs = f.getGlyphSet(), f.getBestCmap(), f["head"].unitsPerEm, {}
    for c in dict.fromkeys(CHARS):
        n = cmap.get(ord(c))
        if not n: print(name, "has no", c); continue
        p = DecomposingRecordingPen(gs); gs[n].draw(p); cmds = []
        for op, a in p.value:
            if op == "moveTo": cmds.append(["M", *a[0]])
            elif op == "lineTo": cmds.append(["L", *a[0]])
            elif op == "curveTo": cmds.append(["C", *a[0], *a[1], *a[2]])
            elif op == "qCurveTo":
                pts = list(a)
                if pts[-1] is None:
                    off = pts[:-1]; st = ((off[-1][0] + off[0][0]) / 2, (off[-1][1] + off[0][1]) / 2)
                    cmds.append(["M", *st]); pts = off + [st]
                for i in range(len(pts) - 1):
                    x, y = pts[i]
                    end = ((pts[i][0] + pts[i + 1][0]) / 2, (pts[i][1] + pts[i + 1][1]) / 2) if i < len(pts) - 2 else pts[-1]
                    cmds.append(["Q", x, y, *end])
        glyphs[c] = {"a": f["hmtx"][n][0], "d": cmds}
    font = hb.Font(hb.Face(hb.Blob.from_file_path(ttf)))
    def width(s):
        b = hb.Buffer(); b.add_str(s); b.guess_segment_properties(); hb.shape(font, b, {"kern": True, "liga": False, "calt": False}); return sum(p.x_advance for p in b.glyph_positions)
    kern = {a + b: k for a in glyphs for b in glyphs if (k := width(a + b) - glyphs[a]["a"] - glyphs[b]["a"])}
    json.dump({"upm": upm, "cap": f["OS/2"].sCapHeight, "x": f["OS/2"].sxHeight, "glyphs": glyphs, "kern": kern}, open(os.path.join(here, name + ".json"), "w"), ensure_ascii=False, separators=(",", ":"))
    print(name, upm, f["OS/2"].sCapHeight, len(glyphs), len(kern))

cut(sys.argv[1], "display", {"opsz": 96, "wdth": 100, "wght": 800})
cut(sys.argv[2], "mono", {"wdth": 100, "wght": 700})
