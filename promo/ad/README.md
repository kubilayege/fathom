# Fathom reklam filmi

53 saniye, 1920×1080, 60 fps, stereo ses. Görüntü ve ses bütünüyle bu klasördeki koddan üretilir; hazır müzik, stok görüntü ya da dış servis yoktur.

**Fikir:** oyun, makine kodu ve okunur cümle aynı nesnedir, yalnızca bakılan yer değişir. Bir görüntü bloklara kesilir ve her blok tek bir noktanın görüş çizgisi boyunca kaydırılır (`src/blocks.ts`). O noktadan bakınca hiçbir şey değişmemiştir; başka her yerden metal komut çubukları görünür. Kamera Fathom'un kendisidir.

```sh
bun promo/ad/sound.ts                  # müzik ve efektler → build/soundtrack.wav
bun promo/ad/make.ts                   # bütün film → fathom-reklam.mp4
bun promo/ad/make.ts --only rush,live  # yalnızca bu sahneleri yeniden çiz, sonra birleştir
bun promo/ad/make.ts --only none       # yalnızca birleştir (ses değiştiyse)
bun promo/ad/render.ts --draft --from 6 --to 12 --out /tmp/x.mp4   # hızlı önizleme
bun promo/ad/render.ts --stills 3.2,24 --dir /tmp/kareler          # tek kareler
```

Gerekenler: bun, ffmpeg, kurulu bir Chromium (`CHROMIUM=/yol`) ve `three` ile `playwright-core` içeren bir `node_modules` (`FATHOM_AD_MODULES=/yol`; varsayılan `~/Joygame/olta/node_modules`). GPU kullanır.

| Dosya | Ne |
| --- | --- |
| `copy.ts` | Ekrandaki her kelime |
| `timeline.ts` | Görüntü ve sesin ortak saati (112,5 BPM) |
| `sound.ts` | Davul, bas, metal, üç nota. Çalgılar ve mastering Olta filminden |
| `src/scenes/` | Sahneler; her biri yalnızca zamana bağlıdır |
| `src/engine.ts`, `src/blocks.ts`, `src/world.ts` | Çizici, bloklar, filmdeki oyun |

## Rakamlar ve örnekler

- Üç komut gerçektir: `08 10 40 B9` = `LDR W8,[X0,#16]`, `08 05 00 11` = `ADD W8,W8,#1`, `08 10 00 B9` = `STR W8,[X0,#16]`.
- "6.952 metot", "20 saniyeden kısa": kök README'deki pseudocode ölçümü (6.952 / 6.952; üç koşuda 12,6, 12,7 ve 18,4 sn). Kalabalık sahnede tam 6.952 blok vardır.
- "10 metottan 8'i": aynı oyunun C# ölçümü (5.559 / 6.819, %81,5). Gerisi pseudocode olarak kalır.
- Oyun, alan adları ve kod satırları bu film için uyduruldu. Arka plandaki öbür baytlar rastgele üretilmiş ARM64 komutlarıdır.

Yazı tipleri: Bricolage Grotesque ve Martian Mono (SIL Open Font License, `fonts/OFL-*.txt`). `build/` git'e girmez.
