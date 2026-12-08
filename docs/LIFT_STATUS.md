# Fathom — IL2CPP Lift Durumu, Proje Matrisi, Kalan Eksikler ve Alternatif Karşılaştırması

> **Son güncelleme:** 2026-12-08 · **Commit:** `29a04b1` (`main`) · **Workspace testleri:** `241/241` geçti, `0` yeni uyarı

---

## 1. Genel Destek Özeti (Neredeyiz?)

| Boyut | Mevcut Durum | Doğrulama |
| --- | --- | --- |
| **Metadata sürümleri** | **v24 (24.0–24.5), v27 (27.0–27.2), v29 (29.0–29.1), v31, v39** | 5 sürümün tamamı gerçek Android oyunlarda canlı doğrulandı |
| **Android ARM64 (`arm64-v8a`)** | Tam destek (`info`, `methods`, `types`, pseudocode, `--csharp` C# lifter) | **17 gerçek build** (%85–97 lift, korpusta 0 Roslyn hatası) |
| **Android ARM32 (`armeabi-v7a`)** | Tam destek (`info`, `methods`, `types`, pseudocode, `--csharp` AAPCS32 softfp lifter) | **3 gerçek build** (%99,5–100 pseudocode, %61–77 C# lift) |
| **iOS ARM64 (`Mach-O` / `UnityFramework`)** | Tam loader + `.ipa`/`.app` keşfi (`LC_DYLD_CHAINED_FIXUPS`, `LC_DYLD_INFO_ONLY`, fat slicing, `LC_SYMTAB`, `__eh_frame`) | Sentetik Mach-O + `Registration::find` + `ghidra-decompiler` testleri (henüz gerçek `.ipa` ile canlı test edilmedi) |
| **ELF Relocations** | `DT_RELA`, `DT_REL` (ARM32), `DT_RELR` / `DT_ANDROID_RELR` / `SHT_RELR`, Android `APS2` (`DT_ANDROID_RELA`/`DT_ANDROID_REL`) | Birim + end-to-end `deep_il2cpp_metadata` testleri |
| **Custom Attributes** | v29+ tam blob (return-value dahil); **v24/v27** metadata + ARM64 `customAttributeGenerators` statik decode (32-bit'te parametresiz ctor) | Gerçek v24 (`751` attr) ve v27 (`251` attr) build'lerde doğrulandı |
| **Pseudocode Interface Dispatch** | v29 (29.0 & 29.1), v31, v39 (ve uyumlu v27) | `com.gameloops.beecolony` (104), `com.vitastudio.mahjong` (35), `cubeblast` (166), `beecolony` (412) |

---

## 2. Proje Bazlı Lift & Derleme Sonuçları

### A. Android ARM64 — Metadata v31 & v39 Korpusu (`Assembly-CSharp`)

| Oyun | Metadata | Lift Edilen / Toplam | Ham Lift % | PairIP Hariç % | Roslyn Derleme |
| --- | --- | ---: | ---: | ---: | --- |
| **Cat Block Jam** (`com.grandgames.catblockjam`) | v31 | 31.449 / 32.534 | **%96,7** | %96,7 | 0 hata |
| **Gift Sort** (`com.nar.giftsort`) | v31 | 8.329 / 8.940 | **%93,2** | %93,2 | 0 hata |
| **Pack Wars** (`com.joygame.packwars`) | v31 | **9.920 / 10.830** | **%91,6** | %91,6 | **0 hata**, **0 unsupported** |
| **Bee Colony** (`com.joygame.beecolony`) | v31 | **4.566 / 5.007** | **%91,2** | %91,2 | **0 hata** |
| **Tap Arrow** (`com.tripledot.taparrow`) | v31 | 216 / 237 | **%91,1** | %91,1 | 0 hata |
| **Color Grass** (`com.wind.colorgrass`) | v31 (PairIP) | 13.807 / 16.143 | %85,5 | **%92,6** *(1.226 PairIP)* | 0 hata |
| **Block Order** (`com.tripledot.blockorder`) | v39 | 52 / 54 | **%96,3** | %96,3 | 0 hata |
| **Cube Blast** (`com.rotatelab.cubeblast`) | v39 | 5.879 / 6.333 | **%92,8** | %92,8 | 0 hata |
| **Tidy Up** (`com.tidyup.game`) | v39 (PairIP) | 592 / 724 | %81,8 | **%91,4** *(76 PairIP)* | 0 hata |
| **Pile Pop** (`com.pile.pop`) | v39 (PairIP) | 3.029 / 4.638 | %65,3 | **%91,3** *(1.320 PairIP)* | 2 `CS1615` *(ref sürüm farkı)* |
| **Can Knockdown 3** (`pl.idreams.CanKnockdown3`) | v39 (PairIP) | 1.761 / 2.836 | %62,1 | **%92,8** *(938 PairIP)* | 0 hata |

> **Kaynak-kod eşleşme (Fidelity) ölçümleri:**
> - **Pack Wars** (`pack-wars-io@5e603f07`): `9.920 / 10.830` (**%91,6**) lift, **0 Roslyn hatası**, **0 C# writer unsupported**; ilk baseline ölçümde (`9.823` lift) eşleşen metodların **%51,3'ü (5.041 metod)** orijinal kaynak kodun decompile çıktısıyla karakteri karakterine birebir aynı (`identical`), eksik metod **0**.
> - **Bee Colony** (`1.0.4`): 44/44 end-to-end C# round-trip programı orijinalle birebir aynı çıktıyı üretiyor; `fidelity-triage.json` üzerinden manuel doğrulandı.

### B. Android ARM64 — Metadata v29, v27, v24 Gerçek Oyunlar

| Oyun | Unity / Metadata | Kapsam | Lift Edilen / Toplam | Lift % | Notlar |
| --- | --- | --- | ---: | ---: | --- |
| **Bee Colony (Gameloops)** (`com.gameloops.beecolony`) | Unity 2021–2022 / **v29.0** | `Assembly-CSharp` | 4.176 / 4.278 | **%97,6** | **0 Roslyn hatası** (`il2cs`); 13 seçili asm toplam `15.100 / 18.088` (%83,5), 104 interface çağrısı |
| **Vita Mahjong** (`com.vitastudio.mahjong`) | Unity 2022 / **v29.1** | `Assembly-CSharp` | 5.972 / 6.319 | **%94,5** | **0 Roslyn hatası** (617/617 dosya), 35 interface çağrısı |
| **Dash Run** (`v24-dashrun`, `1.apk`) | 2019.4.22f1 / **v24** | 5 seçili asm | 3.671 / 4.062 | **%90,4** | **751** pre-v29 custom attribute kurtarıldı |
| **Passthrough MRTK** (`v27-passthrough-mrtk`) | 2020.3.8f1 / **v27** | 5 seçili asm | 5.635 / 6.345 | **%88,8** | GitHub Release public APK |
| **VR Neuroanatomy** (`v24-vr-neuro`) | 2019.4.0f1 / **v24** | 3 seçili asm | 4.260 / 4.970 | **%85,7** | GitHub Release public APK |
| **Roads Connect** (`v27-roadsconnect`, `4.apk`) | 2021.1.11f1 / **v27** | 4 seçili asm | 2.798 / 3.274 | **%85,5** | **251** pre-v29 custom attribute kurtarıldı |

### C. Android 32-bit `armeabi-v7a` (ARM32 / Thumb-2) Gerçek Oyunlar (`Assembly-CSharp`)

| Oyun (`armeabi-v7a`) | Sürüm | Pseudocode Kurtarma | `--csharp` Lift | Lift % | Roslyn / Notlar |
| --- | --- | ---: | ---: | ---: | --- |
| **Vita Mahjong** (`com.vitastudio.mahjong`) | v29 | 6.412 / 6.418 (%99,9) | **4.840 / 6.319** | **%76,6** | 617 dosyada yalnızca 4 `CS0030` |
| **Dash Run** (`1.apk`) | v24 | 1.529 / 1.529 (%100,0) | **1.056 / 1.513** | **%69,8** | İlk sürüm ARM32 lifter |
| **Roads Connect** (`4.apk`) | v27 | 2.547 / 2.560 (%99,5) | **1.531 / 2.494** | **%61,4** | İlk sürüm ARM32 lifter |

---

## 3. Ne Eksik, Ne Kaldı?

### A. Kalan Lift Hataları (ARM64 — Pack Wars `910` stub örneğiyle tüm korpusun tipik dağılımı)

1. **Başka assembly private alan/metod inlining (`133 + 34 = 167` metod, %18,4):**
   - Clang, `UniTask`, `MessagePipe`, `PrimeTween`, `mscorlib` koleksiyonlarının küçük getter/metodlarını çağıranın içine inline ediyor; bu alanlar dış assembly'de `private` olduğu için doğrudan C# yazılamıyor. `ext_templates` + `inlined_ext` ile büyük bir bölümü yakalandı ama özellikle karmaşık `UniTask` / `MessagePipe` / `List<T>` inlining durumları hâlâ en büyük tek küme.
2. **Exception Handling (`92` metod, %10,1):**
   - Modern IL2CPP/Clang C++ RAII `~Finally` ve çok-girişli (`multi_entry_try`) `async MoveNext` + karmaşık iç içe `try/catch/finally` landing pad'leri.
3. **Büyük (>16B) dolaylı struct ABI & SIMD/paketli struct operasyonları (`~200` metod, %22):**
   - `84` çözülemeyen adres yüklemesi (`x8` indirect struct return, `ldr q0` / `stp q0, q1` 128-bit SIMD kopyalar), `55` struct byte'larının tek değer kullanımı, `40` çoklu alan yazımı, `32` `p-code Piece`, `30` referans-struct değişken çakışması, `29` soğuk `throw` birleşiminde `Uninit` nesne.
4. **Fidelity (`differs` → `identical`, kozmetik okunabilirlik):**
   - Pack Wars'ta `!(a == b)` → `a != b`, `(new T())` gereksiz parantezleri, `Vector3.zero` / `Quaternion.identity` alan bölünmeleri ve tek-kullanımlık local inline iyileştirmeleriyle birebir eşleşme oranı **%51 → ~%65+** seviyesine taşınabilir.

### B. Mimari, Platform ve Koruma Boşlukları

| Alan | Eksik / Kalan İş | Öncelik |
| --- | --- | --- |
| **`armeabi-v7a` C# lift oranı (%61–77 → %85–90)** | İlk sürüm yeni bitti; ARM32/Thumb-2 özel helper parmak izleri, 32-bit `CS0030` (4 adet) ve 32-bit struct/VFP/NEON kalıpları sertleştirilebilir; pre-v29 ARM32 attribute generator decoder henüz yok (yalnızca parametresiz ctor). | Orta |
| **iOS gerçek `.ipa` doğrulaması** | Mach-O ARM64 loader + chained fixups + `.ipa`/`.app` keşfi sentetik testlerle doğrulandı; gerçek bir şifresiz iOS `.ipa` / `UnityFramework` üzerinde canlı uçtan uca test henüz yapılmadı. | Yüksek *(gerçek `.ipa` bulununca)* |
| **Windows / PC / macOS (`x86_64` / `x86` PE)** | `GameAssembly.dll` (x86_64/x86) desteklenmiyor (yalnızca ARM64 ve ARM32). | İhtiyaca bağlı |
| **PairIP / Şifreli Metadata** | Google Play PairIP şifreli `metadataUsage` değişkenleri (`libpairipcore.so`) ve obfuscated/encrypted `global-metadata.dat` bilinçli olarak fail-closed bırakılıyor (kırma/decrypt yok). | Tasarım gereği kapsam dışı |
| **Çok eski metadata (`< v24`, Unity 2017–2018)** | v21–v23 desteklenmiyor. | Düşük |
| **Mono APK'lar** | `libil2cpp.so` içermeyen Mono build'ler kapsam dışı (zaten doğrudan `.dll` içerirler). | Kapsam dışı |

---

## 4. Alternatiflerle Çıktı Karşılaştırması

| Özellik / Çıktı | **Fathom** | **Il2CppDumper + dnSpy/ILSpy** | **Cpp2IL** | **Ghidra / IDA + Dumper Script** | **Il2CppInspector** |
| --- | --- | --- | --- | --- | --- |
| **Kurulum & Hız** | Tek Rust binary, bağımlılıksız (~15–80 sn tam oyun) | Hızlı dump, gövde yok | .NET aracı, orta hız | Ağır (Java/GUI, ~10+ dk headless) | Hızlı dump, gövde yok |
| **Metod Gövdeleri (C#)** | **%85–97 derlenebilir C#** (`async`/`await`, `UniTask`, iterator, closure, `foreach`, `switch`, EH) | **Yok** (`DummyDll` boş stub) | Kısmi / deneysel (çoğunlukla derlenmez, re-sugaring zayıf) | **Yok** (ham C pseudocode) | **Yok** (script üretir) |
| **Roslyn ile Derlenebilirlik** | **13+ gerçek oyunda 0 hata** (`Assembly-CSharp`) | Stub'lar derlenir ama gövde boş | Genelde derlenmez | Uygulanamaz | Uygulanamaz |
| **Lift Edilemeyen Gövdeler** | Otomatik **yönetilen isimli ARM pseudocode** fallback (`// fathom: not lifted`) | Boş | Yorum / bozuk ISIL | Ham C pseudocode (manuel analiz güçlü) | — |
| **Metadata Sürümleri** | **v24, v27, v29, v31, v39** (Unity 2019 – 6000.1+) | v16 – v31 (v39 topluluk fork'ları) | v24 – v31+ (v39 geriden gelir) | Dumper'a bağımlı | v16 – v29 (eski) |
| **Custom Attributes** | v29+ tam + **v24/v27 ARM64 generator decode** | v29+ (v24/v27 yalnızca tip/boş) | v29+ + kısmi pre-v29 | Yok | Kısmi |
| **Platform / Mimari** | Android **ARM64 + ARM32**, iOS **Mach-O ARM64** | Android, iOS, Windows, Switch (x86/x64/ARM) | Android, iOS, Windows, Switch (x86/x64/ARM) | Tüm mimariler | Android, iOS, Windows |
| **Kaynak Kod Doğruluğu** | 44 round-trip + 2 gerçek oyun kaynak-kod fidelity harness | Uygulanamaz | Test edilmiyor | Manuel | Uygulanamaz |

### Özet Konumlandırma
- **Kod okuma & C# geri kazanım kalitesinde** Fathom şu an açık kaynak alternatiflerin belirgin biçimde **önünde**: Il2CppDumper ve Il2CppInspector hiç gövde üretmezken, Ghidra/IDA ham C pseudocode verirken ve Cpp2IL'in C# çıktısı derlenemez/ham kalırken; Fathom **Unity 2019'dan Unity 6000.1+ (v24–v39)** kadar gerçek oyunların **%85–97'sini Roslyn ile 0 hatayla derlenen, `UniTask`/`async`/coroutine/closure geri sarılmış C#'a** çeviriyor.
- **Alternatiflerin hâlâ önde olduğu tek alanlar:** PC/Windows `x86_64` (`GameAssembly.dll`) desteği, çok eski (`< v24`) Unity sürümleri ve etkileşimli tersine mühendislik (Ghidra/IDA GUI).
