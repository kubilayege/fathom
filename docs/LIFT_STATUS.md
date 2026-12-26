# Fathom — IL2CPP Lift Durumu, Proje Matrisi, Kalan Eksikler ve Alternatif Karşılaştırması

> **Son güncelleme:** 2026-12-27 · **Workspace testleri:** `310/310` geçti

---

## 1. Genel Destek Özeti (Neredeyiz?)

| Boyut | Mevcut Durum | Doğrulama |
| --- | --- | --- |
| **Metadata sürümleri** | **v24 (24.0–24.5), v27 (27.0–27.2), v29 (29.0–29.1), v31, v39, v107** | Tamamı gerçek Android oyunlarda canlı doğrulandı; v107 (Unity 6000.5) tek oyunda: `Assembly-CSharp`'ta pseudocode 7.151 / 7.151, C# lift 6.573 / 7.151 (%91,9), Roslyn'de 6 hata |
| **Android ARM64 (`arm64-v8a`)** | Tam destek (`info`, `methods`, `types`, pseudocode, `--csharp` C# lifter) | **24 gerçek build** (korpusta 18 oyunun 17'si 0 Roslyn hatası) |
| **Android ARM32 (`armeabi-v7a`)** | Tam destek (`info`, `methods`, `types`, pseudocode, `--csharp` AAPCS32 softfp lifter) | **3 gerçek build** (%99,5–100 pseudocode, **%67,6–77,7** C# lift, Vita Mahjong'da **0 Roslyn hatası**) |
| **iOS ARM64 (`Mach-O` / `UnityFramework`)** | Tam loader + `.ipa`/`.app` keşfi (`LC_DYLD_CHAINED_FIXUPS`, `LC_DYLD_INFO_ONLY`, fat slicing, `LC_SYMTAB`, `__eh_frame`) | Gerçek bir `.xcarchive` ile doğrulandı (2026-12-25, metadata v31, 128.662 metot): `Assembly-CSharp`'ta pseudocode 7.027 / 7.027, C# lift 5.859 / 6.814 (%86,0). Pseudocode'da interface çağrıları henüz adlandırılmıyor |
| **ELF Relocations** | `DT_RELA`, `DT_REL` (ARM32), `DT_RELR` / `DT_ANDROID_RELR` / `SHT_RELR`, Android `APS2` (`DT_ANDROID_RELA`/`DT_ANDROID_REL`) | Birim + end-to-end `deep_il2cpp_metadata` testleri |
| **Custom Attributes** | v29+ tam blob (return-value dahil); **v24/v27** metadata + **ARM64 & ARM32/Thumb-2** `customAttributeGenerators` statik decode | Gerçek v24 (`3.754` ARM32 / `3.601` ARM64 parametreli attr) ve v27 (`3.498` ARM32 / `3.372` ARM64 parametreli attr) build'lerde doğrulandı |
| **Pseudocode Interface Dispatch** | v29 (29.0 & 29.1), v31, v39 (ve uyumlu v27) | `com.gameloops.beecolony` (104), `com.vitastudio.mahjong` (35), `cubeblast` (166), `beecolony` (412) |

---

## 2. Proje Bazlı Lift & Derleme Sonuçları

### A. Android ARM64 — Metadata v31 & v39 Korpusu (`Assembly-CSharp`, 18 oyun)

| Oyun | Metadata | Lift Edilen / Toplam | Lift % | Roslyn Derleme |
| --- | --- | ---: | ---: | --- |
| **Cat Block Jam** (`com.grandgames.catblockjam`) | v31 | 31.808 / 32.534 | **%97,8** | 0 hata *(Unity 2022.3 ile; Unity 6'da `FaceInfo.pointSize` artık `float`, 1 `CS0266`)* |
| **Royal Smash** (`com.cyphergames.royalsmash`) | v31 | 794 / 849 | **%93,5** | 0 hata |
| **Voxaboom** (`com.beecomgames.voxaboom`) | v31 | 1.806 / 1.880 | **%96,1** | 0 hata |
| **Gift Sort** (`com.nar.giftsort`) | v31 | 8.472 / 8.940 | **%94,8** | 0 hata |
| **Pack Wars** (`com.joygame.packwars`) | v31 | 10.213 / 10.760 | **%94,9** | 0 hata |
| **Tap Arrow** (`com.tripledot.taparrow`) | v31 | 223 / 237 | **%94,1** | 0 hata |
| **Mind Stack** (`com.unicostudio.mindstackcard`) | v31 | 2.663 / 2.825 | **%94,3** | 0 hata |
| **Bee Colony** (`com.joygame.beecolony`) | v31 | 4.732 / 5.022 | **%94,2** | 0 hata |
| **Whack Stack** (`com.peb.whackstack`) | v31 | 10.170 / 10.908 | **%93,2** | 1 `CS0619` *(Unity 6'da adı değişen `PhysicMaterial`)* |
| **Loop Defense** (`com.Garawell.LoopDefense`) | v31 | 7.257 / 7.872 | **%92,2** | 0 hata |
| **Color Grass** (`com.wind.colorgrass`) | v31 (PairIP) | 13.995 / 16.143 | **%86,7** | 0 hata |
| **Block Order** (`com.tripledot.blockorder`) | v39 | 54 / 54 | **%100,0** | 0 hata |
| **Ant Flow** (`com.vs.antflow`) | v39 | 12.508 / 12.992 | **%96,3** | 0 hata |
| **Ninja Sort** (`com.mbs.ninjasort`) | v39 | 374 / 395 | **%94,7** | 0 hata |
| **Cube Blast** (`com.rotatelab.cubeblast`) | v39 | 5.989 / 6.333 | **%94,6** | 0 hata |
| **Tidy Up** (`com.tidyup.game`) | v39 (PairIP) | 610 / 724 | **%84,3** | 0 hata |
| **Pile Pop** (`com.pile.pop`) | v39 (PairIP) | 3.087 / 4.638 | **%66,6** | 0 hata |
| **Can Knockdown 3** (`pl.idreams.CanKnockdown3`) | v39 (PairIP) | 1.770 / 2.836 | **%62,4** | 0 hata |
| **Toplam** | | 116.525 / 125.942 | **%92,5** | |

Korpus dışındaki 30 oyunda (her biri en çok 20.000 stüdyo metodu, `fathom decompile --csharp`, varsayılan seçim) hepsi tamamlandı: metotların %93,4'ü (235.671 / 252.313), kod baytlarının %71,2'si lift edildi. Uzun metotlar daha sık başarısız olduğu için bayt oranı daha düşük. Süre 17 sn – 3,8 dk (ortanca 88 sn), en yüksek bellek 8,0 GB.

PairIP'li oyunlarda oran, bilinçli olarak lift edilmeyen şifreli metotlar yüzünden düşüktür.

**Makine koduyla karşılaştırma (`tools/difftest`).** Lift edilen her metot, ARM64 koduyla aynı girdilerde çalıştırılıp çağrıları, belleği, sonucu ve istisnası karşılaştırıldı (metot başına 32 deneme, tek yöne giden dalları olan metotlarda 256'ya kadar). 115.221 metottan **109.850'si aynı, 3.378'i "ince", 20'si farklı**, 1.973'ü belirsiz (araç metodu çalıştıramadı ya da karşılaştıramadı). "İnce" sonuçta fark yok, ama girdiler metodun kodunun yarısından azına ulaştı; eskiden bunlar da "aynı" sayılıyordu. Dallı 35.783 metodun 27.651'inde (%77) her dal iki yöne de gitti. Aynı çıkanlarda denemelerin %98,2'si sonuna kadar karşılaştırılabildi. Bu koşuda oyunun kullandığı kütüphaneler (`UniTask`, `mscorlib`, `System.Core`, `UnityEngine.CoreModule`) de lift edildi.

Girdilere NaN, sonsuz, metodun kendi sabitleri ve her denemede yeni statik alanlar eklenince, önceki sürümde gözden kaçan yanlış kodlar bulundu ve düzeltildi: NaN'da ters çıkan karşılaştırmalar, yanlış alandan ya da yarım okunan değerler, kaybolan null ve sınır denetimleri.

**İstisna blokları (`--throw`).** `catch`/`finally` içeren her metotta çağrılar sırayla istisna fırlatıyor: 3.926 metottan **3.814'ü aynı, 2'si farklı**, 110'u belirsiz. Farklı ikisi lift hatası değil (tabloda). Bu test ilk çalıştığında yanlış yazılmış istisna blokları buldu; hepsi düzeltildi ya da lift edilmiyor (9 metot, sebepleri aşağıda). Testin gücü: blokların içine bilerek konan ve çalıştırılan 1.463 hatanın 1.307'sini (%89,3) yakalıyor, yani küçük bir hata yine de gözden kaçabilir. Genel (generic) metotlar bu testte yok. Ayrıca `roundtrip/` testlerinde (gerçek Unity derlemesi) 58 programın 53'ü aynı çıktıyı veriyor.

| Lift edilmeyen | Sebep |
| --- | --- |
| 3 metot | İstisna, kendisinden önceki denetimin hesaplamadığı bir değer istiyor |
| 3 metot | Denetim, içinde olmadığı bir `try` için istisna fırlatıyor |
| 1 metot | Değer bir istisna bloğunda hesaplanıyor |
| 1 metot | Iterator'ın `fault` bloğu ayrı bir fonksiyona taşınmış |
| 1 metot | Çağrılan metoda başka tipte bir argüman geçiyor (eskiden sessizce `null` yazılıyordu) |

Kalan 20 farkın 15'i açıklandı ve lift hatası görünmüyor. Son satırdaki 5'inin sebebi henüz bulunmadı; bunlar gerçek hata olabilir. Yirmisi de önceki sürümde vardı.

| Oyun (metot sayısı) | Durum |
| --- | --- |
| Loop Defense (3: iki joystick `HandleInput`, `GroupVertices`), Cat Block Jam (4: iki `StartAnimation`, `ToggleCollidersByThreshold`, `SelectObstacleMigrationKindToShow`), Pack Wars (1, `PlaceBox`), Ant Flow (2: `Invt..ctor`, `BasePopup.AnimateShow`) | Çağrılan metodun hiç okumadığı bir argüman farklı |
| Loop Defense (1, `ClipperBase.IsValidOwner`) | Araçtan kaynaklı: metodun kendi girişine dönen döngüyü çağrı sayıyor |
| Mind Stack (2: `SkeletonClipping.Clip`, `TimelineExtensions.Evaluate`) | İki hata birden olduğunda farklı istisna önce fırlıyor |
| Cat Block Jam (1, `PerformLogin…`) | Çağrılan metot her durumda istisna fırlatıyor |
| Ant Flow (1, `RankItem.ClaimPrize`) | Metot zaten istisnayla bitiyor; bir alan yazımı istisnadan önce mi sonra mı, o değişiyor |
| Loop Defense (1, `LeanSpawnBetween.Spawn`), Pack Wars (2: `FtueOverlayView.ClearContext`, `PlaceButtonBox`), Cube Blast (1, `MetaProgressionController.Start`), Color Grass (1, `RewardInfoBubble.PositionBubble`) | **Açıklanmadı.** İkisi yalnızca NaN ya da sonsuz değerde ayrılıyor |

**Iterator ve async.** Fathom'ın yazdığı C#, Roslyn'le yeniden derlenip lift edilmiş hâliyle adım adım karşılaştırıldı (`--state-machines`). Lift edilen 640 iterator'ın hepsi, async metotların yaklaşık %91'i `yield` / `await` olarak yazılıyor. Derlenen 17 oyunda (Whack Stack hariç) test edilen 1.399 iterator ve async metottan 1.377'si aynı davrandı. Farklı çıkan 2 metotta araç, birbirine benzeyen lambdaları karıştırıyor; kalan 20'si belirsiz.

**Hız.** Lift artık çekirdekler arasında paralel hazırlanıyor. Korpus koşusunda (Apple M5) Bee Colony 43 sn, Pack Wars 94 sn sürdü.

**İki sürümü karşılaştırma.** `fathom diff ESKI YENI`, iki build arasında değişen metotları C# farkı olarak gösterir (README'ye bakın).

> **Kaynak-kod eşleşme (Fidelity) ölçümleri (2026-12-08):**
> - **Pack Wars** (`pack-wars-io@5e603f07`): **`10.143 / 10.830` (%93,7)** lift (`+223` metot, `910 → 687` stub), **0 Roslyn hatası**, **0 C# writer unsupported**; eşleşen lift edilmiş metodların **%54,1'i (`5.486` metod, `+445` birebir eşleşme)** orijinal kaynak kodun decompile çıktısıyla karakteri karakterine birebir aynı (`identical`), eksik metod **0**.
> - **Bee Colony** (`1.0.4`): **`4.635 / 5.007` (%92,6)** lift (`+69` metot), **0 Roslyn hatası**; 44/44 end-to-end C# round-trip programı orijinalle birebir aynı çıktıyı üretiyor.

### B. Android ARM64 — Metadata v29, v27, v24 Gerçek Oyunlar

| Oyun | Unity / Metadata | Kapsam | Lift Edilen / Toplam | Lift % | Notlar |
| --- | --- | --- | ---: | ---: | --- |
| **Bee Colony (Gameloops)** (`com.gameloops.beecolony`) | Unity 2021–2022 / **v29.0** | `Assembly-CSharp` | 4.176 / 4.278 | **%97,6** | **0 Roslyn hatası** (`il2cs`); 13 seçili asm toplam `15.100 / 18.088` (%83,5), 104 interface çağrısı |
| **Vita Mahjong** (`com.vitastudio.mahjong`) | Unity 2022.3.21f1 (v1.8.1) / **v29.1** | `Assembly-CSharp` | 5.972 / 6.319 | **%94,5** | **0 Roslyn hatası** (617/617 dosya), 35 interface çağrısı |
| **Dash Run** (`v24-dashrun`, `1.apk`) | 2019.4.22f1 / **v24** | 5 seçili asm | 3.671 / 4.062 | **%90,4** | Tüm 43 asm'de **3.601** parametreli (`5.159` toplam) pre-v29 attribute |
| **Passthrough MRTK** (`v27-passthrough-mrtk`) | 2020.3.8f1 / **v27** | 5 seçili asm | 5.635 / 6.345 | **%88,8** | GitHub Release public APK |
| **VR Neuroanatomy** (`v24-vr-neuro`) | 2019.4.0f1 / **v24** | 3 seçili asm | 4.260 / 4.970 | **%85,7** | GitHub Release public APK |
| **Roads Connect** (`v27-roadsconnect`, `4.apk`) | 2021.1.11f1 / **v27** | 4 seçili asm | 2.798 / 3.274 | **%85,5** | Tüm 42 asm'de **3.372** parametreli (`4.557` toplam) pre-v29 attribute |

### C. Android 32-bit `armeabi-v7a` (ARM32 / Thumb-2) Gerçek Oyunlar (`Assembly-CSharp`)

| Oyun (`armeabi-v7a`) | Sürüm | Pseudocode Kurtarma | `--csharp` Lift | Lift % | Roslyn / Pre-v29 Attribute |
| --- | --- | ---: | ---: | ---: | --- |
| **Vita Mahjong** (`com.vitastudio.mahjong`, v1.8.1) | v29 | 6.412 / 6.418 (%99,9) | **4.909 / 6.319** | **%77,7** | **0 Roslyn hatası** (617/617 dosya; 4 `CS0030` → 0) |
| **Dash Run** (`1.apk`) | v24 | 1.529 / 1.529 (%100,0) | **1.153 / 1.513** | **%76,2** | `Assembly-CSharp`'ta `81`, tüm 43 asm'de **3.754** parametreli attr |
| **Roads Connect** (`4.apk`) | v27 | 2.547 / 2.560 (%99,5) | **1.686 / 2.494** | **%67,6** | `Assembly-CSharp`'ta `88`, tüm 42 asm'de **3.498** parametreli attr |

---

## 3. Ne Eksik, Ne Kaldı?

### A. Kalan Lift Hataları (ARM64 — Pack Wars `687` stub, `910 → 687` [-%24,5])

1. **Başka assembly private alan inlining (`99` metod, eskiden `133 + 34 = 167`):**
   - Private metot hataları `34 → 5`, private alan hataları `133 → 99` seviyesine indi; kalanlar çoğunlukla karmaşık `UniTask` / `MessagePipe` / `PrimeTween` iç durum makinesi alanları.
2. **Büyük (>16B) dolaylı struct ABI & SIMD/paketli struct operasyonları (`~190` metod, eskiden `~290`):**
   - `p-code Piece` (`32 → 0`), `Uninit` birleşimleri (`29 → 0`), 1-ref struct değişken çakışması (`30 → 1`) ve çözülemeyen adres yazımları (`37 → <7`) büyük ölçüde kapandı. Kalanlar: `56` çözülemeyen adres yüklemesi (`84 → 56`), `41` struct byte'larının tek değer kullanımı (`55 → 41`), `30` `Packed` birleşimi, `22` çoklu alan yazımı (`40 → 22`), `22` `p-code Ptradd`, `16` bilinmeyen struct layout.
3. **Exception Handling (korpusta `83` metod / 218 KB, eskiden `410` / 822 KB):**
   - Outlined `~Finally()`, `catch ... when` filtreleri, iç içe ve çok girişli `try` blokları artık yazılıyor. Kalanlar tanınmayan handler biçimleri için bilinçli fail-closed.

### B. Mimari, Platform ve Koruma Boşlukları

| Alan | Eksik / Kalan İş | Öncelik |
| --- | --- | --- |
| **`armeabi-v7a` `translate/` kalıpları (%67,6–77,7 → %85+)** | `arch_arm32` + pre-v29 ARM32/Thumb-2 attribute decode + 0 Roslyn hatası tamamlandı; kalan farklar `translate/` içinde 32-bit `where a struct result goes`, >64-bit aritmetik (`long`), VFP `fpscr` girişleri ve 32-bit sınıf hiyerarşi kontrollerinden kaynaklanıyor. | Orta |
| **iOS C# lift oranı (%86,0)** | Gerçek build ile doğrulandı; kalan kayıpların başlıca nedenleri tam paylaşımlı generic kod (delegate çağrıları ve `il2cpp_codegen_get_instance_field_data_pointer`, yaklaşık 300 metot) ile çağırana inline edilen P/Invoke sarmalayıcıları (`il2cpp_codegen_marshal_string`, yaklaşık 180 metot). | Yüksek |
| **Windows / PC / macOS (`x86_64` / `x86` PE)** | `GameAssembly.dll` (x86_64/x86) desteklenmiyor (yalnızca ARM64 ve ARM32). | İhtiyaca bağlı |
| **PairIP / Şifreli Metadata** | Google Play PairIP şifreli `metadataUsage` değişkenleri (`libpairipcore.so`) ve obfuscated/encrypted `global-metadata.dat` bilinçli olarak fail-closed bırakılıyor (kırma/decrypt yok). | Tasarım gereği kapsam dışı |
| **Çok eski metadata (`< v24`, Unity 2017–2018)** | v21–v23 desteklenmiyor. | Düşük |
| **Mono APK'lar** | `libil2cpp.so` içermeyen Mono build'ler kapsam dışı (zaten doğrudan `.dll` içerirler). | Kapsam dışı |

---

## 4. Alternatiflerle Çıktı Karşılaştırması

| Özellik / Çıktı | **Fathom** | **Il2CppDumper + dnSpy/ILSpy** | **Cpp2IL** | **Ghidra / IDA + Dumper Script** | **Il2CppInspector** |
| --- | --- | --- | --- | --- | --- |
| **Kurulum & Hız** | Tek Rust binary, bağımlılıksız (~15–80 sn tam oyun) | Hızlı dump, gövde yok | .NET aracı, orta hız | Ağır (Java/GUI, ~10+ dk headless) | Hızlı dump, gövde yok |
| **Metod Gövdeleri (C#)** | **%85–97,6 derlenebilir C#** (`async`/`await`, `UniTask`, iterator, closure, `foreach`, `switch`, EH) | **Yok** (`DummyDll` boş stub) | Kısmi / deneysel (çoğunlukla derlenmez, re-sugaring zayıf) | **Yok** (ham C pseudocode) | **Yok** (script üretir) |
| **Roslyn ile Derlenebilirlik** | **14+ gerçek oyunda 0 hata** (`Assembly-CSharp`, ARM64 + ARM32) | Stub'lar derlenir ama gövde boş | Genelde derlenmez | Uygulanamaz | Uygulanamaz |
| **Lift Edilemeyen Gövdeler** | Otomatik **yönetilen isimli ARM pseudocode** fallback (`// fathom: not lifted`) | Boş | Yorum / bozuk ISIL | Ham C pseudocode (manuel analiz güçlü) | — |
| **Metadata Sürümleri** | **v24, v27, v29, v31, v39** (Unity 2019 – 6000.1+) | v16 – v31 (v39 topluluk fork'ları) | v24 – v31+ (v39 geriden gelir) | Dumper'a bağımlı | v16 – v29 (eski) |
| **Custom Attributes** | v29+ tam + **v24/v27 ARM64 & ARM32/Thumb-2 generator decode** | v29+ (v24/v27 yalnızca tip/boş) | v29+ + kısmi pre-v29 | Yok | Kısmi |
| **Platform / Mimari** | Android **ARM64 + ARM32**, iOS **Mach-O ARM64** | Android, iOS, Windows, Switch (x86/x64/ARM) | Android, iOS, Windows, Switch (x86/x64/ARM) | Tüm mimariler | Android, iOS, Windows |
| **Kaynak Kod Doğruluğu** | 58 round-trip (53'ü geçiyor) + 2 gerçek oyun kaynak-kod fidelity harness | Uygulanamaz | Test edilmiyor | Manuel | Uygulanamaz |

### Özet Konumlandırma
- **Kod okuma & C# geri kazanım kalitesinde** Fathom şu an açık kaynak alternatiflerin belirgin biçimde **önünde**: Il2CppDumper ve Il2CppInspector hiç gövde üretmezken, Ghidra/IDA ham C pseudocode verirken ve Cpp2IL'in C# çıktısı derlenemez/ham kalırken; Fathom **Unity 2019'dan Unity 6000.1+ (v24–v39)** kadar gerçek oyunların **%85–97,6'sını Roslyn ile 0 hatayla derlenen, `UniTask`/`async`/coroutine/closure geri sarılmış C#'a** çeviriyor.
- **Alternatiflerin hâlâ önde olduğu tek alanlar:** PC/Windows `x86_64` (`GameAssembly.dll`) desteği, çok eski (`< v24`) Unity sürümleri ve etkileşimli tersine mühendislik (Ghidra/IDA GUI).
