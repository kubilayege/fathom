// Every word on screen. For another language, add a table with the same keys and render with --lang <key>.
export type Copy = typeof tr;
export const tr = {
  you: "Sen bunu görürsün.",
  phone: "Telefon bunu.",
  canYou: "Okuyabiliyor musun?",
  fathomReads: "Fathom okur.",
  /** What the three ARM64 instructions do (LDR, ADD, STR), and the value after each one. */
  steps: [["oku", "3"], ["1 ekle", "4"], ["yaz", "4"]] as [string, string][],
  what: "Neyi?",
  /** Names as the game's own metadata lists them; the last one is the answer. */
  names: ["hız", "puan", "zıpla", "Robot", "düşman", "süre", "kalkan", "altın", "can"],
  namesLine: "İsimler oyunun içinde.",
  sentence: "can += 1",
  meaning: "Canı bir artır.",
  oneCommand: "Tek komut.",
  command: "fathom decompile oyun.apk",
  count: "6.952 metot.",
  allRead: "Hepsi okunur.",
  time: "20 saniyeden kısa.",
  note: "Örnek bir Unity oyununda pseudocode çıktısı, Apple M5",
  android: "Android", ios: "iOS",
  csharp: "C#", csharpLine: "İstersen C#.", share: "10 metottan 8'i.", rest: "Gerisini uydurmaz.", restCode: "pseudocode", csNote: "Aynı oyunda 6.819 metodun 5.559'u C#, gerisi pseudocode",
  noSetup: ["Ghidra yok, Java yok."], single: "Tek dosya.",
  own: "Kendi oyununu oku.",
  brand: "Fathom",
  tagline: "Makine kodunu okunur yapar.",
  category: "Unity IL2CPP oyunları için decompiler",
};
export const languages: Record<string, Copy> = { tr };
