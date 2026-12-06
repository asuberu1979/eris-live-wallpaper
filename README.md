# eris-live-wallpaper

AIキャラのライブ壁紙（Android / Kotlin）のコード全文です。
note記事「彼女は持ち主に馴染む。AIキャラのライブ壁紙、自作の記録」の付録として、無料で公開しています。

## 中身

- `ParallaxWallpaperService.kt` — 壁紙サービスの本体（単一ファイル）
- `AndroidManifest.xml` — マニフェストの例

## 使い方の要点

- Android Studio のプロジェクトに上記ファイルを組み込みます（パッケージ名は自分のプロジェクトに合わせてください）。
- キャラクターや背景の画像は、端末の `Pictures/ErisWallpaper/` フォルダから読み込みます。無ければ内蔵リソースにフォールバックします。
- 素材画像のファイル名：`background_morning.png` / `background_day.png` / `background_evening.png` / `background_night.png` / `desk.png` / `chibi_seated.png` / `chibi_seated_blink.png` / `chibi_seated_smile.png` / `chibi_seated_smirk.png` / `chibi_seated_yawn.png` / `chibi_seated_grab.png` / `chibi_seated_grab_r.png` / `chibi_seated_grab_up.png` / `chibi_stand.png`
- 素材は 1600×1600 に統一するのが重要です（サイズが不揃いだと見切れの原因になります）。

組み立て手順と素材の型は、note記事の有料部「自作キット」にまとめています。
キャラクター画像は各自で用意してください。個人の趣味利用を想定し、動作保証はありません。
