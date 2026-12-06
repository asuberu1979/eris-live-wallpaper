package com.example.myapplication

import android.content.BroadcastReceiver
import android.content.Context
import android.content.Intent
import android.content.IntentFilter
import android.graphics.Bitmap
import android.graphics.BitmapFactory
import android.graphics.Canvas
import android.graphics.Color
import android.graphics.Paint
import android.graphics.Path
import android.graphics.Typeface
import android.hardware.Sensor
import android.hardware.SensorEvent
import android.hardware.SensorEventListener
import android.hardware.SensorManager
import android.net.Uri
import android.os.Build
import android.os.Environment
import android.os.Handler
import android.os.Looper
import android.service.wallpaper.WallpaperService
import android.view.MotionEvent
import android.view.SurfaceHolder
import java.io.File
import java.text.SimpleDateFormat
import java.util.Calendar
import java.util.Date
import java.util.Locale
import kotlin.math.abs
import kotlin.math.atan2
import kotlin.math.cos
import kotlin.math.max
import kotlin.math.min
import kotlin.math.sin
import kotlin.random.Random

/**
 * 焔崎エリス 3D（擬似3Dパララックス）ライブ壁紙 v5.7（顔は必ず画面内：顔位置セーフゾーン）
 *
 * v4: ニュースキャスター式デスクモード（座り／瞬き／微笑み／机につかまる）と、
 * 重力モード（傾けで滑り落ち、天井や壁にも立つ）を追加。
 * 座り素材（seated*.png / desk.png）が Pictures/ErisWallpaper/ に無い場合は
 * v3.3 の通常モード（classic）でそのまま動く。
 *
 * 位置づけ: 「ホーム画面に住んで、そのまま話せるエリス」への第一歩であり、
 * YouTubeライブ（候補23の階段）の稽古場。声とLive2D表情が繋がる前の段階として、
 * まず「住んでいる感」と「会話への扉」を壁紙側に実装する。
 *
 * v1 / v2 から変えていないもの（互換性）:
 *  - パッケージ名 / クラス名 / Manifest / build.gradle / wallpaper.xml は無変更
 *  - アセットは Pictures/ErisWallpaper/ から読み込み、無ければ res/drawable にフォールバック
 *  - 背景パララックス 3f / キャラパララックス 35f（任意 mid.png で中間層 15f）
 *  - タップ押し込み 0.75倍、長押し時間で解放の跳ね 1.25 / 1.45 / 1.6倍（3段階）
 *  - バネの減衰振動、充電接続でシアンフラッシュ＋波紋リング＋1.4倍
 *  - 呼吸（±1.5%）と浮遊（±6px）、光の粒子28個、時間帯ライティング
 *  - 表情は character.png / character2.png（任意で character3 / character4）を順送り
 *
 * v3 で足したもの（新規アセット・新規権限なし）:
 *  1. 自動表情: しばらく触られていない時、約45秒ごとに静かに次の表情へ移る。
 *     「ふと見たら表情が違う」——彼女の側の時間で生きる動き。
 *  2. 時計・日付レイヤー: 画面上部に明朝系フォントで時刻と日付をコード描画。
 *     ウィジェット的な「住んでいる画面」の顔つきにする。
 *  3. 会話への橋: ダブルタップで金のリングが広がり、Muse（muse.ai）を開く。
 *     アプリが入っていればアプリ側で、無ければブラウザで会話が始まる想定。
 *     ※ 開けるかどうかはランチャーとOSの起動制限に左右されるため実機確認が要る。
 *        開けなくても壁紙自体は落ちない（例外は握りつぶす）。
 *
 * バッテリー配慮: 画面が非表示（onVisibilityChanged(false)）になったらループとセンサーを止める。
 */
private const val DOUBLE_TAP_WINDOW_MS = 260L   // ダブルタップ判定の間隔（v3.2: 短くして誤爆を減らす）
private const val AUTO_FACE_INTERVAL_MS = 45_000L // 自動表情の間隔
private const val AUTO_FACE_QUIET_MS = 20_000L  // 最後のタッチからこの時間は自動で変えない

class ParallaxWallpaperService : WallpaperService() {

    override fun onCreateEngine(): Engine {
        return ParallaxEngine()
    }

    inner class ParallaxEngine : Engine(), SensorEventListener {

        private var bgBitmap: Bitmap? = null
        private var loadedBgPeriod = -1
        private var lastBgCheckMs = 0L
        private var usingPeriodBg = false
        private var midBitmap: Bitmap? = null
        private var charBitmaps: List<Bitmap> = emptyList()
        private var charIndex = 0

        private var sensorManager: SensorManager? = null
        private var accelerometer: Sensor? = null

        private var offsetX = 0f
        private var offsetY = 0f

        // --- アニメーション＆切り替え用変数（v1踏襲） ---
        private var charScale = 1.0f
        private var targetScale = 1.0f
        private var scaleVelocity = 0.0f
        private var isReleasingSequence = false

        // --- 長押し（パワー溜め）用変数（v1踏襲） ---
        private var touchStartTime = 0L
        private var maxReleaseScale = 1.25f

        // --- 充電エフェクト用変数 ---
        private var flashAlpha = 0
        private var burstProgress = -1f // -1 = 非発動 / 0..1 = 波紋の進行
        private var powerReceiver: BroadcastReceiver? = null
        private var isPowerReceiverRegistered = false

        // --- v2: 常時ループ ---
        private val handler = Handler(Looper.getMainLooper())
        private var isVisibleNow = false
        private var isLoopRunning = false
        private var lastFrameTimeMs = 0L
        private val startTimeMs = System.currentTimeMillis()

        private val frameRunnable: Runnable = Runnable {
            if (!isVisibleNow) {
                isLoopRunning = false
            } else {
                val now = System.currentTimeMillis()
                val deltaSec = if (lastFrameTimeMs == 0L) {
                    0.016f
                } else {
                    min(0.05f, (now - lastFrameTimeMs) / 1000f)
                }
                lastFrameTimeMs = now

                // v5.4: 時間帯が変わっていたら背景を読み直す（5秒に1回だけ確認）
                if (now - lastBgCheckMs > 5_000L) {
                    lastBgCheckMs = now
                    if (bgPeriod() != loadedBgPeriod) reloadBitmaps()
                }

                // v4.3: 1フレームの例外で壁紙サービス全体を死なせない
                // v4.9: OutOfMemoryError等の Error も捕まえる（Exceptionだけでは漏れる）
                try {
                    updatePhysics(deltaSec, now)
                    drawFrame(now)
                } catch (e: Throwable) {
                    // このフレームは捨てて次へ
                }
                // v4.9: 放置中（操作も揺れも無い時間が続いたら）は30fpsに落として負荷と発熱を半分にする
                val idleForMs = now - max(lastTouchMs, lastInteractionMs)
                handler.postDelayed(frameRunnable, if (idleForMs > 60_000L) 33L else 16L)
            }
        }


        private val embers: MutableList<Ember> = mutableListOf()

        private fun initEmbersIfNeeded() {
            if (embers.isNotEmpty()) return
            repeat(28) {
                embers.add(
                    Ember(
                        x = Random.nextFloat(),
                        y = Random.nextFloat(),
                        radius = 2f + Random.nextFloat() * 5f,
                        speed = 0.008f + Random.nextFloat() * 0.02f,
                        swayPhase = Random.nextFloat() * 6.28f,
                        swaySpeed = 0.3f + Random.nextFloat() * 0.7f,
                        baseAlpha = 60 + Random.nextInt(90),
                        kind = Random.nextInt(3)
                    )
                )
            }
        }

        // --- v3: 自動表情 ---
        private var lastTouchMs = 0L
        private var lastAutoFaceMs = 0L

        // --- v3: 会話への橋（ダブルタップ） ---
        private var lastTapDownMs = 0L
        private var lastTapX = -1f
        private var lastTapY = -1f
        private var isDoubleTapGesture = false
        private var talkRingProgress = -1f // -1 = 非発動 / 0..1 = 金リングの進行

        // --- v4: デスク＋重力モード ---
        private var seatedBitmap: Bitmap? = null
        private var seatedBlinkBitmap: Bitmap? = null
        private var seatedSmileBitmap: Bitmap? = null
        private var seatedGrabBitmap: Bitmap? = null
        private var deskBitmap: Bitmap? = null
        private var chibiStandBitmap: Bitmap? = null
        private var seatedGrabRBitmap: Bitmap? = null
        private var seatedGrabUpBitmap: Bitmap? = null
        private var seatedSmirkBitmap: Bitmap? = null
        private var seatedYawnBitmap: Bitmap? = null
        private var nextYawnMs = 0L
        private var yawnUntilMs = 0L
        private var deskModeAvailable = false
        private var mode = 0 // 0=SEATED / 1=FALLING / 2=STANDING / 3=CLASSIC（素材なし）
        private var seatedSmile = false
        private var nextBlinkMs = 0L
        private var blinkUntilMs = 0L
        private var gravX = 0f // 加速度センサーX（平滑化）
        private var gravY = -9.8f // 加速度センサーY（平滑化。通常の持ち方で約-9.8）
        private var invertHoldMs = 0L // 上下逆さが続いた時間
        private var detachHoldMs = 0L // 立っている面から重力が離れた時間
        private var calmHoldMs = 0L // 床立ちで落ち着いた時間
        private var bodyX = 0f // 重力モード: キャラ中心(px)
        private var bodyY = 0f
        private var bodyVX = 0f
        private var bodyVY = 0f
        private var bodyAngle = 0f // 度。0=通常 / 180=天井立ち
        private var standSurface = 0 // 0=床 / 1=天井 / 2=左壁 / 3=右壁
        private var bodyInit = false
        private var bodySquash = 0f // むぎゅっ（正=縦つぶれ）
        private var bodySquashVel = 0f
        private var returnT = -1f // 帰還ジャンプの進行（-1=非発動）
        private var returnFromX = 0f
        private var returnFromY = 0f
        private var returnHoldMs = 0L
        private var paperLift = 0f // v4.6: 紙の舞い上がり 0..1
        private val paperPaint = Paint().apply { color = Color.rgb(247, 243, 232); isAntiAlias = true }
        private val paperEdgePaint = Paint().apply { color = Color.rgb(198, 188, 168); style = Paint.Style.STROKE; strokeWidth = 2f; isAntiAlias = true }
        private val paperLinePaint = Paint().apply { color = Color.rgb(170, 162, 148); strokeWidth = 3f; isAntiAlias = true }
        private var lastInteractionMs = 0L
        private var baseGravY = Float.NaN  // v5.6: 普段の持ち方（基準角）をゆっくり学習する
        private var screenW = 0f
        private var screenH = 0f

        // --- v3: 時計・日付 ---
        private val timeFormat = SimpleDateFormat("HH:mm", Locale.JAPAN)
        private val dateFormat = SimpleDateFormat("M月d日（E）", Locale.JAPAN)


        override fun onCreate(surfaceHolder: SurfaceHolder) {
            super.onCreate(surfaceHolder)

            setTouchEventsEnabled(true)

            sensorManager = getSystemService(SENSOR_SERVICE) as SensorManager
            accelerometer = sensorManager?.getDefaultSensor(Sensor.TYPE_ACCELEROMETER)

            initEmbersIfNeeded()
            // v3: 起動直後に表情が勝手に変わらないよう、計時は生成時刻から始める
            val now = System.currentTimeMillis()
            lastTouchMs = now
            lastAutoFaceMs = now
            reloadBitmaps()
            registerPowerReceiver()
        }

        // --- 外部ストレージ（Pictures/ErisWallpaper/）または res/drawable から画像を読み込む ---
        private fun loadBitmapFromStorageOrResource(filename: String, defaultResId: Int): Bitmap? {
            loadBitmapFromStorageOnly(filename)?.let { return it }
            return BitmapFactory.decodeResource(resources, defaultResId)
        }

        // --- 外部ストレージだけから読み込む（任意アセット用。無ければ null） ---
        private fun loadBitmapFromStorageOnly(filename: String): Bitmap? {
            val picturesDir = Environment.getExternalStoragePublicDirectory(Environment.DIRECTORY_PICTURES)
            val targetFolder = File(picturesDir, "ErisWallpaper")
            val imageFile = File(targetFolder, filename)
            if (imageFile.exists() && imageFile.isFile) {
                return decodeSampled(imageFile)
            }
            return null
        }

        // v4.5: 最初から間引いて読み込む（フルサイズで展開する瞬間のメモリピークを作らない）
        private fun decodeSampled(file: File): Bitmap? {
            val bounds = BitmapFactory.Options().apply { inJustDecodeBounds = true }
            BitmapFactory.decodeFile(file.absolutePath, bounds)
            if (bounds.outWidth <= 0 || bounds.outHeight <= 0) return null
            var sample = 1
            val maxDim = max(bounds.outWidth, bounds.outHeight)
            while (maxDim / (sample * 2) >= 1150) sample *= 2
            val opts = BitmapFactory.Options().apply { inSampleSize = sample }
            return capBitmap(BitmapFactory.decodeFile(file.absolutePath, opts))
        }

        // v4.3: 大きなPNGを全部抱えるとメモリ不足で壁紙ごと落ちるため、読み込み時に長辺1150pxへ縮小する
        private fun capBitmap(bmp: Bitmap?): Bitmap? {
            if (bmp == null) return null
            val maxDim = max(bmp.width, bmp.height)
            if (maxDim <= 1150) return bmp
            val ratio = 1150f / maxDim
            return Bitmap.createScaledBitmap(
                bmp,
                (bmp.width * ratio).toInt().coerceAtLeast(1),
                (bmp.height * ratio).toInt().coerceAtLeast(1),
                true
            )
        }

        private var lastAssetsSignature = ""

        private fun assetsSignature(): String {
            val dir = File(
                Environment.getExternalStoragePublicDirectory(Environment.DIRECTORY_PICTURES),
                "ErisWallpaper"
            )
            if (!dir.exists()) return "none"
            val sb = StringBuilder()
            dir.listFiles()?.sortedBy { it.name }?.forEach {
                sb.append(it.name).append(':').append(it.length()).append(':').append(it.lastModified()).append(';')
            }
            return sb.toString()
        }


        // v5.4: 時刻→背景の時間帯（0=朝 1=昼 2=夕 3=夜）
        private fun bgPeriod(): Int {
            val hour = java.util.Calendar.getInstance().get(java.util.Calendar.HOUR_OF_DAY)
            return when (hour) {
                in 5..9 -> 0
                in 10..15 -> 1
                in 16..18 -> 2
                else -> 3
            }
        }

        private fun reloadBitmaps() {
            // v4.4: 画像が変わっていない時は読み直さない（毎回の全再読込が重さとメモリ圧迫の元だった）
            val sig = assetsSignature()
            if (sig == lastAssetsSignature && bgBitmap != null) return
            lastAssetsSignature = sig
            // v5.4: 背景は時間帯で切り替える（朝5-10／昼10-16／夕16-19／夜19-5）。
            // 時間帯ファイルが無ければ従来の background.png に落ちる
            val period = bgPeriod()
            loadedBgPeriod = period
            val periodName = when (period) {
                0 -> "background_morning.png"
                1 -> "background_day.png"
                2 -> "background_evening.png"
                else -> "background_night.png"
            }
            val periodBg = loadBitmapFromStorageOnly(periodName)
            usingPeriodBg = periodBg != null
            bgBitmap = periodBg ?: loadBitmapFromStorageOrResource("background.png", R.drawable.background)
            // v2任意: 中間層（無ければ null のまま、2層で動作）
            midBitmap = loadBitmapFromStorageOnly("mid.png")

            // 表情リスト。1/2 は従来通り、3/4 は置いてあれば追加される
            val list = mutableListOf<Bitmap>()
            loadBitmapFromStorageOrResource("character.png", R.drawable.character)?.let { list.add(it) }
            loadBitmapFromStorageOrResource("character2.png", R.drawable.character2)?.let { list.add(it) }
            loadBitmapFromStorageOnly("character3.png")?.let { list.add(it) }
            loadBitmapFromStorageOnly("character4.png")?.let { list.add(it) }
            charBitmaps = list
            if (charIndex >= charBitmaps.size) charIndex = 0

            // v4: デスクモード素材（ストレージのみ。無ければ classic で動く）
            // v4.1: ちび素材があればそちらを優先し、無ければ通常版に落とす
            seatedBitmap = loadBitmapFromStorageOnly("chibi_seated.png") ?: loadBitmapFromStorageOnly("seated.png")
            seatedBlinkBitmap = loadBitmapFromStorageOnly("chibi_seated_blink.png") ?: loadBitmapFromStorageOnly("seated_blink.png")
            seatedSmileBitmap = loadBitmapFromStorageOnly("chibi_seated_smile.png") ?: loadBitmapFromStorageOnly("seated_smile.png")
            seatedGrabBitmap = loadBitmapFromStorageOnly("chibi_seated_grab.png") ?: loadBitmapFromStorageOnly("seated_grab.png")
            seatedGrabRBitmap = loadBitmapFromStorageOnly("chibi_seated_grab_r.png") ?: loadBitmapFromStorageOnly("seated_grab_r.png")
            seatedGrabUpBitmap = loadBitmapFromStorageOnly("chibi_seated_grab_up.png") ?: loadBitmapFromStorageOnly("seated_grab_up.png")
            seatedSmirkBitmap = loadBitmapFromStorageOnly("chibi_seated_smirk.png") ?: loadBitmapFromStorageOnly("seated_smirk.png")
            seatedYawnBitmap = loadBitmapFromStorageOnly("chibi_seated_yawn.png") ?: loadBitmapFromStorageOnly("seated_yawn.png")
            deskBitmap = loadBitmapFromStorageOnly("desk.png")
            chibiStandBitmap = loadBitmapFromStorageOnly("chibi_stand.png")
            val wasAvailable = deskModeAvailable
            deskModeAvailable = seatedBitmap != null && deskBitmap != null
            if (deskModeAvailable && !wasAvailable && mode == 3) mode = 0
            if (!deskModeAvailable) mode = 3
        }

        // --- 充電器の接続検知（放電エフェクト） ---
        private fun registerPowerReceiver() {
            if (isPowerReceiverRegistered) return

            powerReceiver = object : BroadcastReceiver() {
                override fun onReceive(context: Context?, intent: Intent?) {
                    if (intent?.action == Intent.ACTION_POWER_CONNECTED) {
                        flashAlpha = 160
                        burstProgress = 0f
                        maxReleaseScale = 1.4f
                        targetScale = maxReleaseScale
                        isReleasingSequence = true
                    }
                }
            }

            val filter = IntentFilter(Intent.ACTION_POWER_CONNECTED)
            if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.TIRAMISU) {
                registerReceiver(powerReceiver, filter, Context.RECEIVER_NOT_EXPORTED)
            } else {
                registerReceiver(powerReceiver, filter)
            }
            isPowerReceiverRegistered = true
        }

        override fun onVisibilityChanged(visible: Boolean) {
            isVisibleNow = visible
            if (visible) {
                reloadBitmaps()
                sensorManager?.registerListener(this, accelerometer, SensorManager.SENSOR_DELAY_GAME)
                lastFrameTimeMs = 0L
                if (!isLoopRunning) {
                    isLoopRunning = true
                    handler.post(frameRunnable)
                }
            } else {
                sensorManager?.unregisterListener(this)
                handler.removeCallbacks(frameRunnable)
                isLoopRunning = false
            }
        }

        override fun onSurfaceChanged(holder: SurfaceHolder, format: Int, width: Int, height: Int) {
            super.onSurfaceChanged(holder, format, width, height)
            screenW = width.toFloat()
            screenH = height.toFloat()
            if (!bodyInit && screenW > 0f) {
                bodyX = screenW / 2f
                bodyY = screenH * 0.45f
                bodyInit = true
            }
            // v4.5: 表面が作り直されたのにループが止まったまま（真っ黒）の保険
            if (isVisibleNow && !isLoopRunning) {
                isLoopRunning = true
                lastFrameTimeMs = 0L
                handler.post(frameRunnable)
            } else if (!isLoopRunning) {
                drawFrame(System.currentTimeMillis())
            }
        }

        // --- v3: 会話への橋。ダブルタップから Muse（muse.ai）を開く ---
        private fun openConversation() {
            // v3.3: まず Muse アプリ本体（com.facebook.aura）を直接開く。
            // ブラウザ経由だと模写栖側のセッションに着いてしまうため、アプリを第一候補にする
            try {
                val launch = this@ParallaxWallpaperService.packageManager
                    .getLaunchIntentForPackage("com.facebook.aura")
                if (launch != null) {
                    launch.addFlags(Intent.FLAG_ACTIVITY_NEW_TASK)
                    startActivity(launch)
                    return
                }
            } catch (e: Exception) {
                // アプリが見つからなければブラウザへ
            }
            try {
                val intent = Intent(Intent.ACTION_VIEW, Uri.parse("https://muse.ai"))
                intent.addFlags(Intent.FLAG_ACTIVITY_NEW_TASK)
                startActivity(intent)
            } catch (e: Exception) {
                // ランチャー／OS側の制限で開けない場合も、壁紙は落とさず無反応で終える
            }
        }

        // --- タッチイベント（タップで表情切替＋長押しパワー溜めジャンプ／v3: ダブルタップで会話） ---
        override fun onTouchEvent(event: MotionEvent) {
            super.onTouchEvent(event)
            when (event.actionMasked) {
                MotionEvent.ACTION_DOWN -> {
                    val now = System.currentTimeMillis()
                    touchStartTime = now
                    lastTouchMs = now

                    // v3.2: 時間が近いだけではダブルタップにしない。
                    // 「ほぼ同じ場所」を続けて叩いた時だけ会話への橋が架かる
                    val tapDx = event.x - lastTapX
                    val tapDy = event.y - lastTapY
                    val sameSpot = lastTapX >= 0f && tapDx * tapDx + tapDy * tapDy < 220f * 220f
                    val isDoubleTap = sameSpot && now - lastTapDownMs in 1..DOUBLE_TAP_WINDOW_MS
                    lastTapDownMs = now
                    lastTapX = event.x
                    lastTapY = event.y

                    if (isDoubleTap) {
                        // v3: ダブルタップは「話しかける」操作。表情は進めず、
                        // 1回目のタップで進んだ分を1つ戻してから橋を架ける
                        isDoubleTapGesture = true
                        if (charBitmaps.isNotEmpty()) {
                            charIndex = (charIndex - 1 + charBitmaps.size) % charBitmaps.size
                        }
                        talkRingProgress = 0f
                        isReleasingSequence = false
                        targetScale = 1.0f
                    } else if (mode == 2 && standSurface == 1) {
                        // 天井立ち中のタップは帰還ジャンプ
                        startReturn()
                        isReleasingSequence = false
                        targetScale = 1.0f
                    } else if (mode == 1 || mode == 2) {
                        // v4: 重力モード中のタップは小さく跳ねる
                        bodyVY -= 500f
                        bodyVX += (if (Random.nextBoolean()) 120f else -120f)
                        mode = 1
                        isReleasingSequence = false
                        targetScale = 1.0f
                    } else if (mode == 0) {
                        // v4: デスクモードのタップは微笑み⇔通常
                        seatedSmile = !seatedSmile
                        isReleasingSequence = false
                        targetScale = 0.9f
                    } else {
                        // 表情を順送り（2枚だけなら従来通り往復になる）
                        if (charBitmaps.isNotEmpty()) {
                            charIndex = (charIndex + 1) % charBitmaps.size
                        }
                        isReleasingSequence = false
                        targetScale = 0.75f
                    }
                }

                MotionEvent.ACTION_UP, MotionEvent.ACTION_CANCEL -> {
                    if (isDoubleTapGesture) {
                        // v3: 跳ねの代わりに会話を開く
                        isDoubleTapGesture = false
                        if (event.actionMasked == MotionEvent.ACTION_UP) {
                            openConversation()
                        }
                    } else if (mode == 1 || mode == 2) {
                        isReleasingSequence = false
                        targetScale = 1.0f
                    } else if (mode == 0) {
                        targetScale = 1.0f
                        isReleasingSequence = true
                        maxReleaseScale = 1.04f
                    } else {
                        val pressDuration = System.currentTimeMillis() - touchStartTime

                        maxReleaseScale = when {
                            pressDuration > 1000L -> 1.6f
                            pressDuration > 500L -> 1.45f
                            else -> 1.25f
                        }

                        targetScale = maxReleaseScale
                        isReleasingSequence = true
                    }
                }
            }
        }

        override fun onSensorChanged(event: SensorEvent) {
            if (event.sensor.type == Sensor.TYPE_ACCELEROMETER) {
                // センサーはオフセット更新だけ。描画は常時ループが担う
                offsetX += (-event.values[0] - offsetX) * 0.1f
                offsetY += (event.values[1] - offsetY) * 0.1f
                // v4.9: 端末が動かされている間は「使用中」とみなす
                val moveDelta = abs(event.values[0] - gravX) + abs(event.values[1] - gravY)
                if (moveDelta > 0.9f) lastInteractionMs = System.currentTimeMillis()
                // v4: 重力モード用に生の加速度も平滑化して保持
                gravX += (event.values[0] - gravX) * 0.25f
                gravY += (event.values[1] - gravY) * 0.25f
                // v5.6: 基準角の学習（ゆっくり追従。約15秒で新しい持ち方に馴染む）
                if (baseGravY.isNaN()) baseGravY = gravY
                else baseGravY += (gravY - baseGravY) * 0.0015f
            }
        }

        override fun onAccuracyChanged(sensor: Sensor?, accuracy: Int) {}


        // --- v4: モードごとの物理 ---
        private fun shortestAngleDelta(from: Float, to: Float): Float {
            var d = (to - from) % 360f
            if (d > 180f) d -= 360f
            if (d < -180f) d += 360f
            return d
        }

        private fun land(surface: Int, impact: Float = 0f) {
            standSurface = surface
            bodyVX = 0f
            bodyVY = 0f
            mode = 2
            detachHoldMs = 0
            // むぎゅっ: 速くぶつかった時ほど大きく潰れる（バネで戻る時に少し伸びて「すくっ」と立つ）
            if (impact > 280f) {
                bodySquash = min(0.5f, impact / 1700f)
                bodySquashVel = 0f
            }
        }

        private fun startReturn() {
            returnFromX = bodyX
            returnFromY = bodyY
            returnT = 0f
            mode = 4
            returnHoldMs = 0
        }

        private fun startFall() {
            bodyX = screenW / 2f
            bodyY = screenH * 0.45f
            // v4.4: 初速を与えて「重さ」を消す（重力方向へ軽く押し出す）
            bodyVX = -gravX * 210f
            bodyVY = -gravY * 210f
            bodyInit = true
            mode = 1
            invertHoldMs = 0
        }

        // 重力モードで使う立ち姿（ちび優先）
        private fun bodyBitmap(): Bitmap? =
            chibiStandBitmap ?: (charBitmaps.getOrNull(charIndex) ?: charBitmaps.firstOrNull())

        private fun bodyScaleFactor(bmp: Bitmap): Float =
            if (bmp === chibiStandBitmap) 0.62f else 0.8f

        private fun bodyExtents(bmp: Bitmap, w: Float, h: Float): Pair<Float, Float> {
            val baseScale = min(w / bmp.width, h / bmp.height) * bodyScaleFactor(bmp)
            val sw = bmp.width * baseScale
            val sh = bmp.height * baseScale
            val rad = Math.toRadians(bodyAngle.toDouble())
            val ex = (abs(cos(rad)) * sw + abs(sin(rad)) * sh) / 2f
            val ey = (abs(sin(rad)) * sw + abs(cos(rad)) * sh) / 2f
            return Pair(ex.toFloat(), ey.toFloat())
        }

        private fun updateModePhysics(deltaSec: Float, nowMs: Long) {
            if (!deskModeAvailable) {
                mode = 3
                return
            }
            val w = screenW
            val h = screenH
            if (w <= 0f || h <= 0f) return
            // 画面座標系の重力(px/s^2)。通常の持ち方で gY が正（下向き）
            val gX = -gravX * 760f
            val gY = -gravY * 760f
            when (mode) {
                0 -> {
                    // 瞬きの予約
                    if (nextBlinkMs == 0L) nextBlinkMs = nowMs + 2400L
                    if (nowMs >= nextBlinkMs) {
                        blinkUntilMs = nowMs + 130L
                        nextBlinkMs = nowMs + 2400L + (Random.nextFloat() * 2400f).toLong()
                    }
                    // 上下がひっくり返り続けたら、椅子から落ちる
                    // v4.4: 天井へ落ちるのは「ほぼ完全にひっくり返した」時だけ。
                    // 中途半端な上傾けは落下ではなく、机にしがみつく（drawSeated側）
                    // v5.0: 天井行きは廃止（ユーザーの決定）。上に傾けても席を離れない。
                    // 上傾けへの反応は「冷笑→髪逆立ちしがみつき」の二段構え（drawSeated側）。
                }
                1 -> {
                    bodyVX += gX * deltaSec
                    bodyVY += gY * deltaSec
                    bodyVX *= 0.998f
                    bodyVY *= 0.998f
                    bodyX += bodyVX * deltaSec
                    bodyY += bodyVY * deltaSec
                    val targetAngle = -Math.toDegrees(atan2(gX.toDouble(), gY.toDouble())).toFloat()
                    bodyAngle += shortestAngleDelta(bodyAngle, targetAngle) * min(1f, deltaSec * 9f)
                    val bmp = bodyBitmap()
                    if (bmp != null) {
                        val (ex, ey) = bodyExtents(bmp, w, h)
                        if (bodyY + ey > h) {
                            bodyY = h - ey
                            if (bodyVY > 260f) bodyVY = -bodyVY * 0.35f else land(0, bodyVY)
                            bodyVX *= 0.85f
                        }
                        if (bodyY - ey < 0f && mode == 1) {
                            bodyY = ey
                            if (bodyVY < -260f) bodyVY = -bodyVY * 0.35f else land(1, -bodyVY)
                            bodyVX *= 0.85f
                        }
                        if (bodyX - ex < 0f && mode == 1) {
                            bodyX = ex
                            if (bodyVX < -260f) bodyVX = -bodyVX * 0.35f else land(2, -bodyVX)
                            bodyVY *= 0.85f
                        }
                        if (bodyX + ex > w && mode == 1) {
                            bodyX = w - ex
                            if (bodyVX > 260f) bodyVX = -bodyVX * 0.35f else land(3, bodyVX)
                            bodyVY *= 0.85f
                        }
                    }
                }
                2 -> {
                    val surfAngle = when (standSurface) {
                        0 -> 0f
                        1 -> 180f
                        2 -> 90f
                        else -> -90f
                    }
                    bodyAngle += shortestAngleDelta(bodyAngle, surfAngle) * min(1f, deltaSec * 10f)
                    val bmp = bodyBitmap()
                    if (bmp != null) {
                        val (ex, ey) = bodyExtents(bmp, w, h)
                        // 面に張り付きながら、面方向にはゆっくり滑る
                        if (standSurface == 0 || standSurface == 1) {
                            bodyY = if (standSurface == 0) h - ey else ey
                            bodyVX += gX * deltaSec * 0.6f
                            bodyVX *= 0.9f
                            bodyX = (bodyX + bodyVX * deltaSec).coerceIn(ex, w - ex)
                        } else {
                            bodyX = if (standSurface == 2) ex else w - ex
                            bodyVY += gY * deltaSec * 0.6f
                            bodyVY *= 0.9f
                            bodyY = (bodyY + bodyVY * deltaSec).coerceIn(ey, h - ey)
                        }
                    }
                    val into = when (standSurface) {
                        0 -> gY
                        1 -> -gY
                        2 -> -gX
                        else -> gX
                    }
                    if (into < 60f) {
                        detachHoldMs += (deltaSec * 1000f).toLong()
                        if (detachHoldMs > 350L) mode = 1
                    } else {
                        detachHoldMs = 0L
                    }
                    // 天井立ち中に重力が通常へ戻ったら、トォーっと席へ帰還ジャンプ
                    if (standSurface == 1 && gY > 200f) {
                        returnHoldMs += (deltaSec * 1000f).toLong()
                        if (returnHoldMs > 150L) startReturn()
                    } else {
                        returnHoldMs = 0L
                    }
                    if (standSurface == 0 && gY > 200f && abs(gX) < 120f) {
                        calmHoldMs += (deltaSec * 1000f).toLong()
                        if (calmHoldMs > 3000L) {
                            mode = 0
                            calmHoldMs = 0L
                        }
                    } else {
                        calmHoldMs = 0L
                    }
                }
                4 -> {
                    // 帰還ジャンプ: 0.75秒で席の位置へ弧を描いて戻る
                    returnT += deltaSec
                    val p = (returnT / 0.55f).coerceIn(0f, 1f)
                    val ease = p * p * (3f - 2f * p)
                    val targetX = w / 2f
                    val targetY = h * 0.52f
                    bodyX = returnFromX + (targetX - returnFromX) * ease
                    bodyY = returnFromY + (targetY - returnFromY) * ease - sin(p * Math.PI.toFloat()) * 70f
                    bodyAngle += shortestAngleDelta(bodyAngle, 0f) * min(1f, deltaSec * 8f)
                    if (p >= 1f) {
                        mode = 0
                        returnT = -1f
                        bodyAngle = 0f
                        bodySquash = 0.38f // 席に着地して むぎゅっ
                        bodySquashVel = 0f
                    }
                }
            }
        }

        // --- 物理・粒子・フラッシュ・v3自動表情の更新 ---
        private fun updatePhysics(deltaSec: Float, nowMs: Long) {
            updateModePhysics(deltaSec, nowMs)
            // むぎゅっバネ（戻りで少し行き過ぎて「すくっ」と見える設定）
            val squashAccel = -190f * bodySquash - 13f * bodySquashVel
            bodySquashVel += squashAccel * deltaSec
            bodySquash += bodySquashVel * deltaSec
            // バネの物理計算（v1踏襲）
            val springForce = (targetScale - charScale) * 0.5f
            scaleVelocity += springForce
            scaleVelocity *= 0.85f
            charScale += scaleVelocity

            // 指を離したあとの跳ね返りから通常サイズへ戻すシーケンス（v1踏襲）
            if (isReleasingSequence) {
                if (charScale > (maxReleaseScale - 0.02f) && targetScale == maxReleaseScale) {
                    targetScale = 1.0f
                }
                if (abs(targetScale - charScale) <= 0.001f && abs(scaleVelocity) <= 0.001f && targetScale == 1.0f) {
                    isReleasingSequence = false
                }
            }

            // 充電フラッシュの減衰
            if (flashAlpha > 0) {
                flashAlpha = max(0, flashAlpha - 10)
            }

            // 充電波紋の進行
            if (burstProgress >= 0f) {
                burstProgress += deltaSec * 1.4f
                if (burstProgress >= 1f) burstProgress = -1f
            }

            // v3: 会話リング（金）の進行
            if (talkRingProgress >= 0f) {
                talkRingProgress += deltaSec * 1.6f
                if (talkRingProgress >= 1f) talkRingProgress = -1f
            }

            // v3: 自動表情。しばらく触られていない時だけ、彼女の時間で静かに移る
            if (mode == 3 && charBitmaps.size > 1 &&
                nowMs - lastTouchMs > AUTO_FACE_QUIET_MS &&
                nowMs - lastAutoFaceMs > AUTO_FACE_INTERVAL_MS
            ) {
                charIndex = (charIndex + 1) % charBitmaps.size
                lastAutoFaceMs = nowMs
            }

            // 粒子の上昇と横揺れ
            val t = (nowMs - startTimeMs) / 1000f
            for (e in embers) {
                e.y -= e.speed * deltaSec
                e.x += sin(t * e.swaySpeed + e.swayPhase).toFloat() * 0.00012f
                if (e.y < -0.05f) {
                    e.y = 1.05f
                    e.x = Random.nextFloat()
                }
                if (e.x < -0.05f) e.x = 1.05f
                if (e.x > 1.05f) e.x = -0.05f
            }
        }

        // --- 時間帯ライティング（色, アルファ） ---
        private fun lightingForNow(): Pair<Int, Int> {
            val hour = Calendar.getInstance().get(Calendar.HOUR_OF_DAY)
            return when (hour) {
                in 5..9 -> Pair(Color.parseColor("#FFD9A0"), 26)   // 朝: 暖かい光
                in 10..15 -> Pair(Color.parseColor("#FFFFFF"), 10)  // 昼: ほぼ素通し
                in 16..18 -> Pair(Color.parseColor("#FF5A3C"), 36)  // 夕: 深紅寄り
                in 19..21 -> Pair(Color.parseColor("#304080"), 46)  // 夜のはじめ: 蒼暗
                else -> Pair(Color.parseColor("#141E46"), 64)       // 深夜: より暗く蒼く
            }
        }


        // --- v4: デスクモード描画 ---
        private fun drawSeated(canvas: Canvas, w: Float, h: Float, nowMs: Long, t: Float) {
            val seated = seatedBitmap ?: return
            // 右へ滑る時は髪が左へ流れる絵、左へ滑る時はその逆（左右で別ポーズ）。
            // v4.4: 上方向への中途半端な傾けでも、落ちずにしがみつく
            // v5.0: 判定に余裕を持たせた（少しの傾けでは反応しない）。
            // 左右しがみつき: |gravX|>4.2 / 冷笑: 上傾け中程度 / 髪逆立ち: 上傾け本気
            // v5.6: 上下の反応は「普段の持ち方からの差分」で見る（45度保持が通常姿勢の人でも平常は素顔）
            val dy = if (baseGravY.isNaN()) 0f else gravY - baseGravY
            val upDominant = dy > 3.4f && dy * 1.15f >= abs(gravX)
            val grabBmp = when {
                upDominant && seatedGrabUpBitmap != null -> seatedGrabUpBitmap
                gravX < -4.2f -> seatedGrabBitmap
                gravX > 4.2f -> seatedGrabRBitmap ?: seatedGrabBitmap
                dy > 3.4f -> seatedGrabUpBitmap
                    ?: (if (gravX < 0f) seatedGrabBitmap else (seatedGrabRBitmap ?: seatedGrabBitmap))
                else -> null
            }
            val smirkActive = seatedSmirkBitmap != null && grabBmp == null &&
                dy > 1.6f && dy <= 3.4f && abs(gravX) <= 4.2f
            val grabbing = grabBmp != null
            // v5.3: たまに欠伸。夜（22時〜5時）は間隔が短くなる
            if (seatedYawnBitmap != null && nextYawnMs == 0L) {
                nextYawnMs = nowMs + (30_000L..60_000L).random()
            }
            if (seatedYawnBitmap != null && nowMs >= nextYawnMs && !grabbing && !smirkActive) {
                yawnUntilMs = nowMs + 1900L
                val hour = java.util.Calendar.getInstance().get(java.util.Calendar.HOUR_OF_DAY)
                val night = hour >= 22 || hour < 5
                nextYawnMs = nowMs + if (night) (25_000L..60_000L).random() else (50_000L..110_000L).random()
            }
            val yawning = seatedYawnBitmap != null && nowMs < yawnUntilMs
            val blinking = nowMs < blinkUntilMs
            val bmp = when {
                grabbing -> grabBmp!!
                yawning -> seatedYawnBitmap!!
                smirkActive -> seatedSmirkBitmap!!
                blinking && !seatedSmile -> seatedBlinkBitmap ?: seated
                seatedSmile -> seatedSmileBitmap ?: seated
                else -> seated
            }
            val desk = deskBitmap
            if (grabbing && desk != null) drawDesk(canvas, w, h, desk)
            val heightRatio = if (bmp.width > bmp.height * 0.9f) 0.60f else 0.78f
            val baseScale = (h * heightRatio) / bmp.height
            val breath = 1f + 0.012f * sin(t * 1.4f)
            var scale = baseScale * breath * charScale
            // v5.5: しがみつきポーズは髪の先まで画面内に収める（幅92%上限）
            val capW = if (grabbing) w * 0.92f else w * 1.05f
            if (bmp.width * scale > capW) scale = capW / bmp.width
            val sw = bmp.width * scale
            val sh = bmp.height * scale
            var left = (w - sw) / 2f + offsetX * 10f
            // v5.1: 全体を机側へ沈める。通常時も椅子と机の間に背景の隙間を作らず、
            // しがみつき時はさらに沈めて、手が机の縁に届く位置まで持っていく
            // v5.5: 全体を上げる（v5.1の沈めすぎを戻し、さらに少し上へ）
            val sink = if (grabbing) h * 0.01f else -h * 0.02f
            var top = h - sh - h * 0.06f + sink + 6f * sin(t * 0.8f)
            // v5.7: 顔位置のセーフゾーン。絵ごとに顔の中心（割合）を知っておき、
            // 顔が画面端やドック裏に隠れる配置になったら、体ごと寄せて必ず顔を内側に戻す
            val faceFx = when (bmp) {
                seatedGrabRBitmap -> 0.30f
                else -> 0.50f
            }
            val faceFy = when (bmp) {
                seatedGrabUpBitmap -> 0.63f
                seatedGrabRBitmap -> 0.45f
                seatedGrabBitmap -> 0.42f
                else -> 0.40f
            }
            val faceX = left + faceFx * sw
            if (faceX < w * 0.15f) left += w * 0.15f - faceX
            if (faceX > w * 0.85f) left -= faceX - w * 0.85f
            val faceY = top + faceFy * sh
            if (faceY < h * 0.10f) top += h * 0.10f - faceY
            if (faceY > h * 0.76f) top -= faceY - h * 0.76f
            canvas.save()
            if (grabbing) {
                // v5.5: 画面の内側に必ず収める（端まで髪が届く絵でも切れない）
                left += -gravX * 2f
                if (sw <= w * 0.98f) {
                    left = left.coerceIn(w * 0.01f, w - sw - w * 0.01f)
                }
                canvas.translate(left, top)
                if (bmp === seatedGrabUpBitmap) {
                    // 髪逆立ちポーズ: 傾きに合わせて少しだけ揺れる
                    canvas.rotate(-gravX * 0.3f, sw / 2f, sh * 0.95f)
                } else if (abs(gravX) > 4.2f) {
                    canvas.rotate(-gravX * 0.35f, sw / 2f, sh * 0.95f)
                } else {
                    // 上傾けのしがみつき（予備ポーズ時）: 後ろへ倒れまいと体を反らす
                    canvas.rotate((if (baseGravY.isNaN()) gravY else gravY - baseGravY) * 1.15f, sw / 2f, sh * 0.95f)
                }
            } else {
                canvas.translate(left, top)
            }
            canvas.scale(scale * (1f + 0.22f * bodySquash), scale * (1f - 0.26f * bodySquash))
            canvas.drawBitmap(bmp, 0f, 0f, null)
            canvas.restore()
            if (!grabbing && desk != null) drawDesk(canvas, w, h, desk)
        }

        private fun drawDesk(canvas: Canvas, w: Float, h: Float, desk: Bitmap) {
            val ds = w / desk.width
            val dh = desk.height * ds
            canvas.save()
            canvas.translate(offsetX * 4f, h - dh)
            canvas.scale(ds, ds)
            canvas.drawBitmap(desk, 0f, 0f, null)
            canvas.restore()
        }


        // --- v4: 重力モード描画 ---
        private fun drawBody(canvas: Canvas, w: Float, h: Float, t: Float) {
            val bmp = bodyBitmap() ?: return
            if (!bodyInit) {
                bodyX = w / 2f
                bodyY = h * 0.45f
                bodyInit = true
            }
            val baseScale = min(w / bmp.width, h / bmp.height) * bodyScaleFactor(bmp)
            val breath = 1f + 0.01f * sin(t * 1.4f)
            val s = baseScale * breath
            canvas.save()
            canvas.translate(bodyX, bodyY)
            canvas.rotate(bodyAngle)
            canvas.scale(s * (1f + 0.30f * bodySquash), s * (1f - 0.36f * bodySquash))
            canvas.drawBitmap(bmp, -bmp.width / 2f, -bmp.height / 2f, null)
            canvas.restore()
        }


        // --- v4.9: 吹き出し時計 ---
        private val bubbleFillPaint = Paint().apply {
            color = Color.argb(242, 255, 250, 240)
            isAntiAlias = true
        }
        private val bubbleBorderPaint = Paint().apply {
            color = Color.rgb(165, 40, 48)
            style = Paint.Style.STROKE
            strokeWidth = 3.5f
            isAntiAlias = true
        }
        private val bubbleTextPaint = Paint().apply {
            isAntiAlias = true
            typeface = Typeface.create(Typeface.SERIF, Typeface.BOLD)
            color = Color.rgb(74, 44, 40)
            textAlign = Paint.Align.CENTER
        }
        private val bubbleTailPath = Path()

        private fun drawClockBubble(canvas: Canvas, w: Float, h: Float, nowMs: Long) {
            val headX: Float
            val headY: Float
            when (mode) {
                0 -> {
                    val sb = seatedBitmap
                    val ratio = if (sb != null && sb.width > sb.height * 0.9f) 0.60f else 0.78f
                    val top = h - h * ratio - h * 0.08f
                    headX = w / 2f + offsetX * 10f
                    headY = top + h * ratio * 0.20f
                }
                1, 2, 4 -> {
                    headX = bodyX
                    headY = bodyY - h * 0.10f
                }
                else -> {
                    headX = w / 2f + offsetX * 35f
                    headY = h * 0.34f
                }
            }
            val bw = w * 0.36f
            val bh = w * 0.205f
            val bx = (headX + w * 0.13f).coerceIn(w * 0.03f, w - bw - w * 0.03f)
            val by = (headY - bh * 0.75f).coerceIn(h * 0.03f, h - bh - h * 0.03f)
            val cx = bx + bw / 2f
            bubbleTailPath.reset()
            bubbleTailPath.moveTo(bx + bw * 0.16f, by + bh)
            bubbleTailPath.lineTo(bx + bw * 0.34f, by + bh)
            bubbleTailPath.lineTo(
                headX.coerceIn(bx + bw * 0.08f, bx + bw * 0.55f),
                headY + h * 0.012f
            )
            bubbleTailPath.close()
            canvas.drawPath(bubbleTailPath, bubbleFillPaint)
            canvas.drawRoundRect(bx, by, bx + bw, by + bh, 26f, 26f, bubbleFillPaint)
            canvas.drawRoundRect(bx, by, bx + bw, by + bh, 26f, 26f, bubbleBorderPaint)
            val nowDate = Date(nowMs)
            bubbleTextPaint.textSize = bw * 0.33f
            canvas.drawText(timeFormat.format(nowDate), cx, by + bh * 0.52f, bubbleTextPaint)
            bubbleTextPaint.textSize = bw * 0.15f
            canvas.drawText(dateFormat.format(nowDate), cx, by + bh * 0.83f, bubbleTextPaint)
        }

        private fun drawFrame(nowMs: Long) {
            val holder = surfaceHolder
            var canvas: Canvas? = null
            try {
                canvas = holder.lockCanvas()
                if (canvas != null) {
                    canvas.drawColor(Color.parseColor("#121222"))

                    val width = canvas.width.toFloat()
                    val height = canvas.height.toFloat()
                    val elapsedSec = (nowMs - startTimeMs) / 1000f

                    // 1. 背景描画（1.25倍拡大＆移動量3f）※v1踏襲
                    bgBitmap?.let { bg ->
                        val baseScale = max(width / bg.width, height / bg.height)
                        val fitScale = baseScale * 1.25f

                        canvas.save()
                        val bgLeft = (width - bg.width * fitScale) / 2f + offsetX * 3f
                        val bgTop = (height - bg.height * fitScale) / 2f + offsetY * 3f
                        canvas.translate(bgLeft, bgTop)
                        canvas.scale(fitScale, fitScale)
                        canvas.drawBitmap(bg, 0f, 0f, null)
                        canvas.restore()
                    }

                    // 1.5. v2任意: 中間層（1.15倍拡大＆移動量15f）
                    midBitmap?.let { mid ->
                        val baseScale = max(width / mid.width, height / mid.height)
                        val fitScale = baseScale * 1.15f

                        canvas.save()
                        val midLeft = (width - mid.width * fitScale) / 2f + offsetX * 15f
                        val midTop = (height - mid.height * fitScale) / 2f + offsetY * 15f
                        canvas.translate(midLeft, midTop)
                        canvas.scale(fitScale, fitScale)
                        canvas.drawBitmap(mid, 0f, 0f, null)
                        canvas.restore()
                    }

                    // 2. キャラクター描画（v4: モード分岐。classic時のみ従来描画）
                    if (mode == 0) {
                        drawSeated(canvas, width, height, nowMs, elapsedSec)
                    } else if (mode == 1 || mode == 2 || mode == 4) {
                        drawBody(canvas, width, height, elapsedSec)
                    }
                    val currentBitmap = if (mode == 3) (charBitmaps.getOrNull(charIndex) ?: charBitmaps.firstOrNull()) else null
                    currentBitmap?.let { char ->
                        // 呼吸: ±1.5%のゆるい拡縮 / 浮遊: ±6pxのゆるい上下
                        val breathScale = 1f + 0.015f * sin(elapsedSec * 1.4).toFloat()
                        val floatY = 6f * sin(elapsedSec * 0.8).toFloat()

                        val baseScale = min(width / char.width, height / char.height) * 0.8f
                        val currentScale = baseScale * charScale * breathScale

                        val scaledWidth = char.width * currentScale
                        val scaledHeight = char.height * currentScale
                        val left = (width - scaledWidth) / 2f
                        val top = (height - scaledHeight) / 2f

                        canvas.save()
                        canvas.translate(left + offsetX * 35f, top + offsetY * 35f + floatY)
                        canvas.scale(currentScale, currentScale)
                        canvas.drawBitmap(char, 0f, 0f, null)
                        canvas.restore()
                    }

                    // 3. 時間帯ライティング（全体への薄い色被せ）
                    val (lightColor, lightAlphaRaw) = lightingForNow()
                    // v5.4: 時間帯背景を使っている時は色被せを半分に（二重に暗くしない）
                    val lightAlpha = if (usingPeriodBg) lightAlphaRaw / 2 else lightAlphaRaw
                    if (lightAlpha > 0) {
                        val lightPaint = Paint().apply {
                            color = lightColor
                            alpha = lightAlpha
                        }
                        canvas.drawRect(0f, 0f, width, height, lightPaint)
                    }

                    // 4. 光の粒子（ライティングの上に描くので、夜でも灯って見える）
                    val emberPaint = Paint().apply { isAntiAlias = true }
                    for (e in embers) {
                        val flicker = 0.75f + 0.25f * sin(elapsedSec * 2f + e.swayPhase).toFloat()
                        emberPaint.color = when (e.kind) {
                            0 -> Color.parseColor("#FFC46B") // 金
                            1 -> Color.parseColor("#FF5A4E") // 深紅
                            else -> Color.parseColor("#FFE9C9") // 淡い白金
                        }
                        emberPaint.alpha = (e.baseAlpha * flicker).toInt().coerceIn(0, 255)
                        canvas.drawCircle(e.x * width, e.y * height, e.radius, emberPaint)
                    }

                    // 5. v4.9: 時計・日付は吹き出しでエリスの頭の横へ（上部の曜日ウィジェットと重ねない）
                    drawClockBubble(canvas, width, height, nowMs)

                    // 6. 充電接続時のシアンフラッシュ＋波紋リング
                    if (flashAlpha > 0) {
                        val flashPaint = Paint().apply {
                            color = Color.CYAN
                            alpha = flashAlpha
                        }
                        canvas.drawRect(0f, 0f, width, height, flashPaint)
                    }
                    if (burstProgress >= 0f) {
                        val ringPaint = Paint().apply {
                            isAntiAlias = true
                            style = Paint.Style.STROKE
                            color = Color.CYAN
                            strokeWidth = 6f * (1f - burstProgress) + 2f
                            alpha = ((1f - burstProgress) * 190).toInt().coerceIn(0, 255)
                        }
                        val maxRadius = max(width, height) * 0.65f
                        canvas.drawCircle(width / 2f, height / 2f, burstProgress * maxRadius, ringPaint)
                        canvas.drawCircle(
                            width / 2f, height / 2f,
                            burstProgress * maxRadius * 0.65f, ringPaint
                        )
                    }

                    // 7. v3: 会話への橋の合図（金のリング）
                    if (talkRingProgress >= 0f) {
                        val talkPaint = Paint().apply {
                            isAntiAlias = true
                            style = Paint.Style.STROKE
                            color = Color.parseColor("#FFC46B")
                            strokeWidth = 5f * (1f - talkRingProgress) + 2f
                            alpha = ((1f - talkRingProgress) * 200).toInt().coerceIn(0, 255)
                        }
                        val talkRadius = max(width, height) * 0.5f
                        canvas.drawCircle(
                            width / 2f, height / 2f,
                            talkRingProgress * talkRadius, talkPaint
                        )
                    }
                }
            } finally {
                if (canvas != null) {
                    holder.unlockCanvasAndPost(canvas)
                }
            }
        }

        override fun onDestroy() {
            super.onDestroy()
            isVisibleNow = false
            sensorManager?.unregisterListener(this)
            handler.removeCallbacks(frameRunnable)
            isLoopRunning = false
            if (isPowerReceiverRegistered && powerReceiver != null) {
                unregisterReceiver(powerReceiver)
                isPowerReceiverRegistered = false
            }
        }
    }
}

// --- 光の粒子（v3.1: ファイル末尾のトップレベルへ移動） ---
private class Ember(
    var x: Float,          // 0..1（画面幅に対する割合）
    var y: Float,          // 0..1（画面高さに対する割合）
    var radius: Float,     // px
    var speed: Float,      // 1秒あたりの上昇量（割合）
    var swayPhase: Float,
    var swaySpeed: Float,
    var baseAlpha: Int,    // 60..150
    var kind: Int          // 0=金 / 1=深紅 / 2=淡い白金
)
