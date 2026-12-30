package ru.radiokp.voennoerevue;

import android.app.Notification;
import android.app.NotificationChannel;
import android.app.NotificationManager;
import android.app.PendingIntent;
import android.app.Service;
import android.content.Context;
import android.content.Intent;
import android.media.AudioManager;
import android.media.AudioDeviceCallback;
import android.media.AudioDeviceInfo;
import android.content.pm.ServiceInfo;
import android.os.Binder;
import android.os.Build;
import android.os.Handler;
import android.os.HandlerThread;
import android.os.IBinder;
import android.os.Looper;
import android.os.SystemClock;
import android.net.Uri;

import androidx.annotation.Nullable;
import androidx.core.app.NotificationCompat;
import androidx.media3.common.AudioAttributes;
import androidx.media3.common.C;
import androidx.media3.common.MediaItem;
import androidx.media3.common.MimeTypes;
import androidx.media3.common.PlaybackException;
import androidx.media3.common.Player;
import androidx.media3.common.Timeline;
import androidx.media3.exoplayer.ExoPlayer;
import androidx.media3.exoplayer.DefaultRenderersFactory;
import androidx.media3.exoplayer.audio.DefaultAudioSink;
import androidx.media3.exoplayer.audio.DefaultAudioTrackBufferSizeProvider;
import androidx.media3.exoplayer.DecoderCounters;
import androidx.media3.exoplayer.audio.AudioSink;
import androidx.media3.exoplayer.analytics.AnalyticsListener;
import androidx.media3.exoplayer.source.LoadEventInfo;
import androidx.media3.exoplayer.source.MediaLoadData;
import androidx.media3.exoplayer.hls.HlsMediaSource;
import androidx.media3.exoplayer.dash.DashMediaSource;
import androidx.media3.exoplayer.source.ProgressiveMediaSource;
import androidx.media3.exoplayer.trackselection.DefaultTrackSelector;
import androidx.media3.datasource.DefaultHttpDataSource;
import androidx.media3.datasource.HttpDataSource;

import java.io.ByteArrayOutputStream;
import java.io.File;
import java.io.FileInputStream;
import java.io.FileOutputStream;
import java.io.InputStream;
import java.net.HttpURLConnection;
import java.net.URI;
import java.net.URL;
import java.nio.charset.StandardCharsets;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.LinkedHashSet;
import java.util.Locale;
import java.text.SimpleDateFormat;
import java.util.Date;
import java.util.TimeZone;
import java.util.Map;

public final class AudioPlaybackService extends Service {
    public static final String ACTION_PLAY = "ru.radiokp.voennoerevue.PLAY";
    public static final String ACTION_TOGGLE = "ru.radiokp.voennoerevue.TOGGLE";
    public static final String ACTION_STOP = "ru.radiokp.voennoerevue.STOP";
    public static final String ACTION_SET_QUALITY = "ru.radiokp.voennoerevue.SET_QUALITY";
    public static final String EXTRA_URL = "stream_url";
    public static final String EXTRA_URL_CANDIDATES = "stream_url_candidates";
    public static final String EXTRA_DASH_URL_CANDIDATES = "dash_url_candidates";
    public static final String EXTRA_REFERER = "referer";
    public static final String EXTRA_SOURCE_NAME = "source_name";
    public static final String EXTRA_MAX_AUDIO_BITRATE = "max_audio_bitrate_kbps";
    public static final String EXTRA_IS_MP3 = "is_mp3";
    public static final String EXTRA_COOKIE = "stream_cookie";
    public static final String EXTRA_PROGRESSIVE_AUDIO = "progressive_audio";
    public static final String EXTRA_AUDIO_MIME_TYPE = "audio_mime_type";

    private static final String CHANNEL_ID = "radio_kp_live_audio_v3";
    private static final int NOTIFICATION_ID = 6107;
    private static final String USER_AGENT = "Mozilla/5.0 (Linux; Android 13) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/124.0.0.0 Mobile Safari/537.36";

    public interface PlaybackStateListener {
        void onPlaybackStateChanged(boolean playing, String message);
        void onLiveProgramDateTime(long timestampMs);
        void onHlsDiagnostics(String diagnostic);
        void onPlaybackDiagnostic(String stage, String details);
    }

    public final class LocalBinder extends Binder {
        public AudioPlaybackService getService() { return AudioPlaybackService.this; }
    }

    public String getPlaybackDiagnosticSnapshot() {
        synchronized (playbackDiagnosticLog) { return playbackDiagnosticLog.toString(); }
    }

    private final IBinder binder = new LocalBinder();
    private final Handler handler = new Handler(Looper.getMainLooper());
    private HandlerThread diagnosticThread;
    private Handler diagnosticIoHandler;
    private static final String DIAGNOSTIC_FILE = "radio-kp-playback-diagnostics.log";
    private static final int MAX_DIAGNOSTIC_CHARS = 180000;
    private final StringBuilder playbackDiagnosticLog = new StringBuilder(16384);
    private long lastWatchdogPositionMs = -1L;
    private long lastPositionAdvanceElapsedMs = 0L;
    private long lastHealthSampleElapsedMs = 0L;
    private boolean positionStallReported = false;
    private boolean audioPositionAdvancingLogged = false;
    private long lastAudioSegmentElapsedMs = 0L;
    private long lastManifestElapsedMs = 0L;
    private long lastAudioMediaStartMs = C.TIME_UNSET;
    private long lastAudioMediaEndMs = C.TIME_UNSET;
    private boolean segmentGapLogged = false;
    private static final long PLAYBACK_WATCHDOG_INTERVAL_MS = 1000L;
    private static final int PCM_BUFFER_MIN_DURATION_US = 500_000;
    private static final int PCM_BUFFER_MAX_DURATION_US = 1_500_000;
    private static final long LIVE_POSITION_STALL_MS = 8000L;
    // A recent decoder underrun plus a frozen live position is stronger evidence
    // of a dead audio clock than a position stall alone. Recover sooner in that case.
    private static final long LIVE_POSITION_STALL_AFTER_UNDERRUN_MS = 3000L;
    private static final long RECENT_AUDIO_UNDERRUN_MAX_AGE_MS = 20000L;
    private static final long LIVE_RECOVERY_SEEK_TIMEOUT_MS = 10000L;
    private static final long LIVE_RECOVERY_REPREPARE_TIMEOUT_MS = 15000L;
    private static final long LIVE_RECOVERY_COOLDOWN_MS = 60000L;
    private static final long RECENT_AUDIO_SEGMENT_MAX_AGE_MS = 12000L;
    private static final long RECENT_MANIFEST_MAX_AGE_MS = 12000L;
    // 0 = no recovery in progress; 1 = live-edge seek; 2 = full re-prepare of the same MediaSource.
    private int liveStallRecoveryStage = 0;
    private long liveStallRecoveryStartedElapsedMs = 0L;
    private long lastLiveStallRecoveryElapsedMs = 0L;
    private boolean liveStallRecoveryDisabled = false;
    private boolean dashPlayback = false;
    private long lastComparablePositionMs = C.TIME_UNSET;
    private long lastWindowStartMs = C.TIME_UNSET;
    private AudioManager audioManager;
    private AudioDeviceCallback audioDeviceCallback;
    private int lastAudioSessionId = -1;
    private int audioPositionAdvancingCount = 0;
    private boolean audioRendererEnabled = false;
    private String lastAudioDecoderName = "unknown";
    private long lastAudioDecoderInitDurationMs = -1L;
    private long lastAudioDecoderInitializedElapsedMs = -1L;
    private String lastAudioInputFormat = "unknown";
    private String lastAudioTrackConfig = "not initialized";
    private String lastDecoderCountersSnapshot = "decoderCounters=not yet reported";
    private DecoderCounters activeAudioDecoderCounters;
    private long lastAudioUnderrunElapsedMs = 0L;
    private long lastAudioUnderrunBufferSizeMs = -1L;
    private long lastAudioUnderrunElapsedSinceLastFeedMs = -1L;
    private long lastAudioUnderrunEventPositionMs = C.TIME_UNSET;
    private int audioUnderrunCount = 0;
    private boolean audioUnderrunFastRecoveryTriggered = false;
    // These IDs describe callback order, not Android's private AudioTrack object identity.
    private int audioTrackLifecycleSequence = 0;
    private int activeAudioTrackInstance = 0;
    private int lastReleasedAudioTrackInstance = 0;
    private boolean audioTrackReportedActive = false;
    private long lastAudioTrackInitializedElapsedMs = -1L;
    private long lastAudioTrackReleasedElapsedMs = -1L;
    private long lastAudioPositionAdvancingElapsedMs = -1L;
    private boolean audioPositionAdvancingAfterTrackRelease = false;
    private long diagnosticEventSequence = 0L;
    private long diagnosticSessionStartedElapsedMs = 0L;
    private static final long MAX_DIAGNOSTIC_FILE_BYTES = 1024L * 1024L;

    private ExoPlayer player;
    private DefaultTrackSelector trackSelector;
    private String currentUrl = "";
    private ArrayList<String> currentCandidateUrls = new ArrayList<>();
    private ArrayList<String> currentDashCandidateUrls = new ArrayList<>();
    private String currentReferer = "https://vkvideo.ru/";
    private String currentCookie = "";
    private String currentSourceName = "Радио КП";
    private boolean currentIsMp3 = false;
    private boolean currentIsProgressiveAudio = false;
    private String currentAudioMimeType = "audio/mp4";
    private int maxAudioBitrateKbps = 64;
    private int estimatedAudioBitrateKbps = -1;
    private static final int MAX_RADIO_RECONNECT_ATTEMPTS = 2;
    private int radioReconnectAttempts = 0;
    private int streamGeneration = 0;
    private String fallbackHlsUrl = "";
    private boolean usingOptimizedHls = false;
    private String audioModeStatus = "";
    private PlaybackStateListener listener;

    private static final class AudioPlaylistResolution {
        final String url;
        final String fallbackUrl;
        final String status;
        AudioPlaylistResolution(String url, String status) {
            this(url, null, status);
        }
        AudioPlaylistResolution(String url, String fallbackUrl, String status) {
            this.url = url;
            this.fallbackUrl = fallbackUrl;
            this.status = status;
        }
    }

    private final Runnable connectionTimeout = () -> {
        if (player != null && !currentUrl.isEmpty() && player.getPlaybackState() == Player.STATE_BUFFERING) {
            logDiagnostic("CONNECTION_TIMEOUT", "BUFFERING дольше 35 секунд · " + playbackSnapshot());
            handlePlaybackFailure("источник слишком долго не отвечает");
        }
    };

    private final Runnable playbackWatchdog = new Runnable() {
        @Override public void run() {
            inspectPlaybackHealth();
            if (!currentUrl.isEmpty()) handler.postDelayed(this, PLAYBACK_WATCHDOG_INTERVAL_MS);
        }
    };

    private static final class BufferedAudioRenderersFactory extends DefaultRenderersFactory {
        BufferedAudioRenderersFactory(Context context) { super(context); }
        @Override protected AudioSink buildAudioSink(Context context, boolean enableFloatOutput,
                boolean enableAudioTrackPlaybackParams) {
            DefaultAudioTrackBufferSizeProvider bufferProvider =
                    new DefaultAudioTrackBufferSizeProvider.Builder()
                            .setMinPcmBufferDurationUs(PCM_BUFFER_MIN_DURATION_US)
                            .setMaxPcmBufferDurationUs(PCM_BUFFER_MAX_DURATION_US)
                            .build();
            return new DefaultAudioSink.Builder(context)
                    .setEnableFloatOutput(enableFloatOutput)
                    .setEnableAudioTrackPlaybackParams(enableAudioTrackPlaybackParams)
                    .setAudioTrackBufferSizeProvider(bufferProvider)
                    .build();
        }
    }


    @Override public void onCreate() {
        super.onCreate();
        diagnosticThread = new HandlerThread("RadioKp-Diagnostics");
        diagnosticThread.start();
        diagnosticIoHandler = new Handler(diagnosticThread.getLooper());
        loadPlaybackDiagnosticFile();
        RadioKpApplication.record(this, "PLAYBACK_SERVICE_CREATE", deviceDiagnosticSnapshot());
        logDiagnostic("SERVICE", "diagnostic logger ready · Media3 player service created · " + deviceDiagnosticSnapshot());
        createNotificationChannel();
        trackSelector = new DefaultTrackSelector(this);
        applyTrackSelectionParameters();
        player = new ExoPlayer.Builder(this, new BufferedAudioRenderersFactory(this))
                .setTrackSelector(trackSelector)
                .setWakeMode(C.WAKE_MODE_NETWORK)
                .build();
        player.setAudioAttributes(new AudioAttributes.Builder()
                .setUsage(C.USAGE_MEDIA)
                .setContentType(C.AUDIO_CONTENT_TYPE_SPEECH)
                .build(), true);
        player.setHandleAudioBecomingNoisy(true);
        registerAudioDeviceDiagnostics();
        player.addListener(new Player.Listener() {
            @Override public void onTimelineChanged(Timeline timeline, int reason) {
                logDiagnostic("TIMELINE", "reason=" + reason + " · " + timelineSnapshot());
            }

            @Override public void onIsPlayingChanged(boolean isPlaying) {
                logDiagnostic("PLAYER_PLAYING", "isPlaying=" + isPlaying + " · " + playbackSnapshot());
                updateNotification();
                notifyListener(isPlaying, playbackStatusMessage(isPlaying));
            }

            @Override public void onPlaybackStateChanged(int state) {
                logDiagnostic("PLAYER_STATE_TRANSITION", "state=" + playbackStateName(state)
                        + " · " + playbackSnapshot() + " · " + audioPipelineSnapshot());
                if (state == Player.STATE_BUFFERING) {
                    logDiagnostic("PLAYER_STATE", "state=BUFFERING · " + playbackSnapshot());
                    // Re-arm the timeout on every later stall, not only on initial prepare().
                    handler.removeCallbacks(connectionTimeout);
                    handler.postDelayed(connectionTimeout, 35000L);
                    lastWatchdogPositionMs = -1L;
                    lastComparablePositionMs = C.TIME_UNSET;
                    lastWindowStartMs = C.TIME_UNSET;
                    lastPositionAdvanceElapsedMs = SystemClock.elapsedRealtime();
                    positionStallReported = false;
                    notifyListener(false, "Подключение к " + currentSourceName + "…");
                } else if (state == Player.STATE_READY) {
                    handler.removeCallbacks(connectionTimeout);
                    lastWatchdogPositionMs = -1L;
                    lastPositionAdvanceElapsedMs = SystemClock.elapsedRealtime();
                    positionStallReported = false;
                    logDiagnostic("PLAYER_STATE", "state=READY · " + playbackSnapshot());
                    // Reset retry budget after every successful reconnect, so a long live programme can recover again later.
                    if (currentIsMp3) radioReconnectAttempts = 0;
                    notifyListener(player.isPlaying(), playbackStatusMessage(player.isPlaying()));
                } else if (state == Player.STATE_ENDED) {
                    logDiagnostic("PLAYER_STATE", "state=ENDED · " + playbackSnapshot()
                            + " · " + timelineSnapshot() + " · source=" + currentSourceName
                            + " · urlHost=" + safeHost(currentUrl));
                    handlePlaybackFailure("поток завершился");
                } else if (state == Player.STATE_IDLE) {
                    logDiagnostic("PLAYER_STATE", "state=IDLE · " + playbackSnapshot());
                }
                updateNotification();
            }

            @Override public void onPlayerError(PlaybackException error) {
                String detail = describePlaybackError(error);
                logDiagnostic("PLAYER_ERROR", detail + " · " + playbackSnapshot());
                handlePlaybackFailure(detail);
            }
        });

        player.addAnalyticsListener(new AnalyticsListener() {
            @Override public void onLoadStarted(EventTime eventTime, LoadEventInfo info, MediaLoadData data) {
                logLoadEvent("LOAD_START", info, data, null);
            }

            @Override public void onLoadCompleted(EventTime eventTime, LoadEventInfo info, MediaLoadData data) {
                long now = SystemClock.elapsedRealtime();
                if (data != null && data.dataType == C.DATA_TYPE_MANIFEST) lastManifestElapsedMs = now;
                if (data != null && data.dataType == C.DATA_TYPE_MEDIA && data.trackType == C.TRACK_TYPE_AUDIO) {
                    lastAudioSegmentElapsedMs = now;
                    lastAudioMediaStartMs = data.mediaStartTimeMs;
                    lastAudioMediaEndMs = data.mediaEndTimeMs;
                    segmentGapLogged = false;

                    long segmentDurationMs = data.mediaStartTimeMs != C.TIME_UNSET
                            && data.mediaEndTimeMs != C.TIME_UNSET
                            ? data.mediaEndTimeMs - data.mediaStartTimeMs : 0L;
                    long segmentBytes = info == null ? 0L : info.bytesLoaded;
                    if (segmentDurationMs > 0L && segmentBytes > 0L) {
                        int sampleKbps = (int) Math.round((segmentBytes * 8d) / segmentDurationMs);
                        if (sampleKbps > 0 && sampleKbps <= 2048) {
                            estimatedAudioBitrateKbps = estimatedAudioBitrateKbps < 0
                                    ? sampleKbps : (estimatedAudioBitrateKbps * 2 + sampleKbps) / 3;
                            if (isYouTubeSource()) {
                                boolean playing = player != null && player.isPlaying();
                                notifyListener(playing, playbackStatusMessage(playing));
                            }
                        }
                    }
                }
                logLoadEvent("LOAD_OK", info, data, null);
            }

            @Override public void onLoadCanceled(EventTime eventTime, LoadEventInfo info, MediaLoadData data) {
                logLoadEvent("LOAD_CANCEL", info, data, null);
            }

            @Override public void onLoadError(EventTime eventTime, LoadEventInfo info, MediaLoadData data,
                                              java.io.IOException error, boolean wasCanceled) {
                logLoadEvent(wasCanceled ? "LOAD_CANCEL_ERROR" : "LOAD_ERROR", info, data, error);
            }

            @Override public void onAudioEnabled(EventTime eventTime, DecoderCounters decoderCounters) {
                audioRendererEnabled = true;
                activeAudioDecoderCounters = decoderCounters;
                lastDecoderCountersSnapshot = decoderCountersSnapshot(decoderCounters);
                logDiagnostic("AUDIO_RENDERER_ENABLED",
                        lastDecoderCountersSnapshot + " · " + audioPipelineSnapshot());
            }

            @Override public void onAudioDisabled(EventTime eventTime, DecoderCounters decoderCounters) {
                audioRendererEnabled = false;
                lastDecoderCountersSnapshot = decoderCountersSnapshot(decoderCounters);
                activeAudioDecoderCounters = null;
                logDiagnostic("AUDIO_RENDERER_DISABLED",
                        lastDecoderCountersSnapshot + " · " + audioPipelineSnapshot());
            }

            @Override public void onAudioDecoderInitialized(EventTime eventTime, String decoderName,
                    long initializedTimestampMs, long initializationDurationMs) {
                lastAudioDecoderName = decoderName == null ? "unknown" : decoderName;
                lastAudioDecoderInitDurationMs = initializationDurationMs;
                lastAudioDecoderInitializedElapsedMs = SystemClock.elapsedRealtime();
                logDiagnostic("AUDIO_DECODER_INITIALIZED",
                        "name=" + lastAudioDecoderName + " · initializedTimestampMs=" + initializedTimestampMs
                                + " · initDurationMs=" + initializationDurationMs
                                + " · " + audioPipelineSnapshot());
            }

            @Override public void onAudioDecoderReleased(EventTime eventTime, String decoderName) {
                logDiagnostic("AUDIO_DECODER_RELEASED",
                        "name=" + String.valueOf(decoderName) + " · counters=" + lastDecoderCountersSnapshot
                                + " · " + audioPipelineSnapshot());
                if (decoderName != null && decoderName.equals(lastAudioDecoderName))
                    lastAudioDecoderName = decoderName + "(released)";
            }

            @Override public void onAudioTrackInitialized(EventTime eventTime,
                    AudioSink.AudioTrackConfig audioTrackConfig) {
                boolean previousTrackStillMarkedActive = audioTrackReportedActive;
                int trackInstance = ++audioTrackLifecycleSequence;
                activeAudioTrackInstance = trackInstance;
                audioTrackReportedActive = true;
                lastAudioTrackInitializedElapsedMs = SystemClock.elapsedRealtime();
                lastAudioTrackConfig = audioTrackConfigSnapshot(audioTrackConfig);
                audioPositionAdvancingAfterTrackRelease = false;
                logDiagnostic("AUDIO_TRACK_INITIALIZED",
                        "trackInstance=" + trackInstance
                                + " · previousTrackStillMarkedActive=" + previousTrackStillMarkedActive
                                + " · " + analyticsEventTimeSnapshot(eventTime)
                                + " · " + lastAudioTrackConfig + " · " + audioPipelineSnapshot());
            }

            @Override public void onAudioTrackReleased(EventTime eventTime,
                    AudioSink.AudioTrackConfig audioTrackConfig) {
                String releasedConfig = audioTrackConfigSnapshot(audioTrackConfig);
                boolean hadActiveTrack = audioTrackReportedActive;
                int releasedInstance = activeAudioTrackInstance;
                if (hadActiveTrack) lastReleasedAudioTrackInstance = releasedInstance;
                audioTrackReportedActive = false;
                activeAudioTrackInstance = 0;
                lastAudioTrackReleasedElapsedMs = SystemClock.elapsedRealtime();
                lastAudioTrackConfig = "released: " + releasedConfig;
                logDiagnostic("AUDIO_TRACK_RELEASED",
                        "trackInstance=" + (hadActiveTrack ? releasedInstance : "unknown")
                                + " · hadActiveTrack=" + hadActiveTrack
                                + " · " + analyticsEventTimeSnapshot(eventTime)
                                + " · " + releasedConfig + " · " + audioPipelineSnapshot());
            }

            @Override public void onAudioSessionIdChanged(EventTime eventTime, int audioSessionId) {
                lastAudioSessionId = audioSessionId;
                logDiagnostic("AUDIO_SESSION_ID",
                        "sessionId=" + audioSessionId + " · " + audioPipelineSnapshot());
            }

            @Override public void onAudioUnderrun(EventTime eventTime, int bufferSize, long bufferSizeMs,
                                                  long elapsedSinceLastFeedMs) {
                lastAudioUnderrunElapsedMs = SystemClock.elapsedRealtime();
                lastAudioUnderrunBufferSizeMs = bufferSizeMs;
                lastAudioUnderrunElapsedSinceLastFeedMs = elapsedSinceLastFeedMs;
                lastAudioUnderrunEventPositionMs = eventTime == null
                        ? C.TIME_UNSET : eventTime.eventPlaybackPositionMs;
                audioUnderrunCount++;
                audioUnderrunFastRecoveryTriggered = false;
                logDiagnostic("AUDIO_UNDERRUN", "count=" + audioUnderrunCount
                        + " · bufferBytes=" + bufferSize + " · bufferMs=" + bufferSizeMs
                        + " · elapsedSinceLastFeedMs=" + elapsedSinceLastFeedMs
                        + " · " + analyticsEventTimeSnapshot(eventTime)
                        + " · sessionElapsedMs=" + (SystemClock.elapsedRealtime() - diagnosticSessionStartedElapsedMs)
                        + " · " + playbackSnapshot() + " · " + audioPipelineSnapshot());
            }

            @Override public void onAudioSinkError(EventTime eventTime, Exception error) {
                logDiagnostic("AUDIO_SINK_ERROR", error.getClass().getSimpleName() + ": "
                        + String.valueOf(error.getMessage()) + " · " + playbackSnapshot()
                        + " · " + audioPipelineSnapshot());
            }

            @Override public void onAudioCodecError(EventTime eventTime, Exception error) {
                logDiagnostic("AUDIO_CODEC_ERROR", error.getClass().getSimpleName() + ": "
                        + String.valueOf(error.getMessage()) + " · " + playbackSnapshot()
                        + " · " + audioPipelineSnapshot());
            }

            @Override public void onAudioInputFormatChanged(EventTime eventTime,
                    androidx.media3.common.Format format,
                    androidx.media3.exoplayer.DecoderReuseEvaluation reuseEvaluation) {
                lastAudioInputFormat = "mime=" + format.sampleMimeType + ",codecs=" + format.codecs
                        + ",sampleRate=" + format.sampleRate + ",channels=" + format.channelCount
                        + ",pcmEncoding=" + format.pcmEncoding + ",bitrate=" + format.bitrate;
                logDiagnostic("AUDIO_FORMAT", lastAudioInputFormat + " · " + audioPipelineSnapshot());
            }

            @Override public void onAudioPositionAdvancing(EventTime eventTime, long playoutStartSystemTimeMs) {
                audioPositionAdvancingLogged = true;
                audioPositionAdvancingCount++;
                lastAudioPositionAdvancingElapsedMs = SystemClock.elapsedRealtime();
                audioPositionAdvancingAfterTrackRelease = !audioTrackReportedActive;
                logDiagnostic(audioPositionAdvancingAfterTrackRelease
                                ? "AUDIO_POSITION_ADVANCING_WITH_NO_ACTIVE_TRACK"
                                : "AUDIO_OUTPUT_POSITION_ADVANCING",
                        "count=" + audioPositionAdvancingCount
                                + " · playoutStartSystemTimeMs=" + playoutStartSystemTimeMs
                                + " · activeTrackInstance=" + activeAudioTrackInstance
                                + " · lastReleasedTrackInstance=" + lastReleasedAudioTrackInstance
                                + " · " + analyticsEventTimeSnapshot(eventTime)
                                + " · " + audioPipelineSnapshot());
            }
        });
    }

    @Nullable @Override public IBinder onBind(Intent intent) { return binder; }

    @Override public int onStartCommand(Intent intent, int flags, int startId) {
        if (intent == null) {
            RadioKpApplication.record(this, "PLAYBACK_SERVICE_START_NULL_INTENT", "flags=" + flags + " · startId=" + startId);
            return START_NOT_STICKY;
        }
        String action = intent.getAction();
        RadioKpApplication.record(this, "PLAYBACK_SERVICE_START_COMMAND",
                "action=" + String.valueOf(action) + " · flags=" + flags + " · startId=" + startId
                        + " · " + deviceDiagnosticSnapshot());
        if (ACTION_PLAY.equals(action)) {
            audioPositionAdvancingLogged = false;
            audioPositionAdvancingCount = 0;
            audioRendererEnabled = false;
            activeAudioDecoderCounters = null;
            lastAudioUnderrunElapsedMs = 0L;
            lastAudioUnderrunBufferSizeMs = -1L;
            lastAudioUnderrunElapsedSinceLastFeedMs = -1L;
            lastAudioUnderrunEventPositionMs = C.TIME_UNSET;
            audioUnderrunCount = 0;
            audioUnderrunFastRecoveryTriggered = false;
            activeAudioTrackInstance = 0;
            lastReleasedAudioTrackInstance = 0;
            audioTrackReportedActive = false;
            lastAudioTrackInitializedElapsedMs = -1L;
            lastAudioTrackReleasedElapsedMs = -1L;
            lastAudioPositionAdvancingElapsedMs = -1L;
            audioPositionAdvancingAfterTrackRelease = false;
            lastAudioDecoderName = "unknown";
            lastAudioDecoderInitDurationMs = -1L;
            lastAudioDecoderInitializedElapsedMs = -1L;
            lastAudioInputFormat = "unknown";
            lastAudioTrackConfig = "not initialized";
            lastDecoderCountersSnapshot = "decoderCounters=reset-for-new-request";
            diagnosticSessionStartedElapsedMs = SystemClock.elapsedRealtime();
            lastAudioSessionId = -1;
            lastWatchdogPositionMs = -1L;
            lastComparablePositionMs = C.TIME_UNSET;
            lastWindowStartMs = C.TIME_UNSET;
            lastPositionAdvanceElapsedMs = SystemClock.elapsedRealtime();
            positionStallReported = false;
            liveStallRecoveryStage = 0;
            liveStallRecoveryStartedElapsedMs = 0L;
            lastLiveStallRecoveryElapsedMs = 0L;
            liveStallRecoveryDisabled = false;
            logDiagnostic("PLAY_REQUEST", "source=" + String.valueOf(intent.getStringExtra(EXTRA_SOURCE_NAME))
                    + " · new playback request · " + deviceDiagnosticSnapshot()
                    + " · " + audioDeviceSnapshot());
            String url = intent.getStringExtra(EXTRA_URL);
            String referer = intent.getStringExtra(EXTRA_REFERER);
            String sourceName = intent.getStringExtra(EXTRA_SOURCE_NAME);
            if (referer != null && !referer.trim().isEmpty()) currentReferer = referer;
            if (sourceName != null && !sourceName.trim().isEmpty()) currentSourceName = sourceName;
            int quality = intent.getIntExtra(EXTRA_MAX_AUDIO_BITRATE, maxAudioBitrateKbps);
            boolean isMp3 = intent.getBooleanExtra(EXTRA_IS_MP3, false);
            boolean progressiveAudio = intent.getBooleanExtra(EXTRA_PROGRESSIVE_AUDIO, false);
            String audioMimeType = intent.getStringExtra(EXTRA_AUDIO_MIME_TYPE);
            if (audioMimeType == null || audioMimeType.trim().isEmpty()) audioMimeType = "audio/mp4";
            currentCookie = intent.getStringExtra(EXTRA_COOKIE);
            if (currentCookie == null) currentCookie = "";
            ArrayList<String> suppliedCandidates = intent.getStringArrayListExtra(EXTRA_URL_CANDIDATES);
            currentCandidateUrls = new ArrayList<>();
            if (suppliedCandidates != null) {
                for (String candidate : suppliedCandidates) {
                    if (currentCandidateUrls.size() >= 8) break;
                    if (isAllowedHlsStream(candidate) && !currentCandidateUrls.contains(candidate)) currentCandidateUrls.add(candidate);
                }
            }
            ArrayList<String> suppliedDashCandidates = intent.getStringArrayListExtra(EXTRA_DASH_URL_CANDIDATES);
            currentDashCandidateUrls = new ArrayList<>();
            if (suppliedDashCandidates != null) {
                for (String candidate : suppliedDashCandidates) {
                    if (currentDashCandidateUrls.size() >= 4) break;
                    if (isAllowedDashStream(candidate) && !currentDashCandidateUrls.contains(candidate)) currentDashCandidateUrls.add(candidate);
                }
            }
            if (progressiveAudio && (!audioMimeType.toLowerCase(Locale.ROOT).startsWith("audio/")
                    || !isAllowedStream(url, false, true))) {
                notifyListener(false, "SOURCE_ERROR: YouTube не отдал проверенную аудиоссылку");
                return START_NOT_STICKY;
            }
            if (!isMp3 && !progressiveAudio && currentCandidateUrls.isEmpty()
                    && currentDashCandidateUrls.isEmpty() && isAllowedStream(url, false)) {
                if (isDashManifest(url)) currentDashCandidateUrls.add(url); else currentCandidateUrls.add(url);
            }
            if (!isAllowedStream(url, isMp3, progressiveAudio)) {
                notifyListener(false, "SOURCE_ERROR: недопустимый адрес потока");
                return START_NOT_STICKY;
            }
            if (!isMp3 || !url.equals(currentUrl)) radioReconnectAttempts = 0;
            currentUrl = url;
            currentIsMp3 = isMp3;
            currentIsProgressiveAudio = progressiveAudio;
            currentAudioMimeType = audioMimeType;
            maxAudioBitrateKbps = quality;
            estimatedAudioBitrateKbps = -1;
            if (referer != null && !referer.trim().isEmpty()) currentReferer = referer;
            if (sourceName != null && !sourceName.trim().isEmpty()) currentSourceName = sourceName;
            applyTrackSelectionParameters();
            startAsForeground();
            playStream(currentUrl);
        } else if (ACTION_TOGGLE.equals(action)) {
            togglePlayback();
        } else if (ACTION_STOP.equals(action)) {
            stopPlaybackAndService();
        } else if (ACTION_SET_QUALITY.equals(action)) {
            maxAudioBitrateKbps = intent.getIntExtra(EXTRA_MAX_AUDIO_BITRATE, maxAudioBitrateKbps);
            applyTrackSelectionParameters();
        }
        return START_NOT_STICKY;
    }

    public boolean isPlaying() { return player != null && player.isPlaying(); }
    public boolean hasStream() { return player != null && player.getMediaItemCount() > 0 && !currentUrl.isEmpty(); }
    public void setPlaybackStateListener(PlaybackStateListener value) { listener = value; }
    public void clearPlaybackStateListener() { listener = null; }

    public void setMaxAudioBitrate(int kbps) {
        maxAudioBitrateKbps = kbps;
        applyTrackSelectionParameters();
    }

    public void togglePlayback() {
        if (player == null || player.getMediaItemCount() == 0) return;
        if (player.isPlaying()) player.pause(); else player.play();
        updateNotification();
    }

    public void stopPlayback() { stopPlaybackAndService(); }

    private void applyTrackSelectionParameters() {
        if (trackSelector == null) return;
        int maxBitrate = (currentIsMp3 || maxAudioBitrateKbps <= 0)
                ? Integer.MAX_VALUE : maxAudioBitrateKbps * 1000;
        DefaultTrackSelector.Parameters parameters = trackSelector.buildUponParameters()
                .setTrackTypeDisabled(C.TRACK_TYPE_VIDEO, true)
                .setMaxAudioBitrate(maxBitrate)
                .build();
        trackSelector.setParameters(parameters);
    }

    private void playStream(String url) {
        handler.removeCallbacks(connectionTimeout);
        final int generation = ++streamGeneration;
        fallbackHlsUrl = (currentIsMp3 || currentIsProgressiveAudio) ? "" : url;
        usingOptimizedHls = false;

        if (currentIsMp3 || currentIsProgressiveAudio) {
            usingOptimizedHls = false;
            audioModeStatus = currentIsMp3
                    ? "Радиопоток MP3 без видеодорожки"
                    : "Прямая аудиодорожка YouTube без видеодорожки · " + currentAudioMimeType;
            startProgressivePlayback(url, generation,
                    currentIsMp3 ? MimeTypes.AUDIO_MPEG : currentAudioMimeType);
            return;
        }

        audioModeStatus = "Проверяю HLS и DASH…";
        notifyListener(false, currentSourceName + ": проверяю DASH на отдельное аудиопредставление…");
        Thread resolver = new Thread(() -> {
            DashAudioResolution dashResolution = resolveDashAudioCandidates();
            AudioPlaylistResolution hlsResolution = null;
            if (dashResolution.url == null && isHlsManifest(url)) hlsResolution = resolveAudioOnlyPlaylists(url);
            final AudioPlaylistResolution finalHlsResolution = hlsResolution;
            handler.post(() -> {
                if (generation != streamGeneration || player == null || !url.equals(currentUrl)) return;
                if (dashResolution.url != null) {
                    usingOptimizedHls = true;
                    fallbackHlsUrl = currentCandidateUrls.isEmpty() ? "" : currentCandidateUrls.get(0);
                    audioModeStatus = dashResolution.status;
                    notifyListener(false, dashResolution.status + " — запускаю аудиопредставление DASH…");
                    startDashPlayback(dashResolution.url, generation);
                    return;
                }
                if (finalHlsResolution != null && finalHlsResolution.url != null && !finalHlsResolution.url.isEmpty()) {
                    usingOptimizedHls = true;
                    fallbackHlsUrl = finalHlsResolution.fallbackUrl == null ? url : finalHlsResolution.fallbackUrl;
                    audioModeStatus = dashResolution.status + " · " + finalHlsResolution.status;
                    notifyListener(false, audioModeStatus + " — запускаю оптимизированный HLS…");
                    startHlsPlayback(finalHlsResolution.url, generation);
                } else if (isHlsManifest(url) && isYouTubeSource()) {
                    usingOptimizedHls = false;
                    fallbackHlsUrl = "";
                    audioModeStatus = dashResolution.status + " · "
                            + (finalHlsResolution == null ? "HLS не проверялся" : finalHlsResolution.status);
                    notifyListener(false, audioModeStatus);
                    failCurrentSource("YouTube не предоставил отдельный HLS audio rendition; видео-поток не запускаю");
                } else if (isHlsManifest(url)) {
                    usingOptimizedHls = false;
                    fallbackHlsUrl = "";
                    audioModeStatus = dashResolution.status + " · "
                            + (finalHlsResolution == null ? "HLS не проверялся" : finalHlsResolution.status);
                    notifyListener(false, audioModeStatus + " — запускаю исходный HLS…");
                    startHlsPlayback(url, generation);
                } else {
                    usingOptimizedHls = false;
                    fallbackHlsUrl = "";
                    audioModeStatus = dashResolution.status;
                    notifyListener(false, audioModeStatus);
                    failCurrentSource("В ответе RuTube не найден пригодный DASH-аудиопоток или HLS-поток");
                }
            });
        }, "RadioKp-DashHlsAudioResolver");
        resolver.setDaemon(true);
        resolver.start();
    }

    private void startProgressivePlayback(String url, int generation, String mimeType) {
        try {
            if (generation != streamGeneration || player == null) return;
            dashPlayback = false;
            DefaultHttpDataSource.Factory httpFactory = new DefaultHttpDataSource.Factory()
                    .setUserAgent(USER_AGENT)
                    .setAllowCrossProtocolRedirects(true)
                    .setDefaultRequestProperties(createStreamHeaders());
            MediaItem item = new MediaItem.Builder().setUri(url).setMimeType(mimeType).build();
            ProgressiveMediaSource source = new ProgressiveMediaSource.Factory(httpFactory).createMediaSource(item);
            prepareAndPlay(source);
        } catch (Exception e) {
            handlePlaybackFailure(e.getClass().getSimpleName());
        }
    }

    private void startDashPlayback(String url, int generation) {
        try {
            if (generation != streamGeneration || player == null) return;
            dashPlayback = true;
            lastAudioSegmentElapsedMs = 0L;
            lastManifestElapsedMs = 0L;
            lastAudioMediaStartMs = C.TIME_UNSET;
            lastAudioMediaEndMs = C.TIME_UNSET;
            segmentGapLogged = false;
            DefaultHttpDataSource.Factory httpFactory = new DefaultHttpDataSource.Factory()
                    .setUserAgent(USER_AGENT)
                    .setAllowCrossProtocolRedirects(true)
                    .setDefaultRequestProperties(createStreamHeaders());
            MediaItem item = new MediaItem.Builder().setUri(url).setMimeType(MimeTypes.APPLICATION_MPD).build();
            DashMediaSource source = new DashMediaSource.Factory(httpFactory).createMediaSource(item);
            prepareAndPlay(source);
        } catch (Exception e) {
            handlePlaybackFailure(e.getClass().getSimpleName());
        }
    }

    private void startHlsPlayback(String url, int generation) {
        try {
            if (generation != streamGeneration || player == null) return;
            dashPlayback = false;
            DefaultHttpDataSource.Factory httpFactory = new DefaultHttpDataSource.Factory()
                    .setUserAgent(USER_AGENT)
                    .setAllowCrossProtocolRedirects(true)
                    .setDefaultRequestProperties(createStreamHeaders());
            MediaItem item = new MediaItem.Builder().setUri(url).build();
            HlsMediaSource source = new HlsMediaSource.Factory(httpFactory).createMediaSource(item);
            inspectHlsProgramDateTime(url, generation);
            prepareAndPlay(source);
        } catch (Exception e) {
            handlePlaybackFailure(e.getClass().getSimpleName());
        }
    }

    /**
     * Reads the selected media playlist separately from ExoPlayer. A PDT tag on a
     * sliding live window is NOT the programme start, so accept it only when the
     * playlist begins at media sequence zero (or omits the sequence tag).
     * This is metadata-only and never changes the URL, quality, or player source.
     */
    private void inspectHlsProgramDateTime(String playlistUrl, int generation) {
        Thread probe = new Thread(() -> {
            HttpURLConnection connection = null;
            try {
                connection = (HttpURLConnection) new URL(playlistUrl).openConnection();
                connection.setConnectTimeout(4000);
                connection.setReadTimeout(4000);
                connection.setInstanceFollowRedirects(true);
                connection.setRequestMethod("GET");
                for (Map.Entry<String, String> header : createStreamHeaders().entrySet()) {
                    connection.setRequestProperty(header.getKey(), header.getValue());
                }
                connection.setRequestProperty("User-Agent", USER_AGENT);
                connection.setRequestProperty("Range", "bytes=0-262143");
                int code = connection.getResponseCode();
                if (code < 200 || code >= 300) {
                    postHlsDiagnostic(generation, playlistUrl, "HLS HTTP " + code);
                    return;
                }
                InputStream input = connection.getInputStream();
                ByteArrayOutputStream output = new ByteArrayOutputStream();
                byte[] buffer = new byte[4096];
                int total = 0, count;
                while ((count = input.read(buffer)) != -1 && total < 262144) {
                    int accepted = Math.min(count, 262144 - total);
                    output.write(buffer, 0, accepted);
                    total += accepted;
                    if (accepted < count) break;
                }
                input.close();
                String manifest = output.toString(StandardCharsets.UTF_8.name());
                if (!manifest.startsWith("#EXTM3U")) {
                    postHlsDiagnostic(generation, playlistUrl, "ответ не является HLS-плейлистом");
                    return;
                }
                // Research-only report: it does not alter the media URL or ExoPlayer selection.
                postHlsDiagnostic(generation, playlistUrl, describeHlsPlaylistStructure(manifest));
                probeHlsExternalAudioPlaylists(connection.getURL().toExternalForm(), manifest, generation);
                java.util.regex.Matcher sequence = java.util.regex.Pattern
                        .compile("(?m)^#EXT-X-MEDIA-SEQUENCE:(\\d+)\\s*$").matcher(manifest);
                String sequenceValue = sequence.find() ? sequence.group(1) : "не указан";
                if (!"0".equals(sequenceValue) && !"не указан".equals(sequenceValue)) {
                    postHlsDiagnostic(generation, playlistUrl, "HLS media-sequence=" + sequenceValue
                            + " · плейлист уже начался не с первого сегмента");
                    return;
                }
                java.util.regex.Matcher pdt = java.util.regex.Pattern
                        .compile("(?m)^#EXT-X-PROGRAM-DATE-TIME:(.+?)\\s*$").matcher(manifest);
                if (!pdt.find()) {
                    postHlsDiagnostic(generation, playlistUrl, "HLS media-sequence=" + sequenceValue
                            + " · EXT-X-PROGRAM-DATE-TIME отсутствует");
                    return;
                }
                String dateText = pdt.group(1).trim();
                // Android 6 compatibility: parse the common UTC form without java.time APIs.
                if (!dateText.endsWith("Z")) {
                    postHlsDiagnostic(generation, playlistUrl, "PDT найден, но часовой пояс не UTC Z: " + dateText);
                    return;
                }
                String normalizedDate = dateText.replaceFirst("\\.\\d+(?=Z$)", "");
                SimpleDateFormat dateFormat = new SimpleDateFormat("yyyy-MM-dd'T'HH:mm:ss'Z'", Locale.US);
                dateFormat.setTimeZone(TimeZone.getTimeZone("UTC"));
                Date parsedDate = dateFormat.parse(normalizedDate);
                if (parsedDate == null) {
                    postHlsDiagnostic(generation, playlistUrl, "PDT найден, но формат даты не распознан: " + dateText);
                    return;
                }
                long timestamp = parsedDate.getTime();
                long now = System.currentTimeMillis();
                if (timestamp <= 0L || timestamp > now + 60000L || now - timestamp > 24L * 60L * 60L * 1000L) {
                    postHlsDiagnostic(generation, playlistUrl, "PDT найден, но время вне допустимого диапазона: " + dateText);
                    return;
                }
                postHlsDiagnostic(generation, playlistUrl, "PDT найден: " + dateText + " · sequence=" + sequenceValue);
                handler.post(() -> {
                    if (generation != streamGeneration) return;
                    PlaybackStateListener target = listener;
                    if (target != null) target.onLiveProgramDateTime(timestamp);
                });
            } catch (Exception error) {
                postHlsDiagnostic(generation, playlistUrl, "ошибка чтения HLS: "
                        + error.getClass().getSimpleName() + " · " + error.getMessage());
            } finally {
                if (connection != null) connection.disconnect();
            }
        }, "RadioKp-HlsPdtProbe");
        probe.setDaemon(true);
        probe.start();
    }


    private String describeHlsPlaylistStructure(String manifest) {
        String[] lines = manifest.replace("\r", "").split("\n");
        ArrayList<String> variants = new ArrayList<>();
        ArrayList<String> audioRenditions = new ArrayList<>();
        int segments = 0;
        String targetDuration = null;
        for (String raw : lines) {
            String line = raw.trim();
            if (line.startsWith("#EXT-X-STREAM-INF:")) {
                Map<String, String> attrs = parseHlsAttributes(line);
                String codecs = attrs.get("CODECS");
                String variant = "bw=" + attrs.get("BANDWIDTH")
                        + ",res=" + attrs.get("RESOLUTION")
                        + ",codecs=" + (codecs == null ? "?" : codecs)
                        + ",audioGroup=" + attrs.get("AUDIO")
                        + ",audioOnly=" + isAudioOnlyCodecList(codecs);
                variants.add(variant);
            } else if (line.startsWith("#EXT-X-MEDIA:")) {
                Map<String, String> attrs = parseHlsAttributes(line);
                if ("AUDIO".equalsIgnoreCase(attrs.get("TYPE"))) {
                    audioRenditions.add("group=" + attrs.get("GROUP-ID")
                            + ",name=" + attrs.get("NAME")
                            + ",default=" + attrs.get("DEFAULT")
                            + ",autoselect=" + attrs.get("AUTOSELECT")
                            + ",uri=" + (attrs.get("URI") == null ? "нет" : "есть"));
                }
            } else if (line.startsWith("#EXTINF:")) {
                segments++;
            } else if (line.startsWith("#EXT-X-TARGETDURATION:")) {
                targetDuration = line.substring(line.indexOf(':') + 1).trim();
            }
        }
        boolean endList = manifest.contains("#EXT-X-ENDLIST");
        boolean eventPlaylist = manifest.contains("#EXT-X-PLAYLIST-TYPE:EVENT");
        boolean vodPlaylist = manifest.contains("#EXT-X-PLAYLIST-TYPE:VOD");
        StringBuilder out = new StringBuilder();
        if (!variants.isEmpty()) {
            out.append("HLS_MASTER variants=").append(variants.size())
                    .append(" audioRenditions=").append(audioRenditions.size());
            for (int i = 0; i < variants.size() && i < 4; i++) out.append(" | variant").append(i + 1).append('{').append(variants.get(i)).append('}');
            for (int i = 0; i < audioRenditions.size() && i < 4; i++) out.append(" | audio").append(i + 1).append('{').append(audioRenditions.get(i)).append('}');
            if (variants.size() > 4 || audioRenditions.size() > 4) out.append(" | listsTruncated");
        } else {
            out.append("HLS_MEDIA segments=").append(segments)
                    .append(" targetDuration=").append(targetDuration == null ? "?" : targetDuration)
                    .append(" endList=").append(endList)
                    .append(" playlistType=").append(vodPlaylist ? "VOD" : (eventPlaylist ? "EVENT" : "unspecified"))
                    .append(" · в этом URL нет master-таблицы вариантов и внешних аудиодорожек");
        }
        return out.toString();
    }

    private void probeHlsExternalAudioPlaylists(String masterUrl, String manifest, int generation) {
        if (manifest == null || !manifest.contains("#EXT-X-STREAM-INF:")) return;
        String[] lines = manifest.replace("\r", "").split("\n");
        int checked = 0;
        for (String raw : lines) {
            String line = raw.trim();
            if (!line.startsWith("#EXT-X-MEDIA:") || checked >= 2) continue;
            Map<String, String> attrs = parseHlsAttributes(line);
            if (!"AUDIO".equalsIgnoreCase(attrs.get("TYPE"))) continue;
            String rawUri = attrs.get("URI");
            if (rawUri == null || rawUri.trim().isEmpty()) {
                postHlsDiagnostic(generation, masterUrl, "HLS_AUDIO_TRACK group=" + attrs.get("GROUP-ID")
                        + " name=" + attrs.get("NAME") + " · URI отсутствует");
                continue;
            }
            String audioUrl = resolveSafePlaylistUri(masterUrl, rawUri);
            if (audioUrl == null) {
                postHlsDiagnostic(generation, masterUrl, "HLS_AUDIO_TRACK group=" + attrs.get("GROUP-ID")
                        + " · URI найден, но адрес не прошёл проверку домена/формата");
                continue;
            }
            checked++;
            HttpURLConnection connection = null;
            try {
                connection = (HttpURLConnection) new URL(audioUrl).openConnection();
                connection.setInstanceFollowRedirects(true);
                connection.setConnectTimeout(5000);
                connection.setReadTimeout(5000);
                connection.setRequestMethod("GET");
                for (Map.Entry<String, String> header : createStreamHeaders().entrySet()) {
                    connection.setRequestProperty(header.getKey(), header.getValue());
                }
                connection.setRequestProperty("User-Agent", USER_AGENT);
                connection.setRequestProperty("Range", "bytes=0-65535");
                int code = connection.getResponseCode();
                if (code < 200 || code >= 300) {
                    postHlsDiagnostic(generation, audioUrl, "HLS_AUDIO_TRACK group=" + attrs.get("GROUP-ID")
                            + " name=" + attrs.get("NAME") + " · HTTP " + code);
                    continue;
                }
                ByteArrayOutputStream output = new ByteArrayOutputStream();
                try (InputStream input = connection.getInputStream()) {
                    byte[] buffer = new byte[2048];
                    int total = 0, count;
                    while ((count = input.read(buffer)) != -1 && total < 65536) {
                        int accepted = Math.min(count, 65536 - total);
                        output.write(buffer, 0, accepted);
                        total += accepted;
                        if (accepted < count) break;
                    }
                }
                String child = output.toString(StandardCharsets.UTF_8.name());
                int childSegments = 0;
                for (String childLine : child.replace("\r", "").split("\n")) {
                    if (childLine.trim().startsWith("#EXTINF:")) childSegments++;
                }
                boolean media = child.trim().startsWith("#EXTM3U") && child.contains("#EXTINF:");
                boolean nestedMaster = child.contains("#EXT-X-STREAM-INF:");
                postHlsDiagnostic(generation, audioUrl, "HLS_AUDIO_TRACK group=" + attrs.get("GROUP-ID")
                        + " name=" + attrs.get("NAME") + " default=" + attrs.get("DEFAULT")
                        + " · HTTP=" + code + " · playlist=" + (media ? "media" : (nestedMaster ? "nested-master" : "unknown"))
                        + " · segments=" + childSegments + " · contentType=" + connection.getContentType());
            } catch (Exception error) {
                postHlsDiagnostic(generation, audioUrl, "HLS_AUDIO_TRACK group=" + attrs.get("GROUP-ID")
                        + " · " + error.getClass().getSimpleName() + " · " + error.getMessage());
            } finally {
                if (connection != null) connection.disconnect();
            }
        }
        if (checked == 0 && !manifest.contains("#EXT-X-MEDIA:TYPE=AUDIO")) {
            postHlsDiagnostic(generation, masterUrl, "HLS_AUDIO_TRACK: внешних AUDIO URI в master playlist не найдено");
        }
    }

    private void postHlsDiagnostic(int generation, String playlistUrl, String diagnostic) {
        String host;
        try { host = new URL(playlistUrl).getHost(); }
        catch (Exception ignored) { host = "unknown-host"; }
        final String safeDiagnostic = "host=" + host + " · " + diagnostic;
        handler.post(() -> {
            if (generation != streamGeneration) return;
            PlaybackStateListener target = listener;
            if (target != null) target.onHlsDiagnostics(safeDiagnostic);
        });
    }

    private Map<String, String> createStreamHeaders() {
        Map<String, String> headers = new HashMap<>();
        headers.put("Referer", currentReferer);
        headers.put("Origin", currentReferer.startsWith("https://rutube.ru")
                ? "https://rutube.ru"
                : (currentReferer.startsWith("https://radiokp.ru") ? "https://radiokp.ru"
                : (currentReferer.toLowerCase(Locale.ROOT).contains("youtube.com")
                        ? "https://www.youtube.com" : "https://vkvideo.ru")));
        headers.put("Accept", "*/*");
        if (currentCookie != null && !currentCookie.isEmpty()) headers.put("Cookie", currentCookie);
        return headers;
    }

    private void prepareAndPlay(androidx.media3.exoplayer.source.MediaSource source) {
        player.setMediaSource(source);
        player.prepare();
        player.play();
        updateNotification();
        notifyListener(false, "Подключение к " + currentSourceName + "…");
        handler.removeCallbacks(connectionTimeout);
        handler.postDelayed(connectionTimeout, 35000L);
        startPlaybackWatchdog();
        logDiagnostic("PLAYER_PREPARE", "source=" + currentSourceName + " · " + playbackSnapshot());
    }

    private void startPlaybackWatchdog() {
        handler.removeCallbacks(playbackWatchdog);
        lastWatchdogPositionMs = -1L;
        lastComparablePositionMs = C.TIME_UNSET;
        lastWindowStartMs = C.TIME_UNSET;
        lastPositionAdvanceElapsedMs = SystemClock.elapsedRealtime();
        lastHealthSampleElapsedMs = 0L;
        positionStallReported = false;
        handler.postDelayed(playbackWatchdog, PLAYBACK_WATCHDOG_INTERVAL_MS);
    }

    private void inspectPlaybackHealth() {
        if (player == null || currentUrl.isEmpty()) return;
        long now = SystemClock.elapsedRealtime();
        int state = player.getPlaybackState();
        boolean playWhenReady = player.getPlayWhenReady();
        boolean isPlaying = player.isPlaying();
        long position = player.getCurrentPosition();
        long buffered = player.getBufferedPosition();
        long windowStart = currentWindowStartMs();
        long comparable = windowStart == C.TIME_UNSET ? position : windowStart + position;

        if (state == Player.STATE_READY && playWhenReady) {
            if (lastComparablePositionMs == C.TIME_UNSET) {
                lastComparablePositionMs = comparable;
                lastWindowStartMs = windowStart;
                lastPositionAdvanceElapsedMs = now;
            } else if (comparable > lastComparablePositionMs + 150L) {
                if (liveStallRecoveryStage != 0) {
                    logDiagnostic("LIVE_STALL_RECOVERED",
                            "position advanced after recovery stage=" + liveStallRecoveryStage
                                    + " · recoveryElapsedMs=" + (now - liveStallRecoveryStartedElapsedMs)
                                    + " · " + timelineSnapshot() + " · " + audioPipelineSnapshot());
                    liveStallRecoveryStage = 0;
                    liveStallRecoveryStartedElapsedMs = 0L;
                }
                lastComparablePositionMs = comparable;
                lastWindowStartMs = windowStart;
                lastWatchdogPositionMs = position;
                lastPositionAdvanceElapsedMs = now;
                positionStallReported = false;
                audioUnderrunFastRecoveryTriggered = false;
            } else if (windowStart == C.TIME_UNSET && position < lastWatchdogPositionMs - 1500L) {
                logDiagnostic("WATCHDOG_WINDOW_REBASE", "raw position moved backwards; reset baseline"
                        + " · previous=" + lastWatchdogPositionMs + " · current=" + position
                        + " · " + timelineSnapshot());
                lastComparablePositionMs = position;
                lastWatchdogPositionMs = position;
                lastWindowStartMs = windowStart;
                lastPositionAdvanceElapsedMs = now;
                positionStallReported = false;
            } else {
                long stalledForMs = now - lastPositionAdvanceElapsedMs;
                boolean recentAudioUnderrun = lastAudioUnderrunElapsedMs > 0L
                        && now - lastAudioUnderrunElapsedMs <= RECENT_AUDIO_UNDERRUN_MAX_AGE_MS;
                long stallThresholdMs = recentAudioUnderrun
                        ? LIVE_POSITION_STALL_AFTER_UNDERRUN_MS : LIVE_POSITION_STALL_MS;

                if (isPlaying && !positionStallReported && stalledForMs >= stallThresholdMs) {
                    positionStallReported = true;
                    if (recentAudioUnderrun) {
                        logDiagnostic("AUDIO_UNDERRUN_POSITION_STALL",
                                "position stopped after recent audio underrun"
                                        + " · stalledForMs=" + stalledForMs
                                        + " · stallThresholdMs=" + stallThresholdMs
                                        + " · underrunAgeMs=" + (now - lastAudioUnderrunElapsedMs)
                                        + " · underrunBufferMs=" + lastAudioUnderrunBufferSizeMs
                                        + " · underrunElapsedSinceFeedMs=" + lastAudioUnderrunElapsedSinceLastFeedMs
                                        + " · underrunEventPositionMs=" + lastAudioUnderrunEventPositionMs
                                        + " · " + audioDeviceSnapshot()
                                        + " · " + audioPipelineSnapshot());
                    }
                    logDiagnostic("WATCHDOG_POSITION_STALLED",
                            "no comparable position advance for " + stalledForMs
                                    + "ms · thresholdMs=" + stallThresholdMs
                                    + " · recentAudioUnderrun=" + recentAudioUnderrun
                                    + " · " + timelineSnapshot() + " · " + audioDeviceSnapshot());
                }

                if (isPlaying && playWhenReady && isLiveDynamicWindow()
                        && !currentIsMp3 && stalledForMs >= stallThresholdMs) {
                    if (recentAudioUnderrun && !audioUnderrunFastRecoveryTriggered) {
                        audioUnderrunFastRecoveryTriggered = true;
                        logDiagnostic("AUDIO_STALL_FAST_RECOVERY",
                                "trigger=recent_audio_underrun_plus_frozen_live_position"
                                        + " · stalledForMs=" + stalledForMs
                                        + " · stallThresholdMs=" + stallThresholdMs
                                        + " · underrunAgeMs=" + (now - lastAudioUnderrunElapsedMs)
                                        + " · musicActive=" + (audioManager != null && audioManager.isMusicActive())
                                        + " · " + playbackSnapshot() + " · " + timelineSnapshot()
                                        + " · " + audioPipelineSnapshot());
                    }
                    handleLivePositionStall(now);
                }
            }
            if (dashPlayback && lastAudioSegmentElapsedMs > 0L && lastManifestElapsedMs > 0L
                    && now - lastAudioSegmentElapsedMs >= 20000L
                    && now - lastManifestElapsedMs <= 6000L && !segmentGapLogged) {
                segmentGapLogged = true;
                logDiagnostic("AUDIO_SEGMENT_GAP",
                        "lastAudioSegmentAgeMs=" + (now - lastAudioSegmentElapsedMs)
                                + " · lastManifestAgeMs=" + (now - lastManifestElapsedMs)
                                + " · lastAudioMediaStartMs=" + lastAudioMediaStartMs
                                + " · lastAudioMediaEndMs=" + lastAudioMediaEndMs
                                + " · " + timelineSnapshot() + " · " + audioDeviceSnapshot());
            }
            if (lastHealthSampleElapsedMs == 0L || now - lastHealthSampleElapsedMs >= 15000L) {
                lastHealthSampleElapsedMs = now;
                logDiagnostic("WATCHDOG_SAMPLE", "state=READY · isPlaying=" + isPlaying
                        + " · playWhenReady=" + playWhenReady + " · positionMs=" + position
                        + " · bufferedMs=" + buffered + " · audioSegmentAgeMs="
                        + (lastAudioSegmentElapsedMs == 0L ? -1L : now-lastAudioSegmentElapsedMs)
                        + " · manifestAgeMs=" + (lastManifestElapsedMs == 0L ? -1L : now-lastManifestElapsedMs)
                        + " · " + timelineSnapshot() + " · " + audioPipelineSnapshot());
            }
        } else {
            lastComparablePositionMs = C.TIME_UNSET;
            lastWatchdogPositionMs = -1L;
            lastWindowStartMs = C.TIME_UNSET;
            lastPositionAdvanceElapsedMs = now;
            positionStallReported = false;
            if (state == Player.STATE_BUFFERING && lastHealthSampleElapsedMs == 0L)
                logDiagnostic("WATCHDOG_SAMPLE", "state=BUFFERING · " + timelineSnapshot());
        }
    }

    private long currentWindowStartMs() {
        try {
            Timeline timeline = player.getCurrentTimeline();
            int index = player.getCurrentMediaItemIndex();
            if (timeline.isEmpty() || index < 0 || index >= timeline.getWindowCount()) return C.TIME_UNSET;
            return timeline.getWindow(index, new Timeline.Window()).windowStartTimeMs;
        } catch (Exception ignored) { return C.TIME_UNSET; }
    }

    private boolean isLiveDynamicWindow() {
        try {
            if (player == null) return false;
            Timeline timeline = player.getCurrentTimeline();
            int index = player.getCurrentMediaItemIndex();
            if (timeline.isEmpty() || index < 0 || index >= timeline.getWindowCount()) return false;
            Timeline.Window window = timeline.getWindow(index, new Timeline.Window());
            return window.isLive() && window.isDynamic;
        } catch (Exception ignored) {
            return false;
        }
    }

    /**
     * Recovery is deliberately limited to live HLS/DASH when fresh audio media
     * segments are still arriving but the absolute live position has stopped.
     * It never changes the selected URL, CDN candidate, quality, or source.
     */
    private void handleLivePositionStall(long now) {
        long audioAge = lastAudioSegmentElapsedMs == 0L ? Long.MAX_VALUE : now - lastAudioSegmentElapsedMs;
        long manifestAge = lastManifestElapsedMs == 0L ? Long.MAX_VALUE : now - lastManifestElapsedMs;
        boolean audioStillArriving = audioAge <= RECENT_AUDIO_SEGMENT_MAX_AGE_MS;
        boolean manifestStillArriving = !dashPlayback || manifestAge <= RECENT_MANIFEST_MAX_AGE_MS;

        if (!audioStillArriving || !manifestStillArriving) {
            if (!liveStallRecoveryDisabled && liveStallRecoveryStage == 0) {
                logDiagnostic("LIVE_STALL_NOT_RECOVERED",
                        "position stalled but fresh stream data is not confirmed · audioAgeMs=" + audioAge
                                + " · manifestAgeMs=" + manifestAge
                                + " · " + timelineSnapshot() + " · " + audioPipelineSnapshot());
                liveStallRecoveryDisabled = true;
            }
            return;
        }

        if (liveStallRecoveryDisabled) return;

        if (liveStallRecoveryStage == 0) {
            if (lastLiveStallRecoveryElapsedMs > 0L
                    && now - lastLiveStallRecoveryElapsedMs < LIVE_RECOVERY_COOLDOWN_MS) return;

            liveStallRecoveryStage = 1;
            liveStallRecoveryStartedElapsedMs = now;
            lastLiveStallRecoveryElapsedMs = now;
            audioPositionAdvancingLogged = false;
            logDiagnostic("LIVE_STALL_DETECTED",
                    "live position frozen while audio segments and manifest continue · audioAgeMs=" + audioAge
                            + " · manifestAgeMs=" + manifestAge
                            + " · " + playbackSnapshot() + " · " + timelineSnapshot()
                            + " · " + audioPipelineSnapshot());
            try {
                player.seekToDefaultPosition();
                player.play();
                updateNotification();
                logDiagnostic("LIVE_STALL_RECOVERY_SEEK",
                        "stage=1 · seekToDefaultPosition on the existing live item · "
                                + playbackSnapshot() + " · " + timelineSnapshot()
                                + " · " + audioPipelineSnapshot());
            } catch (Exception error) {
                logDiagnostic("LIVE_STALL_RECOVERY_SEEK_ERROR",
                        error.getClass().getSimpleName() + ": " + String.valueOf(error.getMessage()));
                liveStallRecoveryStage = 2;
                liveStallRecoveryStartedElapsedMs = now - LIVE_RECOVERY_SEEK_TIMEOUT_MS;
            }
            return;
        }

        if (liveStallRecoveryStage == 1
                && now - liveStallRecoveryStartedElapsedMs >= LIVE_RECOVERY_SEEK_TIMEOUT_MS) {
            liveStallRecoveryStage = 2;
            liveStallRecoveryStartedElapsedMs = now;
            audioPositionAdvancingLogged = false;
            logDiagnostic("LIVE_STALL_RECOVERY_REPREPARE",
                    "stage=2 · live-edge seek did not restore position; re-prepare same MediaSource"
                            + " · " + playbackSnapshot() + " · " + timelineSnapshot()
                            + " · " + audioPipelineSnapshot());
            try {
                // ExoPlayer keeps the current playlist on stop(); prepare() rebuilds its
                // renderers/loaders without resolving a different stream or CDN URL.
                player.stop();
                player.seekToDefaultPosition();
                player.prepare();
                player.play();
                updateNotification();
            } catch (Exception error) {
                liveStallRecoveryDisabled = true;
                liveStallRecoveryStage = 0;
                logDiagnostic("LIVE_STALL_RECOVERY_REPREPARE_ERROR",
                        error.getClass().getSimpleName() + ": " + String.valueOf(error.getMessage())
                                + " · " + playbackSnapshot());
            }
            return;
        }

        if (liveStallRecoveryStage == 2
                && now - liveStallRecoveryStartedElapsedMs >= LIVE_RECOVERY_REPREPARE_TIMEOUT_MS) {
            liveStallRecoveryDisabled = true;
            liveStallRecoveryStage = 0;
            logDiagnostic("LIVE_STALL_RECOVERY_FAILED",
                    "position did not resume after seek and same-source re-prepare; automatic recovery disabled for this play request"
                            + " · " + playbackSnapshot() + " · " + timelineSnapshot()
                            + " · " + audioPipelineSnapshot());
        }
    }

    private String timelineSnapshot() {
        try {
            Timeline timeline = player.getCurrentTimeline();
            int index = player.getCurrentMediaItemIndex();
            if (timeline.isEmpty() || index < 0 || index >= timeline.getWindowCount())
                return "timelineEmpty · positionMs=" + player.getCurrentPosition();
            Timeline.Window window = timeline.getWindow(index, new Timeline.Window());
            long pos = player.getCurrentPosition();
            long absolute = window.windowStartTimeMs == C.TIME_UNSET ? C.TIME_UNSET : window.windowStartTimeMs + pos;
            return "isLive=" + window.isLive() + " · isDynamic=" + window.isDynamic
                    + " · windowStartTimeMs=" + window.windowStartTimeMs
                    + " · presentationStartTimeMs=" + window.presentationStartTimeMs
                    + " · elapsedRealtimeEpochOffsetMs=" + window.elapsedRealtimeEpochOffsetMs
                    + " · positionMs=" + pos + " · absolutePositionMs=" + absolute
                    + " · liveOffsetMs=" + player.getCurrentLiveOffset()
                    + " · bufferedMs=" + player.getBufferedPosition();
        } catch (Exception e) { return "timelineError=" + e.getClass().getSimpleName(); }
    }

    private void registerAudioDeviceDiagnostics() {
        audioManager = (AudioManager) getSystemService(AUDIO_SERVICE);
        if (audioManager == null) return;
        if (Build.VERSION.SDK_INT >= 23) {
            audioDeviceCallback = new AudioDeviceCallback() {
                @Override public void onAudioDevicesAdded(AudioDeviceInfo[] devices) {
                    logDiagnostic("AUDIO_DEVICES_ADDED", audioDeviceSnapshot());
                }
                @Override public void onAudioDevicesRemoved(AudioDeviceInfo[] devices) {
                    logDiagnostic("AUDIO_DEVICES_REMOVED", audioDeviceSnapshot());
                }
            };
            audioManager.registerAudioDeviceCallback(audioDeviceCallback, handler);
        }
        logDiagnostic("AUDIO_ROUTE", audioDeviceSnapshot());
    }

    private String audioDeviceSnapshot() {
        if (audioManager == null) return "AudioManager=null";
        StringBuilder result = new StringBuilder("musicActive=").append(audioManager.isMusicActive())
                .append(" · audioMode=").append(audioManager.getMode())
                .append(" · musicVolume=").append(audioManager.getStreamVolume(AudioManager.STREAM_MUSIC))
                .append("/").append(audioManager.getStreamMaxVolume(AudioManager.STREAM_MUSIC))
                .append(" · musicMuted=").append(audioManager.isStreamMute(AudioManager.STREAM_MUSIC));
        if (Build.VERSION.SDK_INT >= 23) {
            AudioDeviceInfo[] devices = audioManager.getDevices(AudioManager.GET_DEVICES_OUTPUTS);
            result.append(" · outputs=[");
            for (int i=0; i<devices.length; i++) {
                if (i>0) result.append(";");
                AudioDeviceInfo d = devices[i];
                result.append("type=").append(d.getType()).append("#id=").append(d.getId())
                        .append(",sink=").append(d.isSink())
                        .append(",rates=").append(java.util.Arrays.toString(d.getSampleRates()))
                        .append(",channels=").append(java.util.Arrays.toString(d.getChannelCounts()))
                        .append(",encodings=").append(java.util.Arrays.toString(d.getEncodings()));
            }
            result.append("]");
        }
        return result.toString();
    }

    private String analyticsEventTimeSnapshot(AnalyticsListener.EventTime eventTime) {
        if (eventTime == null) return "analyticsEventTime=null";
        return "eventRealtimeMs=" + eventTime.realtimeMs
                + " · eventPositionMs=" + eventTime.eventPlaybackPositionMs
                + " · currentPlaybackPositionMs=" + eventTime.currentPlaybackPositionMs
                + " · totalBufferedDurationMs=" + eventTime.totalBufferedDurationMs
                + " · eventWindowIndex=" + eventTime.windowIndex
                + " · currentWindowIndex=" + eventTime.currentWindowIndex;
    }

    private String audioTrackConfigSnapshot(AudioSink.AudioTrackConfig config) {
        if (config == null) return "AudioTrackConfig=null";
        return "encoding=" + config.encoding + " · sampleRate=" + config.sampleRate
                + " · channelConfig=" + config.channelConfig + " · bufferSize=" + config.bufferSize
                + " · tunneling=" + config.tunneling + " · offload=" + config.offload;
    }

    private String decoderCountersSnapshot(DecoderCounters counters) {
        if (counters == null) return "decoderCounters=null";
        try {
            counters.ensureUpdated();
        } catch (Exception ignored) { }
        StringBuilder result = new StringBuilder("decoderCounters{");
        String[] names = {"decoderInitCount", "decoderReleaseCount", "queuedInputBufferCount",
                "skippedInputBufferCount", "renderedOutputBufferCount", "skippedOutputBufferCount",
                "droppedBufferCount", "maxConsecutiveDroppedBufferCount", "droppedToKeyframeCount"};
        boolean added = false;
        for (String name : names) {
            try {
                java.lang.reflect.Field field = counters.getClass().getField(name);
                Object value = field.get(counters);
                if (added) result.append(",");
                result.append(name).append("=").append(value);
                added = true;
            } catch (Exception ignored) { }
        }
        if (!added) result.append("fieldsUnavailable");
        return result.append("}").toString();
    }

    private String audioPipelineSnapshot() {
        long now = SystemClock.elapsedRealtime();
        long decoderAge = lastAudioDecoderInitializedElapsedMs <= 0L
                ? -1L : now - lastAudioDecoderInitializedElapsedMs;
        long trackInitAge = lastAudioTrackInitializedElapsedMs <= 0L
                ? -1L : now - lastAudioTrackInitializedElapsedMs;
        long trackReleaseAge = lastAudioTrackReleasedElapsedMs <= 0L
                ? -1L : now - lastAudioTrackReleasedElapsedMs;
        long positionAdvancingAge = lastAudioPositionAdvancingElapsedMs <= 0L
                ? -1L : now - lastAudioPositionAdvancingElapsedMs;
        if (activeAudioDecoderCounters != null) {
            lastDecoderCountersSnapshot = decoderCountersSnapshot(activeAudioDecoderCounters);
        }
        String trackState = audioTrackReportedActive ? "ACTIVE" : "NO_ACTIVE_TRACK_REPORTED";
        String underrunAge = lastAudioUnderrunElapsedMs <= 0L
                ? "none" : String.valueOf(now - lastAudioUnderrunElapsedMs);
        return "rendererEnabled=" + audioRendererEnabled
                + " · decoder=" + lastAudioDecoderName
                + " · decoderInitDurationMs=" + lastAudioDecoderInitDurationMs
                + " · decoderAgeMs=" + decoderAge
                + " · audioSessionId=" + lastAudioSessionId
                + " · audioTrackState=" + trackState
                + " · activeAudioTrackInstance=" + activeAudioTrackInstance
                + " · lastReleasedAudioTrackInstance=" + lastReleasedAudioTrackInstance
                + " · audioTrackLifecycleSequence=" + audioTrackLifecycleSequence
                + " · audioTrackInitAgeMs=" + trackInitAge
                + " · audioTrackReleaseAgeMs=" + trackReleaseAge
                + " · audioTrackConfig={" + lastAudioTrackConfig + "}"
                + " · audioPositionAdvancingAfterTrackRelease=" + audioPositionAdvancingAfterTrackRelease
                + " · audioPositionAdvancingAgeMs=" + positionAdvancingAge
                + " · audioUnderrunCount=" + audioUnderrunCount
                + " · lastAudioUnderrunAgeMs=" + underrunAge
                + " · lastAudioUnderrunBufferMs=" + lastAudioUnderrunBufferSizeMs
                + " · lastAudioUnderrunElapsedSinceFeedMs=" + lastAudioUnderrunElapsedSinceLastFeedMs
                + " · inputFormat={" + lastAudioInputFormat + "}"
                + " · positionAdvancingCount=" + audioPositionAdvancingCount
                + " · decoderCounters={" + lastDecoderCountersSnapshot + "}"
                + " · " + audioDeviceSnapshot();
    }

    private String deviceDiagnosticSnapshot() {
        return "deviceModel=" + Build.MODEL + " · manufacturer=" + Build.MANUFACTURER
                + " · device=" + Build.DEVICE + " · androidSdk=" + Build.VERSION.SDK_INT
                + " · androidRelease=" + Build.VERSION.RELEASE
                + " · timezone=" + java.util.TimeZone.getDefault().getID()
                + " · appProcess=" + android.os.Process.myPid();
    }

    private String playbackSnapshot() {
        if (player == null) return "player=null";
        return "source=" + currentSourceName + " · generation=" + streamGeneration
                + " · urlHost=" + safeHost(currentUrl)
                + " · state=" + playbackStateName(player.getPlaybackState())
                + " · isPlaying=" + player.isPlaying()
                + " · playWhenReady=" + player.getPlayWhenReady()
                + " · mediaItemCount=" + player.getMediaItemCount()
                + " · currentMediaItemIndex=" + player.getCurrentMediaItemIndex()
                + " · durationMs=" + player.getDuration()
                + " · positionMs=" + player.getCurrentPosition()
                + " · bufferedMs=" + player.getBufferedPosition()
                + " · isCurrentMediaItemLive=" + player.isCurrentMediaItemLive()
                + " · isCurrentMediaItemDynamic=" + player.isCurrentMediaItemDynamic();
    }

    private static String safeHost(String rawUrl) {
        try { return new URL(rawUrl).getHost(); }
        catch (Exception ignored) { return "?"; }
    }

    private static String playbackStateName(int state) {
        if (state == Player.STATE_IDLE) return "IDLE";
        if (state == Player.STATE_BUFFERING) return "BUFFERING";
        if (state == Player.STATE_READY) return "READY";
        if (state == Player.STATE_ENDED) return "ENDED";
        return "UNKNOWN(" + state + ")";
    }

    private void logLoadEvent(String stage, LoadEventInfo info, MediaLoadData data, Throwable error) {
        int trackType = data == null ? C.TRACK_TYPE_UNKNOWN : data.trackType;
        int dataType = data == null ? -1 : data.dataType;
        boolean audioTrack = trackType == C.TRACK_TYPE_AUDIO;
        boolean manifest = dataType == C.DATA_TYPE_MANIFEST;
        boolean media = dataType == C.DATA_TYPE_MEDIA;
        if (!audioTrack && !manifest && !(media && !currentIsMp3)) return;

        String mime = data == null || data.trackFormat == null
                ? "?" : String.valueOf(data.trackFormat.sampleMimeType);
        String formatId = data == null || data.trackFormat == null
                ? "?" : String.valueOf(data.trackFormat.id);
        int bitrate = data == null || data.trackFormat == null
                ? -1 : data.trackFormat.bitrate;
        String host = info == null || info.uri == null || info.uri.getHost() == null
                ? "?" : info.uri.getHost();
        StringBuilder detail = new StringBuilder("host=").append(host)
                .append(" · dataType=").append(dataType)
                .append(" · trackType=").append(trackType)
                .append(" · mime=").append(mime)
                .append(" · format=").append(formatId)
                .append(" · bitrate=").append(bitrate)
                .append(" · mediaStartMs=").append(data == null ? C.TIME_UNSET : data.mediaStartTimeMs)
                .append(" · mediaEndMs=").append(data == null ? C.TIME_UNSET : data.mediaEndTimeMs)
                .append(" · bytes=").append(info == null ? -1 : info.bytesLoaded)
                .append(" · loadMs=").append(info == null ? -1 : info.loadDurationMs);
        if (error != null) detail.append(" · error=").append(describeLoadError(error));
        logDiagnostic(stage, detail.toString());
    }

    private static String describeLoadError(Throwable error) {
        StringBuilder result = new StringBuilder();
        Throwable cause = error;
        int depth = 0;
        while (cause != null && depth++ < 5) {
            if (result.length() > 0) result.append(" <- ");
            result.append(cause.getClass().getSimpleName());
            if (cause instanceof HttpDataSource.InvalidResponseCodeException) {
                result.append("(HTTP ").append(((HttpDataSource.InvalidResponseCodeException) cause).responseCode).append(")");
            }
            String message = cause.getMessage();
            if (message != null && !message.isEmpty()) {
                result.append(": ").append(message.length() > 180 ? message.substring(0, 180) : message);
            }
            cause = cause.getCause();
        }
        return result.toString();
    }

    private void logDiagnostic(String stage, String details) {
        String stamp = new SimpleDateFormat("yyyy-MM-dd HH:mm:ss.SSS", Locale.ROOT).format(new Date());
        long elapsed = SystemClock.elapsedRealtime();
        long seq;
        synchronized (playbackDiagnosticLog) { seq = ++diagnosticEventSequence; }
        String line = stamp + " | elapsedMs=" + elapsed + " | event#" + seq + " | source=" + currentSourceName
                + " | generation=" + streamGeneration + " | " + stage + " | "
                + (details == null ? "" : details.replace('\n', ' ').replace('\r', ' ')) + "\n";
        synchronized (playbackDiagnosticLog) {
            playbackDiagnosticLog.append(line);
            if (playbackDiagnosticLog.length() > MAX_DIAGNOSTIC_CHARS) {
                int trimTo = playbackDiagnosticLog.length() - MAX_DIAGNOSTIC_CHARS;
                int newline = playbackDiagnosticLog.indexOf("\n", trimTo);
                playbackDiagnosticLog.delete(0, newline >= 0 ? newline + 1 : trimTo);
            }
        }
        Handler io = diagnosticIoHandler;
        if (io != null) io.post(() -> appendDiagnosticFile(line));
        PlaybackStateListener target = listener;
        if (target != null) handler.post(() -> {
            if (listener == target) target.onPlaybackDiagnostic(stage, details == null ? "" : details);
        });
    }

    private void appendDiagnosticFile(String line) {
        try {
            File file = new File(getFilesDir(), DIAGNOSTIC_FILE);
            byte[] incoming = line.getBytes(StandardCharsets.UTF_8);
            if (file.exists() && file.length() + incoming.length > MAX_DIAGNOSTIC_FILE_BYTES) {
                ByteArrayOutputStream existing = new ByteArrayOutputStream();
                try (FileInputStream input = new FileInputStream(file)) {
                    byte[] buffer = new byte[8192];
                    int read;
                    while ((read = input.read(buffer)) != -1) existing.write(buffer, 0, read);
                }
                byte[] all = existing.toByteArray();
                int keepFrom = Math.max(0, all.length - (int) (MAX_DIAGNOSTIC_FILE_BYTES * 3L / 4L));
                while (keepFrom < all.length && all[keepFrom] != (byte) '\n') keepFrom++;
                if (keepFrom < all.length) keepFrom++;
                try (FileOutputStream output = new FileOutputStream(file, false)) {
                    output.write(all, keepFrom, all.length - keepFrom);
                    output.flush();
                }
            }
            try (FileOutputStream output = openFileOutput(DIAGNOSTIC_FILE, MODE_APPEND)) {
                output.write(incoming);
                output.flush();
            }
        } catch (Exception ignored) { }
    }

    private void loadPlaybackDiagnosticFile() {
        File file = new File(getFilesDir(), DIAGNOSTIC_FILE);
        if (!file.exists() || file.length() <= 0L || file.length() > MAX_DIAGNOSTIC_FILE_BYTES) return;
        try (FileInputStream input = new FileInputStream(file);
             ByteArrayOutputStream output = new ByteArrayOutputStream()) {
            byte[] buffer = new byte[4096];
            int read;
            while ((read = input.read(buffer)) != -1) output.write(buffer, 0, read);
            String existing = new String(output.toByteArray(), StandardCharsets.UTF_8);
            synchronized (playbackDiagnosticLog) {
                playbackDiagnosticLog.append(existing);
                if (playbackDiagnosticLog.length() > MAX_DIAGNOSTIC_CHARS) {
                    int trimTo = playbackDiagnosticLog.length() - MAX_DIAGNOSTIC_CHARS;
                    int newline = playbackDiagnosticLog.indexOf("\n", trimTo);
                    playbackDiagnosticLog.delete(0, newline >= 0 ? newline + 1 : trimTo);
                }
            }
        } catch (Exception ignored) { }
    }

    /**
     * Reads only the small HLS manifest. If it exposes a distinct AUDIO rendition
     * or an audio-only variant, return that playlist; otherwise use the original.
     */
    private static final class DashAudioResolution {
        final String url;
        final String status;
        DashAudioResolution(String url, String status) { this.url = url; this.status = status; }
    }

    private DashAudioResolution resolveDashAudioCandidates() {
        if (currentDashCandidateUrls == null || currentDashCandidateUrls.isEmpty()) {
            return new DashAudioResolution(null, currentSourceName + " не объявил DASH/MPD в ответе LIVE API");
        }
        int checked = 0;
        String firstReason = "отдельное аудиопредставление не найдено";
        for (String manifestUrl : currentDashCandidateUrls) {
            if (checked >= 4) break;
            checked++;
            HttpURLConnection connection = null;
            try {
                connection = (HttpURLConnection) new URL(manifestUrl).openConnection();
                connection.setInstanceFollowRedirects(true);
                connection.setConnectTimeout(7000);
                connection.setReadTimeout(7000);
                connection.setRequestProperty("User-Agent", USER_AGENT);
                connection.setRequestProperty("Referer", currentReferer);
                String origin = currentReferer.startsWith("https://rutube.ru")
                        ? "https://rutube.ru"
                        : (currentReferer.toLowerCase(Locale.ROOT).contains("youtube.com")
                                ? "https://www.youtube.com" : "https://vkvideo.ru");
                connection.setRequestProperty("Origin", origin);
                connection.setRequestProperty("Accept", "application/dash+xml,application/xml,text/xml,*/*");
                connection.setRequestProperty("Accept-Encoding", "identity");
                int code = connection.getResponseCode();
                if (code < 200 || code >= 300) {
                    firstReason = "HTTP " + code;
                    continue;
                }
                ByteArrayOutputStream output = new ByteArrayOutputStream();
                try (InputStream input = connection.getInputStream()) {
                    byte[] buffer = new byte[8192];
                    int read;
                    int total = 0;
                    while ((read = input.read(buffer)) != -1) {
                        total += read;
                        if (total > 1024 * 1024) throw new IllegalStateException("MPD exceeds 1 MB");
                        output.write(buffer, 0, read);
                    }
                }
                String manifest = new String(output.toByteArray(), StandardCharsets.UTF_8);
                if (!manifest.contains("<MPD") && !manifest.contains(":MPD")) {
                    firstReason = "ответ не является MPD";
                    continue;
                }
                if (hasSeparateDashAudio(manifest)) {
                    return new DashAudioResolution(manifestUrl,
                            "Найдено DASH/MPD с отдельным аудиопредставлением (" + checked + " проверено)");
                }
                firstReason = "MPD загружен, но отдельный AdaptationSet audio отсутствует";
            } catch (Exception error) {
                firstReason = error.getClass().getSimpleName();
            } finally {
                if (connection != null) connection.disconnect();
            }
        }
        return new DashAudioResolution(null, "Проверено DASH/MPD: " + checked + " · " + firstReason);
    }

    private static boolean hasSeparateDashAudio(String manifest) {
        if (manifest == null || manifest.isEmpty()) return false;
        java.util.regex.Pattern setPattern = java.util.regex.Pattern.compile(
                "(?is)<(?:[A-Za-z0-9_]+:)?AdaptationSet\\b([^>]*)>(.*?)</(?:[A-Za-z0-9_]+:)?AdaptationSet\\s*>");
        java.util.regex.Matcher matcher = setPattern.matcher(manifest);
        while (matcher.find()) {
            String attributes = matcher.group(1) == null ? "" : matcher.group(1);
            String inner = matcher.group(2) == null ? "" : matcher.group(2);
            String mime = xmlAttribute(attributes, "mimeType");
            String contentType = xmlAttribute(attributes, "contentType");
            if ((mime != null && mime.toLowerCase(Locale.ROOT).startsWith("audio/"))
                    || (contentType != null && contentType.equalsIgnoreCase("audio"))) return true;
            java.util.regex.Matcher representation = java.util.regex.Pattern.compile(
                    "(?is)<(?:[A-Za-z0-9_]+:)?Representation\\b([^>]*)>").matcher(inner);
            while (representation.find()) {
                String repMime = xmlAttribute(representation.group(1), "mimeType");
                String codecs = xmlAttribute(representation.group(1), "codecs");
                if ((repMime != null && repMime.toLowerCase(Locale.ROOT).startsWith("audio/"))
                        || isAudioOnlyCodecList(codecs)) return true;
            }
        }
        return false;
    }

    private static String xmlAttribute(String attributes, String name) {
        java.util.regex.Matcher matcher = java.util.regex.Pattern.compile(
                "(?i)\\b" + java.util.regex.Pattern.quote(name) + "\\s*=\\s*['\\\"]([^'\\\"]+)['\\\"]").matcher(attributes);
        return matcher.find() ? matcher.group(1) : null;
    }

    private AudioPlaylistResolution resolveAudioOnlyPlaylists(String primaryUrl) {
        LinkedHashSet<String> candidates = new LinkedHashSet<>();
        if (currentCandidateUrls != null) {
            for (String candidate : currentCandidateUrls) {
                if (candidates.size() >= 8) break;
                if (isAllowedStream(candidate, false)) candidates.add(candidate);
            }
        }
        if (isAllowedStream(primaryUrl, false)) candidates.add(primaryUrl);
        if (candidates.isEmpty()) candidates.add(primaryUrl);

        int checked = 0;
        String firstFailure = null;
        for (String candidate : candidates) {
            checked++;
            AudioPlaylistResolution result = resolveAudioOnlyPlaylistCandidate(candidate);
            if (result.url != null && !result.url.isEmpty()) {
                return new AudioPlaylistResolution(result.url, candidate,
                        "Проверено " + checked + " из " + candidates.size() + " HLS-вариантов: " + result.status);
            }
            if (firstFailure == null) firstFailure = result.status;
        }
        String detail = firstFailure == null ? "не удалось прочитать манифесты" : firstFailure;
        return new AudioPlaylistResolution(null, primaryUrl,
                "Проверено " + checked + " HLS-вариант(ов); отдельный аудиопоток не найден (" + detail + ")");
    }

    private AudioPlaylistResolution resolveAudioOnlyPlaylistCandidate(String manifestUrl) {
        HttpURLConnection connection = null;
        try {
            URL url = new URL(manifestUrl);
            connection = (HttpURLConnection) url.openConnection();
            connection.setInstanceFollowRedirects(true);
            connection.setConnectTimeout(7000);
            connection.setReadTimeout(7000);
            connection.setRequestProperty("User-Agent", USER_AGENT);
            connection.setRequestProperty("Referer", currentReferer);
            connection.setRequestProperty("Origin", currentReferer.startsWith("https://rutube.ru")
                    ? "https://rutube.ru"
                    : (currentReferer.startsWith("https://radiokp.ru") ? "https://radiokp.ru"
                    : (isYouTubeSource() ? "https://www.youtube.com" : "https://vkvideo.ru")));
            connection.setRequestProperty("Accept", "application/vnd.apple.mpegurl,application/x-mpegURL,*/*");
            connection.setRequestProperty("Accept-Encoding", "identity");
            if (currentCookie != null && !currentCookie.isEmpty()) connection.setRequestProperty("Cookie", currentCookie);

            int responseCode = connection.getResponseCode();
            if (responseCode < 200 || responseCode >= 300) {
                return new AudioPlaylistResolution(null, "Не удалось проверить HLS: HTTP " + responseCode);
            }

            ByteArrayOutputStream output = new ByteArrayOutputStream();
            try (InputStream input = connection.getInputStream()) {
                byte[] buffer = new byte[8192];
                int read;
                int total = 0;
                while ((read = input.read(buffer)) != -1) {
                    total += read;
                    if (total > 512 * 1024) {
                        return new AudioPlaylistResolution(null, "HLS-манифест превышает лимит проверки 512 КБ");
                    }
                    output.write(buffer, 0, read);
                }
            }
            String manifest = new String(output.toByteArray(), StandardCharsets.UTF_8);
            if (!manifest.trim().startsWith("#EXTM3U")) {
                return new AudioPlaylistResolution(null, "Ответ сервера не является HLS-манифестом");
            }
            return findAudioOnlyPlaylistUrl(connection.getURL().toExternalForm(), manifest);
        } catch (Exception error) {
            return new AudioPlaylistResolution(null,
                    "Не удалось проверить HLS-манифест (" + error.getClass().getSimpleName() + ")");
        } finally {
            if (connection != null) connection.disconnect();
        }
    }

    private AudioPlaylistResolution findAudioOnlyPlaylistUrl(String baseUrl, String manifest) {
        if (manifest == null || !manifest.contains("#EXTM3U")) {
            return new AudioPlaylistResolution(null, "Некорректный HLS-манифест");
        }
        String[] lines = manifest.replace("\r", "").split("\n");
        java.util.HashSet<String> referencedAudioGroups = new java.util.HashSet<>();

        for (String rawLine : lines) {
            String line = rawLine.trim();
            if (line.startsWith("#EXT-X-STREAM-INF:")) {
                Map<String, String> attrs = parseHlsAttributes(line);
                String group = attrs.get("AUDIO");
                if (group != null && !group.isEmpty()) referencedAudioGroups.add(group);
            }
        }

        ArrayList<Map<String, String>> audioRenditions = new ArrayList<>();
        ArrayList<Integer> audioRenditionBitrates = new ArrayList<>();
        for (String rawLine : lines) {
            String line = rawLine.trim();
            if (!line.startsWith("#EXT-X-MEDIA:")) continue;
            Map<String, String> attrs = parseHlsAttributes(line);
            if (!"AUDIO".equalsIgnoreCase(attrs.get("TYPE"))) continue;
            String group = attrs.get("GROUP-ID");
            String uri = attrs.get("URI");
            if (uri == null || uri.isEmpty() || group == null || !referencedAudioGroups.contains(group)) continue;
            int declaredBitrate = parseBandwidth(attrs.get("AVERAGE-BANDWIDTH"));
            if (declaredBitrate <= 0) declaredBitrate = parseBandwidth(attrs.get("BANDWIDTH"));
            if (declaredBitrate <= 0) declaredBitrate = parseBandwidth(attrs.get("BITRATE"));
            if (declaredBitrate <= 0) declaredBitrate = parseBandwidth(attrs.get("AVERAGE-BITRATE"));
            if (declaredBitrate <= 0) declaredBitrate = parseAudioBitrateFromName(attrs.get("NAME"));
            audioRenditions.add(attrs);
            audioRenditionBitrates.add(declaredBitrate);
        }

        String selectedAudioUri = null;
        String selectedAudioDescription = "";
        int selectedAudioBitrate = -1;
        int requestedAudioBitrate = maxAudioBitrateKbps <= 0
                ? Integer.MAX_VALUE : maxAudioBitrateKbps * 1000;
        int bestAudioUnderLimit = -1;
        int lowestDeclaredAudio = Integer.MAX_VALUE;
        int lowestDeclaredAudioIndex = -1;
        int fallbackAudioScore = Integer.MIN_VALUE;
        int fallbackAudioIndex = -1;
        for (int i = 0; i < audioRenditions.size(); i++) {
            Map<String, String> attrs = audioRenditions.get(i);
            int bitrate = audioRenditionBitrates.get(i);
            if (bitrate > 0) {
                if (bitrate < lowestDeclaredAudio) {
                    lowestDeclaredAudio = bitrate;
                    lowestDeclaredAudioIndex = i;
                }
                if (bitrate <= requestedAudioBitrate && bitrate > bestAudioUnderLimit) {
                    bestAudioUnderLimit = bitrate;
                    selectedAudioUri = attrs.get("URI");
                    selectedAudioBitrate = bitrate;
                    selectedAudioDescription = attrs.get("NAME");
                }
            }

            String language = attrs.get("LANGUAGE");
            int score = 0;
            if (language != null && (language.toLowerCase(Locale.ROOT).startsWith("ru")
                    || language.toLowerCase(Locale.ROOT).startsWith("rus"))) score += 100;
            if ("YES".equalsIgnoreCase(attrs.get("DEFAULT"))) score += 20;
            if ("YES".equalsIgnoreCase(attrs.get("AUTOSELECT"))) score += 10;
            if (score > fallbackAudioScore) {
                fallbackAudioScore = score;
                fallbackAudioIndex = i;
            }
        }

        String audioQualityDescription;
        if (selectedAudioUri != null) {
            audioQualityDescription = "выбран HLS audio rendition "
                    + (selectedAudioDescription == null ? "" : selectedAudioDescription)
                    + " · declared bitrate=" + (selectedAudioBitrate / 1000) + "kbps";
        } else if (lowestDeclaredAudioIndex >= 0) {
            Map<String, String> lowest = audioRenditions.get(lowestDeclaredAudioIndex);
            selectedAudioUri = lowest.get("URI");
            selectedAudioDescription = lowest.get("NAME");
            selectedAudioBitrate = lowestDeclaredAudio;
            audioQualityDescription = "No HLS audio rendition is under the requested limit; selected lowest available "
                    + (selectedAudioBitrate / 1000) + "kbps rendition "
                    + (selectedAudioDescription == null ? "" : selectedAudioDescription);
        } else if (fallbackAudioIndex >= 0) {
            Map<String, String> fallback = audioRenditions.get(fallbackAudioIndex);
            selectedAudioUri = fallback.get("URI");
            selectedAudioDescription = fallback.get("NAME");
            audioQualityDescription = "HLS audio renditions=" + audioRenditions.size()
                    + " · bitrate not declared by manifest; selected default/ru rendition "
                    + (selectedAudioDescription == null ? "" : selectedAudioDescription)
                    + " · quality limit " + (maxAudioBitrateKbps <= 0 ? "auto" : maxAudioBitrateKbps + "kbps")
                    + " cannot be applied to this fixed HLS audio playlist";
        } else {
            audioQualityDescription = "";
        }
        if (selectedAudioUri != null) {
            String resolved = resolveSafePlaylistUri(baseUrl, selectedAudioUri);
            if (resolved != null) {
                return new AudioPlaylistResolution(resolved, "Используется отдельная аудиодорожка HLS (EXT-X-MEDIA) · "
                        + audioQualityDescription);
            }
            return new AudioPlaylistResolution(null, "HLS объявляет отдельную аудиодорожку, но её URL не прошёл проверку");
        }

        String bestUnderLimit = null;
        int bestUnderLimitBandwidth = -1;
        String lowestAudioVariant = null;
        int lowestAudioBandwidth = Integer.MAX_VALUE;
        String pendingVariantLine = null;
        int requestedBandwidth = maxAudioBitrateKbps <= 0
                ? Integer.MAX_VALUE : maxAudioBitrateKbps * 1000;

        for (String rawLine : lines) {
            String line = rawLine.trim();
            if (line.startsWith("#EXT-X-STREAM-INF:")) {
                pendingVariantLine = line;
            } else if (pendingVariantLine != null && !line.isEmpty() && !line.startsWith("#")) {
                Map<String, String> attrs = parseHlsAttributes(pendingVariantLine);
                if (isAudioOnlyCodecList(attrs.get("CODECS"))) {
                    int bandwidth = parseBandwidth(attrs.get("AVERAGE-BANDWIDTH"));
                    if (bandwidth <= 0) bandwidth = parseBandwidth(attrs.get("BANDWIDTH"));
                    if (bandwidth <= 0) bandwidth = 1;
                    if (bandwidth < lowestAudioBandwidth) {
                        lowestAudioBandwidth = bandwidth;
                        lowestAudioVariant = line;
                    }
                    if (bandwidth <= requestedBandwidth && bandwidth > bestUnderLimitBandwidth) {
                        bestUnderLimitBandwidth = bandwidth;
                        bestUnderLimit = line;
                    }
                }
                pendingVariantLine = null;
            }
        }

        String selectedVariant = bestUnderLimit != null ? bestUnderLimit : lowestAudioVariant;
        if (selectedVariant != null) {
            String resolved = resolveSafePlaylistUri(baseUrl, selectedVariant);
            if (resolved != null) {
                return new AudioPlaylistResolution(resolved, "Используется отдельный аудио-only вариант HLS (без видеокодека)");
            }
            return new AudioPlaylistResolution(null, "Аудио-only вариант найден, но его URL не прошёл проверку");
        }

        // If no dedicated audio rendition exists, lock playback to the
        // lowest-bandwidth combined A/V child playlist. Passing the master
        // playlist to ExoPlayer would allow adaptive selection of much higher
        // video qualities even though the app is audio-only.
        if (isYouTubeSource()) {
            return new AudioPlaylistResolution(null,
                    "YouTube HLS не объявил отдельный AUDIO rendition; совмещённый A/V fallback запрещён");
        }

        AudioPlaylistResolution lowBandwidth = findLowestBandwidthVariant(baseUrl, lines);
        if (lowBandwidth != null && lowBandwidth.url != null) return lowBandwidth;

        return new AudioPlaylistResolution(null,
                "Отдельная аудиодорожка или аудио-only вариант не объявлены; используется исходный HLS");
    }


    /**
     * Last-resort traffic reduction for HLS sources: select the child playlist
     * with the smallest declared average/peak bandwidth. This remains a
     * combined audio+video stream; it is not audio-only.
     */
    private AudioPlaylistResolution findLowestBandwidthVariant(String baseUrl, String[] lines) {
        String pendingVariantLine = null;
        String lowestUri = null;
        int lowestBandwidth = Integer.MAX_VALUE;
        String lowestResolution = null;
        String lowestCodecs = null;
        int variantsSeen = 0;

        for (String rawLine : lines) {
            String line = rawLine.trim();
            if (line.startsWith("#EXT-X-STREAM-INF:")) {
                pendingVariantLine = line;
                continue;
            }
            if (pendingVariantLine == null || line.isEmpty() || line.startsWith("#")) continue;

            Map<String, String> attrs = parseHlsAttributes(pendingVariantLine);
            int bandwidth = parseBandwidth(attrs.get("AVERAGE-BANDWIDTH"));
            if (bandwidth <= 0) bandwidth = parseBandwidth(attrs.get("BANDWIDTH"));
            variantsSeen++;

            String codecs = attrs.get("CODECS");
            // When CODECS is present, require an audio codec. This excludes
            // entries that explicitly advertise only a video representation.
            boolean hasAudio = hasAudioCodec(codecs);
            if (codecs != null && !codecs.trim().isEmpty() && !hasAudio) {
                pendingVariantLine = null;
                continue;
            }

            if (bandwidth > 0 && bandwidth < lowestBandwidth) {
                String resolved = resolveSafePlaylistUri(baseUrl, line);
                if (resolved != null) {
                    lowestBandwidth = bandwidth;
                    lowestUri = resolved;
                    lowestResolution = attrs.get("RESOLUTION");
                    lowestCodecs = codecs;
                }
            }
            pendingVariantLine = null;
        }

        if (lowestUri == null) return null;
        StringBuilder status = new StringBuilder("Используется самый низкобитрейтный HLS-вариант");
        status.append(" (").append(lowestBandwidth / 1000).append(" кбит/с");
        if (lowestResolution != null && !lowestResolution.isEmpty()) status.append(", ").append(lowestResolution);
        if (lowestCodecs != null && !lowestCodecs.isEmpty()) status.append(", ").append(lowestCodecs);
        status.append(" из ").append(variantsSeen).append(" вариантов; видео остаётся в потоке)");
        return new AudioPlaylistResolution(lowestUri, status.toString());
    }

    private static int parseAudioBitrateFromName(String name) {
        if (name == null || name.trim().isEmpty()) return -1;
        java.util.regex.Matcher matcher = java.util.regex.Pattern.compile(
                "(?i)(\\d{2,4})\\s*(?:kbit(?:/s)?|kbps|кбит(?:/с)?)").matcher(name);
        if (!matcher.find()) return -1;
        try { return Integer.parseInt(matcher.group(1)) * 1000; }
        catch (NumberFormatException ignored) { return -1; }
    }

    private static boolean hasAudioCodec(String codecs) {
        if (codecs == null || codecs.trim().isEmpty()) return false;
        for (String raw : codecs.toLowerCase(Locale.ROOT).split(",")) {
            String codec = raw.trim();
            if (codec.startsWith("mp4a") || codec.startsWith("ac-3") || codec.startsWith("ec-3")
                    || codec.startsWith("opus") || codec.startsWith("ac-4") || codec.startsWith("flac")
                    || codec.startsWith("alac")) return true;
        }
        return false;
    }

    private String playbackStatusMessage(boolean playing) {
        String state = playing ? "Идёт эфир" : "Пауза";
        if (currentIsMp3) return state + " · " + currentSourceName + " · Радиопоток MP3 без видео";
        String message = state + " · " + currentSourceName + " · "
                + (audioModeStatus == null || audioModeStatus.isEmpty()
                ? "режим аудио не определён" : audioModeStatus);
        if (isYouTubeSource()) {
            message += maxAudioBitrateKbps <= 0
                    ? " · качество: авто"
                    : " · лимит аудио: " + maxAudioBitrateKbps + " кбит/с";
            message += estimatedAudioBitrateKbps > 0
                    ? " · поток ≈" + estimatedAudioBitrateKbps + " кбит/с (оценка)"
                    : " · оцениваю битрейт по сегментам…";
        }
        return message;
    }

    private String resolveSafePlaylistUri(String baseUrl, String playlistUri) {
        String resolved = resolvePlaylistUri(baseUrl, playlistUri);
        return resolved != null && isAllowedStream(resolved, false) ? resolved : null;
    }

    private static Map<String, String> parseHlsAttributes(String line) {
        Map<String, String> attrs = new HashMap<>();
        int colon = line.indexOf(':');
        if (colon < 0 || colon == line.length() - 1) return attrs;
        String text = line.substring(colon + 1);
        int position = 0;
        while (position < text.length()) {
            while (position < text.length() && (text.charAt(position) == ',' || Character.isWhitespace(text.charAt(position)))) position++;
            int equals = text.indexOf('=', position);
            if (equals < 0) break;
            String key = text.substring(position, equals).trim().toUpperCase(Locale.ROOT);
            position = equals + 1;
            String value;
            if (position < text.length() && text.charAt(position) == '"') {
                int closingQuote = text.indexOf('"', position + 1);
                if (closingQuote < 0) break;
                value = text.substring(position + 1, closingQuote);
                position = closingQuote + 1;
            } else {
                int comma = text.indexOf(',', position);
                if (comma < 0) {
                    value = text.substring(position).trim();
                    position = text.length();
                } else {
                    value = text.substring(position, comma).trim();
                    position = comma + 1;
                }
            }
            if (!key.isEmpty()) attrs.put(key, value);
        }
        return attrs;
    }

    private static boolean isAudioOnlyCodecList(String codecs) {
        if (codecs == null || codecs.trim().isEmpty()) return false;
        boolean hasAudioCodec = false;
        String lower = codecs.toLowerCase(Locale.ROOT);
        for (String rawCodec : lower.split(",")) {
            String codec = rawCodec.trim();
            if (codec.startsWith("avc") || codec.startsWith("hvc") || codec.startsWith("hev")
                    || codec.startsWith("vp8") || codec.startsWith("vp9") || codec.startsWith("vp09")
                    || codec.startsWith("av01") || codec.startsWith("theora")) return false;
            if (codec.startsWith("mp4a") || codec.startsWith("ac-3") || codec.startsWith("ec-3")
                    || codec.startsWith("opus") || codec.startsWith("ac-4") || codec.startsWith("flac")
                    || codec.startsWith("alac")) hasAudioCodec = true;
        }
        return hasAudioCodec;
    }

    private static int parseBandwidth(String value) {
        if (value == null) return -1;
        try { return Integer.parseInt(value.trim()); } catch (Exception ignored) { return -1; }
    }

    private static String resolvePlaylistUri(String baseUrl, String playlistUri) {
        try {
            return new URI(baseUrl).resolve(new URI(playlistUri.trim())).toString();
        } catch (Exception ignored) {
            try { return new URL(new URL(baseUrl), playlistUri.trim()).toExternalForm(); }
            catch (Exception alsoIgnored) { return null; }
        }
    }

    private boolean isYouTubeSource() {
        return (currentSourceName != null
                && currentSourceName.toLowerCase(Locale.ROOT).startsWith("youtube"))
                || (currentReferer != null
                && currentReferer.toLowerCase(Locale.ROOT).contains("youtube.com"));
    }

    private static boolean isHlsManifest(String url) {
        return url != null && url.toLowerCase(Locale.ROOT).contains(".m3u8");
    }

    private static boolean isDashManifest(String url) {
        if (url == null) return false;
        String lower = url.toLowerCase(Locale.ROOT);
        return lower.contains(".mpd") || lower.contains("/dash/")
                || lower.contains("stream.manifest") || lower.contains(".manifest");
    }

    private boolean isAllowedHlsStream(String url) {
        return isAllowedStream(url, false) && isHlsManifest(url);
    }

    private boolean isAllowedDashStream(String url) {
        return isAllowedStream(url, false) && isDashManifest(url);
    }

    private boolean isAllowedStream(String url, boolean mp3) {
        return isAllowedStream(url, mp3, false);
    }

    private boolean isAllowedStream(String url, boolean mp3, boolean progressiveAudio) {
        if (url == null) return false;
        try {
            android.net.Uri uri = android.net.Uri.parse(url);
            String host = uri.getHost();
            String scheme = uri.getScheme();
            if (host == null || scheme == null) return false;
            host = host.toLowerCase(Locale.ROOT);
            if (mp3) {
                boolean allowedRadioHost = host.equals("kpradio32.streamr.ru") || host.equals("kpradio64.streamr.ru")
                        || host.equals("kpradio128.streamr.ru") || host.equals("kpradio.hostingradio.ru");
                return allowedRadioHost && (scheme.equals("http") || scheme.equals("https"));
            }
            if (progressiveAudio) {
                return isYouTubeSource() && scheme.equals("https")
                        && (host.equals("googlevideo.com") || host.endsWith(".googlevideo.com"));
            }
            if (!scheme.equals("https") || (!isHlsManifest(url) && !isDashManifest(url))) return false;
            boolean allowedHost = host.endsWith(".okcdn.ru") || host.endsWith(".vkuservideo.net") || host.endsWith(".userapi.com")
                    || host.equals("vkvideo.ru") || host.endsWith(".vkvideo.ru") || host.equals("vk.com") || host.endsWith(".vk.com")
                    || host.endsWith(".vkuseraudio.net") || host.endsWith(".vkuseraudio.ru") || host.endsWith(".vkuseraudio.com")
                    || host.endsWith(".vkuserlive.net") || host.endsWith(".vkuserlive.com") || host.endsWith(".vkuser.net")
                    || host.endsWith(".vkusercdn.ru") || host.endsWith(".userapi.ru") || host.endsWith(".vkuservideo.com")
                    || host.endsWith(".vkuservideo.ru") || host.endsWith(".cdn-vk.ru") || host.endsWith(".cdn-vk.net")
                    || host.endsWith(".cdn-vk.com") || host.endsWith(".vk-cdn.me") || host.endsWith(".vk-cdn.net")
                    || host.endsWith(".vkcache.com") || host.endsWith(".vkcdnservice.com") || host.endsWith(".mycdn.me")
                    || host.equals("rutube.ru") || host.endsWith(".rutube.ru")
                    || host.equals("rtbcdn.ru") || host.endsWith(".rtbcdn.ru") || host.equals("rtbcdn.net") || host.endsWith(".rtbcdn.net")
                    || (isYouTubeSource() && (host.equals("googlevideo.com") || host.endsWith(".googlevideo.com")));
            if (!allowedHost) return false;
            // Scheme and host allowlist have already been checked above.
            // VK DASH manifests are served from approved VK CDN hosts too.
            return true;
        } catch (Exception e) { return false; }
    }

    private static String describePlaybackError(PlaybackException error) {
        StringBuilder detail = new StringBuilder(error == null ? "ошибка плеера" : error.getErrorCodeName());
        Throwable cause = error;
        int depth = 0;
        while (cause != null && depth++ < 5) {
            detail.append(" · ").append(cause.getClass().getSimpleName());
            if (cause instanceof HttpDataSource.InvalidResponseCodeException) {
                detail.append(" HTTP ").append(((HttpDataSource.InvalidResponseCodeException) cause).responseCode);
            }
            String message = cause.getMessage();
            if (message != null && !message.isEmpty()) {
                detail.append(": ").append(message.length() > 220 ? message.substring(0, 220) : message);
            }
            cause = cause.getCause();
        }
        return detail.toString();
    }

    private void handlePlaybackFailure(String reason) {
        logDiagnostic("PLAYBACK_FAILURE", String.valueOf(reason) + " · " + playbackSnapshot());
        if (!currentIsMp3 && usingOptimizedHls && !fallbackHlsUrl.isEmpty()) {
            String fallback = fallbackHlsUrl;
            usingOptimizedHls = false;
            audioModeStatus = "Оптимизированный HLS-вариант не запустился; возвращаюсь к исходному HLS";
            streamGeneration++;
            handler.removeCallbacks(connectionTimeout);
            notifyListener(false, "Оптимизированный вариант недоступен. Возвращаюсь к исходному потоку…");
            if (player != null) {
                try { player.stop(); } catch (Exception ignored) { }
                try { player.clearMediaItems(); } catch (Exception ignored) { }
            }
            startHlsPlayback(fallback, streamGeneration);
            return;
        }
        if (currentIsMp3 && !currentUrl.isEmpty() && radioReconnectAttempts < MAX_RADIO_RECONNECT_ATTEMPTS) {
            radioReconnectAttempts++;
            final String retryUrl = currentUrl;
            notifyListener(false, "Радиопоток прервался. Пробую переподключиться…");
            if (player != null) {
                try { player.stop(); } catch (Exception ignored) { }
                try { player.clearMediaItems(); } catch (Exception ignored) { }
            }
            handler.removeCallbacks(connectionTimeout);
            long retryDelayMs = Math.min(1800L * radioReconnectAttempts, 5000L);
            handler.postDelayed(() -> {
                if (retryUrl.equals(currentUrl)) playStream(retryUrl);
            }, retryDelayMs);
            return;
        }
        failCurrentSource(reason);
    }

    private void failCurrentSource(String reason) {
        logDiagnostic("SOURCE_FAILURE", String.valueOf(reason) + " · " + playbackSnapshot());
        handler.removeCallbacks(playbackWatchdog);
        streamGeneration++;
        handler.removeCallbacks(connectionTimeout);
        String message = "SOURCE_ERROR: " + (reason == null ? "stream error" : reason);
        notifyListener(false, message);
        if (player != null) {
            try { player.stop(); } catch (Exception ignored) { }
            try { player.clearMediaItems(); } catch (Exception ignored) { }
        }
        currentUrl = "";
        if (Build.VERSION.SDK_INT >= 24) stopForeground(STOP_FOREGROUND_REMOVE); else stopForeground(true);
        updateNotification();
        stopSelf();
    }

    private void startAsForeground() {
        Notification notification = buildNotification();
        if (Build.VERSION.SDK_INT >= 29) {
            startForeground(NOTIFICATION_ID, notification, ServiceInfo.FOREGROUND_SERVICE_TYPE_MEDIA_PLAYBACK);
        } else {
            startForeground(NOTIFICATION_ID, notification);
        }
    }

    private void stopPlaybackAndService() {
        logDiagnostic("STOP_REQUEST", "user/service stop · " + playbackSnapshot());
        handler.removeCallbacks(playbackWatchdog);
        streamGeneration++;
        handler.removeCallbacks(connectionTimeout);
        if (player != null) {
            player.stop();
            player.clearMediaItems();
        }
        currentUrl = "";
        notifyListener(false, "Остановлено");
        if (Build.VERSION.SDK_INT >= 24) stopForeground(STOP_FOREGROUND_REMOVE); else stopForeground(true);
        stopSelf();
    }

    private void createNotificationChannel() {
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.O) {
            NotificationChannel channel = new NotificationChannel(CHANNEL_ID, "Радио КП — Прямой эфир", NotificationManager.IMPORTANCE_LOW);
            channel.setDescription("Управление аудиотрансляцией Радио КП");
            NotificationManager manager = getSystemService(NotificationManager.class);
            if (manager != null) manager.createNotificationChannel(channel);
        }
    }

    private PendingIntent serviceAction(String action, int requestCode) {
        Intent intent = new Intent(this, AudioPlaybackService.class).setAction(action);
        return PendingIntent.getService(this, requestCode, intent,
                PendingIntent.FLAG_UPDATE_CURRENT | PendingIntent.FLAG_IMMUTABLE);
    }

    private Notification buildNotification() {
        Intent open = new Intent(this, MainActivity.class).addFlags(Intent.FLAG_ACTIVITY_SINGLE_TOP | Intent.FLAG_ACTIVITY_CLEAR_TOP);
        PendingIntent content = PendingIntent.getActivity(this, 0, open,
                PendingIntent.FLAG_UPDATE_CURRENT | PendingIntent.FLAG_IMMUTABLE);
        boolean playing = player != null && player.isPlaying();
        NotificationCompat.Builder builder = new NotificationCompat.Builder(this, CHANNEL_ID)
                .setSmallIcon(playing ? android.R.drawable.ic_media_play : android.R.drawable.ic_media_pause)
                .setContentTitle("Радио КП — Прямой эфир")
                .setContentText(currentUrl.isEmpty() ? "Остановлено" : (playing ? "Идёт эфир · " + currentSourceName : "Пауза · " + currentSourceName))
                .setContentIntent(content)
                .setOnlyAlertOnce(true)
                .setOngoing(!currentUrl.isEmpty())
                .setVisibility(NotificationCompat.VISIBILITY_PUBLIC)
                .addAction(playing ? android.R.drawable.ic_media_pause : android.R.drawable.ic_media_play,
                        playing ? "Пауза" : "Продолжить", serviceAction(ACTION_TOGGLE, 1))
                .addAction(android.R.drawable.ic_menu_close_clear_cancel, "Стоп", serviceAction(ACTION_STOP, 2));
        return builder.build();
    }

    private void updateNotification() {
        NotificationManager manager = (NotificationManager) getSystemService(Context.NOTIFICATION_SERVICE);
        if (manager != null && !currentUrl.isEmpty()) manager.notify(NOTIFICATION_ID, buildNotification());
        else if (manager != null) manager.cancel(NOTIFICATION_ID);
    }

    private void notifyListener(boolean playing, String message) {
        PlaybackStateListener target = listener;
        if (target != null) {
            handler.post(() -> {
                if (listener == target) target.onPlaybackStateChanged(playing, message);
            });
        }
    }

    @Override public void onTaskRemoved(Intent rootIntent) {
        RadioKpApplication.record(this, "PLAYBACK_SERVICE_TASK_REMOVED",
                "launcher task removed · " + playbackSnapshot());
        super.onTaskRemoved(rootIntent);
    }

    @Override public void onDestroy() {
        RadioKpApplication.record(this, "PLAYBACK_SERVICE_DESTROY",
                playbackSnapshot() + " · " + audioPipelineSnapshot());
        logDiagnostic("SERVICE_DESTROY", "service being destroyed · " + playbackSnapshot()
                + " · " + audioPipelineSnapshot() + " · " + deviceDiagnosticSnapshot());
        streamGeneration++;
        handler.removeCallbacks(connectionTimeout);
        handler.removeCallbacks(playbackWatchdog);
        if (audioManager != null && audioDeviceCallback != null && Build.VERSION.SDK_INT >= 23) {
            try { audioManager.unregisterAudioDeviceCallback(audioDeviceCallback); } catch (Exception ignored) { }
        }
        if (player != null) player.release();
        player = null;
        if (diagnosticThread != null) diagnosticThread.quitSafely();
        super.onDestroy();
    }
}
