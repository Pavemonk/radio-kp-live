package ru.radiokp.voennoerevue;

import org.schabi.newpipe.extractor.NewPipe;
import org.schabi.newpipe.extractor.StreamingService;
import org.schabi.newpipe.extractor.downloader.Downloader;
import org.schabi.newpipe.extractor.downloader.Request;
import org.schabi.newpipe.extractor.downloader.Response;
import org.schabi.newpipe.extractor.exceptions.ReCaptchaException;
import org.schabi.newpipe.extractor.stream.AudioStream;
import org.schabi.newpipe.extractor.stream.DeliveryMethod;
import org.schabi.newpipe.extractor.stream.StreamExtractor;
import org.schabi.newpipe.extractor.stream.StreamType;

import java.io.ByteArrayOutputStream;
import java.io.IOException;
import java.io.InputStream;
import java.net.HttpURLConnection;
import java.net.URL;
import java.nio.charset.StandardCharsets;
import java.util.ArrayList;
import java.util.Collections;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.zip.GZIPInputStream;

/**
 * Resolves YouTube LIVE links to an audio-only URL or an MPD with a distinct
 * audio adaptation set. It never uses the combined video/audio HLS master URL.
 */
public final class YouTubeAudioResolver {
    private static volatile boolean initialized;
    private static final String USER_AGENT =
            "Mozilla/5.0 (Linux; Android 11) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Mobile Safari/537.36";

    private YouTubeAudioResolver() { }

    public static final class Result {
        public final String title;
        public final String url;
        public final String mimeType;
        public final boolean dash;
        public final int bitrateKbps;

        Result(String title, String url, String mimeType, boolean dash, int bitrateKbps) {
            this.title = title == null || title.trim().isEmpty() ? "YouTube Live" : title.trim();
            this.url = url;
            this.mimeType = mimeType;
            this.dash = dash;
            this.bitrateKbps = bitrateKbps;
        }
    }

    public static Result resolve(String pageUrl, int maxBitrateKbps) throws Exception {
        if (!isYouTubePageUrl(pageUrl)) throw new IllegalArgumentException("Это не ссылка YouTube");
        initialize();
        StreamingService service = NewPipe.getServiceByUrl(pageUrl);
        if (service == null) throw new IOException("Сервис YouTube не распознан экстрактором");

        StreamExtractor extractor = service.getStreamExtractor(pageUrl);
        extractor.fetchPage();

        StreamType streamType = extractor.getStreamType();
        if (streamType != StreamType.LIVE_STREAM && streamType != StreamType.AUDIO_LIVE_STREAM) {
            throw new IOException("Ссылка ведёт не на активный LIVE-эфир (тип: " + streamType + ")");
        }

        List<AudioStream> audioStreams = extractor.getAudioStreams();
        if (audioStreams == null || audioStreams.isEmpty()) {
            throw new IOException("YouTube не предоставил отдельную аудиодорожку");
        }

        List<AudioChoice> direct = new ArrayList<>();
        for (AudioStream stream : audioStreams) {
            if (stream == null || !stream.isUrl()) continue;
            String mime = stream.getFormat() == null ? "" : stream.getFormat().getMimeType();
            if (mime == null || !mime.toLowerCase(Locale.ROOT).startsWith("audio/")) continue;
            if (stream.getDeliveryMethod() != DeliveryMethod.PROGRESSIVE_HTTP) continue;
            String mediaUrl = stream.getContent();
            if (!isGoogleVideoUrl(mediaUrl)) continue;
            int bits = stream.getAverageBitrate() > 0 ? stream.getAverageBitrate() : stream.getBitrate();
            direct.add(new AudioChoice(mediaUrl, mime, bits));
        }

        if (!direct.isEmpty()) {
            AudioChoice selected = chooseAudio(direct, maxBitrateKbps);
            return new Result("YouTube Live", selected.url, selected.mimeType, false,
                    selected.bitrate > 0 ? selected.bitrate / 1000 : -1);
        }

        // DASH is accepted only if NewPipe has already identified audio-only formats.
        // AudioPlaybackService independently verifies an audio AdaptationSet in the MPD
        // before passing it to Media3 (which has video tracks disabled).
        String mpd = extractor.getDashMpdUrl();
        if (mpd == null || mpd.trim().isEmpty()) {
            for (AudioStream stream : audioStreams) {
                if (stream != null && stream.getDeliveryMethod() == DeliveryMethod.DASH) {
                    String candidate = stream.getManifestUrl();
                    if (candidate != null && !candidate.trim().isEmpty()) {
                        mpd = candidate;
                        break;
                    }
                }
            }
        }
        if (isGoogleVideoUrl(mpd) && isDashUrl(mpd)) {
            String title;
            try { title = extractor.getName(); } catch (Exception ignored) { title = "YouTube Live"; }
            return new Result(title, mpd, "application/dash+xml", true, -1);
        }

        // No combined A/V fallback. If only a video-bearing HLS master was supplied,
        // refuse it rather than accidentally loading video segments.
        throw new IOException("Отдельное аудио найдено, но YouTube не предоставил поддерживаемый audio-only URL или DASH/MPD");
    }

    private static AudioChoice chooseAudio(List<AudioChoice> streams, int maxBitrateKbps) {
        int limit = maxBitrateKbps <= 0 ? Integer.MAX_VALUE : maxBitrateKbps * 1000;
        AudioChoice bestUnder = null;
        AudioChoice lowest = null;
        for (AudioChoice choice : streams) {
            int bitrate = choice.bitrate > 0 ? choice.bitrate : Integer.MAX_VALUE;
            if (lowest == null || bitrate < (lowest.bitrate > 0 ? lowest.bitrate : Integer.MAX_VALUE)) lowest = choice;
            if (bitrate <= limit && (bestUnder == null
                    || bitrate > (bestUnder.bitrate > 0 ? bestUnder.bitrate : Integer.MAX_VALUE))) bestUnder = choice;
        }
        return bestUnder != null ? bestUnder : lowest;
    }

    private static final class AudioChoice {
        final String url;
        final String mimeType;
        final int bitrate;
        AudioChoice(String url, String mimeType, int bitrate) {
            this.url = url;
            this.mimeType = mimeType;
            this.bitrate = bitrate;
        }
    }

    private static boolean isYouTubePageUrl(String value) {
        if (value == null) return false;
        try {
            java.net.URI uri = new java.net.URI(value);
            String host = uri.getHost();
            return "https".equalsIgnoreCase(uri.getScheme()) && host != null
                    && (host.equalsIgnoreCase("youtu.be") || host.equalsIgnoreCase("youtube.com")
                    || host.toLowerCase(Locale.ROOT).endsWith(".youtube.com")
                    || host.equalsIgnoreCase("youtube-nocookie.com")
                    || host.toLowerCase(Locale.ROOT).endsWith(".youtube-nocookie.com"));
        } catch (Exception ignored) {
            return false;
        }
    }

    private static boolean isGoogleVideoUrl(String value) {
        if (value == null) return false;
        try {
            java.net.URI uri = new java.net.URI(value);
            String host = uri.getHost();
            return "https".equalsIgnoreCase(uri.getScheme()) && host != null
                    && (host.equalsIgnoreCase("googlevideo.com")
                    || host.toLowerCase(Locale.ROOT).endsWith(".googlevideo.com"));
        } catch (Exception ignored) {
            return false;
        }
    }

    private static boolean isDashUrl(String value) {
        if (value == null) return false;
        String lower = value.toLowerCase(Locale.ROOT);
        return lower.contains(".mpd") || lower.contains("/dash/") || lower.contains("manifest/dash");
    }

    private static void initialize() {
        if (initialized) return;
        synchronized (YouTubeAudioResolver.class) {
            if (!initialized) {
                NewPipe.init(new UrlConnectionDownloader());
                initialized = true;
            }
        }
    }

    private static final class UrlConnectionDownloader extends Downloader {
        @Override public Response execute(Request request) throws IOException, ReCaptchaException {
            HttpURLConnection connection = null;
            try {
                connection = (HttpURLConnection) new URL(request.url()).openConnection();
                connection.setConnectTimeout(18000);
                connection.setReadTimeout(25000);
                connection.setInstanceFollowRedirects(true);
                connection.setRequestMethod(request.httpMethod());
                connection.setRequestProperty("User-Agent", USER_AGENT);
                connection.setRequestProperty("Accept-Encoding", "gzip");

                for (Map.Entry<String, List<String>> header : request.headers().entrySet()) {
                    if (header.getKey() == null || header.getValue() == null) continue;
                    boolean first = true;
                    for (String value : header.getValue()) {
                        if (value == null) continue;
                        if (first) {
                            connection.setRequestProperty(header.getKey(), value);
                            first = false;
                        } else {
                            connection.addRequestProperty(header.getKey(), value);
                        }
                    }
                }
                byte[] body = request.dataToSend();
                if (body != null && body.length > 0) {
                    connection.setDoOutput(true);
                    connection.setRequestProperty("Content-Length", String.valueOf(body.length));
                    try (java.io.OutputStream output = connection.getOutputStream()) {
                        output.write(body);
                        output.flush();
                    }
                }

                int status = connection.getResponseCode();
                InputStream input = status >= 400 ? connection.getErrorStream() : connection.getInputStream();
                byte[] bytes = input == null ? new byte[0] : readBounded(input, 12 * 1024 * 1024);
                String encoding = connection.getContentEncoding();
                if (encoding != null && encoding.toLowerCase(Locale.ROOT).contains("gzip")) {
                    bytes = gunzip(bytes);
                }

                Map<String, List<String>> responseHeaders = new LinkedHashMap<>();
                for (Map.Entry<String, List<String>> entry : connection.getHeaderFields().entrySet()) {
                    if (entry.getKey() != null) responseHeaders.put(entry.getKey(), entry.getValue());
                }
                return new Response(status, connection.getResponseMessage(), responseHeaders,
                        new String(bytes, StandardCharsets.UTF_8), connection.getURL().toExternalForm());
            } finally {
                if (connection != null) connection.disconnect();
            }
        }

        private static byte[] readBounded(InputStream input, int maxBytes) throws IOException {
            try (InputStream in = input; ByteArrayOutputStream out = new ByteArrayOutputStream()) {
                byte[] buffer = new byte[8192];
                int total = 0;
                int count;
                while ((count = in.read(buffer)) != -1) {
                    total += count;
                    if (total > maxBytes) throw new IOException("Ответ YouTube превышает лимит 12 МБ");
                    out.write(buffer, 0, count);
                }
                return out.toByteArray();
            }
        }

        private static byte[] gunzip(byte[] bytes) throws IOException {
            try (GZIPInputStream gzip = new GZIPInputStream(new java.io.ByteArrayInputStream(bytes));
                 ByteArrayOutputStream out = new ByteArrayOutputStream()) {
                byte[] buffer = new byte[8192];
                int count;
                while ((count = gzip.read(buffer)) != -1) out.write(buffer, 0, count);
                return out.toByteArray();
            }
        }
    }
}
