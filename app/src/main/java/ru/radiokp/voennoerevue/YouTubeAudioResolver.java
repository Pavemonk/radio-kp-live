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
        public final String channelName;
        public final String url;
        public final String mimeType;
        public final boolean dash;
        public final boolean hls;
        public final int bitrateKbps;
        public final String diagnostics;

        Result(String title, String channelName, String url, String mimeType, boolean dash, boolean hls,
               int bitrateKbps, String diagnostics) {
            this.title = title == null || title.trim().isEmpty() ? "YouTube Live" : title.trim();
            this.channelName = channelName == null ? "" : channelName.trim();
            this.url = url;
            this.mimeType = mimeType;
            this.dash = dash;
            this.hls = hls;
            this.bitrateKbps = bitrateKbps;
            this.diagnostics = diagnostics == null ? "" : diagnostics;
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
        if (audioStreams == null) audioStreams = Collections.emptyList();

        List<AudioChoice> direct = new ArrayList<>();
        int dashAudioFormats = 0;
        int urlAudioFormats = 0;
        for (AudioStream stream : audioStreams) {
            if (stream == null) continue;
            if (stream.getDeliveryMethod() == DeliveryMethod.DASH) dashAudioFormats++;
            if (!stream.isUrl()) continue;
            urlAudioFormats++;
            String mime = stream.getFormat() == null ? "" : stream.getFormat().getMimeType();
            if (mime == null || !mime.toLowerCase(Locale.ROOT).startsWith("audio/")) continue;
            if (stream.getDeliveryMethod() != DeliveryMethod.PROGRESSIVE_HTTP) continue;
            String mediaUrl = stream.getContent();
            if (!isGoogleVideoUrl(mediaUrl)) continue;
            int bits = stream.getAverageBitrate() > 0 ? stream.getAverageBitrate() : stream.getBitrate();
            direct.add(new AudioChoice(mediaUrl, mime, bits, stream.getItag(),
                    stream.getAudioTrackName() == null ? "" : stream.getAudioTrackName()));
        }

        String title;
        try { title = extractor.getName(); } catch (Exception ignored) { title = "YouTube Live"; }
        String channelName;
        try { channelName = extractor.getUploaderName(); } catch (Exception ignored) { channelName = ""; }
        String audioSummary = "audioFormats=" + audioStreams.size()
                + " · dashAudioFormats=" + dashAudioFormats
                + " · urlFormats=" + urlAudioFormats
                + " · formats=[" + summarizeAudioFormats(audioStreams) + "]";

        if (!direct.isEmpty()) {
            AudioChoice selected = chooseAudio(direct, maxBitrateKbps);
            boolean limitMet = maxBitrateKbps <= 0
                    || (selected.bitrate > 0 && selected.bitrate <= maxBitrateKbps * 1000);
            String selection = " · выбран progressive itag=" + selected.itag
                    + " · " + formatBitrate(selected.bitrate)
                    + " · limit=" + (maxBitrateKbps <= 0 ? "auto" : maxBitrateKbps + "kbps")
                    + (limitMet ? " · limit met" : " · no format below limit; lowest available selected");
            return new Result(title, channelName, selected.url, selected.mimeType, false, false,
                    selected.bitrate > 0 ? selected.bitrate / 1000 : -1, audioSummary + selection);
        }

        // Prefer DASH when it is available: the MPD contains separate audio
        // representations and Media3 can apply the user's maximum audio bitrate.
        // AudioPlaybackService verifies the MPD's audio AdaptationSet and keeps
        // the video renderer disabled before playback.
        String mpd = "";
        try { mpd = extractor.getDashMpdUrl(); }
        catch (Exception error) {
            audioSummary += " · dashError=" + error.getClass().getSimpleName();
        }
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
        if (dashAudioFormats > 0 && isGoogleVideoUrl(mpd) && isDashUrl(mpd)) {
            String qualityInfo = " · DASH audio representations=" + dashAudioFormats
                    + " · limit=" + (maxBitrateKbps <= 0 ? "auto" : maxBitrateKbps + "kbps");
            return new Result(title, channelName, mpd, "application/dash+xml", true, false, -1,
                    audioSummary + qualityInfo + " · DASH=" + safeHost(mpd));
        }

        // If DASH is unavailable, fall back to the dedicated YouTube HLS
        // master. The playback service resolves only an explicitly separate
        // AUDIO rendition; combined audio/video fallback remains forbidden.
        String hls = "";
        try { hls = extractor.getHlsUrl(); }
        catch (Exception error) {
            audioSummary += " · hlsError=" + error.getClass().getSimpleName();
        }
        if (isGoogleVideoUrl(hls) && isHlsUrl(hls)) {
            return new Result(title, channelName, hls, "application/vnd.apple.mpegurl", false, true,
                    -1, audioSummary + " · HLS quality must be resolved from its audio renditions · HLS=" + safeHost(hls));
        }

        throw new IOException("YouTube Live: нет поддерживаемой отдельной аудиодорожки. "
                + audioSummary + " · HLS=" + safeHost(hls)
                + " · DASH=" + safeHost(mpd));
    }

    private static String formatBitrate(int bitrate) {
        return bitrate > 0 ? (bitrate / 1000) + "kbps" : "unknown bitrate";
    }

    private static String summarizeAudioFormats(List<AudioStream> streams) {
        StringBuilder summary = new StringBuilder();
        int shown = 0;
        for (AudioStream stream : streams) {
            if (stream == null) continue;
            if (shown >= 10) {
                summary.append(" · +").append(streams.size() - shown).append(" more");
                break;
            }
            if (shown > 0) summary.append("; ");
            int average = stream.getAverageBitrate();
            int bitrate = stream.getBitrate();
            String mime = stream.getFormat() == null ? "?" : stream.getFormat().getMimeType();
            summary.append("itag=").append(stream.getItag())
                    .append(",avg=").append(formatBitrate(average))
                    .append(",rate=").append(formatBitrate(bitrate))
                    .append(",method=").append(stream.getDeliveryMethod())
                    .append(",codec=").append(stream.getCodec())
                    .append(",mime=").append(mime);
            String trackName = stream.getAudioTrackName();
            if (trackName != null && !trackName.trim().isEmpty()) {
                summary.append(",track=").append(trackName.trim());
            }
            shown++;
        }
        return summary.length() == 0 ? "none" : summary.toString();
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
        final int itag;
        final String trackName;
        AudioChoice(String url, String mimeType, int bitrate, int itag, String trackName) {
            this.url = url;
            this.mimeType = mimeType;
            this.bitrate = bitrate;
            this.itag = itag;
            this.trackName = trackName == null ? "" : trackName;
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

    private static boolean isHlsUrl(String value) {
        return value != null && value.toLowerCase(Locale.ROOT).contains(".m3u8");
    }

    private static String safeHost(String value) {
        if (value == null || value.trim().isEmpty()) return "absent";
        try {
            String host = new URL(value).getHost();
            return host == null ? "unknown" : host;
        } catch (Exception ignored) {
            return "invalid";
        }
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
