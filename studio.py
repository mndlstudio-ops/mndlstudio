import os
import re
import sys
import json
import time
import uuid
import shutil
import socket
import tempfile
import threading
import traceback
import subprocess
import mimetypes
from pathlib import Path
from http.server import ThreadingHTTPServer, BaseHTTPRequestHandler
from urllib.parse import urlparse

try:
    import webview
except ImportError:
    webview = None

try:
    from PIL import Image, ImageDraw, ImageFilter
    HAS_PIL = True
except ImportError:
    HAS_PIL = False

# =============================================================================
# KONFIGURASI GLOBAL (DI LUAR CLASS API UNTUK MENCEGAH BUG WINFORMS/PYTHON.NET)
# =============================================================================
APP_NAME = "mndlstudio"
APP_VERSION = "2.1.0"

if getattr(sys, "frozen", False):
    BASE_DIR = Path(sys.executable).resolve().parent
else:
    BASE_DIR = Path(__file__).resolve().parent

LOG_FILE = BASE_DIR / "mndlstudio_error.log"
MODELS_DIR = BASE_DIR / "models"

_APP_WINDOW = None
_MEDIA_REGISTRY = {}  # media_id -> absolute file path (tanpa duplikasi footage)
_MEDIA_LOCK = threading.Lock()
_HTTP_SERVER = None
_HTTP_PORT = None

# Aturan ketat pywebview Windows: label deskripsi SEBELUM '(' hanya huruf, angka, spasi.
MEDIA_FILE_TYPES = (
    "Video dan Gambar (*.mp4;*.mov;*.mkv;*.avi;*.mxf;*.webm;*.mts;*.m4v;*.jpg;*.jpeg;*.png;*.webp)",
    "All files (*.*)",
)
AUDIO_FILE_TYPES = (
    "File Audio (*.mp3;*.wav;*.m4a;*.aac;*.flac;*.ogg)",
    "All files (*.*)",
)
EXPORT_FILE_TYPES = (
    "Video MP4 (*.mp4)",
    "All files (*.*)",
)

IMAGE_EXTS = {".jpg", ".jpeg", ".png", ".webp", ".bmp"}
VIDEO_EXTS = {".mp4", ".mov", ".mkv", ".avi", ".mxf", ".webm", ".mts", ".m4v"}
AUDIO_EXTS = {".mp3", ".wav", ".m4a", ".aac", ".flac", ".ogg"}

GRID_PRESETS = {
    "single": {
        "label": "1 Frame Penuh",
        "slots": [{"x": 0.0, "y": 0.0, "w": 1.0, "h": 1.0}],
    },
    "split_v": {
        "label": "Split 2 Vertikal",
        "slots": [
            {"x": 0.0, "y": 0.0, "w": 0.5, "h": 1.0},
            {"x": 0.5, "y": 0.0, "w": 0.5, "h": 1.0},
        ],
    },
    "split_h": {
        "label": "Split 2 Horizontal",
        "slots": [
            {"x": 0.0, "y": 0.0, "w": 1.0, "h": 0.5},
            {"x": 0.0, "y": 0.5, "w": 1.0, "h": 0.5},
        ],
    },
    "asym_3": {
        "label": "Asimetris 3 Klip",
        "slots": [
            {"x": 0.0, "y": 0.0, "w": 0.62, "h": 1.0},
            {"x": 0.62, "y": 0.0, "w": 0.38, "h": 0.5},
            {"x": 0.62, "y": 0.5, "w": 0.38, "h": 0.5},
        ],
    },
    "grid_4": {
        "label": "Grid 2x2 (4 Klip)",
        "slots": [
            {"x": 0.0, "y": 0.0, "w": 0.5, "h": 0.5},
            {"x": 0.5, "y": 0.0, "w": 0.5, "h": 0.5},
            {"x": 0.0, "y": 0.5, "w": 0.5, "h": 0.5},
            {"x": 0.5, "y": 0.5, "w": 0.5, "h": 0.5},
        ],
    },
}

TRANSITION_TYPES = {
    "none": "Tanpa Transisi (Cut Langsung)",
    "fade": "Cross Dissolve (Fade)",
    "fadeblack": "Fade to Black",
    "fadewhite": "Flash Putih (Fade to White)",
    "slideleft": "Slide ke Kiri",
    "slideright": "Slide ke Kanan",
    "wipeleft": "Wipe ke Kiri",
    "wiperight": "Wipe ke Kanan",
    "circleopen": "Circle Open",
    "dissolve": "Dissolve Pixel",
}

COLOR_LOOKS = {
    "none": "Asli (Netral)",
    "cinematic_warm": "Cinematic Warm",
    "cool_clean": "Cool Clean",
    "teal_orange": "Teal & Orange Soft",
    "bw_mood": "Hitam Putih Mood",
    "vivid_pop": "Vivid Pop",
}

MASK_MODES = {
    "none": "Tanpa Masking",
    "vignette": "Vignette Focus (FFmpeg)",
    "letterbox": "Cinema Letterbox 2.35:1",
    "circle": "Masking Lingkaran (Spotlight)",
    "rounded": "Masking Rounded Frame",
    "pen_manual": "Pen Tool Manual (Poligon)",
}


# =============================================================================
# UTILITAS LOGGING, FFMPEG & MASKING
# =============================================================================
def log_error(context, exc=None):
    ts = time.strftime("%Y-%m-%d %H:%M:%S")
    lines = [f"[{ts}] {context}"]
    if exc is not None:
        lines.append("".join(traceback.format_exception(type(exc), exc, exc.__traceback__)).rstrip())
    try:
        with open(LOG_FILE, "a", encoding="utf-8") as f:
            f.write("\n".join(lines) + "\n\n")
    except Exception:
        pass


def sanitize_file_types(file_types):
    """Jaring pengaman agar label filter pywebview selalu valid di Windows."""
    safe = []
    for entry in file_types:
        m = re.match(r"^(.*?)\s*\(([^)]+)\)\s*$", str(entry).strip())
        if not m:
            continue
        label, pattern = m.group(1), m.group(2).strip()
        label = re.sub(r"[^A-Za-z0-9 ]+", " ", label)
        label = re.sub(r"\s+", " ", label).strip() or "Files"
        safe.append(f"{label} ({pattern})")
    if not safe:
        safe.append("All files (*.*)")
    return tuple(safe)


def get_dialog_mode(mode="open"):
    if webview is None:
        return None
    if hasattr(webview, "FileDialog"):
        return webview.FileDialog.SAVE if mode == "save" else webview.FileDialog.OPEN
    return webview.SAVE_DIALOG if mode == "save" else webview.OPEN_DIALOG


def find_binary(name):
    exe_name = f"{name}.exe" if os.name == "nt" and not name.endswith(".exe") else name
    candidates = [
        BASE_DIR / exe_name,
        BASE_DIR / "ffmpeg" / exe_name,
        BASE_DIR / "bin" / exe_name,
    ]
    for path in candidates:
        if path.exists():
            return str(path)
    return shutil.which(name) or shutil.which(exe_name)


def register_media(file_path):
    abs_path = str(Path(file_path).resolve())
    with _MEDIA_LOCK:
        for mid, existing in _MEDIA_REGISTRY.items():
            if existing == abs_path:
                return mid
        mid = uuid.uuid4().hex[:12]
        _MEDIA_REGISTRY[mid] = abs_path
        return mid


def get_media_path(media_id):
    with _MEDIA_LOCK:
        return _MEDIA_REGISTRY.get(media_id)


def probe_media(file_path):
    ext = Path(file_path).suffix.lower()
    kind = "image" if ext in IMAGE_EXTS else "audio" if ext in AUDIO_EXTS else "video"
    info = {
        "name": Path(file_path).name,
        "path": file_path,
        "kind": kind,
        "duration": 5.0 if kind == "image" else 0.0,
        "width": 0,
        "height": 0,
        "fps": 30.0,
    }
    ffprobe = find_binary("ffprobe")
    if not ffprobe:
        return info
    try:
        cmd = [
            ffprobe,
            "-v", "error",
            "-print_format", "json",
            "-show_format",
            "-show_streams",
            file_path,
        ]
        creationflags = subprocess.CREATE_NO_WINDOW if os.name == "nt" else 0
        proc = subprocess.run(
            cmd,
            capture_output=True,
            text=True,
            timeout=10,
            creationflags=creationflags,
        )
        if proc.returncode == 0 and proc.stdout:
            data = json.loads(proc.stdout)
            fmt = data.get("format", {})
            if fmt.get("duration") and kind != "image":
                info["duration"] = round(float(fmt["duration"]), 2)
            for stream in data.get("streams", []):
                if stream.get("codec_type") == "video":
                    info["width"] = int(stream.get("width") or 0)
                    info["height"] = int(stream.get("height") or 0)
                    rate = stream.get("avg_frame_rate") or stream.get("r_frame_rate") or "30/1"
                    if "/" in rate:
                        num, den = rate.split("/", 1)
                        if float(den) > 0:
                            info["fps"] = round(float(num) / float(den), 2)
                    break
    except Exception as exc:
        log_error(f"Gagal membaca metadata media: {file_path}", exc)
    return info


def get_color_filter(look_id):
    if look_id == "cinematic_warm":
        return "eq=contrast=1.08:saturation=1.08,colorbalance=rs=0.04:bs=-0.03"
    if look_id == "cool_clean":
        return "eq=contrast=1.06:saturation=0.98,colorbalance=rs=-0.03:bs=0.05"
    if look_id == "teal_orange":
        return "eq=contrast=1.10:saturation=1.12,colorbalance=rs=0.06:gs=-0.02:bs=-0.05:rm=-0.03:bm=0.06"
    if look_id == "bw_mood":
        return "hue=s=0,eq=contrast=1.18:brightness=-0.02"
    if look_id == "vivid_pop":
        return "eq=contrast=1.10:saturation=1.28"
    return ""


def escape_drawtext(text):
    return (
        str(text)
        .replace("\\", "\\\\")
        .replace(":", "\\:")
        .replace("'", "\\'")
        .replace("%", "\\%")
    )


def generate_mask_png(width, height, mask_mode, feather=18, polygon_points=None, out_path=None):
    """Membuat gambar overlay masking hitam dengan lubang transparan (alpha PNG)."""
    if not HAS_PIL:
        return None
    if out_path is None:
        fd, out_path = tempfile.mkstemp(prefix="mndl_mask_", suffix=".png")
        os.close(fd)

    # Alpha: 255 = area tertutup hitam, 0 = area video terlihat
    alpha = Image.new("L", (width, height), 255)
    draw = ImageDraw.Draw(alpha)

    if mask_mode == "circle":
        r = int(min(width, height) * 0.42)
        cx, cy = width // 2, height // 2
        draw.ellipse((cx - r, cy - r, cx + r, cy + r), fill=0)
    elif mask_mode == "rounded":
        pad_x = int(width * 0.05)
        pad_y = int(height * 0.06)
        radius = int(min(width, height) * 0.08)
        draw.rounded_rectangle((pad_x, pad_y, width - pad_x, height - pad_y), radius=radius, fill=0)
    elif mask_mode == "pen_manual" and polygon_points and len(polygon_points) >= 3:
        pts = [
            (int(max(0.0, min(1.0, float(p["x"]))) * width), int(max(0.0, min(1.0, float(p["y"]))) * height))
            for p in polygon_points
        ]
        draw.polygon(pts, fill=0)
    else:
        return None

    blur_r = max(0, min(60, int(feather)))
    if blur_r > 0:
        alpha = alpha.filter(ImageFilter.GaussianBlur(radius=blur_r))

    overlay = Image.new("RGBA", (width, height), (0, 0, 0, 255))
    overlay.putalpha(alpha)
    overlay.save(out_path, "PNG")
    return out_path


def apply_mask_filters(post_filters, mask_mode, width, height):
    """Filter masking ringan berbasis FFmpeg murni (selalu jalan tanpa Pillow)."""
    if mask_mode == "vignette":
        post_filters.append("vignette=PI/4")
    elif mask_mode == "letterbox":
        bar = int(round(height * 0.12 / 2.0) * 2)
        post_filters.append(f"drawbox=x=0:y=0:w={width}:h={bar}:color=black:t=fill")
        post_filters.append(f"drawbox=x=0:y={height - bar}:w={width}:h={bar}:color=black:t=fill")


# =============================================================================
# PEMBANGUN PERINTAH FFMPEG (TIMELINE BERURUTAN & GRID SPLIT SCREEN)
# =============================================================================
def build_timeline_cmd(ffmpeg, payload, temp_files):
    clips = payload.get("clips", [])
    valid_clips = []
    for c in clips:
        mid = c.get("media_id", "")
        p = get_media_path(mid)
        if p and os.path.isfile(p):
            valid_clips.append({
                "path": p,
                "kind": c.get("kind", "video"),
                "trim_start": max(0.0, float(c.get("trim_start", 0.0))),
                "duration": max(1.0, float(c.get("duration", 4.0))),
                "speed": max(0.25, min(4.0, float(c.get("speed", 1.0)))),
                "color_look": c.get("color_look", "none"),
                "text": str(c.get("text") or "").strip(),
            })

    if not valid_clips:
        return None, "Minimal 1 klip harus ada di Timeline sebelum export."

    width = int(payload.get("width", 1920))
    height = int(payload.get("height", 1080))
    fps = int(payload.get("fps", 30))
    transition = payload.get("transition", "fade")
    if transition not in TRANSITION_TYPES:
        transition = "fade"
    trans_dur = max(0.2, min(2.0, float(payload.get("transition_duration", 0.6))))
    global_look = payload.get("color_look", "none")
    global_text = str(payload.get("overlay_text") or "").strip()
    mask_mode = payload.get("mask_mode", "none")
    mask_feather = int(payload.get("mask_feather", 18))
    polygon_points = payload.get("polygon_points", [])
    audio_id = payload.get("audio_id") or ""
    audio_path = get_media_path(audio_id) if audio_id else None
    out_path = str(payload.get("output_path") or "").strip()

    cmd = [ffmpeg, "-y"]
    filter_parts = []
    seg_labels = []

    for idx, clip in enumerate(valid_clips):
        dur = clip["duration"]
        if clip["kind"] == "image":
            cmd.extend(["-loop", "1", "-t", f"{dur:.3f}", "-i", clip["path"]])
        else:
            if clip["trim_start"] > 0:
                cmd.extend(["-ss", f"{clip['trim_start']:.3f}"])
            cmd.extend(["-i", clip["path"]])

        chain = [
            f"setpts=(PTS-STARTPTS)/{clip['speed']:.3f}",
            f"trim=duration={dur:.3f}",
            "setpts=PTS-STARTPTS",
            f"scale={width}:{height}:force_original_aspect_ratio=increase",
            f"crop={width}:{height}",
            f"fps={fps}",
            "setsar=1",
            "format=yuv420p",
        ]
        cf = get_color_filter(clip["color_look"])
        if cf:
            chain.append(cf)
        if clip["text"]:
            esc = escape_drawtext(clip["text"])
            chain.append(
                f"drawtext=text='{esc}':fontcolor=white:fontsize=42:"
                f"x=(w-text_w)/2:y=h-115:box=1:boxcolor=black@0.45:boxborderw=14"
            )
        lbl = f"s{idx}"
        filter_parts.append(f"[{idx}:v]{','.join(chain)}[{lbl}]")
        seg_labels.append(lbl)

    # Gabungkan klip dengan xfade (atau concat jika cut langsung)
    total_dur = valid_clips[0]["duration"]
    if len(seg_labels) == 1:
        cur_label = seg_labels[0]
    elif transition == "none":
        concat_inputs = "".join(f"[{lbl}]" for lbl in seg_labels)
        cur_label = "vcat"
        filter_parts.append(f"{concat_inputs}concat=n={len(seg_labels)}:v=1:a=0[{cur_label}]")
        total_dur = sum(c["duration"] for c in valid_clips)
    else:
        cur_label = seg_labels[0]
        cum_dur = valid_clips[0]["duration"]
        for i in range(1, len(seg_labels)):
            d = min(trans_dur, cum_dur * 0.45, valid_clips[i]["duration"] * 0.45)
            offset = max(0.1, cum_dur - d)
            nxt = f"xf{i}"
            filter_parts.append(
                f"[{cur_label}][{seg_labels[i]}]xfade=transition={transition}:duration={d:.3f}:offset={offset:.3f}[{nxt}]"
            )
            cur_label = nxt
            cum_dur = offset + valid_clips[i]["duration"]
        total_dur = cum_dur

    post_filters = []
    gf = get_color_filter(global_look)
    if gf:
        post_filters.append(gf)
    apply_mask_filters(post_filters, mask_mode, width, height)
    if global_text:
        esc = escape_drawtext(global_text)
        post_filters.append(
            f"drawtext=text='{esc}':fontcolor=white:fontsize=46:"
            f"x=(w-text_w)/2:y=90:box=1:boxcolor=black@0.45:boxborderw=14"
        )

    if post_filters:
        next_lbl = "vpost"
        filter_parts.append(f"[{cur_label}]{','.join(post_filters)}[{next_lbl}]")
        cur_label = next_lbl

    # Masking berbasis PNG Alpha (circle / rounded / pen_manual)
    next_input_idx = len(valid_clips)
    if mask_mode in ("circle", "rounded", "pen_manual"):
        mask_png = generate_mask_png(width, height, mask_mode, mask_feather, polygon_points)
        if mask_png:
            temp_files.append(mask_png)
            cmd.extend(["-loop", "1", "-t", f"{total_dur:.3f}", "-i", mask_png])
            filter_parts.append(f"[{cur_label}][{next_input_idx}:v]overlay=0:0:shortest=1[vmask]")
            cur_label = "vmask"
            next_input_idx += 1

    audio_args = ["-an"]
    if audio_path and os.path.isfile(audio_path):
        cmd.extend(["-i", audio_path])
        fade_st = max(0.0, total_dur - 1.5)
        filter_parts.append(f"[{next_input_idx}:a]atrim=duration={total_dur:.3f},afade=t=out:st={fade_st:.3f}:d=1.5[aout]")
        audio_args = ["-map", "[aout]", "-c:a", "aac", "-b:a", "192k"]

    cmd.extend([
        "-filter_complex", ";".join(filter_parts),
        "-map", f"[{cur_label}]",
        *audio_args,
        "-t", f"{total_dur:.3f}",
        "-c:v", "libx264",
        "-preset", "fast",
        "-crf", "20",
        "-pix_fmt", "yuv420p",
        "-threads", "4",
        "-movflags", "+faststart",
        out_path,
    ])
    return cmd, None


def build_grid_cmd(ffmpeg, payload, temp_files):
    preset_id = payload.get("preset", "single")
    preset = GRID_PRESETS.get(preset_id, GRID_PRESETS["single"])
    width = int(payload.get("width", 1920))
    height = int(payload.get("height", 1080))
    fps = int(payload.get("fps", 30))
    duration = max(1.0, float(payload.get("duration", 6.0)))
    speed = max(0.25, min(4.0, float(payload.get("speed", 1.0))))
    gap = max(0, min(32, int(payload.get("grid_gap", 0))))
    color_look = payload.get("color_look", "none")
    overlay_text = str(payload.get("overlay_text") or "").strip()
    mask_mode = payload.get("mask_mode", "none")
    mask_feather = int(payload.get("mask_feather", 18))
    polygon_points = payload.get("polygon_points", [])
    slots_data = payload.get("slots", [])
    audio_id = payload.get("audio_id") or ""
    audio_path = get_media_path(audio_id) if audio_id else None
    out_path = str(payload.get("output_path") or "").strip()

    active_inputs = []
    for idx, layout in enumerate(preset["slots"]):
        slot = slots_data[idx] if idx < len(slots_data) else None
        if slot and slot.get("media_id"):
            p = get_media_path(slot["media_id"])
            if p and os.path.isfile(p):
                active_inputs.append((idx, layout, p, slot.get("kind", "video")))

    if not active_inputs:
        return None, "Minimal 1 slot harus berisi footage sebelum export."

    cmd = [ffmpeg, "-y", "-f", "lavfi", "-i", f"color=c=black:s={width}x{height}:r={fps}:d={duration:.3f}"]
    filter_parts = ["[0:v]format=yuv420p[base0]"]
    last_label = "base0"

    for input_idx, (_, layout, p, kind) in enumerate(active_inputs, start=1):
        if kind == "image":
            cmd.extend(["-loop", "1", "-t", f"{duration:.3f}", "-i", p])
        else:
            cmd.extend(["-i", p])

        sw = max(2, int(round((layout["w"] * width - gap * 2) / 2.0) * 2))
        sh = max(2, int(round((layout["h"] * height - gap * 2) / 2.0) * 2))
        ox = int(round(layout["x"] * width + gap))
        oy = int(round(layout["y"] * height + gap))

        filter_parts.append(
            f"[{input_idx}:v]"
            f"setpts=(PTS-STARTPTS)/{speed:.3f},"
            f"scale={sw}:{sh}:force_original_aspect_ratio=increase,"
            f"crop={sw}:{sh},setsar=1,format=yuv420p"
            f"[v{input_idx}]"
        )
        next_label = f"base{input_idx}"
        filter_parts.append(
            f"[{last_label}][v{input_idx}]overlay=x={ox}:y={oy}:shortest=0:eof_action=pass[{next_label}]"
        )
        last_label = next_label

    post_filters = []
    cf = get_color_filter(color_look)
    if cf:
        post_filters.append(cf)
    apply_mask_filters(post_filters, mask_mode, width, height)
    if overlay_text:
        esc = escape_drawtext(overlay_text)
        post_filters.append(
            f"drawtext=text='{esc}':fontcolor=white:fontsize=42:"
            f"x=(w-text_w)/2:y=h-110:box=1:boxcolor=black@0.45:boxborderw=14"
        )
    if post_filters:
        filter_parts.append(f"[{last_label}]{','.join(post_filters)}[vpost]")
        last_label = "vpost"

    next_input_idx = len(active_inputs) + 1
    if mask_mode in ("circle", "rounded", "pen_manual"):
        mask_png = generate_mask_png(width, height, mask_mode, mask_feather, polygon_points)
        if mask_png:
            temp_files.append(mask_png)
            cmd.extend(["-loop", "1", "-t", f"{duration:.3f}", "-i", mask_png])
            filter_parts.append(f"[{last_label}][{next_input_idx}:v]overlay=0:0:shortest=1[vmask]")
            last_label = "vmask"
            next_input_idx += 1

    audio_args = ["-an"]
    if audio_path and os.path.isfile(audio_path):
        cmd.extend(["-i", audio_path])
        fade_st = max(0.0, duration - 1.5)
        filter_parts.append(f"[{next_input_idx}:a]atrim=duration={duration:.3f},afade=t=out:st={fade_st:.3f}:d=1.5[aout]")
        audio_args = ["-map", "[aout]", "-c:a", "aac", "-b:a", "192k"]

    cmd.extend([
        "-filter_complex", ";".join(filter_parts),
        "-map", f"[{last_label}]",
        *audio_args,
        "-t", f"{duration:.3f}",
        "-c:v", "libx264",
        "-preset", "fast",
        "-crf", "20",
        "-pix_fmt", "yuv420p",
        "-threads", "4",
        "-movflags", "+faststart",
        out_path,
    ])
    return cmd, None


# =============================================================================
# LOCAL HTTP SERVER DENGAN RANGE REQUEST (PREVIEW MULUS RAM 8GB)
# =============================================================================
class MediaRangeHandler(BaseHTTPRequestHandler):
    def log_message(self, format, *args):
        return

    def do_GET(self):
        parsed = urlparse(self.path)
        if parsed.path.startswith("/media/"):
            media_id = parsed.path[len("/media/"):].split("/", 1)[0]
            file_path = get_media_path(media_id)
            if not file_path or not os.path.isfile(file_path):
                self.send_error(404, "Media not found")
                return
            self._serve_file_with_range(file_path)
            return

        if parsed.path in ("/", "/ui.html"):
            ui_path = BASE_DIR / "ui.html"
            if not ui_path.is_file():
                self.send_error(404, "ui.html not found")
                return
            data = ui_path.read_bytes()
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(data)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(data)
            return

        self.send_error(404, "Not found")

    def _serve_file_with_range(self, file_path):
        file_size = os.path.getsize(file_path)
        ctype = mimetypes.guess_type(file_path)[0] or "application/octet-stream"
        range_header = self.headers.get("Range")
        start, end, status = 0, file_size - 1, 200

        if range_header:
            m = re.match(r"bytes=(\d*)-(\d*)", range_header.strip())
            if m:
                start_str, end_str = m.group(1), m.group(2)
                if start_str:
                    start = int(start_str)
                if end_str:
                    end = min(int(end_str), file_size - 1)
                if start > end or start >= file_size:
                    self.send_response(416)
                    self.send_header("Content-Range", f"bytes */{file_size}")
                    self.end_headers()
                    return
                status = 206

        length = max(0, end - start + 1)
        try:
            self.send_response(status)
            self.send_header("Content-Type", ctype)
            self.send_header("Accept-Ranges", "bytes")
            self.send_header("Content-Length", str(length))
            if status == 206:
                self.send_header("Content-Range", f"bytes {start}-{end}/{file_size}")
            self.send_header("Cache-Control", "no-cache")
            self.end_headers()
            with open(file_path, "rb") as f:
                f.seek(start)
                remaining = length
                while remaining > 0:
                    chunk = f.read(min(256 * 1024, remaining))
                    if not chunk:
                        break
                    self.wfile.write(chunk)
                    remaining -= len(chunk)
        except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError):
            pass


def start_local_server():
    global _HTTP_SERVER, _HTTP_PORT
    if _HTTP_SERVER is not None:
        return _HTTP_PORT
    sock = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    sock.bind(("127.0.0.1", 0))
    _HTTP_PORT = sock.getsockname()[1]
    sock.close()
    _HTTP_SERVER = ThreadingHTTPServer(("127.0.0.1", _HTTP_PORT), MediaRangeHandler)
    threading.Thread(target=_HTTP_SERVER.serve_forever, daemon=True).start()
    return _HTTP_PORT


# =============================================================================
# API PYTHON <-> UI (TANPA MENYIMPAN REFERENSI WINDOW DI SELF)
# =============================================================================
class StudioAPI:
    def get_env_status(self):
        ffmpeg_path = find_binary("ffmpeg")
        ffprobe_path = find_binary("ffprobe")
        return {
            "ok": True,
            "app": APP_NAME,
            "version": APP_VERSION,
            "ffmpeg": bool(ffmpeg_path),
            "ffprobe": bool(ffprobe_path),
            "pillow": HAS_PIL,
            "models_dir_exists": MODELS_DIR.is_dir(),
            "presets": GRID_PRESETS,
            "transitions": TRANSITION_TYPES,
            "color_looks": COLOR_LOOKS,
            "mask_modes": MASK_MODES,
            "log_file": str(LOG_FILE),
        }

    def pick_clip(self, allow_multiple=False):
        if _APP_WINDOW is None:
            return {"ok": False, "error": "Jendela aplikasi belum siap."}
        try:
            safe_types = sanitize_file_types(MEDIA_FILE_TYPES)
            result = _APP_WINDOW.create_file_dialog(
                get_dialog_mode("open"),
                allow_multiple=bool(allow_multiple),
                file_types=safe_types,
            )
            if not result:
                return {"ok": True, "cancelled": True, "items": []}
            paths = list(result) if isinstance(result, (list, tuple)) else [str(result)]
            items = []
            for p in paths:
                if not p or not os.path.isfile(p):
                    continue
                mid = register_media(p)
                meta = probe_media(p)
                meta["id"] = mid
                meta["url"] = f"http://127.0.0.1:{_HTTP_PORT}/media/{mid}"
                items.append(meta)
            return {"ok": True, "cancelled": False, "items": items}
        except Exception as exc:
            log_error("Gagal memilih klip", exc)
            return {"ok": False, "error": str(exc)}

    def pick_audio(self):
        if _APP_WINDOW is None:
            return {"ok": False, "error": "Jendela aplikasi belum siap."}
        try:
            safe_types = sanitize_file_types(AUDIO_FILE_TYPES)
            result = _APP_WINDOW.create_file_dialog(
                get_dialog_mode("open"),
                allow_multiple=False,
                file_types=safe_types,
            )
            if not result:
                return {"ok": True, "cancelled": True, "item": None}
            p = result[0] if isinstance(result, (list, tuple)) else str(result)
            if not os.path.isfile(p):
                return {"ok": False, "error": "File audio tidak ditemukan."}
            mid = register_media(p)
            meta = probe_media(p)
            meta["id"] = mid
            meta["url"] = f"http://127.0.0.1:{_HTTP_PORT}/media/{mid}"
            return {"ok": True, "cancelled": False, "item": meta}
        except Exception as exc:
            log_error("Gagal memilih audio", exc)
            return {"ok": False, "error": str(exc)}

    def pick_export_path(self, default_name="mndlstudio_output.mp4"):
        if _APP_WINDOW is None:
            return {"ok": False, "error": "Jendela aplikasi belum siap."}
        try:
            safe_types = sanitize_file_types(EXPORT_FILE_TYPES)
            result = _APP_WINDOW.create_file_dialog(
                get_dialog_mode("save"),
                save_filename=default_name,
                file_types=safe_types,
            )
            if not result:
                return {"ok": True, "cancelled": True, "path": ""}
            path = result[0] if isinstance(result, (list, tuple)) else str(result)
            if not path.lower().endswith(".mp4"):
                path += ".mp4"
            return {"ok": True, "cancelled": False, "path": path}
        except Exception as exc:
            log_error("Gagal memilih lokasi simpan", exc)
            return {"ok": False, "error": str(exc)}

    def export_scene(self, payload):
        ffmpeg = find_binary("ffmpeg")
        if not ffmpeg:
            return {
                "ok": False,
                "error": "ffmpeg.exe tidak ditemukan. Letakkan ffmpeg.exe di folder yang sama dengan mndlstudio.exe.",
            }
        temp_files = []
        try:
            out_path = str(payload.get("output_path") or "").strip()
            if not out_path:
                return {"ok": False, "error": "Lokasi file output belum dipilih."}

            mode = payload.get("mode", "timeline")
            if mode == "timeline":
                cmd, err = build_timeline_cmd(ffmpeg, payload, temp_files)
            else:
                cmd, err = build_grid_cmd(ffmpeg, payload, temp_files)

            if err:
                return {"ok": False, "error": err}

            creationflags = subprocess.CREATE_NO_WINDOW if os.name == "nt" else 0
            proc = subprocess.run(cmd, capture_output=True, text=True, creationflags=creationflags)
            if proc.returncode != 0:
                log_error(f"FFmpeg render gagal ({mode}):\n{proc.stderr[-2500:]}")
                return {"ok": False, "error": f"Render FFmpeg gagal. Cek {LOG_FILE.name} untuk detail."}

            return {"ok": True, "path": out_path}
        except Exception as exc:
            log_error("Gagal export scene", exc)
            return {"ok": False, "error": str(exc)}
        finally:
            for tf in temp_files:
                try:
                    if os.path.exists(tf):
                        os.remove(tf)
                except Exception:
                    pass

    def open_error_log(self):
        try:
            if not LOG_FILE.exists():
                LOG_FILE.write_text("", encoding="utf-8")
            if os.name == "nt":
                os.startfile(str(LOG_FILE))
            return {"ok": True, "path": str(LOG_FILE)}
        except Exception as exc:
            return {"ok": False, "error": str(exc)}


def main():
    global _APP_WINDOW
    port = start_local_server()
    api = StudioAPI()
    url = f"http://127.0.0.1:{port}/ui.html"

    if webview is None:
        print(f"pywebview tidak terpasang. Buka manual: {url}")
        try:
            while True:
                time.sleep(1)
        except KeyboardInterrupt:
            return

    _APP_WINDOW = webview.create_window(
        f"{APP_NAME} v{APP_VERSION}",
        url=url,
        js_api=api,
        width=1380,
        height=850,
        min_size=(1060, 700),
        background_color="#0f1115",
    )
    webview.start(debug=False)


if __name__ == "__main__":
    main()
