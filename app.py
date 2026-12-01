import os
import re
import json
import time
import html
import logging
import shutil
import queue
import threading
import unicodedata
from datetime import datetime, timedelta
from types import SimpleNamespace
from zoneinfo import ZoneInfo

import requests

from telebot import TeleBot, types
from telebot.types import (
    InputMediaPhoto, InputMediaVideo, InputMediaDocument, InputMediaAudio,
    BotCommand, BotCommandScopeDefault, BotCommandScopeChat,
)

logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s [%(levelname)s] %(threadName)s: %(message)s",
)

MOSCOW_TZ = ZoneInfo("Europe/Moscow")
SAVE_LOCK = threading.Lock()

E_BOT = "🐖"
E_QUEUE = "🗓"
E_WAIT = "🕒"
E_DONE = "🎉"
E_OK = "✅"
E_NO = "❌"
E_DEL = "🗑"
E_BAN = "⛔"
E_MSG = "✉️"
E_FILE = "📎"
E_WARN = "⚠️"
E_STAT = "📊"
E_NOW = "⚡"
E_USER = "👤"
E_AUTO = "🤖"
E_CH = "📢"

AUTO_APPROVE_SECONDS = 24 * 60 * 60
COLLECT_SECONDS = 2.0
TAG_WAIT_SECONDS = 1800
CAPTION_LIMIT = 1024
ALBUM_LIMIT = 10
MAX_RETRIES = 5
SYNC_PAUSE_SECONDS = 3.0
HELD_LIMIT = 30
CARD_RETRY_SECONDS = 300
BACKUP_KEEP_DAYS = 7

UNSUPPORTED_TYPES = [
    "sticker", "poll", "location", "venue", "contact", "dice", "game",
    "story", "checklist", "paid_media",
]
UNSUPPORTED_TEXT = (
    f"{E_WARN} <b>Такой формат не поддерживается, тейк не отправлен.</b>\n"
    "<i>Можно прислать текст, фото, видео, гифку, файл, аудио, голосовое или кружок.</i>"
)

LONG_TEXT_WARNING = (
    f"{E_WARN} Текст слишком большой. Текст и вложения будут отправлены отдельно. "
    "Если вас это не устраивает, то сократите текст до 1к символов, либо оберните тейк, "
    "используя функцию «статья». Либо отправьте в поддержку с 1 вложением."
)

FOREIGN_CHARS = re.compile(
    "[\u0621-\u064a\u0904-\u0939\u0e01-\u0e30\u1100-\u11ff\u3040-\u30ff\u3100-\u318f"
    "\u3400-\u4dbf\u4e00-\u9fff\uac00-\ud7af\uf900-\ufaff\uff66-\uff9f\U00020000-\U0003ffff]"
)
SPAM_PATTERNS = [
    r"распростр?аните",
    r"распростр?аняйте",
    r"(?:помогите|помоги|прошу|просьба|нужно|надо|срочно|максимальн\w*)\W+(?:\w+\W+){0,3}?распростр?ан",
    r"живодер",
]
LOOKALIKES = str.maketrans("aeopcxyk", "аеорсхук")


def normalize_spam(text):
    text = unicodedata.normalize("NFKC", text or "").lower().replace("ё", "е")
    text = "".join(c for c in text if unicodedata.category(c) not in ("Cf", "Mn"))
    return re.sub(r"(\w)\1+", r"\1", text.translate(LOOKALIKES))


def spam_reason(text, extra_phrases=(), foreign_limit=5):
    plain = html.unescape(re.sub(r"<[^>]+>", "", text or ""))
    if foreign_limit > 0 and len(FOREIGN_CHARS.findall(plain)) >= foreign_limit:
        return "иероглифы или другая посторонняя письменность"
    norm = normalize_spam(plain)
    if any(re.search(p, norm) for p in SPAM_PATTERNS):
        return "запрещённые фразы"
    if any(normalize_spam(p) in norm for p in extra_phrases if p.strip()):
        return "запрещённые фразы"
    return None


def rich_plain_text(node):
    skip = {"type", "file_id", "file_unique_id", "url", "mime_type", "file_name"}
    if isinstance(node, str):
        return node
    if isinstance(node, dict):
        node = [v for k, v in node.items() if k not in skip]
    if isinstance(node, list):
        return "".join(rich_plain_text(v) for v in node)
    return ""


def media_items(entry):
    if entry.get("media"):
        return entry["media"]
    m_type = entry.get("media_type")
    if not m_type:
        return []
    return [[m_type, f, entry.get("has_spoiler", False)] for f in entry.get("file_ids", [])]


def media_family(m_type):
    return "visual" if m_type in ("photo", "video") else m_type


def split_takes(parts):
    units, groups = [], {}
    for p in sorted(parts, key=lambda p: p["msg_id"]):
        if p.get("gid"):
            if p["gid"] not in groups:
                groups[p["gid"]] = []
                units.append(groups[p["gid"]])
            groups[p["gid"]].append(p)
        else:
            units.append([p])

    takes = []
    for unit in units:
        media = [[p["type"], p["file_id"], p["spoiler"]] for p in unit if p.get("file_id")]
        text = "\n\n".join(p["text"] for p in unit if p.get("text"))
        rich = unit[0].get("rich")
        cur = {"msg_id": unit[0]["msg_id"], "media": media, "text": text, "rich": rich,
               "msg_ids": [p["msg_id"] for p in unit],
               "last_album": len(media) if unit[0].get("gid") else 0}
        prev = takes[-1] if takes else None
        if prev and not rich and not prev["rich"]:
            overflow = (
                prev["last_album"] == ALBUM_LIMIT and cur["last_album"] and not text
                and media_family(prev["media"][-1][0]) == media_family(media[0][0])
            )
            text_then_media = not prev["media"] and visible_len(prev["text"]) > CAPTION_LIMIT and media and not text
            media_then_text = prev["media"] and not prev["text"] and not media and visible_len(text) > CAPTION_LIMIT
            if overflow or text_then_media or media_then_text:
                prev["media"] += media
                prev["msg_ids"] += cur["msg_ids"]
                prev["text"] = prev["text"] or text
                prev["last_album"] = cur["last_album"]
                continue
        takes.append(cur)
    return takes


MEDIA_LABELS = {
    "photo": "🖼 фото", "video": "🎬 видео", "document": "📄 файл",
    "audio": "🎵 аудио", "voice": "🎙 голосовое", "animation": "🎞 гифка",
    "video_note": "⭕ кружок",
}


def media_summary(entry):
    if entry.get("rich"):
        return "📰 статья"
    counts = {}
    for item in media_items(entry):
        counts[item[0]] = counts.get(item[0], 0) + 1
    return " · ".join(
        MEDIA_LABELS.get(t, f"{E_FILE} вложение") + (f" ×{n}" if n > 1 else "")
        for t, n in counts.items()
    )


USER_COMMANDS = [
    BotCommand("start", "Начать"),
]
ADMIN_COMMANDS = [
    BotCommand("queue", "Очередь постов"),
    BotCommand("banlist", "Список банов"),
    BotCommand("ban", "Забанить по ID"),
    BotCommand("unban", "Разбанить по ID"),
    BotCommand("broadcast", "Рассылка"),
    BotCommand("start", "Приветствие"),
]


def safe_preview(text_html, limit=500):
    if not text_html:
        return ""
    plain = html.unescape(re.sub(r"<[^>]+>", "", text_html)).strip()
    if len(plain) > limit:
        plain = plain[:limit].rstrip() + "…"
    return html.escape(plain)


def published_text(link):
    return f"{E_DONE} <b><a href=\"{link}\">Тейк опубликован!</a></b>"


def visible_len(text_html):
    plain = html.unescape(re.sub(r"<[^>]+>", "", text_html or ""))
    return len(plain.encode("utf-16-le")) // 2


def msk_time(entry):
    return datetime.fromisoformat(entry["publish_time"]).strftime("%d.%m %H:%M")


def run_bot(config):
    name = config.get("name", "Unknown")
    token = config.get("BOT_TOKEN", "").strip().strip('"').strip("'").strip()
    if not token or ":" not in token:
        logging.error(f"[{name}] Неверный токен.")
        return

    channel_id = config.get("CHANNEL_ID")
    channel_url = config.get("CHANNEL_URL", "").strip()
    admin_chat_id = config.get("ADMIN_CHAT_ID")
    admin_ids = config.get("ADMIN_IDS", [])
    sig_template = config.get("SIGNATURE_TEMPLATE", "#тейк").replace("\\n", "\n")
    welcome_text = config.get("WELCOME_TEXT", "Отправьте свой тейк").replace("\\n", "\n")

    reply_buttons = config.get("REPLY_BUTTONS", [])

    post_gap = config.get("POST_GAP_MINUTES", 30)
    if post_gap <= 0: post_gap = 30
    window_start = config.get("WINDOW_START", 8)
    window_end = config.get("WINDOW_END", 22)
    if window_end <= window_start or window_start < 0 or window_end > 24:
        window_start, window_end = 8, 22
    show_sender = config.get("SHOW_SENDER", False)
    spam_phrases = config.get("SPAM_PHRASES", [])
    foreign_limit = config.get("FOREIGN_CHARS_LIMIT", 5)
    hashtag_menu = [{"text": b.get("text") or b["tag"], "tag": b["tag"]}
                    for b in config.get("HASHTAG_MENU", []) if isinstance(b, dict) and b.get("tag")]

    bot_id = token.split(':')[0]
    os.makedirs("data", exist_ok=True)
    queue_file = f"data/queue_{bot_id}.json"
    banned_file = f"data/banned_{bot_id}.json"
    users_file = f"data/users_{bot_id}.json"

    bot = TeleBot(token, parse_mode="HTML", num_threads=8)

    try:
        bot.delete_webhook(drop_pending_updates=False)
    except Exception as e:
        logging.warning(f"[{name}] delete_webhook: {e}")

    def setup_commands():
        try:
            bot.set_my_commands(USER_COMMANDS, scope=BotCommandScopeDefault())
        except Exception as e:
            logging.warning(f"[{name}] set_my_commands (users): {e}")
        targets = set(admin_ids)
        if admin_chat_id:
            targets.add(admin_chat_id)
        for t in targets:
            try:
                bot.set_my_commands(ADMIN_COMMANDS, scope=BotCommandScopeChat(t))
            except Exception as e:
                logging.warning(f"[{name}] set_my_commands (admin {t}): {e}")

    setup_commands()

    _lock = threading.RLock()
    media_buffer = {}
    media_lock = threading.Lock()
    reply_buffer = {}
    admin_send_lock = threading.Lock()
    publishing = set()
    pending_user_reply = {}
    admin_replies = {}
    broadcast_waiting = {}
    broadcast_ready = {}
    ui_lock = threading.RLock()
    sync_queue = queue.Queue()
    sync_pending = set()
    sending_cards = set()
    digest_hour = config.get("DIGEST_HOUR", 10)

    def load_json(filepath, default):
        for path in (filepath, filepath + ".bak"):
            if not os.path.exists(path):
                continue
            try:
                with open(path, "r", encoding="utf-8") as f:
                    data = json.load(f)
                if path != filepath:
                    logging.warning(f"[{name}] База восстановлена из копии {path}")
                return data
            except Exception as e:
                logging.error(f"Ошибка чтения {path}: {e}")
                try: os.replace(path, f"{path}.corrupt-{int(time.time())}")
                except OSError: pass
        return default

    def save_json(filepath, data):
        with SAVE_LOCK:
            tmp = f"{filepath}.{threading.get_ident()}.tmp"
            try:
                with open(tmp, "w", encoding="utf-8") as f:
                    json.dump(data, f, ensure_ascii=False, indent=2)
                    f.flush()
                    os.fsync(f.fileno())
                if os.path.exists(filepath):
                    shutil.copyfile(filepath, filepath + ".bak.tmp")
                    os.replace(filepath + ".bak.tmp", filepath + ".bak")
                os.replace(tmp, filepath)
                return True
            except Exception as e:
                logging.error(f"Ошибка сохранения {filepath}: {e}")
                if os.path.exists(tmp):
                    try: os.remove(tmp)
                    except OSError: pass
                return False

    BANNED_USERS = set(load_json(banned_file, []))
    queue_state = load_json(queue_file, {"queue": [], "next_slot": None, "counter": 0})
    ALL_USERS = set(load_json(users_file, []))

    queue_state.setdefault("queue", [])
    queue_state.setdefault("inbox", {})
    queue_state.setdefault("reply_prompts", {})
    queue_state.setdefault("held", {})
    queue_state["counter"] = max([queue_state.get("counter", 0)] + [e.get("take_id", 0) for e in queue_state["queue"]])
    for old in queue_state["queue"]:
        old.setdefault("created_at", time.time())
        if old.get("status") != "approved" or not old.get("publish_time"):
            old["status"] = "pending"

    def is_admin_chat(chat):
        if not admin_chat_id or not chat:
            return False
        target = str(admin_chat_id).strip()
        if target.startswith("@"):
            return (chat.username or "").lower() == target[1:].lower()
        return str(chat.id) == target

    def is_staff(user, chat):
        return user.id in admin_ids or is_admin_chat(chat)

    def api(method, *args, **kwargs):
        for attempt in range(5):
            try:
                return method(*args, **kwargs)
            except Exception as e:
                if getattr(e, "error_code", None) != 429 or attempt == 4:
                    raise
                info = getattr(e, "result_json", None) or {}
                wait = info.get("parameters", {}).get("retry_after", 5)
                logging.warning(f"[{name}] лимит Telegram, жду {wait} с")
                time.sleep(min(wait, 60) + 1)

    def add_user(uid):
        with _lock:
            if uid not in ALL_USERS:
                ALL_USERS.add(uid)
                save_json(users_file, list(ALL_USERS))

    def format_full_text(text_html, entry=None):
        sig = sig_template.strip()
        sender = ""
        if show_sender and entry:
            uid = entry.get("user_id")
            uname = f" @{entry['username']}" if entry.get("username") else ""
            if uid: sender = f'{E_USER} <a href="tg://user?id={uid}">{html.escape(entry.get("first_name") or "—")}</a>{uname}'
        tag = (entry or {}).get("tag", "")
        if tag and tag.lower() in sig.lower():
            tag = ""
        body = text_html.strip() if text_html else ""
        return "\n\n".join(part for part in (body, sender, tag, sig) if part)

    def get_post_url(post_id):
        if not post_id: return ""
        ch_str = str(channel_id)
        if ch_str.startswith("@"):
            return f"https://t.me/{ch_str[1:]}/{post_id}"
        else:
            clean_id = ch_str.replace("-100", "")
            return f"https://t.me/c/{clean_id}/{post_id}"

    def window_bounds(dt):
        day = dt.replace(hour=0, minute=0, second=0, microsecond=0)
        return day + timedelta(hours=window_start), day + timedelta(hours=window_end)

    def clamp_to_window(dt):
        start, end = window_bounds(dt)
        if dt < start: return start
        elif dt >= end: return start + timedelta(days=1)
        return dt

    def free_slot(start, taken):
        gap = timedelta(minutes=post_gap)
        candidate = clamp_to_window(start)
        while True:
            busy = [t for t in taken if abs(t - candidate) < gap]
            if not busy:
                return candidate
            candidate = clamp_to_window(max(busy) + gap)

    def earliest_time():
        now = datetime.now(MOSCOW_TZ)
        last = queue_state.get("last_published")
        if last:
            return max(now, datetime.fromisoformat(last) + timedelta(minutes=post_gap))
        return now

    def scheduled(e):
        return e.get("status") == "approved" and e.get("publish_time") and not e.get("paused")

    def next_free_slot():
        taken = [datetime.fromisoformat(e["publish_time"]) for e in queue_state["queue"] if scheduled(e)]
        return free_slot(earliest_time(), taken)

    def request_sync(tid):
        with _lock:
            if tid not in sync_pending:
                sync_pending.add(tid)
                sync_queue.put(tid)

    def reschedule():
        with _lock:
            start = earliest_time()
            items = sorted((e for e in queue_state["queue"] if scheduled(e) and e["take_id"] not in publishing),
                           key=lambda e: datetime.fromisoformat(e["publish_time"]))
            taken, changed = [], []
            for e in items:
                begin = start
                if e.get("not_before"):
                    begin = max(begin, datetime.fromisoformat(e["not_before"]))
                slot = free_slot(begin, taken)
                taken.append(slot)
                if abs((slot - datetime.fromisoformat(e["publish_time"])).total_seconds()) >= 60:
                    changed.append(e["take_id"])
                e["publish_time"] = slot.isoformat()
            save_json(queue_file, queue_state)
        for tid in changed:
            request_sync(tid)

    def sync_loop():
        while True:
            tid = sync_queue.get()
            try:
                with _lock:
                    sync_pending.discard(tid)
                with ui_lock:
                    with _lock:
                        entry = find_entry(tid)
                        busy = tid in publishing
                    if entry and not busy:
                        refresh_admin_card(entry)
                        if scheduled(entry):
                            notify_user_approved(entry)
                time.sleep(SYNC_PAUSE_SECONDS)
            except Exception as e:
                logging.exception(f"[{name}] обновление статусов #{tid}: {e}")

    def find_entry(tid):
        return next((e for e in queue_state["queue"] if e.get("take_id") == tid), None)

    def approve(tid, who, auto=False):
        with _lock:
            entry = find_entry(tid)
            if not entry or entry.get("status") == "approved" or tid in publishing:
                return None
            entry["publish_time"] = next_free_slot().isoformat()
            entry["status"] = "approved"
            entry["approved_by"] = who
            entry["auto"] = auto
            save_json(queue_file, queue_state)
            return entry

    def check_sub(uid):
        """True — подписан, False — нет, None — проверить не удалось."""
        if not channel_url: return True
        try:
            member = api(bot.get_chat_member, channel_id, uid)
        except Exception as e:
            logging.error(f"[{name}] проверка подписки {uid}: {e}")
            return None
        if member.status == "restricted":
            return bool(getattr(member, "is_member", False))
        return member.status in ("creator", "administrator", "member")

    def subscribe_kb():
        kb = types.InlineKeyboardMarkup()
        kb.add(types.InlineKeyboardButton(f"{E_CH} Подписаться", url=channel_url),
               types.InlineKeyboardButton("🔄 Я подписался", callback_data="check_sub"))
        return kb

    def send_chunk(chat_id, chunk, caption):
        if len(chunk) > 1:
            classes = {"photo": InputMediaPhoto, "video": InputMediaVideo,
                       "document": InputMediaDocument, "audio": InputMediaAudio}
            media = []
            for i, (m_type, file_id, spoiler) in enumerate(chunk):
                kwargs = {"media": file_id}
                if i == 0 and caption:
                    kwargs.update(caption=caption, parse_mode="HTML")
                if m_type in ("photo", "video"):
                    kwargs["has_spoiler"] = spoiler
                media.append(classes[m_type](**kwargs))
            return api(bot.send_media_group, chat_id, media)[0].message_id
        m_type, f, spoiler = chunk[0]
        if m_type == "photo": msg = api(bot.send_photo, chat_id, f, caption=caption, has_spoiler=spoiler)
        elif m_type == "video": msg = api(bot.send_video, chat_id, f, caption=caption, has_spoiler=spoiler)
        elif m_type == "animation": msg = api(bot.send_animation, chat_id, f, caption=caption, has_spoiler=spoiler)
        elif m_type == "document": msg = api(bot.send_document, chat_id, f, caption=caption)
        elif m_type == "audio": msg = api(bot.send_audio, chat_id, f, caption=caption)
        elif m_type == "voice": msg = api(bot.send_voice, chat_id, f, caption=caption)
        elif m_type == "video_note": msg = api(bot.send_video_note, chat_id, f)
        else: raise ValueError(f"Неизвестный тип вложения: {m_type}")
        return msg.message_id

    def make_chunks(items):
        chunks = []
        for item in items:
            last = chunks[-1] if chunks else None
            family = media_family(item[0])
            if (last and len(last) < ALBUM_LIMIT and family in ("visual", "document", "audio")
                    and media_family(last[0][0]) == family):
                last.append(item)
            else:
                chunks.append([item])
        return chunks

    def deliver_post(chat_id, entry, progress=None):
        full_text = format_full_text(entry.get("text_html", ""), entry)
        items = media_items(entry)
        no_preview = types.LinkPreviewOptions(is_disabled=True)
        rich = entry.get("rich")

        if not items and not rich:
            return api(bot.send_message, chat_id, full_text, link_preview_options=no_preview).message_id

        post_id = progress.get("posted_id") if progress else None
        sent = progress.get("sent_count", len(items) if post_id else 0) if progress else 0
        separate_text = bool(rich) or visible_len(full_text) > CAPTION_LIMIT or items[0][0] == "video_note"

        def remember():
            if progress is not None:
                with _lock:
                    progress["posted_id"] = post_id
                    progress["sent_count"] = sent
                    save_json(queue_file, queue_state)

        if rich:
            if not post_id:
                post_id = api(bot.copy_message, chat_id, entry["chat_id"], entry["msg_id"]).message_id
                remember()
        else:
            done = 0
            for chunk in make_chunks(items):
                done += len(chunk)
                if done <= sent:
                    continue
                caption = None if separate_text or post_id else full_text
                first_id = send_chunk(chat_id, chunk, caption)
                post_id = post_id or first_id
                sent = done
                remember()

        if separate_text and full_text:
            api(bot.send_message, chat_id, full_text, reply_to_message_id=post_id, link_preview_options=no_preview)
        return post_id

    def published_state(link, who=None):
        by = f" · {who}" if who else ""
        return f"{E_DONE} <a href=\"{link}\">опубликован</a>{by}"

    def status_block(entry, state=None):
        tid = entry["take_id"]
        approved = entry.get("status") == "approved" and entry.get("publish_time")
        if state:
            title = f"<b>Тейк #{tid}</b>"
        elif not approved:
            title = f"📝 <b>Новый тейк на проверку (#{tid})</b>"
        elif entry.get("auto"):
            title = f"{E_NOW} <b>Автопринят тейк #{tid}</b>"
        else:
            title = f"{E_OK} <b>Принят тейк #{tid}</b> · {entry.get('approved_by', '—')}"
        author = html.escape(entry.get("first_name") or "—")
        uname = f" (@{html.escape(entry['username'])})" if entry.get("username") else ""
        lines = [title, f"{E_USER} от {author}{uname} (ID: <code>{entry['user_id']}</code>)"]
        if entry.get("spam_reason") and not state and not approved:
            lines.append(f"{E_WARN} <b>Спам-фильтр:</b> {entry['spam_reason']}. Сам не примется.")
        if state:
            lines.append(state)
        elif approved and entry.get("paused"):
            lines.append("⏸ <b>На паузе из-за ошибки.</b> Проверь канал, потом можно нажать «Сейчас».")
        elif approved:
            lines.append(f"📅 Публикация: {msk_time(entry)} (мск)")
        if entry.get("last_error"):
            lines.append(f"{E_WARN} <i>Ошибка публикации:</i> {html.escape(entry['last_error'][:200])}")
        return "\n".join(lines)

    def build_admin_card(entry, state=None, note=None):
        tid = entry["take_id"]
        approved = entry.get("status") == "approved"
        blocks = []
        if entry.get("card_has_post", True):
            post = format_full_text(entry.get("text_html", ""), entry)
            if visible_len(post) > 3500:
                post = safe_preview(entry.get("text_html", ""), 2800) + "\n\n<i>(текст сокращён в превью)</i>"
            blocks.append(post)
        blocks.append(status_block(entry, state))
        if note:
            blocks.append(note)
        text = "\n\n".join(b for b in blocks if b)

        kb = types.InlineKeyboardMarkup()
        publish = types.InlineKeyboardButton(f"{E_NOW} Сейчас", callback_data=f"adm_pub:{tid}")
        if approved:
            kb.row(publish, types.InlineKeyboardButton(f"{E_NO} Отменить", callback_data=f"adm_cancel:{tid}"))
        else:
            kb.row(
                types.InlineKeyboardButton(f"{E_OK} Принять", callback_data=f"adm_queue:{tid}"),
                types.InlineKeyboardButton(f"{E_NO} Отклонить", callback_data=f"adm_cancel:{tid}")
            )
            kb.row(publish, types.InlineKeyboardButton(f"{E_MSG} Ответить", callback_data=f"areply:{entry['user_id']}:{tid}"))
        kb.row(types.InlineKeyboardButton("🚫 ЗАБАНИТЬ", callback_data=f"adm_ban:{tid}"))
        return text, kb

    def refresh_admin_card(entry, state=None, kb="auto", message_id=None):
        target = message_id or entry.get("admin_msg_id")
        if not admin_chat_id or not target:
            return
        with ui_lock:
            text, auto_kb = build_admin_card(entry, state)
            markup = auto_kb if kb == "auto" else kb
            try:
                api(bot.edit_message_text, text, admin_chat_id, target, reply_markup=markup,
                    link_preview_options=types.LinkPreviewOptions(is_disabled=True))
            except Exception as e:
                logging.warning(f"[{name}] refresh_admin_card: {e}")

    def edit_admin_card(call, status_text, kb=None):
        try:
            base = call.message.html_text or ""
            new_text = f"{base}\n\n{status_text}" if base else status_text
            bot.edit_message_text(new_text, call.message.chat.id, call.message.message_id, reply_markup=kb)
        except Exception:
            try: bot.edit_message_reply_markup(call.message.chat.id, call.message.message_id, reply_markup=kb)
            except Exception as e: logging.warning(f"[{name}] edit_admin_card: {e}")

    def notify_admin(entry):
        if not admin_chat_id: return None
        with admin_send_lock:
            try:
                no_preview = types.LinkPreviewOptions(is_disabled=True)
                reply_to, failed = None, None
                entry["card_has_post"] = False
                try:
                    reply_to = deliver_post(admin_chat_id, entry)
                except Exception as e:
                    logging.error(f"[{name}] предпросмотр #{entry['take_id']}: {e}")
                    failed = f"{E_WARN} <b>Не удалось показать тейк целиком:</b> {html.escape(str(e)[:200])}"
                    entry["card_has_post"] = True

                text, kb = build_admin_card(entry, note=failed)
                try:
                    card = api(bot.send_message, admin_chat_id, text, reply_markup=kb,
                               reply_to_message_id=reply_to, link_preview_options=no_preview)
                except Exception:
                    card = api(bot.send_message, admin_chat_id, text, reply_markup=kb,
                               link_preview_options=no_preview)
                return card.message_id
            except Exception as e:
                logging.error(f"[{name}] Ошибка при отправке админу: {e}")
                return None

    def publish_take(tid, who=None):
        with _lock:
            entry = find_entry(tid)
            if not entry or tid in publishing or entry["user_id"] in BANNED_USERS:
                return None, None
            publishing.add(tid)
        try:
            try:
                post_id = deliver_post(channel_id, entry, progress=entry)
            except Exception as e:
                logging.error(f"[{name}] Ошибка публикации #{tid}: {e}")
                # ReadTimeout: пост мог уже уйти, поэтому сами не повторяем.
                unsure = isinstance(e, requests.exceptions.ReadTimeout)
                code = (getattr(e, "error_code", None)
                        or getattr(getattr(e, "result", None), "status_code", None))
                temporary = (isinstance(e, requests.exceptions.ConnectionError)
                             or code == 429 or (isinstance(code, int) and code >= 500))
                with _lock:
                    entry["last_error"] = str(e)
                    entry["retry_count"] = entry.get("retry_count", 0) + 1
                    if not temporary and not unsure:
                        entry["hard_errors"] = entry.get("hard_errors", 0) + 1
                    pause = unsure or entry.get("hard_errors", 0) >= MAX_RETRIES
                    just_paused = pause and entry.get("status") == "approved" and not entry.get("paused")
                    if just_paused:
                        entry["paused"] = True
                    save_json(queue_file, queue_state)
                if just_paused and admin_chat_id:
                    why = ("Telegram не ответил вовремя. Проверь, не вышел ли пост." if unsure
                           else f"{MAX_RETRIES} ошибок. Подробности: /queue")
                    try: api(bot.send_message, admin_chat_id, f"{E_WARN} <b>Тейк #{tid} на паузе:</b> {why}")
                    except Exception as err: logging.warning(f"[{name}] сообщение о паузе: {err}")
                return entry, None
            with _lock:
                if who and not entry.get("approved_by"):
                    entry["approved_by"] = who
                queue_state["last_published"] = datetime.now(MOSCOW_TZ).isoformat()
                remove_from_queue(tid, "опубликован")
            entry.pop("last_error", None)
            return entry, get_post_url(post_id)
        finally:
            with _lock:
                publishing.discard(tid)

    def remove_from_queue(tid, reason):
        with _lock:
            queue_state["queue"] = [e for e in queue_state["queue"] if e.get("take_id") != tid]
            save_json(queue_file, queue_state)
        logging.info(f"[{name}] Тейк #{tid} убран из базы: {reason}")

    def take_away(tid, reason):
        with _lock:
            entry = find_entry(tid)
            if not entry or tid in publishing:
                return None
            remove_from_queue(tid, reason)
            return entry

    def notify_user_published(entry, link):
        if not entry.get("user_msg_id"):
            return
        with ui_lock:
            try:
                api(bot.edit_message_text, published_text(link), entry["chat_id"], entry["user_msg_id"],
                    disable_web_page_preview=True)
            except Exception as e:
                logging.warning(f"[{name}] статус публикации #{entry['take_id']}: {e}")

    def notify_user_rejected(entry):
        if entry.get("status") == "approved":
            text = f"{E_NO} <b>Тейк снят с публикации.</b>\n<i>Админ снял этот тейк с публикации.</i>"
        else:
            text = f"{E_NO} <b>Тейк отклонён.</b>\n<i>Прочитай правила, прежде чем отправлять снова.</i>"
        with ui_lock:
            if entry.get("user_msg_id"):
                try:
                    api(bot.edit_message_text, text, entry["chat_id"], entry["user_msg_id"])
                    return
                except Exception as e:
                    logging.warning(f"[{name}] статус отклонения: {e}")
        try:
            send_reply(entry["chat_id"], text, entry.get("msg_id"))
        except Exception as e:
            logging.warning(f"[{name}] сообщение об отклонении: {e}")

    def ban_user(uid, who, skip_tid=None):
        """Банит и убирает из очереди все тейки автора. Возвращает их количество."""
        with _lock:
            BANNED_USERS.add(uid)
            save_json(banned_file, list(BANNED_USERS))
            queue_state["held"].pop(str(uid), None)
            removed = [e for e in queue_state["queue"]
                       if e["user_id"] == uid and e["take_id"] not in publishing]
            for e in removed:
                remove_from_queue(e["take_id"], f"автора забанил {who}")
            save_json(queue_file, queue_state)

        def update():
            for e in removed:
                if e["take_id"] != skip_tid:
                    refresh_admin_card(e, f"{E_BAN} автор забанен · {who}", kb=None)
                    notify_user_rejected(e)
                    time.sleep(SYNC_PAUSE_SECONDS)

        threading.Thread(target=update, daemon=True).start()
        reschedule()
        return len(removed)

    def user_cancel_kb(tid):
        return types.InlineKeyboardMarkup().add(
            types.InlineKeyboardButton(f"{E_NO} Отменить тейк", callback_data=f"user_cancel:{tid}")
        )

    def send_reply(chat_id, text, reply_to, **kwargs):
        try:
            return api(bot.send_message, chat_id, text, reply_to_message_id=reply_to, **kwargs)
        except Exception:
            return api(bot.send_message, chat_id, text, **kwargs)

    def approved_text(entry):
        how = " автоматически" if entry.get("auto") else ""
        return f"{E_OK} Тейк принят{how}!\n📅 Публикация: <b>{msk_time(entry)}</b> (мск)."

    def notify_user_approved(entry):
        if not entry.get("user_msg_id"):
            return
        try:
            api(bot.edit_message_text, approved_text(entry), entry["chat_id"], entry["user_msg_id"],
                reply_markup=user_cancel_kb(entry["take_id"]))
        except Exception as e:
            logging.warning(f"[{name}] статус автору #{entry['take_id']}: {e}")

    def send_to_admin(entry):
        tid = entry["take_id"]
        try:
            save_card(entry, notify_admin(entry))
        except Exception as e:
            logging.exception(f"[{name}] карточка #{tid}: {e}")
        finally:
            with _lock:
                sending_cards.discard(tid)

    def warn_long(entry):
        full_len = visible_len(format_full_text(entry.get("text_html", ""), entry))
        if not (media_items(entry) and full_len > CAPTION_LIMIT):
            return
        try:
            send_reply(entry["chat_id"], LONG_TEXT_WARNING, entry["msg_id"])
        except Exception as e:
            logging.warning(f"[{name}] предупреждение о длинном тексте: {e}")

    def tag_kb(tid):
        kb = types.InlineKeyboardMarkup(row_width=2)
        kb.add(*[types.InlineKeyboardButton(b["text"], callback_data=f"tag:{tid}:{i}")
                 for i, b in enumerate(hashtag_menu)])
        kb.row(types.InlineKeyboardButton(f"{E_NO} Отменить тейк", callback_data=f"user_cancel:{tid}"))
        return kb

    def finalize_and_queue(entry, source_ids=()):
        flag_spam(entry)
        waits_tag = bool(hashtag_menu)
        with _lock:
            queue_state["counter"] = queue_state.get("counter", 0) + 1
            entry["take_id"] = queue_state["counter"]
            entry["status"] = "pending"
            entry["created_at"] = time.time()
            entry["publish_time"] = None
            entry["retry_count"] = 0
            if waits_tag:
                entry["awaiting_tag"] = True
                entry["tag_since"] = time.time()
            else:
                sending_cards.add(entry["take_id"])
            queue_state["queue"].append(entry)
            drop_inbox(entry["chat_id"], source_ids)
            saved = save_json(queue_file, queue_state)
        if not saved and admin_chat_id:
            try: bot.send_message(admin_chat_id, f"{E_WARN} <b>База не сохраняется!</b> Проверь место на диске.")
            except Exception as e: logging.error(f"[{name}] предупреждение о базе: {e}")

        tid = entry["take_id"]
        if waits_tag:
            text = f"{E_BOT} <b>Тейк получен.</b>\nВыбери хештег, с которым он выйдет 👇"
            kb = tag_kb(tid)
        else:
            text = f"{E_BOT} <b>Тейк отправлен в желудок админа</b>"
            kb = user_cancel_kb(tid)
        try:
            entry["user_msg_id"] = send_reply(entry["chat_id"], text, entry["msg_id"], reply_markup=kb).message_id
        except Exception as e:
            logging.warning(f"[{name}] статус автору: {e}")
        with _lock:
            save_json(queue_file, queue_state)

        if waits_tag:
            return
        warn_long(entry)
        send_to_admin(entry)

    def save_card(entry, card_id):
        with _lock:
            if card_id:
                entry["admin_msg_id"] = card_id
                entry.setdefault("card_at", time.time())
            else:
                entry["card_try_at"] = time.time()
                entry["card_tries"] = entry.get("card_tries", 0) + 1
            save_json(queue_file, queue_state)

    def drop_inbox(chat_id, ids):
        """Вызывать под _lock. Сохранение делает вызывающий."""
        box = queue_state["inbox"].get(str(chat_id))
        if not box:
            return
        box["parts"] = [p for p in box["parts"] if p["msg_id"] not in ids]
        if not box["parts"]:
            queue_state["inbox"].pop(str(chat_id), None)

    def user_data(user):
        return {"id": user.id, "first_name": user.first_name, "username": user.username}

    def put_inbox(chat_id, user, parts):
        """Вызывать под _lock."""
        box = queue_state["inbox"].setdefault(str(chat_id), {"parts": []})
        box["user"] = user
        known = {p["msg_id"] for p in box["parts"]}
        box["parts"] += [p for p in parts if p["msg_id"] not in known]
        save_json(queue_file, queue_state)

    def start_timer(chat_id, buf):
        """Вызывать под media_lock."""
        buf["gen"] += 1
        if buf["timer"]:
            buf["timer"].cancel()
        buf["timer"] = threading.Timer(COLLECT_SECONDS, process_buffer, args=(chat_id, buf["gen"]))
        buf["timer"].start()

    def collect_part(m, part):
        with media_lock:
            with _lock:
                put_inbox(m.chat.id, user_data(m.from_user), [part])
            buf = media_buffer.setdefault(m.chat.id, {"parts": [], "timer": None, "gen": 0})
            if all(p["msg_id"] != part["msg_id"] for p in buf["parts"]):
                buf["parts"].append(part)
            buf["user"] = m.from_user
            start_timer(m.chat.id, buf)

    def restore_inbox():
        with media_lock:
            with _lock:
                saved = [(int(k), v["user"], list(v["parts"])) for k, v in queue_state["inbox"].items()]
            for chat_id, user, parts in saved:
                buf = media_buffer[chat_id] = {
                    "parts": parts, "timer": None, "gen": 0, "user": SimpleNamespace(**user)}
                start_timer(chat_id, buf)

    def release_held(uid):
        """Забирает отложенный тейк ровно один раз."""
        with _lock:
            held = queue_state["held"].pop(str(uid), None)
            if held:
                put_inbox(held["chat_id"], held["user"], held["parts"])
        return held

    def process_buffer(chat_id, gen):
        with media_lock:
            buf = media_buffer.get(chat_id)
            if not buf or buf["gen"] != gen:
                return
            media_buffer.pop(chat_id)
        user = buf["user"]
        ids = {p["msg_id"] for p in buf["parts"]}
        if user.id in BANNED_USERS:
            with _lock:
                drop_inbox(chat_id, ids)
                save_json(queue_file, queue_state)
            return
        subscribed = check_sub(user.id)
        if not subscribed:
            with _lock:
                held = queue_state["held"].setdefault(str(user.id), {"parts": []})
                held["chat_id"] = chat_id
                held["user"] = {"id": user.id, "first_name": user.first_name, "username": user.username}
                held["parts"] = (held["parts"] + buf["parts"])[-HELD_LIMIT:]
                drop_inbox(chat_id, ids)
                save_json(queue_file, queue_state)
            text = (f"{E_CH} Подпишись на канал и нажми «Я подписался». Тейк сохранён."
                    if subscribed is False else
                    f"{E_WARN} Не получилось проверить подписку. Тейк сохранён, нажми «Я подписался» чуть позже.")
            api(bot.send_message, chat_id, text, reply_markup=subscribe_kb())
            return
        deliver_takes(chat_id, user, buf["parts"])

    def deliver_takes(chat_id, user, parts):
        add_user(user.id)
        try: bot.send_chat_action(chat_id, "typing")
        except Exception as e: logging.debug(f"[{name}] chat_action: {e}")

        for take in split_takes(parts):
            try:
                handle_take(chat_id, user, take)
            except Exception as e:
                logging.exception(f"[{name}] тейк от {user.id} не принят: {e}")
                with _lock:
                    drop_inbox(chat_id, take["msg_ids"])
                    save_json(queue_file, queue_state)
                try: bot.send_message(chat_id, f"{E_WARN} Не удалось принять тейк, отправь его ещё раз.", reply_to_message_id=take["msg_id"])
                except Exception as err: logging.warning(f"[{name}] сообщение об ошибке: {err}")

    def handle_take(chat_id, user, take):
        text_html, media, rich = take["text"], take["media"], take["rich"]
        limit = 4096 - visible_len(sig_template) - 150
        if visible_len(text_html) > limit:
            api(bot.send_message, chat_id,
                f"✂️ Слишком длинно: максимум {limit} символов, у тебя {visible_len(text_html)}.",
                reply_to_message_id=take["msg_id"])
            with _lock:
                drop_inbox(chat_id, take["msg_ids"])
                save_json(queue_file, queue_state)
            return
        entry = {
            "user_id": user.id, "first_name": user.first_name, "username": user.username,
            "chat_id": chat_id, "msg_id": take["msg_id"], "text_html": text_html,
            "media": media
        }
        if rich:
            entry["rich"] = rich
        finalize_and_queue(entry, take["msg_ids"])

    def flag_spam(entry):
        text = rich_plain_text(entry["rich"]) if entry.get("rich") else entry.get("text_html", "")
        reason = spam_reason(text, spam_phrases, foreign_limit)
        if reason:
            entry["spam_reason"] = reason

    def get_inline_buttons():
        if reply_buttons:
            kb = types.InlineKeyboardMarkup(row_width=2)
            btns = [types.InlineKeyboardButton(text=b["text"], url=b["url"]) for b in reply_buttons]
            kb.add(*btns)
            return kb
        return None

    def scheduler_tick():
        now = datetime.now(MOSCOW_TZ)

        with _lock:
            stuck = [e["take_id"] for e in queue_state["queue"]
                     if e["user_id"] in BANNED_USERS and e["take_id"] not in publishing]
            for tid in stuck:
                remove_from_queue(tid, "автор забанен")
        if stuck:
            reschedule()

        with _lock:
            waiting = sorted(
                (e for e in queue_state["queue"]
                 if e.get("status") == "pending" and not e.get("spam_reason")
                 and not e.get("awaiting_tag")
                 and (not admin_chat_id or e.get("admin_msg_id"))
                 and time.time() - e.get("card_at", e.get("created_at", 0)) >= AUTO_APPROVE_SECONDS),
                key=lambda e: e.get("created_at", 0)
            )
        for item in waiting:
            entry = approve(item["take_id"], f"{E_AUTO} бот", auto=True)
            if entry:
                request_sync(entry["take_id"])

        start, end = window_bounds(now)
        if not start <= now < end:
            return
        with _lock:
            last = queue_state.get("last_published")
            if last and now - datetime.fromisoformat(last) < timedelta(minutes=post_gap):
                return
            due = sorted(
                (e for e in queue_state["queue"]
                 if scheduled(e)
                 and datetime.fromisoformat(e["publish_time"]) <= now),
                key=lambda e: e["publish_time"]
            )
        if not due:
            return

        entry, link = publish_take(due[0]["take_id"])
        if not entry:
            return
        if link:
            notify_user_published(entry, link)
            refresh_admin_card(entry, published_state(link), kb=None)
            reschedule()
            return

        tries = entry.get("retry_count", 1)
        with _lock:
            retry_at = datetime.now(MOSCOW_TZ) + timedelta(minutes=min(5 * tries, 60))
            entry["not_before"] = retry_at.isoformat()
            entry["publish_time"] = clamp_to_window(retry_at).isoformat()
            save_json(queue_file, queue_state)
        reschedule()
        request_sync(entry["take_id"])

    def publisher_loop():
        while True:
            try:
                time.sleep(10)
                scheduler_tick()
            except Exception as e:
                logging.exception(f"[{name}] Publisher loop error: {e}")

    def resend_cards():
        with _lock:
            lost = [e for e in queue_state["queue"]
                    if e.get("status") == "pending" and not e.get("admin_msg_id")
                    and not e.get("awaiting_tag")
                    and e["take_id"] not in sending_cards
                    and time.time() - e.get("card_try_at", 0)
                    >= min(CARD_RETRY_SECONDS * 2 ** min(e.get("card_tries", 0), 7), 6 * 3600)]
            sending_cards.update(e["take_id"] for e in lost)
        for entry in lost:
            tid = entry["take_id"]
            try:
                with _lock:
                    alive = find_entry(tid) is entry and entry.get("status") == "pending"
                if alive:
                    save_card(entry, notify_admin(entry))
                    time.sleep(SYNC_PAUSE_SECONDS)
            finally:
                with _lock:
                    sending_cards.discard(tid)

    def send_digest():
        now = datetime.now(MOSCOW_TZ)
        today = now.date().isoformat()
        if not 0 <= digest_hour <= now.hour or queue_state.get("last_digest") == today:
            return
        with _lock:
            q = list(queue_state["queue"])
        pending = [e for e in q if e.get("status") == "pending"]
        counts = [
            (f"{E_WAIT} Ждут решения", len(pending)),
            (f"{E_WARN} Из них со спам-меткой", sum(1 for e in pending if e.get("spam_reason"))),
            ("📭 Без карточки в админ-чате", sum(1 for e in pending if not e.get("admin_msg_id"))),
            (f"{E_QUEUE} Приняты и ждут выхода", sum(1 for e in q if scheduled(e))),
            ("⏸ На паузе", sum(1 for e in q if e.get("paused"))),
            (f"{E_NO} С ошибкой публикации", sum(1 for e in q if e.get("last_error"))),
        ]
        if q:
            body = "\n".join(f"{label}: {n}" for label, n in counts if n)
            api(bot.send_message, admin_chat_id, f"{E_STAT} <b>Сводка</b>\n{body}\n\nПодробности: /queue")
        with _lock:
            queue_state["last_digest"] = today
            save_json(queue_file, queue_state)

    @bot.callback_query_handler(func=lambda call: call.data.startswith("tag:"))
    def cb_tag(call):
        _, tid, idx = call.data.split(":")
        tid, idx = int(tid), int(idx)
        has_card = False
        with _lock:
            entry = find_entry(tid)
            ok = bool(entry and entry["user_id"] == call.from_user.id
                      and entry.get("awaiting_tag") and 0 <= idx < len(hashtag_menu))
            if ok:
                entry["tag"] = hashtag_menu[idx]["tag"]
                entry.pop("awaiting_tag", None)
                has_card = bool(entry.get("admin_msg_id"))
                if not has_card:
                    sending_cards.add(tid)
                save_json(queue_file, queue_state)
        if not ok:
            return bot.answer_callback_query(call.id, "Хештег уже выбран или тейк отменён.", show_alert=True)
        bot.answer_callback_query(call.id, f"Хештег: {hashtag_menu[idx]['text']}")
        try:
            api(bot.edit_message_text, f"{E_BOT} <b>Тейк отправлен в желудок админа</b>",
                call.message.chat.id, call.message.message_id, reply_markup=user_cancel_kb(tid))
        except Exception as e:
            logging.warning(f"[{name}] статус после выбора хештега: {e}")
        warn_long(entry)
        if has_card:
            refresh_admin_card(entry)
        else:
            send_to_admin(entry)

    def release_untagged():
        now = time.time()
        with _lock:
            stale = [e for e in queue_state["queue"]
                     if e.get("awaiting_tag") and now - e.get("tag_since", now) >= TAG_WAIT_SECONDS]
            for e in stale:
                e.pop("awaiting_tag", None)
            if stale:
                save_json(queue_file, queue_state)
        for e in stale:
            if e.get("user_msg_id"):
                try:
                    api(bot.edit_message_text, f"{E_WARN} Хештег не выбран, тейк отправлен без него.",
                        e["chat_id"], e["user_msg_id"], reply_markup=user_cancel_kb(e["take_id"]))
                except Exception as err:
                    logging.warning(f"[{name}] тайм-аут хештега: {err}")

    def housekeeping_loop():
        while True:
            time.sleep(30)
            jobs = [release_untagged] + ([resend_cards, send_digest] if admin_chat_id else [])
            for job in jobs:
                try:
                    job()
                except Exception as e:
                    logging.exception(f"[{name}] {job.__name__}: {e}")

    threading.Thread(target=housekeeping_loop, daemon=True).start()
    threading.Thread(target=sync_loop, daemon=True).start()
    threading.Thread(target=publisher_loop, daemon=True).start()

    def build_queue_view(page=0):
        with _lock:
            q = [dict(e) for e in queue_state.get("queue", [])]
        approved = sorted((e for e in q if e.get("status") == "approved"), key=lambda e: e["publish_time"])
        waiting = sorted((e for e in q if e.get("status") != "approved"), key=lambda e: e.get("created_at", 0))
        items = waiting + approved
        size = 8
        pages = max(1, (len(items) + size - 1) // size)
        page = max(0, min(page, pages - 1))

        lines = [
            f"{E_STAT} <b>Очередь</b> · {E_QUEUE} {len(approved)} · {E_WAIT} {len(waiting)}",
        ]
        kb = types.InlineKeyboardMarkup()
        if not items:
            lines.append("\n<i>Тейков нет.</i>")
        section = None
        for e in items[page * size:(page + 1) * size]:
            tid = e["take_id"]
            approved_item = e.get("status") == "approved"
            if approved_item != section:
                section = approved_item
                title = f"{E_QUEUE} Выйдут по расписанию" if approved_item else f"{E_WAIT} Ждут решения"
                lines.append(f"\n━━━━━━━━━━\n<b>{title}</b>")
            if approved_item:
                when = "⏸ пауза" if e.get("paused") else datetime.fromisoformat(e["publish_time"]).strftime("%d.%m в %H:%M")
                state = f"<code>{when}</code> · {e.get('approved_by', '—')}"
            else:
                when = datetime.fromtimestamp(e.get("created_at", 0), MOSCOW_TZ).strftime("%d.%m %H:%M")
                state = f"с <code>{when}</code>"
            if e.get("awaiting_tag"):
                state += " 🏷"
            if e.get("last_error") or (e.get("spam_reason") and not approved_item):
                state += f" {E_WARN}"
            snippet = safe_preview(e.get("text_html", ""), 40).replace("\n", " ")
            details = "\n".join(x for x in (snippet, media_summary(e)) if x) or "<i>без текста</i>"
            lines.append(f"\n<b>#{tid}</b> · {state}\n{details}")
            kb.row(
                types.InlineKeyboardButton(f"{E_NOW} #{tid}", callback_data=f"q_pub:{tid}:{page}"),
                types.InlineKeyboardButton(f"👁 #{tid}", callback_data=f"q_show:{tid}:{page}"),
                types.InlineKeyboardButton(f"{E_NO} #{tid}", callback_data=f"q_del:{tid}:{page}")
            )
        nav = []
        if page > 0:
            nav.append(types.InlineKeyboardButton("◀️", callback_data=f"q_page:{page - 1}"))
        nav.append(types.InlineKeyboardButton(f"🔄 {page + 1}/{pages}", callback_data=f"q_page:{page}"))
        if page < pages - 1:
            nav.append(types.InlineKeyboardButton("▶️", callback_data=f"q_page:{page + 1}"))
        kb.row(*nav)
        return "\n".join(lines), kb

    @bot.callback_query_handler(func=lambda call: call.data.startswith("q_"))
    def cb_queue(call):
        if not is_staff(call.from_user, call.message.chat):
            return bot.answer_callback_query(call.id, f"{E_BAN} Нет прав", show_alert=True)

        parts = call.data.split(":")
        action = parts[0]
        answer = "Обновлено"
        alert = False
        who = html.escape(call.from_user.first_name or "админ")
        page = int(parts[-1]) if len(parts) > 1 and action in ("q_page", "q_pub", "q_show", "q_del") else 0

        if action in ("q_pub", "q_show", "q_del"):
            tid = int(parts[1])
            if action == "q_pub":
                bot.answer_callback_query(call.id, "Публикую…")
                entry, link = publish_take(tid, who)
                if not entry:
                    answer, alert = "Тейк уже не в очереди или публикуется", True
                elif link:
                    notify_user_published(entry, link)
                    refresh_admin_card(entry, published_state(link, who), kb=None)
                    reschedule()
                    answer = "Опубликовано"
                else:
                    refresh_admin_card(entry)
                    answer, alert = "Ошибка публикации. Тейк остался в очереди", True

                if alert:
                    try: api(bot.send_message, call.message.chat.id, f"{E_WARN} #{tid}: {answer}")
                    except Exception as e: logging.warning(f"[{name}] ошибка из очереди: {e}")
            elif action == "q_show":
                with _lock:
                    entry = find_entry(tid)
                card_id = notify_admin(entry) if entry else None
                if card_id:
                    save_card(entry, card_id)
                    answer = "Карточка отправлена в админ-чат"
                else:
                    answer, alert = "Не удалось показать тейк", True
            else:
                entry = take_away(tid, f"убрал {who}")
                if entry:
                    refresh_admin_card(entry, f"{E_NO} убран · {who}", kb=None)
                    notify_user_rejected(entry)
                    reschedule()
                    answer = "Убран"
                else:
                    answer, alert = "Тейк уже не в очереди или публикуется", True

        text, kb = build_queue_view(page)
        try:
            bot.edit_message_text(text, call.message.chat.id, call.message.message_id, reply_markup=kb)
        except Exception as e:
            logging.debug(f"[{name}] обновление очереди: {e}")
        if action != "q_pub":
            bot.answer_callback_query(call.id, answer, show_alert=alert)


    ANY_CONTENT = ["text", "photo", "video", "document", "voice", "audio", "animation", "video_note", "sticker"]

    def prompt_key(m):
        return f"{m.chat.id}:{m.reply_to_message.message_id}" if m.reply_to_message else None

    def is_cancel(m):
        return bool(m.text) and m.text.split()[0].split("@")[0] == "/cancel"

    def buffer_messages(buffers, key, m, done, extra):
        """Собирает альбом или несколько частей и передаёт их в done."""
        with media_lock:
            buf = buffers.setdefault(key, {"messages": [], "timer": None, "gen": 0, **extra})
            buf["messages"].append(m)
            buf["gen"] += 1
            if buf["timer"]:
                buf["timer"].cancel()
            buf["timer"] = threading.Timer(COLLECT_SECONDS, flush_buffer, args=(buffers, key, buf["gen"], done))
            buf["timer"].start()

    def flush_buffer(buffers, key, gen, done):
        with media_lock:
            buf = buffers.get(key)
            if not buf or buf["gen"] != gen:
                return
            buffers.pop(key)
        buf["messages"].sort(key=lambda x: x.message_id)
        try:
            done(key, buf)
        except Exception as e:
            logging.exception(f"[{name}] обработка сообщений: {e}")

    def copy_all(chat_id, messages, reply_markup=None):
        """Копирует сообщения, сохраняя альбом. Возвращает id первого."""
        source = messages[0].chat.id
        if len(messages) > 1 and not hasattr(bot, "copy_messages"):
            return [copy_all(chat_id, [x]) for x in messages][0]
        if len(messages) == 1:
            return api(bot.copy_message, chat_id, source, messages[0].message_id,
                       reply_markup=reply_markup).message_id
        return api(bot.copy_messages, chat_id, source, [x.message_id for x in messages])[0].message_id

    def album_key(m):
        return (m.chat.id, m.media_group_id) if m.media_group_id else None

    def is_admin_reply(m):
        if prompt_key(m) in queue_state["reply_prompts"]:
            return True
        key = album_key(m)
        return bool(key) and any(b.get("album") == key for b in list(admin_replies.values()))

    @bot.message_handler(content_types=ANY_CONTENT, func=is_admin_reply)
    def send_admin_reply(m):
        if not is_staff(m.from_user, m.chat):
            return
        key = prompt_key(m)
        if key not in queue_state["reply_prompts"]:
            key = next((k for k, b in list(admin_replies.items()) if b.get("album") == album_key(m)), None)
        data = queue_state["reply_prompts"].get(key)
        if not data:
            return
        if is_cancel(m):
            with _lock:
                queue_state["reply_prompts"].pop(key, None)
                save_json(queue_file, queue_state)
            delete_prompt(key)
            return bot.reply_to(m, f"{E_NO} Отменено.")
        buffer_messages(admin_replies, key, m, deliver_admin_reply, {"album": album_key(m)})

    def delete_prompt(key):
        chat, message_id = key.split(":")
        try: bot.delete_message(int(chat), int(message_id))
        except Exception as e: logging.debug(f"[{name}] удаление запроса: {e}")

    def deliver_admin_reply(key, buf):
        data = queue_state["reply_prompts"].get(key)
        if not data:
            return
        messages = buf["messages"]
        m = messages[0]
        uid, tid = data["uid"], data["tid"]
        kb = types.InlineKeyboardMarkup().add(
            types.InlineKeyboardButton("✏️ Ответить админу", callback_data=f"ureply:{tid}")
        )
        try:
            if len(messages) == 1 and m.text:
                api(bot.send_message, uid, f"{E_MSG} <b>Ответ админа</b>\n\n{m.html_text}", reply_markup=kb)
            elif len(messages) == 1:
                api(bot.send_message, uid, f"{E_MSG} <b>Ответ админа</b>")
                copy_all(uid, messages, reply_markup=kb)
            else:
                api(bot.send_message, uid, f"{E_MSG} <b>Ответ админа</b>")
                copy_all(uid, messages)
                api(bot.send_message, uid, "Можно ответить кнопкой ниже.", reply_markup=kb)
        except Exception as e:
            logging.error(f"[{name}] admin reply failed: {e}")
            return bot.reply_to(m, f"{E_WARN} Не доставлено. Можно ещё раз ответить на тот же запрос.")
        with _lock:
            queue_state["reply_prompts"].pop(key, None)
            save_json(queue_file, queue_state)
        bot.reply_to(m, f"{E_OK} Ответ отправлен")
        delete_prompt(key)

    def is_broadcast_content(m):
        if (m.chat.id, m.from_user.id) not in broadcast_waiting:
            return False
        return is_cancel(m) or not (m.text or "").startswith("/")

    @bot.message_handler(content_types=ANY_CONTENT, func=is_broadcast_content)
    def take_broadcast(m):
        key = (m.chat.id, m.from_user.id)
        if is_cancel(m):
            broadcast_waiting.pop(key, None)
            return bot.reply_to(m, f"{E_NO} Рассылка отменена.")
        buffer_messages(broadcast_buffers, key, m, preview_broadcast, {})

    broadcast_buffers = {}

    def recipients():
        with _lock:
            return [uid for uid in ALL_USERS if uid not in BANNED_USERS]

    def preview_broadcast(key, buf):
        if broadcast_waiting.pop(key, None) is None:
            return
        messages = buf["messages"]
        chat_id, author_id = key
        broadcast_ready[author_id] = messages
        copy_all(chat_id, messages)
        kb = types.InlineKeyboardMarkup()
        kb.row(types.InlineKeyboardButton(f"{E_OK} Отправить", callback_data=f"bc:send:{author_id}"),
               types.InlineKeyboardButton(f"{E_NO} Отмена", callback_data=f"bc:stop:{author_id}"))
        api(bot.send_message, chat_id, f"{E_CH} <b>Так увидят получатели.</b> Их: {len(recipients())}", reply_markup=kb)

    @bot.callback_query_handler(func=lambda call: call.data.startswith("bc:"))
    def cb_broadcast(call):
        _, action, author_id = call.data.split(":")
        author_id = int(author_id)
        if call.from_user.id != author_id or author_id not in admin_ids:
            return bot.answer_callback_query(call.id, f"{E_BAN} Это не твоя рассылка", show_alert=True)
        messages = broadcast_ready.pop(author_id, None)
        chat_id, status_id = call.message.chat.id, call.message.message_id
        bot.answer_callback_query(call.id)
        if not messages:
            return bot.edit_message_text(f"{E_WARN} Рассылка устарела, начни заново: /broadcast", chat_id, status_id)
        if action == "stop":
            return bot.edit_message_text(f"{E_NO} Рассылка отменена.", chat_id, status_id)
        users = recipients()
        bot.edit_message_text(f"{E_CH} <b>Рассылка…</b> получателей: {len(users)}", chat_id, status_id)

        def _do():
            success, fail, blocked = 0, 0, []
            for uid in users:
                try:
                    copy_all(uid, messages)
                    success += 1
                except Exception as e:
                    fail += 1
                    text = str(e).lower()
                    if getattr(e, "error_code", None) == 403 and ("blocked" in text or "deactivated" in text):
                        blocked.append(uid)
                    else:
                        logging.warning(f"[{name}] рассылка {uid}: {e}")
                time.sleep(0.05)
            if blocked:
                with _lock:
                    ALL_USERS.difference_update(blocked)
                    save_json(users_file, list(ALL_USERS))
            try:
                bot.edit_message_text(
                    f"{E_OK} <b>Рассылка завершена</b>\n📬 {success} · {E_WARN} {fail}\n"
                    f"Заблокировали бота и убраны из списка: {len(blocked)}",
                    chat_id, status_id
                )
            except Exception as e:
                logging.warning(f"[{name}] итог рассылки: {e}")

        threading.Thread(target=_do, daemon=True).start()

    @bot.message_handler(commands=["broadcast"])
    def cmd_broadcast(m):
        if m.from_user.id not in admin_ids: return
        broadcast_waiting[(m.chat.id, m.from_user.id)] = True
        bot.reply_to(m, f"{E_CH} <b>Рассылка</b>\nОтправь сообщение или альбом. Перед отправкой покажу предпросмотр.\n<i>Отмена:</i> /cancel")

    @bot.message_handler(commands=["ban"])
    def cmd_ban(m):
        if not is_staff(m.from_user, m.chat): return
        args = m.text.split()
        if len(args) < 2 and not m.reply_to_message:
            return bot.reply_to(m, f"{E_WARN} <code>/ban ID</code> или ответом на сообщение пользователя")
        try:
            if len(args) >= 2:
                uid = int(args[1])
            else:
                replied = m.reply_to_message
                with _lock:
                    take = next((e for e in queue_state["queue"] if e.get("admin_msg_id") == replied.message_id), None)
                if take:
                    uid = take["user_id"]
                elif replied.from_user.is_bot:
                    return bot.reply_to(m, f"{E_WARN} Ответь на карточку тейка с кнопками или укажи ID.")
                else:
                    uid = replied.from_user.id
            if uid in admin_ids:
                return bot.reply_to(m, f"{E_WARN} Владельца бота забанить нельзя.")
            count = ban_user(uid, html.escape(m.from_user.first_name or "админ"))
            bot.reply_to(m, f"{E_BAN} <b>Забанен:</b> <code>{uid}</code>\nУбрано из очереди: {count}")
        except ValueError:
            bot.reply_to(m, f"{E_WARN} ID должен быть числом.")

    @bot.message_handler(commands=["unban"])
    def cmd_unban(m):
        if not is_staff(m.from_user, m.chat): return
        args = m.text.split()
        if len(args) < 2:
            return bot.reply_to(m, f"{E_WARN} <b>Использование:</b> <code>/unban ID</code>")
        try:
            uid = int(args[1])
            with _lock:
                found = uid in BANNED_USERS
                if found:
                    BANNED_USERS.remove(uid)
                    save_json(banned_file, list(BANNED_USERS))
            bot.reply_to(m, f"{E_OK} <b>Разбанен:</b> <code>{uid}</code>" if found else "📭 Этого ID нет в бан-листе.")
        except ValueError:
            bot.reply_to(m, f"{E_WARN} ID должен быть числом.")

    @bot.message_handler(commands=["banlist"])
    def cmd_banlist(m):
        if not is_staff(m.from_user, m.chat): return
        if not BANNED_USERS:
            return bot.reply_to(m, "📭 <b>Бан-лист пуст</b>")
        with _lock:
            ids = sorted(BANNED_USERS)
        for i in range(0, len(ids), 100):
            head = f"{E_BAN} <b>Бан-лист · {len(ids)}</b>\n" if i == 0 else ""
            api(bot.reply_to, m, head + "\n".join(f"• <code>{uid}</code>" for uid in ids[i:i + 100]))

    @bot.message_handler(commands=["cancel"])
    def cmd_cancel(m):
        if pending_user_reply.pop(m.from_user.id, None) is not None:
            bot.reply_to(m, f"{E_NO} Отменено.")

    @bot.message_handler(commands=["start"])
    def cmd_start(m):
        add_user(m.from_user.id)
        if m.from_user.id in BANNED_USERS:
            return bot.send_message(
                m.chat.id,
                f"{E_BAN} Ты заблокирован в этом боте.",
                reply_markup=types.ReplyKeyboardRemove()
            )
        bot.send_message(m.chat.id, welcome_text, reply_markup=get_inline_buttons(), link_preview_options=types.LinkPreviewOptions(is_disabled=True))

    @bot.message_handler(commands=["queue"])
    def cmd_queue(m):
        if not is_staff(m.from_user, m.chat): return
        text, kb = build_queue_view()
        bot.reply_to(m, text, reply_markup=kb)


    def collect_reply(m):
        with media_lock:
            buf = reply_buffer.get(m.chat.id)
            if not buf:
                if m.from_user.id not in pending_user_reply:
                    return False
                buf = reply_buffer[m.chat.id] = {
                    "tid": pending_user_reply.pop(m.from_user.id), "messages": [], "timer": None, "gen": 0
                }
            buf["messages"].append(m)
            buf["gen"] += 1
            if buf["timer"]:
                buf["timer"].cancel()
            buf["timer"] = threading.Timer(COLLECT_SECONDS, flush_reply, args=(m.chat.id, buf["gen"]))
            buf["timer"].start()
            return True

    def flush_reply(chat_id, gen):
        with media_lock:
            buf = reply_buffer.get(chat_id)
            if not buf or buf["gen"] != gen:
                return
            reply_buffer.pop(chat_id)
        forward_reply_to_admin(sorted(buf["messages"], key=lambda m: m.message_id), buf["tid"])

    def forward_reply_to_admin(messages, tid):
        m = messages[0]
        if not admin_chat_id:
            return bot.reply_to(m, f"{E_WARN} Не удалось отправить, попробуй позже.")
        try:
            author = html.escape(m.from_user.first_name or "—")
            uname = f" · @{html.escape(m.from_user.username)}" if m.from_user.username else ""
            kb = types.InlineKeyboardMarkup().add(
                types.InlineKeyboardButton(f"{E_MSG} Ответить", callback_data=f"areply:{m.from_user.id}:{tid}")
            )
            with admin_send_lock:
                ids = [x.message_id for x in messages]
                if len(ids) > 1 and hasattr(bot, "copy_messages"):
                    first = api(bot.copy_messages, admin_chat_id, m.chat.id, ids)[0].message_id
                else:
                    first = [api(bot.copy_message, admin_chat_id, m.chat.id, i).message_id for i in ids][0]
                api(
                    bot.send_message, admin_chat_id,
                    f"{E_MSG} <b>Ответ по тейку #{tid}</b>\n{E_USER} {author}{uname} · <code>{m.from_user.id}</code>",
                    reply_markup=kb, reply_to_message_id=first
                )
            bot.reply_to(m, f"{E_OK} Отправлено админу")
        except Exception as e:
            logging.error(f"[{name}] reply to admin: {e}")
            bot.reply_to(m, f"{E_WARN} Не удалось отправить, попробуй позже.")

    @bot.message_handler(content_types=["text", "photo", "video", "document", "voice", "audio", "animation", "video_note", "rich_message", None, *UNSUPPORTED_TYPES])
    def handle_content(m):
        if m.from_user.id in BANNED_USERS:
            return
        if m.chat.type != "private":
            return
        if is_admin_chat(m.chat):
            return

        raw = getattr(m, "json", None) or {}
        rich = raw.get("rich_message")
        if not m.content_type and not rich and not any(k in raw for k in UNSUPPORTED_TYPES):
            return

        if m.text and m.text.startswith("/"):
            return bot.reply_to(m, "Такой команды нет. Чтобы отправить тейк, пришли его без «/» в начале.")

        if collect_reply(m):
            return

        if not rich and (not m.content_type or m.content_type in UNSUPPORTED_TYPES):
            return bot.reply_to(m, UNSUPPORTED_TEXT)

        file_id, m_type = None, None
        if rich or m.text:
            pass
        elif m.photo:
            m_type, file_id = "photo", m.photo[-1].file_id
        else:
            for kind in ("video", "animation", "document", "audio", "voice", "video_note"):
                if getattr(m, kind, None):
                    m_type, file_id = kind, getattr(m, kind).file_id
                    break

        text_html = "" if rich else (m.html_text if m.text else m.html_caption) or ""
        collect_part(m, {
            "msg_id": m.message_id, "gid": m.media_group_id, "type": m_type, "file_id": file_id,
            "spoiler": bool(getattr(m, "has_media_spoiler", False)), "text": text_html, "rich": rich,
        })


    @bot.callback_query_handler(func=lambda call: call.data == "check_sub")
    def cb_sub(call):
        uid = call.from_user.id
        if uid in BANNED_USERS:
            return bot.answer_callback_query(call.id)
        subscribed = check_sub(uid)
        if not subscribed:
            text = (f"{E_NO} Подписка не найдена. Подпишись и попробуй снова." if subscribed is False
                    else f"{E_WARN} Не получилось проверить подписку, попробуй позже.")
            return bot.answer_callback_query(call.id, text, show_alert=True)
        held = release_held(uid)
        bot.answer_callback_query(call.id, f"{E_OK} Подписка подтверждена")
        done = "Отправляю твой тейк." if held else f"Отправляй тейк {E_BOT}"
        try:
            bot.edit_message_text(f"{E_OK} Подписка подтверждена! {done}",
                                  call.message.chat.id, call.message.message_id, reply_markup=None)
        except Exception as e:
            logging.warning(f"[{name}] сообщение о подписке: {e}")
        if held:
            deliver_takes(held["chat_id"], SimpleNamespace(**held["user"]), held["parts"])

    def is_our_channel(chat):
        target = str(channel_id).strip()
        if target.startswith("@"):
            return (chat.username or "").lower() == target[1:].lower()
        return str(chat.id) == target

    @bot.chat_member_handler()
    def on_channel_member(update):
        if not channel_url or not is_our_channel(update.chat):
            return
        member = update.new_chat_member
        joined = member.status in ("creator", "administrator", "member") or (
            member.status == "restricted" and getattr(member, "is_member", False))
        uid = member.user.id
        if not joined or uid in BANNED_USERS:
            return
        held = release_held(uid)
        if not held:
            return
        try: api(bot.send_message, held["chat_id"], f"{E_OK} Подписка подтверждена! Отправляю твой тейк.")
        except Exception as e: logging.warning(f"[{name}] сообщение о подписке: {e}")
        deliver_takes(held["chat_id"], SimpleNamespace(**held["user"]), held["parts"])

    @bot.callback_query_handler(func=lambda call: call.data.startswith("adm_"))
    def cb_admin(call):
        if not is_staff(call.from_user, call.message.chat):
            return bot.answer_callback_query(call.id, f"{E_BAN} Нет прав", show_alert=True)

        action, tid = call.data.split(":")
        tid = int(tid)
        who = html.escape(call.from_user.first_name or "админ")
        card_id = call.message.message_id

        with _lock:
            entry = find_entry(tid)

        if not entry:
            return bot.answer_callback_query(call.id, f"{E_NO} Тейк не найден или уже удалён.", show_alert=True)

        if action == "adm_ban":
            confirm = types.InlineKeyboardMarkup()
            confirm.row(types.InlineKeyboardButton(f"{E_BAN} Да, забанить", callback_data=f"adm_banok:{tid}"))
            confirm.row(types.InlineKeyboardButton("↩️ Отмена", callback_data=f"adm_back:{tid}"))
            bot.edit_message_reply_markup(call.message.chat.id, card_id, reply_markup=confirm)
            return bot.answer_callback_query(call.id, "Точно забанить?")

        if action == "adm_back":
            bot.answer_callback_query(call.id)
            return refresh_admin_card(entry, message_id=card_id)

        if action == "adm_cancel" and entry.get("status") == "approved":
            confirm = types.InlineKeyboardMarkup()
            confirm.row(types.InlineKeyboardButton(f"{E_NO} Да, отменить", callback_data=f"adm_cancelok:{tid}"))
            confirm.row(types.InlineKeyboardButton("↩️ Назад", callback_data=f"adm_back:{tid}"))
            bot.edit_message_reply_markup(call.message.chat.id, card_id, reply_markup=confirm)
            return bot.answer_callback_query(call.id, "Тейк уже принят. Точно отменить?")

        if action in ("adm_cancel", "adm_cancelok", "adm_banok"):
            entry = take_away(tid, f"отклонил {who}")
            if not entry:
                return bot.answer_callback_query(call.id, "Тейк уже публикуется", show_alert=True)
            bot.answer_callback_query(call.id, "Отклонено")
            if action == "adm_banok":
                ban_user(entry["user_id"], who, skip_tid=tid)
                unban_kb = types.InlineKeyboardMarkup().add(
                    types.InlineKeyboardButton(f"{E_OK} Разбанить {E_OK}", callback_data=f"unban:{entry['user_id']}")
                )
                refresh_admin_card(entry, f"{E_BAN} забанен · {who}", kb=unban_kb, message_id=card_id)
            else:
                refresh_admin_card(entry, f"{E_NO} отклонён · {who}", kb=None, message_id=card_id)
                reschedule()
            return notify_user_rejected(entry)

        elif action == "adm_pub":
            bot.answer_callback_query(call.id, "Публикую…")
            entry, link = publish_take(tid, who)
            if not entry:
                return
            if link:
                notify_user_published(entry, link)
                refresh_admin_card(entry, published_state(link, who), kb=None, message_id=card_id)
                return reschedule()
            return refresh_admin_card(entry, message_id=card_id)

        elif action == "adm_queue":
            entry = approve(tid, who)
            if not entry:
                return bot.answer_callback_query(call.id, "Уже в очереди", show_alert=True)
            bot.answer_callback_query(call.id, "Принято")
            refresh_admin_card(entry, message_id=card_id)

            def tell():
                notify_user_approved(entry)
                try:
                    send_reply(call.message.chat.id,
                               f"{E_OK} Принято ({who}), запланировано на {msk_time(entry)} (мск).", card_id)
                except Exception as e:
                    logging.warning(f"[{name}] отметка о принятии: {e}")

            threading.Thread(target=tell, daemon=True).start()

    @bot.callback_query_handler(func=lambda call: call.data.startswith("unban:"))
    def cb_unban(call):
        if not is_staff(call.from_user, call.message.chat):
            return bot.answer_callback_query(call.id, f"{E_BAN} Нет прав", show_alert=True)
        uid = int(call.data.split(":")[1])
        with _lock:
            BANNED_USERS.discard(uid)
            save_json(banned_file, list(BANNED_USERS))
        who = html.escape(call.from_user.first_name or "админ")
        base = call.message.html_text or ""
        if f"{E_BAN} забанен" in base:
            try:
                bot.edit_message_text(base.replace(f"{E_BAN} забанен · ", f"{E_OK} разбанен · {who}, банил "),
                                      call.message.chat.id, call.message.message_id, reply_markup=None)
            except Exception as e:
                logging.warning(f"[{name}] unban card: {e}")
        else:
            edit_admin_card(call, f"{E_OK} разбанен · {who}")
        bot.answer_callback_query(call.id, "Разбанен")

    @bot.callback_query_handler(func=lambda call: call.data.startswith("user_cancel"))
    def cb_user_cancel(call):
        tid = int(call.data.split(":")[1])
        with _lock:
            entry = find_entry(tid)
            ok = bool(entry and entry["user_id"] == call.from_user.id and take_away(tid, "отменил автор"))

        if ok:
            bot.answer_callback_query(call.id, "Тейк отменён.")
            bot.edit_message_text(
                f"{E_DEL} Тейк отменён. Можешь отправить новый.",
                call.message.chat.id, call.message.message_id
            )
            refresh_admin_card(entry, f"{E_DEL} отменён автором", kb=None)
            reschedule()
        else:
            bot.answer_callback_query(call.id, f"{E_NO} Уже отменён или это не твой тейк.", show_alert=True)

    @bot.callback_query_handler(func=lambda call: call.data.startswith("areply"))
    def cb_admin_reply(call):
        if not is_staff(call.from_user, call.message.chat):
            return bot.answer_callback_query(call.id, f"{E_BAN} Нет прав", show_alert=True)
        _, uid, tid = call.data.split(":")
        bot.answer_callback_query(call.id)
        who = html.escape(call.from_user.first_name or "админ")
        prompt = api(
            bot.send_message,
            call.message.chat.id,
            f"{E_MSG} <a href=\"tg://user?id={call.from_user.id}\">{who}</a>, ответ для <code>{uid}</code> <i>(тейк #{tid})</i>\n"
            "<b>Ответь на это сообщение</b> · отмена: ответом /cancel",
            reply_markup=types.ForceReply(selective=True),
            reply_to_message_id=call.message.message_id
        )
        with _lock:
            prompts = queue_state["reply_prompts"]
            prompts[f"{prompt.chat.id}:{prompt.message_id}"] = {"uid": int(uid), "tid": int(tid)}
            for old_key in list(prompts)[:-200]:
                prompts.pop(old_key)
            save_json(queue_file, queue_state)

    @bot.callback_query_handler(func=lambda call: call.data.startswith("ureply"))
    def cb_user_reply(call):
        if call.from_user.id in BANNED_USERS:
            return bot.answer_callback_query(call.id)
        pending_user_reply[call.from_user.id] = int(call.data.split(":")[1])
        bot.answer_callback_query(call.id)
        bot.send_message(call.message.chat.id, "✏️ Напиши ответ одним сообщением или альбомом · /cancel")

    restore_inbox()

    reschedule()

    logging.info(f"[{name}] запущен с очередью и медиагруппами")
    while True:
        try:
            bot.infinity_polling(timeout=30, long_polling_timeout=25, skip_pending=False,
                                 allowed_updates=["message", "callback_query", "chat_member"])
        except Exception as e:
            logging.exception(f"[{name}] polling crashed, restart in 5s: {e}")
            time.sleep(5)


def main():
    candidates = ["configs.json", "bots_config.json", "config.json", "/home/container/bots_config.json"]
    cfg_path = next((p for p in candidates if os.path.isfile(p)), None)
    if not cfg_path:
        raise SystemExit(f"Файл конфига не найден. Искал: {candidates}. Содержимое: {os.listdir('.')}")

    logging.info(f"Загружаю конфиг: {cfg_path}")
    with open(cfg_path, encoding="utf-8") as f:
        configs = json.load(f)

    crashed = threading.Event()

    def guarded(cfg):
        try:
            run_bot(cfg)
        except Exception:
            logging.exception("бот упал")
            crashed.set()

    for cfg in configs:
        threading.Thread(target=guarded, args=(cfg,), name=cfg["name"], daemon=True).start()
        time.sleep(0.2)

    try:
        next_backup = 0
        while True:
            if crashed.wait(60):
                logging.error("перезапуск процесса через 60 секунд")
                time.sleep(60)
                raise SystemExit(1)
            if time.time() >= next_backup:
                try:
                    backup_data()
                except Exception:
                    logging.exception("резервная копия не создана")
                next_backup = time.time() + 3600
    except KeyboardInterrupt:
        logging.info("остановлено вручную")


def backup_data():
    """Одна копия data/*.json в сутки, хранятся последние BACKUP_KEEP_DAYS."""
    if not os.path.isdir("data"):
        return
    target = os.path.join("backups", datetime.now(MOSCOW_TZ).date().isoformat())
    if os.path.isdir(target):
        return
    tmp = target + ".tmp"
    shutil.rmtree(tmp, ignore_errors=True)
    os.makedirs(tmp)
    with SAVE_LOCK:
        files = [f for f in os.listdir("data") if f.endswith(".json")]
        for f in files:
            shutil.copy2(os.path.join("data", f), tmp)
    if not files:
        shutil.rmtree(tmp)
        return
    os.replace(tmp, target)
    days = sorted(d for d in os.listdir("backups") if re.fullmatch(r"\d{4}-\d{2}-\d{2}", d))
    for old in days[:-BACKUP_KEEP_DAYS]:
        shutil.rmtree(os.path.join("backups", old), ignore_errors=True)


if __name__ == "__main__":
    main()
