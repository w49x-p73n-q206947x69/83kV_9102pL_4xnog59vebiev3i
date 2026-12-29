# -*- coding: utf-8 -*-
import os
import io
import re
import csv
import math
import time
import html
import json
import logging
import xml.etree.ElementTree as ET
from email.utils import parsedate_to_datetime
from datetime import datetime, timezone, timedelta
from zoneinfo import ZoneInfo
from concurrent.futures import ThreadPoolExecutor
import requests
from requests.adapters import HTTPAdapter

TELEGRAM_TOKEN = os.environ.get("TELEGRAM_TOKEN", "").strip()
CHAT_ID = os.environ.get("CHAT_ID", "").strip()
GEMINI_API_KEY = os.environ.get("GEMINI_API_KEY", "").strip()
GIST_ID = os.environ.get("GIST_ID", "").strip()
GIST_TOKEN = os.environ.get("GIST_TOKEN", "").strip()

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
STATE_FILE = os.environ.get("STATE_FILE") or os.path.join(BASE_DIR, "state.json")
HISTORY_CSV_FILE = os.path.join(BASE_DIR, "signals_history.csv")

GEMINI_MODEL = os.environ.get("GEMINI_MODEL", "").strip() or "gemini-3.5-flash-lite"
GEMINI_FALLBACK_MODELS = [
    "gemini-3.8-flash",
    "gemini-4-hydrogen",
]
IGNORED_MODELS = {"gemini-2.0-flash", "gemini-1.5-flash", "gemini-1.5-pro", "gemini-2.5-flash"}


def clean_url(url):
    for ch in ("\u200b", "\u200c", "\u200d", "\u200e", "\u200f", "\ufeff"):
        url = url.replace(ch, "")
    return url.strip()


def _safe_http_url(url):
    cleaned = clean_url(str(url or ""))
    if cleaned.lower().startswith(("http://", "https://")):
        return cleaned
    return ""


def _render_source_link(source, link):
    safe_src = html.escape(str(source or "المصدر"))
    safe_lnk = _safe_http_url(link)
    if safe_lnk:
        return f'<a href="{html.escape(safe_lnk, quote=True)}">{safe_src}</a>'
    return safe_src


BINANCE_API = clean_url("https://data-api.binance.vision")
BINANCE_FAPI = clean_url("https://fapi.binance.com")
GATE_API = clean_url("https://api.gateio.ws/api/v4")
FNG_API = clean_url("https://api.alternative.me/fng/?limit=1")
COINGECKO_API = clean_url("https://api.coingecko.com/api/v3")

NEWS_FEEDS = [
    ("The Block", "https://www.theblock.co/rss.xml"),
    ("CoinDesk", "https://www.coindesk.com/arc/outboundfeeds/rss/"),
    ("Cointelegraph", "https://cointelegraph.com/rss"),
    ("Decrypt", "https://decrypt.co/feed"),
    ("CryptoSlate", "https://cryptoslate.com/feed/"),
]

DEFAULT_CAPITAL_USD = 5000.0
RISK_PER_TRADE_PCT = 1.0
MAX_POSITION_PCT = 20.0
MAX_TOTAL_EXPOSURE_PCT = 65.0
MAX_EXCHANGE_EXPOSURE_PCT = 50.0
ROUND_TRIP_FEE_PCT = 0.20
MIN_VOLUME_USD = 500_000
MAX_SCAN_COINS = 450
MAX_SPREAD_PCT = 0.25
MAX_FUNDING_RATE_PCT = 0.06
MAX_TP1_GAIN_PCT = 8.5
MAX_TP2_GAIN_PCT = 16.0
MIN_SL_DIST_PCT = 2.2
MAX_SL_DIST_PCT = 3.2
MAX_ACTIVE_TRADES = 8
MAX_NEW_PICKS_BULL = 3
MAX_NEW_PICKS_DIP = 2
COOLDOWN_SECONDS = 3 * 3600
LOSS_BLACKLIST_SECONDS = 12 * 3600
STALE_TRADE_SECONDS = 36 * 3600
TUNING_COOLDOWN_SECONDS = 12 * 3600
MAX_CSV_ROWS = 500
COINGECKO_MIN_INTERVAL_SEC = 0.65
UNKNOWN_COIN_CACHE_TTL_SEC = 86400

DEFAULT_TUNING = {
    "min_whale_buy_normal": 52.0,
    "min_whale_buy_defensive": 54.5,
    "max_rsi_dip": 35.0,
    "max_bb_pos_dip": 22.0,
    "max_rsi_mom": 63.0,
    "min_adx_mom": 19.0,
    "min_mfi_mom": 48.0,
    "min_rr_ratio": 1.50,
    "min_score": 62,
}

try:
    CAIRO_TZ = ZoneInfo("Africa/Cairo")
except Exception:
    CAIRO_TZ = timezone(timedelta(hours=2))

STABLE_BASES = {
    "USDT", "USDC", "FDUSD", "TUSD", "BUSD", "DAI", "USDP", "USDE", "USD1",
    "RWUSD", "USD0", "USDD", "PYUSD", "RLUSD", "GUSD", "FRAX", "LUSD", "CRVUSD",
    "EUR", "EURI", "AEUR", "PAXG", "XAUT", "WBTC", "WETH", "BETH", "WBETH"
}
LEVERAGED_SUFFIXES = ("UP", "DOWN", "BULL", "BEAR", "3L", "3S", "5L", "5S")

BSTOCK_TICKERS = {
    "MUB", "CRWVB", "CRCLB", "NVDAB", "MSTRB", "COINB", "AAPLB", "TSLAB", "MSFTB",
    "AMZNB", "GOOGLB", "METAB", "NFLXB", "AMDB", "INTCB", "PLTRB", "HOOD",
    "HOODB", "MARAB", "RIOTB", "CLSKB", "GMEB", "AMCB", "SPYB", "QQQB", "MSTR"
}
US_EQUITY_ROOTS = {
    "MU", "GE", "GM", "HD", "KO", "MA", "MS", "GS", "JPM", "BAC", "WMT", "DIS",
    "CRWV", "CRCL", "NVDA", "MSTR", "COIN", "AAPL", "TSLA", "MSFT", "AMZN",
    "GOOGL", "GOOG", "META", "NFLX", "AMD", "INTC", "PLTR", "HOOD", "MARA",
    "RIOT", "CLSK", "GME", "AMC", "SPY", "QQQ", "IBIT", "FBTC", "BABA", "NIO"
}

# ملاحظة: تمت إزالة "HIGH" لتفادي حظر مشروع Highstreet خطأً، مع الإبقاء على مصطلحات المخدرات الصريحة.
ETHICAL_BLOCKED_BASES = {
    "FUN", "WIN", "DICE", "BET", "RLB", "ROLLBIT", "BETS", "AZUR", "SX", "DG",
    "TABOO", "PORN", "XXX", "CUMMIES", "NSFW", "TIT", "SEXY", "SPANK", "INTIMATE",
    "BEER", "WINE", "VODKA", "RUM", "WEED", "POT", "CBD", "THC", "CANNABIS", "HEMP",
    "DOPE", "BONG", "420",
    "AAVE", "COMP", "MKR", "VENUS", "XVS", "RDNT", "ALPACA", "CREAM", "KAVA", "BENQI", "QI"
}
ETHICAL_BLOCKED_SUBSTRINGS = (
    "PORN", "XXX", "SEXY", "NSFW", "TABOO", "BETTING", "CASINO", "DICE", "POKER",
    "SLOT", "GAMBL", "LOTTO", "BEER", "WINE", "WEED", "CANNAB", "VODKA"
)
# ملاحظة: تمت إزالة "tokenized assets" لأنها واسعة وقد تستبعد مشاريع RWA تقنية مباحة.
BLOCKED_CG_KEYWORDS = (
    "gambling", "casino", "betting", "sportsbook", "lottery",
    "adult", "nsfw", "porn", "erotic",
    "cannabis", "marijuana", "alcohol", "beer", "wine",
    "lending/borrowing", "lending & borrowing", "money market", "decentralized lending", "borrowing protocol",
    "bstocks", "tokenized stock", "tokenized stocks", "tokenized equity", "tokenized equities"
)

CSV_FIELDNAMES = [
    "timestamp", "event", "base", "exchange", "strategy", "confidence",
    "tech_score", "adx", "mfi", "rsi", "taker_buy_pct",
    "entry", "tp1", "tp2", "sl_initial", "sl_final", "tp1_hit", "outcome", "pnl_pct"
]

logging.basicConfig(level=logging.INFO, format="%(asctime)s | %(levelname)s | %(message)s", datefmt="%Y-%m-%d %H:%M:%S")
log = logging.getLogger("SniperV22")

SESSION = requests.Session()
SESSION.trust_env = False
SESSION.mount("https://", HTTPAdapter(pool_connections=50, pool_maxsize=50, max_retries=2))
SESSION.mount("http://", HTTPAdapter(pool_connections=10, pool_maxsize=10, max_retries=2))
SESSION.headers.update({"User-Agent": "SniperV22ActiveDaily/2.2.11-Hardened"})

GEMINI_CALL_COUNT = 0
COINGECKO_CACHE = {}
COINGECKO_FAILED_RUN_CACHE = set()
COINGECKO_RATE_LIMITED_UNTIL = 0.0
LAST_COINGECKO_CALL_TS = 0.0
GIST_CSV_BUFFER = ""


def _price_decimals(price):
    if price < 0.000001:
        return 10
    if price < 0.0001:
        return 9
    if price < 0.01:
        return 7
    if price < 1.0:
        return 5
    if price < 100.0:
        return 4
    return 2


def format_price_smart(price):
    if price <= 0:
        return 0.0
    return round(price, _price_decimals(price))


def ceil_price_smart(price):
    if price <= 0:
        return 0.0
    decimals = _price_decimals(price)
    factor = 10 ** decimals
    return round(math.ceil((price * factor) - 1e-12) / factor, decimals)


def classify_pnl_result(pnl_val, outcome=""):
    """تصنيف دقيق للنتيجة: يميز التعادل المؤمّن (بشرط ألا يقل عن -0.35%) عن الربح والخسارة الحقيقية."""
    p = round(float(pnl_val), 2)
    is_real_win = p >= 1.00
    is_real_loss = (p < -0.15) and not (outcome == "BREAKEVEN_LOCKED" and p >= -0.35)
    return is_real_win, is_real_loss


def default_lifetime_stats():
    return {
        "total": 0,
        "wins": 0,
        "losses": 0,
        "evens": 0,
        "net_pnl": 0.0,
        "sum_win_pnl": 0.0,
        "sum_loss_pnl": 0.0,
        "by_exchange": {},
        "by_strategy": {},
    }


def default_state():
    return {
        "version": "V22_11_HARDENED",
        "paused": False,
        "news_enabled": True,
        "force_scan_report": False,
        "capital_usd": DEFAULT_CAPITAL_USD,
        "risk_pct": RISK_PER_TRADE_PCT,
        "last_update_id": 0,
        "last_daily_report_date": "",
        "last_gemini_alert_ts": 0,
        "last_trusted_news_alert": 0,
        "last_depeg_alert": 0,
        "last_signal_created_ts": int(time.time()),
        "last_tuning_ts": 0,
        "seen_news_links": [],
        "seen_news_titles": [],
        "last_signal_time": {},
        "loss_blacklist": {},
        "shariah_cache": {},
        "tuning": dict(DEFAULT_TUNING),
        "lifetime_stats": default_lifetime_stats(),
        "strategy_stats": {},
        "exchange_stats": {"Binance": {"wins": 0, "losses": 0}, "Gate.io": {"wins": 0, "losses": 0}},
        "learning_log": [
            "ترقية النظام إلى Sniper V22.11 Hardened: سد ثغرة الصفقات العالقة بعد TP1، حفظ الأخبار والصفقات غير المقيّمة عند الفشل المؤقت، بدائل Gate.io لحالة السوق، فحص السكين الساقطة، ترتيب إشارات Gemini، وتحسين حماية CoinGecko وGist."
        ],
        "past_decisions": [],
        "active_trades": [],
    }


def _apply_state_migrations(base, data):
    is_old_version = data.get("version") not in (
        "V20_DUAL_ENGINE", "V21_DUAL_ENGINE", "V22_ACTIVE_ANTISPOOF",
        "V22_2_HARDENED", "V22_3_HARDENED", "V22_4_HARDENED",
        "V22_5_BREATHING_ROOM", "V22_6_DYNAMIC_TRAIL", "V22_7_ADAPTIVE_TRAIL",
        "V22_8_HARDENED", "V22_9_HARDENED", "V22_10_HARDENED", "V22_11_HARDENED",
    )
    for k, v in data.items():
        if k == "tuning":
            if is_old_version:
                base["tuning"] = dict(DEFAULT_TUNING)
            elif isinstance(v, dict):
                base["tuning"].update(v)
        elif k == "lifetime_stats":
            if isinstance(v, dict):
                base["lifetime_stats"].update(v)
        else:
            base[k] = v
    base["version"] = "V22_11_HARDENED"
    base.setdefault("shariah_cache", {})
    base.setdefault("seen_news_titles", [])
    base.setdefault("last_trusted_news_alert", 0)
    base.setdefault("last_depeg_alert", 0)
    base.setdefault("lifetime_stats", default_lifetime_stats())

    # تنظيف الكاش القديم لمنع تضخم state.json في Gist (مع احترام مدة الصلاحية المخصصة لكل عنصر)
    now_ts = int(time.time())
    base["shariah_cache"] = {
        k: v for k, v in base["shariah_cache"].items()
        if isinstance(v, dict) and now_ts < int(v.get("expires_ts", int(v.get("ts", 0)) + 30 * 86400))
    }
    base["last_signal_time"] = {
        k: v for k, v in base.get("last_signal_time", {}).items()
        if (now_ts - int(v)) < COOLDOWN_SECONDS * 2
    }

    base["tuning"]["min_whale_buy_normal"] = max(51.0, min(float(base["tuning"].get("min_whale_buy_normal", 52.0)), 56.5))
    base["tuning"]["min_whale_buy_defensive"] = max(52.0, min(float(base["tuning"].get("min_whale_buy_defensive", 54.5)), 59.0))
    base["tuning"]["max_rsi_dip"] = max(29.0, min(float(base["tuning"].get("max_rsi_dip", 35.0)), 39.0))
    base["tuning"]["max_bb_pos_dip"] = max(14.0, min(float(base["tuning"].get("max_bb_pos_dip", 22.0)), 28.0))
    base["tuning"]["max_rsi_mom"] = max(58.0, min(float(base["tuning"].get("max_rsi_mom", 63.0)), 66.0))
    base["tuning"]["min_adx_mom"] = max(17.0, min(float(base["tuning"].get("min_adx_mom", 19.0)), 25.0))
    base["tuning"]["min_mfi_mom"] = max(45.0, min(float(base["tuning"].get("min_mfi_mom", 48.0)), 55.0))
    base["tuning"]["min_score"] = max(58, min(int(base["tuning"].get("min_score", 62)), 68))
    base["tuning"]["min_rr_ratio"] = max(1.35, min(float(base["tuning"].get("min_rr_ratio", 1.50)), 1.60))
    return base


def _trim_csv_text(csv_text, max_rows=MAX_CSV_ROWS):
    lines = [ln for ln in csv_text.splitlines() if ln.strip()]
    if len(lines) <= max_rows + 1:
        return "\n".join(lines) + ("\n" if lines else "")
    header = lines[0]
    kept = lines[-max_rows:]
    return "\n".join([header] + kept) + "\n"


def _get_gist_file_content(file_obj):
    if not isinstance(file_obj, dict):
        return None
    if file_obj.get("truncated"):
        raw_url = file_obj.get("raw_url")
        if not raw_url:
            log.warning("ملف Gist مقتطع بدون raw_url.")
            return None
        try:
            r_raw = SESSION.get(raw_url, timeout=15)
            if r_raw.ok:
                return r_raw.text
            log.warning(f"تعذر جلب المحتوى الكامل من raw_url (HTTP {r_raw.status_code})")
            return None
        except Exception as e:
            log.warning(f"تعذر جلب المحتوى الكامل من raw_url ({type(e).__name__})")
            return None
    return file_obj.get("content", "") or ""


def _seed_lifetime_stats_from_history(migrated):
    lt = migrated.setdefault("lifetime_stats", default_lifetime_stats())
    if int(lt.get("total", 0)) > 0:
        return

    historical_rows = []
    if GIST_CSV_BUFFER.strip():
        try:
            reader = csv.DictReader(io.StringIO(GIST_CSV_BUFFER))
            for row in reader:
                if row.get("event") == "CLOSE" and row.get("pnl_pct") not in (None, ""):
                    historical_rows.append({
                        "exchange": row.get("exchange") or "Binance",
                        "strategy": row.get("strategy") or "Dual Engine",
                        "outcome": row.get("outcome") or "",
                        "pnl_pct": float(row["pnl_pct"]),
                    })
        except Exception:
            pass

    if not historical_rows:
        for d in migrated.get("past_decisions", []):
            if d.get("pnl_pct") is not None:
                historical_rows.append({
                    "exchange": d.get("exchange") or "Binance",
                    "strategy": d.get("strategy") or "Dual Engine",
                    "outcome": d.get("outcome") or "",
                    "pnl_pct": float(d["pnl_pct"]),
                })

    if not historical_rows:
        return

    for r in historical_rows:
        p = round(float(r["pnl_pct"]), 2)
        ex = r["exchange"]
        st = r["strategy"]
        is_real_win, is_real_loss = classify_pnl_result(p, r.get("outcome", ""))

        lt["total"] = int(lt.get("total", 0)) + 1
        lt["net_pnl"] = round(float(lt.get("net_pnl", 0.0)) + p, 2)

        ex_d = lt.setdefault("by_exchange", {}).setdefault(ex, {"w": 0, "l": 0, "pnl": 0.0})
        st_d = lt.setdefault("by_strategy", {}).setdefault(st, {"w": 0, "l": 0, "pnl": 0.0})
        ex_d["pnl"] = round(float(ex_d.get("pnl", 0.0)) + p, 2)
        st_d["pnl"] = round(float(st_d.get("pnl", 0.0)) + p, 2)

        if is_real_win:
            lt["wins"] = int(lt.get("wins", 0)) + 1
            lt["sum_win_pnl"] = round(float(lt.get("sum_win_pnl", 0.0)) + p, 2)
            ex_d["w"] = int(ex_d.get("w", 0)) + 1
            st_d["w"] = int(st_d.get("w", 0)) + 1
        elif is_real_loss:
            lt["losses"] = int(lt.get("losses", 0)) + 1
            lt["sum_loss_pnl"] = round(float(lt.get("sum_loss_pnl", 0.0)) + p, 2)
            ex_d["l"] = int(ex_d.get("l", 0)) + 1
            st_d["l"] = int(st_d.get("l", 0)) + 1
        else:
            lt["evens"] = int(lt.get("evens", 0)) + 1


def load_state():
    global GIST_CSV_BUFFER
    base = default_state()

    if GIST_ID and GIST_TOKEN:
        try:
            r = SESSION.get(
                f"https://api.github.com/gists/{GIST_ID}",
                headers={"Authorization": f"Bearer {GIST_TOKEN}", "Accept": "application/vnd.github+json"},
                timeout=12
            )
            if r.ok:
                files = r.json().get("files", {})
                if "signals_history.csv" in files:
                    csv_content = _get_gist_file_content(files["signals_history.csv"])
                    if csv_content is not None:
                        GIST_CSV_BUFFER = _trim_csv_text(csv_content)
                if "state.json" in files:
                    raw_content = _get_gist_file_content(files["state.json"])
                    if raw_content is None or not raw_content.strip():
                        log.warning("🛡️ ملف state.json في Gist فارغ أو تعذر جلب نسخته الكاملة — تفعيل درع منع الكتابة فوق الذاكرة.")
                        base["_gist_load_failed"] = True
                        return base
                    data = json.loads(raw_content.strip())
                    if not isinstance(data, dict) or not data:
                        log.warning("🛡️ محتوى state.json في Gist غير صالح — تفعيل درع منع الكتابة فوق الذاكرة.")
                        base["_gist_load_failed"] = True
                        return base
                    migrated = _apply_state_migrations(base, data)
                    _seed_lifetime_stats_from_history(migrated)
                    migrated["_gist_load_failed"] = False
                    return migrated
                if os.path.exists(STATE_FILE):
                    with open(STATE_FILE, "r", encoding="utf-8") as f:
                        local_data = json.load(f)
                    if isinstance(local_data, dict):
                        migrated = _apply_state_migrations(base, local_data)
                        _seed_lifetime_stats_from_history(migrated)
                        migrated["_gist_load_failed"] = False
                        return migrated
                base["_gist_load_failed"] = False
                return base
            else:
                log.warning(f"تعذر قراءة Secret Gist (HTTP {r.status_code}) — تفعيل درع منع الكتابة فوق الذاكرة")
                base["_gist_load_failed"] = True
                return base
        except Exception as e:
            log.warning(f"خطأ أثناء قراءة Secret Gist ({type(e).__name__}: {e}) — تفعيل درع منع الكتابة")
            base["_gist_load_failed"] = True
            return base

    if os.path.exists(STATE_FILE):
        try:
            with open(STATE_FILE, "r", encoding="utf-8") as f:
                data = json.load(f)
            if isinstance(data, dict):
                migrated = _apply_state_migrations(base, data)
                _seed_lifetime_stats_from_history(migrated)
                return migrated
        except Exception as e:
            log.warning(f"تعذر قراءة الذاكرة ({type(e).__name__}: {e})")
    return base


def save_state(state):
    global GIST_CSV_BUFFER
    if state.get("_gist_load_failed"):
        log.warning("🛡️ تم تخطي الحفظ في Gist لحماية الصفقات المفتوحة من المسح بسبب فشل القراءة الأولية.")
        return

    clean_state = {k: v for k, v in state.items() if not k.startswith("_")}
    if GIST_ID and GIST_TOKEN:
        files_payload = {
            "state.json": {"content": json.dumps(clean_state, ensure_ascii=False, indent=2)}
        }
        if GIST_CSV_BUFFER:
            GIST_CSV_BUFFER = _trim_csv_text(GIST_CSV_BUFFER)
            files_payload["signals_history.csv"] = {"content": GIST_CSV_BUFFER}

        last_error = ""
        for attempt in range(1, 4):
            try:
                r = SESSION.patch(
                    f"https://api.github.com/gists/{GIST_ID}",
                    headers={"Authorization": f"Bearer {GIST_TOKEN}", "Accept": "application/vnd.github+json"},
                    json={"files": files_payload},
                    timeout=15
                )
                if r.ok:
                    return
                last_error = f"HTTP {r.status_code}"
            except Exception as e:
                last_error = type(e).__name__
            log.warning(f"فشل الحفظ في Secret Gist — محاولة {attempt}/3 ({last_error})")
            if attempt < 3:
                time.sleep(3 * attempt)

        send_telegram(
            "🚨 <b>فشل حفظ ذاكرة البوت في Gist بعد 3 محاولات</b>\n"
            f"• السبب: {html.escape(last_error)}\n"
            "• آخر التحديثات قد تضيع في الدورة القادمة. راجع صفقاتك وأوامر الوقف على المنصة، وتأكد من صلاحية GIST_TOKEN."
        )

    tmp_file = f"{STATE_FILE}.tmp"
    try:
        with open(tmp_file, "w", encoding="utf-8") as f:
            json.dump(clean_state, f, ensure_ascii=False, indent=2)
        os.replace(tmp_file, STATE_FILE)
    except Exception as e:
        log.error(f"فشل حفظ الذاكرة ({type(e).__name__}: {e})")


def append_csv_history(row_dict):
    global GIST_CSV_BUFFER
    if GIST_ID and GIST_TOKEN:
        try:
            out = io.StringIO()
            writer = csv.DictWriter(out, fieldnames=CSV_FIELDNAMES)
            if not GIST_CSV_BUFFER.strip():
                writer.writeheader()
            writer.writerow({k: row_dict.get(k, "") for k in CSV_FIELDNAMES})
            GIST_CSV_BUFFER = _trim_csv_text(GIST_CSV_BUFFER + out.getvalue())
            return
        except Exception as e:
            log.warning(f"تعذر التدوين في سجل Gist ({type(e).__name__}: {e})")

    try:
        file_exists = os.path.exists(HISTORY_CSV_FILE)
        with open(HISTORY_CSV_FILE, "a", newline="", encoding="utf-8") as f:
            writer = csv.DictWriter(f, fieldnames=CSV_FIELDNAMES)
            if not file_exists:
                writer.writeheader()
            writer.writerow({k: row_dict.get(k, "") for k in CSV_FIELDNAMES})
    except Exception as e:
        log.warning(f"تعذر التدوين في CSV ({type(e).__name__}: {e})")


def _coingecko_pace():
    global LAST_COINGECKO_CALL_TS
    elapsed = time.time() - LAST_COINGECKO_CALL_TS
    if elapsed < COINGECKO_MIN_INTERVAL_SEC:
        time.sleep(COINGECKO_MIN_INTERVAL_SEC - elapsed)
    LAST_COINGECKO_CALL_TS = time.time()


def fetch_coingecko_profile(symbol):
    global COINGECKO_RATE_LIMITED_UNTIL
    sym = symbol.upper().replace("/USDT", "").replace("USDT", "").strip()
    if sym in COINGECKO_CACHE:
        return COINGECKO_CACHE[sym]

    profile = {"name": sym, "categories": [], "description": "", "ok": False, "found_exact": False}
    if sym in COINGECKO_FAILED_RUN_CACHE or time.time() < COINGECKO_RATE_LIMITED_UNTIL:
        return profile

    try:
        _coingecko_pace()
        r = SESSION.get(f"{COINGECKO_API}/search", params={"query": sym}, timeout=8)
        if r.status_code == 429:
            COINGECKO_RATE_LIMITED_UNTIL = time.time() + 90.0
            log.warning(f"CoinGecko rate limit (429) عند البحث عن {sym} — إيقاف مؤقت لبقية هذه الدورة.")
            return profile
        if r.ok:
            coins = r.json().get("coins", [])
            exact = [c for c in coins if str(c.get("symbol", "")).upper() == sym]
            exact.sort(key=lambda c: c.get("market_cap_rank") or 999999)
            target_coin = exact[0] if exact else None
            if target_coin and target_coin.get("id"):
                cg_id = target_coin["id"]
                profile["name"] = target_coin.get("name", sym)
                _coingecko_pace()
                r2 = SESSION.get(
                    f"{COINGECKO_API}/coins/{cg_id}",
                    params={"localization": "false", "tickers": "false", "market_data": "false", "community_data": "false", "developer_data": "false"},
                    timeout=8
                )
                if r2.status_code == 429:
                    COINGECKO_RATE_LIMITED_UNTIL = time.time() + 90.0
                    log.warning(f"CoinGecko rate limit (429) عند جلب تفاصيل {sym} — إيقاف مؤقت لبقية هذه الدورة.")
                    return profile
                if r2.ok:
                    c_data = r2.json()
                    profile["categories"] = [c for c in (c_data.get("categories") or []) if c]
                    raw_desc = (c_data.get("description") or {}).get("en", "")
                    profile["description"] = raw_desc[:900]
                    profile["ok"] = True
                    profile["found_exact"] = True
            elif not exact:
                profile["ok"] = True
                profile["found_exact"] = False
    except Exception as e:
        log.warning(f"تعذر جلب بيانات CoinGecko لـ {sym}: {e}")

    if profile["ok"]:
        COINGECKO_CACHE[sym] = profile
    else:
        COINGECKO_FAILED_RUN_CACHE.add(sym)
    return profile


def auto_verify_coin_shariah(state, symbol, use_ai_for_unknown=False):
    sym = symbol.upper().replace("/USDT", "").replace("USDT", "").strip()
    if not sym:
        return False, "رمز فارغ", {}

    if is_tokenized_stock_base(sym):
        return False, "سهم أمريكي مرمّز (bStock) مستبعد تلقائياً", {"project_name": sym, "sector_ar": "أسهم مرمّزة"}

    if sym in ETHICAL_BLOCKED_BASES or any(sub in sym for sub in ETHICAL_BLOCKED_SUBSTRINGS):
        return False, "العملة مدرجة في قائمة الأنشطة المحظورة شرعاً (قمار/ربا/محتوى محرم)", {"project_name": sym, "sector_ar": "محظور"}

    cache = state.setdefault("shariah_cache", {})
    now_ts = int(time.time())
    cached = cache.get(sym)
    if isinstance(cached, dict):
        expires_ts = int(cached.get("expires_ts", int(cached.get("ts", 0)) + 30 * 86400))
        if now_ts < expires_ts:
            return bool(cached.get("allowed", False)), str(cached.get("reason_ar", "")), cached

    cg = fetch_coingecko_profile(sym)
    if not cg.get("ok"):
        return False, "تعذر جلب بيانات CoinGecko مؤقتاً (فرامل الأمان مفعّلة دون تخزين الحكم)", {"project_name": sym, "sector_ar": "غير محدد"}

    # منع إرسال رمز بدون وصف أو تصنيف إلى Gemini وحفظ النتيجة مؤقتاً ليوم واحد لتقليل استهلاك API
    if not cg.get("found_exact"):
        info = {
            "allowed": False,
            "verdict": "UNKNOWN",
            "project_name": cg["name"],
            "sector_ar": "غير مدرج بدقة",
            "project_summary_ar": "لم يتم العثور على ملف مشروع مطابق بدقة لهذا الرمز على CoinGecko.",
            "reason_ar": "لم يُعثر على مشروع مطابق بدقة على CoinGecko (فرامل الأمان مفعّلة دون استدعاء الذكاء الاصطناعي)",
            "ts": now_ts,
            "expires_ts": now_ts + UNKNOWN_COIN_CACHE_TTL_SEC,
        }
        cache[sym] = info
        return False, info["reason_ar"], info

    cats_lower = " | ".join(cg["categories"]).lower()
    name_lower = cg["name"].lower()

    for kw in BLOCKED_CG_KEYWORDS:
        if kw in cats_lower or kw in name_lower:
            info = {
                "allowed": False,
                "verdict": "HARAM",
                "project_name": cg["name"],
                "sector_ar": ", ".join(cg["categories"][:3]) or kw,
                "project_summary_ar": f"مشروع {cg['name']} يرتبط بنشاط ({kw}) المخالف للضوابط الشرعية.",
                "reason_ar": f"تصنيف/اسم المشروع يتضمن ({kw})",
                "ts": now_ts,
                "expires_ts": now_ts + 30 * 86400,
            }
            cache[sym] = info
            return False, info["reason_ar"], info

    sector_txt = ", ".join(cg["categories"][:2]) if cg["categories"] else "غير محدد"
    if not use_ai_for_unknown:
        return False, "بانتظار التحقق الكامل بالذكاء الاصطناعي", {"project_name": cg["name"], "sector_ar": sector_txt}

    prompt = f"""
افحص عملة **{sym}** ({cg['name']}) شرعياً بدقة:
- التصنيفات: {json.dumps(cg['categories'], ensure_ascii=False)}
- الوصف: "{cg['description']}"
القواعد الصارمة:
1. أرجع HARAM (allowed: false) فوراً إذا كان النشاط الأساسي للمشروع: سهماً مرمّزاً (Tokenized Stock / bStocks / أسهم شركات)، أو قمار/مراهنات، أو محتوى بالغين، أو خمور/مخدرات، أو منصة إقراض/اقتراض ربوية (Lending/Borrowing).
2. أرجع HALAL (allowed: true) فقط إذا كانت عملة رقمية لمشروع تقني واضح ومباح النشاط (ولا تحرم شبكة بلوكتشين عامة لمجرد ذكر تطبيقات الـ DeFi في وصفها).
أرجع JSON فقط:
{{"allowed": false, "verdict": "HARAM", "project_name": "{cg['name']}", "sector_ar": "القطاع بالعربية", "project_summary_ar": "وصف سطر بالعربية", "reason_ar": "سبب الحكم"}}
"""
    ai_res = call_gemini(state, prompt)
    if isinstance(ai_res, dict):
        allowed = bool(ai_res.get("allowed", False)) and str(ai_res.get("verdict", "HARAM")).upper() == "HALAL"
        info = {
            "allowed": allowed,
            "verdict": "HALAL" if allowed else "HARAM",
            "project_name": str(ai_res.get("project_name") or cg["name"]),
            "sector_ar": str(ai_res.get("sector_ar") or sector_txt),
            "project_summary_ar": str(ai_res.get("project_summary_ar") or ""),
            "reason_ar": str(ai_res.get("reason_ar") or ("نشاط تقني مباح" if allowed else "مستبعد احترازياً")),
            "ts": now_ts,
            "expires_ts": now_ts + 30 * 86400,
        }
        cache[sym] = info
        return allowed, info["reason_ar"], info

    return False, "تعذر التحقق بسبب ضغط مؤقت على خوادم الذكاء الاصطناعي (فرامل الأمان مفعّلة)", {"project_name": cg["name"], "sector_ar": sector_txt}


def cleanup_non_compliant_active_trades(state, binance_all, gate_all):
    active = state.get("active_trades", [])
    if not active:
        return
    remaining = []
    removed_msgs = []
    cache = state.get("shariah_cache", {})
    for tr in active:
        sym = tr["base"]
        cached = cache.get(sym)
        # عدم الإغلاق القسري لحالة UNKNOWN (مجرد عدم توفر بيانات CoinGecko)
        explicitly_banned = (
            isinstance(cached, dict)
            and (cached.get("allowed") is False)
            and str(cached.get("verdict", "HARAM")).upper() == "HARAM"
        )
        if is_tokenized_stock_base(sym) or sym in ETHICAL_BLOCKED_BASES or any(sub in sym for sub in ETHICAL_BLOCKED_SUBSTRINGS) or explicitly_banned:
            ex = tr.get("exchange", "Binance")
            exch_loaded = bool(gate_all) if ex == "Gate.io" else bool(binance_all)
            cur_info = (gate_all or {}).get(sym) if ex == "Gate.io" else (binance_all or {}).get(sym)
            if not cur_info and not exch_loaded:
                remaining.append(tr)
                continue
            reason = str(cached.get("reason_ar", "محظورة بالفلتر الشرعي/الأصول")) if explicitly_banned else "سهم مرمّز أو نشاط محظور تلقائياً"
            entry = float(tr["entry"])
            cur_p = cur_info["price"] if cur_info else float(tr.get("last_price") or entry)
            net_pnl = (((cur_p - entry) / entry) * 100.0) - ROUND_TRIP_FEE_PCT
            record_trade_outcome(state, tr, "SHARIAH_AUTO_CLOSE", net_pnl)
            removed_msgs.append(
                f"🚫 <b>تم إغلاق صفقة {sym}/USDT ({ex}) تلقائياً</b> (صافي الربح/الخسارة: <b>{net_pnl:+.2f}%</b>)\n"
                f"• <b>السبب:</b> {html.escape(reason)}"
            )
        else:
            remaining.append(tr)

    if removed_msgs:
        state["active_trades"] = remaining
        send_telegram("🛡️ <b>تنبيه الفلتر الشرعي التلقائي (تنظيف المحفظة):</b>\n\n" + "\n\n".join(removed_msgs))


def build_stats_report(state):
    lt = state.get("lifetime_stats") or {}
    if int(lt.get("total", 0)) > 0:
        total = int(lt["total"])
        wins = int(lt.get("wins", 0))
        losses = int(lt.get("losses", 0))
        evens = int(lt.get("evens", 0))
        counted = wins + losses
        win_rate = (wins / counted * 100.0) if counted > 0 else 0.0
        net_pnl = float(lt.get("net_pnl", 0.0))
        avg_win = (float(lt.get("sum_win_pnl", 0.0)) / wins) if wins > 0 else 0.0
        avg_loss = (float(lt.get("sum_loss_pnl", 0.0)) / losses) if losses > 0 else 0.0
        ex_summary = lt.get("by_exchange") or {}
        st_summary = lt.get("by_strategy") or {}
    else:
        closed_rows = []
        if GIST_CSV_BUFFER.strip():
            try:
                reader = csv.DictReader(io.StringIO(GIST_CSV_BUFFER))
                for row in reader:
                    if row.get("event") == "CLOSE" and row.get("pnl_pct") not in (None, ""):
                        closed_rows.append({
                            "exchange": row.get("exchange", "Binance"),
                            "strategy": row.get("strategy", "Dual Engine"),
                            "outcome": row.get("outcome", ""),
                            "pnl_pct": float(row.get("pnl_pct", 0.0)),
                        })
            except Exception:
                pass
        if not closed_rows:
            for d in state.get("past_decisions", []):
                closed_rows.append({
                    "exchange": d.get("exchange", "Binance"),
                    "strategy": d.get("strategy", "Dual Engine"),
                    "outcome": d.get("outcome", ""),
                    "pnl_pct": float(d.get("pnl_pct", 0.0)),
                })

        if not closed_rows:
            return (
                "📊 <b>إحصائيات الأداء الصافية (Sniper V22.11)</b>\n\n"
                "لا توجد صفقات مغلقة مسجّلة حتى الآن.\n"
                f"• الصفقات المفتوحة حالياً: <b>{len(state.get('active_trades', []))}</b>"
            )

        total = len(closed_rows)
        win_list, loss_list = [], []
        ex_summary, st_summary = {}, {}
        for r in closed_rows:
            p = r["pnl_pct"]
            is_real_win, is_real_loss = classify_pnl_result(p, r.get("outcome", ""))
            ex = r["exchange"] or "Binance"
            ex_d = ex_summary.setdefault(ex, {"w": 0, "l": 0, "pnl": 0.0})
            ex_d["pnl"] += p

            st = r["strategy"] or "Dual Engine"
            st_d = st_summary.setdefault(st, {"w": 0, "l": 0, "pnl": 0.0})
            st_d["pnl"] += p

            if is_real_win:
                win_list.append(p)
                ex_d["w"] += 1
                st_d["w"] += 1
            elif is_real_loss:
                loss_list.append(p)
                ex_d["l"] += 1
                st_d["l"] += 1

        wins, losses = len(win_list), len(loss_list)
        evens = total - wins - losses
        counted = wins + losses
        win_rate = (wins / counted * 100.0) if counted > 0 else 0.0
        net_pnl = sum(r["pnl_pct"] for r in closed_rows)
        avg_win = (sum(win_list) / wins) if wins > 0 else 0.0
        avg_loss = (sum(loss_list) / losses) if losses > 0 else 0.0

    ex_lines = []
    for ex, d in ex_summary.items():
        tot_ex = d["w"] + d["l"]
        wr_ex = (d["w"] / tot_ex * 100.0) if tot_ex > 0 else 0.0
        ex_lines.append(f"• <b>{html.escape(ex)}:</b> {d['w']} ربح / {d['l']} خسارة ({wr_ex:.0f}%) | صافي: <b>{d['pnl']:+.2f}%</b>")

    sorted_strats = sorted(st_summary.items(), key=lambda x: (x[1]["pnl"], x[1]["w"]), reverse=True)[:5]
    st_lines = []
    for st, d in sorted_strats:
        tot_st = d["w"] + d["l"]
        wr_st = (d["w"] / tot_st * 100.0) if tot_st > 0 else 0.0
        st_lines.append(f"• <b>{html.escape(st)}:</b> {d['w']}W/{d['l']}L ({wr_st:.0f}%) | <b>{d['pnl']:+.2f}%</b>")

    return (
        f"📊 <b>التقرير الإحصائي الدائم بعد خصم العمولات — Sniper V22.11</b>\n\n"
        f"• إجمالي الصفقات المغلقة: <b>{total}</b> (ربح: <b>{wins}</b> ✅ | خسارة: <b>{losses}</b> 🛑 | تعادل مؤمّن: <b>{evens}</b> 🔒)\n"
        f"• نسبة النجاح الصافية: <b>{win_rate:.1f}%</b>\n"
        f"• صافي الربح التراكمي (بعد خصم {ROUND_TRIP_FEE_PCT}% رسوم): <b>{net_pnl:+.2f}%</b>\n"
        f"• متوسط الصفقة الرابحة: <b>{avg_win:+.2f}%</b> | الخاسرة: <b>{avg_loss:+.2f}%</b>\n\n"
        f"🏦 <b>الأداء حسب المنصة:</b>\n" + ("\n".join(ex_lines) if ex_lines else "• لا يوجد") + "\n\n"
        f"🎯 <b>أبرز الاستراتيجيات:</b>\n" + ("\n".join(st_lines) if st_lines else "• لا يوجد")
    )


def _split_long_line_html_safe(line, limit=3900):
    parts = []
    rem = line
    while len(rem) > limit:
        cut = rem.rfind(" ", 0, limit)
        if cut <= 0:
            cut = limit
        candidate = rem[:cut]
        last_lt = candidate.rfind("<")
        last_gt = candidate.rfind(">")
        if last_lt > last_gt and last_lt > 0:
            cut = last_lt
        if cut <= 0:
            cut = limit
        parts.append(rem[:cut].rstrip())
        rem = rem[cut:].lstrip()
    if rem:
        parts.append(rem)
    return parts


def _split_block_safely(block, limit=3900):
    parts = []
    cur = ""
    for line in block.split("\n"):
        if len(line) > limit:
            if cur:
                parts.append(cur)
                cur = ""
            parts.extend(_split_long_line_html_safe(line, limit))
            continue
        if len(cur) + len(line) + 1 <= limit:
            cur = f"{cur}\n{line}" if cur else line
        else:
            if cur:
                parts.append(cur)
            cur = line
    if cur:
        parts.append(cur)
    return parts


def send_telegram(text):
    if not TELEGRAM_TOKEN or not CHAT_ID:
        return False
    url = f"https://api.telegram.org/bot{TELEGRAM_TOKEN}/sendMessage"
    chunks = []
    current = ""
    for block in text.split("\n\n"):
        if len(current) + len(block) + 2 <= 3900:
            current = f"{current}\n\n{block}" if current else block
        else:
            if current:
                chunks.append(current)
            if len(block) <= 3900:
                current = block
            else:
                chunks.extend(_split_block_safely(block, 3900))
                current = ""
    if current:
        chunks.append(current)

    ok = True
    for chunk in chunks:
        try:
            r = SESSION.post(
                url,
                json={"chat_id": CHAT_ID, "text": chunk, "parse_mode": "HTML", "disable_web_page_preview": True},
                timeout=15
            )
            if r.status_code == 400:
                plain_chunk = html.unescape(re.sub(r"<[^>]+>", "", chunk))
                r2 = SESSION.post(
                    url,
                    json={"chat_id": CHAT_ID, "text": plain_chunk, "disable_web_page_preview": True},
                    timeout=15
                )
                if not r2.ok:
                    log.warning(f"فشل إرسال تليجرام حتى بعد التحويل النصي (HTTP {r2.status_code})")
                    ok = False
            elif not r.ok:
                log.warning(f"فشل إرسال تليجرام (HTTP {r.status_code})")
                ok = False
        except Exception as e:
            log.warning(f"خطأ اتصال بتليجرام ({type(e).__name__}: {e})")
            ok = False
    return ok


def check_coin_shariah_and_project(state, symbol, binance_all=None, gate_all=None):
    sym = symbol.upper().replace("/USDT", "").replace("USDT", "").strip()
    if not sym:
        return "⚠️ اكتب رمز العملة بعد الأمر مثل: <code>/check BEAT</code>"

    if is_tokenized_stock_base(sym):
        return (
            f"🏦 <b>تنبيه أصول البورصة المرمّزة — {html.escape(sym)}</b>\n"
            f"• <b>الحالة:</b> 🚫 <b>مستبعد تلقائياً من التداول</b>\n"
            f"• <b>السبب:</b> هذا الرمز يمثل سهماً أمريكياً مرمّزاً (bStock) وليس عملة رقمية، ويخضع لساعات البورصة الأمريكية وفجواتها السعرية."
        )

    state.get("shariah_cache", {}).pop(sym, None)
    COINGECKO_CACHE.pop(sym, None)
    COINGECKO_FAILED_RUN_CACHE.discard(sym)
    allowed, reason, info = auto_verify_coin_shariah(state, sym, use_ai_for_unknown=True)

    b_info = (binance_all or {}).get(sym)
    g_info = (gate_all or {}).get(sym)
    market_line = ""
    if b_info or g_info:
        parts = []
        if b_info:
            parts.append(f"Binance: <code>{b_info['price']}</code> ({b_info['chg_24h']:+.1f}%)")
        if g_info:
            parts.append(f"Gate.io: <code>{g_info['price']}</code> ({g_info['chg_24h']:+.1f}%)")
        market_line = "\n💵 <b>السعر الحي:</b> " + " | ".join(parts)

    badge = "✅ <b>مباحة النشاط (تجوز المضاربة الفورية Spot)</b>" if allowed else "🚫 <b>محرمة النشاط / مستبعدة (فرامل الأمان)</b>"
    proj_name = info.get("project_name", sym)
    sector = info.get("sector_ar", "غير محدد")
    summary = info.get("project_summary_ar", "")

    return (
        f"🕌 <b>الفحص الشرعي والتعريفي — {html.escape(sym)} ({html.escape(str(proj_name))})</b>\n"
        f"• <b>النتيجة:</b> {badge}{market_line}\n"
        f"• <b>القطاع:</b> {html.escape(str(sector))}\n"
        f"• <b>طبيعة المشروع:</b> {html.escape(str(summary))}\n"
        f"• <b>البيان الشرعي:</b> {html.escape(str(reason))}"
    )


def fetch_crypto_news(max_age_minutes=45):
    now_utc = datetime.now(timezone.utc)
    collected = []
    headers = {"User-Agent": "Mozilla/5.0"}
    for source_name, feed_url in NEWS_FEEDS:
        try:
            r = SESSION.get(clean_url(feed_url), headers=headers, timeout=10)
            if not r.ok:
                continue
            root = ET.fromstring(r.content)
            for item in root.findall(".//item")[:8]:
                title = (item.findtext("title") or "").strip()
                raw_link = (item.findtext("link") or "").strip()
                link = raw_link.split("?")[0].rstrip("/")
                pub_date_str = (item.findtext("pubDate") or "").strip()
                if not title or not link or not pub_date_str:
                    continue
                try:
                    pub_dt = parsedate_to_datetime(pub_date_str)
                    if pub_dt.tzinfo is None:
                        pub_dt = pub_dt.replace(tzinfo=timezone.utc)
                    age_mins = (now_utc - pub_dt).total_seconds() / 60.0
                except Exception:
                    continue
                if -5 <= age_mins <= max_age_minutes:
                    collected.append({
                        "source": source_name,
                        "title": title,
                        "link": link,
                        "age_mins": max(0, round(age_mins))
                    })
        except Exception as e:
            log.warning(f"تعذر جلب أخبار {source_name}: {e}")
    return collected


def check_trusted_news_danger(news_list):
    critical_words = (
        "usdt depeg", "usdc depeg", "binance delisting", "binance hack",
        "exchange hack", "insolvency", "bankruptcy", "sec lawsuit", "emergency halt"
    )
    positive_overrides = (
        "dismissed", "dropped", "wins", "settled", "recovered", "avoids", "no hack", "return crypto", "frozen after"
    )
    for item in news_list:
        title_low = item["title"].lower()
        if any(pos in title_low for pos in positive_overrides):
            continue
        if any(word in title_low for word in critical_words):
            return True, f"[{item['source']}] {item['title']}"
    return False, ""


def inspect_news_coin_snapshot(state, base, b_info, g_info):
    if not is_valid_base(base):
        return None, "مستبعدة بالفلتر الأخلاقي/الأصول"

    allowed, shariah_reason, shariah_info = auto_verify_coin_shariah(state, base, use_ai_for_unknown=True)
    if not allowed:
        return None, f"مستبعدة شرعياً ({shariah_reason})"

    vols = []
    if b_info and b_info["vol_usd"] > 0:
        vols.append(("Binance", b_info["vol_usd"], b_info))
    if g_info and g_info["vol_usd"] > 0:
        vols.append(("Gate.io", g_info["vol_usd"], g_info))
    if not vols:
        return None, "غير مدرجة على Binance أو Gate.io"

    vols.sort(key=lambda x: x[1], reverse=True)
    exch_name, _, info = vols[0]

    rsi_txt = "غير متاح"
    try:
        if exch_name == "Binance":
            r = SESSION.get(f"{BINANCE_API}/api/v3/klines", params={"symbol": info["symbol"], "interval": "1h", "limit": 35}, timeout=7)
            if r.ok:
                kl = r.json()
                if isinstance(kl, list) and len(kl) >= 20:
                    closes = [float(k[4]) for k in kl][:-1]
                    rsi_txt = f"{calc_wilder_rsi(closes, 14):.1f}"
        else:
            r = SESSION.get(f"{GATE_API}/spot/candlesticks", params={"currency_pair": info["pair"], "interval": "1h", "limit": 35}, timeout=7)
            if r.ok:
                kl = r.json()
                if isinstance(kl, list) and len(kl) >= 20:
                    kl = sorted(kl, key=lambda x: int(float(x[0])))
                    closes = [float(k[2]) for k in kl][:-1]
                    rsi_txt = f"{calc_wilder_rsi(closes, 14):.1f}"
    except Exception:
        pass

    item = {
        "base": base,
        "primary_exchange": exch_name,
        "engine_used": "MOMENTUM",
        "price": info["price"],
        "chg_24h": info["chg_24h"],
        "rsi": rsi_txt,
        "project_name": shariah_info.get("project_name", base),
        "sector_ar": shariah_info.get("sector_ar", "تقنية"),
        "_raw_info": info,
    }
    item = enrich_whales_stage2(item)
    return item, "OK"


def _has_actionable_news_keywords(news_items, active_coins):
    catalyst_hints = (
        "list", "listing", "partner", "partnership", "burn", "buyback",
        "mainnet", "launch", "upgrade", "airdrop", "grant", "integrate",
        "integration", "adopt", "adoption", "hack", "exploit", "delist", "sec"
    )
    active_low = [c.lower() for c in active_coins if c]
    for n in news_items:
        t_low = n["title"].lower()
        if any(re.search(rf"\b{re.escape(c)}\b", t_low) for c in active_low):
            return True
        if any(re.search(rf"\b{re.escape(h)}\b", t_low) for h in catalyst_hints):
            return True
    return False


def _append_seen_news(state, news_items):
    seen_links_list = list(dict.fromkeys(state.get("seen_news_links", [])))
    seen_titles_list = list(dict.fromkeys(state.get("seen_news_titles", [])))
    seen_links_set = set(seen_links_list)
    seen_titles_set = set(seen_titles_list)
    for n in news_items:
        lnk = n["link"]
        if lnk not in seen_links_set:
            seen_links_set.add(lnk)
            seen_links_list.append(lnk)
        t_low = n["title"].lower()
        if t_low not in seen_titles_set:
            seen_titles_set.add(t_low)
            seen_titles_list.append(t_low)
    state["seen_news_links"] = seen_links_list[-250:]
    state["seen_news_titles"] = seen_titles_list[-250:]


def process_news_driven_trades(state, raw_news=None, force_manual=False, binance_all=None, gate_all=None):
    if not force_manual and not state.get("news_enabled", True):
        return

    seen_links = set(state.get("seen_news_links", []))
    seen_titles = set(state.get("seen_news_titles", []))
    if raw_news is None:
        raw_news = fetch_crypto_news(max_age_minutes=180 if force_manual else 45)
    fresh_news = (
        [n for n in raw_news if n["link"] not in seen_links and n["title"].lower() not in seen_titles]
        if not force_manual else raw_news[:18]
    )

    if not fresh_news:
        if force_manual:
            send_telegram("📰 <b>رادار أخبار العملات:</b> لا توجد أخبار جديدة عاجلة في الوقت الحالي.")
        return

    active_coins = [t["base"] for t in state.get("active_trades", [])]
    if not force_manual and not _has_actionable_news_keywords(fresh_news, active_coins):
        _append_seen_news(state, fresh_news)
        return

    prompt = f"""
أنت رادار متابعة أخبار لنظام Sniper V22.11.
العملات المفتوحة حالياً في محفظة المستخدم: {active_coins if active_coins else "لا يوجد"}.

قواعد الفلتر الأخلاقي والشرعي الصارم (إلزامي):
- استبعد فوراً أي عملة أو خبر يرتبط بـ: القمار والمراهنات (Gambling/Betting/Casino)، الدعارة أو محتوى البالغين (Adult/NSFW)، الخمور والمخدرات (Alcohol/Cannabis)، أو المنصات الربوية الصرفة للإقراض بفائدة (Lending/Borrowing).

المطلوب بدقة:
1. استخرج الأخبار المهمة (`coin_news`) التي تخص **عملة رقمية محددة ومباحة النشاط** (ليست البيتكوين العام) مثل: إدراج على منصة، شراكة كبرى، حرق عملات، إعادة شراء Buyback، إطلاق شبكة، اعتماد مؤسسي، أو ترقية مهمة.
2. استخرج `portfolio_warnings` **فقط** إذا كان هناك خبر سلبي خطير يخص إحدى العملات المفتوحة حالياً في محفظة المستخدم ({active_coins}).
3. تجاهل المقالات العامة أو مقالات الرأي.

الأخبار الخام:
{json.dumps(fresh_news[:20], ensure_ascii=False)}

أرجع JSON بهذه البنية الدقيقة فقط:
{{
  "coin_news": [
    {{
      "coin_symbol": "الرمز بالإنجليزية مثل SOL أو LINK",
      "catalyst_type": "إدراج / شراكة / حرق / إعادة شراء / تطوير",
      "headline_ar": "شرح الخبر بالعربية في سطر واحد واضح ومباشر",
      "source": "اسم المصدر",
      "link": "الرابط الأصلي"
    }}
  ],
  "portfolio_warnings": [
    {{
      "coin_symbol": "رمز العملة المفتوحة",
      "headline_ar": "ملخص التحذير بالعربية",
      "source": "اسم المصدر",
      "link": "الرابط الأصلي"
    }}
  ]
}}
"""
    res = call_gemini(state, prompt)
    # عدم تعليم الأخبار كمقروءة عند فشل Gemini المؤقت كي يُعاد فحصها في الدورة القادمة
    if not isinstance(res, dict):
        return

    _append_seen_news(state, fresh_news)

    warnings = res.get("portfolio_warnings") or []
    for w in warnings:
        sym = str(w.get("coin_symbol", "")).upper().strip()
        if sym in active_coins:
            src_html = _render_source_link(w.get("source", "المصدر"), w.get("link", ""))
            send_telegram(
                f"🚨 <b>تنبيه خبر سلبي على عملة في محفظتك ({html.escape(sym)})!</b>\n"
                f"• <b>الخبر:</b> {html.escape(str(w.get('headline_ar', '')))}\n"
                f"• المصدر: {src_html}"
            )

    news_items = res.get("coin_news") or []
    if not news_items:
        if force_manual:
            send_telegram("📰 <b>رادار أخبار العملات:</b> تم فحص آخر الأخبار ولا يوجد حالياً خبر مؤثر على عملة مباحة النشاط.")
        return

    news_blocks = []
    for item in news_items[:5]:
        sym = str(item.get("coin_symbol", "")).upper().replace("/USDT", "").replace("USDT", "").strip()
        if not sym or sym in ("BTC", "USDT", "USDC") or not is_valid_base(sym):
            continue

        headline_ar = str(item.get("headline_ar", "")).strip()
        catalyst = str(item.get("catalyst_type", "تطور / خبر")).strip()
        src_html = _render_source_link(item.get("source", "المصدر"), item.get("link", ""))

        b_info = (binance_all or {}).get(sym)
        g_info = (gate_all or {}).get(sym)
        snap, status = inspect_news_coin_snapshot(state, sym, b_info, g_info)

        if not snap:
            if status.startswith("مستبعدة شرعياً"):
                continue
            news_blocks.append(
                f"📰 <b>{html.escape(sym)}</b> ({html.escape(catalyst)})\n"
                f"• <b>الخبر:</b> {html.escape(headline_ar)}\n"
                f"• <b>الوضع:</b> {html.escape(status)}\n"
                f"• المصدر: {src_html}"
            )
            continue

        buy_pct = snap["taker_buy_pct"]
        if buy_pct >= 54.0 and snap["chg_24h"] < 12.0:
            flow_note = f"سيولة شراء حقيقية داعمة ({buy_pct}%)"
        elif snap["chg_24h"] >= 12.0:
            flow_note = f"العملة صعدت مسبقاً (+{snap['chg_24h']:.1f}%) — احذر مطاردة القمة"
        elif buy_pct < 45.0:
            flow_note = f"ضغط بيع/تصريف رغم الخبر (الشراء الفوري {buy_pct}% فقط)"
        else:
            flow_note = f"توازن/ترقّب في السيولة (الشراء الفوري {buy_pct}%)"

        news_blocks.append(
            f"📰 <b>{html.escape(sym)}/USDT ({snap['primary_exchange']})</b> — {html.escape(catalyst)}\n"
            f"• <b>الخبر:</b> {html.escape(headline_ar)}\n"
            f"• <b>وضع العملة لحظة الخبر:</b> السعر <code>{snap['price']}</code> (<b>{snap['chg_24h']:+.1f}%</b>) | RSI: <b>{snap['rsi']}</b>\n"
            f"• <b>قراءة السيولة:</b> {flow_note}\n"
            f"• المصدر: {src_html}"
        )

    if news_blocks:
        send_telegram(
            "📡 <b>رادار أخبار العملات (متابعة إخبارية مستقلة — بدون فتح صفقات):</b>\n\n"
            + "\n\n".join(news_blocks)
        )


def evolve_bot_mathematically(state, allow_loosen=True, engine_mode="DIP_HUNTER"):
    tuning = state.setdefault("tuning", dict(DEFAULT_TUNING))
    decisions = state.get("past_decisions", [])
    unevaluated = [d for d in decisions if not d.get("evaluated")]
    now_ts = int(time.time())

    last_sig_ts = int(state.get("last_signal_created_ts", now_ts))
    if allow_loosen and not unevaluated and (now_ts - last_sig_ts) >= 10 * 3600:
        changes = []
        old_whale = tuning["min_whale_buy_normal"]
        tuning["min_whale_buy_normal"] = round(max(51.0, tuning["min_whale_buy_normal"] - 0.5), 1)
        if tuning["min_whale_buy_normal"] != old_whale:
            changes.append(f"الحيتان {old_whale}%→{tuning['min_whale_buy_normal']}%")

        if engine_mode == "MOMENTUM":
            old_rsi_m = tuning["max_rsi_mom"]
            old_adx_m = tuning["min_adx_mom"]
            old_mfi_m = tuning["min_mfi_mom"]
            tuning["max_rsi_mom"] = round(min(66.0, tuning["max_rsi_mom"] + 1.0), 1)
            tuning["min_adx_mom"] = round(max(17.0, tuning["min_adx_mom"] - 1.0), 1)
            tuning["min_mfi_mom"] = round(max(46.0, tuning["min_mfi_mom"] - 1.0), 1)
            if tuning["max_rsi_mom"] != old_rsi_m:
                changes.append(f"RSI الزخم {old_rsi_m}→{tuning['max_rsi_mom']}")
            if tuning["min_adx_mom"] != old_adx_m:
                changes.append(f"ADX {old_adx_m}→{tuning['min_adx_mom']}")
            if tuning["min_mfi_mom"] != old_mfi_m:
                changes.append(f"MFI {old_mfi_m}→{tuning['min_mfi_mom']}")
        else:
            old_rsi = tuning["max_rsi_dip"]
            tuning["max_rsi_dip"] = round(min(39.0, tuning["max_rsi_dip"] + 1.0), 1)
            if tuning["max_rsi_dip"] != old_rsi:
                changes.append(f"RSI القاع {old_rsi}→{tuning['max_rsi_dip']}")

        state["last_signal_created_ts"] = now_ts
        if changes:
            msg = f"معايرة هدوء السوق (10س - {engine_mode}): " + " | ".join(changes)
            state.setdefault("learning_log", []).append(msg)
            state["learning_log"] = state["learning_log"][-8:]
            log.info(f"🧠 [تعلّم ذاتي]: {msg}")
        return

    if not unevaluated:
        return

    window = decisions[-20:]
    wins, losses = [], []
    for d in window:
        is_w, is_l = classify_pnl_result(d.get("pnl_pct", 0), d.get("outcome", ""))
        if is_w:
            wins.append(d)
        elif is_l:
            losses.append(d)
    total_counted = len(wins) + len(losses)

    # لا نعلّم الصفقات كمقيّمة إلا بعد اجتياز الحد الأدنى للعينات وفترة التهدئة
    if total_counted < 6:
        return
    if (now_ts - int(state.get("last_tuning_ts", 0))) < TUNING_COOLDOWN_SECONDS:
        return

    for d in unevaluated:
        d["evaluated"] = True

    win_rate = (len(wins) / total_counted) * 100.0
    changes = []

    if win_rate < 52.0:
        new_rsi = round(max(29.0, tuning["max_rsi_dip"] - 1.0), 1)
        if new_rsi != tuning["max_rsi_dip"]:
            changes.append(f"RSI القاع {tuning['max_rsi_dip']}→{new_rsi}")
            tuning["max_rsi_dip"] = new_rsi
        new_rsi_m = round(max(58.0, tuning["max_rsi_mom"] - 1.0), 1)
        if new_rsi_m != tuning["max_rsi_mom"]:
            changes.append(f"RSI الزخم {tuning['max_rsi_mom']}→{new_rsi_m}")
            tuning["max_rsi_mom"] = new_rsi_m
        new_w = round(min(56.5, tuning["min_whale_buy_normal"] + 0.5), 1)
        if new_w != tuning["min_whale_buy_normal"]:
            changes.append(f"حيتان {tuning['min_whale_buy_normal']}%→{new_w}%")
            tuning["min_whale_buy_normal"] = new_w
    elif allow_loosen and win_rate >= 68.0 and total_counted >= 8:
        if engine_mode == "MOMENTUM":
            new_rsi_m = round(min(66.0, tuning["max_rsi_mom"] + 1.0), 1)
            if new_rsi_m != tuning["max_rsi_mom"]:
                changes.append(f"RSI الزخم {tuning['max_rsi_mom']}→{new_rsi_m}")
                tuning["max_rsi_mom"] = new_rsi_m
        else:
            new_rsi = round(min(39.0, tuning["max_rsi_dip"] + 1.0), 1)
            if new_rsi != tuning["max_rsi_dip"]:
                changes.append(f"RSI القاع {tuning['max_rsi_dip']}→{new_rsi}")
                tuning["max_rsi_dip"] = new_rsi

    if changes:
        state["last_tuning_ts"] = now_ts
        summary = f"نسبة النجاح ({win_rate:.0f}% من {total_counted} صفقات) ← تعديل تلقائي: " + " | ".join(changes)
        state.setdefault("learning_log", []).append(summary)
        state["learning_log"] = state["learning_log"][-8:]
        log.info(f"🧠 [تعلّم ذاتي]: {summary}")


def _fetch_single_ticker_price(base, exchange):
    try:
        if exchange == "Gate.io":
            r = SESSION.get(f"{GATE_API}/spot/tickers", params={"currency_pair": f"{base}_USDT"}, timeout=6)
            if r.ok:
                data = r.json()
                if isinstance(data, list) and data:
                    p = float(data[0].get("last", 0))
                    if p > 0:
                        return p
        else:
            r = SESSION.get(f"{BINANCE_API}/api/v3/ticker/price", params={"symbol": f"{base}USDT"}, timeout=6)
            if r.ok:
                p = float(r.json().get("price", 0))
                if p > 0:
                    return p
    except Exception:
        pass
    return None


def process_telegram_commands(state, binance_all=None, gate_all=None):
    global GIST_CSV_BUFFER
    if not TELEGRAM_TOKEN or not CHAT_ID:
        return
    offset = int(state.get("last_update_id", 0)) + 1
    try:
        r = SESSION.get(
            f"https://api.telegram.org/bot{TELEGRAM_TOKEN}/getUpdates",
            params={"offset": offset, "timeout": 1},
            timeout=6
        )
        if not r.ok:
            return
        updates = r.json().get("result", [])
    except Exception:
        return

    if not updates:
        return

    state_dirty = False
    for upd in updates:
        upd_id = upd.get("update_id", 0)
        if upd_id > state.get("last_update_id", 0):
            state["last_update_id"] = upd_id
            state_dirty = True
        msg = upd.get("message") or {}
        if str((msg.get("chat") or {}).get("id", "")) != str(CHAT_ID):
            continue
        text = (msg.get("text") or "").strip()
        if not text.startswith("/"):
            continue
        parts = text.split()
        cmd = parts[0].lower().split("@")[0]

        if cmd == "/pause":
            state["paused"] = True
            state_dirty = True
            send_telegram("⏸️ <b>تم إيقاف الإشارات الجديدة مؤقتاً.</b>\nسيستمر البوت في مراقبة الصفقات المفتوحة وتأمين الأرباح. أرسل /resume للاستئناف.")
        elif cmd == "/resume":
            state["paused"] = False
            state_dirty = True
            send_telegram("▶️ <b>تم استئناف عمل القناص الهجين V22.11 بالكامل.</b>")
        elif cmd == "/scan":
            state["force_scan_report"] = True
            state_dirty = True
            send_telegram("🔎 <b>تم استلام طلب الفحص والتشخيص الفوري!</b>\nسيتم فحص السوق الآن وتوضيح أقرب الفرص وأسباب الانتظار.")
        elif cmd == "/check":
            if len(parts) < 2:
                send_telegram("⚠️ اكتب رمز العملة بعد الأمر مثل: <code>/check BEAT</code>")
            else:
                report = check_coin_shariah_and_project(state, parts[1], binance_all, gate_all)
                state_dirty = True
                send_telegram(report)
        elif cmd == "/news":
            if len(parts) >= 2 and parts[1].lower() in ("off", "stop"):
                state["news_enabled"] = False
                state_dirty = True
                send_telegram("🔕 <b>تم إيقاف رادار الأخبار التلقائي.</b>\nيمكنك تشغيله يدوياً في أي وقت بإرسال <code>/news</code> أو تفعيله بـ <code>/news on</code>.")
            elif len(parts) >= 2 and parts[1].lower() in ("on", "start"):
                state["news_enabled"] = True
                state_dirty = True
                send_telegram("🔔 <b>تم تفعيل رادار أخبار العملات التلقائي (للمتابعة فقط دون فتح صفقات).</b>")
            else:
                process_news_driven_trades(state, force_manual=True, binance_all=binance_all, gate_all=gate_all)
                state_dirty = True
        elif cmd == "/stats":
            send_telegram(build_stats_report(state))
        elif cmd == "/trades":
            active = state.get("active_trades", [])
            if not active:
                send_telegram("📭 <b>لا توجد صفقات مفتوحة حالياً.</b>")
            else:
                total_alloc = sum(float(t.get("pos_usd", 0)) for t in active)
                t_lines = [f"📂 <b>الصفقات المفتوحة حالياً ({len(active)})</b> | المحجوز: <b>{total_alloc:,.0f}$</b>\n"]
                for idx, tr in enumerate(active, 1):
                    b = tr["base"]
                    ex = tr.get("exchange", "Binance")
                    entry = float(tr["entry"])
                    cur_info = (gate_all or {}).get(b) if ex == "Gate.io" else (binance_all or {}).get(b)
                    cur_p = cur_info["price"] if cur_info else float(tr.get("last_price") or entry)
                    pnl = ((cur_p - entry) / entry) * 100.0
                    icon = "🚀" if tr.get("tp2_hit") else ("🟢" if pnl >= 0 else "🔴")
                    if tr.get("tp2_hit"):
                        mode_tag = " [ركوب القمة 🌊]"
                    elif tr.get("tp1_hit"):
                        mode_tag = " [مؤمّنة بربح 🛡️]"
                    elif tr.get("mid_lock_hit"):
                        mode_tag = " [تتبع متدرج 📈]"
                    elif tr.get("be_hit"):
                        mode_tag = " [نقطة الدخول 🔒]"
                    else:
                        mode_tag = ""
                    t_lines.append(
                        f"{idx}) <b>{b}/USDT ({ex})</b> {icon} <b>{pnl:+.2f}%</b>{mode_tag}\n"
                        f"   • دخول: <code>{entry}</code> | حالي: <code>{cur_p}</code> | أعلى قمة: <code>{tr.get('highest_price', cur_p)}</code>\n"
                        f"   • TP1: <code>{tr['tp1']}</code> {'✅' if tr.get('tp1_hit') else ''} | TP2: <code>{tr['tp2']}</code> {'✅' if tr.get('tp2_hit') else ''} | SL: <code>{tr['sl']}</code>"
                    )
                send_telegram("\n".join(t_lines))
        elif cmd == "/close":
            if len(parts) < 2:
                send_telegram("⚠️ اكتب رمز العملة للإغلاق اليدوي مثل: <code>/close XRP</code>")
            else:
                target = parts[1].upper().replace("/USDT", "").replace("USDT", "").strip()
                active = state.get("active_trades", [])
                found = [t for t in active if t["base"] == target]
                if not found:
                    send_telegram(f"⚠️ لا توجد صفقة مفتوحة لعملة <b>{html.escape(target)}</b>.")
                else:
                    tr = found[0]
                    ex = tr.get("exchange", "Binance")
                    entry = float(tr["entry"])
                    cur_info = (gate_all or {}).get(target) if ex == "Gate.io" else (binance_all or {}).get(target)
                    cur_p = cur_info["price"] if cur_info else _fetch_single_ticker_price(target, ex)
                    if cur_p is None or cur_p <= 0:
                        send_telegram(f"⚠️ تعذر جلب السعر الحي لعملة <b>{html.escape(target)}</b> على {ex}. حاول مرة أخرى بعد قليل.")
                    else:
                        net_pnl = (((cur_p - entry) / entry) * 100.0) - ROUND_TRIP_FEE_PCT
                        state["active_trades"] = [t for t in active if t["base"] != target]
                        record_trade_outcome(state, tr, "MANUAL_CLOSE", net_pnl)
                        state_dirty = True
                        send_telegram(f"✅ <b>تم إغلاق صفقة {target}/USDT يدوياً</b> بسعر <code>{cur_p}</code> (صافي بعد الرسوم: <b>{net_pnl:+.2f}%</b>).")
        elif cmd == "/reset":
            active_count = len(state.get("active_trades", []))
            if active_count > 0 and (len(parts) < 2 or parts[1].lower() != "confirm"):
                send_telegram(
                    f"⚠️ <b>تنبيه:</b> لديك حالياً <b>{active_count}</b> صفقات مفتوحة!\n"
                    f"لتأكيد التصفير الكامل وحذف الصفقات أرسل: <code>/reset confirm</code>"
                )
            else:
                cap = state.get("capital_usd", DEFAULT_CAPITAL_USD)
                last_id = state.get("last_update_id", 0)
                fresh = default_state()
                fresh["capital_usd"] = cap
                fresh["last_update_id"] = last_id
                GIST_CSV_BUFFER = ",".join(CSV_FIELDNAMES) + "\n"
                if os.path.exists(HISTORY_CSV_FILE):
                    try:
                        with open(HISTORY_CSV_FILE, "w", encoding="utf-8") as f:
                            f.write(GIST_CSV_BUFFER)
                    except Exception:
                        pass
                state.clear()
                state.update(fresh)
                state_dirty = True
                send_telegram(f"🧹 <b>تم تصفير الذاكرة وسجل الإحصائيات والصفقات بنجاح.</b>\nرأس المال المحفوظ: <b>{cap:,.0f}$</b>.")
        elif cmd == "/capital":
            if len(parts) >= 2:
                try:
                    new_cap = float(parts[1].replace("$", "").replace(",", ""))
                    if new_cap >= 50:
                        state["capital_usd"] = new_cap
                        state_dirty = True
                        risk_usd = new_cap * (state.get("risk_pct", RISK_PER_TRADE_PCT) / 100.0)
                        send_telegram(f"💰 <b>تم تحديث رأس المال بنجاح:</b> {new_cap:,.0f}$\n🛡️ الحد الأقصى للمخاطرة بالصفقة ({state.get('risk_pct', RISK_PER_TRADE_PCT)}%): <b>{risk_usd:,.1f}$</b>")
                except ValueError:
                    send_telegram("⚠️ اكتب الرقم بشكل صحيح مثل: <code>/capital 6000</code>")
            else:
                send_telegram(f"💰 رأس المال الحالي: <b>{state.get('capital_usd', DEFAULT_CAPITAL_USD):,.0f}$</b>\nلتغييره أرسل: <code>/capital 6000</code>")
        elif cmd == "/status":
            t = state.get("tuning", DEFAULT_TUNING)
            active = state.get("active_trades", [])
            total_alloc = sum(float(tr.get("pos_usd", 0)) for tr in active)
            learn_txt = "\n".join([f"• {html.escape(r)}" for r in state.get("learning_log", [])[-3:]]) or "لم يبدأ التعديل بعد."
            news_status = "مفعّل 🟢 (5 مصادر موثوقة)" if state.get("news_enabled", True) else "متوقف 🔕"
            send_telegram(
                f"⚡ <b>حالة القناص الهجين — Sniper V22.11 Hardened</b>\n"
                f"• الحالة: {'⏸️ متوقف مؤقتاً' if state.get('paused') else '🟢 نشط يومياً (تتبع متدرج ذكي + إغلاق فوري آمن بالوقف المتحرك)'}\n"
                f"• الفحص الشرعي التلقائي (CoinGecko + AI): <b>مفعّل تلقائياً 100% 🛡️</b>\n"
                f"• رادار الأخبار: <b>{news_status}</b>\n"
                f"• رأس المال: <b>{state.get('capital_usd', DEFAULT_CAPITAL_USD):,.0f}$</b> | المخاطرة: <b>{state.get('risk_pct', RISK_PER_TRADE_PCT)}%</b>\n"
                f"• الصفقات المفتوحة: <b>{len(active)}</b> (سيولة محجوزة: <b>{total_alloc:,.0f}$</b>)\n"
                f"⚙️ <b>المعايير الحالية للمحركين:</b>\n"
                f"• 🧲 محرك القيعان والارتداد السريع: <b>RSI ≤ {t['max_rsi_dip']:.1f}</b> | بولينجر <b>≤ {t['max_bb_pos_dip']:.0f}%</b>\n"
                f"• 🚀 محرك الزخم (السوق الصاعد): <b>ADX ≥ {t['min_adx_mom']:.0f}</b> | <b>MFI ≥ {t['min_mfi_mom']:.0f}</b> | <b>RSI ≤ {t['max_rsi_mom']:.0f}</b>\n"
                f"• 🐋 شراء الحيتان (عادي / دفاعي): <b>{t['min_whale_buy_normal']:.1f}%</b> / <b>{t['min_whale_buy_defensive']:.1f}%</b>\n"
                f"📈 <b>سجل التعلّم الذاتي للبوت:</b>\n{learn_txt}"
            )
        elif cmd == "/help":
            send_telegram(
                "🤖 <b>أوامر التحكم في القناص الهجين V22.11:</b>\n\n"
                "• <code>/check BEAT</code> — فحص مشروع العملة وحكمها الشرعي فوراً\n"
                "• <code>/status</code> — حالة البوت ومعايير المحركين\n"
                "• <code>/trades</code> — عرض الصفقات المفتوحة وأرباحها الحية\n"
                "• <code>/news</code> — فحص آخر أخبار العملات (متابعة مستقلة بدون صفقات)\n"
                "• <code>/news off</code> | <code>/news on</code> — إيقاف/تفعيل رادار الأخبار التلقائي\n"
                "• <code>/stats</code> — إحصائيات النجاح الصافية الدائمة بعد خصم الرسوم\n"
                "• <code>/scan</code> — فحص وتشخيص فوري لحالة السوق وأقرب الفرص\n"
                "• <code>/close BTC</code> — إغلاق صفقة يدوياً\n"
                "• <code>/capital 6000</code> — تعديل رأس المال\n"
                "• <code>/pause</code> | <code>/resume</code> — إيقاف/استئناف العمل\n"
                "• <code>/reset</code> — تصفير الذاكرة والصفقات"
            )

    if state_dirty:
        save_state(state)


def _fetch_gate_klines_sorted(pair, interval, limit):
    try:
        r = SESSION.get(f"{GATE_API}/spot/candlesticks", params={"currency_pair": pair, "interval": interval, "limit": limit}, timeout=10)
        if r.ok:
            kl = r.json()
            if isinstance(kl, list) and kl:
                return sorted(kl, key=lambda x: int(float(x[0])))
    except Exception:
        pass
    return []


def get_market_regime():
    btc_24h, btc_1h, btc_15m, btc_price = 0.0, 0.0, 0.0, 0.0
    eth_24h, eth_1h = 0.0, 0.0
    fng_val, fng_label = 50, "Neutral"
    btc_4h_bullish = False
    btc_1h_bleeding = False
    eth_1h_bleeding = False
    stablecoin_depeg = False
    depeg_detail = ""

    btc_5m_ok = False
    eth_5m_ok = False
    btc_1h_ok = False
    eth_1h_ok = False
    btc_4h_ok = False
    depeg_checked_ok = False

    # 1. الأسعار وتغير 24س (Binance ثم بديل Gate.io لكل من BTC وETH)
    try:
        r = SESSION.get(f"{BINANCE_API}/api/v3/ticker/24hr", params={"symbols": '["BTCUSDT","ETHUSDT"]'}, timeout=10)
        if r.ok:
            data = r.json()
            if isinstance(data, list):
                for d in data:
                    if d.get("symbol") == "BTCUSDT":
                        btc_24h = float(d.get("priceChangePercent", 0))
                        btc_price = float(d.get("lastPrice", 0))
                    elif d.get("symbol") == "ETHUSDT":
                        eth_24h = float(d.get("priceChangePercent", 0))
    except Exception:
        pass

    if btc_price == 0:
        try:
            r = SESSION.get(f"{GATE_API}/spot/tickers", params={"currency_pair": "BTC_USDT"}, timeout=10)
            if r.ok:
                data = r.json()
                if isinstance(data, list) and data:
                    d = data[0]
                    btc_price = float(d.get("last", 0))
                    btc_24h = float(d.get("change_percentage", 0))
        except Exception:
            pass

    if eth_24h == 0.0:
        try:
            r = SESSION.get(f"{GATE_API}/spot/tickers", params={"currency_pair": "ETH_USDT"}, timeout=10)
            if r.ok:
                data = r.json()
                if isinstance(data, list) and data:
                    eth_24h = float(data[0].get("change_percentage", 0))
        except Exception:
            pass

    # 2. نافذة متحركة كاملة لآخر 15د و60د (Binance ثم بديل Gate.io)
    try:
        r = SESSION.get(f"{BINANCE_API}/api/v3/klines", params={"symbol": "BTCUSDT", "interval": "5m", "limit": 15}, timeout=8)
        if r.ok:
            kl = r.json()
            if isinstance(kl, list) and len(kl) >= 14:
                cur_c = float(kl[-1][4])
                open_15m = float(kl[-4][1])
                open_1h = float(kl[-13][1])
                if open_15m > 0:
                    btc_15m = ((cur_c - open_15m) / open_15m) * 100.0
                if open_1h > 0:
                    btc_1h = ((cur_c - open_1h) / open_1h) * 100.0
                btc_5m_ok = True
    except Exception:
        pass

    if not btc_5m_ok:
        kl = _fetch_gate_klines_sorted("BTC_USDT", "5m", 15)
        if len(kl) >= 14:
            cur_c = float(kl[-1][2])
            open_15m = float(kl[-4][5])
            open_1h = float(kl[-13][5])
            if open_15m > 0:
                btc_15m = ((cur_c - open_15m) / open_15m) * 100.0
            if open_1h > 0:
                btc_1h = ((cur_c - open_1h) / open_1h) * 100.0
            btc_5m_ok = True

    try:
        r = SESSION.get(f"{BINANCE_API}/api/v3/klines", params={"symbol": "ETHUSDT", "interval": "5m", "limit": 15}, timeout=8)
        if r.ok:
            kl = r.json()
            if isinstance(kl, list) and len(kl) >= 14:
                cur_c = float(kl[-1][4])
                open_1h = float(kl[-13][1])
                if open_1h > 0:
                    eth_1h = ((cur_c - open_1h) / open_1h) * 100.0
                eth_5m_ok = True
    except Exception:
        pass

    if not eth_5m_ok:
        kl = _fetch_gate_klines_sorted("ETH_USDT", "5m", 15)
        if len(kl) >= 14:
            cur_c = float(kl[-1][2])
            open_1h = float(kl[-13][5])
            if open_1h > 0:
                eth_1h = ((cur_c - open_1h) / open_1h) * 100.0
            eth_5m_ok = True

    # 3. نزيف الساعة 1H (Binance ثم بديل Gate.io)
    for sym, gpair in (("BTCUSDT", "BTC_USDT"), ("ETHUSDT", "ETH_USDT")):
        got = False
        try:
            r = SESSION.get(f"{BINANCE_API}/api/v3/klines", params={"symbol": sym, "interval": "1h", "limit": 60}, timeout=10)
            if r.ok:
                kl = r.json()
                if isinstance(kl, list) and len(kl) >= 25:
                    closes_1h = [float(k[4]) for k in kl][:-1]
                    ema20_1h = calc_ema_series(closes_1h, 20)[-1]
                    is_bleeding = closes_1h[-1] < (ema20_1h * 0.99)
                    if sym == "BTCUSDT":
                        btc_1h_bleeding = is_bleeding
                        btc_1h_ok = True
                    else:
                        eth_1h_bleeding = is_bleeding
                        eth_1h_ok = True
                    got = True
        except Exception:
            pass
        if not got:
            kl = _fetch_gate_klines_sorted(gpair, "1h", 60)
            if len(kl) >= 25:
                closes_1h = [float(k[2]) for k in kl][:-1]
                ema20_1h = calc_ema_series(closes_1h, 20)[-1]
                is_bleeding = closes_1h[-1] < (ema20_1h * 0.99)
                if sym == "BTCUSDT":
                    btc_1h_bleeding = is_bleeding
                    btc_1h_ok = True
                else:
                    eth_1h_bleeding = is_bleeding
                    eth_1h_ok = True

    # 4. فحص ارتباط العملات المستقرة عالية السيولة (Binance ثم بديل Gate.io)
    try:
        r = SESSION.get(f"{BINANCE_API}/api/v3/ticker/24hr", params={"symbols": '["USDCUSDT","FDUSDUSDT"]'}, timeout=10)
        if r.ok:
            data = r.json()
            if isinstance(data, list) and data:
                depeg_checked_ok = True
                for item in data:
                    s = item.get("symbol", "")
                    vol = float(item.get("quoteVolume", 0))
                    if vol <= 1_000_000:
                        continue
                    p = float(item.get("lastPrice", 1.0))
                    if 0 < p < 0.985:
                        stablecoin_depeg = True
                        depeg_detail = f"{s.replace('USDT', '')} = {p:.4f}$"
                        break
                    if s == "USDCUSDT" and p > 1.015:
                        stablecoin_depeg = True
                        depeg_detail = f"USDT ≈ {1.0 / p:.4f}$ (USDC/USDT = {p:.4f})"
                        break
    except Exception:
        pass

    if not depeg_checked_ok:
        for pair in ("USDC_USDT", "FDUSD_USDT"):
            try:
                r = SESSION.get(f"{GATE_API}/spot/tickers", params={"currency_pair": pair}, timeout=8)
                if r.ok:
                    data = r.json()
                    if isinstance(data, list) and data:
                        depeg_checked_ok = True
                        item = data[0]
                        vol = float(item.get("quote_volume", 0))
                        if vol <= 1_000_000:
                            continue
                        p = float(item.get("last", 1.0))
                        if 0 < p < 0.985:
                            stablecoin_depeg = True
                            depeg_detail = f"{pair.replace('_USDT', '')} = {p:.4f}$ (Gate.io)"
                            break
                        if pair == "USDC_USDT" and p > 1.015:
                            stablecoin_depeg = True
                            depeg_detail = f"USDT ≈ {1.0 / p:.4f}$ (USDC/USDT = {p:.4f}, Gate.io)"
                            break
            except Exception:
                pass

    # 5. اتجاه البيتكوين 4H (Binance ثم بديل Gate.io)
    try:
        r = SESSION.get(f"{BINANCE_API}/api/v3/klines", params={"symbol": "BTCUSDT", "interval": "4h", "limit": 150}, timeout=10)
        if r.ok:
            kl = r.json()
            if isinstance(kl, list) and len(kl) >= 55:
                closes_4h = [float(k[4]) for k in kl][:-1]
                ema50_btc = calc_ema_series(closes_4h, 50)[-1]
                btc_4h_bullish = closes_4h[-1] >= ema50_btc
                btc_4h_ok = True
    except Exception:
        pass

    if not btc_4h_ok:
        kl = _fetch_gate_klines_sorted("BTC_USDT", "4h", 150)
        if len(kl) >= 55:
            closes_4h = [float(k[2]) for k in kl][:-1]
            ema50_btc = calc_ema_series(closes_4h, 50)[-1]
            btc_4h_bullish = closes_4h[-1] >= ema50_btc
            btc_4h_ok = True

    try:
        r = SESSION.get(FNG_API, timeout=8)
        if r.ok:
            item = r.json()["data"][0]
            fng_val, fng_label = int(item.get("value", 50)), item.get("value_classification", "Neutral")
    except Exception:
        pass

    regime_data_degraded = (btc_price == 0) or (not btc_4h_ok) or (not btc_5m_ok)

    is_bull_trend = btc_4h_bullish and (btc_1h > -0.3)
    engine_mode = "MOMENTUM" if is_bull_trend else "DIP_HUNTER"

    extreme_panic = fng_val <= 10
    daily_crash_defensive = (btc_24h <= -3.5) or (eth_24h <= -4.5)
    daily_crash_halt = ((btc_24h <= -5.0) or (eth_24h <= -6.0)) and not (btc_1h > 0.5)

    defensive = (
        regime_data_degraded
        or btc_1h_bleeding
        or eth_1h_bleeding
        or (btc_1h <= -0.55)
        or (btc_15m <= -0.30)
        or extreme_panic
        or daily_crash_defensive
    )
    abnormal_market_crash = (
        stablecoin_depeg
        or (btc_15m <= -0.75)
        or (btc_1h <= -1.4)
        or (eth_1h <= -1.8)
        or daily_crash_halt
    )

    return {
        "btc_price": btc_price,
        "btc_24h": btc_24h,
        "btc_1h": btc_1h,
        "btc_15m": btc_15m,
        "eth_24h": eth_24h,
        "eth_1h": eth_1h,
        "btc_4h_bullish": btc_4h_bullish,
        "fng_val": fng_val,
        "fng_label": fng_label,
        "extreme_panic": extreme_panic,
        "daily_crash_defensive": daily_crash_defensive,
        "daily_crash_halt": daily_crash_halt,
        "engine_mode": engine_mode,
        "defensive": defensive,
        "flash_crash_pause": abnormal_market_crash,
        "regime_data_degraded": regime_data_degraded,
        "depeg_detail": depeg_detail,
        "btc_1h_ok": btc_1h_ok,
        "eth_1h_ok": eth_1h_ok,
        "btc_4h_ok": btc_4h_ok,
        "depeg_checked_ok": depeg_checked_ok,
    }


def is_tokenized_stock_base(base):
    if not base:
        return False
    b = base.upper().strip()
    if b in BSTOCK_TICKERS or b in US_EQUITY_ROOTS:
        return True
    if len(b) >= 3 and b.endswith("B") and b[:-1] in US_EQUITY_ROOTS:
        return True
    return False


def is_valid_base(base):
    if not base or base in STABLE_BASES or base in ETHICAL_BLOCKED_BASES:
        return False
    if is_tokenized_stock_base(base):
        return False
    if any(sub in base for sub in ETHICAL_BLOCKED_SUBSTRINGS):
        return False
    return not any(base.endswith(suf) and len(base) > len(suf) + 1 for suf in LEVERAGED_SUFFIXES)


def get_active_tradable_sets():
    binance_tradable = set()
    gate_tradable = set()

    try:
        r = SESSION.get(f"{BINANCE_API}/api/v3/exchangeInfo", timeout=15)
        if r.ok:
            for s in r.json().get("symbols", []):
                if s.get("quoteAsset") == "USDT" and s.get("status") == "TRADING" and s.get("isSpotTradingAllowed", True):
                    binance_tradable.add(s.get("baseAsset", ""))
    except Exception as e:
        log.warning(f"تعذر جلب حالة أزواج Binance ({type(e).__name__}: {e})")

    try:
        r = SESSION.get(f"{GATE_API}/spot/currency_pairs", timeout=15)
        if r.ok:
            for p in r.json():
                if p.get("quote") == "USDT" and p.get("trade_status") == "tradable":
                    gate_tradable.add(p.get("base", ""))
    except Exception as e:
        log.warning(f"تعذر جلب حالة أزواج Gate.io ({type(e).__name__}: {e})")

    return binance_tradable, gate_tradable


def fetch_all_tickers():
    binance_all, gate_all = {}, {}
    binance_tradable, gate_tradable = get_active_tradable_sets()

    try:
        r = SESSION.get(f"{BINANCE_API}/api/v3/ticker/24hr", timeout=15)
        if r.ok:
            for item in r.json():
                sym = item.get("symbol", "")
                if sym.endswith("USDT"):
                    base = sym[:-4]
                    if binance_tradable and base not in binance_tradable:
                        continue
                    vol, price = float(item.get("quoteVolume", 0)), float(item.get("lastPrice", 0))
                    if is_valid_base(base) and price > 0:
                        binance_all[base] = {
                            "symbol": sym,
                            "price": price,
                            "chg_24h": float(item.get("priceChangePercent", 0)),
                            "vol_usd": vol
                        }
    except Exception as e:
        log.warning(f"تعذر جلب Binance ({type(e).__name__}: {e})")

    try:
        r = SESSION.get(f"{GATE_API}/spot/tickers", timeout=15)
        if r.ok:
            for item in r.json():
                pair = item.get("currency_pair", "")
                if pair.endswith("_USDT"):
                    base = pair[:-5]
                    if gate_tradable and base not in gate_tradable:
                        continue
                    vol, price = float(item.get("quote_volume", 0)), float(item.get("last", 0))
                    if is_valid_base(base) and price > 0:
                        gate_all[base] = {
                            "pair": pair,
                            "price": price,
                            "chg_24h": float(item.get("change_percentage", 0)),
                            "vol_usd": vol
                        }
    except Exception as e:
        log.warning(f"تعذر جلب Gate.io ({type(e).__name__}: {e})")

    return binance_all, gate_all


def fetch_funding_rates_map():
    funding_map = {}
    try:
        r = SESSION.get(f"{BINANCE_FAPI}/fapi/v1/premiumIndex", timeout=10)
        if r.ok:
            for item in r.json():
                sym = item.get("symbol", "")
                if sym.endswith("USDT"):
                    base = sym[:-4]
                    rate_pct = round(float(item.get("lastFundingRate", 0)) * 100.0, 4)
                    funding_map[base] = rate_pct
                    if base.startswith("1000") and len(base) > 4:
                        funding_map[base[4:]] = rate_pct
    except Exception:
        pass
    return funding_map


def calc_ema_series(values, period):
    if len(values) < period:
        return []
    k = 2.0 / (period + 1.0)
    ema = [sum(values[:period]) / period]
    for price in values[period:]:
        ema.append(price * k + ema[-1] * (1.0 - k))
    return ema


def calc_wilder_rsi(closes, period=14):
    if len(closes) <= period:
        return 50.0
    deltas = [closes[i] - closes[i - 1] for i in range(1, len(closes))]
    gains = [max(d, 0.0) for d in deltas]
    losses = [max(-d, 0.0) for d in deltas]
    avg_gain = sum(gains[:period]) / period
    avg_loss = sum(losses[:period]) / period
    for i in range(period, len(gains)):
        avg_gain = (avg_gain * (period - 1) + gains[i]) / period
        avg_loss = (avg_loss * (period - 1) + losses[i]) / period
    return 100.0 if avg_loss == 0 else 100.0 - (100.0 / (1.0 + (avg_gain / avg_loss)))


def calc_adx(highs, lows, closes, period=14):
    if len(closes) < period * 2 + 2:
        return 20.0, 20.0, 20.0
    trs, plus_dms, minus_dms = [], [], []
    for i in range(1, len(closes)):
        up_move = highs[i] - highs[i - 1]
        down_move = lows[i - 1] - lows[i]
        plus_dms.append(up_move if (up_move > down_move and up_move > 0) else 0.0)
        minus_dms.append(down_move if (down_move > up_move and down_move > 0) else 0.0)
        trs.append(max(highs[i] - lows[i], abs(highs[i] - closes[i - 1]), abs(lows[i] - closes[i - 1])))

    tr_s = sum(trs[:period])
    pdm_s = sum(plus_dms[:period])
    mdm_s = sum(minus_dms[:period])
    dx_list = []
    plus_di, minus_di = 0.0, 0.0

    for i in range(period, len(trs)):
        tr_s = tr_s - (tr_s / period) + trs[i]
        pdm_s = pdm_s - (pdm_s / period) + plus_dms[i]
        mdm_s = mdm_s - (mdm_s / period) + minus_dms[i]
        if tr_s > 0:
            plus_di = 100.0 * (pdm_s / tr_s)
            minus_di = 100.0 * (mdm_s / tr_s)
            di_sum = plus_di + minus_di
            dx_list.append(100.0 * abs(plus_di - minus_di) / di_sum if di_sum > 0 else 0.0)

    if len(dx_list) < period:
        return 20.0, round(plus_di, 1), round(minus_di, 1)
    adx = sum(dx_list[:period]) / period
    for dx in dx_list[period:]:
        adx = ((adx * (period - 1)) + dx) / period
    return round(adx, 1), round(plus_di, 1), round(minus_di, 1)


def calc_mfi(highs, lows, closes, quote_vols, period=14):
    if len(closes) <= period:
        return 50.0
    pos_flow, neg_flow = 0.0, 0.0
    for i in range(-period, 0):
        tp_cur = (highs[i] + lows[i] + closes[i]) / 3.0
        tp_prev = (highs[i - 1] + lows[i - 1] + closes[i - 1]) / 3.0
        raw_mf = quote_vols[i]
        if tp_cur > tp_prev:
            pos_flow += raw_mf
        elif tp_cur < tp_prev:
            neg_flow += raw_mf
    if neg_flow == 0:
        return 100.0
    mfr = pos_flow / neg_flow
    return round(100.0 - (100.0 / (1.0 + mfr)), 1)


def calc_dip_indicators(opens, closes, highs, lows, vols, btc_chg_24h, coin_chg_24h, tuning, live_price=None):
    if len(closes) < 55:
        return None
    opens, closes, highs, lows, vols = opens[:-1], closes[:-1], highs[:-1], lows[:-1], vols[:-1]
    last_close, last_open, last_high, last_low = closes[-1], opens[-1], highs[-1], lows[-1]
    if last_close <= 0:
        return None

    # التحقق من عدم فوات القاع صعوداً وعدم السقوط الحاد (السكين الساقطة) هبوطاً
    if live_price is not None and live_price > 0:
        live_diff_pct = ((live_price - last_close) / last_close) * 100.0
        if live_diff_pct > 2.5 or live_diff_pct < -2.0:
            return None

    rsi = calc_wilder_rsi(closes, 14)
    prev_rsi = calc_wilder_rsi(closes[:-1], 14)
    if rsi > float(tuning.get("max_rsi_dip", 35.0)):
        return None

    bb_slice = closes[-20:]
    bb_mid = sum(bb_slice) / 20.0
    bb_std = (sum((x - bb_mid) ** 2 for x in bb_slice) / 20.0) ** 0.5
    bb_upper = bb_mid + (2.0 * bb_std)
    bb_lower = bb_mid - (2.0 * bb_std)
    bb_width = bb_upper - bb_lower
    bb_pos_pct = ((last_close - bb_lower) / bb_width) * 100.0 if bb_width > 0 else 50.0
    if bb_pos_pct > float(tuning.get("max_bb_pos_dip", 22.0)):
        return None

    candle_range = max(last_high - last_low, 1e-12)
    lower_wick = min(last_open, last_close) - last_low
    lower_wick_ratio = lower_wick / candle_range
    is_green_candle = last_close > last_open

    bullish_div = (last_low <= min(lows[-5:-1])) and (rsi > prev_rsi)
    if not (is_green_candle or lower_wick_ratio >= 0.40 or rsi >= prev_rsi or bullish_div):
        return None

    avg_vol_20 = sum(vols[-21:-1]) / 20.0 if len(vols) >= 21 else (sum(vols) / len(vols))
    vol_spike_ratio = round(vols[-1] / avg_vol_20, 2) if avg_vol_20 > 0 else 1.0
    if vol_spike_ratio < 0.75:
        return None

    mfi = calc_mfi(highs, lows, closes, vols, 14)
    swing_low_6h = min(lows[-6:])
    trs = [max(highs[i] - lows[i], abs(highs[i] - closes[i - 1]), abs(lows[i] - closes[i - 1])) for i in range(-14, 0)]
    atr_val = sum(trs) / 14.0
    suggested_sl = format_price_smart(min(swing_low_6h * 0.99, last_close - (1.6 * atr_val)))

    ema20 = calc_ema_series(closes, 20)[-1]
    ema50 = calc_ema_series(closes, 50)[-1]
    if live_price is not None and live_price >= ema20:
        return None
    ref_price = live_price if (live_price is not None and live_price > 0) else last_close
    dist_to_ema20_pct = round(((ema20 - ref_price) / ref_price) * 100.0, 2)
    if dist_to_ema20_pct < 2.0:
        return None

    rs_vs_btc = round(coin_chg_24h - btc_chg_24h, 2)
    score = 0
    score += 28 if rsi <= 25.0 else (22 if rsi <= 30.0 else 16)
    score += 22 if bb_pos_pct <= 0.0 else (17 if bb_pos_pct <= 12.0 else 12)
    score += 20 if bullish_div else (18 if (is_green_candle and lower_wick_ratio >= 0.30) else 12)
    score += 15 if vol_spike_ratio >= 1.4 else (10 if vol_spike_ratio >= 0.9 else 6)
    score += 15 if dist_to_ema20_pct >= 3.8 else 10
    if rs_vs_btc >= 2.0:
        score += 5

    bounce_signal = (
        "انحراف إيجابي مبكر (RSI Divergence)" if bullish_div
        else ("شمعة ارتداد + ذيل رفض" if (is_green_candle and lower_wick_ratio >= 0.30) else "تشبع بيعي وامتصاص هبوط")
    )

    return {
        "engine_used": "DIP_HUNTER",
        "rsi": round(rsi, 1),
        "mfi": mfi,
        "adx": 24.0,
        "atr_val": atr_val,
        "suggested_sl": suggested_sl,
        "vol_spike_ratio": vol_spike_ratio,
        "ema20": format_price_smart(ema20),
        "ema50": format_price_smart(ema50),
        "bb_lower": format_price_smart(bb_lower),
        "bb_mid": format_price_smart(bb_mid),
        "bb_upper": format_price_smart(bb_upper),
        "bb_pos_pct": round(bb_pos_pct, 1),
        "setup_summary": f"قاع تشبّع بيعي ({bounce_signal}) | بُعد عن EMA20: +{dist_to_ema20_pct}%",
        "score": max(0, min(100, score)),
    }


def calc_momentum_indicators(closes, highs, lows, vols, btc_chg_24h, coin_chg_24h, tuning, live_price=None):
    if len(closes) < 55:
        return None
    closes, highs, lows, vols = closes[:-1], highs[:-1], lows[:-1], vols[:-1]
    last_close = closes[-1]
    if last_close <= 0:
        return None

    # التحقق من عدم تباعد السعر الحي صعوداً أو هبوطاً (السكين الساقطة) عن آخر إغلاق
    if live_price is not None and live_price > 0:
        live_diff_pct = ((live_price - last_close) / last_close) * 100.0
        if live_diff_pct > 2.5 or live_diff_pct < -2.0:
            return None

    recent_peak_12h = max(highs[-12:])
    pullback_pct = ((recent_peak_12h - last_close) / recent_peak_12h) * 100.0
    if pullback_pct < 1.0 or pullback_pct > 8.5:
        return None

    avg_vol_20 = sum(vols[-21:-1]) / 20.0 if len(vols) >= 21 else (sum(vols) / len(vols))
    vol_spike_ratio = round(vols[-1] / avg_vol_20, 2) if avg_vol_20 > 0 else 1.0
    if vol_spike_ratio < 0.85:
        return None

    rsi = calc_wilder_rsi(closes, 14)
    if rsi > float(tuning.get("max_rsi_mom", 63.0)):
        return None

    adx, plus_di, minus_di = calc_adx(highs, lows, closes, 14)
    mfi = calc_mfi(highs, lows, closes, vols, 14)
    if adx < float(tuning.get("min_adx_mom", 19.0)) or plus_di <= minus_di or mfi < float(tuning.get("min_mfi_mom", 48.0)):
        return None

    trs = [max(highs[i] - lows[i], abs(highs[i] - closes[i - 1]), abs(lows[i] - closes[i - 1])) for i in range(-14, 0)]
    atr_val = sum(trs) / 14.0
    suggested_sl = format_price_smart(last_close - (1.8 * atr_val))

    ema20 = calc_ema_series(closes, 20)[-1]
    ema50 = calc_ema_series(closes, 50)[-1]
    dist_ema20_pct = ((last_close - ema20) / ema20) * 100.0
    if dist_ema20_pct > 2.2 or last_close < ema50:
        return None
    if live_price is not None and live_price > 0 and live_price < ema50:
        return None

    ema12_s = calc_ema_series(closes, 12)
    ema26_s = calc_ema_series(closes, 26)
    min_len = min(len(ema12_s), len(ema26_s))
    macd_s = [ema12_s[-min_len + i] - ema26_s[-min_len + i] for i in range(min_len)]
    sig_s = calc_ema_series(macd_s, 9)
    if macd_s[-1] <= sig_s[-1]:
        return None

    bb_slice = closes[-20:]
    bb_mid = sum(bb_slice) / 20.0
    bb_std = (sum((x - bb_mid) ** 2 for x in bb_slice) / 20.0) ** 0.5
    bb_upper = bb_mid + (2.0 * bb_std)
    bb_lower = bb_mid - (2.0 * bb_std)
    bb_width = bb_upper - bb_lower
    bb_pos_pct = ((last_close - bb_lower) / bb_width) * 100.0 if bb_width > 0 else 50.0
    if bb_pos_pct > 65.0:
        return None

    bb_bandwidth_pct = (bb_width / bb_mid) * 100.0 if bb_mid > 0 else 10.0
    is_squeeze = bb_bandwidth_pct <= 4.5

    rs_vs_btc = round(coin_chg_24h - btc_chg_24h, 2)
    score = 0
    score += 24 if (last_close > ema20 > ema50) else 15
    score += 18
    score += 18 if (44.0 <= rsi <= 58.0) else 10
    score += 14 if adx >= 26.0 else 9
    score += 10 if mfi >= 52.0 else 6
    score += 10 if (20.0 <= bb_pos_pct <= 58.0) else 5
    score += 6 if (rs_vs_btc >= 2.0 or is_squeeze) else 3

    squeeze_tag = " + ضغط بولينجر جاهز للانفجار" if is_squeeze else ""
    return {
        "engine_used": "MOMENTUM",
        "rsi": round(rsi, 1),
        "mfi": mfi,
        "adx": adx,
        "atr_val": atr_val,
        "suggested_sl": suggested_sl,
        "vol_spike_ratio": vol_spike_ratio,
        "ema20": format_price_smart(ema20),
        "ema50": format_price_smart(ema50),
        "bb_lower": format_price_smart(bb_lower),
        "bb_mid": format_price_smart(bb_mid),
        "bb_upper": format_price_smart(bb_upper),
        "bb_pos_pct": round(bb_pos_pct, 1),
        "setup_summary": f"ارتداد منظم فوق EMA50 (تراجع -{pullback_pct:.1f}%){squeeze_tag} | ADX: {adx}",
        "score": max(0, min(100, score)),
    }


def analyze_stage1_dual(base, b_info, g_info, btc_chg_24h, engine_mode, tuning):
    vols, names = [], []
    if b_info and b_info["vol_usd"] >= MIN_VOLUME_USD:
        vols.append(("Binance", b_info["vol_usd"], b_info))
        names.append("Binance")
    if g_info and g_info["vol_usd"] >= MIN_VOLUME_USD:
        vols.append(("Gate.io", g_info["vol_usd"], g_info))
        names.append("Gate.io")
    if not vols:
        return None

    vols.sort(key=lambda x: x[1], reverse=True)
    total_vol_m = round(sum(v[1] for v in vols) / 1_000_000, 2)
    platforms_str = " + ".join(names)

    for exch_name, _, info in vols:
        try:
            if exch_name == "Binance":
                r = SESSION.get(f"{BINANCE_API}/api/v3/klines", params={"symbol": info["symbol"], "interval": "1h", "limit": 150}, timeout=8)
                if not r.ok:
                    continue
                klines = r.json()
                if not isinstance(klines, list) or len(klines) < 55:
                    continue
                opens, closes, highs, lows, qvols = (
                    [float(k[1]) for k in klines], [float(k[4]) for k in klines],
                    [float(k[2]) for k in klines], [float(k[3]) for k in klines], [float(k[7]) for k in klines]
                )
            else:
                r = SESSION.get(f"{GATE_API}/spot/candlesticks", params={"currency_pair": info["pair"], "interval": "1h", "limit": 150}, timeout=8)
                if not r.ok:
                    continue
                klines = r.json()
                if not isinstance(klines, list) or len(klines) < 55:
                    continue
                klines = sorted(klines, key=lambda x: int(float(x[0])))
                opens, closes, highs, lows, qvols = (
                    [float(k[5]) for k in klines], [float(k[2]) for k in klines],
                    [float(k[3]) for k in klines], [float(k[4]) for k in klines], [float(k[1]) for k in klines]
                )

            if engine_mode == "DIP_HUNTER":
                ind = calc_dip_indicators(opens, closes, highs, lows, qvols, btc_chg_24h, info["chg_24h"], tuning, live_price=info["price"])
            else:
                ind = calc_momentum_indicators(closes, highs, lows, qvols, btc_chg_24h, info["chg_24h"], tuning, live_price=info["price"])

            if ind:
                res = {
                    "base": base,
                    "primary_exchange": exch_name,
                    "platforms": platforms_str,
                    "price": info["price"],
                    "chg_24h": info["chg_24h"],
                    "total_vol_m": total_vol_m,
                    "_raw_info": info,
                }
                res.update(ind)
                return res
        except Exception as e:
            log.debug(f"تخطي تحليل المرحلة الأولى لـ {base} ({exch_name}): {type(e).__name__}")
            continue
    return None


def check_15m_fast_pulse(base, exchange):
    """الاعتماد على آخر شمعة مكتملة kl[-2] لتجنب قراءة حجم صفري أول كل ربع ساعة."""
    try:
        if exchange == "Binance":
            r = SESSION.get(f"{BINANCE_API}/api/v3/klines", params={"symbol": f"{base}USDT", "interval": "15m", "limit": 10}, timeout=6)
            if r.ok:
                kl = r.json()
                if isinstance(kl, list) and len(kl) >= 8:
                    cur_c, prev_c, prev_h = float(kl[-1][4]), float(kl[-2][4]), float(kl[-2][2])
                    vols = [float(k[7]) for k in kl[-7:-2]]
                    avg_v = sum(vols) / len(vols) if vols else 1.0
                    vol_boost = float(kl[-2][7]) >= (avg_v * 1.15)
                    pulse_up = (cur_c >= prev_c) or (cur_c > prev_h)
                    return pulse_up, vol_boost
        elif exchange == "Gate.io":
            r = SESSION.get(f"{GATE_API}/spot/candlesticks", params={"currency_pair": f"{base}_USDT", "interval": "15m", "limit": 10}, timeout=6)
            if r.ok:
                kl = r.json()
                if isinstance(kl, list) and len(kl) >= 8:
                    kl = sorted(kl, key=lambda x: int(float(x[0])))
                    cur_c, prev_c, prev_h = float(kl[-1][2]), float(kl[-2][2]), float(kl[-2][3])
                    vols = [float(k[1]) for k in kl[-7:-2]]
                    avg_v = sum(vols) / len(vols) if vols else 1.0
                    vol_boost = float(kl[-2][1]) >= (avg_v * 1.15)
                    pulse_up = (cur_c >= prev_c) or (cur_c > prev_h)
                    return pulse_up, vol_boost
    except Exception:
        pass
    return True, False


def check_4h_dual(base, exchange, engine_mode):
    try:
        closes = []
        if exchange == "Binance":
            r = SESSION.get(f"{BINANCE_API}/api/v3/klines", params={"symbol": f"{base}USDT", "interval": "4h", "limit": 150}, timeout=8)
            if r.ok:
                kl = r.json()
                if isinstance(kl, list):
                    closes = [float(k[4]) for k in kl][:-1]
        elif exchange == "Gate.io":
            r = SESSION.get(f"{GATE_API}/spot/candlesticks", params={"currency_pair": f"{base}_USDT", "interval": "4h", "limit": 150}, timeout=8)
            if r.ok:
                kl = r.json()
                if isinstance(kl, list):
                    kl = sorted(kl, key=lambda x: int(float(x[0])))
                    closes = [float(k[2]) for k in kl][:-1]

        if len(closes) >= 50:
            rsi_4h = calc_wilder_rsi(closes, 14)
            ema50_4h = calc_ema_series(closes, 50)[-1]
            if engine_mode == "DIP_HUNTER":
                ok = rsi_4h <= 46.0
                status = f"تشبع بيعي/دعم 4H (RSI: {rsi_4h:.1f})"
            else:
                ok = (closes[-1] >= ema50_4h) and (rsi_4h <= 66.0)
                status = f"ترند صاعد 4H فوق EMA50 (RSI: {rsi_4h:.1f})"
            return {"context_4h": status, "rsi_4h": round(rsi_4h, 1), "ok_4h": ok}
    except Exception:
        pass
    # فشل مغلق (Fail-Closed) في جميع المحركات التزاماً بمبدأ فرامل الأمان
    return {"context_4h": "غير متاح (تفعيل فرامل الأمان)", "rsi_4h": None, "ok_4h": False}


def analyze_trade_flow_smart(trades_chrono, min_single_floor, max_single_cap, cluster_min_usd):
    if not trades_chrono:
        return 50.0, 0, 0, 0, 0.0, 0.0

    total_vol = sum(t["usd"] for t in trades_chrono)
    avg_usd = (total_vol / len(trades_chrono)) if trades_chrono else 0.0
    dynamic_whale_thresh = max(min_single_floor, min(max_single_cap, avg_usd * 3.8))

    buy_vol, sell_vol = 0.0, 0.0
    whale_buys, whale_sells = 0, 0
    largest_buy_usd = 0.0
    minute_buckets = {}

    for idx, t in enumerate(trades_chrono):
        usd = t["usd"]
        is_buy = t["is_buy"]
        ts_ms = t["ts_ms"]
        bucket_key = (ts_ms // 60000) if ts_ms > 0 else (idx // 15)
        b_stat = minute_buckets.setdefault(bucket_key, {"b_cnt": 0, "b_usd": 0.0, "s_usd": 0.0})

        if is_buy:
            buy_vol += usd
            b_stat["b_cnt"] += 1
            b_stat["b_usd"] += usd
            if usd >= dynamic_whale_thresh:
                whale_buys += 1
            if usd > largest_buy_usd:
                largest_buy_usd = usd
        else:
            sell_vol += usd
            b_stat["s_usd"] += usd
            if usd >= dynamic_whale_thresh:
                whale_sells += 1

    twap_clusters = 0
    for b_stat in minute_buckets.values():
        if (
            b_stat["b_cnt"] >= 2
            and b_stat["b_usd"] >= cluster_min_usd
            and b_stat["b_usd"] >= b_stat["s_usd"] * 1.15
        ):
            twap_clusters += 1

    taker_buy_pct 
