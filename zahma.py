#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""أداة اختبار الزوار - زوار محاكاة بيدخلوا الموقع ويتصرفوا زي الناس.

تشغيل:  python3 visitors.py
بعدين من Cloud Shell: Web Preview -> Change port -> 8080

اختبار سريع من غير صفحة:
  python3 visitors.py --cli --url https://example.com --visitors 20 --duration 30
"""

import argparse, gzip, http.cookiejar, json, os, random, sys, threading, time, uuid
import urllib.error, urllib.request
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from html.parser import HTMLParser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qs, urldefrag, urljoin, urlsplit

VERSION = "1.0"

UAS = [
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36",
    "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/130.0.0.0 Safari/537.36",
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64; rv:133.0) Gecko/20100101 Firefox/133.0",
    "Mozilla/5.0 (iPhone; CPU iPhone OS 17_5 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/17.5 Mobile/15E148 Safari/604.1",
    "Mozilla/5.0 (Linux; Android 14; SM-S918B) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Mobile Safari/537.36",
    "Mozilla/5.0 (iPad; CPU OS 17_5 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/17.5 Mobile/15E148 Safari/604.1",
]

ASSET_EXT = (".css", ".js", ".mjs", ".png", ".jpg", ".jpeg", ".webp", ".svg", ".gif",
             ".ico", ".woff", ".woff2", ".ttf", ".avif", ".mp4", ".webm", ".pdf", ".json")
MAX_ASSETS = 60          # أقصى عدد ملفات بتتحمّل مع الصفحة الواحدة
MAX_CSS_REFS = 15        # أقصى خطوط/صور بتتحمّل من داخل ملف CSS
PAGES_RANGE = (2, 5)     # كل زائر بيفتح كام صفحة
READ_RANGE = (2.0, 7.0)  # ثواني القراءة بين صفحة وصفحة
REQ_TIMEOUT = 30


def hget(opener, url):
    headers = {
        "User-Agent": random.choice(UAS),
        "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,image/avif,image/webp,*/*;q=0.8",
        "Accept-Language": "ar,en-US;q=0.8,en;q=0.7",
        "Accept-Encoding": "gzip",
        "Cache-Control": "no-cache",
        "Pragma": "no-cache",
    }
    req = urllib.request.Request(url, headers=headers, method="GET")
    t0 = time.perf_counter()
    try:
        with opener.open(req, timeout=REQ_TIMEOUT) as r:
            data = r.read()
            if (r.headers.get("Content-Encoding") or "").lower() == "gzip":
                try:
                    data = gzip.decompress(data)
                except Exception:
                    pass
            return r.status, (time.perf_counter() - t0) * 1000.0, len(data), (r.headers.get("Content-Type") or ""), data, None
    except urllib.error.HTTPError as e:
        try:
            e.read()
        except Exception:
            pass
        ctype = (e.headers.get("Content-Type") or "") if e.headers else ""
        return e.code, (time.perf_counter() - t0) * 1000.0, 0, ctype, b"", None
    except Exception as e:
        return 0, (time.perf_counter() - t0) * 1000.0, 0, "", b"", type(e).__name__ + ": " + str(e)[:140]


class PageParser(HTMLParser):
    def __init__(self):
        HTMLParser.__init__(self, convert_charrefs=True)
        self.links, self.assets = [], []

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if tag == "a":
            if a.get("href"):
                self.links.append(a["href"])
        elif tag == "link":
            if a.get("href"):
                self.assets.append(a["href"])
        elif tag == "script":
            if a.get("src"):
                self.assets.append(a["src"])
        elif tag == "img":
            for k in ("src", "data-src", "data-original"):
                if a.get(k):
                    self.assets.append(a[k])
                    break
            if a.get("srcset"):
                first = a["srcset"].split(",")[0].strip().split(" ")[0]
                if first:
                    self.assets.append(first)
        elif tag == "source":
            if a.get("src"):
                self.assets.append(a["src"])
            if a.get("srcset"):
                first = a["srcset"].split(",")[0].strip().split(" ")[0]
                if first:
                    self.assets.append(first)
        elif tag == "video":
            if a.get("poster"):
                self.assets.append(a["poster"])


def same_site(base, url):
    try:
        a, b = urlsplit(base), urlsplit(url)
    except Exception:
        return False
    return a.netloc.lower() == b.netloc.lower() and b.scheme in ("http", "https")


def is_page_link(url):
    p = urlsplit(url).path.lower()
    return not p.endswith(ASSET_EXT)


class Stats(object):
    def __init__(self):
        self.lock = threading.Lock()
        self.requests = 0
        self.ok = 0
        self.errors = 0
        self.nbytes = 0
        self.pages = 0
        self.times = []
        self.sum_ms = 0.0
        self.slowest = 0.0
        self.slowest_url = ""
        self.codes = Counter()
        self.page_hits = Counter()
        self.err_samples = []
        self.err_kinds = Counter()
        self.per_sec = Counter()
        self.started = 0.0
        self.visitors_started = 0
        self.visitors_done = 0
        self.visitors_active = 0
        self.active_samples = []

    def add(self, url, status, ms, size, err, is_page=False):
        with self.lock:
            self.requests += 1
            self.sum_ms += ms
            self.times.append(ms)
            self.per_sec[int(time.time())] += 1
            self.nbytes += size
            if is_page:
                self.pages += 1
                try:
                    self.page_hits[urlsplit(url).path or "/"] += 1
                except Exception:
                    pass
            if err or status == 0 or status >= 400:
                self.errors += 1
                key = err.split(":")[0] if err else "HTTP " + str(status)
                self.err_kinds[key] += 1
                if len(self.err_samples) < 12:
                    self.err_samples.append({"url": url[:160], "error": (err or ("HTTP " + str(status)))[:160]})
            else:
                self.ok += 1
            if status:
                self.codes[status] += 1
            if ms > self.slowest:
                self.slowest = ms
                self.slowest_url = url[:160]


class Run(object):
    def __init__(self, url, visitors, duration, concurrency, trigger="manual"):
        self.id = uuid.uuid4().hex[:8]
        self.trigger = trigger
        self.fin_evt = threading.Event()
        self.url = url
        self.visitors = max(1, int(visitors))
        self.duration = max(5, int(duration))
        self.concurrency = max(1, min(int(concurrency or 0) or min(self.visitors, 150), 500))
        self.state = "running"
        self.stop_reason = ""
        self.started = time.time()
        self.finished = 0.0
        self.stats = Stats()
        self.stats.started = self.started
        self.stop_evt = threading.Event()
        self.sem = threading.Semaphore(self.concurrency)
        self.asset_pool = ThreadPoolExecutor(max_workers=max(8, min(64, self.concurrency * 2)))
        self.lock = threading.Lock()
        self.known_pages = [self.url]
        self.threads = []

    # ---------- محاكاة الزائر ----------
    def visit(self):
        st = self.stats
        with self.lock:
            st.visitors_started += 1
            st.visitors_active += 1
        try:
            opener = urllib.request.build_opener(urllib.request.HTTPCookieProcessor(http.cookiejar.CookieJar()))
            time.sleep(random.uniform(0, 1.2))
            with self.lock:
                first = self.url if (random.random() < 0.75 or len(self.known_pages) < 2) else random.choice(self.known_pages)
            url = first
            seen = set()
            npages = random.randint(*PAGES_RANGE)
            for i in range(npages):
                if self.stop_evt.is_set():
                    break
                status, ms, size, ctype, body, err = hget(opener, url)
                st.add(url, status, ms, size, err, is_page=True)
                seen.add(url)
                nxt = None
                if body and "html" in (ctype or "") and len(body) < 3_000_000:
                    p = PageParser()
                    try:
                        p.feed(body.decode("utf-8", "ignore"))
                    except Exception:
                        pass
                    assets, links = [], []
                    for a in p.assets:
                        u = urldefrag(urljoin(url, a.strip()))[0]
                        if same_site(self.url, u):
                            assets.append(u)
                    for l in p.links:
                        u = urldefrag(urljoin(url, l.strip()))[0]
                        if same_site(self.url, u) and is_page_link(u):
                            links.append(u)
                    assets = list(dict.fromkeys(assets))[:MAX_ASSETS]
                    futs = [self.asset_pool.submit(self.load_asset, opener, u) for u in assets]
                    for f in futs:
                        try:
                            f.result(timeout=90)
                        except Exception:
                            pass
                    fresh = [l for l in dict.fromkeys(links) if l not in seen]
                    if fresh:
                        nxt = random.choice(fresh)
                        with self.lock:
                            if nxt not in self.known_pages and len(self.known_pages) < 60:
                                self.known_pages.append(nxt)
                if i < npages - 1 and nxt and random.random() > 0.2:
                    time.sleep(random.uniform(*READ_RANGE))
                    url = nxt
                else:
                    break
        finally:
            with self.lock:
                st.visitors_active -= 1
                st.visitors_done += 1
            self.sem.release()

    def load_asset(self, opener, url):
        status, ms, size, ctype, body, err = hget(opener, url)
        self.stats.add(url, status, ms, size, err)
        if body and "css" in (ctype or "") and len(body) < 800_000:
            try:
                txt = body.decode("utf-8", "ignore")
            except Exception:
                return
            import re
            refs = re.findall(r"url\(\s*['\"]?([^'\")]+)['\"]?\s*\)", txt)[:MAX_CSS_REFS]
            for r in refs:
                if r.startswith("data:"):
                    continue
                u = urldefrag(urljoin(url, r))[0]
                if same_site(self.url, u):
                    s2, m2, z2, c2, b2, e2 = hget(opener, u)
                    self.stats.add(u, s2, m2, z2, e2)

    # ---------- التشغيل ----------
    def go(self):
        def sampler():
            while not self.fin_evt.is_set():
                with self.stats.lock:
                    self.stats.active_samples.append(self.stats.visitors_active)
                time.sleep(1.0)
        threading.Thread(target=sampler, daemon=True).start()
        interval = self.duration / float(self.visitors)
        t0 = time.time()
        for i in range(self.visitors):
            if self.stop_evt.is_set():
                break
            if i > 0 and (time.time() - t0) > self.duration:
                self.stop_reason = self.stop_reason or "خلصت المدة قبل ما كل الزوار يدخلوا"
                break
            self.sem.acquire()
            if self.stop_evt.is_set():
                self.sem.release()
                break
            t = threading.Thread(target=self.visit, daemon=True)
            t.start()
            self.threads.append(t)
            if self.stats.errors > 40 and self.stats.errors > 0.25 * self.stats.requests:
                self.stop_reason = "الموقع بيرفض الطلبات كتير - وقفنا تلقائي"
                self.stop_evt.set()
                break
            time.sleep(interval)
        for t in list(self.threads):
            t.join(timeout=120)
        self.finished = time.time()
        self.fin_evt.set()
        self.state = "stopped" if self.stop_reason else "done"
        try:
            self.asset_pool.shutdown(wait=False)
        except Exception:
            pass
        self.save_history()

    def save_history(self):
        s = self.snap()
        rec = {"id": s["id"], "ts": int(self.finished or time.time()), "url": s["url"],
               "visitors": s["visitors"], "visitors_done": s["visitors_done"],
               "visitors_peak": s["visitors_peak"], "duration": s["duration"],
               "requests": s["requests"], "pages": s["pages"], "errors": s["errors"],
               "slowest_ms": s["slowest_ms"], "avg_ms": s["avg_ms"], "p95": s["p95"],
               "rps": s["rps"], "elapsed": s["elapsed"], "trigger": s["trigger"],
               "state": s["state"], "snap": s}
        h = load_json(HIST, [])
        if not isinstance(h, list):
            h = []
        h.append(rec)
        save_json(HIST, h[-200:])

    def stop(self, why="وقف من الإعدادات"):
        self.stop_reason = why
        self.stop_evt.set()

    # ---------- النتيجة ----------
    def snap(self):
        st = self.stats
        el = (self.finished or time.time()) - self.started
        avg = (st.sum_ms / st.requests) if st.requests else 0.0
        with st.lock:
            times = sorted(st.times)
        def pct(p):
            if not times:
                return 0.0
            return times[min(len(times) - 1, int(round((p / 100.0) * (len(times) - 1))))]
        now = int(time.time())
        series = [st.per_sec.get(now - k, 0) for k in range(59, -1, -1)]
        return {
            "id": self.id, "state": self.state, "url": self.url,
            "visitors": self.visitors, "duration": self.duration, "concurrency": self.concurrency,
            "elapsed": round(el, 1), "stop_reason": self.stop_reason,
            "visitors_started": st.visitors_started, "visitors_done": st.visitors_done,
            "visitors_active": st.visitors_active,
            "visitors_peak": max(st.active_samples) if st.active_samples else 0,
            "avg_concurrent": round(sum(st.active_samples) / float(len(st.active_samples)), 1) if st.active_samples else 0,
            "trigger": self.trigger, "arrival_rate": round(self.visitors / float(self.duration), 2),
            "ts": int(self.finished or time.time()),
            "requests": st.requests, "ok": st.ok, "errors": st.errors,
            "pages": st.pages, "bytes": st.nbytes,
            "avg_ms": round(avg, 1), "slowest_ms": round(st.slowest, 1), "slowest_url": st.slowest_url,
            "p50": round(pct(50), 1), "p95": round(pct(95), 1),
            "rps": round(st.requests / el, 1) if el > 0 else 0,
            "codes": dict(st.codes.most_common(8)),
            "top_pages": [[k, v] for k, v in st.page_hits.most_common(8)],
            "err_samples": st.err_samples,
            "err_kinds": dict(st.err_kinds.most_common(6)),
            "series": series,
        }


CURRENT = {"run": None}
RUNS = {}

BASE = os.path.dirname(os.path.abspath(__file__))
HIST = os.path.join(BASE, "history.json")
SCHED = os.path.join(BASE, "schedule.json")
SCHED_DEFAULT = {"enabled": False, "days": 1, "time": "21:00", "url": "",
                 "visitors": 100, "duration": 60, "concurrency": 100,
                 "tz_offset_min": 120, "next_run": 0, "last_run": 0,
                 "plan_enabled": False, "plan": [], "plan_last": ""}


# ---------- التخزين: Cloudflare KV عن طريق hub، وملف محلي كاحتياطي ----------
HUB = (os.environ.get("ZAHMA_HUB") or "").rstrip("/")
HUB_KEY = (os.environ.get("ZAHMA_HUB_KEY") or "").strip()
ACCESS_KEY = (os.environ.get("ZAHMA_ACCESS_KEY") or "").strip()
SLOTS = {"history.json": "hist", "schedule.json": "sched"}
_HUB_CACHE = {"t": 0.0, "data": None}
_HUB_LOCK = threading.Lock()


def _slot(p):
    return SLOTS.get(os.path.basename(p), os.path.basename(p))


def _hub_get(force=False):
    if not HUB:
        return None
    now = time.time()
    with _HUB_LOCK:
        if not force and _HUB_CACHE["data"] is not None and (now - _HUB_CACHE["t"]) < 5:
            return _HUB_CACHE["data"]
    req = urllib.request.Request(HUB + "/state", headers={"x-zahma-key": HUB_KEY, "User-Agent": "Zahma/1.0", "Accept": "application/json"})
    with urllib.request.urlopen(req, timeout=8) as r:
        data = json.loads(r.read().decode("utf-8") or "{}")
    if not isinstance(data, dict):
        data = {}
    with _HUB_LOCK:
        _HUB_CACHE["data"] = data
        _HUB_CACHE["t"] = now
    return data


_LAST_ERR = {"put": "", "get": ""}


def _hub_put(payload):
    if not HUB:
        return False
    body = json.dumps(payload, ensure_ascii=False).encode("utf-8")
    req = urllib.request.Request(HUB + "/state", data=body, method="POST",
                                 headers={"x-zahma-key": HUB_KEY,
                                          "User-Agent": "Zahma/1.0",
                                          "Accept": "application/json",
                                          "Content-Type": "application/json"})
    try:
        with urllib.request.urlopen(req, timeout=8) as r:
            ok = r.status == 200
    except Exception as e:
        _LAST_ERR["put"] = type(e).__name__ + ": " + str(e)[:200]
        raise
    if ok:
        with _HUB_LOCK:
            if isinstance(_HUB_CACHE["data"], dict):
                _HUB_CACHE["data"].update(payload)
                _HUB_CACHE["t"] = time.time()
    return ok


def upcoming_wakes(cfg, now=None, count=6):
    """أقرب المواعيد اللي المنبّه لازم يصحّي الخدمة عندها."""
    now = now or time.time()
    out = []
    try:
        if cfg.get("enabled") and cfg.get("url"):
            nr = float(cfg.get("next_run") or 0)
            out.append(int(nr if nr > now else sched_next(cfg, now)))
        if cfg.get("plan_enabled") and cfg.get("url") and isinstance(cfg.get("plan"), list):
            hours = sorted({int(e.get("h", -1)) for e in cfg["plan"]
                            if int(e.get("v", 0) or 0) > 0 and 0 <= int(e.get("h", -1)) <= 23})
            off = int(cfg.get("tz_offset_min", 120)) * 60
            lt = time.gmtime(now + off)
            day_start = (now + off) - (lt.tm_hour * 3600 + lt.tm_min * 60 + lt.tm_sec)
            for d in range(0, 3):
                for h in hours:
                    t = day_start + d * 86400 + h * 3600 - off
                    if t > now + 30:
                        out.append(int(t))
    except Exception:
        pass
    return sorted(set(out))[:count]


_MEM = {}
_MEM_LOCK = threading.Lock()


def load_json(p, default):
    slot = _slot(p)
    with _MEM_LOCK:
        if slot in _MEM:
            return _MEM[slot]
    if HUB:
        try:
            data = _hub_get(force=True)
            if isinstance(data, dict) and isinstance(data.get(slot), (dict, list)):
                with _MEM_LOCK:
                    _MEM[slot] = data[slot]
                return data[slot]
        except Exception:
            pass
    try:
        with open(p, "r", encoding="utf-8") as f:
            v = json.load(f)
        with _MEM_LOCK:
            _MEM[slot] = v
        return v
    except Exception:
        return default


def save_json(p, obj):
    slot = _slot(p)
    if slot == "sched" and isinstance(obj, dict):
        try:
            obj = dict(obj)
            obj["wakes"] = upcoming_wakes(obj)
        except Exception:
            pass
    with _MEM_LOCK:
        _MEM[slot] = obj
    if HUB:
        try:
            _hub_put({slot: obj})
        except Exception:
            pass
    try:
        tmp = p + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(obj, f, ensure_ascii=False, indent=1)
        os.replace(tmp, p)
    except Exception:
        pass


def sched_next(cfg, now=None):
    now = now or time.time()
    off = int(cfg.get("tz_offset_min", 120)) * 60
    days = max(1, int(cfg.get("days", 1)))
    try:
        hh, mm = [int(x) for x in str(cfg.get("time", "21:00")).split(":")[:2]]
    except Exception:
        hh, mm = 21, 0
    now_s = now + off
    lt = time.gmtime(now_s)
    day_start = now_s - (lt.tm_hour * 3600 + lt.tm_min * 60 + lt.tm_sec)
    target = day_start + hh * 3600 + mm * 60
    if target <= now_s + 30:
        target += days * 86400
    return target - off


def sched_loop():
    time.sleep(3)
    while True:
        try:
            cfg = load_json(SCHED, dict(SCHED_DEFAULT))
            if cfg.get("enabled") and cfg.get("url"):
                now = time.time()
                if not cfg.get("next_run"):
                    cfg["next_run"] = sched_next(cfg, now)
                    save_json(SCHED, cfg)
                elif now >= float(cfg.get("next_run") or 0):
                    cur = CURRENT.get("run")
                    if not (cur and cur.state == "running"):
                        start_run({"url": cfg.get("url"), "visitors": cfg.get("visitors"),
                                   "duration": cfg.get("duration"), "concurrency": cfg.get("concurrency"),
                                   "trigger": "scheduled"})
                        cfg["last_run"] = int(now)
                        cfg["next_run"] = sched_next(cfg, now)
                        save_json(SCHED, cfg)
            # الخطة بالساعات
            if cfg.get("plan_enabled") and isinstance(cfg.get("plan"), list) and cfg.get("url"):
                off = int(cfg.get("tz_offset_min", 120)) * 60
                now = time.time()
                lt = time.gmtime(now + off)
                key = "%04d-%02d-%02dT%02d" % (lt.tm_year, lt.tm_mon, lt.tm_mday, lt.tm_hour)
                if cfg.get("plan_last") != key:
                    want = 0
                    for e in cfg["plan"]:
                        try:
                            if int(e.get("h", -1)) == lt.tm_hour:
                                want = int(e.get("v", 0))
                        except Exception:
                            pass
                    if want > 0:
                        remaining = 3600 - (lt.tm_min * 60 + lt.tm_sec)
                        cur = CURRENT.get("run")
                        if remaining >= 60 and not (cur and cur.state == "running"):
                            start_run({"url": cfg.get("url"), "visitors": want,
                                       "duration": remaining, "concurrency": cfg.get("concurrency"),
                                       "trigger": "plan"})
                            cfg["plan_last"] = key
                            cfg["last_run"] = int(now)
                            save_json(SCHED, cfg)
                        elif remaining < 60:
                            cfg["plan_last"] = key
                            save_json(SCHED, cfg)
        except Exception:
            pass
        time.sleep(20)


def keepalive_loop():
    """وهو شغال اختبار طويل، الخدمة على Render بتنام لو مفيش طلبات - فنصحّيها بنفسها."""
    base = (os.environ.get("RENDER_EXTERNAL_URL") or "").rstrip("/")
    if not base:
        return
    while True:
        time.sleep(240)
        try:
            cur = CURRENT.get("run")
            if cur and cur.state == "running":
                urllib.request.urlopen(base + "/healthz", timeout=25).read()
        except Exception:
            pass


def start_run(cfg):
    url = (cfg.get("url") or "").strip()
    if not url.startswith(("http://", "https://")):
        url = "https://" + url.lstrip("/")
    if urlsplit(url).netloc == "":
        return {"error": "اللينك مش صحيح"}
    r = Run(url, cfg.get("visitors") or 100, cfg.get("duration") or 60, cfg.get("concurrency") or 0,
            cfg.get("trigger") or "manual")
    RUNS[r.id] = r
    CURRENT["run"] = r
    threading.Thread(target=r.go, daemon=True).start()
    return {"id": r.id}


# ======================= الواجهة =======================
INDEX = r"""<!DOCTYPE html><html lang="ar" dir="rtl"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1"><title>أداة اختبار الزوار</title>
<style>
*{box-sizing:border-box}
body{margin:0;background:#eef2f4;color:#12232b;font-family:"Segoe UI","Tahoma",system-ui,sans-serif}
.wrap{max-width:900px;margin:0 auto;padding:22px 16px 60px}
h1{font-size:26px;margin:6px 0 4px}
.sub{color:#5b7078;font-size:14px;margin-bottom:18px}
.card{background:#fff;border-radius:16px;padding:18px;margin-bottom:16px;box-shadow:0 2px 10px rgba(16,42,52,.07)}
label{display:block;font-size:13px;font-weight:600;color:#3c545d;margin-bottom:6px}
input,select{width:100%;padding:11px 12px;border:1px solid #cfdbe0;border-radius:10px;font-size:15px;font-family:inherit;background:#fbfdfd}
input[type=checkbox]{width:auto;margin:0}
input:focus{outline:none;border-color:#0f766e;box-shadow:0 0 0 3px rgba(15,118,110,.13)}
.grid{display:grid;grid-template-columns:2fr 1fr 1fr 1fr;gap:12px}
@media(max-width:700px){.grid{grid-template-columns:1fr 1fr}}
button{border:0;border-radius:11px;padding:13px 22px;font-size:16px;font-weight:700;font-family:inherit;cursor:pointer}
.go{background:#0f766e;color:#fff;width:100%;margin-top:14px}
.go:disabled{background:#9db4b8;cursor:default}
.stop{background:#fee2e2;color:#b91c1c;margin-top:10px;width:100%}
.stats{display:grid;grid-template-columns:repeat(4,1fr);gap:10px;margin-top:4px}
@media(max-width:700px){.stats{grid-template-columns:1fr 1fr}}
.stat{background:#f6fafb;border-radius:12px;padding:12px}
.stat b{display:block;font-size:22px;margin-top:3px;font-variant-numeric:tabular-nums}
.stat span{font-size:12px;color:#5b7078}
.bar{height:9px;background:#e3ecef;border-radius:6px;overflow:hidden;margin:12px 0 4px}
.bar>i{display:block;height:100%;background:#0f766e;width:0;transition:width .3s}
.chart{display:flex;align-items:flex-end;gap:2px;height:60px;margin-top:14px}
.chart div{flex:1;background:#9fd0c9;border-radius:2px;min-height:1px}
table{width:100%;border-collapse:collapse;font-size:14px}
td,th{padding:7px 6px;border-bottom:1px solid #eef3f5;text-align:right}
th{font-size:12px;color:#5b7078;font-weight:600}
.err{color:#b91c1c;font-size:13px;margin:4px 0;word-break:break-all}
.hint{font-size:12.5px;color:#6b8189;line-height:1.7;margin-top:10px}
.plgrid{display:grid;grid-template-columns:repeat(6,1fr);gap:8px;margin-top:12px}
@media(max-width:700px){.plgrid{grid-template-columns:repeat(4,1fr)}}
.plgrid>div{background:#f6fafb;border-radius:10px;padding:6px}
.plgrid label{font-size:11px;margin:0 0 3px;color:#5b7078;font-weight:600}
.plgrid input{padding:6px 8px;font-size:13px}
.ok{color:#0f766e}
h2{font-size:17px;margin:0 0 10px}
a{color:#0f766e}
</style></head><body><div class="wrap">
<h1>أداة اختبار الزوار</h1>
<div class="sub">زوار محاكاة بيدخلوا الموقع، يحمّلوا الصفحة وملفاتها، يستنّوا شوية، يروحوا لصفحة تانية، وبعدين يمشوا.</div>

<div class="card" id="form">
<label for="url">لينك الموقع</label>
<input id="url" placeholder="https://example.com" dir="ltr">
<div class="grid" style="margin-top:14px">
<div><label for="visitors">عدد الزوار</label><input id="visitors" type="number" value="100" min="1" max="20000"></div>
<div><label for="duration">المدة (ثانية)</label><input id="duration" type="number" value="60" min="5" max="3600"></div>
<div><label for="conc">في نفس اللحظة</label><input id="conc" type="number" value="100" min="1" max="500"></div>
<div><label>الزوار في الثانية</label><input id="rps" value="~1.7" disabled></div>
</div>
<button class="go" id="go">ابدأ الاختبار</button>
<div class="hint">الزوار بيتوزعوا على المدة: 300 زائر على 60 ثانية = 5 زوار بيدخلوا كل ثانية. كل زائر بيفتح من 2 لـ5 صفحات ويستنى من 2 لـ7 ثواني بينهم. الملفات اللي بتتحمّل هي ملفات الموقع نفسه بس.</div>
</div>

<div class="card" id="live" hidden>
<h2 id="lstate">جاري الاختبار…</h2>
<div class="bar"><i id="pbar"></i></div>
<div class="sub" id="ptxt" style="margin:0"></div>
<div class="stats" style="margin-top:14px">
<div class="stat"><span>زوار دخلوا</span><b id="s_vstart">0</b></div>
<div class="stat"><span>زوار لسه جوه</span><b id="s_vact">0</b></div>
<div class="stat"><span>طلبات</span><b id="s_req">0</b></div>
<div class="stat"><span>أخطاء</span><b id="s_err">0</b></div>
<div class="stat"><span>أبطأ رد</span><b id="s_slow">0</b></div>
<div class="stat"><span>متوسط الرد</span><b id="s_avg">0</b></div>
<div class="stat"><span>طلبات/ثانية</span><b id="s_rps">0</b></div>
<div class="stat"><span>الوقت</span><b id="s_time">0</b></div>
</div>
<div class="chart" id="chart"></div>
<div style="margin-top:16px"><h2>أكتر الصفحات</h2><table id="tpages"></table></div>
<div id="errs" style="margin-top:12px"></div>
<button class="stop" id="stop" hidden>وقف الاختبار</button>
</div>

<div class="card" id="done" hidden>
<h2 class="ok">خلص الاختبار</h2>
<div id="summary" style="font-size:15px;line-height:1.9"></div>
<p><a id="reportlink" href="#">افتح صفحة النتيجة كاملة</a></p>
</div>

<div class="card">
<h2>تشغيل مجدول</h2>
<label style="display:flex;align-items:center;gap:8px;font-size:14px;font-weight:600;color:#3c545d">
<input type="checkbox" id="sc_on"> شغّل الاختبار لوحده كل فترة</label>
<div class="grid" style="margin-top:12px;grid-template-columns:1fr 1fr 2fr">
<div><label>كل كام يوم</label><select id="sc_days"><option value="1">كل يوم</option><option value="2">كل يومين</option><option value="3">كل 3 أيام</option><option value="7">كل أسبوع</option></select></div>
<div><label>الساعة</label><input id="sc_time" type="time" value="21:00"></div>
<div><label>اللينك</label><input id="sc_url" dir="ltr" placeholder="نفس اللينك اللي فوق لو سبتها فاضية"></div>
</div>
<button class="go" id="sc_save">احفظ الجدول</button>
<div class="hint" id="sc_info"></div>
<div class="hint">بياخد نفس عدد الزوار والمدة اللي فوق. الجدول بيمشي بالساعة اللي عندك دلوقتي.</div>
</div>

<div class="card">
<h2>جدول بالساعات</h2>
<label style="display:flex;align-items:center;gap:8px;font-size:14px;font-weight:600;color:#3c545d">
<input type="checkbox" id="pl_on"> شغّل الخطة بالساعات</label>
<div class="plgrid" id="pl_grid"></div>
<button class="go" id="pl_save">احفظ الخطة</button>
<div class="hint" id="pl_info"></div>
<div class="hint">اكتب عدد الزوار اللي عايزه في كل ساعة، والفاضي معناه مفيش زوار. الأداة بتوزع العدد على الساعة كلها: 800 زائر على ساعة = زائر كل 4.5 ثانية تقريباً. الخطة بتشتغل وقت ما الشل مفتوح بس؛ الساعة اللي الشل كان مقفول فيها بتتخطى.</div>
</div>

<div class="card">
<h2>السجل</h2>
<table id="hist"></table>
<div class="hint">كل اختبار بيخلص بيتحفظ في ملف history.json جنب الأداة، ويفضل موجود حتى لو قفلت الشل وفتحته تاني.</div>
</div>
</div>
<script>
const $=s=>document.querySelector(s);
let runId=null,timer=null;
function fmt(n){return (n||0).toLocaleString('en-US');}
function ms(v){return v>=1000?(v/1000).toFixed(2)+' ث':Math.round(v)+' م.ث';}
$('#visitors').oninput=$('#duration').oninput=()=>{
  const v=+$('#visitors').value||0,d=+$('#duration').value||1;
  $('#rps').value='~'+(v/d).toFixed(1);
};
async function start(){
  const url=$('#url').value.trim();
  if(!url){alert('اكتب لينك الموقع الأول');return;}
  $('#go').disabled=true;
  const r=await fetch('/api/start',{method:'POST',headers:{'Content-Type':'application/json'},
    body:JSON.stringify({url,visitors:+$('#visitors').value,duration:+$('#duration').value,concurrency:+$('#conc').value})});
  const j=await r.json();
  if(j.error){alert(j.error);$('#go').disabled=false;return;}
  runId=j.id;$('#live').hidden=false;$('#done').hidden=true;$('#stop').hidden=false;
  timer=setInterval(poll,700);poll();
}
async function poll(){
  const s=await (await fetch('/api/status?id='+runId)).json();
  paint(s);
  if(s.state!=='running'){clearInterval(timer);timer=null;$('#go').disabled=false;$('#stop').hidden=true;
    $('#lstate').textContent=s.state==='done'?'خلص الاختبار':'وقف الاختبار';
    $('#done').hidden=false;$('#reportlink').href='/report/'+s.id;
    $('#summary').innerHTML='دخل <b>'+fmt(s.visitors_done)+'</b> زائر على <b>'+fmt(s.requests)+'</b> طلب في <b>'+s.elapsed+'</b> ثانية. أبطأ رد <b>'+ms(s.slowest_ms)+'</b>، ومتوسط الرد <b>'+ms(s.avg_ms)+'</b>. أخطاء: <b>'+fmt(s.errors)+'</b>.'+(s.stop_reason?'<br><span style="color:#b45309">'+s.stop_reason+'</span>':'');
    $('#summary').innerHTML+='<br>الزوار دخلوا موزعين على <b>'+s.elapsed+'</b> ثانية: '+s.arrival_rate+' زائر كل ثانية في المتوسط، وأقصى عدد كانوا في نفس اللحظة <b>'+fmt(s.visitors_peak)+'</b> زائر.';
    loadHist();
  }
}
function paint(s){
  const p=s.visitors?Math.min(100,100*s.visitors_done/s.visitors):0;
  $('#pbar').style.width=p+'%';
  $('#ptxt').textContent=fmt(s.visitors_done)+' من '+fmt(s.visitors)+' زائر ('+Math.round(p)+'%) • أقصى عدد في نفس اللحظة '+fmt(s.visitors_peak)+' • '+s.elapsed+' ثانية';
  $('#s_vstart').textContent=fmt(s.visitors_started);
  $('#s_vact').textContent=fmt(s.visitors_active);
  $('#s_req').textContent=fmt(s.requests);
  $('#s_err').textContent=fmt(s.errors);
  $('#s_slow').textContent=ms(s.slowest_ms);
  $('#s_avg').textContent=ms(s.avg_ms);
  $('#s_rps').textContent=s.rps;
  $('#s_time').textContent=s.elapsed+' ث';
  const mx=Math.max.apply(null,s.series.concat([1]));
  $('#chart').innerHTML=s.series.map(v=>'<div style="height:'+Math.max(1,Math.round(60*v/mx))+'px"></div>').join('');
  $('#tpages').innerHTML='<tr><th>الصفحة</th><th>عدد الزيارات</th></tr>'+(s.top_pages.length?s.top_pages.map(r=>'<tr><td dir="ltr" style="text-align:left">'+r[0]+'</td><td>'+fmt(r[1])+'</td></tr>').join(''):'<tr><td colspan="2">لسه</td></tr>');
  $('#errs').innerHTML=s.err_samples.length?('<h2>أخطاء</h2>'+s.err_samples.slice(0,6).map(e=>'<div class="err">'+e.error+' — <span dir="ltr">'+e.url+'</span></div>').join('')):'';
}
$('#go').onclick=start;
$('#stop').onclick=async()=>{await fetch('/api/stop?id='+runId,{method:'POST'});};
function dt(ts){return new Date(ts*1000).toLocaleString('ar-EG',{day:'numeric',month:'short',hour:'2-digit',minute:'2-digit'});}
function buildGrid(){
  let h='';
  for(let i=0;i<24;i++){
    h+='<div><label>'+String(i).padStart(2,'0')+':00</label><input type="number" min="0" max="20000" id="pl_'+i+'" placeholder="0"></div>';
  }
  $('#pl_grid').innerHTML=h;
}
async function loadPlan(){
  const s=await (await fetch('/api/schedule')).json();
  $('#pl_on').checked=!!s.plan_enabled;
  if(!$('#pl_grid').children.length)buildGrid();
  for(let i=0;i<24;i++){const el=$('#pl_'+i);if(el)el.value='';}
  (s.plan||[]).forEach(e=>{const el=$('#pl_'+e.h);if(el)el.value=e.v;});
  let total=0;(s.plan||[]).forEach(e=>total+=+e.v||0);
  const hh=new Date().getHours();
  const today=(s.plan||[]).find(e=>+e.h===hh);
  $('#pl_info').textContent=s.plan_enabled?('الخطة شغالة • مجموع الزوار في اليوم: '+fmt(total)+(today?(' • ساعة '+String(hh).padStart(2,'0')+':00 فيها '+fmt(today.v)+' زائر'):(' • ساعة '+String(hh).padStart(2,'0')+':00 مفيش زوار فيها'))):'الخطة مقفولة - فعّلها واحفظ.';
}
async function savePlan(){
  const plan=[];
  for(let i=0;i<24;i++){const v=+($('#pl_'+i).value||0);if(v>0)plan.push({h:i,v:v});}
  const body={plan_enabled:$('#pl_on').checked,plan:plan,
    url:($('#url').value.trim()||$('#sc_url').value.trim()),visitors:+$('#visitors').value,
    duration:+$('#duration').value,concurrency:+$('#conc').value,
    tz_offset_min:-new Date().getTimezoneOffset()};
  if(body.plan_enabled&&!body.url){alert('اكتب لينك الموقع فوق الأول');return;}
  if(body.plan_enabled&&!plan.length){alert('اكتب عدد زوار في ساعة واحدة على الأقل');return;}
  const j=await (await fetch('/api/schedule',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify(body)})).json();
  await loadPlan();
  alert(j.ok?'اتحفظت الخطة.':'حصلت مشكلة');
}
$('#pl_save').onclick=savePlan;
async function loadHist(){
  const j=await (await fetch('/api/history')).json();
  const rows=(j.items||[]).slice().reverse();
  let h='<tr><th>التاريخ</th><th>الزوار</th><th>الطلبات</th><th>أبطأ رد</th><th>متوسط</th><th>أخطاء</th><th>فرق أبطأ رد</th></tr>';
  rows.slice(0,15).forEach((r,i)=>{
    const prev=rows[i+1];let d='—';
    if(prev){const dd=Math.round(r.slowest_ms-prev.slowest_ms);
      d='<span style="color:'+(dd>80?'#b91c1c':(dd<-80?'#0f766e':'#5b7078'))+'">'+(dd>0?'+':'')+dd+' م.ث</span>';}
    h+='<tr><td>'+dt(r.ts)+(r.trigger==='scheduled'?' <span style="color:#0f766e;font-size:11px">مجدول</span>':(r.trigger==='plan'?' <span style="color:#0f766e;font-size:11px">خطة</span>':''))+'</td><td>'+fmt(r.visitors_done)+'</td><td>'+fmt(r.requests)+'</td><td>'+ms(r.slowest_ms)+'</td><td>'+ms(r.avg_ms)+'</td><td>'+fmt(r.errors)+'</td><td>'+d+'</td></tr>';
  });
  if(!rows.length)h+='<tr><td colspan="7">لسه مفيش نتايج محفوظة</td></tr>';
  $('#hist').innerHTML=h;
}
async function loadSched(){
  const s=await (await fetch('/api/schedule')).json();
  $('#sc_on').checked=!!s.enabled;$('#sc_days').value=String(s.days||1);
  $('#sc_time').value=s.time||'21:00';$('#sc_url').value=s.url||'';
  $('#sc_info').textContent=s.enabled?('شغال • المرة الجاية: '+(s.next_run?dt(s.next_run):'—')+(s.last_run?(' • آخر مرة: '+dt(s.last_run)):'')):'الجدول مقفول - فعّله واحفظ.';
}
async function saveSched(){
  const body={enabled:$('#sc_on').checked,days:+$('#sc_days').value,time:$('#sc_time').value,
    url:($('#sc_url').value.trim()||$('#url').value.trim()),
    visitors:+$('#visitors').value,duration:+$('#duration').value,concurrency:+$('#conc').value,
    tz_offset_min:-new Date().getTimezoneOffset()};
  if(body.enabled&&!body.url){alert('اكتب اللينك');return;}
  const j=await (await fetch('/api/schedule',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify(body)})).json();
  await loadSched();
  alert(j.ok?('اتحفظ. المرة الجاية: '+(j.next_run?dt(j.next_run):'—')):'حصلت مشكلة');
}
$('#sc_save').onclick=saveSched;
loadHist();loadSched();loadPlan();
(async()=>{try{const s=await (await fetch('/api/status')).json();
  if(s.state==='running'){runId=s.id;$('#live').hidden=false;$('#stop').hidden=false;$('#go').disabled=true;
    timer=setInterval(poll,700);paint(s);}}catch(e){}})();
</script></body></html>"""

REPORT_CSS = """
*{box-sizing:border-box}
body{margin:0;background:#eef2f4;color:#12232b;font-family:"Segoe UI","Tahoma",system-ui,sans-serif}
.wrap{max-width:900px;margin:0 auto;padding:24px 16px 60px}
h1{font-size:25px;margin:0 0 4px}
.sub{color:#5b7078;font-size:13.5px;margin-bottom:16px;word-break:break-all}
.card{background:#fff;border-radius:16px;padding:18px;margin-bottom:14px;box-shadow:0 2px 10px rgba(16,42,52,.07)}
.stats{display:grid;grid-template-columns:repeat(4,1fr);gap:10px}
@media(max-width:700px){.stats{grid-template-columns:1fr 1fr}}
.stat{background:#f6fafb;border-radius:12px;padding:12px}
.stat b{display:block;font-size:22px;margin-top:3px;font-variant-numeric:tabular-nums}
.stat span{font-size:12px;color:#5b7078}
table{width:100%;border-collapse:collapse;font-size:14px}
td,th{padding:7px 6px;border-bottom:1px solid #eef3f5;text-align:right}
th{font-size:12px;color:#5b7078;font-weight:600}
h2{font-size:16px;margin:18px 0 8px}
.err{color:#b91c1c;font-size:13px;margin:3px 0;word-break:break-all}
.verdict{background:#ecfdf5;border:1px solid #a7f3d0;border-radius:12px;padding:14px;font-size:15px;line-height:1.8}
.bad{background:#fef2f2;border-color:#fecaca}
"""


def esc(s):
    return str(s).replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


def fmt(n):
    try:
        return "{:,}".format(int(n))
    except Exception:
        return str(n)


def ms(v):
    v = float(v or 0)
    return ("%.2f ث" % (v / 1000.0)) if v >= 1000 else ("%d م.ث" % round(v))


def render_report(s, prev=None):
    bad = s["errors"] > 0 and s["errors"] > 0.02 * max(1, s["requests"])
    verdict = ("الموقع استحمل: %s زائر دخلوا و%s طلب كله تمام، ومفيش أخطاء تقريبًا." % (fmt(s["visitors_done"]), fmt(s["requests"]))) if not bad else \
              ("فيه %s خطأ من %s طلب. شوف قايمة الأخطاء تحت." % (fmt(s["errors"]), fmt(s["requests"])))
    rows_pages = "".join('<tr><td dir="ltr" style="text-align:left">%s</td><td>%s</td></tr>' % (esc(p), fmt(n)) for p, n in s["top_pages"]) or '<tr><td colspan="2">—</td></tr>'
    rows_codes = "".join("<tr><td>%s</td><td>%s</td></tr>" % (esc(c), fmt(n)) for c, n in sorted(s["codes"].items())) or '<tr><td colspan="2">—</td></tr>'
    errs = "".join('<div class="err">%s — <span dir="ltr">%s</span></div>' % (esc(e["error"]), esc(e["url"])) for e in s["err_samples"]) or '<div style="color:#0f766e">مفيش أخطاء</div>'
    when = time.strftime("%Y-%m-%d %H:%M", time.localtime())
    cmp_html = ""
    if prev:
        d = s["slowest_ms"] - float(prev.get("slowest_ms") or 0)
        col = "#b91c1c" if d > 80 else ("#0f766e" if d < -80 else "#5b7078")
        cmp_html = ("<div class=\"card\"><h2>مقارنة بالمرة اللي قبلها</h2><table>"
                    "<tr><th>الحاجة</th><th>اللي قبلها</th><th>المرة دي</th></tr>"
                    "<tr><td>الزوار</td><td>%s</td><td>%s</td></tr>"
                    "<tr><td>الطلبات</td><td>%s</td><td>%s</td></tr>"
                    "<tr><td>أبطأ رد</td><td>%s</td><td>%s</td></tr>"
                    "<tr><td>متوسط الرد</td><td>%s</td><td>%s</td></tr>"
                    "<tr><td>الأخطاء</td><td>%s</td><td>%s</td></tr></table>"
                    "<div class=\"sub\" style=\"margin-top:8px;color:%s\">أبطأ رد اتغير %+d م.ث</div></div>") % (
            fmt(prev.get("visitors_done")), fmt(s["visitors_done"]), fmt(prev.get("requests")), fmt(s["requests"]),
            ms(prev.get("slowest_ms")), ms(s["slowest_ms"]), ms(prev.get("avg_ms")), ms(s["avg_ms"]),
            fmt(prev.get("errors")), fmt(s["errors"]), col, round(d))
    return """<!DOCTYPE html><html lang="ar" dir="rtl"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1"><title>نتيجة اختبار الزوار</title>
<style>%s</style></head><body><div class="wrap">
<h1>نتيجة اختبار الزوار</h1>
<div class="sub" dir="ltr">%s</div>
<div class="card"><div class="verdict%s">%s</div>
<div class="stats" style="margin-top:14px">
<div class="stat"><span>زوار دخلوا</span><b>%s</b></div>
<div class="stat"><span>طلبات</span><b>%s</b></div>
<div class="stat"><span>صفحات اتفتحت</span><b>%s</b></div>
<div class="stat"><span>أخطاء</span><b>%s</b></div>
<div class="stat"><span>أبطأ رد</span><b>%s</b></div>
<div class="stat"><span>متوسط الرد</span><b>%s</b></div>
<div class="stat"><span>95%% من الردود أقل من</span><b>%s</b></div>
<div class="stat"><span>طلبات/ثانية</span><b>%s</b></div>
</div>
<div class="sub" style="margin:14px 0 0">مدة الاختبار %s ثانية • %s زائر مخطط • أقصى تزامن مسموح %s • %s ميجا اتحمّلوا • <span id="when" data-ts="%s">%s</span></div>
<div class="sub" style="margin:6px 0 0">%s زائر كل ثانية في المتوسط • أقصى عدد كانوا في نفس اللحظة %s زائر</div>
</div>
<div class="card"><h2>أكتر الصفحات</h2><table>%s</table></div>
<div class="card"><h2>ردود السيرفر</h2><table>%s</table><h2>الأخطاء</h2>%s</div>
%s
<script>(function(){var e=document.getElementById('when');var t=+(e.dataset.ts||0);if(t){e.textContent=new Date(t*1000).toLocaleString('ar-EG',{day:'numeric',month:'short',year:'numeric',hour:'2-digit',minute:'2-digit'});}})();</script>
</div></body></html>""" % (REPORT_CSS, esc(s["url"]), " bad" if bad else "", verdict,
                             fmt(s["visitors_done"]), fmt(s["requests"]), fmt(s["pages"]), fmt(s["errors"]),
                             ms(s["slowest_ms"]), ms(s["avg_ms"]), ms(s["p95"]), s["rps"],
                             s["elapsed"], fmt(s["visitors"]), fmt(s["concurrency"]),
                             "%.1f" % (s["bytes"] / 1048576.0), s.get("ts", 0), when, s.get("arrival_rate", 0),
                             fmt(s.get("visitors_peak", 0)), rows_pages, rows_codes, errs, cmp_html)


KEY_PAGE = """<!doctype html><html lang="ar" dir="rtl"><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>زحمة</title>
<style>body{margin:0;background:#0f1a20;color:#e8f1f4;font-family:"Segoe UI",Tahoma,sans-serif;
display:flex;min-height:100vh;align-items:center;justify-content:center}
.b{background:#16262e;padding:28px 22px;border-radius:18px;max-width:340px;text-align:center;
box-shadow:0 10px 30px rgba(0,0,0,.35)}h1{margin:0 0 8px;font-size:22px}
p{color:#9db4bd;font-size:14px;line-height:1.8;margin:0 0 16px}
input{width:100%;padding:12px;border-radius:12px;border:1px solid #24404c;background:#0f1a20;
color:#e8f1f4;font-size:15px;text-align:center;margin-bottom:10px}
button{width:100%;padding:12px;border:0;border-radius:12px;background:#2C99D6;color:#04141c;
font-weight:700;font-size:15px}</style>
<div class="b"><h1>زحمة</h1><p>الأداة دي محتاجة المفتاح الخاص بيها. الصقه هنا وافتحها من أي جهاز.</p>
<form method="get" action="/"><input name="k" placeholder="المفتاح" autocomplete="off">
<button>افتح</button></form></div></html>"""


class H(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def log_message(self, *a):
        pass

    def _cookie(self):
        if getattr(self, "_newcookie", False) and ACCESS_KEY:
            self._newcookie = False
            self.send_header("Set-Cookie", "zk=%s; Path=/; Max-Age=31536000; SameSite=Lax" % ACCESS_KEY)

    def _key_ok(self):
        if not ACCESS_KEY:
            return True
        q = parse_qs(urlsplit(self.path).query)
        if (q.get("k") or [""])[0] == ACCESS_KEY:
            self._newcookie = True
            return True
        return ("zk=" + ACCESS_KEY) in (self.headers.get("Cookie") or "")

    def send_html(self, body, code=200):
        b = body.encode("utf-8")
        self.send_response(code)
        self._cookie()
        self.send_header("Content-Type", "text/html; charset=utf-8")
        self.send_header("Content-Length", str(len(b)))
        self.end_headers()
        self.wfile.write(b)

    def send_json(self, obj, code=200):
        b = json.dumps(obj, ensure_ascii=False).encode("utf-8")
        self.send_response(code)
        self._cookie()
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(b)))
        self.end_headers()
        self.wfile.write(b)

    def do_GET(self):
        p = urlsplit(self.path).path
        if p == "/healthz":
            self.send_json({"ok": True, "version": VERSION})
            return
        if p == "/api/diag":
            self.send_json({"hub": bool(HUB), "hub_len": len(HUB), "key_len": len(HUB_KEY),
                            "access": bool(ACCESS_KEY), "put_err": _LAST_ERR["put"],
                            "slots": sorted(_MEM.keys())})
            return
        if not self._key_ok():
            self.send_html(KEY_PAGE, 401)
            return
        if p in ("/", "/index.html"):
            self.send_html(INDEX)
        elif p.startswith("/report/"):
            rid = p.split("/")[-1]
            r = RUNS.get(rid)
            h = load_json(HIST, [])
            if not isinstance(h, list):
                h = []
            snap = r.snap() if r else None
            prev = None
            for i, rec in enumerate(h):
                if rec.get("id") == rid:
                    if snap is None and isinstance(rec.get("snap"), dict):
                        snap = rec["snap"]
                    if i > 0:
                        prev = h[i - 1]
                    break
            if snap is None:
                self.send_html("<h3>مفيش نتيجة بالرقم ده</h3>", 404)
            else:
                self.send_html(render_report(snap, prev))
        elif p == "/api/status":
            r = CURRENT.get("run")
            if not r:
                self.send_json({"state": "idle"})
            else:
                self.send_json(r.snap())
        elif p == "/api/history":
            h = load_json(HIST, [])
            self.send_json({"items": h if isinstance(h, list) else []})
        elif p == "/api/schedule":
            c = load_json(SCHED, dict(SCHED_DEFAULT))
            out = dict(SCHED_DEFAULT)
            out.update(c if isinstance(c, dict) else {})
            self.send_json(out)
        elif p == "/favicon.ico":
            self.send_response(204)
            self.send_header("Content-Length", "0")
            self.end_headers()
        else:
            self.send_html("<h3>مش موجود</h3>", 404)

    def do_POST(self):
        p = urlsplit(self.path).path
        n = int(self.headers.get("Content-Length") or 0)
        raw = self.rfile.read(n) if n else b"{}"
        if not self._key_ok():
            self.send_json({"error": "مفتاح غير صحيح"}, 401)
            return
        if p == "/api/start":
            try:
                cfg = json.loads(raw.decode("utf-8") or "{}")
            except Exception:
                cfg = {}
            cur = CURRENT.get("run")
            if cur and cur.state == "running":
                self.send_json({"error": "فيه اختبار شغال دلوقتي - استنى يخلص أو وقفه"})
                return
            self.send_json(start_run(cfg))
        elif p == "/api/stop":
            cur = CURRENT.get("run")
            if cur:
                cur.stop()
            self.send_json({"ok": True})
        elif p == "/api/schedule":
            try:
                cfg = json.loads(raw.decode("utf-8") or "{}")
            except Exception:
                cfg = {}
            cur = load_json(SCHED, dict(SCHED_DEFAULT))
            if not isinstance(cur, dict):
                cur = dict(SCHED_DEFAULT)
            for k in ("enabled", "days", "time", "url", "visitors", "duration", "concurrency",
                      "tz_offset_min", "plan_enabled", "plan"):
                if k in cfg:
                    cur[k] = cfg[k]
            cur["next_run"] = sched_next(cur, time.time()) if cur.get("enabled") else 0
            save_json(SCHED, cur)
            self.send_json({"ok": True, "next_run": cur["next_run"]})
        else:
            self.send_json({"error": "not found"}, 404)


def cli(args):
    r = Run(args.url, args.visitors, args.duration, args.concurrency or 0)
    print("بيبدأ: %s زائر على %s ثانية" % (r.visitors, r.duration), file=sys.stderr)
    r.go()
    print(json.dumps(r.snap(), ensure_ascii=False, indent=2))


def main():
    ap = argparse.ArgumentParser(description="أداة اختبار الزوار")
    ap.add_argument("--port", type=int, default=int(os.environ.get("PORT") or 8080))
    ap.add_argument("--host", default="0.0.0.0")
    ap.add_argument("--cli", action="store_true")
    ap.add_argument("--url", default="")
    ap.add_argument("--visitors", type=int, default=50)
    ap.add_argument("--duration", type=int, default=60)
    ap.add_argument("--concurrency", type=int, default=0)
    a = ap.parse_args()
    if a.cli:
        if not a.url:
            print("لازم --url مع --cli", file=sys.stderr)
            return 1
        cli(a)
        return 0
    try:
        srv = ThreadingHTTPServer((a.host, a.port), H)
    except OSError as e:
        print("مش قادر يفتح البورت %d: %s" % (a.port, e))
        print("جرّب بورت تاني: python3 visitors.py --port 8081")
        return 1
    srv.daemon_threads = True
    threading.Thread(target=sched_loop, daemon=True).start()
    threading.Thread(target=keepalive_loop, daemon=True).start()
    print("أداة اختبار الزوار شغالة على البورت %d" % a.port)
    print("من Cloud Shell: Web Preview -> Change port -> %d" % a.port)
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        print("\nقفلنا.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
