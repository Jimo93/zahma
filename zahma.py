#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""زحمة - اختبار تحمّل بزوار محاكاة + قياس أي لينك.

التشغيل على Render: python3 zahma.py  (البورت من متغير PORT)
تشغيل محلي: python3 zahma.py --port 8080
"""

import argparse, calendar, csv, gzip, http.cookiejar, io, json, os, random, re, socket, ssl, struct, sys, threading, time, uuid
import urllib.error, urllib.request
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from html.parser import HTMLParser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qs, urldefrag, urljoin, urlsplit

VERSION = "4.0"

DEVICES = [
    ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36", "كمبيوتر"),
    ("Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/130.0.0.0 Safari/537.36", "كمبيوتر"),
    ("Mozilla/5.0 (Windows NT 10.0; Win64; x64; rv:133.0) Gecko/20100101 Firefox/133.0", "كمبيوتر"),
    ("Mozilla/5.0 (iPhone; CPU iPhone OS 17_5 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/17.5 Mobile/15E148 Safari/604.1", "موبايل"),
    ("Mozilla/5.0 (Linux; Android 14; SM-S918B) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Mobile Safari/537.36", "موبايل"),
    ("Mozilla/5.0 (Linux; Android 13; Pixel 7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/130.0.0.0 Mobile Safari/537.36", "موبايل"),
    ("Mozilla/5.0 (iPad; CPU OS 17_5 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/17.5 Mobile/15E148 Safari/604.1", "تابلت"),
]

ASSET_EXT = (".css", ".js", ".mjs", ".png", ".jpg", ".jpeg", ".webp", ".svg", ".gif",
             ".ico", ".woff", ".woff2", ".ttf", ".avif", ".mp4", ".webm", ".pdf", ".json")
VIDEO_EXT = (".mp4", ".webm", ".mov", ".m4v")
MAX_ASSETS = 60
MAX_CSS_REFS = 15
PAGES_RANGE = (2, 5)
READ_RANGE = (2.0, 7.0)
REQ_TIMEOUT = 30

RISKY_WORDS = ("submit", "send", "order", "book", "buy", "reserve", "delete", "remove", "signup",
               "sign up", "register", "login", "log in", "logout", "sign out", "pay", "checkout",
               "subscribe", "unsubscribe", "confirm", "purchase", "apply", "donate", "upload",
               "إرسال", "ارسال", "احجز", "اطلب", "اشتري", "شراء", "حذف", "مسح", "تسجيل",
               "دخول", "خروج", "اشتراك", "دفع", "تأكيد", "حفظ", "احفظ", "تقديم", "تبرع", "رفع")
RISKY_PATHS = ("/login", "/signin", "/signup", "/register", "/logout", "/signout", "/checkout",
               "/cart", "/order", "/admin", "/delete", "/remove", "/account", "/pay", "/subscribe",
               "/unsubscribe", "/wp-admin", "/wp-login")


def hget(opener, url, ua=None, timeout=None, rec=None):
    headers = {
        "User-Agent": ua or random.choice(DEVICES)[0],
        "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,image/avif,image/webp,*/*;q=0.8",
        "Accept-Language": "ar,en-US;q=0.8,en;q=0.7",
        "Accept-Encoding": "gzip",
        "Cache-Control": "no-cache",
        "Pragma": "no-cache",
    }
    req = urllib.request.Request(url, headers=headers, method="GET")
    t0 = time.perf_counter()
    try:
        with opener.open(req, timeout=timeout or REQ_TIMEOUT) as r:
            if rec is not None:
                rec["ttfb"] = (time.perf_counter() - t0) * 1000.0
            data = r.read()
            if (r.headers.get("Content-Encoding") or "").lower() == "gzip":
                try:
                    data = gzip.decompress(data)
                except Exception:
                    pass
            return (r.status, (time.perf_counter() - t0) * 1000.0, len(data),
                    (r.headers.get("Content-Type") or ""), data, None)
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
    """بيطلّع لينكات، ملفات، أزرار، فورمات، وأقسام من الصفحة."""

    def __init__(self):
        HTMLParser.__init__(self, convert_charrefs=True)
        self.links = []
        self.assets = []
        self.buttons = []
        self.forms = []
        self.sections = []
        self._open = None
        self._text = []

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if tag in ("a", "button", "h1", "h2", "h3"):
            self._open = tag
            self._text = []
        if tag == "a" and a.get("href"):
            self.links.append(a["href"])
        elif tag == "link" and a.get("href"):
            self.assets.append(a["href"])
        elif tag == "script" and a.get("src"):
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
        elif tag == "video" and a.get("poster"):
            self.assets.append(a["poster"])
        elif tag in ("button",) or a.get("role") == "button":
            self.buttons.append({
                "url": a.get("data-href") or a.get("data-url") or a.get("formaction") or "",
                "id": a.get("id") or "", "cls": a.get("class") or "", "type": a.get("type") or "",
            })
        elif tag == "input" and (a.get("type") or "").lower() in ("submit", "button"):
            self.buttons.append({"url": a.get("formaction") or "", "id": a.get("id") or "",
                                 "cls": a.get("class") or "", "type": a.get("type") or ""})
        elif tag == "form":
            self.forms.append({"action": a.get("action") or "", "method": (a.get("method") or "get").lower(),
                               "id": a.get("id") or ""})
        elif tag in ("section", "header", "footer", "main", "nav") or (a.get("id") and tag in ("div", "article")):
            self.sections.append({"tag": tag, "id": a.get("id") or "", "cls": (a.get("class") or "")[:60]})

    def handle_data(self, data):
        if self._open and len(self._text) < 8:
            t = data.strip()
            if t:
                self._text.append(t)

    def handle_endtag(self, tag):
        if tag == self._open and tag in ("a", "button", "h1", "h2", "h3"):
            label = " ".join(self._text).strip()[:80]
            if tag == "a" and self.links:
                pass
            elif tag == "button" and self.buttons:
                self.buttons[-1]["label"] = label
            self._open = None
            self._text = []


def same_site(base, url):
    try:
        a, b = urlsplit(base), urlsplit(url)
    except Exception:
        return False
    return a.netloc.lower() == b.netloc.lower() and b.scheme in ("http", "https")


def is_page_link(url):
    p = urlsplit(url).path.lower()
    return not p.endswith(ASSET_EXT)


def risky(url, label=""):
    """أي حاجة بتعمل تغيير (إرسال/حجز/تسجيل/حذف) ممنوع نضغطها."""
    t = (label or "").lower()
    u = (url or "").lower()
    if any(w in t for w in RISKY_WORDS):
        return True
    if any(w in u for w in RISKY_PATHS):
        return True
    return False


def clickable(url, label=""):
    """هل ينفع نعتبر اللينك/الزرار ضغطة آمنة؟"""
    if not url:
        return False
    u = url.strip()
    if u.startswith(("javascript:", "mailto:", "tel:", "#")):
        return False
    if risky(u, label):
        return False
    return True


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
        self.page_full = {}          # url -> زمن التحميل الكامل
        self.heaviest = {"url": "", "bytes": 0, "ms": 0.0}
        self.slowest_asset = {"url": "", "bytes": 0, "ms": 0.0}
        self.devices = Counter()
        self.ttfb = []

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
            if size > self.heaviest["bytes"]:
                self.heaviest = {"url": url[:160], "bytes": size, "ms": round(ms, 1)}
            if ms > self.slowest_asset["ms"]:
                self.slowest_asset = {"url": url[:160], "bytes": size, "ms": round(ms, 1)}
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
    def __init__(self, url, visitors, duration, concurrency, trigger="manual", opts=None):
        opts = opts or {}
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
        self.mix_devices = bool(opts.get("mix_devices", True))
        self.kbps = int(opts.get("kbps") or 0)
        self.targets = [t for t in (opts.get("targets") or []) if t]
        self.assets_filter = set(opts.get("assets") or [])
        self.do_clicks = bool(opts.get("clicks", True))
        self.ramp = "ramp" if str(opts.get("ramp") or "") == "ramp" else "steady"
        try:
            self.thr_p95 = int(opts.get("thr_p95") or 0)
        except Exception:
            self.thr_p95 = 0
        try:
            self.thr_err = float(opts.get("thr_err") or 0)
        except Exception:
            self.thr_err = 0.0

    def device(self):
        if self.mix_devices:
            return random.choice(DEVICES)
        return DEVICES[0]

    def throttle(self, size):
        if not self.kbps:
            return
        secs = (size * 8.0) / (self.kbps * 1000.0)
        if secs > 0:
            time.sleep(min(3.0, secs))

    # ---------- محاكاة الزائر ----------
    def visit(self):
        st = self.stats
        ua, kind = self.device()
        with self.lock:
            st.visitors_started += 1
            st.visitors_active += 1
            st.devices[kind] += 1
        try:
            opener = urllib.request.build_opener(urllib.request.HTTPCookieProcessor(http.cookiejar.CookieJar()))
            time.sleep(random.uniform(0, 1.2))
            if self.targets:
                url = random.choice(self.targets)
            elif random.random() < 0.75 or len(self.known_pages) < 2:
                url = self.url
            else:
                url = random.choice(self.known_pages)
            seen = set()
            npages = random.randint(*PAGES_RANGE)
            for i in range(npages):
                if self.stop_evt.is_set():
                    break
                t_start = time.perf_counter()
                _rc = {}
                status, ms, size, ctype, body, err = hget(opener, url, ua, rec=_rc)
                if _rc.get("ttfb"):
                    with st.lock:
                        st.ttfb.append(_rc["ttfb"])
                self.throttle(size)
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
                    if self.assets_filter:
                        assets = [a for a in assets if a in self.assets_filter] or []
                    assets = list(dict.fromkeys(assets))[:MAX_ASSETS]
                    futs = [self.asset_pool.submit(self.load_asset, opener, u, ua) for u in assets]
                    for f in futs:
                        try:
                            f.result(timeout=90)
                        except Exception:
                            pass
                    full_ms = (time.perf_counter() - t_start) * 1000.0
                    with st.lock:
                        if full_ms > st.page_full.get(url, 0):
                            st.page_full[url] = round(full_ms, 1)
                    # الضغط: لينكات + أزرار ليها لينك + فورمات GET بس، وكلها آمنة
                    cands = []
                    if self.do_clicks:
                        for l in links:
                            if clickable(l):
                                cands.append(l)
                        for b in p.buttons:
                            if b.get("url"):
                                u = urldefrag(urljoin(url, b["url"]))[0]
                                if same_site(self.url, u) and is_page_link(u) and clickable(u, b.get("label", "")):
                                    cands.append(u)
                        for f in p.forms:
                            if f.get("method") == "get" and f.get("action"):
                                u = urldefrag(urljoin(url, f["action"]))[0]
                                if same_site(self.url, u) and clickable(u):
                                    cands.append(u)
                    fresh = [c for c in dict.fromkeys(cands) if c not in seen]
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

    def load_asset(self, opener, url, ua=None):
        status, ms, size, ctype, body, err = hget(opener, url, ua)
        self.throttle(size)
        self.stats.add(url, status, ms, size, err)
        if body and "css" in (ctype or "") and len(body) < 800_000:
            try:
                txt = body.decode("utf-8", "ignore")
            except Exception:
                return
            refs = re.findall(r"url\(\s*['\"]?([^'\")]+)['\"]?\s*\)", txt)[:MAX_CSS_REFS]
            for r in refs:
                if r.startswith("data:"):
                    continue
                u = urldefrag(urljoin(url, r))[0]
                if same_site(self.url, u):
                    s2, m2, z2, c2, b2, e2 = hget(opener, u, ua)
                    self.stats.add(u, s2, m2, z2, e2)

    # ---------- التشغيل ----------
    def arrivals(self):
        """مواعيد دخول الزوار: ثابت (متساوي) أو تدريجي (المعدل بيزيد لآخر الاختبار)."""
        n = max(1, self.visitors)
        d = float(self.duration)
        if self.ramp != "ramp" or n < 3:
            return [d * i / n for i in range(n)]
        w = [3.0 - 2.8 * (i / float(n - 1)) for i in range(n)]
        tot = sum(w)
        out, acc = [], 0.0
        for x in w:
            out.append(d * acc / tot)
            acc += x
        return out

    def go(self):
        def sampler():
            while not self.fin_evt.is_set():
                with self.stats.lock:
                    self.stats.active_samples.append(self.stats.visitors_active)
                time.sleep(1.0)
        threading.Thread(target=sampler, daemon=True).start()
        sched = self.arrivals()
        t0 = time.time()
        for i in range(self.visitors):
            if self.stop_evt.is_set():
                break
            wait = t0 + sched[i] - time.time()
            if wait > 0:
                time.sleep(min(wait, 5.0))
            if i > 0 and (time.time() - t0) > self.duration + 2:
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
        try:
            notify_run(self.snap())
        except Exception:
            pass

    def save_history(self):
        s = self.snap()
        rec = {"id": s["id"], "ts": int(self.finished or time.time()), "url": s["url"],
               "visitors": s["visitors"], "visitors_done": s["visitors_done"],
               "visitors_peak": s["visitors_peak"], "duration": s["duration"],
               "requests": s["requests"], "pages": s["pages"], "errors": s["errors"],
               "slowest_ms": s["slowest_ms"], "avg_ms": s["avg_ms"], "p95": s["p95"],
               "rps": s["rps"], "elapsed": s["elapsed"], "trigger": s["trigger"],
               "state": s["state"], "score": s["score"], "full_avg_ms": s["full_avg_ms"],
               "ttfb_avg": s.get("ttfb_avg", 0), "err_pct": s.get("err_pct", 0),
               "passed": (s.get("thresholds") or {}).get("passed"), "ramp": s.get("ramp", "steady"),
               "snap": s}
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
        full = sorted(st.page_full.items(), key=lambda kv: -kv[1])
        full_vals = [v for _, v in st.page_full.items()]
        full_avg = round(sum(full_vals) / float(len(full_vals)), 1) if full_vals else 0.0
        tt = sorted(st.ttfb)
        ttfb_avg = round(sum(tt) / float(len(tt)), 1) if tt else 0.0
        ttfb_p95 = round(tt[min(len(tt) - 1, int(round(0.95 * (len(tt) - 1))))], 1) if tt else 0.0
        out = {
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
            "full_avg_ms": full_avg,
            "slowest_pages": [{"url": u, "ms": v} for u, v in full[:5]],
            "heaviest": st.heaviest,
            "slowest_asset": st.slowest_asset,
            "devices": dict(st.devices),
            "opts": {"mix_devices": self.mix_devices, "kbps": self.kbps,
                     "clicks": self.do_clicks, "targets": len(self.targets), "ramp": self.ramp},
            "ttfb_avg": ttfb_avg, "ttfb_p95": ttfb_p95, "ramp": self.ramp,
            "peak_rps": max(st.per_sec.values()) if st.per_sec else 0,
        }
        out["err_pct"] = round(100.0 * out["errors"] / float(max(1, out["requests"])), 2)
        checks = []
        if self.thr_p95 > 0:
            checks.append({"name": "أبطأ ٥٪ من الطلبات", "limit": self.thr_p95, "actual": out["p95"],
                           "ok": out["p95"] <= self.thr_p95})
        if self.thr_err > 0:
            checks.append({"name": "نسبة الأخطاء", "limit": self.thr_err, "actual": out["err_pct"],
                           "ok": out["err_pct"] <= self.thr_err})
        out["thresholds"] = {"p95": self.thr_p95, "err": self.thr_err, "checks": checks,
                             "passed": (all(c["ok"] for c in checks) if checks else None)}
        out["score"] = score_of(out)
        out["score_parts"] = score_breakdown(out)
        return out


def score_breakdown(s):
    """منين جت الدرجة: كل خصم وسببه، على أساس سرعة التحميل الحقيقية."""
    req = max(1, s.get("requests") or 1)
    err_rate = (s.get("errors") or 0) / float(req)
    ttfb = s.get("ttfb_avg") or 0.0
    avg = s.get("avg_ms") or 0.0
    p95 = s.get("p95") or 0.0
    full = s.get("full_avg_ms") or 0.0
    d_err = min(40.0, err_rate * 160.0)
    d_ttfb = min(20.0, max(0.0, (ttfb - 200.0) / 25.0)) if ttfb else 0.0
    d_avg = min(10.0, max(0.0, (avg - 400.0) / 80.0))
    d_p95 = min(12.0, max(0.0, (p95 - 800.0) / 120.0))
    d_full = min(25.0, max(0.0, (full - 1500.0) / 200.0))
    return [{"name": "أخطاء", "penalty": round(d_err, 1)},
            {"name": "أول بايت (TTFB)", "penalty": round(d_ttfb, 1)},
            {"name": "متوسط الرد", "penalty": round(d_avg, 1)},
            {"name": "أبطأ ٥٪", "penalty": round(d_p95, 1)},
            {"name": "التحميل الكامل", "penalty": round(d_full, 1)}]


def score_of(s):
    """درجة من ١٠٠: TTFB + متوسط الرد + أبطأ ٥٪ + التحميل الكامل + الأخطاء."""
    return max(0, int(round(100.0 - sum(p["penalty"] for p in score_breakdown(s)))))


def scan_site(url, max_pages=6):
    """بيلف الموقع ويطلّع قايمة العناصر اللي ينفع تختبر."""
    opener = urllib.request.build_opener(urllib.request.HTTPCookieProcessor(http.cookiejar.CookieJar()))
    ua = DEVICES[0][0]
    seen, queue = set(), [url]
    pages, elements = [], []
    while queue and len(seen) < max_pages:
        cur = queue.pop(0)
        if cur in seen:
            continue
        seen.add(cur)
        status, ms, size, ctype, body, err = hget(opener, cur, ua, timeout=20)
        pages.append({"url": cur, "status": status, "ms": round(ms, 1), "bytes": size, "error": err or ""})
        if not body or "html" not in (ctype or ""):
            continue
        p = PageParser()
        try:
            p.feed(body.decode("utf-8", "ignore"))
        except Exception:
            pass
        base_path = urlsplit(cur).path or "/"
        for l in p.links:
            u = urldefrag(urljoin(cur, l.strip()))[0]
            if same_site(url, u) and is_page_link(u):
                if clickable(u):
                    elements.append({"kind": "لينك", "url": u, "label": "", "page": base_path,
                                     "safe": True, "note": ""})
                else:
                    elements.append({"kind": "لينك", "url": u, "label": "", "page": base_path,
                                     "safe": False, "note": "بيغيّر حاجة (تسجيل/حجز/إرسال) - مش هيتضغط"})
                if u not in seen and len(queue) < 40:
                    queue.append(u)
        for a in p.assets:
            u = urldefrag(urljoin(cur, a.strip()))[0]
            if same_site(url, u):
                elements.append({"kind": "ملف", "url": u, "label": "", "page": base_path,
                                 "safe": True, "note": ""})
        for b in p.buttons:
            lab = (b.get("label") or "").strip()[:60]
            u = urldefrag(urljoin(cur, b["url"]))[0] if b.get("url") else ""
            if u and same_site(url, u):
                ok = clickable(u, lab)
                elements.append({"kind": "زرار", "url": u, "label": lab, "page": base_path,
                                 "safe": ok, "note": "" if ok else "بيغيّر حاجة - مش هيتضغط"})
            else:
                elements.append({"kind": "زرار", "url": "", "label": lab, "page": base_path,
                                 "safe": False, "note": "زرار بيعمل شغل بجافاسكريبت - محتاج متصفح"})
        for f in p.forms:
            act = urldefrag(urljoin(cur, f["action"]))[0] if f.get("action") else cur
            elements.append({"kind": "فورم", "url": act, "label": f.get("method", "get"), "page": base_path,
                             "safe": False, "note": "الفورمات مش بتتبعت - مش بنعمل أي إرسال"})
        for s in p.sections[:30]:
            elements.append({"kind": "قسم", "url": "", "label": (s.get("id") or s.get("cls") or s.get("tag"))[:50],
                             "page": base_path, "safe": False, "note": "قسم في الصفحة - بيتم قياسه مع الصفحة"})
    # تنظيف التكرار
    uniq, seen_keys = [], set()
    for e in elements:
        key = (e["kind"], e["url"], e["label"])
        if key in seen_keys:
            continue
        seen_keys.add(key)
        e["id"] = str(abs(hash(key)) % 10**10)
        uniq.append(e)
    return {"pages": pages, "elements": uniq[:400]}


def measure(url):
    """قياس لينك واحد: زمن الفتح، الحجم، ولو فيديو ملف مباشر زمن بداية التشغيل."""
    opener = urllib.request.build_opener(urllib.request.HTTPCookieProcessor(http.cookiejar.CookieJar()))
    ua = DEVICES[0][0]
    t0 = time.perf_counter()
    status, ms, size, ctype, body, err = hget(opener, url, ua, timeout=40)
    out = {"url": url, "status": status, "error": err or "", "content_type": ctype,
           "open_ms": round(ms, 1), "bytes": size, "kind": "صفحة"}
    if err:
        return out
    low = url.lower()
    if (ctype or "").startswith("video/") or low.split("?")[0].endswith(VIDEO_EXT):
        out["kind"] = "فيديو ملف مباشر"
        out["play_ms"] = round(ms, 1)          # أول بايت اتقرأ = بداية التشغيل
        out["note"] = "الزمن ده لحد ما الملف بدأ ينزل. التشغيل الفعلي بيعتمد على سرعة النت عند المشاهد."
        return out
    if "html" in (ctype or ""):
        p = PageParser()
        try:
            p.feed(body.decode("utf-8", "ignore"))
        except Exception:
            pass
        assets = []
        for a in p.assets:
            u = urldefrag(urljoin(url, a.strip()))[0]
            if same_site(url, u):
                assets.append(u)
        assets = list(dict.fromkeys(assets))[:40]
        total = size
        slowest = {"url": "", "ms": 0.0}
        heaviest = {"url": "", "bytes": 0}
        with ThreadPoolExecutor(max_workers=8) as ex:
            futs = {ex.submit(hget, opener, u, ua, 20): u for u in assets}
            for f, u in futs.items():
                try:
                    s2, m2, z2, c2, b2, e2 = f.result(timeout=30)
                except Exception:
                    continue
                if e2:
                    continue
                total += z2
                if m2 > slowest["ms"]:
                    slowest = {"url": u, "ms": round(m2, 1)}
                if z2 > heaviest["bytes"]:
                    heaviest = {"url": u, "bytes": z2}
        out["assets"] = len(assets)
        out["total_bytes"] = total
        out["full_ms"] = round((time.perf_counter() - t0) * 1000.0, 1)
        out["slowest_asset"] = slowest
        out["heaviest_asset"] = heaviest
        out["note"] = "لو اللينك صفحة فيها فيديو جوه مشغل (تيك توك/فيسبوك/يوتيوب) مش بنقيس زمن تشغيل الفيديو نفسه."
    else:
        out["note"] = "ملف مباشر - الزمن لحد ما نزل."
    return out


# ---------- التخزين: Cloudflare KV عن طريق hub، وملف محلي كاحتياطي ----------
HUB = (os.environ.get("ZAHMA_HUB") or "").rstrip("/")
HUB_KEY = (os.environ.get("ZAHMA_HUB_KEY") or "").strip()
ACCESS_KEY = (os.environ.get("ZAHMA_ACCESS_KEY") or "").strip()
TG_TOKEN = (os.environ.get("ZAHMA_TG_TOKEN") or "").strip()
TG_CHAT = (os.environ.get("ZAHMA_TG_CHAT") or "").strip()
SLOTS = {"history.json": "hist", "schedule.json": "sched", "sites.json": "sites",
         "security.json": "seclist", "audit.json": "audits"}
_MEM = {}
_MEM_LOCK = threading.Lock()
_LAST_ERR = {"put": "", "get": ""}
UA_APP = "AuraZahma/2.2"


def _slot(p):
    return SLOTS.get(os.path.basename(p), os.path.basename(p))


def _hub_get(force=False):
    if not HUB:
        return None
    req = urllib.request.Request(HUB + "/state", headers={"x-zahma-key": HUB_KEY,
                                                          "User-Agent": UA_APP, "Accept": "application/json"})
    try:
        with urllib.request.urlopen(req, timeout=8) as r:
            data = json.loads(r.read().decode("utf-8") or "{}")
    except Exception as e:
        _LAST_ERR["get"] = type(e).__name__ + ": " + str(e)[:160]
        raise
    return data if isinstance(data, dict) else {}


def _hub_put(payload):
    if not HUB:
        return False
    body = json.dumps(payload, ensure_ascii=False).encode("utf-8")
    req = urllib.request.Request(HUB + "/state", data=body, method="POST",
                                 headers={"x-zahma-key": HUB_KEY, "User-Agent": UA_APP,
                                          "Accept": "application/json",
                                          "Content-Type": "application/json"})
    try:
        with urllib.request.urlopen(req, timeout=8) as r:
            return r.status == 200
    except Exception as e:
        _LAST_ERR["put"] = type(e).__name__ + ": " + str(e)[:160]
        raise


BASE = os.path.dirname(os.path.abspath(__file__))
HIST = os.path.join(BASE, "history.json")
SCHED = os.path.join(BASE, "schedule.json")
SITES = os.path.join(BASE, "sites.json")
SECF = os.path.join(BASE, "security.json")
AUDF = os.path.join(BASE, "audit.json")
SCHED_DEFAULT = {"enabled": False, "days": 1, "time": "21:00", "url": "",
                 "visitors": 100, "duration": 60, "concurrency": 100,
                 "tz_offset_min": 120, "next_run": 0, "last_run": 0,
                 "plan_enabled": False, "plan": [], "plan_last": "",
                 "weekly": [], "kbps": 0, "mix_devices": True, "clicks": True}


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
    """أقرب معاد من الجدول اليومي أو الأسبوعي."""
    now = now or time.time()
    off = int(cfg.get("tz_offset_min", 120)) * 60
    best = 0
    if cfg.get("enabled") and cfg.get("url"):
        days = max(1, int(cfg.get("days", 1)))
        try:
            hh, mm = [int(x) for x in str(cfg.get("time", "21:00")).split(":")[:2]]
        except Exception:
            hh, mm = 21, 0
        lt = time.gmtime(now + off)
        day_start = (now + off) - (lt.tm_hour * 3600 + lt.tm_min * 60 + lt.tm_sec)
        target = day_start + hh * 3600 + mm * 60
        if target <= now + 30:
            target += days * 86400
        best = int(target - off)
    weekly = cfg.get("weekly") or []
    if isinstance(weekly, list):
        for w in weekly:
            try:
                if not w.get("on"):
                    continue
                hh, mm = [int(x) for x in str(w.get("time", "21:00")).split(":")[:2]]
                wd = int(w.get("d", 0)) % 7
            except Exception:
                continue
            lt = time.gmtime(now + off)
            day_start = (now + off) - (lt.tm_hour * 3600 + lt.tm_min * 60 + lt.tm_sec)
            cur_wd = (lt.tm_wday + 1) % 7          # 0 = الأحد
            for k in range(0, 8):
                cand_day = day_start + k * 86400
                cand = cand_day + hh * 3600 + mm * 60
                cw = (cur_wd + k) % 7
                if cw != wd:
                    continue
                if cand > now + 30:
                    t = int(cand - off)
                    best = t if (not best or t < best) else best
                    break
    return best


def upcoming_wakes(cfg, now=None, count=8):
    now = now or time.time()
    out = []
    try:
        nr = int(sched_next(cfg, now) or 0)
        if nr > now:
            out.append(nr)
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


def weekly_visitors(cfg, now=None):
    """عدد الزوار المجدولين للساعة الحالية من الجدول الأسبوعي (0 لو مفيش)."""
    now = now or time.time()
    off = int(cfg.get("tz_offset_min", 120)) * 60
    lt = time.gmtime(now + off)
    cur_wd = (lt.tm_wday + 1) % 7
    for w in cfg.get("weekly") or []:
        try:
            if not w.get("on") or int(w.get("d", -1)) % 7 != cur_wd:
                continue
            hh, mm = [int(x) for x in str(w.get("time", "21:00")).split(":")[:2]]
        except Exception:
            continue
        if lt.tm_hour == hh and lt.tm_min >= mm and lt.tm_min < mm + 10:
            return int(w.get("visitors", 0) or 0), "%04d-%02d-%02dT%02d%02d" % (
                lt.tm_year, lt.tm_mon, lt.tm_mday, lt.tm_hour, mm)
    return 0, ""


def notify_run(s):
    """إشعار تليجرام لما الاختبار يخلص أو الموقع يقع."""
    if not (TG_TOKEN and TG_CHAT):
        return False
    bad = s.get("errors", 0) > 0 and s.get("errors", 0) > 0.05 * max(1, s.get("requests", 1))
    head = "Aura Zahma: " + ("الموقع وقع" if bad else "الاختبار خلص")
    txt = "%s\n%s\nدرجة %s/١٠٠ • %s طلب • أخطاء %s • متوسط %s م.ث • أبطأ %s م.ث" % (
        head, s.get("url", ""), s.get("score", 0), fmt(s.get("requests", 0)),
        fmt(s.get("errors", 0)), s.get("avg_ms", 0), s.get("slowest_ms", 0))
    if s.get("stop_reason"):
        txt += "\n" + s["stop_reason"]
    try:
        data = json.dumps({"chat_id": TG_CHAT, "text": txt}).encode("utf-8")
        req = urllib.request.Request("https://api.telegram.org/bot" + TG_TOKEN + "/sendMessage",
                                     data=data, method="POST",
                                     headers={"Content-Type": "application/json", "User-Agent": UA_APP})
        with urllib.request.urlopen(req, timeout=15) as r:
            return r.status == 200
    except Exception:
        return False


def sched_loop():
    time.sleep(3)
    while True:
        try:
            cfg = load_json(SCHED, dict(SCHED_DEFAULT))
            now = time.time()
            cur = CURRENT.get("run")
            busy = bool(cur and cur.state == "running")
            if cfg.get("enabled") and cfg.get("url"):
                nr = float(cfg.get("next_run") or 0)
                if not nr:
                    cfg["next_run"] = sched_next(cfg, now)
                    save_json(SCHED, cfg)
                elif now >= nr and not busy:
                    start_run({"url": cfg.get("url"), "visitors": cfg.get("visitors"),
                               "duration": cfg.get("duration"), "concurrency": cfg.get("concurrency"),
                               "trigger": "scheduled", "kbps": cfg.get("kbps"),
                               "mix_devices": cfg.get("mix_devices", True), "clicks": cfg.get("clicks", True)})
                    cfg["last_run"] = int(now)
                    cfg["next_run"] = sched_next(cfg, now + 60)
                    save_json(SCHED, cfg)
            # الجدول الأسبوعي
            if cfg.get("url") and isinstance(cfg.get("weekly"), list):
                want, key = weekly_visitors(cfg, now)
                if want > 0 and cfg.get("weekly_last") != key and not busy:
                    start_run({"url": cfg.get("url"), "visitors": want,
                               "duration": min(3600, int(cfg.get("duration") or 60)),
                               "concurrency": cfg.get("concurrency"), "trigger": "weekly",
                               "kbps": cfg.get("kbps"), "mix_devices": cfg.get("mix_devices", True),
                               "clicks": cfg.get("clicks", True)})
                    cfg["weekly_last"] = key
                    cfg["last_run"] = int(now)
                    save_json(SCHED, cfg)
            # الخطة بالساعات
            if cfg.get("plan_enabled") and isinstance(cfg.get("plan"), list) and cfg.get("url"):
                off = int(cfg.get("tz_offset_min", 120)) * 60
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
                        if remaining >= 60 and not busy:
                            start_run({"url": cfg.get("url"), "visitors": want,
                                       "duration": remaining, "concurrency": cfg.get("concurrency"),
                                       "trigger": "plan", "kbps": cfg.get("kbps"),
                                       "mix_devices": cfg.get("mix_devices", True), "clicks": cfg.get("clicks", True),
                                       "ramp": cfg.get("ramp") or "steady", "thr_p95": cfg.get("thr_p95") or 0,
                                       "thr_err": cfg.get("thr_err") or 0})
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


CURRENT = {"run": None}
RUNS = {}


def validate_url(url):
    """تحذير قبل البدء لو اللينك غلط أو الموقع مش شغال."""
    u = (url or "").strip()
    if not u:
        return False, "اكتب لينك الموقع"
    if not u.startswith(("http://", "https://")):
        u = "https://" + u.lstrip("/")
    sp = urlsplit(u)
    if not sp.netloc or "." not in sp.netloc:
        return False, "اللينك مش صحيح - لازم يبقى زي https://example.com"
    try:
        opener = urllib.request.build_opener(urllib.request.HTTPCookieProcessor(http.cookiejar.CookieJar()))
        status, ms, size, ctype, body, err = hget(opener, u, DEVICES[0][0], timeout=15)
    except Exception as e:
        return False, "مش قادر أوصل للموقع: " + str(e)[:80]
    if err:
        return False, "الموقع مش بيرد: " + err[:90]
    if status >= 400:
        return False, "الموقع رد بكود %s - اتأكد من اللينك" % status
    return True, "الموقع شغال (رد في %.0f م.ث)" % ms


def start_run(cfg):
    url = (cfg.get("url") or "").strip()
    if not url.startswith(("http://", "https://")):
        url = "https://" + url.lstrip("/")
    if urlsplit(url).netloc == "":
        return {"error": "اللينك مش صحيح"}
    if cfg.get("check", True):
        ok, msg = validate_url(url)
        if not ok:
            return {"error": msg}
    opts = {"mix_devices": cfg.get("mix_devices", True), "kbps": cfg.get("kbps") or 0,
            "clicks": cfg.get("clicks", True), "targets": cfg.get("targets") or [],
            "assets": cfg.get("assets") or [], "ramp": cfg.get("ramp") or "steady",
            "thr_p95": cfg.get("thr_p95") or 0, "thr_err": cfg.get("thr_err") or 0}
    r = Run(url, cfg.get("visitors") or 100, cfg.get("duration") or 60, cfg.get("concurrency") or 0,
            trigger=cfg.get("trigger") or "manual", opts=opts)
    RUNS[r.id] = r
    CURRENT["run"] = r
    threading.Thread(target=r.go, daemon=True).start()
    return {"id": r.id, "score_pending": True}


def fmt(n):
    try:
        return "{:,}".format(int(n))
    except Exception:
        return str(n)


def ms(v):
    v = float(v or 0)
    return ("%.2f ث" % (v / 1000.0)) if v >= 1000 else ("%d م.ث" % round(v))


def esc(s):
    return str(s).replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


def pdf_report(s, prev=None):
    """تقرير PDF عربي."""
    try:
        from reportlab.pdfgen import canvas
        from reportlab.lib.pagesizes import A4
        from reportlab.pdfbase import pdfmetrics
        from reportlab.pdfbase.ttfonts import TTFont
    except Exception:
        return None
    try:
        import arabic_reshaper
        from bidi.algorithm import get_display
        def ar(t):
            return get_display(arabic_reshaper.reshape(str(t)))
    except Exception:
        def ar(t):
            return str(t)
    font_path = os.path.join(BASE, "font.ttf")
    if not os.path.exists(font_path):
        font_path = "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf"
    try:
        pdfmetrics.registerFont(TTFont("ZahmaFont", font_path))
        font = "ZahmaFont"
    except Exception:
        font = "Helvetica"
    buf = io.BytesIO()
    W, H = A4
    c = canvas.Canvas(buf, pagesize=A4)
    y = H - 60
    c.setFont(font, 20)
    c.drawRightString(W - 40, y, ar("Aura Zahma - تقرير اختبار"))
    y -= 26
    c.setFont(font, 10)
    c.drawRightString(W - 40, y, ar(s.get("url", "")))
    y -= 16
    c.drawRightString(W - 40, y, ar(time.strftime("%Y-%m-%d %H:%M", time.localtime(s.get("ts") or time.time()))))
    y -= 30
    rows = [
        ("الدرجة", "%s / 100" % s.get("score", 0)),
        ("الزوار", fmt(s.get("visitors_done", 0)) + " من " + fmt(s.get("visitors", 0))),
        ("الطلبات", fmt(s.get("requests", 0))),
        ("الأخطاء", fmt(s.get("errors", 0))),
        ("متوسط الرد", ms(s.get("avg_ms", 0))),
        ("أبطأ رد", ms(s.get("slowest_ms", 0))),
        ("٩٥٪ من الردود", ms(s.get("p95", 0))),
        ("أول بايت (TTFB)", ms(s.get("ttfb_avg", 0))),
        ("زمن التحميل الكامل (متوسط)", ms(s.get("full_avg_ms", 0))),
        ("طلبات في الثانية", str(s.get("rps", 0))),
        ("حجم التحميل", "%.1f م.ب" % ((s.get("bytes") or 0) / 1048576.0)),
        ("المدة", str(s.get("elapsed", 0)) + " ث"),
    ]
    for k, v in rows:
        c.setFont(font, 12)
        c.drawRightString(W - 40, y, ar(k))
        c.setFont(font, 12)
        c.drawString(40, y, str(v))
        y -= 22
    _th = s.get("thresholds") or {}
    if _th.get("checks"):
        c.setFont(font, 11)
        c.drawRightString(W - 40, y, ar("عدّى العتبة" if _th.get("passed") else "فشل العتبة"))
        y -= 16
    y -= 8
    c.setFont(font, 13)
    c.drawRightString(W - 40, y, ar("أبطأ ٥ صفحات"))
    y -= 18
    c.setFont(font, 10)
    for p in (s.get("slowest_pages") or [])[:5]:
        c.drawRightString(W - 40, y, ar(str(p.get("url", ""))[:70] + "  -  " + ms(p.get("ms", 0))))
        y -= 16
    y -= 10
    hv = s.get("heaviest") or {}
    if hv.get("url"):
        c.setFont(font, 13)
        c.drawRightString(W - 40, y, ar("أثقل ملف"))
        y -= 18
        c.setFont(font, 10)
        c.drawRightString(W - 40, y, ar(str(hv.get("url"))[:70]))
        y -= 16
        c.drawRightString(W - 40, y, ar("%.2f م.ب في %s" % ((hv.get("bytes") or 0) / 1048576.0, ms(hv.get("ms", 0)))))
        y -= 22
    if prev:
        c.setFont(font, 12)
        d = (s.get("avg_ms") or 0) - (prev.get("avg_ms") or 0)
        c.drawRightString(W - 40, y, ar("مقارنة باللي قبله: %s%s م.ث في المتوسط" % ("+" if d >= 0 else "", round(d, 1))))
        y -= 18
    c.setFont(font, 9)
    c.drawRightString(W - 40, 40, ar("اتعمل بـ Aura Zahma"))
    c.showPage()
    c.save()
    return buf.getvalue()


def history_csv():
    h = load_json(HIST, [])
    if not isinstance(h, list):
        h = []
    out = io.StringIO()
    w = csv.writer(out)
    w.writerow(["time", "url", "visitors", "visitors_done", "requests", "errors", "avg_ms",
                "p95_ms", "slowest_ms", "full_avg_ms", "rps", "score", "trigger", "state"])
    for r in h:
        w.writerow([time.strftime("%Y-%m-%d %H:%M", time.localtime(r.get("ts") or 0)), r.get("url", ""),
                    r.get("visitors", 0), r.get("visitors_done", 0), r.get("requests", 0),
                    r.get("errors", 0), r.get("avg_ms", 0), r.get("p95", 0), r.get("slowest_ms", 0),
                    r.get("full_avg_ms", 0), r.get("rps", 0), r.get("score", ""),
                    r.get("trigger", ""), r.get("state", "")])
    return "\ufeff" + out.getvalue()


def compare_last():
    """مقارنة آخر اختبار باللي قبله في رقم واحد."""
    h = load_json(HIST, [])
    if not isinstance(h, list) or len(h) < 2:
        return {"ok": False}
    a, b = h[-1], h[-2]
    if a.get("url") != b.get("url"):
        return {"ok": False}
    d = (a.get("avg_ms") or 0) - (b.get("avg_ms") or 0)
    base = b.get("avg_ms") or 1
    pctv = round(100.0 * d / base, 1)
    return {"ok": True, "delta_ms": round(d, 1), "pct": pctv,
            "score_now": a.get("score"), "score_before": b.get("score"),
            "ts": a.get("ts"), "url": a.get("url"),
            "better": d < 0}


def last7(url=""):
    h = load_json(HIST, [])
    if not isinstance(h, list):
        return []
    rows = [r for r in h if (not url or r.get("url") == url)]
    return rows[-7:]


# ---------- فحص الأمان (سلبي: قراءة فقط، مفيش حقن ولا تخمين) ----------
SEC_UA = "AuraZahma-Security/3.1 (+https://zahma.onrender.com)"
SEC_PATHS = [("/.env", "ملف متغيرات البيئة"), ("/.git/config", "إعدادات جت"),
             ("/backup", "نسخة احتياطية"), ("/admin", "لوحة إدارة"),
             ("/wp-admin", "لوحة ووردبريس"), ("/package.json", "ملف حزم المشروع"),
             ("/server-status", "صفحة حالة السيرفر")]
SEC_SIGS = [
    (re.compile(rb"DB_PASSWORD|APP_KEY|SECRET_KEY|DATABASE_URL|AWS_SECRET|API_KEY"), "متغيرات بيئة أو مفاتيح"),
    (re.compile(rb"\[core\]|\[remote "), "ملف إعدادات جت"),
    (re.compile(rb"Index of /|Directory listing for"), "سرد مجلدات"),
    (re.compile(rb'"dependencies"\s*:'), "ملف حزم مشروع"),
    (re.compile(rb"Apache Server Status|Server Status"), "صفحة حالة السيرفر"),
]
SEC_ERR_SIGS = [
    (re.compile(rb"Traceback \(most recent call last\)"), "أثر أخطاء بايثون"),
    (re.compile(rb"Fatal error:|Warning: mysqli|SQLSTATE"), "أخطاء قاعدة بيانات"),
    (re.compile(rb"at System\.|Microsoft \.NET"), "أثر أخطاء .NET"),
    (re.compile(rb"<b>Notice</b>:|<b>Warning</b>:"), "تحذيرات ظاهرة في الصفحة"),
]
SEC_W = {"header": 5.0, "cookie": 6.0, "path": 25.0, "pathsoft": 6.0, "http": 15.0,
         "hsts": 8.0, "tls": 10.0, "cert": 15.0, "certexp": 6.0, "info": 4.0}
SEC_HEADERS = [
    ("csp", "content-security-policy", "CSP (سياسة المحتوى)",
     "بتمنع أي سكربت غريب إنه يتشغّل جوه صفحتك، وهي أقوى حماية من ثغرات XSS.",
     "ضيف هيدر Content-Security-Policy بالقيمة: default-src 'self'; object-src 'none'; frame-ancestors 'none' — وبعدها ظبّطها على اللي موقعك محتاجه.",
     "https://developer.mozilla.org/en-US/docs/Web/HTTP/Reference/Headers/Content-Security-Policy"),
    ("hsts", "strict-transport-security", "HSTS (إجبار HTTPS)",
     "بتقول للمتصفح: متكلمنيش غير على HTTPS لمدة معينة، فمفيش حد يقدر ينزّل اتصالك لـhttp.",
     "ضيف Strict-Transport-Security: max-age=31536000; includeSubDomains — بس بعد ما تتأكد إن HTTPS شغال على كل الصفحات.",
     "https://developer.mozilla.org/en-US/docs/Web/HTTP/Reference/Headers/Strict-Transport-Security"),
    ("xfo", "x-frame-options", "X-Frame-Options",
     "بتمنع حد إنه يحط موقعك جوه إطار في موقعه ويخدع زوارك (clickjacking).",
     "ضيف X-Frame-Options: SAMEORIGIN (أو DENY لو مش بتستخدم إطارات).",
     "https://developer.mozilla.org/en-US/docs/Web/HTTP/Reference/Headers/X-Frame-Options"),
    ("xcto", "x-content-type-options", "X-Content-Type-Options",
     "بتمنع المتصفح إنه يخمّن نوع الملف، وهي مدخل شائع لتنفيذ سكربت من ملف مرفوع.",
     "ضيف X-Content-Type-Options: nosniff.",
     "https://developer.mozilla.org/en-US/docs/Web/HTTP/Reference/Headers/X-Content-Type-Options"),
    ("referrer", "referrer-policy", "Referrer-Policy",
     "بتحدد إيه اللي بيتسرّب من لينك صفحتك للمواقع التانية اللي بتفتحها.",
     "ضيف Referrer-Policy: strict-origin-when-cross-origin.",
     "https://developer.mozilla.org/en-US/docs/Web/HTTP/Reference/Headers/Referrer-Policy"),
    ("perm", "permissions-policy", "Permissions-Policy",
     "بتقفل صلاحيات المتصفح الحساسة (كاميرا، ميكروفون، موقع) على صفحتك.",
     "ضيف Permissions-Policy: camera=(), microphone=(), geolocation=().",
     "https://developer.mozilla.org/en-US/docs/Web/HTTP/Reference/Headers/Permissions-Policy"),
]


class _NoRedir(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def _sec_get(url, timeout=8, follow=True, limit=8192):
    """طلب قراءة واحد بس، بيرجّع (status, headers, body, err, ms)."""
    handlers = [urllib.request.HTTPSHandler()]
    if not follow:
        handlers.append(_NoRedir())
    opener = urllib.request.build_opener(*handlers)
    req = urllib.request.Request(url, method="GET", headers={
        "User-Agent": SEC_UA, "Accept": "*/*", "Accept-Encoding": "identity"})
    t0 = time.perf_counter()
    try:
        with opener.open(req, timeout=timeout) as r:
            data = r.read(limit)
            return r.status, list(r.headers.items()), data, None, (time.perf_counter() - t0) * 1000.0
    except urllib.error.HTTPError as e:
        try:
            data = e.read(limit)
        except Exception:
            data = b""
        return e.code, (list(e.headers.items()) if e.headers else []), data, None, (time.perf_counter() - t0) * 1000.0
    except Exception as e:
        return 0, [], b"", type(e).__name__ + ": " + str(e)[:120], (time.perf_counter() - t0) * 1000.0


def _sec_tls(host, port=443):
    """إصدار TLS والشهادة. المصافحة بس، مفيش أي بيانات بتتبعت."""
    T = 5
    out = {"version": "", "days_left": None, "valid": True, "legacy": False, "err": ""}
    ctx = ssl.create_default_context()
    try:
        with socket.create_connection((host, port), timeout=T) as raw:
            with ctx.wrap_socket(raw, server_hostname=host) as ss:
                out["version"] = ss.version() or ""
                cert = ss.getpeercert() or {}
                na = cert.get("notAfter")
                if na:
                    try:
                        tm = time.strptime(na, "%b %d %H:%M:%S %Y %Z")
                        out["days_left"] = int((calendar.timegm(tm) - time.time()) / 86400.0)
                    except Exception:
                        pass
    except ssl.SSLCertVerificationError as e:
        out["valid"] = False
        out["err"] = str(e)[:160]
        try:
            c2 = ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT)
            c2.check_hostname = False
            c2.verify_mode = ssl.CERT_NONE
            with socket.create_connection((host, port), timeout=T) as raw:
                with c2.wrap_socket(raw, server_hostname=host) as ss:
                    out["version"] = ss.version() or ""
        except Exception:
            pass
    except Exception as e:
        out["err"] = type(e).__name__ + ": " + str(e)[:120]
    for ver in (ssl.TLSVersion.TLSv1, ssl.TLSVersion.TLSv1_1):
        try:
            c3 = ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT)
            c3.check_hostname = False
            c3.verify_mode = ssl.CERT_NONE
            c3.minimum_version = ver
            c3.maximum_version = ver
            try:
                c3.set_ciphers("DEFAULT:@SECLEVEL=0")
            except Exception:
                pass
            with socket.create_connection((host, port), timeout=T) as raw:
                with c3.wrap_socket(raw, server_hostname=host):
                    out["legacy"] = True
                    break
        except Exception:
            continue
    return out


def _sec_cookies(headers):
    out = []
    for k, v in headers:
        if k.lower() != "set-cookie":
            continue
        parts = [p.strip() for p in v.split(";") if p.strip()]
        if not parts or "=" not in parts[0]:
            continue
        name = parts[0].split("=", 1)[0].strip()
        flags = [p.lower() for p in parts[1:]]
        out.append({"name": name,
                    "secure": any(f == "secure" for f in flags),
                    "httponly": any(f == "httponly" for f in flags),
                    "samesite": next((p.split("=", 1)[1] for p in flags if p.startswith("samesite=")), "")})
    return out


def security_scan(url):
    """فحص إعدادات أمان: هيدرز، HTTPS، TLS، شهادة، كوكيز، مسارات مكشوفة، تسريب معلومات."""
    u = (url or "").strip()
    if not u.startswith(("http://", "https://")):
        u = "https://" + u.lstrip("/")
    sp = urlsplit(u)
    host = sp.hostname or ""
    if not host or "." not in host:
        return {"error": "اللينك مش صحيح - لازم يبقى زي https://example.com"}
    base = sp.scheme + "://" + sp.netloc
    findings = []
    nreq = {"n": 0}

    def add(fid, sev, title, meaning, fix, ref=""):
        findings.append({"id": fid, "sev": sev, "title": title, "meaning": meaning, "fix": fix, "ref": ref})

    status, headers, body, err, ms = _sec_get(base + "/")
    nreq["n"] += 1
    if err or not status:
        return {"error": "مش قادر أوصل للموقع: " + (err or "مفيش رد")}
    hd = {}
    for k, v in headers:
        kl = k.lower()
        hd[kl] = (hd.get(kl, "") + (", " if kl in hd else "") + v)

    for hid, hname, label, meaning, fix, ref in SEC_HEADERS:
        val = hd.get(hname, "")
        if not val:
            add("header:" + hid, "warn", "ناقص: " + label, meaning, fix, ref)
        elif hid == "csp":
            _dirs = {}
            for _part in val.split(";"):
                _bits = _part.strip().split()
                if _bits:
                    _dirs[_bits[0].lower()] = " ".join(_bits[1:]).lower()
            _scripts = _dirs.get("script-src", _dirs.get("default-src", ""))
            if "unsafe-inline" in _scripts:
                add("header:csp-weak", "warn", "CSP موجودة بس ضعيفة",
                    "سكربتات الصفحة نفسها مسموحة (unsafe-inline في script-src)، وده بيلغي أغلب الحماية من XSS.",
                    "شيل 'unsafe-inline' من script-src واستخدم nonce أو hash للسكربتات اللي محتاجها.", ref)
            else:
                add("header:csp:ok", "ok", "تمام: " + label, "", "")
        elif hid == "hsts":
            m = re.search(r"max-age\s*=\s*(\d+)", val)
            age = int(m.group(1)) if m else 0
            if age < 15552000:
                add("header:hsts-weak", "warn", "HSTS مدة قصيرة",
                    "max-age الحالي %s ثانية، وأقل من ٦ شهور مش كفاية." % age,
                    "زوّد max-age لـ31536000 (سنة) وضيف includeSubDomains.", ref)
            else:
                add("header:hsts:ok", "ok", "تمام: " + label, "", "")
        elif hid == "xfo":
            if val.strip().upper() not in ("DENY", "SAMEORIGIN"):
                add("header:xfo-weak", "warn", "X-Frame-Options بقيمة غريبة",
                    "القيمة الحالية %s مش من القيم الموصى بها." % val[:40],
                    "خليها SAMEORIGIN أو DENY.", ref)
            else:
                add("header:xfo:ok", "ok", "تمام: " + label, "", "")
        elif hid == "referrer":
            if "unsafe-url" in val.lower():
                add("header:referrer-weak", "warn", "Referrer-Policy مكشوفة",
                    "unsafe-url بتبعت اللينك الكامل لمواقع تانية.",
                    "خليها strict-origin-when-cross-origin.", ref)
            else:
                add("header:referrer:ok", "ok", "تمام: " + label, "", "")
        else:
            add("header:%s:ok" % hid, "ok", "تمام: " + label, "", "")

    # HTTPS
    tls = _sec_tls(host)
    if sp.scheme == "http":
        st2, h2, b2, e2, _ = _sec_get("http://" + sp.netloc + "/", follow=False, timeout=8)
        nreq["n"] += 1
        loc = ""
        for k, v in h2:
            if k.lower() == "location":
                loc = v
        if 300 <= st2 < 400 and loc.lower().startswith("https://"):
            add("http:redirect", "ok", "الموقع بيحوّل لـHTTPS", "", "")
        elif st2:
            add("http:open", "warn", "الموقع بيرد على http من غير تحويل",
                "يعني المحتوى بيتبعت مشفّر وشغال على http، وأي حد على نفس الشبكة يقدر يشوفه أو يعدّله.",
                "خلي السيرفر يحوّل أي طلب http لـhttps برد 301، وشغّل HSTS بعدها.",
                "https://developer.mozilla.org/en-US/docs/Web/HTTP/Redirections")
    if not tls["valid"]:
        add("cert:invalid", "risk", "شهادة HTTPS فيها مشكلة",
            "المتصفح مش قادر يتحقق من الشهادة: " + (tls["err"] or "غير معروفة"),
            "جدّد الشهادة من مزوّد الاستضافة أو Let's Encrypt، وتأكد إن اسم الدومين مطابق.",
            "https://letsencrypt.org/docs/")
    elif tls["days_left"] is not None and tls["days_left"] < 15:
        add("cert:expiring", "warn", "الشهادة قربت تخلص",
            "باقي لها %s يوم بس." % tls["days_left"],
            "جدّد الشهادة قبل ما تخلص، وأفضل تشغّل تجديد تلقائي.",
            "https://letsencrypt.org/docs/")
    if tls["legacy"]:
        add("tls:legacy", "warn", "لسه بيقبل TLS قديم (1.0/1.1)",
            "البروتوكولات القديمة فيها ثغرات معروفة ومفروض تتقفل.",
            "اقفل TLS 1.0 و1.1 من إعدادات السيرفر، وخلي 1.2 و1.3 بس.",
            "https://developer.mozilla.org/en-US/docs/Web/Security/Transport_Layer_Security")
    if tls["version"]:
        add("tls:version", "ok", "إصدار TLS: " + tls["version"], "", "")

    # الكوكيز
    for c in _sec_cookies(headers):
        nm = c["name"]
        if not c["secure"]:
            add("cookie:%s:secure" % nm, "warn", "كوكي «%s» من غير Secure" % nm,
                "الكوكي بيتبعت على http كمان، فأي حد على الشبكة يقدر ياخده.",
                "ضيف Secure لكوكي %s." % nm,
                "https://developer.mozilla.org/en-US/docs/Web/HTTP/Reference/Headers/Set-Cookie")
        if not c["httponly"]:
            add("cookie:%s:httponly" % nm, "warn", "كوكي «%s» من غير HttpOnly" % nm,
                "أي سكربت في الصفحة يقدر يقرا الكوكي، وده اللي بيسرّب الجلسات في ثغرات XSS.",
                "ضيف HttpOnly لكوكي %s." % nm,
                "https://developer.mozilla.org/en-US/docs/Web/HTTP/Reference/Headers/Set-Cookie")
        if not c["samesite"]:
            add("cookie:%s:samesite" % nm, "warn", "كوكي «%s» من غير SameSite" % nm,
                "من غير SameSite، مواقع تانية تقدر تبعته مع طلباتها (CSRF).",
                "ضيف SameSite=Lax (أو Strict) لكوكي %s." % nm,
                "https://developer.mozilla.org/en-US/docs/Web/HTTP/Reference/Headers/Set-Cookie")

    # المسارات المكشوفة (٧ طلبات بالكتير، فاصل ٠.٧ ثانية)
    soft = []
    t_scan = time.time()
    for p, label in SEC_PATHS:
        if nreq["n"] >= 12 or (time.time() - t_scan) > 18:
            break
        time.sleep(0.7)
        st3, h3, b3, e3, _ = _sec_get(base + p, timeout=6, follow=False, limit=2048)
        nreq["n"] += 1
        if not st3 or st3 in (401, 403, 404, 410) or 300 <= st3 < 400:
            continue
        if st3 == 200:
            hit = next((nm for rx, nm in SEC_SIGS if rx.search(b3 or b"")), "")
            if hit:
                add("path:%s" % p, "risk", "مسار مكشوف: %s" % p,
                    "الموقع بيرجّع %s (%s) وفيه %s — ده مش المفروض يبقى متاح للعامة." % (p, label, hit),
                    "اقفل المسار ده على مستوى السيرفر (403 أو احذفه)، ولو فيه مفاتيح ظهرت غيّرها فورًا.",
                    "https://owasp.org/www-project-top-ten/")
            else:
                soft.append(p)
        elif st3 >= 500:
            add("path500:%s" % p, "warn", "خطأ سيرفر على مسار غير موجود: %s" % p,
                "رد بـ%s على مسار مش موجود — ده بيقول للمهاجم إن فيه حاجة هناك." % st3,
                "خلي أي مسار مش موجود يرد 404 ثابت من غير تفاصيل.",
                "https://owasp.org/www-project-top-ten/")

    if soft:
        add("pathsoft", "warn", "مسارات بترد 200 من غير محتوى معروف",
            "المسارات دي بترجع صفحة عادية: %s — غالبًا الموقع بيرد على أي مسار بصفحته العامة، مش ملفات حقيقية."
            % "، ".join(soft[:5]),
            "افتح المسارات دي بنفسك واتأكد؛ لو أي واحد منهم ملف حقيقي اقفله على مستوى السيرفر.",
            "https://owasp.org/www-project-top-ten/")

    # تسريب معلومات
    srv = hd.get("server", "")
    if re.search(r"\d", srv):
        add("info:server", "warn", "إصدار السيرفر ظاهر",
            "الهيدر Server بيقول «%s» — النسخة دي بتساعد اللي بيدوّر على ثغرة معروفة." % srv[:60],
            "خلي السيرفر يبعت اسم عام من غير رقم إصدار، أو شيل الهيدر.",
            "https://owasp.org/www-project-top-ten/")
    if hd.get("x-powered-by"):
        add("info:powered", "warn", "X-Powered-By ظاهر",
            "بيقول «%s» — بيكشف التقنية والإصدار." % hd["x-powered-by"][:60],
            "شيل هيدر X-Powered-By من إعدادات السيرفر أو التطبيق.", "")
    if nreq["n"] < 12:
        time.sleep(0.7)
        st4, h4, b4, e4, _ = _sec_get(base + "/zahma-check-" + uuid.uuid4().hex[:8], follow=False, timeout=6)
        nreq["n"] += 1
        for rx, nm in SEC_ERR_SIGS:
            if rx.search(b4 or b""):
                add("info:error", "warn", "صفحة الخطأ بتكشف تفاصيل",
                    "صفحة 404 فيها %s، وده بيدّي المهاجم خريطة للموقع." % nm,
                    "خلي صفحات الأخطاء رسالة عامة، وسجّل التفاصيل في اللوج بس.",
                    "https://owasp.org/www-project-top-ten/")
                break
        for cm in re.findall(rb"<!--(.{0,400}?)-->", (body or b""), re.S)[:12]:
            low = cm.lower()
            if b"/" in cm and any(w in low for w in (b"admin", b"backup", b"api", b"key", b"password", b"todo")):
                add("info:comment", "warn", "تعليق في الصفحة بيكشف مسار",
                    "في تعليق HTML فيه مسار أو كلمة حساسة، وأي حد بيفتح «مصدر الصفحة» بيشوفه.",
                    "امسح التعليقات القديمة من صفحات الإنتاج.",
                    "")
                break

    pts = 100.0
    for f in findings:
        if f["sev"] == "ok":
            continue
        key = f["id"].split(":")[0]
        if f["id"].startswith("header:csp-weak") or f["id"].startswith("header:hsts-weak"):
            key = "header"
        if f["id"].startswith("cookie:"):
            key = "cookie"
        if f["id"].startswith("path:"):
            key = "path"
        if f["id"].startswith("pathsoft:"):
            key = "pathsoft"
        if f["id"].startswith("path500:"):
            key = "pathsoft"
        if f["id"].startswith("http:"):
            key = "http"
        if f["id"].startswith("cert:invalid"):
            key = "cert"
        if f["id"].startswith("cert:expiring"):
            key = "certexp"
        if f["id"].startswith("tls:legacy"):
            key = "tls"
        if f["id"].startswith("info:"):
            key = "info"
        pts -= SEC_W.get(key, 4.0)
    pts = max(0, int(round(pts)))
    risks = [f for f in findings if f["sev"] == "risk"]
    warns = [f for f in findings if f["sev"] == "warn"]
    if risks:
        verdict = "فيه خطر"
    elif warns or pts < 85:
        verdict = "فيه ملاحظات"
    else:
        verdict = "آمن"
    steps = []
    for f in risks + warns:
        if len(steps) >= 8:
            break
        steps.append({"title": f["title"], "fix": f["fix"], "sev": f["sev"]})
    return {"ok": True, "id": uuid.uuid4().hex[:8], "ts": int(time.time()), "url": base, "host": host,
            "score": pts, "verdict": verdict, "findings": findings, "steps": steps,
            "requests": nreq["n"], "ms": round(ms, 1), "tls": tls,
            "counts": {"risk": len(risks), "warn": len(warns),
                       "ok": len([f for f in findings if f["sev"] == "ok"])},
            "note": "فحص إعدادات أمان (قراءة فقط) — مش اختبار اختراق: مفيش فحص XSS ولا SQLi ولا تجريب كلمات سر."}


SEC_NAMES = {"risk": "خطر", "warn": "ملاحظة", "ok": "تمام"}


def security_csv():
    lst = load_json(SECF, [])
    if not isinstance(lst, list):
        lst = []
    out = io.StringIO()
    w = csv.writer(out)
    w.writerow(["time", "url", "score", "verdict", "risk", "warn", "requests",
                "tls", "cert_days_left", "findings", "steps"])
    for r in lst:
        c = r.get("counts") or {}
        t = r.get("tls") or {}
        w.writerow([time.strftime("%Y-%m-%d %H:%M", time.localtime(r.get("ts") or 0)), r.get("url", ""),
                    r.get("score", ""), r.get("verdict", ""), c.get("risk", 0), c.get("warn", 0),
                    r.get("requests", 0), t.get("version", ""),
                    "" if t.get("days_left") is None else t.get("days_left"),
                    " | ".join((f.get("title") or "") for f in (r.get("findings") or []) if f.get("sev") != "ok"),
                    " | ".join((s.get("fix") or "") for s in (r.get("steps") or []))])
    return "\ufeff" + out.getvalue()


def _pdf_font():
    try:
        from reportlab.pdfbase import pdfmetrics
        from reportlab.pdfbase.ttfonts import TTFont
    except Exception:
        return None, "Helvetica", None
    font_path = os.path.join(BASE, "font.ttf")
    if not os.path.exists(font_path):
        font_path = "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf"
    try:
        pdfmetrics.registerFont(TTFont("ZahmaFont", font_path))
        return font_path, "ZahmaFont", True
    except Exception:
        return None, "Helvetica", False


def _ar_func():
    try:
        import arabic_reshaper
        from bidi.algorithm import get_display

        def ar(t):
            return get_display(arabic_reshaper.reshape(str(t)))
        return ar
    except Exception:
        def ar(t):
            return str(t)
        return ar


def sec_pdf(r):
    """تقرير أمان PDF."""
    try:
        from reportlab.pdfgen import canvas
        from reportlab.lib.pagesizes import A4
    except Exception:
        return None
    _fp, font, _ok = _pdf_font()
    ar = _ar_func()
    buf = io.BytesIO()
    W, H = A4
    c = canvas.Canvas(buf, pagesize=A4)
    y = H - 60
    c.setFont(font, 20)
    c.drawRightString(W - 40, y, ar("Aura Zahma - تقرير أمان"))
    y -= 24
    c.setFont(font, 10)
    c.drawRightString(W - 40, y, ar(str(r.get("url", ""))[:80]))
    y -= 14
    c.drawRightString(W - 40, y, ar(time.strftime("%Y-%m-%d %H:%M", time.localtime(r.get("ts") or time.time()))))
    y -= 26
    cnt = r.get("counts") or {}
    c.setFont(font, 26)
    c.drawRightString(W - 40, y, ar("%s / 100" % r.get("score", 0)))
    y -= 22
    c.setFont(font, 14)
    c.drawRightString(W - 40, y, ar(str(r.get("verdict", ""))))
    y -= 18
    c.setFont(font, 10)
    xx = W - 40
    for _lb, _vl in (("خطر", cnt.get("risk", 0)), ("ملاحظات", cnt.get("warn", 0)), ("تمام", cnt.get("ok", 0))):
        _t = ar(_lb)
        c.drawRightString(xx, y, _t)
        xx -= c.stringWidth(_t, font, 10) + 6
        c.drawRightString(xx, y, str(_vl))
        xx -= c.stringWidth(str(_vl), font, 10) + 20
    y -= 26

    def block(title, lines, size=10, lead=15):
        nonlocal y
        if y < 90:
            c.showPage()
            y = H - 60
        c.setFont(font, 13)
        c.drawRightString(W - 40, y, ar(title))
        y -= 18
        c.setFont(font, size)
        for ln in lines:
            if y < 70:
                c.showPage()
                y = H - 60
                c.setFont(font, size)
            c.drawRightString(W - 40, y, ar(ln[:110]))
            y -= lead
        y -= 8

    steps = r.get("steps") or []
    if steps:
        _ard = str.maketrans("0123456789", "٠١٢٣٤٥٦٧٨٩")
        block("خطوات النهاردة - بالترتيب",
              [str(i + 1).translate(_ard) + ". " + s.get("fix", "")[:100] for i, s in enumerate(steps)])
    for sev, label in (("risk", "خطر"), ("warn", "ملاحظات")):
        items = [f for f in (r.get("findings") or []) if f.get("sev") == sev]
        if not items:
            continue
        lines = []
        for f in items[:14]:
            lines.append("• " + str(f.get("title", "")))
            if f.get("meaning"):
                lines.append("   " + str(f.get("meaning"))[:100])
        block(label, lines)
    block("حدود الفحص", [str(r.get("note", ""))[:110],
                        "الطلبات اللي اتبعتت: %s" % r.get("requests", 0),
                        "إصدار TLS: %s" % ((r.get("tls") or {}).get("version") or "غير معروف")])
    c.setFont(font, 9)
    c.drawRightString(W - 40, 40, ar("اتعمل بـ Aura Zahma"))
    c.showPage()
    c.save()
    return buf.getvalue()


def render_security(r):
    cnt = r.get("counts") or {}
    tls = r.get("tls") or {}
    sev_color = {"risk": "#b91c1c", "warn": "#92400e", "ok": "#0f766e"}
    steps = "".join('<div style="display:flex;gap:10px;padding:9px 0;border-bottom:1px solid #eef3f5">'
                    '<b style="color:#b91c1c;min-width:18px">%d</b><div>%s</div></div>'
                    % (i + 1, esc(s.get("fix", ""))) for i, s in enumerate(r.get("steps") or [])) or \
        '<div style="color:#0f766e">مفيش حاجة مستعجلة — كل الفحوصات عدّت.</div>'
    def cards(sev):
        out = []
        for f in (r.get("findings") or []):
            if f.get("sev") != sev:
                continue
            ref = (' <a href="%s" target="_blank" rel="noopener">المرجع</a>' % esc(f["ref"])) if f.get("ref") else ""
            out.append('<div style="padding:10px 0;border-bottom:1px solid #eef3f5">'
                       '<b style="color:%s">%s</b>'
                       '<div style="color:#334155;margin-top:3px">%s</div>'
                       '<div style="margin-top:4px"><b>الإصلاح:</b> %s%s</div></div>'
                       % (sev_color.get(sev, "#334155"), esc(f.get("title", "")),
                          esc(f.get("meaning", "")), esc(f.get("fix", "")), ref))
        return "".join(out)
    body = ""
    if (cnt.get("risk") or 0) > 0:
        body += '<div class="card"><h2 style="color:#b91c1c">خطر (%s)</h2>%s</div>' % (cnt.get("risk"), cards("risk"))
    if (cnt.get("warn") or 0) > 0:
        body += '<div class="card"><h2>ملاحظات (%s)</h2>%s</div>' % (cnt.get("warn"), cards("warn"))
    if (cnt.get("ok") or 0) > 0:
        body += '<div class="card"><h2>تمام (%s)</h2>%s</div>' % (cnt.get("ok"), cards("ok"))
    return """<!doctype html><html lang="ar" dir="rtl"><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1"><title>تقرير أمان - Aura Zahma</title>
<style>%s</style><div class="wrap">
<h1>تقرير أمان</h1><div class="sub" dir="ltr" style="text-align:right">%s</div>
<div class="card"><div class="big">%s<span style="font-size:16px;color:#5b7078"> / ١٠٠</span></div>
<div><b>%s</b> • خطر %s • ملاحظات %s • تمام %s</div>
<div style="color:#5b7078;font-size:13px;margin-top:6px">%s</div></div>
<div class="card"><h2>خطوات النهاردة — بالترتيب</h2>%s</div>
%s
<div class="card"><h2>تفاصيل الفحص</h2>
<div>إصدار TLS: %s</div>
<div>الشهادة: %s</div>
<div>عدد الطلبات: %s</div></div>
<div class="card"><a href="/security/%s.pdf">تقرير PDF</a> • <a href="/api/security.csv">تصدير CSV</a> • <a href="/">رجوع</a></div>
</div></html>""" % (REPORT_CSS, esc(r.get("url", "")), r.get("score", 0), esc(r.get("verdict", "")),
                   cnt.get("risk", 0), cnt.get("warn", 0), cnt.get("ok", 0), esc(r.get("note", "")),
                   steps, body, esc(tls.get("version") or "غير معروف"),
                   ("باقي لها %s يوم" % tls.get("days_left")) if tls.get("days_left") is not None else "—",
                   r.get("requests", 0), r.get("id", ""))


# ---------- الفحص الشامل (٤.٠) ----------
AUD_UA = "AuraZahma-Audit/4.0 (+https://zahma.onrender.com)"
AUD_SECTIONS = [("speed", "السرعة", 30), ("security", "الأمان", 25), ("links", "اللينكات", 15),
                ("seo", "السيو", 10), ("a11y", "الإتاحة", 10), ("images", "الصور", 5),
                ("mobile", "الموبايل", 5)]
AUD_PEN = {"risk": 22.0, "warn": 7.0}
AUD_MAX_LINKS = 40
AUD_MAX_EXT = 20


class AuditParser(HTMLParser):
    def __init__(self):
        HTMLParser.__init__(self, convert_charrefs=True)
        self.title = ""
        self.desc = ""
        self.lang = ""
        self.viewport = ""
        self.imgs = []
        self.links = []
        self.heads = []
        self.inputs = 0
        self.labels = 0
        self.wide = 0
        self._in_title = False
        self._in_h = ""

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if tag == "html":
            self.lang = (a.get("lang") or "").strip()
        elif tag == "title":
            self._in_title = True
        elif tag == "meta":
            nm = (a.get("name") or a.get("property") or "").lower()
            if nm == "description":
                self.desc = (a.get("content") or "").strip()
            elif nm == "viewport":
                self.viewport = (a.get("content") or "").strip()
        elif tag == "img":
            self.imgs.append({"src": a.get("src") or "", "alt": a.get("alt"),
                              "w": a.get("width") or "", "h": a.get("height") or ""})
        elif tag == "a":
            href = (a.get("href") or "").strip()
            if href:
                self.links.append(href)
        elif tag in ("h1", "h2", "h3", "h4", "h5", "h6"):
            self.heads.append(int(tag[1]))
            self._in_h = tag
        elif tag == "label":
            self.labels += 1
        elif tag == "input":
            if (a.get("type") or "").lower() not in ("hidden", "submit", "button", "checkbox", "radio"):
                self.inputs += 1
        elif tag == "style":
            pass
        st = (a.get("style") or "").lower()
        m = re.search(r"width\s*:\s*(\d{3,4})\s*px", st)
        if m and int(m.group(1)) >= 500:
            self.wide += 1

    def handle_endtag(self, tag):
        if tag == "title":
            self._in_title = False
        if tag == self._in_h:
            self._in_h = ""

    def handle_data(self, data):
        if self._in_title:
            self.title += data


def _aud_get(url, timeout=8, limit=200000):
    opener = urllib.request.build_opener(urllib.request.HTTPSHandler())
    req = urllib.request.Request(url, method="GET", headers={
        "User-Agent": AUD_UA, "Accept": "text/html,application/xhtml+xml,*/*;q=0.8",
        "Accept-Encoding": "identity"})
    t0 = time.perf_counter()
    try:
        with opener.open(req, timeout=timeout) as r:
            ttfb = (time.perf_counter() - t0) * 1000.0
            data = r.read(limit)
            return r.status, dict((k.lower(), v) for k, v in r.headers.items()), data, None, \
                (time.perf_counter() - t0) * 1000.0, ttfb
    except urllib.error.HTTPError as e:
        try:
            data = e.read(limit)
        except Exception:
            data = b""
        hd = dict((k.lower(), v) for k, v in (e.headers.items() if e.headers else []))
        return e.code, hd, data, None, (time.perf_counter() - t0) * 1000.0, 0.0
    except Exception as e:
        return 0, {}, b"", type(e).__name__ + ": " + str(e)[:100], (time.perf_counter() - t0) * 1000.0, 0.0


def _img_dims(b):
    try:
        if b[:8] == b"\x89PNG\r\n\x1a\n" and len(b) >= 24:
            return struct.unpack(">II", b[16:24])
        if b[:6] in (b"GIF87a", b"GIF89a") and len(b) >= 10:
            return struct.unpack("<HH", b[6:10])
        if b[:2] == b"\xff\xd8":
            i = 2
            while i < len(b) - 9:
                if b[i] != 0xFF:
                    i += 1
                    continue
                mk = b[i + 1]
                if mk in (0xC0, 0xC1, 0xC2, 0xC3):
                    h, w = struct.unpack(">HH", b[i + 5:i + 9])
                    return (w, h)
                ln = struct.unpack(">H", b[i + 2:i + 4])[0]
                i += 2 + ln
        if b[:4] == b"RIFF" and b[8:12] == b"WEBP" and len(b) >= 30:
            if b[12:16] == b"VP8X":
                w = int.from_bytes(b[24:27], "little") + 1
                h = int.from_bytes(b[27:30], "little") + 1
                return (w, h)
    except Exception:
        pass
    return None


def audit_site(url, max_pages=5):
    """فحص شامل: سرعة، أمان، لينكات، سيو، إتاحة، صور، موبايل — من قراءة واحدة للصفحات."""
    u = (url or "").strip()
    if not u.startswith(("http://", "https://")):
        u = "https://" + u.lstrip("/")
    sp = urlsplit(u)
    host = sp.hostname or ""
    if not host or "." not in host:
        return {"error": "اللينك مش صحيح - لازم يبقى زي https://example.com"}
    base = sp.scheme + "://" + sp.netloc
    try:
        max_pages = max(1, min(int(max_pages or 5), 10))
    except Exception:
        max_pages = 5
    F = dict((k, []) for k, _l, _w in AUD_SECTIONS)

    def add(sec, sev, title, meaning="", fix=""):
        if any(f["title"] == title for f in F[sec]):
            return
        F[sec].append({"sev": sev, "title": title, "meaning": meaning, "fix": fix})

    pages, seen, queue, nreq = [], set(), [u], 0
    t0 = time.time()
    while queue and len(pages) < max_pages and nreq < 25 and (time.time() - t0) < 40:
        cur = queue.pop(0)
        ck = cur.rstrip("/") or cur
        if ck in seen:
            continue
        seen.add(ck)
        st, hd, body, err, _rms, ttfb = _aud_get(cur)
        nreq += 1
        if err or not st:
            if not pages:
                return {"error": "مش قادر أوصل للموقع: " + (err or "مفيش رد")}
            continue
        if st >= 400:
            if not pages:
                if st in (401, 403, 429):
                    return {"error": "الموقع حجب الفحص (كود %s) — جرّب بعد شوية أو من شبكة تانية" % st}
                return {"error": "الموقع رد بكود %s على الصفحة الأولى" % st}
            continue
        ctype = (hd.get("content-type") or "").lower()
        if "html" not in ctype:
            continue
        p = AuditParser()
        try:
            p.feed(body.decode("utf-8", "ignore"))
        except Exception:
            pass
        pages.append({"url": cur, "status": st, "ms": round(_rms, 1), "ttfb": round(ttfb, 1),
                      "bytes": len(body), "title": p.title.strip(), "desc": p.desc,
                      "lang": p.lang, "viewport": p.viewport, "heads": p.heads,
                      "imgs": p.imgs, "links": p.links, "inputs": p.inputs, "labels": p.labels,
                      "wide": p.wide})
        for href in p.links:
            if len(queue) + len(pages) >= max_pages * 3:
                break
            nu = urldefrag(urljoin(cur, href))[0]
            if same_site(base, nu) and is_page_link(nu) and (nu.rstrip("/") or nu) not in seen and nu not in queue:
                queue.append(nu)

    if not pages:
        return {"error": "مفيش صفحة HTML اتقرأت من اللينك ده"}

    # ---- السيو ----
    for pg in pages:
        short = pg["url"].replace(base, "") or "/"
        if not pg["title"]:
            add("seo", "warn", "صفحة من غير عنوان (title): " + short,
                "العنوان هو اللي بيظهر في جوجل وفي تاب المتصفح.",
                "حط <title> فيه ٥٠–٦٠ حرف بيوصف الصفحة.")
        elif len(pg["title"]) > 65:
            add("seo", "warn", "العنوان طويل: " + short,
                "العنوان %d حرف، وجوجل بيقطع بعد ~٦٠." % len(pg["title"]),
                "قصّر العنوان لـ٦٠ حرف وخلي الكلمة المهمة في الأول.")
        if not pg["desc"]:
            add("seo", "warn", "صفحة من غير وصف (meta description): " + short,
                "الوصف هو الجملة اللي بتظهر تحت العنوان في نتيجة البحث.",
                'حط <meta name="description" content="..."> فيه ١٢٠–١٦٠ حرف.')
        h1 = [h for h in pg["heads"] if h == 1]
        if not h1:
            add("seo", "warn", "صفحة من غير H1: " + short, "العنوان الرئيسي للصفحة ناقص.",
                "حط <h1> واحد في كل صفحة يوصف محتواها.")
        elif len(h1) > 1:
            add("seo", "warn", "أكتر من H1 في صفحة: " + short, "فيه %d عناوين H1." % len(h1),
                "سيب H1 واحد وخلي الباقي H2/H3.")
    rob_st, rob_hd, rob_b, rob_e, _m, _t = _aud_get(base + "/robots.txt", timeout=6, limit=20000)
    nreq += 1
    if rob_st == 200:
        add("seo", "ok", "robots.txt موجود", "", "")
    else:
        add("seo", "warn", "مفيش robots.txt", "ملف robots.txt بيقول لمحركات البحث إيه اللي يتفهرس.",
            "ضيف /robots.txt فيه سطر Allow: / وسطر Sitemap.")
    sm_st, sm_hd, sm_b, sm_e, _m2, _t2 = _aud_get(base + "/sitemap.xml", timeout=6, limit=60000)
    nreq += 1
    if sm_st == 200 and b"<urlset" in (sm_b or b"").lower()[:3000]:
        cnt = (sm_b or b"").lower().count(b"<url>")
        add("seo", "ok", "sitemap.xml موجود (%d لينك)" % cnt, "", "")
    else:
        add("seo", "warn", "مفيش sitemap.xml", "خريطة الموقع بتساعد جوجل يلاقي صفحاتك.",
            "طلّع sitemap.xml وحدّثه تلقائي، وحطه في robots.txt.")

    # ---- الإتاحة ----
    for pg in pages:
        short = pg["url"].replace(base, "") or "/"
        if not pg["lang"]:
            add("a11y", "warn", "الصفحة من غير lang: " + short,
                "قارئ الشاشة مش عارف لغة الصفحة، والنطق بيطلع غلط.",
                'حط <html lang="ar" dir="rtl"> (أو en لو الموقع إنجليزي).')
        noalt = [i for i in pg["imgs"] if i.get("alt") is None]
        if noalt:
            add("a11y", "warn", "%d صورة من غير alt في %s" % (len(noalt), short),
                "قارئ الشاشة مش هيقول إيه في الصورة.",
                'ضيف alt وصفي لكل صورة (أو alt="" لو الصورة زينة).')
        if pg["inputs"] and pg["labels"] < pg["inputs"]:
            add("a11y", "warn", "حقول من غير label في " + short,
                "%d حقل و%s label بس." % (pg["inputs"], pg["labels"]),
                "اربط كل حقل بـ<label for> أو aria-label.")
        prev = 0
        for h in pg["heads"]:
            if prev and h - prev > 1:
                add("a11y", "warn", "ترتيب عناوين بينط في " + short,
                    "العناوين بتنط من H%d لـH%d." % (prev, h),
                    "رتّب العناوين بالتدريج H1 ثم H2 ثم H3.")
                break
            prev = h

    # ---- الصور ----
    imgs_all, img_bytes, nodim = [], 0, 0
    for pg in pages:
        for im in pg["imgs"][:12]:
            if not im["src"] or im["src"].startswith("data:"):
                continue
            nu = urldefrag(urljoin(pg["url"], im["src"]))[0]
            imgs_all.append(nu)
            if not (im.get("w") and im.get("h")):
                nodim += 1
    uniq = list(dict.fromkeys(imgs_all))[:12]
    heavy = []
    for iu in uniq:
        if nreq >= 45 or (time.time() - t0) > 50:
            break
        st, hd, bb, err, _ms, _t = _aud_get(iu, timeout=6, limit=8192)
        nreq += 1
        if err or st != 200:
            continue
        try:
            sz = int(hd.get("content-length") or len(bb))
        except Exception:
            sz = len(bb)
        img_bytes += sz
        d = _img_dims(bb or b"")
        heavy.append({"url": iu, "bytes": sz, "w": d[0] if d else 0, "h": d[1] if d else 0})
    heavy.sort(key=lambda x: -x["bytes"])
    if img_bytes > 2097152:
        add("images", "warn", "صور الصفحات تقيلة: %.1f م.ب" % (img_bytes / 1048576.0),
            "مجموع %d صورة في أول %d صفحات." % (len(heavy), len(pages)),
            "اضغط الصور (WebP) وصغّرها للمقاس اللي بتظهر بيه فعلاً.")
    if nodim:
        add("images", "warn", "%d صورة من غير أبعاد مكتوبة" % nodim,
            "من غير width وheight الصفحة بتقفز وانت بتحمّل (CLS).",
            "حط width وheight لكل <img>.")
    if not any(f["sev"] != "ok" for f in F["images"]):
        add("images", "ok", "صور الصفحات خفيفة وبأبعاد", "", "")

    # ---- الموبايل ----
    no_vp = [p for p in pages if not p["viewport"]]
    if no_vp:
        add("mobile", "warn", "صفحة من غير viewport meta: " + (no_vp[0]["url"].replace(base, "") or "/"),
            "من غيرها الموبايل بيصغّر الصفحة كلها ويبان زي الديسكتوب.",
            'حط <meta name="viewport" content="width=device-width,initial-scale=1">.')
    wide = sum(p["wide"] for p in pages)
    if wide:
        add("mobile", "warn", "%d عنصر بعرض ثابت كبير (تقديري)" % wide,
            "فيه عناصر بعرض ثابت ≥٥٠٠px في الستايل المضمّن، وممكن تعمل تمرير أفقي على الموبايل. "
            "ده تقدير من الـHTML — إحنا مش بننفّذ جافاسكريبت ولا بنرندر الصفحة.",
            "استخدم max-width:100% أو نسب مئوية بدل العرض الثابت.")
    if not no_vp and not wide:
        add("mobile", "ok", "viewport مظبوط ومفيش عرض ثابت كبير", "", "")

    # ---- اللينكات ----
    all_links, ext = [], []
    for pg in pages:
        for href in pg["links"]:
            if href.startswith(("#", "mailto:", "tel:", "javascript:")):
                continue
            nu = urldefrag(urljoin(pg["url"], href))[0]
            if same_site(base, nu):
                if is_page_link(nu):
                    all_links.append(nu)
            elif nu.startswith("http"):
                ext.append(nu)
    inner = list(dict.fromkeys(all_links))[:AUD_MAX_LINKS]
    outer = list(dict.fromkeys(ext))[:20]
    broken, checked = [], 0
    for lu in inner + outer:
        if nreq >= 60 or (time.time() - t0) > 55:
            break
        st, hd, bb, err, _ms, _t = _aud_get(lu, timeout=6, limit=4096)
        nreq += 1
        checked += 1
        if err or not st or st >= 400:
            broken.append({"url": lu, "status": st or 0, "error": (err or "")[:60]})
    if broken:
        sev = "risk" if len(broken) >= 3 else "warn"
        add("links", sev, "%d لينك مكسور من %d" % (len(broken), checked),
            "أول واحد: %s (كود %s)" % (broken[0]["url"][:90], broken[0]["status"] or "مفيش رد"),
            "صلّح اللينكات دي أو شيلها — اللينك المكسور بيطرد الزائر وبيضر السيو.")
    elif checked == 0:
        add("links", "ok", "مفيش لينكات داخلية في الصفحات اللي اتقرأت", "", "")
    else:
        add("links", "ok", "كل اللينكات شغالة (%d لينك)" % checked, "", "")

    # ---- السرعة ----
    speed_score = None
    hist = load_json(HIST, [])
    if isinstance(hist, list):
        for rec in reversed(hist):
            if rec.get("url") in (base, base + "/", u) and isinstance(rec.get("score"), int):
                speed_score = rec["score"]
                break
    mv = measure(u)
    if mv.get("error"):
        add("speed", "warn", "مش قادر أقيس سرعة الصفحة", mv.get("error", ""), "")
    else:
        add("speed", "ok", "أول بايت %s • تحميل كامل %s" % (ms(mv.get("open_ms", 0)), ms(mv.get("full_ms") or mv.get("open_ms", 0))), "", "")
        if speed_score is None:
            pts = 100.0
            pts -= min(40.0, max(0.0, ((mv.get("open_ms") or 0) - 300.0) / 25.0))
            pts -= min(40.0, max(0.0, (((mv.get("full_ms") or 0) - 1500.0) / 200.0)))
            speed_score = max(0, int(round(pts)))

    # ---- الأمان ----
    sec = security_scan(base)
    sec_score = sec.get("score", 0) if sec.get("ok") else 0
    for f in (sec.get("findings") or []):
        if f.get("sev") != "ok":
            add("security", f.get("sev", "warn"), f.get("title", ""), f.get("meaning", ""), f.get("fix", ""))
    if sec.get("ok") and not [f for f in F["security"] if f["sev"] != "ok"]:
        add("security", "ok", "إعدادات الأمان سليمة", "", "")

    # ---- الدرجات ----
    scores = {}
    for key, label, w in AUD_SECTIONS:
        if key == "speed":
            scores[key] = int(speed_score or 0)
            continue
        if key == "security":
            scores[key] = int(sec_score or 0)
            continue
        pts = 100.0
        for f in F[key]:
            pts -= AUD_PEN.get(f["sev"], 0.0)
        scores[key] = max(0, int(round(pts)))
    overall = 0.0
    for key, label, w in AUD_SECTIONS:
        overall += scores[key] * w / 100.0
    overall = int(round(overall))
    allf = []
    for key, label, w in AUD_SECTIONS:
        for f in F[key]:
            if f["sev"] != "ok":
                allf.append(dict(f, section=label, weight=w))
    allf.sort(key=lambda x: (0 if x["sev"] == "risk" else 1, -x["weight"]))
    steps, _per, _seen_fix = [], {}, set()
    for f in allf:
        if _per.get(f["section"], 0) >= 2:
            continue
        _fk = (f["section"], (f.get("fix") or "")[:30])
        if _fk in _seen_fix:
            continue
        _seen_fix.add(_fk)
        _per[f["section"]] = _per.get(f["section"], 0) + 1
        steps.append({"title": f["title"], "fix": f["fix"], "sev": f["sev"], "section": f["section"]})
        if len(steps) >= 5:
            break
    has_risk = any(f["sev"] == "risk" for f in allf)
    if has_risk:
        verdict = "فيه خطر"
    elif overall < 85 or allf:
        verdict = "فيه ملاحظات"
    else:
        verdict = "آمن"
    js_heavy = sum(1 for p in pages if len(p.get("title", "")) == 0 and p.get("heads") == [])
    return {"ok": True, "id": uuid.uuid4().hex[:8], "ts": int(time.time()), "url": base,
            "pages": [{"url": p["url"], "status": p["status"], "ms": p["ms"], "bytes": p["bytes"],
                       "title": p["title"]} for p in pages],
            "scores": scores, "overall": overall, "verdict": verdict,
            "sections": [{"key": k, "label": l, "weight": w, "score": scores[k],
                          "findings": F[k]} for k, l, w in AUD_SECTIONS],
            "steps": steps, "requests": nreq, "elapsed": round(time.time() - t0, 1),
            "images": {"count": len(heavy), "bytes": img_bytes, "heaviest": heavy[:3]},
            "links": {"checked": checked, "broken": broken[:10]},
            "security": {"score": sec_score, "verdict": sec.get("verdict", ""), "id": sec.get("id", "")},
            "note": "فحص شامل من قراءة HTML واحدة: مفيش تنفيذ جافاسكريبت ولا رندر، فالنتايج بتاعة "
                    "السيو/الإتاحة/الموبايل تقديرية على المواقع اللي بترندر بالكلاينت، وده مكتوب صريح هنا."}


AUD_STATE = {"state": "idle", "id": "", "result": None, "error": ""}


def audit_csv():
    lst = load_json(AUDF, [])
    if not isinstance(lst, list):
        lst = []
    keys = [k for k, _l, _w in AUD_SECTIONS]
    out = io.StringIO()
    w = csv.writer(out)
    w.writerow(["time", "url", "overall", "verdict"] + keys + ["pages", "requests", "elapsed"])
    for r in lst:
        sc = r.get("scores") or {}
        w.writerow([time.strftime("%Y-%m-%d %H:%M", time.localtime(r.get("ts") or 0)), r.get("url", ""),
                    r.get("overall", ""), r.get("verdict", "")] +
                   [sc.get(k, "") for k in keys] +
                   [len(r.get("pages") or []), r.get("requests", 0), r.get("elapsed", 0)])
    return "\ufeff" + out.getvalue()


def aud_pdf(r):
    try:
        from reportlab.pdfgen import canvas
        from reportlab.lib.pagesizes import A4
    except Exception:
        return None
    _fp, font, _ok = _pdf_font()
    ar = _ar_func()
    buf = io.BytesIO()
    W, H = A4
    c = canvas.Canvas(buf, pagesize=A4)
    y = H - 60
    c.setFont(font, 20)
    c.drawRightString(W - 40, y, ar("Aura Zahma - فحص شامل"))
    y -= 24
    c.setFont(font, 10)
    c.drawRightString(W - 40, y, ar(str(r.get("url", ""))[:80]))
    y -= 14
    c.drawRightString(W - 40, y, ar(time.strftime("%Y-%m-%d %H:%M", time.localtime(r.get("ts") or time.time()))))
    y -= 26
    c.setFont(font, 26)
    c.drawRightString(W - 40, y, ar("%s / 100" % r.get("overall", 0)))
    y -= 22
    c.setFont(font, 14)
    c.drawRightString(W - 40, y, ar(str(r.get("verdict", ""))))
    y -= 26

    def line(txt, size=10, gap=15, indent=0):
        nonlocal y
        if y < 70:
            c.showPage()
            y = H - 60
        c.setFont(font, size)
        c.drawRightString(W - 40 - indent, y, ar(str(txt)[:110]))
        y -= gap

    line("درجات الأقسام", 13, 20)
    for s in (r.get("sections") or []):
        line("%s: %s/100 (وزن %s%%)" % (s.get("label"), s.get("score"), s.get("weight")), 11, 16)
    y -= 6
    line("أهم ٥ خطوات النهاردة", 13, 20)
    for i, st in enumerate(r.get("steps") or []):
        line("%d. %s" % (i + 1, st.get("fix", "")), 10, 15)
        line("   (" + str(st.get("section", "")) + ")", 9, 14)
    y -= 6
    line("حدود الفحص", 13, 20)
    line(str(r.get("note", "")), 9, 13)
    line("صفحات اتقرأت: %s • طلبات: %s • زمن: %s ث" %
         (len(r.get("pages") or []), r.get("requests", 0), r.get("elapsed", 0)), 9, 13)
    c.setFont(font, 9)
    c.drawRightString(W - 40, 40, ar("اتعمل بـ Aura Zahma"))
    c.showPage()
    c.save()
    return buf.getvalue()


def render_audit(r):
    sc = r.get("scores") or {}
    rows = "".join('<div class="stat"><span>%s (%s%%)</span><b>%s</b></div>'
                   % (esc(s.get("label", "")), s.get("weight", ""), s.get("score", 0))
                   for s in (r.get("sections") or []))
    steps = "".join('<div style="display:flex;gap:10px;padding:9px 0;border-bottom:1px solid #eef3f5">'
                    '<b style="color:%s;min-width:18px">%d</b><div>%s<div style="color:#5b7078;font-size:12px">%s</div></div></div>'
                    % ("#b91c1c" if st.get("sev") == "risk" else "#92400e", i + 1,
                       esc(st.get("fix", "")), esc(st.get("section", "")))
                    for i, st in enumerate(r.get("steps") or [])) or \
        '<div style="color:#0f766e">مفيش حاجة مستعجلة — كل الأقسام عدّت.</div>'
    secs = ""
    for s in (r.get("sections") or []):
        items = [f for f in (s.get("findings") or []) if f.get("sev") != "ok"]
        oks = [f for f in (s.get("findings") or []) if f.get("sev") == "ok"]
        body = "".join('<div style="padding:8px 0;border-bottom:1px solid #eef3f5">'
                       '<b style="color:%s">%s</b><div style="color:#334155;margin-top:3px">%s</div>'
                       '<div style="margin-top:3px"><b>الإصلاح:</b> %s</div></div>'
                       % ("#b91c1c" if f.get("sev") == "risk" else "#92400e",
                          esc(f.get("title", "")), esc(f.get("meaning", "")), esc(f.get("fix", "")))
                       for f in items)
        body += "".join('<div style="color:#0f766e;padding:6px 0">✔ %s</div>' % esc(f.get("title", "")) for f in oks)
        secs += '<div class="card"><h2>%s — %s/100</h2>%s</div>' % (esc(s.get("label", "")), s.get("score", 0), body or "—")
    pages = "".join('<div style="padding:6px 0;border-bottom:1px solid #eef3f5;word-break:break-all" dir="ltr">%s</div>'
                    % esc(p.get("url", "")) for p in (r.get("pages") or []))
    return """<!doctype html><html lang="ar" dir="rtl"><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1"><title>فحص شامل - Aura Zahma</title>
<style>%s</style><div class="wrap">
<h1>فحص شامل</h1><div class="sub" dir="ltr" style="text-align:right">%s</div>
<div class="card"><div class="big">%s<span style="font-size:16px;color:#5b7078"> / ١٠٠</span></div>
<div><b>%s</b></div>
<div style="color:#5b7078;font-size:13px;margin-top:6px">%s</div></div>
<div class="card"><h2>درجات الأقسام</h2><div class="stats">%s</div></div>
<div class="card"><h2>أهم ٥ خطوات النهاردة</h2>%s</div>
%s
<div class="card"><h2>الصفحات اللي اتقرأت</h2>%s</div>
<div class="card"><a href="/audit/%s.pdf">تقرير PDF</a> • <a href="/api/audit.csv">تصدير CSV</a> • <a href="/">رجوع</a></div>
</div></html>""" % (REPORT_CSS, esc(r.get("url", "")), r.get("overall", 0), esc(r.get("verdict", "")),
                   esc(r.get("note", "")), rows, steps, secs, pages, r.get("id", ""))


INDEX = """<!doctype html><html lang="ar" dir="rtl"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1"><title>Aura Zahma</title>
<style>
*{box-sizing:border-box}
body{margin:0;background:#1E1B18;color:#FFFFFF;font-family:"Segoe UI",Tahoma,system-ui,sans-serif;padding-bottom:40px}
header{background:#1E1B18;color:#FFFFFF;padding:16px 16px 10px;display:flex;align-items:center;gap:10px;border-bottom:1px solid #2E2925}
header b{font-size:20px;letter-spacing:.2px}
header .sub{font-size:12px;color:#A8A29B;margin-inline-start:auto}
.wrap{max-width:900px;margin:0 auto;padding:14px}
nav{display:flex;gap:6px;overflow:auto;padding:12px 14px 0;max-width:900px;margin:0 auto}
nav button{flex:0 0 auto;border:1px solid #2E2925;background:#26221E;color:#FFFFFF;padding:9px 14px;border-radius:12px;font-size:13.5px;font-weight:600}
nav button.on{background:#FFFFFF;color:#1E1B18;border-color:#FFFFFF}
.card{background:#26221E;border:1px solid #2E2925;border-radius:16px;padding:16px;margin-bottom:12px}
h2{font-size:15px;margin:0 0 10px;color:#FFFFFF}
label{font-size:12.5px;color:#A8A29B;display:block;margin:8px 0 4px}
input,select{width:100%;padding:11px;border-radius:11px;border:1px solid #3A342E;font-size:14.5px;background:#1E1B18;color:#FFFFFF}
.row{display:flex;gap:10px;flex-wrap:wrap}
.row>div{flex:1 1 120px}
button.go{width:100%;padding:14px;border:0;border-radius:13px;background:#D8382A;color:#FFFFFF;font-weight:800;font-size:16px;margin-top:12px}
button.alt{width:100%;padding:12px;border:1px solid #3A342E;border-radius:13px;background:#1E1B18;color:#FFFFFF;font-weight:700;font-size:14px;margin-top:8px}
button.stop{background:#1E1B18;color:#FFFFFF;border:1px solid #FFFFFF}
.chk{display:flex;align-items:center;gap:8px;font-size:13.5px;margin-top:10px;color:#FFFFFF}
.chk input{width:auto;accent-color:#D8382A}
.stats{display:grid;grid-template-columns:repeat(4,1fr);gap:8px}
@media(max-width:620px){.stats{grid-template-columns:1fr 1fr}}
.stat{background:#1E1B18;border:1px solid #2E2925;border-radius:12px;padding:10px}
.stat span{font-size:11.5px;color:#A8A29B;display:block}
.stat b{font-size:19px;font-variant-numeric:tabular-nums;color:#FFFFFF}
.score{display:flex;align-items:center;gap:14px;margin-bottom:12px}
.ring{width:78px;height:78px;border-radius:50%;display:grid;place-items:center;font-size:24px;font-weight:800;color:#FFFFFF;background:conic-gradient(#FFFFFF var(--p),#3A342E 0)}
.ring i{width:62px;height:62px;background:#26221E;border-radius:50%;display:grid;place-items:center;font-style:normal}
.chart{display:flex;align-items:flex-end;gap:2px;height:60px;margin-top:8px}
.chart div{flex:1;background:#FFFFFF;border-radius:2px;min-height:1px;opacity:.85}
table{width:100%;border-collapse:collapse;font-size:13px}
td,th{padding:7px 5px;border-bottom:1px solid #2E2925;text-align:right;color:#FFFFFF}
th{font-size:11.5px;color:#A8A29B}
.err{color:#D8382A;font-size:12.5px;word-break:break-all}
.pill{display:inline-block;border:1px solid #FFFFFF;color:#FFFFFF;border-radius:8px;padding:2px 8px;font-size:11.5px}
.pill.bad{border-color:#D8382A;color:#D8382A}
.muted{color:#A8A29B;font-size:12.5px}
.el{display:flex;gap:8px;align-items:flex-start;padding:8px 0;border-bottom:1px solid #2E2925;font-size:13px}
.el input{margin-top:3px;accent-color:#D8382A}
.el .u{color:#A8A29B;font-size:11.5px;word-break:break-all;direction:ltr;text-align:left}
.hide{display:none}
a.lnk{color:#FFFFFF;font-size:13px;margin-inline-end:12px;text-decoration:underline;font-weight:600}
.tbl{overflow-x:auto;-webkit-overflow-scrolling:touch;max-width:100%}
.tbl table{min-width:100%}
.tbl td,.tbl th{white-space:nowrap}
.tbl td.u{white-space:normal;overflow-wrap:anywhere;direction:ltr;text-align:left}
.hrow{display:flex;align-items:center;gap:8px;padding:10px 0;border-bottom:1px solid #2E2925;font-size:12.5px;flex-wrap:wrap}
.hrow .d{flex:1 1 110px;min-width:0;overflow-wrap:anywhere}
.hrow .n{color:#A8A29B;white-space:nowrap}
table.cmp{width:100%;border-collapse:collapse;font-size:12.5px}
table.cmp td,table.cmp th{white-space:normal;overflow-wrap:anywhere;padding:7px 4px}
.badge{min-width:34px;text-align:center;border:1px solid #FFFFFF;border-radius:9px;padding:2px 7px;font-weight:700;font-size:12px}
.badge.bad{border-color:#D8382A;color:#D8382A}
@media(max-width:520px){.stats{grid-template-columns:1fr 1fr}.hrow{font-size:12px}}
</style></head><body>
<header><span style="width:26px;height:26px;border-radius:7px;background:#1E1B18;border:1px solid #3A342E;display:inline-grid;place-items:center"><span style="width:7px;height:7px;border-radius:50%;background:#D8382A;display:block"></span></span><b>Aura Zahma</b><span class="sub" id="hdr">اختبار تحمّل + قياس</span></header>
<nav>
<button class="on" data-t="test">اختبار</button>
<button data-t="measure">قياس لينك</button>
<button data-t="scan">العناصر</button>
<button data-t="hist">السجل</button>
<button data-t="audit">فحص شامل</button>
<button data-t="sec">الأمان</button>
<button data-t="sched">الجدول</button>
</nav>
<div class="wrap">

<section id="tab-test">
  <div class="card">
    <h2>اختبار جديد</h2>
    <label>لينك الموقع</label>
    <input id="url" placeholder="https://example.com" dir="ltr">
    <div class="row">
      <div><label>الزوار</label><input id="visitors" type="number" value="100" min="1"></div>
      <div><label>المدة (ثانية)</label><input id="duration" type="number" value="60" min="5"></div>
    </div>
    <label>دخول الزوار</label>
    <select id="ramp">
      <option value="steady">ثابت — نفس المعدل من أول الاختبار لآخره</option>
      <option value="ramp">تدريجي — يبدأ هادي ويزيد لآخر الاختبار</option>
    </select>
    <div class="row">
      <div><label>عتبة أبطأ ٥٪ (م.ث) — ٠ = مقفولة</label><input id="thr_p95" type="number" value="0" min="0"></div>
      <div><label>عتبة الأخطاء (%) — ٠ = مقفولة</label><input id="thr_err" type="number" value="0" min="0" step="0.5"></div>
    </div>
    <label class="chk"><input type="checkbox" id="mix" checked> أجهزة مختلفة (موبايل/كمبيوتر/تابلت)</label>
    <label class="chk"><input type="checkbox" id="clicks" checked> الزائر يضغط لينكات وأزرار (بدون أي إجراء بيغيّر حاجة)</label>
    <label class="chk"><input type="checkbox" id="slow3g"> محاكاة شبكة ضعيفة (3G)</label>
    <button class="go" id="go">ابدأ الاختبار</button>
    <button class="alt" id="quick">فحص سريع: ٥٠ زائر / ٣٠ ثانية</button>
    <button class="alt stop hide" id="stop">وقّف الاختبار</button>
    <div class="muted" id="warn" style="margin-top:8px"></div>
  </div>
  <div class="card hide" id="live">
    <div class="score">
      <div class="ring" id="ring" style="--p:0%"><i id="scorev">—</i></div>
      <div>
        <div style="font-weight:700" id="lstate">بيبدأ…</div>
        <div class="muted" id="lsub"></div>
      </div>
    </div>
    <div class="stats">
      <div class="stat"><span>الزوار</span><b id="s_v">0</b></div>
      <div class="stat"><span>الطلبات</span><b id="s_r">0</b></div>
      <div class="stat"><span>أخطاء</span><b id="s_e">0</b></div>
      <div class="stat"><span>طلبات/ث</span><b id="s_rps">0</b></div>
      <div class="stat"><span>متوسط الرد</span><b id="s_avg">—</b></div>
      <div class="stat"><span>أبطأ رد</span><b id="s_slow">—</b></div>
      <div class="stat"><span>٩٥٪ من الردود</span><b id="s_p95">—</b></div>
      <div class="stat"><span>التحميل الكامل</span><b id="s_full">—</b></div>
      <div class="stat"><span>أول بايت (TTFB)</span><b id="s_ttfb">—</b></div>
      <div class="stat"><span>أعلى معدل/ث</span><b id="s_peak">0</b></div>
    </div>
    <div id="verdict"></div>
    <div class="chart" id="chart"></div>
    <div id="compare"></div>
    <div id="done" class="hide" style="margin-top:10px">
      <a class="lnk" id="reportlink" href="#">التقرير الكامل</a>
      <a class="lnk" id="pdflink" href="#">تقرير PDF</a>
      <a class="lnk" href="/api/history.csv">تصدير CSV</a>
    </div>
    <div id="slowpages"></div>
    <div id="heavy"></div>
    <div id="top"></div>
    <div id="errs"></div>
  </div>
</section>

<section id="tab-measure" class="hide">
  <div class="card">
    <h2>قياس أي لينك</h2>
    <label>اللينك (صفحة، ملف، فيديو مباشر)</label>
    <input id="murl" placeholder="https://example.com/page" dir="ltr">
    <button class="go" id="mgo">قيس</button>
    <div class="muted" style="margin-top:8px">فيديو تيك توك أو فيسبوك جوه مشغّل مش ملف مباشر، فمش بنقيس زمن تشغيله — بنقيس الصفحة والملفات المباشرة بس.</div>
  </div>
  <div class="card hide" id="mout"></div>
</section>

<section id="tab-scan" class="hide">
  <div class="card">
    <h2>عناصر الموقع</h2>
    <label>لينك الموقع</label>
    <input id="surl" placeholder="https://example.com" dir="ltr">
    <button class="go" id="sgo">لف الموقع وهات العناصر</button>
    <div class="muted" style="margin-top:8px">علّم على اللي عايز تختبره بس. الأزرار اللي بتعمل شغل بجافاسكريبت أو بتغيّر حاجة (إرسال/حجز/تسجيل/حذف) مش هتتضغط.</div>
  </div>
  <div class="card hide" id="sout"></div>
</section>

<section id="tab-hist" class="hide">
  <div class="card">
    <h2>آخر ٧ اختبارات</h2>
    <div class="chart" id="hchart"></div>
    <div id="hcmp" style="margin-top:10px"></div>
    <div style="margin-top:10px"><a class="lnk" href="/api/history.csv">تصدير CSV</a></div>
  </div>
  <div class="card"><h2>الدرجة عبر الزمن</h2><div class="chart" id="schart"></div><div class="muted" id="scinfo"></div></div>
  <div class="card">
    <h2>قارن تشغيلين</h2>
    <div class="row"><div><label>التشغيل الأول</label><select id="ca"></select></div>
    <div><label>التشغيل التاني</label><select id="cb"></select></div></div>
    <button class="go" id="cmpgo">قارن</button>
    <div id="cmpout"></div>
  </div>
  <div class="card"><div id="hist"></div></div>
</section>

<section id="tab-audit" class="hide">
  <div class="card">
    <h2>فحص شامل</h2>
    <label>لينك الموقع</label>
    <input id="aurl" placeholder="https://example.com" dir="ltr">
    <label>عدد الصفحات اللي تتقرا</label>
    <select id="apages"><option value="3">٣ صفحات</option><option value="5" selected>٥ صفحات</option><option value="10">١٠ صفحات</option></select>
    <button class="go" id="ago">افحص الموقع</button>
    <div class="muted" style="margin-top:8px">الفحص بيقرا HTML بس — مفيش تنفيذ جافاسكريبت ولا رندر، فالسيو والإتاحة والموبايل تقديريين على المواقع اللي بترندر بالكلاينت، والكلام ده مكتوب في التقرير نفسه.</div>
    <div class="muted" id="awarn" style="margin-top:8px"></div>
  </div>
  <div class="card hide" id="aout"></div>
  <div class="card"><h2>آخر الفحوصات</h2><div id="ahist"></div></div>
</section>

<section id="tab-sec" class="hide">
  <div class="card">
    <h2>فحص الأمان</h2>
    <label>لينك الموقع</label>
    <input id="xurl" placeholder="https://example.com" dir="ltr">
    <div class="muted" style="margin-top:8px">فحص إعدادات: هيدرز الأمان، HTTPS، شهادة، كوكيز، مسارات مكشوفة، وتسريب معلومات. مفيش حقن ولا تجريب كلمات سر — ١٢ طلب بالكتير بفاصل بينهم.</div>
    <label class="chk"><input type="checkbox" id="xagree"> أؤكد إن ده موقعي أو موقع مسموح لي بفحصه</label>
    <button class="go" id="xgo">افحص</button>
    <div class="muted" id="xwarn" style="margin-top:8px"></div>
  </div>
  <div class="card hide" id="xout"></div>
  <div class="card"><h2>آخر الفحوصات</h2><div id="xhist"></div></div>
</section>

<section id="tab-sched" class="hide">
  <div class="card">
    <h2>الجدول الأسبوعي</h2>
    <label>لينك الموقع</label>
    <input id="c_url" placeholder="https://example.com" dir="ltr">
    <div id="wk"></div>
    <button class="go" id="csave">احفظ الجدول</button>
    <div class="muted" id="cinfo" style="margin-top:8px"></div>
  </div>
  <div class="card">
    <h2>مواقع محفوظة</h2>
    <div class="row"><div><input id="site_name" placeholder="اسم الموقع"></div>
    <div style="flex:0 0 auto"><button class="alt" id="savesite" style="margin-top:0">احفظ الموقع الحالي</button></div></div>
    <div id="sites" style="margin-top:10px"></div>
  </div>
</section>

</div>
<script>
const $=s=>document.querySelector(s);
const api=(p,o)=>fetch(p,o).then(r=>r.json());
const fmt=n=>Number(n||0).toLocaleString('en-US');
const ms=v=>{v=Number(v||0);return v>=1000?(v/1000).toFixed(2)+' ث':Math.round(v)+' م.ث';};
let runId=null,timer=null;
document.querySelectorAll('nav button').forEach(b=>b.onclick=()=>{
  document.querySelectorAll('nav button').forEach(x=>x.classList.remove('on'));
  b.classList.add('on');
  ['test','measure','scan','audit','hist','sec','sched'].forEach(t=>$('#tab-'+t).classList.toggle('hide',t!==b.dataset.t));
  if(b.dataset.t==='hist')loadHist();
  if(b.dataset.t==='audit')loadAuditHist();
  if(b.dataset.t==='sec')loadSecHist();
  if(b.dataset.t==='sched')loadSched();
});
function body(){
  return {url:$('#url').value.trim(),visitors:+$('#visitors').value||100,duration:+$('#duration').value||60,
    concurrency:0,mix_devices:$('#mix').checked,clicks:$('#clicks').checked,kbps:$('#slow3g').checked?400:0,
    ramp:$('#ramp').value,thr_p95:+$('#thr_p95').value||0,thr_err:+$('#thr_err').value||0};
}
async function start(cfg){
  $('#warn').textContent='';
  const j=await api('/api/start',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify(cfg)});
  if(j.error){$('#warn').textContent=j.error;$('#warn').className='err';return;}
  runId=j.id;$('#live').classList.remove('hide');$('#done').classList.add('hide');
  $('#stop').classList.remove('hide');$('#go').disabled=true;
  timer=setInterval(poll,800);poll();
}
$('#go').onclick=()=>{const b=body();if(!b.url){$('#warn').textContent='اكتب لينك الموقع';$('#warn').className='err';return;}start(b);};
$('#quick').onclick=async()=>{
  const u=$('#url').value.trim();
  if(!u){$('#warn').textContent='اكتب لينك الموقع الأول';$('#warn').className='err';return;}
  $('#visitors').value=50;$('#duration').value=30;
  start({url:u,visitors:50,duration:30,concurrency:0,mix_devices:$('#mix').checked,clicks:$('#clicks').checked,kbps:0});
};
$('#stop').onclick=async()=>{await api('/api/stop',{method:'POST'});};
async function poll(){
  const s=await api('/api/status?id='+runId);
  paint(s);
  if(s.state!=='running'){
    clearInterval(timer);timer=null;$('#go').disabled=false;$('#stop').classList.add('hide');
    $('#lstate').textContent=s.state==='done'?'خلص الاختبار':'وقف الاختبار';
    $('#done').classList.remove('hide');
    $('#reportlink').href='/report/'+s.id;$('#pdflink').href='/report/'+s.id+'.pdf';
    loadHist();
  }
}
function paint(s){
  const p=Math.min(100,Math.round(s.score||0));
  $('#ring').style.setProperty('--p',p+'%');$('#scorev').textContent=p||'—';
  $('#s_v').textContent=fmt(s.visitors_done)+' / '+fmt(s.visitors);
  $('#s_r').textContent=fmt(s.requests);$('#s_e').textContent=fmt(s.errors);
  $('#s_rps').textContent=s.rps||0;$('#s_avg').textContent=ms(s.avg_ms);
  $('#s_slow').textContent=ms(s.slowest_ms);$('#s_p95').textContent=ms(s.p95);
  $('#s_full').textContent=ms(s.full_avg_ms);
  $('#s_ttfb').textContent=ms(s.ttfb_avg);
  $('#s_peak').textContent=s.peak_rps||0;
  const th=s.thresholds||{};
  const cval=c=>c.name.indexOf('أخطاء')>=0?(c.actual+'%'):ms(c.actual);
  const clim=c=>c.name.indexOf('أخطاء')>=0?(c.limit+'%'):ms(c.limit);
  let vh='';
  if(th.checks&&th.checks.length){
    vh='<div style="margin-top:10px"><span class="pill'+(th.passed?'':' bad')+'">'+(th.passed?'عدّى العتبة':'فشل العتبة')+'</span>';
    vh+='<div class="muted" style="margin-top:6px">'+th.checks.map(c=>c.name+': '+cval(c)+' (الحد '+clim(c)+')').join(' • ')+'</div></div>';
  }
  const sp2=(s.score_parts||[]);
  const parts=sp2.filter(p=>p.penalty>0);
  if(s.state!=='running'&&sp2.length){
    vh+='<div class="muted" style="margin-top:8px">الدرجة من ١٠٠'+(parts.length?' ناقص '+parts.map(p=>p.name+' −'+p.penalty).join('، '):' — مفيش خصم')+'</div>';
  }
  $('#verdict').innerHTML=vh;
  $('#lsub').textContent=(s.elapsed||0)+' ث • أقصى زوار في نفس اللحظة '+fmt(s.visitors_peak)+(s.stop_reason?(' • '+s.stop_reason):'');
  const mx=Math.max.apply(null,(s.series||[1]).concat([1]));
  $('#chart').innerHTML=(s.series||[]).map(v=>'<div style="height:'+Math.max(1,Math.round(58*v/mx))+'px"></div>').join('');
  const sp=(s.slowest_pages||[]);
  $('#slowpages').innerHTML=sp.length?('<h2 style="margin-top:14px">أبطأ ٥ صفحات</h2><div class="tbl"><table>'+sp.map(r=>'<tr><td class="u">'+r.url+'</td><td>'+ms(r.ms)+'</td></tr>').join('')+'</table></div>'):'';
  const hv=s.heaviest||{};
  $('#heavy').innerHTML=hv.url?('<h2 style="margin-top:14px">أثقل ملف</h2><div class="muted" dir="ltr" style="text-align:left">'+hv.url+'</div><div>'+((hv.bytes||0)/1048576).toFixed(2)+' م.ب • '+ms(hv.ms)+'</div>'):'';
  const tp=(s.top_pages||[]);
  $('#top').innerHTML=tp.length?('<h2 style="margin-top:14px">أكتر الصفحات</h2><div class="tbl"><table>'+tp.map(r=>'<tr><td class="u">'+r[0]+'</td><td>'+fmt(r[1])+'</td></tr>').join('')+'</table></div>'):'';
  $('#errs').innerHTML=(s.err_samples||[]).length?('<h2 style="margin-top:14px">أخطاء</h2>'+s.err_samples.slice(0,5).map(e=>'<div class="err">'+e.error+' — <span dir="ltr">'+e.url+'</span></div>').join('')):'';
}
$('#mgo').onclick=async()=>{
  const u=$('#murl').value.trim();if(!u)return;
  $('#mout').classList.remove('hide');$('#mout').innerHTML='<div class="muted">بيقيس…</div>';
  const r=await api('/api/measure?url='+encodeURIComponent(u));
  if(r.error){$('#mout').innerHTML='<div class="err">'+r.error+'</div>';return;}
  let h='<h2>'+r.kind+'</h2><div class="stats">';
  h+='<div class="stat"><span>زمن الفتح</span><b>'+ms(r.open_ms)+'</b></div>';
  h+='<div class="stat"><span>الحجم</span><b>'+((r.bytes||0)/1024).toFixed(0)+' ك.ب</b></div>';
  if(r.play_ms)h+='<div class="stat"><span>بداية التشغيل</span><b>'+ms(r.play_ms)+'</b></div>';
  if(r.full_ms)h+='<div class="stat"><span>التحميل الكامل</span><b>'+ms(r.full_ms)+'</b></div>';
  h+='</div>';
  if(r.assets)h+='<div class="muted" style="margin-top:8px">'+r.assets+' ملف فرعي • الحجم الكلي '+((r.total_bytes||0)/1048576).toFixed(2)+' م.ب</div>';
  if(r.slowest_asset&&r.slowest_asset.url)h+='<div class="muted" dir="ltr" style="text-align:left;margin-top:6px">أبطأ ملف: '+r.slowest_asset.url+' ('+ms(r.slowest_asset.ms)+')</div>';
  if(r.note)h+='<div class="muted" style="margin-top:8px">'+r.note+'</div>';
  $('#mout').innerHTML=h;
};
$('#sgo').onclick=async()=>{
  const u=$('#surl').value.trim();if(!u)return;
  $('#sout').classList.remove('hide');$('#sout').innerHTML='<div class="muted">بيلف الموقع…</div>';
  const r=await api('/api/scan',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({url:u})});
  if(r.error){$('#sout').innerHTML='<div class="err">'+r.error+'</div>';return;}
  let h='<h2>الصفحات ('+r.pages.length+')</h2>';
  h+=r.pages.map(p=>'<div class="el"><div><b dir="ltr" style="display:block;text-align:left">'+p.url+'</b><div class="muted">كود '+p.status+' • '+ms(p.ms)+' • '+(p.bytes/1024).toFixed(0)+' ك.ب</div></div></div>').join('');
  h+='<h2 style="margin-top:14px">العناصر ('+r.elements.length+')</h2>';
  h+=r.elements.map((e,i)=>'<label class="el"><input type="checkbox" '+(e.safe?'':'disabled')+' data-u="'+(e.url||'')+'"><div><b>'+e.kind+(e.label?(' — '+e.label):'')+'</b><div class="u">'+(e.url||'')+'</div>'+(e.note?('<div class="muted">'+e.note+'</div>'):'')+'</div></label>').join('');
  h+='<button class="go" id="testsel">اختبر المختار بس</button>';
  $('#sout').innerHTML=h;
  $('#testsel').onclick=()=>{
    const sel=[...document.querySelectorAll('#sout input[type=checkbox]:checked')].map(x=>x.dataset.u).filter(Boolean);
    if(!sel.length){alert('علّم على عنصر واحد على الأقل');return;}
    document.querySelector('nav button[data-t="test"]').click();
    $('#url').value=u;
    start({url:u,visitors:Math.max(10,+$('#visitors').value||50),duration:+$('#duration').value||60,concurrency:0,
      mix_devices:$('#mix').checked,clicks:$('#clicks').checked,kbps:0,targets:sel});
  };
};
async function loadHist(){
  const j=await api('/api/history');
  const rows=(j.items||[]).slice().reverse();
  let h='';
  rows.slice(0,20).forEach(r=>{
    const d=new Date((r.ts||0)*1000).toLocaleString('ar-EG',{day:'numeric',month:'short',hour:'2-digit',minute:'2-digit'});
    const sc=(r.score===undefined||r.score===null)?'—':r.score;
    const bad=(r.score!==undefined&&r.score<70)?' bad':'';
    h+='<div class="hrow">'+
       '<span class="badge'+bad+'">'+sc+'</span>'+
       (r.passed===false?'<span class="pill bad">فشل</span>':'')+
       '<span class="d">'+d+'</span>'+
       '<span class="n">متوسط '+ms(r.avg_ms)+'</span>'+
       '<span class="n">أخطاء '+fmt(r.errors)+'</span>'+
       '<a class="lnk" href="/report/'+r.id+'">تقرير</a>'+
       '<a class="lnk" href="/report/'+r.id+'.pdf">PDF</a>'+
       '</div>';
  });
  if(!rows.length)h='<div class="muted">لسه مفيش نتايج</div>';
  $('#hist').innerHTML=h;
  const l7=(j.items||[]).slice(-7);
  const mx=Math.max.apply(null,l7.map(r=>r.avg_ms||1).concat([1]));
  $('#hchart').innerHTML=l7.map(r=>'<div style="height:'+Math.max(2,Math.round(58*(r.avg_ms||0)/mx))+'px"></div>').join('');
  const c=await api('/api/summary');
  if(c.ok){
    const s=c.pct>0?'أبطأ':'أسرع';
    $('#hcmp').innerHTML='<div class="pill'+(c.pct>0?' bad':'')+'">'+s+' بنسبة '+Math.abs(c.pct)+'% ('+(c.delta_ms>0?'+':'')+c.delta_ms+' م.ث) عن اللي قبله</div>';
  }else $('#hcmp').innerHTML='';
  const sc=(j.items||[]).slice(-20);
  $('#schart').innerHTML=sc.map(r=>{
    const v=Math.max(0,Math.min(100,r.score||0));
    const col=v>=80?'#FFFFFF':(v>=60?'#A8A29B':'#D8382A');
    return '<div title="'+v+'" style="height:'+Math.max(2,Math.round(58*v/100))+'px;background:'+col+'"></div>';
  }).join('');
  $('#scinfo').textContent=sc.length?('آخر '+sc.length+' اختبار • أقصى درجة '+Math.max.apply(null,sc.map(r=>r.score||0))+' • أقل درجة '+Math.min.apply(null,sc.map(r=>r.score||0))):'لسه مفيش نتايج';
  const opts=(j.items||[]).slice().reverse().map(r=>{
    const d=new Date((r.ts||0)*1000).toLocaleString('ar-EG',{day:'numeric',month:'short',hour:'2-digit',minute:'2-digit'});
    const u=(r.url||'').replace('https://','').replace('http://','');
    return '<option value="'+r.id+'">'+d+' • درجة '+(r.score===null||r.score===undefined?'—':r.score)+' • '+u.slice(0,26)+'</option>';
  }).join('');
  $('#ca').innerHTML=opts;$('#cb').innerHTML=opts;
  if((j.items||[]).length>1){$('#ca').selectedIndex=1;$('#cb').selectedIndex=0;}
}
const esc=s=>String(s||'').replace(/[&<>]/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;'}[c]));
window.cmpRun=async()=>{
  const j=await api('/api/history');
  const all=j.items||[];
  const A=all.find(r=>r.id===$('#ca').value), B=all.find(r=>r.id===$('#cb').value);
  if(!A||!B){$('#cmpout').innerHTML='<div class="err">اختار تشغيلين</div>';return;}
  const sa=A.snap||A, sb=B.snap||B;
  const plain=['الدرجة','طلبات/ث','نسبة الأخطاء'];
  const rows=[['الدرجة',sa.score,sb.score,1],['أول بايت',sa.ttfb_avg,sb.ttfb_avg,0],
              ['متوسط الرد',sa.avg_ms,sb.avg_ms,0],['أبطأ ٥٪',sa.p95,sb.p95,0],
              ['التحميل الكامل',sa.full_avg_ms,sb.full_avg_ms,0],
              ['نسبة الأخطاء',sa.err_pct,sb.err_pct,0],['طلبات/ث',sa.rps,sb.rps,1]];
  const fmtv=(n,v)=>n==='نسبة الأخطاء'?(Number(v||0).toFixed(1)+'%'):((v===0||v===null||v===undefined)?'—':(plain.indexOf(n)>=0?String(v):ms(v)));
  const same=A.url===B.url;
  let h='<div class="muted" style="margin:10px 0 4px;word-break:break-all" dir="ltr">'+esc(A.url)+'</div>';
  h+='<div class="muted" style="margin-bottom:8px;word-break:break-all" dir="ltr">'+esc(B.url)+'</div>';
  if(!same)h+='<div class="pill bad" style="margin-bottom:8px">الموقعين مختلفين — المقارنة بينهم مش عادلة</div>';
  h+='<table class="cmp"><tr><th>البند</th><th>الأول</th><th>التاني</th><th>الفرق</th></tr>';
  rows.forEach(r=>{
    const n=r[0],a=Number(r[1]||0),b=Number(r[2]||0),hb=r[3],d=b-a;
    const good=hb?d>0:d<0;
    const col=Math.abs(d)<0.01?'#A8A29B':(good?'#FFFFFF':'#D8382A');
    const dv=plain.indexOf(n)>=0?Number(d).toFixed(1):String(Math.round(d));
    h+='<tr><td>'+n+'</td><td>'+fmtv(n,a)+'</td><td>'+fmtv(n,b)+'</td><td style="color:'+col+'">'+(Math.abs(d)<0.01?'—':((d>0?'+':'')+dv))+'</td></tr>';
  });
  h+='</table></div>';
  const chart=[['أول بايت',sa.ttfb_avg,sb.ttfb_avg],['متوسط الرد',sa.avg_ms,sb.avg_ms],['أبطأ ٥٪',sa.p95,sb.p95],['التحميل الكامل',sa.full_avg_ms,sb.full_avg_ms]];
  h+='<div style="margin-top:12px">'+chart.map(c=>{
    const mx=Math.max(1,Number(c[1])||0,Number(c[2])||0);
    return '<div style="margin-top:8px"><div class="muted">'+c[0]+'</div>'+
      '<div style="height:9px;background:#A8A29B;border-radius:5px;width:'+Math.max(2,Math.round(100*(Number(c[1])||0)/mx))+'%;margin-top:4px"></div>'+
      '<div style="height:9px;background:#FFFFFF;border-radius:5px;width:'+Math.max(2,Math.round(100*(Number(c[2])||0)/mx))+'%;margin-top:3px"></div></div>';
  }).join('')+'<div class="muted" style="margin-top:6px">الرمادي = الأول • الأبيض = التاني</div></div>';
  $('#cmpout').innerHTML=h;
};
$('#cmpgo').onclick=cmpRun;
$('#ago').onclick=async()=>{
  const u=$('#aurl').value.trim();
  if(!u){$('#awarn').textContent='اكتب لينك الموقع';$('#awarn').className='err';return;}
  $('#awarn').textContent='';$('#aout').classList.remove('hide');
  $('#aout').innerHTML='<div class="muted">بيفحص… ممكن ياخد لحد دقيقة</div>';
  $('#ago').disabled=true;
  const r=await api('/api/audit',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({url:u,pages:+$('#apages').value||5})});
  if(r.error){$('#aout').innerHTML='<div class="err">'+r.error+'</div>';$('#ago').disabled=false;return;}
  const t=setInterval(async()=>{
    const s=await api('/api/audit/status');
    if(s.state==='running')return;
    clearInterval(t);$('#ago').disabled=false;
    if(s.state==='error'){$('#aout').innerHTML='<div class="err">'+(s.error||'حصلت مشكلة')+'</div>';return;}
    paintAudit(s.result);loadAuditHist();
  },2000);
};
function paintAudit(r){
  const rows=(r.sections||[]).map(s=>'<div class="stat"><span>'+s.label+' ('+s.weight+'%)</span><b>'+s.score+'</b></div>').join('');
  let h='<div class="score"><div class="ring" style="--p:'+Math.min(100,r.overall||0)+'%"><i>'+r.overall+'</i></div>'+
    '<div><div style="font-weight:700">'+r.verdict+'</div><div class="muted">'+r.requests+' طلب • '+r.elapsed+' ث • '+((r.pages||[]).length)+' صفحة</div></div></div>';
  h+='<div class="stats">'+rows+'</div>';
  h+='<div class="muted" style="margin-top:8px">'+r.note+'</div>';
  if((r.steps||[]).length){
    h+='<h2 style="margin-top:12px">أهم ٥ خطوات النهاردة</h2>';
    h+=(r.steps||[]).map((s,i)=>'<div class="hrow"><span class="badge'+(s.sev==='risk'?' bad':'')+'">'+(i+1)+'</span><span class="d">'+s.fix+'<div class="muted">'+s.section+'</div></span></div>').join('');
  }
  (r.sections||[]).forEach(s=>{
    const items=(s.findings||[]).filter(f=>f.sev!=='ok');
    if(!items.length)return;
    h+='<h2 style="margin-top:14px">'+s.label+' — '+s.score+'/100</h2>';
    h+=items.map(f=>secCard(f,f.sev)).join('');
  });
  h+='<div style="margin-top:12px"><a class="lnk" href="/audit/'+r.id+'">التقرير الكامل</a><a class="lnk" href="/audit/'+r.id+'.pdf">تقرير PDF</a><a class="lnk" href="/api/audit.csv">تصدير CSV</a></div>';
  $('#aout').innerHTML=h;
}
async function loadAuditHist(){
  const j=await api('/api/auditlist');
  const rows=(j.items||[]).slice().reverse().slice(0,8);
  $('#ahist').innerHTML=rows.length?rows.map(r=>{
    const d=new Date((r.ts||0)*1000).toLocaleString('ar-EG',{day:'numeric',month:'short',hour:'2-digit',minute:'2-digit'});
    const bad=(r.verdict==='فيه خطر')?' bad':'';
    return '<div class="hrow"><span class="badge'+bad+'">'+(r.overall===undefined?'—':r.overall)+'</span><span class="d">'+d+'</span><span class="n">'+r.verdict+'</span><a class="lnk" href="/audit/'+r.id+'">تقرير</a><a class="lnk" href="/audit/'+r.id+'.pdf">PDF</a></div>';
  }).join(''):'<div class="muted">لسه مفيش فحوصات</div>';
}
$('#xgo').onclick=async()=>{
  const u=$('#xurl').value.trim();
  if(!u){$('#xwarn').textContent='اكتب لينك الموقع';$('#xwarn').className='err';return;}
  if(!$('#xagree').checked){$('#xwarn').textContent='لازم تأكد إن ده موقعك أو موقع مسموح لك بفحصه';$('#xwarn').className='err';return;}
  $('#xwarn').textContent='';$('#xout').classList.remove('hide');
  $('#xout').innerHTML='<div class="muted">بيفحص… ممكن ياخد لحد ٢٠ ثانية</div>';
  $('#xgo').disabled=true;
  const r=await api('/api/security',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({url:u,agree:true})});
  $('#xgo').disabled=false;
  if(r.error){$('#xout').innerHTML='<div class="err">'+r.error+'</div>';return;}
  paintSec(r);loadSecHist();
};
function sevLabel(s){return s==='risk'?'خطر':(s==='warn'?'ملاحظة':'تمام');}
function secCard(f,sev){
  const t='<b'+(sev==='risk'?' class="err"':'')+'>'+f.title+'</b>';
  const m='<div class="muted" style="margin-top:3px">'+f.meaning+'</div>';
  const x=f.fix?('<div style="margin-top:3px;font-size:12.5px">الإصلاح: '+f.fix+'</div>'):'';
  const r=f.ref?('<div><a class="lnk" href="'+f.ref+'" target="_blank" rel="noopener">المرجع</a></div>'):'';
  return '<div style="padding:8px 0;border-bottom:1px solid #2E2925">'+t+m+x+r+'</div>';
}
function paintSec(r){
  const c=r.counts||{};
  let h='<div class="score"><div class="ring" style="--p:'+Math.min(100,r.score||0)+'%"><i>'+r.score+'</i></div>'+
    '<div><div style="font-weight:700">'+r.verdict+'</div><div class="muted">خطر '+c.risk+' • ملاحظات '+c.warn+' • تمام '+c.ok+'</div></div></div>';
  h+='<div class="muted" style="margin-bottom:8px">'+r.note+'</div>';
  if((r.steps||[]).length){
    h+='<h2 style="margin-top:10px">خطوات النهاردة — بالترتيب</h2>';
    h+=(r.steps||[]).map((s,i)=>'<div class="hrow"><span class="badge'+(s.sev==='risk'?' bad':'')+'">'+(i+1)+'</span><span class="d">'+s.fix+'</span></div>').join('');
  }
  ['risk','warn','ok'].forEach(sev=>{
    const items=(r.findings||[]).filter(f=>f.sev===sev);
    if(!items.length)return;
    h+='<h2 style="margin-top:14px">'+sevLabel(sev)+' ('+items.length+')</h2>';
    h+=items.map(f=>secCard(f,sev)).join('');
  });
  h+='<div style="margin-top:12px"><a class="lnk" href="/security/'+r.id+'">التقرير الكامل</a><a class="lnk" href="/security/'+r.id+'.pdf">تقرير PDF</a><a class="lnk" href="/api/security.csv">تصدير CSV</a></div>';
  $('#xout').innerHTML=h;
}
async function loadSecHist(){
  const j=await api('/api/seclist');
  const rows=(j.items||[]).slice().reverse().slice(0,8);
  $('#xhist').innerHTML=rows.length?rows.map(r=>{
    const d=new Date((r.ts||0)*1000).toLocaleString('ar-EG',{day:'numeric',month:'short',hour:'2-digit',minute:'2-digit'});
    const bad=(r.counts&&r.counts.risk)?' bad':'';
    return '<div class="hrow"><span class="badge'+bad+'">'+(r.score===undefined?'—':r.score)+'</span><span class="d">'+d+'</span>'+
      '<span class="n">'+r.verdict+'</span><a class="lnk" href="/security/'+r.id+'">تقرير</a><a class="lnk" href="/security/'+r.id+'.pdf">PDF</a></div>';
  }).join(''):'<div class="muted">لسه مفيش فحوصات</div>';
}
const DAYS=['الأحد','الاتنين','الثلاثاء','الأربعاء','الخميس','الجمعة','السبت'];
function wkGrid(list){
  let h='';
  for(let i=0;i<7;i++){
    const w=(list||[]).find(x=>+x.d===i)||{d:i,on:false,time:'21:00',visitors:100};
    h+='<div class="row" style="align-items:center;margin-top:8px"><div style="flex:0 0 90px"><label class="chk"><input type="checkbox" id="wd_'+i+'" '+(w.on?'checked':'')+'> '+DAYS[i]+'</label></div>'+
       '<div><input type="time" id="wt_'+i+'" value="'+(w.time||'21:00')+'"></div>'+
       '<div><input type="number" id="wv_'+i+'" value="'+(w.visitors||100)+'" min="1"></div></div>';
  }
  $('#wk').innerHTML=h;
}
async function loadSched(){
  const s=await api('/api/schedule');
  $('#c_url').value=s.url||'';
  wkGrid(s.weekly||[]);
  $('#cinfo').textContent=s.next_run?('المرة الجاية: '+new Date(s.next_run*1000).toLocaleString('ar-EG')):'مفيش جدول شغال';
  const sites=await api('/api/sites');
  const names=Object.keys(sites||{});
  $('#sites').innerHTML=names.length?names.map(n=>'<div class="el"><div><b>'+n+'</b><div class="u">'+sites[n].url+'</div></div><button class="alt" style="width:auto;padding:6px 10px" data-site="'+n+'">استخدم</button></div>').join(''):'<div class="muted">لسه مفيش مواقع محفوظة</div>';
}
document.addEventListener('click',e=>{const b=e.target.closest('[data-site]');if(b)useSite(b.dataset.site);});
window.useSite=async n=>{
  const sites=await api('/api/sites');
  const s=sites[n];if(!s)return;
  $('#url').value=s.url||'';$('#visitors').value=s.visitors||100;$('#duration').value=s.duration||60;
  document.querySelector('nav button[data-t="test"]').click();
};
$('#csave').onclick=async()=>{
  const weekly=[];
  for(let i=0;i<7;i++)weekly.push({d:i,on:$('#wd_'+i).checked,time:$('#wt_'+i).value||'21:00',visitors:+$('#wv_'+i).value||100});
  const j=await api('/api/schedule',{method:'POST',headers:{'Content-Type':'application/json'},
    body:JSON.stringify({weekly:weekly,url:$('#c_url').value.trim(),visitors:+$('#visitors').value||100,
      duration:+$('#duration').value||60,tz_offset_min:-new Date().getTimezoneOffset()})});
  loadSched();
  $('#cinfo').textContent=j.ok?'اتحفظ':'حصلت مشكلة';
};
$('#savesite').onclick=async()=>{
  const n=$('#site_name').value.trim();const u=$('#url').value.trim()||$('#c_url').value.trim();
  if(!n||!u){alert('اكتب اسم الموقع واللينك');return;}
  await api('/api/sites',{method:'POST',headers:{'Content-Type':'application/json'},
    body:JSON.stringify({name:n,url:u,visitors:+$('#visitors').value||100,duration:+$('#duration').value||60})});
  $('#site_name').value='';loadSched();
};
loadHist();
(async()=>{try{const s=await api('/api/status');
  if(s.state==='running'){runId=s.id;$('#live').classList.remove('hide');$('#stop').classList.remove('hide');
    $('#go').disabled=true;timer=setInterval(poll,800);paint(s);}}catch(e){}})();
</script></body></html>"""


REPORT_CSS = """
*{box-sizing:border-box}
body{margin:0;background:#eef2f4;color:#12232b;font-family:"Segoe UI",Tahoma,system-ui,sans-serif}
.wrap{max-width:900px;margin:0 auto;padding:24px 16px 60px}
h1{font-size:24px;margin:0 0 4px}
.sub{color:#5b7078;font-size:13px;margin-bottom:16px;word-break:break-all}
.card{background:#fff;border-radius:16px;padding:18px;margin-bottom:14px;box-shadow:0 2px 10px rgba(16,42,52,.07)}
.stats{display:grid;grid-template-columns:repeat(4,1fr);gap:10px}
@media(max-width:700px){.stats{grid-template-columns:1fr 1fr}}
.stat{background:#f6fafb;border-radius:12px;padding:12px}
.stat b{display:block;font-size:21px;margin-top:3px;font-variant-numeric:tabular-nums}
.stat span{font-size:12px;color:#5b7078}
table{width:100%;border-collapse:collapse;font-size:14px}
td,th{padding:7px 6px;border-bottom:1px solid #eef3f5;text-align:right}
th{font-size:12px;color:#5b7078}
h2{font-size:16px;margin:18px 0 8px}
.err{color:#b91c1c;font-size:13px;word-break:break-all}
.big{font-size:44px;font-weight:800}
.tbl{overflow-x:auto;max-width:100%}
.tbl td{white-space:nowrap}.tbl td.u{white-space:normal;overflow-wrap:anywhere;direction:ltr;text-align:left}
"""


def render_report(s, prev=None):
    bad = (s.get("errors") or 0) > 0.02 * max(1, s.get("requests") or 1)
    score = s.get("score", 0)
    verdict = ("الموقع استحمل: %s زائر دخلوا و%s طلب." % (fmt(s.get("visitors_done", 0)), fmt(s.get("requests", 0)))) \
        if not bad else ("فيه %s خطأ من %s طلب." % (fmt(s.get("errors", 0)), fmt(s.get("requests", 0))))
    rows_pages = "".join('<tr><td class="u">%s</td><td>%s</td></tr>' % (esc(p.get("url")), ms(p.get("ms")))
                         for p in (s.get("slowest_pages") or [])) or '<tr><td colspan="2">—</td></tr>'
    hv = s.get("heaviest") or {}
    heavy = ('<div class="muted" dir="ltr" style="text-align:left">%s</div><div>%.2f م.ب في %s</div>' %
             (esc(hv.get("url", "")), (hv.get("bytes") or 0) / 1048576.0, ms(hv.get("ms")))) if hv.get("url") else "—"
    errs = "".join('<div class="err">%s — <span dir="ltr">%s</span></div>' % (esc(e["error"]), esc(e["url"]))
                   for e in (s.get("err_samples") or [])) or '<div style="color:#0f766e">مفيش أخطاء</div>'
    cmp_html = ""
    if prev:
        d = (s.get("avg_ms") or 0) - (prev.get("avg_ms") or 0)
        cmp_html = '<div class="card">مقارنة باللي قبله: <b>%s%s م.ث</b> في متوسط الرد.</div>' % ("+" if d >= 0 else "", round(d, 1))
    _th = s.get("thresholds") or {}
    vcard = ""
    if _th.get("checks"):
        _items = []
        for _c in _th["checks"]:
            _err = "أخطاء" in _c["name"]
            _a = (str(_c["actual"]) + "%") if _err else ms(_c["actual"])
            _l = (str(_c["limit"]) + "%") if _err else ms(_c["limit"])
            _items.append("<div>%s: %s (الحد %s)</div>" % (esc(_c["name"]), _a, _l))
        vcard = '<div class="card"><h2>%s</h2>%s</div>' % (
            "عدّى العتبة" if _th.get("passed") else "فشل العتبة", "".join(_items))
    return """<!doctype html><html lang="ar" dir="rtl"><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1"><title>تقرير Aura Zahma</title>
<style>%s</style><div class="wrap">
<h1>تقرير Aura Zahma</h1><div class="sub">%s</div>
<div class="card"><div class="big">%s<span style="font-size:16px;color:#5b7078"> / ١٠٠</span></div>
<div>%s</div></div>
<div class="card"><div class="stats">
<div class="stat"><span>الزوار</span><b>%s</b></div>
<div class="stat"><span>الطلبات</span><b>%s</b></div>
<div class="stat"><span>أخطاء</span><b>%s</b></div>
<div class="stat"><span>متوسط الرد</span><b>%s</b></div>
<div class="stat"><span>أبطأ رد</span><b>%s</b></div>
<div class="stat"><span>٩٥٪ من الردود</span><b>%s</b></div>
<div class="stat"><span>التحميل الكامل</span><b>%s</b></div>
<div class="stat"><span>أول بايت (TTFB)</span><b>%s</b></div>
<div class="stat"><span>حجم التحميل</span><b>%.1f م.ب</b></div>
</div></div>
%s
%s
<div class="card"><h2>أبطأ ٥ صفحات</h2><div class="tbl"><table>%s</table></div></div>
<div class="card"><h2>أثقل ملف</h2>%s</div>
<div class="card"><h2>أخطاء</h2>%s</div>
<div class="card"><a href="/report/%s.pdf">تقرير PDF</a> • <a href="/api/history.csv">تصدير CSV</a> • <a href="/">رجوع</a></div>
</div></html>""" % (REPORT_CSS, esc(s.get("url", "")), score, verdict,
                   fmt(s.get("visitors_done", 0)), fmt(s.get("requests", 0)), fmt(s.get("errors", 0)),
                   ms(s.get("avg_ms")), ms(s.get("slowest_ms")), ms(s.get("p95")), ms(s.get("full_avg_ms")),
                   ms(s.get("ttfb_avg")),
                   (s.get("bytes") or 0) / 1048576.0, cmp_html, vcard, rows_pages, heavy, errs, s.get("id"))


KEY_PAGE = """<!doctype html><html lang="ar" dir="rtl"><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1"><title>Aura Zahma</title>
<style>body{margin:0;background:#0f1a20;color:#e8f1f4;font-family:"Segoe UI",Tahoma,sans-serif;
display:flex;min-height:100vh;align-items:center;justify-content:center}
.b{background:#16262e;padding:28px 22px;border-radius:18px;max-width:340px;text-align:center}
h1{margin:0 0 8px;font-size:22px}p{color:#9db4bd;font-size:14px;line-height:1.8;margin:0 0 16px}
input{width:100%;padding:12px;border-radius:12px;border:1px solid #24404c;background:#0f1a20;color:#e8f1f4;
font-size:15px;text-align:center;margin-bottom:10px}
button{width:100%;padding:12px;border:0;border-radius:12px;background:#2C99D6;color:#04141c;font-weight:700}</style>
<div class="b"><h1>Aura Zahma</h1><p>الأداة محتاجة المفتاح الخاص بيها.</p>
<form method="get" action="/"><input name="k" placeholder="المفتاح" autocomplete="off"><button>افتح</button></form></div></html>"""


class H(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"
    server_version = "AuraZahma"
    sys_version = ""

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

    def _sec_headers(self):
        n = getattr(self, "_nonce", "")
        csp = ("default-src 'self'; script-src 'self'" + (" 'nonce-%s'" % n if n else "") +
               "; style-src 'self' 'unsafe-inline'; img-src 'self' data:; font-src 'self' data:; "
               "connect-src 'self'; frame-ancestors 'none'; base-uri 'none'; form-action 'self'")
        return {"Content-Security-Policy": csp,
                "Strict-Transport-Security": "max-age=31536000; includeSubDomains",
                "X-Frame-Options": "DENY",
                "X-Content-Type-Options": "nosniff",
                "Referrer-Policy": "strict-origin-when-cross-origin",
                "Permissions-Policy": "camera=(), microphone=(), geolocation=(), payment=()"}

    def send_bytes(self, b, ctype, code=200, extra=None):
        self.send_response(code)
        self._cookie()
        for _k, _v in self._sec_headers().items():
            self.send_header(_k, _v)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(b)))
        for k, v in (extra or {}).items():
            self.send_header(k, v)
        self.end_headers()
        self.wfile.write(b)

    def send_html(self, body, code=200):
        self.send_bytes(body.encode("utf-8"), "text/html; charset=utf-8", code)

    def send_json(self, obj, code=200):
        self.send_bytes(json.dumps(obj, ensure_ascii=False).encode("utf-8"),
                        "application/json; charset=utf-8", code)

    def do_GET(self):
        p = urlsplit(self.path).path
        if p == "/healthz":
            self.send_json({"ok": True, "version": VERSION})
            return
        if p == "/api/diag":
            self.send_json({"hub": bool(HUB), "key_len": len(HUB_KEY), "access": bool(ACCESS_KEY),
                            "tg": bool(TG_TOKEN and TG_CHAT), "put_err": _LAST_ERR["put"],
                            "get_err": _LAST_ERR["get"], "slots": sorted(_MEM.keys())})
            return
        if not self._key_ok():
            self.send_html(KEY_PAGE, 401)
            return
        if p in ("/", "/index.html"):
            self._nonce = uuid.uuid4().hex
            self.send_html(INDEX.replace("<script>", '<script nonce="%s">' % self._nonce, 1))
        elif p.startswith("/report/"):
            rid = p.split("/")[-1]
            is_pdf = rid.endswith(".pdf")
            if is_pdf:
                rid = rid[:-4]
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
            elif is_pdf:
                data = pdf_report(snap, prev)
                if not data:
                    self.send_json({"error": "توليد PDF مش متاح"}, 500)
                else:
                    self.send_bytes(data, "application/pdf", 200,
                                    {"Content-Disposition": "attachment; filename=zahma-%s.pdf" % rid})
            else:
                self.send_html(render_report(snap, prev))
        elif p == "/api/status":
            r = CURRENT.get("run")
            self.send_json(r.snap() if r else {"state": "idle"})
        elif p == "/api/history":
            h = load_json(HIST, [])
            self.send_json({"items": h if isinstance(h, list) else []})
        elif p == "/api/history.csv":
            data = history_csv().encode("utf-8")
            self.send_bytes(data, "text/csv; charset=utf-8", 200,
                            {"Content-Disposition": "attachment; filename=zahma-history.csv"})
        elif p == "/api/summary":
            self.send_json(compare_last())
        elif p == "/api/sites":
            s = load_json(SITES, {})
            self.send_json(s if isinstance(s, dict) else {})
        elif p == "/api/schedule":
            c = load_json(SCHED, dict(SCHED_DEFAULT))
            out = dict(SCHED_DEFAULT)
            out.update(c if isinstance(c, dict) else {})
            self.send_json(out)
        elif p == "/api/audit/status":
            self.send_json({"state": AUD_STATE["state"], "id": AUD_STATE["id"],
                            "error": AUD_STATE["error"], "result": AUD_STATE["result"]})
        elif p == "/api/auditlist":
            lst = load_json(AUDF, [])
            self.send_json({"items": lst if isinstance(lst, list) else []})
        elif p == "/api/audit.csv":
            data = audit_csv().encode("utf-8")
            self.send_bytes(data, "text/csv; charset=utf-8", 200,
                            {"Content-Disposition": "attachment; filename=zahma-audit.csv"})
        elif p.startswith("/audit/"):
            aid = p.split("/")[-1]
            is_pdf = aid.endswith(".pdf")
            if is_pdf:
                aid = aid[:-4]
            lst = load_json(AUDF, [])
            rec = next((x for x in (lst if isinstance(lst, list) else []) if x.get("id") == aid), None)
            if not rec:
                self.send_html("<h3>مفيش فحص بالرقم ده</h3>", 404)
            elif is_pdf:
                data = aud_pdf(rec)
                if not data:
                    self.send_json({"error": "توليد PDF مش متاح"}, 500)
                else:
                    self.send_bytes(data, "application/pdf", 200,
                                    {"Content-Disposition": "attachment; filename=zahma-audit-%s.pdf" % aid})
            else:
                self.send_html(render_audit(rec))
        elif p == "/api/seclist":
            lst = load_json(SECF, [])
            self.send_json({"items": lst if isinstance(lst, list) else []})
        elif p == "/api/security.csv":
            data = security_csv().encode("utf-8")
            self.send_bytes(data, "text/csv; charset=utf-8", 200,
                            {"Content-Disposition": "attachment; filename=zahma-security.csv"})
        elif p.startswith("/security/"):
            sid = p.split("/")[-1]
            is_pdf = sid.endswith(".pdf")
            if is_pdf:
                sid = sid[:-4]
            lst = load_json(SECF, [])
            rec = next((x for x in (lst if isinstance(lst, list) else []) if x.get("id") == sid), None)
            if not rec:
                self.send_html("<h3>مفيش فحص بالرقم ده</h3>", 404)
            elif is_pdf:
                data = sec_pdf(rec)
                if not data:
                    self.send_json({"error": "توليد PDF مش متاح"}, 500)
                else:
                    self.send_bytes(data, "application/pdf", 200,
                                    {"Content-Disposition": "attachment; filename=zahma-security-%s.pdf" % sid})
            else:
                self.send_html(render_security(rec))
        elif p == "/api/measure":
            u = (parse_qs(urlsplit(self.path).query).get("url") or [""])[0].strip()
            if not u:
                self.send_json({"error": "اكتب اللينك"}, 400)
            else:
                self.send_json(measure(u))
        elif p == "/favicon.ico":
            self.send_bytes(b"", "image/x-icon", 204)
        else:
            self.send_html("<h3>مش موجود</h3>", 404)

    def do_POST(self):
        p = urlsplit(self.path).path
        n = int(self.headers.get("Content-Length") or 0)
        raw = self.rfile.read(n) if n else b"{}"
        if not self._key_ok():
            self.send_json({"error": "مفتاح غير صحيح"}, 401)
            return
        try:
            cfg = json.loads(raw.decode("utf-8") or "{}")
        except Exception:
            cfg = {}
        if p == "/api/start":
            cur = CURRENT.get("run")
            if cur and cur.state == "running":
                self.send_json({"error": "فيه اختبار شغال دلوقتي - استنى يخلص أو وقفه"})
                return
            self.send_json(start_run(cfg))
        elif p == "/api/quick":
            cur = CURRENT.get("run")
            if cur and cur.state == "running":
                self.send_json({"error": "فيه اختبار شغال دلوقتي"})
                return
            cfg2 = dict(cfg)
            cfg2.update({"visitors": 50, "duration": 30})
            self.send_json(start_run(cfg2))
        elif p == "/api/stop":
            cur = CURRENT.get("run")
            if cur:
                cur.stop()
            self.send_json({"ok": True})
        elif p == "/api/scan":
            u = (cfg.get("url") or "").strip()
            ok, msg = validate_url(u)
            if not ok:
                self.send_json({"error": msg})
                return
            if not u.startswith(("http://", "https://")):
                u = "https://" + u
            self.send_json(scan_site(u))
        elif p == "/api/audit":
            if AUD_STATE["state"] == "running":
                self.send_json({"error": "فيه فحص شامل شغال دلوقتي - استنى يخلص"})
                return
            u = (cfg.get("url") or "").strip()
            if not u:
                self.send_json({"error": "اكتب لينك الموقع"})
                return
            aid = uuid.uuid4().hex[:8]
            AUD_STATE.update({"state": "running", "id": aid, "result": None, "error": ""})

            def _run_audit():
                try:
                    res = audit_site(u, cfg.get("pages") or 5)
                    if res.get("ok"):
                        lst = load_json(AUDF, [])
                        if not isinstance(lst, list):
                            lst = []
                        lst.append(res)
                        save_json(AUDF, lst[-40:])
                        AUD_STATE.update({"state": "done", "result": res})
                    else:
                        AUD_STATE.update({"state": "error", "error": res.get("error", "حصلت مشكلة")})
                except Exception as e:
                    AUD_STATE.update({"state": "error", "error": type(e).__name__ + ": " + str(e)[:120]})
            threading.Thread(target=_run_audit, daemon=True).start()
            self.send_json({"ok": True, "id": aid})
        elif p == "/api/security":
            if not cfg.get("agree"):
                self.send_json({"error": "لازم تأكد إنك بتفحص موقعك أو موقع مسموح لك بفحصه"})
                return
            res = security_scan((cfg.get("url") or "").strip())
            if res.get("ok"):
                lst = load_json(SECF, [])
                if not isinstance(lst, list):
                    lst = []
                lst.append(res)
                save_json(SECF, lst[-50:])
            self.send_json(res)
        elif p == "/api/sites":
            name = (cfg.get("name") or "").strip()[:40]
            if not name:
                self.send_json({"error": "اسم الموقع مطلوب"})
                return
            s = load_json(SITES, {})
            if not isinstance(s, dict):
                s = {}
            s[name] = {"url": cfg.get("url", ""), "visitors": cfg.get("visitors", 100),
                       "duration": cfg.get("duration", 60), "ts": int(time.time())}
            save_json(SITES, s)
            self.send_json({"ok": True, "sites": s})
        elif p == "/api/schedule":
            cur = load_json(SCHED, dict(SCHED_DEFAULT))
            if not isinstance(cur, dict):
                cur = dict(SCHED_DEFAULT)
            for k in ("enabled", "days", "time", "url", "visitors", "duration", "concurrency",
                      "tz_offset_min", "plan_enabled", "plan", "weekly", "kbps", "mix_devices", "clicks",
                      "ramp", "thr_p95", "thr_err"):
                if k in cfg:
                    cur[k] = cfg[k]
            if cfg.get("weekly"):
                cur["enabled"] = any(w.get("on") for w in cfg["weekly"] if isinstance(w, dict))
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
    ap = argparse.ArgumentParser(description="Aura Zahma")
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
        return 1
    srv.daemon_threads = True
    threading.Thread(target=sched_loop, daemon=True).start()
    threading.Thread(target=keepalive_loop, daemon=True).start()
    print("Aura Zahma شغالة على البورت %d" % a.port)
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        print("\nقفلنا.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
