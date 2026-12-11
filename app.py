#!/usr/bin/env python3
import argparse, gzip, json, os, queue, re, ssl, sys, threading, time, urllib.request, zlib
import http.server, functools, urllib.parse
from html import escape as html_escape

try:
    from curl_cffi import requests as cffi
    HAVE_CFFI = True
except ImportError:
    HAVE_CFFI = False

START = os.environ.get("START_URL", "https://uiverse.io/").strip()
if not re.match(r"^https?://", START):
    START = "https://" + START
if not START.endswith("/"):
    START += "/"

ROOT = os.environ.get("CRAWL_ROOT", "./uiverse")
UA = ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
      "(KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36")
HEADERS = {"User-Agent": UA, "Accept": "*/*",
           "Accept-Encoding": "gzip, deflate",
           "Accept-Language": "en-US,en;q=0.9",
           "Connection": "keep-alive"}

ctx = ssl.create_default_context()
ctx.check_hostname = False
ctx.verify_mode = ssl.CERT_NONE

TEXTUAL_EXT = (".html", ".htm", ".css", ".js", ".mjs", ".cjs", ".json",
               ".map", ".svg", ".xml", ".webmanifest", ".txt", ".md")
JUNK = re.compile(r'[\s`${}()<>,\\|^\[\]]|%23|%20')

RE_ATTR = re.compile(
    r'(?:href|src|data-src|data-href|data-bg|data-url|data-img|data-image|'
    r'poster|action|formaction|background|cite|longdesc|usemap|'
    r'data-lazy|data-original|data-thumb|data-image-src)\s*=\s*'
    r'["\']([^"\']+)["\']', re.I)
RE_SRCSET = re.compile(r'(?:srcset|data-srcset|imagesrcset)\s*=\s*["\']([^"\']+)["\']', re.I)
RE_LINK = re.compile(r'<link\b[^>]*>', re.I)
RE_META = re.compile(r'<meta\b[^>]*>', re.I)
RE_STYLE = re.compile(r'<style[^>]*>(.*?)</style>', re.I | re.S)
RE_INLINE_STYLE = re.compile(r'style\s*=\s*["\']([^"\']*)["\']', re.I)
RE_CSS_URL = re.compile(r'url\(\s*["\']?([^"\')]+)["\']?\s*\)', re.I)
RE_CSS_IMPORT = re.compile(r'@import\s+(?:url\(\s*)?["\']([^"\')]+)["\']', re.I)
RE_JS_PATH = re.compile(
    r'["\'`]((?:\.{0,2}/)?[A-Za-z0-9_\-./@%+]+\.'
    r'(?:js|mjs|cjs|css|png|jpe?g|gif|svg|webp|avif|ico|woff2?|ttf|otf|eot|'
    r'mp4|webm|mp3|ogg|wav|json|webmanifest|wasm|onnx|map|pdf|glb|gltf))'
    r'(?:\?[^"\'`]*)?["\'`]', re.I)
RE_JS_IMPORT = re.compile(r'(?:import|require)\s*\(\s*["\']([^"\']+)["\']\s*\)', re.I)
RE_JS_NEWURL = re.compile(r'new\s+URL\s*\(\s*["\']([^"\']+)["\']\s*,\s*import\.meta\.url\s*\)', re.I)
RE_SRCDOC = re.compile(r'srcdoc\s*=\s*["\']([^"\']+)["\']', re.I)
RE_JSON_KEYS = re.compile(
    r'"(?:src|href|url|image|icon|logo|path|file|thumbnail|preview)"\s*:\s*'
    r'"([^"]+)"', re.I)
RE_CODE_BLOCK = re.compile(
    r'<pre[^>]*>\s*<code[^>]*>(.*?)</code>\s*</pre>'
    r'|<code[^>]*class\s*=\s*["\'][^"\']*'
    r'(?:language-|hljs|prism|shiki)[^"\']*["\'][^>]*>(.*?)</code>',
    re.I | re.S)
RE_TITLE = re.compile(r'<title[^>]*>(.*?)</title>', re.I | re.S)
RE_H1 = re.compile(r'<h1[^>]*>(.*?)</h1>', re.I | re.S)
RE_SNIP_LANG_CLASS = re.compile(
    r'class\s*=\s*["\'][^"\']*language-([A-Za-z0-9_+-]+)', re.I)


def safe_dirname(n):
    return re.sub(r'[^A-Za-z0-9._-]', '_', n)


def host_of(u):
    return urllib.parse.urlparse(u).netloc.lower()


HOST = host_of(START)
DOMAIN = HOST[4:] if HOST.startswith("www.") else HOST


def in_scope(h):
    h = h.lower()
    return h == DOMAIN or h.endswith("." + DOMAIN)


def norm_url(u, base):
    u = (u or "").strip().strip('"').strip("'")
    if not u or u.startswith(("data:", "mailto:", "tel:", "javascript:",
                              "#", "blob:", "about:")):
        return None
    try:
        absu = urllib.parse.urljoin(base, u)
        p = urllib.parse.urlparse(absu)
    except Exception:
        return None
    if p.scheme not in ("http", "https"):
        return None
    if not in_scope(p.netloc):
        return None
    if JUNK.search(p.path):
        return None
    path = p.path or "/"
    if not path.endswith("/") and "." not in path.split("/")[-1]:
        path += "/"
    return urllib.parse.urlunparse((p.scheme, p.netloc, path, "", p.query, ""))


def local_path(url):
    p = urllib.parse.urlparse(url)
    path = p.path or "/"
    if path.endswith("/") or path == "":
        path += "index.html"
    if not path.startswith("/"):
        path = "/" + path
    if p.query:
        q = re.sub(r'[^A-Za-z0-9._=-]', '_', p.query)[:80]
        path += "__" + q
    safe = "/".join(s.replace(":", "_").replace("@", "_") for s in path.split("/"))
    return os.path.join(ROOT, safe_dirname(p.netloc), safe.lstrip("/"))


def strip_tags(s):
    return re.sub(r'<[^>]+>', '', s).strip()


class HttpErr(Exception):
    pass


# Cloudflare on datacenter IPs (Render) rejects Chrome TLS fingerprints,
# but accepts Safari's. Try Safari first, then fall back.
IMPERSONATE = ("safari17_0", "safari18_0", "safari17_2_ios",
               "chrome124", "chrome131")
_cffi_target = None


def fetch(url, depth=0):
    global _cffi_target
    if HAVE_CFFI:
        targets = [_cffi_target] if _cffi_target else list(IMPERSONATE)
        last = None
        for t in targets:
            try:
                r = cffi.get(url, impersonate=t, timeout=20,
                             headers={"Accept-Language": "en-US,en;q=0.9",
                                      "Referer": START},
                             allow_redirects=True)
            except Exception as e:
                last = HttpErr(f"request failed ({t}): {e}")
                continue
            if r.status_code == 403:
                last = HttpErr(f"HTTP 403 ({t})")
                continue
            if r.status_code >= 400:
                raise HttpErr(f"HTTP {r.status_code}")
            if not _cffi_target:
                _cffi_target = t
                print(f"[fetch] using impersonate={t}", flush=True)
            return r.content, r.headers.get("Content-Type", "")
        raise last if last else HttpErr("HTTP 403")

    opener = urllib.request.build_opener(
        urllib.request.HTTPSHandler(context=ctx))
    last = None
    for _ in range(2):
        try:
            req = urllib.request.Request(url, headers=HEADERS)
            with opener.open(req, timeout=20) as r:
                data = r.read()
                enc = (r.headers.get("Content-Encoding") or "").lower().strip()
                if enc == "gzip":
                    data = gzip.decompress(data)
                elif enc == "deflate":
                    try:
                        data = zlib.decompress(data)
                    except zlib.error:
                        data = zlib.decompress(data, -zlib.MAX_WBITS)
                elif enc == "br":
                    raise HttpErr("brotli response: install curl_cffi")
                return data, r.headers.get("Content-Type", "") or ""
        except Exception as e:
            last = e
            continue
    raise last if last else HttpErr("unknown")


def extract_assets(text, base, ctype=""):
    urls = set()
    for rx in (RE_ATTR, RE_SRCDOC):
        for m in rx.finditer(text):
            n = norm_url(m.group(1), base)
            if n: urls.add(n)
    for m in RE_SRCSET.finditer(text):
        for part in m.group(1).split(","):
            bits = part.strip().split()
            if bits:
                n = norm_url(bits[0], base)
                if n: urls.add(n)
    for rx_tag in (RE_LINK, RE_META):
        for tag in rx_tag.findall(text):
            for a in RE_ATTR.finditer(tag):
                n = norm_url(a.group(1), base)
                if n: urls.add(n)
    for rx in (RE_CSS_URL, RE_CSS_IMPORT):
        for m in rx.finditer(text):
            n = norm_url(m.group(1), base)
            if n: urls.add(n)
    for m in RE_STYLE.finditer(text):
        for mm in RE_CSS_URL.finditer(m.group(1)):
            n = norm_url(mm.group(1), base)
            if n: urls.add(n)
    for m in RE_INLINE_STYLE.finditer(text):
        for mm in RE_CSS_URL.finditer(m.group(1)):
            n = norm_url(mm.group(1), base)
            if n: urls.add(n)
    for rx in (RE_JS_PATH, RE_JS_IMPORT, RE_JS_NEWURL):
        for m in rx.finditer(text):
            n = norm_url(m.group(1), base)
            if n: urls.add(n)
    if "json" in ctype or base.endswith((".json", ".webmanifest", ".map")):
        for m in RE_JSON_KEYS.finditer(text):
            n = norm_url(m.group(1), base)
            if n: urls.add(n)
    return urls


def extract_snippets(html):
    out = []
    for i, m in enumerate(RE_CODE_BLOCK.finditer(html)):
        raw = m.group(1) or m.group(2) or ""
        if not raw.strip() or len(raw) > 250_000:
            continue
        code = (raw.replace("&lt;", "<").replace("&gt;", ">")
                    .replace("&quot;", '"').replace("&#39;", "'")
                    .replace("&amp;", "&"))
        lang = ""
        mm = RE_SNIP_LANG_CLASS.search(m.group(0))
        if mm:
            lang = mm.group(1).lower()
        else:
            c = code.lstrip()
            if c.startswith("<"): lang = "html"
            elif c.startswith(("function ", "const ", "let ", "import ", "export ")): lang = "js"
            elif c.startswith(("class ", "@tailwind", ".")): lang = "css"
        out.append({"index": i, "lang": lang, "code": code})
    return out


def rewrite_links(html, page_url, file_path):
    domain = host_of(page_url)
    pat = re.compile(r'((?:https?:)?//' + re.escape(domain) + r'(?::\d+)?)([^\s"\'()<>]*)', re.I)
    def repl(m):
        full = m.group(1) + m.group(2)
        try:
            p = urllib.parse.urlparse(full if "://" in full else "https:" + full)
            target = local_path(urllib.parse.urlunparse(
                ("https", p.netloc, p.path or "/", "", p.query, "")))
            if os.path.exists(target):
                try:
                    return os.path.relpath(target, os.path.dirname(file_path))
                except Exception:
                    return m.group(0)
        except Exception:
            pass
        return m.group(0)
    return pat.sub(repl, html)


class Dash:
    def __init__(self):
        self.lock = threading.Lock()
        self.ok = self.err = self.skip = 0
        self.visited = 0
        self.bytes = 0
        self.start = time.time()
        self.samples = []
        self.log_lines = []
        self.finished = False

    def hit(self, kind, nbytes=0, visited=0, msg=None):
        with self.lock:
            if kind == "ok": self.ok += 1
            elif kind == "err": self.err += 1
            elif kind == "skip": self.skip += 1
            self.bytes += nbytes
            self.visited = visited or self.visited
            now = time.time()
            self.samples.append((now, self.ok + self.skip))
            if len(self.samples) > 400:
                self.samples = self.samples[-400:]
            if msg:
                ts = time.strftime("%H:%M:%S")
                self.log_lines.append(f"[{ts}] {msg}")
                if len(self.log_lines) > 2000:
                    self.log_lines = self.log_lines[-2000:]

    def status(self):
        with self.lock:
            elapsed = time.time() - self.start
            done = self.ok + self.skip
            rate = done / elapsed if elapsed > 0 else 0
            inst = 0.0
            if len(self.samples) >= 2:
                t0, c0 = self.samples[0]
                t1, c1 = self.samples[-1]
                if t1 > t0:
                    inst = (c1 - c0) / (t1 - t0)
            return {
                "elapsed": elapsed,
                "ok": self.ok, "skip": self.skip, "err": self.err,
                "done": done, "visited": self.visited,
                "rate_avg": rate, "rate_now": inst,
                "bytes": self.bytes, "mb": self.bytes / (1024 * 1024),
                "finished": self.finished,
                "tail": "\n".join(self.log_lines[-300:]),
            }


DASH = Dash()


DASHBOARD_HTML = r"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1.0">
<meta name="color-scheme" content="dark">
<meta name="theme-color" content="#121110">
<title>uiverse crawler — live mirror</title>
<!--
  Typeface: Source Serif 4 (SIL Open Font License)
  Live activity indicator adapted from Uiverse.io by aryamitra06
  (https://uiverse.io/aryamitra06/silent-lion-21, MIT License)
-->
<link rel="preconnect" href="https://fonts.googleapis.com">
<link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>
<link href="https://fonts.googleapis.com/css2?family=Source+Serif+4:ital,opsz,wght@0,8..60,400..700;1,8..60,400..700&display=swap" rel="stylesheet">
<style>
  :root {
    color-scheme: dark;
    --bg: #121110;
    --surface: #191715;
    --surface-2: #221f1c;
    --line: rgba(240, 233, 220, 0.10);
    --line-strong: rgba(240, 233, 220, 0.18);
    --text: #f2ece1;
    --text-2: #b6ac9c;
    --text-3: #8b8274;
    --accent: #e3a85a;
    --accent-hover: #efbd7d;
    --accent-ink: #1c1305;
    --ok: #93c1a1;
    --err: #e2907f;
    --skip: #a69c8c;
    --render: #c3b1e6;
    --radius: 14px;
    --ease: cubic-bezier(0.2, 0.7, 0.2, 1);
    --pad-x: 28px;
  }

  * { margin: 0; padding: 0; box-sizing: border-box; }

  html, body { height: 100%; }

  body {
    font-family: "Source Serif 4", Georgia, "Times New Roman", Times, serif;
    font-size: 15px;
    line-height: 1.6;
    background: var(--bg);
    color: var(--text);
    display: grid;
    grid-template-rows: auto auto 1fr auto;
    height: 100dvh;
    overflow: hidden;
    -webkit-font-smoothing: antialiased;
    text-rendering: optimizeLegibility;
    font-optical-sizing: auto;
  }

  a { touch-action: manipulation; }
  a, button { -webkit-tap-highlight-color: transparent; }

  ::selection { background: var(--accent); color: var(--accent-ink); }

  :where(a, button, [tabindex]):focus-visible {
    outline: 2px solid var(--accent);
    outline-offset: 2px;
    border-radius: 4px;
  }

  .skip-link {
    position: absolute;
    left: 16px;
    top: -48px;
    z-index: 10;
    padding: 8px 14px;
    background: var(--accent);
    color: var(--accent-ink);
    font-weight: 700;
    text-decoration: none;
    border-radius: 8px;
    transition: top 120ms var(--ease);
  }
  .skip-link:focus { top: 12px; }

  /* ---------- Top bar ---------- */

  .topbar {
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 24px;
    padding: 18px max(var(--pad-x), env(safe-area-inset-left)) 18px max(var(--pad-x), env(safe-area-inset-right));
    border-bottom: 1px solid var(--line);
    background: var(--bg);
  }

  .brand {
    display: flex;
    align-items: center;
    gap: 12px;
    min-width: 0;
  }

  .mark {
    flex: none;
    display: inline-flex;
    color: var(--accent);
  }

  .brand-text { min-width: 0; }

  .brand h1 {
    font-size: 21px;
    font-weight: 700;
    letter-spacing: -0.01em;
    line-height: 1.15;
    text-wrap: balance;
  }

  .brand .subtitle {
    margin-top: 2px;
    font-size: 12.5px;
    color: var(--text-3);
    line-height: 1.3;
  }

  .top-actions {
    display: flex;
    align-items: center;
    gap: 10px;
    flex: none;
  }

  .state-pill {
    display: inline-flex;
    align-items: center;
    gap: 9px;
    height: 38px;
    padding: 0 14px;
    border: 1px solid var(--line);
    border-radius: 8px;
    background: var(--surface);
    color: var(--ok);
    font-size: 13px;
    font-weight: 600;
    white-space: nowrap;
  }

  .state-pill[data-state="finished"] {
    color: var(--accent);
    border-color: var(--line-strong);
  }

  .state-pill[data-state="finished"] .loader { display: none; }

  /* Activity bars, adapted from the Uiverse loader */
  .loader {
    display: inline-flex;
    align-items: center;
    gap: 3px;
    height: 20px;
  }

  .loader .bar {
    display: block;
    width: 2px;
    height: 11px;
    border-radius: 2px;
    background: currentColor;
    animation: bar-pulse 1s linear infinite;
  }

  .loader .bar:nth-child(2) {
    height: 17px;
    animation-delay: 0.25s;
  }

  .loader .bar:nth-child(3) { animation-delay: 0.5s; }

  @keyframes bar-pulse {
    20% { transform: scaleY(1.5); }
    40% { transform: scaleY(1); }
  }

  .download {
    display: inline-flex;
    align-items: center;
    justify-content: center;
    gap: 8px;
    height: 38px;
    padding: 0 16px;
    border-radius: 8px;
    background: var(--accent);
    color: var(--accent-ink);
    font-size: 13px;
    font-weight: 700;
    text-decoration: none;
    white-space: nowrap;
    transition: background-color 120ms var(--ease);
  }

  .download:hover { background: var(--accent-hover); }

  .download svg { flex: none; }

  .download.disabled {
    background: transparent;
    border: 1px solid var(--line);
    color: var(--text-3);
    pointer-events: none;
    font-weight: 600;
  }

  /* ---------- Overview ---------- */

  .overview {
    display: grid;
    gap: 16px;
    padding: 18px max(var(--pad-x), env(safe-area-inset-left)) 20px max(var(--pad-x), env(safe-area-inset-right));
    border-bottom: 1px solid var(--line);
  }

  .metrics {
    display: grid;
    grid-template-columns: repeat(4, minmax(0, 1fr));
    border: 1px solid var(--line);
    border-radius: 12px;
    background: var(--surface);
    overflow: hidden;
  }

  .metric {
    padding: 12px 20px;
    min-width: 0;
  }

  .metric + .metric { border-left: 1px solid var(--line); }

  .metric .label {
    display: block;
    font-size: 12px;
    color: var(--text-3);
    line-height: 1.3;
  }

  .metric .value {
    display: block;
    margin-top: 2px;
    font-size: 21px;
    font-weight: 700;
    line-height: 1.1;
    color: var(--text);
    font-variant-numeric: tabular-nums;
    font-feature-settings: "tnum" 1;
  }

  .metric .unit {
    margin-left: 2px;
    font-size: 12.5px;
    font-weight: 400;
    color: var(--text-3);
  }

  .metric .value.is-ok { color: var(--ok); }
  .metric .value.is-err { color: var(--err); }
  .metric .value.is-accent { color: var(--accent); }

  .progress-head {
    display: flex;
    align-items: baseline;
    justify-content: space-between;
    gap: 12px;
  }

  .progress-head .label {
    font-size: 12.5px;
    color: var(--text-2);
  }

  .progress-head .pct {
    font-size: 19px;
    font-weight: 700;
    color: var(--accent);
    font-variant-numeric: tabular-nums;
    font-feature-settings: "tnum" 1;
    line-height: 1.1;
  }

  .track {
    margin-top: 8px;
    height: 8px;
    border-radius: 4px;
    background: var(--surface-2);
    border: 1px solid var(--line);
    overflow: hidden;
  }

  #bar {
    height: 100%;
    width: 100%;
    border-radius: 3px;
    background: var(--accent);
    transform: scaleX(0);
    transform-origin: left center;
    transition: transform 400ms var(--ease);
  }

  /* ---------- Activity ledger ---------- */

  .workspace {
    display: flex;
    min-height: 0;
    padding: 16px max(var(--pad-x), env(safe-area-inset-left)) 0 max(var(--pad-x), env(safe-area-inset-right));
  }

  .ledger {
    display: flex;
    flex-direction: column;
    flex: 1;
    min-height: 0;
    background: var(--surface);
    border: 1px solid var(--line);
    border-radius: var(--radius);
    overflow: hidden;
  }

  .ledger-head {
    display: flex;
    align-items: baseline;
    justify-content: space-between;
    gap: 16px;
    padding: 13px 18px;
    border-bottom: 1px solid var(--line);
    flex: none;
  }

  .ledger-head h2 {
    font-size: 15px;
    font-weight: 600;
    line-height: 1.3;
    text-wrap: balance;
  }

  .ledger-meta {
    display: flex;
    align-items: baseline;
    gap: 18px;
    font-size: 12.5px;
    color: var(--text-3);
    font-variant-numeric: tabular-nums;
    font-feature-settings: "tnum" 1;
  }

  #log {
    flex: 1;
    min-height: 0;
    overflow-y: auto;
    overscroll-behavior: contain;
    scrollbar-gutter: stable;
    padding: 6px 0;
    scrollbar-width: thin;
    scrollbar-color: var(--surface-2) transparent;
  }

  #log::-webkit-scrollbar { width: 10px; }
  #log::-webkit-scrollbar-track { background: transparent; }
  #log::-webkit-scrollbar-thumb {
    background: var(--surface-2);
    border: 3px solid var(--surface);
    border-radius: 10px;
  }

  .log-row {
    display: grid;
    grid-template-columns: 62px 46px minmax(0, 1fr);
    gap: 10px;
    padding: 5px 18px;
    font-size: 13.5px;
    line-height: 1.5;
    border-left: 2px solid transparent;
    content-visibility: auto;
    contain-intrinsic-size: auto 28px;
  }

  .log-row:hover { background: rgba(240, 233, 220, 0.025); }

  .log-row .time {
    color: var(--text-3);
    font-variant-numeric: tabular-nums;
    font-feature-settings: "tnum" 1;
    font-size: 12.5px;
    line-height: 1.62;
  }

  .log-row .tag {
    font-size: 11.5px;
    font-weight: 600;
    line-height: 1.8;
    color: var(--text-3);
  }

  .log-row .msg {
    min-width: 0;
    overflow-wrap: anywhere;
    color: var(--text-2);
  }

  .log-row.is-ok .tag { color: var(--ok); }
  .log-row.is-err .tag { color: var(--err); }
  .log-row.is-err .msg { color: var(--err); }
  .log-row.is-skip .tag { color: var(--skip); }
  .log-row.is-skip .msg { color: var(--text-3); }
  .log-row.is-render .tag { color: var(--render); }
  .log-row.is-render .msg { color: var(--render); }

  .log-empty {
    display: flex;
    align-items: center;
    gap: 12px;
    padding: 28px 18px;
    color: var(--text-3);
    font-size: 13.5px;
  }

  .log-empty .loader { color: var(--accent); }

  /* ---------- Footer ---------- */

  footer {
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 12px 24px;
    flex-wrap: wrap;
    padding: 11px max(var(--pad-x), env(safe-area-inset-left)) max(11px, env(safe-area-inset-bottom)) max(var(--pad-x), env(safe-area-inset-right));
    border-top: 1px solid var(--line);
    font-size: 12.5px;
    color: var(--text-3);
    flex: none;
  }

  .footer-group {
    display: flex;
    align-items: baseline;
    gap: 20px;
    flex-wrap: wrap;
  }

  footer .value {
    color: var(--text-2);
    font-weight: 600;
    font-variant-numeric: tabular-nums;
    font-feature-settings: "tnum" 1;
  }

  #dl-hint { text-align: right; }

  .sr-only {
    position: absolute;
    width: 1px;
    height: 1px;
    padding: 0;
    margin: -1px;
    overflow: hidden;
    clip: rect(0, 0, 0, 0);
    white-space: nowrap;
    border: 0;
  }

  /* ---------- Responsive ---------- */

  @media (max-width: 860px) {
    :root { --pad-x: 20px; }
    .topbar { gap: 16px; padding-top: 16px; padding-bottom: 16px; }
    .overview { padding-top: 16px; padding-bottom: 18px; }
    .workspace { padding-top: 14px; }
    footer { padding-top: 10px; padding-bottom: max(10px, env(safe-area-inset-bottom)); }
    .brand h1 { font-size: 19px; }
  }

  @media (max-width: 640px) {
    .topbar { flex-wrap: wrap; }
    .top-actions { width: 100%; justify-content: space-between; }

    .metrics { grid-template-columns: repeat(2, minmax(0, 1fr)); }
    .metric { padding: 11px 16px; }
    .metric + .metric { border-left: 0; }
    .metric:nth-child(even) { border-left: 1px solid var(--line); }
    .metric:nth-child(n + 3) { border-top: 1px solid var(--line); }
    .metric .value { font-size: 19px; }

    .ledger-meta .refresh { display: none; }

    .log-row {
      grid-template-columns: 56px 40px minmax(0, 1fr);
      gap: 8px;
      padding: 5px 14px;
      font-size: 12.5px;
    }
    .log-row .time { font-size: 12px; line-height: 1.7; }
    .log-row .tag { font-size: 11px; line-height: 1.9; }

    .ledger-head { padding: 12px 14px; }
    #dl-hint { text-align: left; }
  }

  @media (prefers-reduced-motion: reduce) {
    *, *::before, *::after {
      animation-duration: 0.001ms !important;
      animation-iteration-count: 1 !important;
      transition-duration: 0.001ms !important;
    }
  }
</style>
</head>
<body>

<a class="skip-link" href="#log">Skip to activity</a>

<header class="topbar">
  <div class="brand">
    <span class="mark" aria-hidden="true">
      <svg width="24" height="24" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.5">
        <rect x="3" y="3" width="7" height="7" rx="1.5"></rect>
        <rect x="14" y="3" width="7" height="7" rx="1.5" fill="currentColor" stroke="none"></rect>
        <rect x="3" y="14" width="7" height="7" rx="1.5" fill="currentColor" stroke="none"></rect>
        <rect x="14" y="14" width="7" height="7" rx="1.5"></rect>
      </svg>
    </span>
    <div class="brand-text">
      <h1 translate="no">uiverse crawler</h1>
      <p class="subtitle">Live mirror of uiverse.io</p>
    </div>
  </div>

  <div class="top-actions">
    <span class="state-pill" id="state-pill" data-state="running">
      <span class="loader" aria-hidden="true">
        <span class="bar"></span><span class="bar"></span><span class="bar"></span>
      </span>
      <span id="state">running</span>
    </span>
    <a class="download disabled" id="dl" href="/download.zip" aria-disabled="true" aria-describedby="dl-hint" tabindex="-1" title="Available when the crawl finishes">
      <svg width="16" height="16" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">
        <path d="M12 4v11m0 0 4-4m-4 4-4-4"></path>
        <path d="M5 19h14"></path>
      </svg>
      <span>Download .zip</span>
    </a>
  </div>
</header>

<section class="overview" aria-label="Crawl overview">
  <dl class="metrics">
    <div class="metric">
      <dt class="label">Done</dt>
      <dd class="value is-accent" id="done">0</dd>
    </div>
    <div class="metric">
      <dt class="label">Mirrored</dt>
      <dd class="value is-ok" id="ok">0</dd>
    </div>
    <div class="metric">
      <dt class="label">Errors</dt>
      <dd class="value is-err" id="err">0</dd>
    </div>
    <div class="metric">
      <dt class="label">Rate</dt>
      <dd class="value"><span id="rate">0.0</span><span class="unit">/s</span></dd>
    </div>
  </dl>

  <div class="progress-block">
    <div class="progress-head">
      <span class="label" id="progress-label">Progress</span>
      <span class="pct" id="pct">0%</span>
    </div>
    <div class="track" id="track" role="progressbar" aria-labelledby="progress-label" aria-valuemin="0" aria-valuemax="100" aria-valuenow="0">
      <div id="bar"></div>
    </div>
  </div>
</section>

<main class="workspace">
  <section class="ledger" aria-labelledby="ledger-title">
    <div class="ledger-head">
      <h2 id="ledger-title">Activity</h2>
      <div class="ledger-meta">
        <span id="log-count">0 events</span>
        <span class="refresh">refreshes twice a second</span>
      </div>
    </div>
    <div id="log" role="log" aria-live="off" tabindex="0">
      <div class="log-empty">
        <span class="loader" aria-hidden="true"><span class="bar"></span><span class="bar"></span><span class="bar"></span></span>
        <span>Waiting for the first page…</span>
      </div>
    </div>
  </section>
</main>

<footer>
  <div class="footer-group">
    <span><span id="elapsed">00:00:00</span> elapsed</span>
    <span><span class="value" id="mb">0.0</span> MB downloaded</span>
    <span><span class="value" id="visited">0</span> pages visited</span>
  </div>
  <span id="dl-hint">The .zip unlocks when the crawl finishes</span>
</footer>

<div class="sr-only" id="announcer" role="status" aria-live="polite"></div>

<script>
(function () {
  var el = {
    done: document.getElementById('done'),
    ok: document.getElementById('ok'),
    err: document.getElementById('err'),
    rate: document.getElementById('rate'),
    bar: document.getElementById('bar'),
    track: document.getElementById('track'),
    pct: document.getElementById('pct'),
    log: document.getElementById('log'),
    logCount: document.getElementById('log-count'),
    elapsed: document.getElementById('elapsed'),
    mb: document.getElementById('mb'),
    visited: document.getElementById('visited'),
    state: document.getElementById('state'),
    statePill: document.getElementById('state-pill'),
    dl: document.getElementById('dl'),
    dlHint: document.getElementById('dl-hint'),
    announcer: document.getElementById('announcer')
  };

  var lastTail = null;
  var lastFinished = null;
  var timer = null;
  var inFlight = false;

  var FILE = /^\[(\d{2}:\d{2}:\d{2})\]\s*(.*)$/;
  var TAGGED = /^(OK|SKIP|ERR|RENDER)\b\s*(.*)$/;
  var CLASSES = { OK: 'is-ok', SKIP: 'is-skip', ERR: 'is-err', RENDER: 'is-render' };

  function escapeHtml(s) {
    return s.replace(/[&<>]/g, function (c) {
      return { '&': '&amp;', '<': '&lt;', '>': '&gt;' }[c];
    });
  }

  function emptyState(text) {
    return '<div class="log-empty">' +
      '<span class="loader" aria-hidden="true"><span class="bar"></span><span class="bar"></span><span class="bar"></span></span>' +
      '<span>' + escapeHtml(text) + '</span></div>';
  }

  function rowHtml(line) {
    var time = '';
    var rest = line;
    var m = FILE.exec(line);
    if (m) { time = m[1]; rest = m[2]; }

    var tag = '';
    var msg = rest;
    var t = TAGGED.exec(rest);
    if (t) { tag = t[1]; msg = t[2]; }

    var cls = CLASSES[tag] ? ' ' + CLASSES[tag] : '';
    return '<div class="log-row' + cls + '">' +
      '<span class="time">' + escapeHtml(time) + '</span>' +
      '<span class="tag">' + escapeHtml(tag) + '</span>' +
      '<span class="msg">' + escapeHtml(msg) + '</span>' +
      '</div>';
  }

  function renderLog(tail) {
    if (tail === lastTail) return;
    lastTail = tail;

    var nearBottom = el.log.scrollHeight - el.log.scrollTop - el.log.clientHeight < 40;
    var lines = (tail || '').split('\n');
    var html = '';
    var count = 0;

    for (var i = 0; i < lines.length; i++) {
      if (!lines[i]) continue;
      count++;
      html += rowHtml(lines[i]);
    }

    el.log.innerHTML = html || emptyState('Waiting for the first page…');
    el.logCount.textContent = count + (count === 1 ? ' event' : ' events');
    if (nearBottom) el.log.scrollTop = el.log.scrollHeight;
  }

  function setFinishedUI(finished) {
    el.statePill.dataset.state = finished ? 'finished' : 'running';
    el.state.textContent = finished ? 'finished' : 'running';
    el.dl.classList.toggle('disabled', !finished);
    el.dl.setAttribute('aria-disabled', String(!finished));

    if (finished) {
      el.dl.removeAttribute('tabindex');
      el.dl.removeAttribute('title');
      el.dlHint.textContent = 'Mirror ready to download';
    } else {
      el.dl.setAttribute('tabindex', '-1');
      el.dl.setAttribute('title', 'Available when the crawl finishes');
      el.dlHint.textContent = 'The .zip unlocks when the crawl finishes';
    }

    if (lastFinished !== null && lastFinished !== finished) {
      el.announcer.textContent = finished
        ? 'Crawl finished. The mirror is ready to download.'
        : 'Crawl is running again.';
    }
    lastFinished = finished;
  }

  function formatCount(n) {
    return Number(n || 0).toLocaleString('en-US');
  }

  function update(s) {
    if (!s) return;

    el.done.textContent = formatCount(s.done);
    el.ok.textContent = formatCount(s.ok);
    el.err.textContent = formatCount(s.err);
    el.rate.textContent = Number(s.rate_now || 0).toFixed(1);
    el.elapsed.textContent = s.elapsed_hms || '00:00:00';
    el.mb.textContent = Number(s.mb || 0).toFixed(1);
    el.visited.textContent = formatCount(s.visited);

    var pct = Math.max(0, Math.min(100, Number(s.pct) || 0));
    el.bar.style.transform = 'scaleX(' + pct / 100 + ')';
    el.pct.textContent = Math.round(pct) + '%';
    el.track.setAttribute('aria-valuenow', String(Math.round(pct)));

    renderLog(s.tail || '');
    setFinishedUI(!!s.finished);
  }

  function schedule() {
    clearTimeout(timer);
    timer = setTimeout(poll, 500);
  }

  function poll() {
    if (inFlight || document.hidden) return;
    inFlight = true;

    fetch('/status.json', { cache: 'no-store' })
      .then(function (r) {
        if (!r.ok) throw new Error('status ' + r.status);
        return r.json();
      })
      .then(update)
      .catch(function () { /* keep the last good state */ })
      .then(function () {
        inFlight = false;
        schedule();
      });
  }

  document.addEventListener('visibilitychange', function () {
    if (!document.hidden) poll();
  });

  el.dl.addEventListener('click', function (e) {
    if (el.dl.getAttribute('aria-disabled') === 'true') e.preventDefault();
  });

  poll();
})();
</script>
</body>
</html>"""


class Job:
    def __init__(self, max_urls=0):
        self.visited = set()
        self.q = queue.Queue()
        self.lock = threading.Lock()
        self.count = self.ok = self.err = 0
        self.max_urls = max_urls

        base = os.path.join(ROOT, safe_dirname(HOST))
        self.snippets_dir = os.path.join(ROOT, "_snippets", safe_dirname(HOST))
        self.gallery_dir = os.path.join(ROOT, "_gallery", safe_dirname(HOST))
        self.meta_dir = os.path.join(ROOT, "_meta", safe_dirname(HOST))
        self.errors_path = os.path.join(base, "_errors.log")
        for d in (base, self.snippets_dir, self.gallery_dir, self.meta_dir):
            os.makedirs(d, exist_ok=True)
        self.index_path = os.path.join(self.snippets_dir, "INDEX.md")
        self._index_lock = threading.Lock()
        if not os.path.exists(self.index_path):
            with open(self.index_path, "w", encoding="utf-8") as f:
                f.write(f"# Snippets — {HOST}\n\n")
        self._existing = set()
        self._preload_existing()

    def _preload_existing(self):
        site_root = os.path.join(ROOT, safe_dirname(HOST))
        if not os.path.isdir(site_root):
            return
        for dirpath, _, files in os.walk(site_root):
            for name in files:
                self._existing.add(os.path.join(dirpath, name))

    def add(self, u):
        with self.lock:
            if u in self.visited:
                return
            if self.max_urls and len(self.visited) >= self.max_urls:
                return
            self.visited.add(u)
        self.q.put(u)

    def _log_err(self, url, msg):
        try:
            with open(self.errors_path, "a", encoding="utf-8") as f:
                f.write(f"{url}\t{msg}\n")
        except Exception:
            pass

    def process(self, url):
        lp = local_path(url)
        os.makedirs(os.path.dirname(lp), exist_ok=True)
        ext = os.path.splitext(lp)[1].lower()

        if lp in self._existing or os.path.isfile(lp):
            try:
                with open(lp, "rb") as f:
                    data = f.read()
            except Exception:
                data = b""
            with self.lock:
                self.count += 1
                self.ok += 1
            DASH.hit("skip", len(data), len(self.visited), f"SKIP {url}")
            ctype = ""
        else:
            try:
                data, ctype = fetch(url)
            except Exception as e:
                with self.lock:
                    self.err += 1
                self._log_err(url, str(e))
                DASH.hit("err", 0, len(self.visited), f"ERR  {url} {e}")
                return
            with open(lp, "wb") as f:
                f.write(data)
            self._existing.add(lp)
            with self.lock:
                self.count += 1
                self.ok += 1
            DASH.hit("ok", len(data), len(self.visited), f"OK   {url}")

        textual = ext in TEXTUAL_EXT or any(
            k in (ctype or "").lower() for k in
            ("text", "json", "javascript", "css", "xml", "svg",
             "webmanifest", "x-javascript"))
        if not textual or not data:
            return

        try:
            text = data.decode("utf-8", errors="replace")
        except Exception:
            text = ""

        assets = extract_assets(text, url, ctype)
        for a in assets:
            self.add(a)

        if "html" in (ctype or "").lower() or ext in (".html", ".htm"):
            title_m = RE_TITLE.search(text) or RE_H1.search(text)
            page_title = strip_tags(title_m.group(1)) if title_m else ""
            snips = extract_snippets(text)
            self._save_snippets(url, page_title, snips)
            try:
                new_html = rewrite_links(text, url, lp)
                with open(lp, "w", encoding="utf-8") as f:
                    f.write(new_html)
            except Exception:
                pass

    def _save_snippets(self, page_url, page_title, snippets):
        if not snippets:
            return
        slug = (urllib.parse.urlparse(page_url).path or "/").strip("/").replace("/", "__") or "index"
        q = urllib.parse.urlparse(page_url).query
        if q:
            slug += "__" + re.sub(r'[^A-Za-z0-9]', "_", q)[:40]
        for sn in snippets:
            lang = sn["lang"] or "txt"
            fn_txt = f"{slug}__snip{sn['index']:03d}.{lang}.txt"
            txt_path = os.path.join(self.snippets_dir, fn_txt)
            with open(txt_path, "w", encoding="utf-8") as f:
                f.write(sn["code"])
            with self._index_lock:
                with open(self.index_path, "a", encoding="utf-8") as f:
                    f.write(f"## {sn['index']:03d} · `{sn['lang'] or '?'}` · {page_title or page_url}\n\n")
                    f.write(f"- source : <{page_url}>\n")
                    f.write(f"- txt    : `{os.path.relpath(txt_path, self.snippets_dir)}`\n\n")
                    f.write("```" + (sn['lang'] or "") + "\n")
                    f.write(sn["code"][:800])
                    if len(sn["code"]) > 800:
                        f.write("\n… (truncated)")
                    f.write("\n```\n\n")

    def run(self):
        self.add(START)
        while True:
            try:
                url = self.q.get(timeout=0.1)
            except queue.Empty:
                with self.lock:
                    if self.q.empty():
                        return
                continue
            try:
                self.process(url)
            except Exception as e:
                with self.lock:
                    self.err += 1
                self._log_err(url, f"unexpected: {e}")
                DASH.hit("err", 0, len(self.visited), f"ERR  {url} {e}")
            finally:
                self.q.task_done()


def make_zip():
    zip_path = os.path.join(ROOT, "uiverse.zip")
    if os.path.exists(zip_path):
        try: os.remove(zip_path)
        except Exception: pass
    import zipfile
    with zipfile.ZipFile(zip_path, "w", zipfile.ZIP_DEFLATED, compresslevel=6) as zf:
        for dirpath, _, files in os.walk(ROOT):
            for name in files:
                if name == "uiverse.zip":
                    continue
                full = os.path.join(dirpath, name)
                arc = os.path.relpath(full, ROOT)
                zf.write(full, arc)
    return zip_path


def _diag_fetch(label, fn):
    t0 = time.time()
    try:
        data, ctype = fn()
        return {
            "mode": label, "result": "ok", "bytes": len(data),
            "content_type": (ctype or "")[:80],
            "ms": int((time.time() - t0) * 1000),
        }
    except Exception as e:
        return {
            "mode": label, "result": "error", "error": str(e)[:240],
            "ms": int((time.time() - t0) * 1000),
        }


def diag_report():
    info = {
        "python": sys.version.split()[0],
        "have_cffi": HAVE_CFFI,
        "cffi_version": None,
        "start_url": START,
        "tests": [],
    }
    if HAVE_CFFI:
        try:
            import curl_cffi as _cc
            info["cffi_version"] = getattr(_cc, "__version__", None)
        except Exception:
            pass

    def _cffi(target):
        def run():
            r = cffi.get(START, impersonate=target, timeout=12,
                         headers={"Accept-Language": "en-US,en;q=0.9"},
                         allow_redirects=True)
            if r.status_code >= 400:
                raise HttpErr(f"HTTP {r.status_code}")
            return r.content, r.headers.get("Content-Type", "")
        return run

    if HAVE_CFFI:
        for t in ("chrome120", "chrome124", "safari17_0"):
            info["tests"].append(_diag_fetch("cffi:" + t, _cffi(t)))

    def _plain():
        req = urllib.request.Request(START, headers=HEADERS)
        with urllib.request.urlopen(req, timeout=12, context=ctx) as r:
            return r.read(), r.headers.get("Content-Type", "")

    info["tests"].append(_diag_fetch("urllib", _plain))
    return info


def dashboard_server(port, host="0.0.0.0"):
    from http.server import BaseHTTPRequestHandler

    class DashHandler(BaseHTTPRequestHandler):
        def log_message(self, *a): pass
        def do_HEAD(self):
            if self.path in ("/", "/index.html", "/healthz", "/status.json", "/diag"):
                self.send_response(200)
                self.send_header("Content-Type", "text/html; charset=utf-8" if self.path in ("/", "/index.html") else "application/json")
                self.end_headers()
            else:
                self.send_response(404)
                self.end_headers()
        def do_GET(self):
            if self.path in ("/", "/index.html"):
                body = DASHBOARD_HTML.encode("utf-8")
                self.send_response(200)
                self.send_header("Content-Type", "text/html; charset=utf-8")
                self.send_header("Cache-Control", "no-store")
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body)
            elif self.path == "/healthz":
                payload = {
                    "ok": True,
                    "finished": DASH.finished,
                    "ok_pages": DASH.ok,
                    "errors": DASH.err,
                    "visited": DASH.visited,
                }
                body = json.dumps(payload).encode("utf-8")
                self.send_response(200)
                self.send_header("Content-Type", "application/json")
                self.send_header("Cache-Control", "no-store")
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body)
            elif self.path == "/diag":
                body = json.dumps(diag_report(), indent=2).encode("utf-8")
                self.send_response(200)
                self.send_header("Content-Type", "application/json")
                self.send_header("Cache-Control", "no-store")
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body)
            elif self.path == "/favicon.ico":
                self.send_response(204)
                self.end_headers()
            elif self.path == "/status.json":
                s = DASH.status()
                h = int(s["elapsed"] // 3600)
                m = int((s["elapsed"] % 3600) // 60)
                sec = int(s["elapsed"] % 60)
                pct = 100.0 * s["done"] / max(1, s["visited"])
                payload = {
                    "elapsed_hms": f"{h:02d}:{m:02d}:{sec:02d}",
                    "ok": s["ok"], "skip": s["skip"], "err": s["err"],
                    "done": s["done"], "visited": s["visited"],
                    "rate_now": s["rate_now"], "rate_avg": s["rate_avg"],
                    "mb": s["mb"], "pct": pct, "finished": s["finished"],
                    "tail": s["tail"],
                }
                body = json.dumps(payload).encode("utf-8")
                self.send_response(200)
                self.send_header("Content-Type", "application/json")
                self.send_header("Cache-Control", "no-store")
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body)
            elif self.path == "/download.zip":
                zip_path = os.path.join(ROOT, "uiverse.zip")
                if not os.path.exists(zip_path):
                    self.send_response(404)
                    self.send_header("Content-Type", "text/plain")
                    self.end_headers()
                    self.wfile.write(b"zip not ready yet")
                    return
                self.send_response(200)
                self.send_header("Content-Type", "application/zip")
                self.send_header("Content-Disposition", 'attachment; filename="uiverse.zip"')
                self.send_header("Content-Length", str(os.path.getsize(zip_path)))
                self.end_headers()
                with open(zip_path, "rb") as f:
                    while True:
                        chunk = f.read(65536)
                        if not chunk: break
                        self.wfile.write(chunk)
            else:
                self.send_response(404); self.end_headers()

    srv = http.server.ThreadingHTTPServer((host, port), DashHandler)
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    print(f"Dashboard: http://{host}:{port}/", flush=True)
    return srv


def main():
    global ROOT
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default=ROOT)
    ap.add_argument("--host", default=os.environ.get("HOST", "0.0.0.0"))
    ap.add_argument("--threads-per-site", type=int,
                    default=int(os.environ.get("THREADS_PER_SITE", "256")))
    ap.add_argument("--max-urls", type=int,
                    default=int(os.environ.get("MAX_URLS", "0")))
    ap.add_argument("--dash-port", type=int,
                    default=int(os.environ.get("PORT", "9090")))
    ap.add_argument("--zip-at-end", action="store_true", default=True)
    args = ap.parse_args()
    ROOT = args.root

    if not HAVE_CFFI:
        print("WARNING: curl_cffi not installed — Cloudflare will block you.", file=sys.stderr, flush=True)
        print("  pip install -r requirements.txt", file=sys.stderr, flush=True)

    os.makedirs(ROOT, exist_ok=True)
    dashboard_server(args.dash_port, args.host)
    print(f"Crawling {START} | root={ROOT} | threads={args.threads_per_site} "
          f"| max_urls={args.max_urls}", flush=True)

    job = Job(max_urls=args.max_urls)
    t0 = time.time()
    ws = [threading.Thread(target=job.run, daemon=True)
          for _ in range(args.threads_per_site)]
    for t in ws:
        t.start()
    for t in ws:
        t.join()
    DASH.finished = True
    print(f"\nDONE {HOST}  ok={job.ok} err={job.err} visited={len(job.visited)} "
          f"in {time.time()-t0:.1f}s")

    if args.zip_at_end:
        zp = make_zip()
        print(f"ZIP: {zp} ({os.path.getsize(zp)/(1024*1024):.1f} MB)")

    print(f"Dashboard still running on :{args.dash_port}/ — Ctrl+C to exit")
    try:
        while True:
            time.sleep(1)
    except KeyboardInterrupt:
        pass


if __name__ == "__main__":
    main()