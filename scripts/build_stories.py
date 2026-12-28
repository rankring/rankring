#!/usr/bin/env python3
"""
RANKRING — Los Angeles Press Corps Broadsheet & AI-SEO Pipeline (`scripts/build_stories.py`).
License: Apache-2.0

Compiles every Los Angeles Press Corps dispatch (`news/<slug>.md` + `news/<slug>.dossier.json`)
from ONE canonical AST into:
  - `docs/stories/<slug>/index.html`   (Magazine editorial layout, `og.svg` cover frame, plain-English
                                        TL;DR + exact `[propext]` receipt strip, JSON-LD NewsArticle +
                                        ScholarlyArticle + Dataset, "More Dispatches" shelf, sticky CTA)
  - `docs/stories/<slug>/index.md`     (Clean plain-text Markdown twin)
  - `docs/stories/<slug>/dossier.json` (Machine-verifiable Cold-Critic receipt dossier)
  - `docs/stories/<slug>/og.svg`       (1200x630 crisp Forged-Stone human-headline social card)
  - `docs/stories/index.html`          (Newspaper broadsheet masthead, pinned Cover Story spread,
                                        section filter tabs, 2-column magazine grid)
  - `docs/feed.xml`                    (Atom 1.0 syndication feed)
  - `docs/sitemap.xml`                 (Canonical sitemap)
  - `docs/llms.txt` & `docs/llms-full.txt`
  - `docs/.well-known/rankring.json`
  - `docs/news.json`                   (Human-first live wire + desktop Press Corps feed)
"""
from __future__ import annotations

import html
import json
import math
import re
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Dict, List

ROOT = Path(__file__).resolve().parent.parent
NEWS_DIR = ROOT / "news"
DOCS_DIR = ROOT / "docs"
STORIES_DIR = DOCS_DIR / "stories"
WELL_KNOWN_DIR = DOCS_DIR / ".well-known"
STORIES_DIR.mkdir(parents=True, exist_ok=True)
WELL_KNOWN_DIR.mkdir(parents=True, exist_ok=True)

SITE_BASE = "https://rankring.org"
FIGHT_BASE = "https://rankring.fun"
REPO_BASE = "https://github.com/rankring/rankring"

COVER_SLUG = "octonions-27-chrome"


def render_math_unicode(expr: str) -> str:
    """Deterministic zero-dependency TeX-to-Unicode/HTML converter for story prose."""
    s = expr.strip()
    repl = [
        (r"\mathbb{Z}", "ℤ"), (r"\mathbb{Q}", "ℚ"), (r"\mathbb{R}", "ℝ"),
        (r"\mathbb{C}", "ℂ"), (r"\mathbb{F}", "𝔽"), (r"\mathbb{O}", "𝒪"),
        (r"\mathbb{S}", "𝕊"), (r"\mathbb{H}", "ℍ"),
        (r"\mathfrak{sl}", "sl"), (r"\mathfrak{so}", "so"),
        (r"\cong", "≅"), (r"\otimes", "⊗"), (r"\times", "×"),
        (r"\le", "≤"), (r"\ge", "≥"), (r"\neq", "≠"), (r"\top", "⊤"),
        (r"\rightarrow", "→"), (r"\to", "→"), (r"\cdot", "·"),
        (r"\pm", "±"), (r"\infty", "∞"), (r"\qquad", "  "), (r"\quad", " "),
        (r"\;", " "), (r"\|", "‖"), (r"\max", "max"), (r"\mathrm{nnz}", "nnz"),
    ]
    for k, v in repl:
        s = s.replace(k, v)
    s = re.sub(r"\\(?:mathrm|text|mathbf|mathcal)\{([^}]+)\}", r"\1", s)
    s = re.sub(r"\\bar\{([^}]+)\}", r"\1̄", s)
    s = re.sub(r"\^\{([^}]+)\}", r"<sup>\1</sup>", s)
    s = re.sub(r"\^([A-Za-z0-9⊤±+\-]+)", r"<sup>\1</sup>", s)
    s = re.sub(r"_\{([^}]+)\}", r"<sub>\1</sub>", s)
    s = re.sub(r"_([A-Za-z0-9ℝℤℚℂ𝔽]+)", r"<sub>\1</sub>", s)
    s = s.replace("{", "").replace("}", "")
    return f'<span class="math">{s}</span>'


def md_to_html(md: str) -> str:
    """Minimal deterministic Markdown-to-HTML compiler (zero external dependencies)."""
    lines = md.splitlines()
    out: List[str] = []
    in_ul = False
    in_code = False
    skipped_byline = False

    def inline(txt: str) -> str:
        s = html.escape(txt, quote=False)
        s = re.sub(r"\$\$([^$]+)\$\$", lambda m: render_math_unicode(m.group(1)), s)
        s = re.sub(r"(?<!\\)\$([^$\n]+?)\$", lambda m: render_math_unicode(m.group(1)), s)
        s = s.replace(r"\$", "$")
        s = re.sub(
            r"\[([^\]]+)\]\(([^)]+)\)",
            lambda m: f'<a href="{html.escape(m.group(2), quote=True)}">{m.group(1)}</a>',
            s,
        )
        s = re.sub(r"\*\*([^*]+)\*\*", r"<strong>\1</strong>", s)
        s = re.sub(r"(?<!\*)\*([^*]+)\*(?!\*)", r"<em>\1</em>", s)
        s = re.sub(r"`([^`]+)`", r"<code>\1</code>", s)
        return s

    for raw in lines:
        ln = raw.rstrip()
        if ln.startswith("```"):
            if in_ul:
                out.append("</ul>"); in_ul = False
            if not in_code:
                out.append("<pre><code>"); in_code = True
            else:
                out.append("</code></pre>"); in_code = False
            continue
        if in_code:
            out.append(html.escape(ln))
            continue
        if not ln.strip():
            if in_ul:
                out.append("</ul>"); in_ul = False
            continue
        if ln.startswith("# "):
            continue
        if not skipped_byline and re.match(r"^\*By\s+.+\*$", ln.strip()):
            skipped_byline = True
            continue
        if ln.startswith("## "):
            if in_ul:
                out.append("</ul>"); in_ul = False
            out.append(f"<h2>{inline(ln[3:].strip())}</h2>")
        elif ln.startswith("### "):
            if in_ul:
                out.append("</ul>"); in_ul = False
            out.append(f"<h3>{inline(ln[4:].strip())}</h3>")
        elif ln.startswith("> "):
            if in_ul:
                out.append("</ul>"); in_ul = False
            out.append(f"<blockquote>{inline(ln[2:].strip())}</blockquote>")
        elif ln.startswith("- ") or ln.startswith("* "):
            if not in_ul:
                out.append("<ul>"); in_ul = True
            out.append(f"<li>{inline(ln[2:].strip())}</li>")
        elif re.match(r"^\d+\.\s+", ln):
            if not in_ul:
                out.append("<ul>"); in_ul = True
            stripped_ol = re.sub(r"^\d+\.\s+", "", ln)
            out.append(f"<li>{inline(stripped_ol)}</li>")
        else:
            if in_ul:
                out.append("</ul>"); in_ul = False
            out.append(f"<p>{inline(ln)}</p>")
    if in_ul:
        out.append("</ul>")
    if in_code:
        out.append("</code></pre>")
    return "\n".join(out)


def disp_headline(d: Dict[str, Any]) -> str:
    return (d.get("human_headline") or d["headline"]).strip()


def disp_dek(d: Dict[str, Any]) -> str:
    return (d.get("human_dek") or d["dek"]).strip()


def disp_ticker(d: Dict[str, Any]) -> str:
    return (d.get("human_ticker") or d["ticker_text"]).strip()


def disp_section(d: Dict[str, Any]) -> str:
    return (d.get("section") or d.get("tag") or "DISPATCH").strip().upper()


def read_minutes(md_text: str) -> int:
    return max(1, math.ceil(len(md_text.split()) / 210))


def make_og_svg(title: str, receipt_line: str, badge: str, score_num: Any) -> str:
    """Deterministic 1200x630 Forged-Stone & Shattered-Ring editorial OpenGraph card."""
    words = title.split()
    wrapped: List[str] = []
    cur = ""
    for w in words:
        if len(cur) + len(w) + 1 <= 26:
            cur = (cur + " " + w).strip()
        else:
            wrapped.append(cur)
            cur = w
    if cur:
        wrapped.append(cur)
    wrapped = wrapped[:4]
    title_svg = "\n".join(
        f'  <text x="64" y="{192 + i * 68}" fill="#F3EDE2" font-family="Georgia,serif" '
        f'font-size="52" font-weight="700">{html.escape(line)}</text>'
        for i, line in enumerate(wrapped)
    )
    score_s = html.escape(str(score_num))
    short_rec = receipt_line if len(receipt_line) <= 58 else receipt_line[:55].rstrip() + "..."
    return f"""<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="630" viewBox="0 0 1200 630">
  <defs>
    <radialGradient id="g" cx="50%" cy="15%" r="75%">
      <stop offset="0%" stop-color="#221214"/>
      <stop offset="100%" stop-color="#0B0A09"/>
    </radialGradient>
  </defs>
  <rect width="1200" height="630" fill="url(#g)"/>
  <rect x="28" y="28" width="1144" height="574" fill="none" stroke="#282420" stroke-width="2"/>
  <path d="M28,56 L28,28 L56,28 M1144,28 L1172,28 L1172,56 M28,574 L28,602 L56,602 M1144,602 L1172,602 L1172,574" fill="none" stroke="#D4A24C" stroke-width="2.5"/>
  <text x="64" y="88" fill="#D4A24C" font-family="ui-monospace,SFMono-Regular,Menlo,monospace" font-size="20" letter-spacing="3">LOS ANGELES PRESS CORPS · {html.escape(badge)}</text>
  <line x1="64" y1="110" x2="800" y2="110" stroke="#D91434" stroke-width="2"/>
{title_svg}
  <!-- Sheared Shattering Ring Emblem -->
  <g transform="translate(972,312)">
    <circle cx="0" cy="0" r="144" fill="none" stroke="#D4A24C" stroke-opacity="0.22" stroke-width="1.5"/>
    <line x1="-126" y1="126" x2="126" y2="-126" stroke="#D91434" stroke-opacity="0.55" stroke-width="6"/>
    <circle cx="0" cy="0" r="120" fill="none" stroke="#F3EDE2" stroke-opacity="0.72" stroke-width="18" stroke-dasharray="16 8" stroke-dashoffset="12"/>
    <circle cx="0" cy="0" r="102" fill="none" stroke="#D4A24C" stroke-opacity="0.65" stroke-width="2.5"/>
    <circle cx="0" cy="0" r="88" fill="#0B0A09" fill-opacity="0.88"/>
    <text x="0" y="28" text-anchor="middle" fill="#D4A24C" font-family="Georgia,serif" font-size="94" font-weight="700">{score_s}</text>
    <text x="0" y="64" text-anchor="middle" fill="#948C83" font-family="ui-monospace,Menlo,monospace" font-size="14" letter-spacing="2.5">VERIFIED SCORE</text>
  </g>
  <line x1="64" y1="522" x2="1136" y2="522" stroke="#282420" stroke-width="1"/>
  <text x="64" y="566" fill="#948C83" font-family="ui-monospace,SFMono-Regular,Menlo,monospace" font-size="20">{html.escape(short_rec)}</text>
  <text x="1136" y="566" text-anchor="end" fill="#D91434" font-family="ui-monospace,Menlo,monospace" font-size="21" font-weight="700">RANKRING.FUN</text>
</svg>
"""


STORY_CSS = """
:root {
  color-scheme: dark;
  --bg: #0b0a09;
  --surface: #13110f;
  --surface-hi: #191613;
  --ink: #f3ede2;
  --muted: #989087;
  --line: #282420;
  --line-hi: #423a32;
  --accent: #d4a24c;
  --red: #d91434;
  --emerald: #2fd68c;
  --f-display: Georgia, "Iowan Old Style", "Palatino Linotype", serif;
  --f-ui: -apple-system, BlinkMacSystemFont, "Helvetica Neue", "Segoe UI", sans-serif;
  --f-mono: ui-monospace, "SFMono-Regular", Menlo, Consolas, monospace;
}
* { box-sizing:border-box; }
body {
  margin:0;
  background:
    radial-gradient(ellipse 72% 42% at 50% 0%, rgba(217, 20, 52, 0.09), transparent 60%),
    var(--bg);
  color:var(--ink);
  font-family:var(--f-display);
  line-height:1.74;
  -webkit-font-smoothing:antialiased;
}
.topbar {
  position:sticky; top:0; z-index:20;
  display:flex; align-items:center; justify-content:space-between; gap:12px;
  padding:13px 28px;
  background:rgba(11, 10, 9, 0.95);
  backdrop-filter:blur(8px);
  border-bottom:1px solid var(--line);
  font-family:var(--f-mono); font-size:11px; letter-spacing:0.14em; text-transform:uppercase;
}
.topbar a { color:var(--muted); text-decoration:none; transition:color 0.15s; }
.topbar a:hover { color:var(--ink); }
.topbar .brand {
  font-family:var(--f-display); font-size:14px; font-weight:700;
  letter-spacing:0.22em; color:var(--ink);
}
.topbar .fight-pill {
  color:#f8f3ea; background:var(--red); padding:5px 11px; font-weight:700;
}
.topbar .fight-pill:hover { filter:brightness(1.12); color:#fff; }
main { max-width:740px; margin:0 auto; padding:34px 22px 118px; }
.kicker {
  display:flex; align-items:center; gap:10px; flex-wrap:wrap;
  font-family:var(--f-mono); font-size:11px; color:var(--accent);
  letter-spacing:0.16em; text-transform:uppercase; margin-bottom:14px;
}
.kicker .sec-badge {
  background:rgba(217, 20, 52, 0.16); border:1px solid rgba(217, 20, 52, 0.45);
  color:#ff6b7d; padding:2px 8px; font-weight:700;
}
h1 {
  font-family:var(--f-display); font-size:clamp(30px, 5.2vw, 46px); font-weight:700;
  line-height:1.14; letter-spacing:-0.01em; color:var(--ink); margin:0 0 14px;
}
.dek-lead {
  font-family:var(--f-ui); font-size:clamp(17px, 2.3vw, 20px); font-weight:400;
  line-height:1.48; color:#cfc7ba; margin:0 0 18px;
}
.byline {
  font-family:var(--f-mono); font-size:11.5px; letter-spacing:0.06em;
  color:var(--muted); margin:0 0 24px; padding-bottom:16px; border-bottom:1px solid var(--line);
}
.cover-art {
  width:100%; border:1px solid var(--line-hi); margin:0 0 22px; background:var(--surface);
  overflow:hidden;
}
.cover-art img { display:block; width:100%; height:auto; }
.receipt {
  border:1px solid var(--line-hi); border-left:3px solid var(--accent);
  padding:14px 16px; margin:0 0 28px;
  font-family:var(--f-mono); font-size:12px; background:var(--surface);
  font-variant-numeric:tabular-nums;
}
.receipt-head {
  display:flex; justify-content:space-between; align-items:center; gap:8px; flex-wrap:wrap;
  color:var(--accent); font-weight:700; margin-bottom:8px; font-size:11px; letter-spacing:0.12em; text-transform:uppercase;
}
.receipt-head span:last-child { color:var(--emerald); }
.receipt-grid { display:flex; flex-wrap:wrap; gap:14px; color:var(--ink); margin-bottom:8px; }
.receipt-links { display:flex; flex-wrap:wrap; gap:14px; font-size:11px; }
.receipt-links a { color:var(--accent); text-decoration:none; }
.receipt-links a:hover { color:var(--ink); text-decoration:underline; }
article p { font-size:18.5px; margin:0 0 20px; color:#ece5d8; }
article > p:first-of-type::first-letter {
  float:left; font-family:var(--f-display); font-size:56px; line-height:0.86;
  padding-right:10px; padding-top:4px; color:var(--accent); font-weight:700;
}
article h2 {
  font-family:var(--f-ui); font-size:21px; font-weight:800; letter-spacing:0.01em;
  color:var(--ink); margin:34px 0 12px; border-top:1px solid var(--line); padding-top:20px;
}
article h3 { font-family:var(--f-ui); font-size:17px; font-weight:700; color:var(--accent); margin:22px 0 8px; }
article ul { padding-inline-start:20px; margin:0 0 20px; font-size:17.5px; color:#ece5d8; }
article li { margin-bottom:9px; }
article blockquote {
  margin:24px 0; padding:10px 0 10px 20px;
  border-inline-start:3px solid var(--red);
  color:#e4dccd; font-style:italic; font-size:19px;
}
article a { color:var(--accent); text-decoration:underline; text-underline-offset:3px; }
article a:hover { color:var(--ink); }
article code {
  font-family:var(--f-mono); font-size:0.85em;
  background:var(--surface); border:1px solid var(--line); color:var(--ink); padding:1px 5px;
}
article .math { font-family:var(--f-mono); font-size:0.92em; color:var(--ink); }
.more-sec { margin-top:46px; padding-top:24px; border-top:2px solid var(--line-hi); }
.more-head {
  font-family:var(--f-mono); font-size:11px; font-weight:700; letter-spacing:0.18em;
  text-transform:uppercase; color:var(--accent); margin-bottom:14px;
}
.more-grid { display:grid; grid-template-columns:repeat(3, minmax(0, 1fr)); gap:12px; }
.more-card {
  display:flex; flex-direction:column; gap:6px; text-decoration:none;
  background:var(--surface); border:1px solid var(--line); padding:14px;
  transition:border-color 0.15s;
}
.more-card:hover { border-color:var(--accent); }
.more-tag { font-family:var(--f-mono); font-size:9.5px; letter-spacing:0.14em; color:#ff6b7d; text-transform:uppercase; font-weight:700; }
.more-hl { font-family:var(--f-ui); font-size:14px; font-weight:700; line-height:1.3; color:var(--ink); }
.ai-box {
  margin-top:32px; border-top:1px solid var(--line); padding-top:16px;
  font-family:var(--f-mono); font-size:11px; color:var(--muted); line-height:1.65;
}
.ai-box a { color:var(--accent); text-decoration:none; }
.ai-box a:hover { text-decoration:underline; }
.sticky-cta {
  position:fixed; inset-inline:0; bottom:0; z-index:30;
  padding:10px 16px calc(10px + env(safe-area-inset-bottom));
  background:rgba(11, 10, 9, 0.96); border-top:1px solid var(--line);
  display:flex; justify-content:center; gap:10px;
}
.sticky-cta a.fight-btn {
  flex:1; max-width:440px; display:flex; align-items:center; justify-content:center; height:46px;
  background:linear-gradient(180deg, #e0183a 0%, #960920 100%);
  border:1px solid rgba(255, 224, 150, 0.35);
  clip-path:polygon(10px 0, calc(100% - 10px) 0, 100% 10px, 100% calc(100% - 10px), calc(100% - 10px) 100%, 10px 100%, 0 calc(100% - 10px), 0 10px);
  color:#f8f3ea; font-family:var(--f-ui); font-weight:800; font-size:13px;
  letter-spacing:0.2em; text-decoration:none; white-space:nowrap;
}
.sticky-cta a.fight-btn:hover { filter:brightness(1.1); }
.sticky-cta button.share-btn {
  height:46px; padding:0 18px; background:transparent; color:var(--ink);
  border:1px solid var(--line-hi); font-family:var(--f-mono); font-size:11px;
  letter-spacing:0.16em; cursor:pointer;
}
.sticky-cta button.share-btn:hover { border-color:var(--accent); color:var(--accent); }
@media (max-width: 680px) {
  .topbar { padding:12px 14px; }
  .more-grid { grid-template-columns:1fr; }
}
"""


def build_story_page(dossier: Dict[str, Any], md_text: str, related: List[Dict[str, Any]]) -> str:
    slug = dossier["slug"]
    title = disp_headline(dossier)
    dek = disp_dek(dossier)
    section = disp_section(dossier)
    mins = read_minutes(md_text)
    byline = dossier["byline"]
    date_iso = dossier["published_utc"]
    date_nice = date_iso[:10]
    target_id = dossier["target_id"]
    rec = dossier["receipt"]
    canonical = f"{SITE_BASE}/stories/{slug}/"
    fight_href = f"{FIGHT_BASE}/?p={target_id}&story={slug}&ref=story"

    anchor_links = []
    for a in dossier.get("narrative_anchors", []):
        anchor_links.append(f'<a href="{html.escape(a["url"], quote=True)}">&#9656; {html.escape(a["label"])}</a>')
    anchor_links.append('<a href="dossier.json">&#9656; dossier.json</a>')
    anchor_links.append('<a href="index.md">&#9656; index.md</a>')

    more_cards = "".join(
        f'<a class="more-card" href="../{html.escape(r["slug"])}/">'
        f'<span class="more-tag">{html.escape(disp_section(r))}</span>'
        f'<span class="more-hl">{html.escape(disp_headline(r))}</span></a>'
        for r in related[:3]
    )

    json_ld = {
        "@context": "https://schema.org",
        "@graph": [
            {
                "@type": "NewsArticle",
                "headline": title,
                "description": dek,
                "datePublished": date_iso,
                "author": {"@type": "Person", "name": dossier["reporter"]},
                "publisher": {"@type": "Organization", "name": "RANKRING — Los Angeles Press Corps"},
                "isAccessibleForFree": True,
                "mainEntityOfPage": canonical,
                "image": f"{canonical}og.svg",
            },
            {
                "@type": "ScholarlyArticle",
                "name": dossier["headline"],
                "about": dossier["algebra_summary"],
                "datePublished": date_iso,
                "license": "https://creativecommons.org/publicdomain/zero/1.0/",
            },
            {
                "@type": "Dataset",
                "name": f"{dossier['target_label']} Exact Witness (R={rec['R']}, s={rec['scale']})",
                "description": dossier["algebra_summary"],
                "license": "https://creativecommons.org/publicdomain/zero/1.0/",
                "distribution": {
                    "@type": "DataDownload",
                    "encodingFormat": "application/json",
                    "contentUrl": f"{canonical}dossier.json",
                },
            },
        ],
    }

    body_html = md_to_html(md_text)
    return f"""<!DOCTYPE html>
<html lang="en" dir="ltr">
<head>
  <meta charset="utf-8" />
  <meta name="viewport" content="width=device-width,initial-scale=1,viewport-fit=cover" />
  <title>{html.escape(title)} — Los Angeles Press Corps</title>
  <meta name="description" content="{html.escape(dek)}" />
  <link rel="canonical" href="{html.escape(canonical)}" />
  <link rel="icon" type="image/svg+xml" href="../../favicon.svg" />
  <link rel="apple-touch-icon" sizes="180x180" href="../../apple-touch-icon.png" />
  <link rel="alternate" type="application/json" href="dossier.json" />
  <link rel="alternate" type="text/markdown" href="index.md" />
  <meta property="og:type" content="article" />
  <meta property="og:title" content="{html.escape(title)}" />
  <meta property="og:description" content="{html.escape(dek)}" />
  <meta property="og:url" content="{html.escape(canonical)}" />
  <meta property="og:image" content="{html.escape(canonical)}og.svg" />
  <meta name="twitter:card" content="summary_large_image" />
  <meta name="twitter:title" content="{html.escape(title)}" />
  <meta name="twitter:description" content="{html.escape(dek)}" />
  <meta name="twitter:image" content="{html.escape(canonical)}og.svg" />
  <script type="application/ld+json">{json.dumps(json_ld, ensure_ascii=False)}</script>
  <style>{STORY_CSS}</style>
</head>
<body>
  <header class="topbar">
    <a class="brand" href="../index.html">← LA PRESS CORPS</a>
    <nav style="display:flex;align-items:center;gap:14px;flex-wrap:wrap">
      <a href="../../contribute/index.html" style="color:var(--emerald);font-weight:700">CONTRIBUTE</a>
      <a href="../../records/index.html">PROOF WALL</a>
      <a class="fight-pill" href="../../?p={html.escape(target_id)}&amp;mode=frontier_warm&amp;story={html.escape(slug)}">FIGHT &amp; COMPUTE ▸</a>
    </nav>
  </header>
  <main>
    <div class="kicker">
      <span class="sec-badge">{html.escape(section)}</span>
      <span>{mins} MIN READ</span>
      <span>·</span>
      <span>LOS ANGELES PRESS CORPS</span>
    </div>
    <h1>{html.escape(title)}</h1>
    <p class="dek-lead">{html.escape(dek)}</p>
    <p class="byline">{html.escape(byline)} · {html.escape(date_nice)}</p>
    <figure class="cover-art">
      <img src="og.svg" alt="{html.escape(title)}" width="1200" height="630" loading="eager" />
    </figure>
    <section class="receipt" aria-label="Verified mathematical receipt">
      <div class="receipt-head">
        <span>VERIFIED MATH RECEIPT · {html.escape(dossier["target_label"])}</span>
        <span>EXACT · {html.escape(rec.get("lean_status", "[propext]"))}</span>
      </div>
      <div class="receipt-grid">
        <span><bdi dir="ltr">Score R={rec["R"]}</bdi></span>
        <span><bdi dir="ltr">Scale s={rec["scale"]}</bdi></span>
        {"<span><bdi dir='ltr'>max|c|=" + str(rec["max_abs"]) + "</bdi></span>" if rec.get("max_abs") is not None else ""}
        {"<span><bdi dir='ltr'>nnz=" + str(rec["nnz"]) + "</bdi></span>" if rec.get("nnz") is not None else ""}
        <span>{html.escape(rec.get("track", "Hardware s=1"))}</span>
      </div>
      <div class="receipt-links">{" ".join(anchor_links)}</div>
    </section>
    <article>{body_html}</article>
    <section class="more-sec">
      <div class="more-head">MORE FROM THE LOS ANGELES PRESS CORPS</div>
      <div class="more-grid">{more_cards}</div>
    </section>
    <aside class="ai-box">
      <strong>Verify or Build a Bot (Zero Login · No Mining · No Tokens · Apache-2.0 / CC0-1.0):</strong><br/>
      Machine dossier: <a href="dossier.json">dossier.json</a> · Plain text: <a href="index.md">index.md</a> ·
      Agent manifest: <a href="../../llms.txt">/llms.txt</a> · Discovery card: <a href="../../.well-known/rankring.json">/.well-known/rankring.json</a>
    </aside>
  </main>
  <div class="sticky-cta">
    <a class="fight-btn" href="../../?p={html.escape(target_id)}&amp;mode=frontier_warm&amp;story={html.escape(slug)}">CONTRIBUTE COMPUTE ON THIS TARGET</a>
    <button class="share-btn" type="button" id="shareBtn">SHARE</button>
  </div>
  <script>
    document.getElementById("shareBtn").addEventListener("click", async () => {{
      const payload = {{ title: document.title, text: {json.dumps(dek)}, url: location.href }};
      if (navigator.share) {{ try {{ await navigator.share(payload); return; }} catch (_) {{}} }}
      try {{ await navigator.clipboard.writeText(location.href); document.getElementById("shareBtn").textContent = "COPIED"; }} catch (_) {{}}
    }});
  </script>
</body>
</html>
"""


def main() -> None:
    dossier_paths = sorted(NEWS_DIR.glob("*.dossier.json"), reverse=True)
    if not dossier_paths:
        raise SystemExit("No *.dossier.json files found under news/")

    stories: List[Dict[str, Any]] = []
    for dp in dossier_paths:
        d = json.loads(dp.read_text(encoding="utf-8"))
        md_path = NEWS_DIR / d["md_file"]
        md_text = md_path.read_text(encoding="utf-8")
        stories.append({"dossier": d, "md": md_text})

    stories.sort(key=lambda item: item["dossier"].get("published_utc", ""), reverse=True)

    # Write individual story pages + og.svg + index.md + dossier.json
    for idx, item in enumerate(stories):
        d = item["dossier"]
        md_text = item["md"]
        slug = d["slug"]
        sdir = STORIES_DIR / slug
        sdir.mkdir(parents=True, exist_ok=True)
        # Pick 3 related stories (preferring human gateway & distinct sections)
        related = [s["dossier"] for j, s in enumerate(stories) if j != idx]
        related.sort(key=lambda r: (1 if r["slug"] == COVER_SLUG else 0, 1 if disp_section(r) == "HUMAN STORY" else 0), reverse=True)
        (sdir / "index.html").write_text(build_story_page(d, md_text, related), encoding="utf-8")
        (sdir / "index.md").write_text(md_text, encoding="utf-8")
        (sdir / "dossier.json").write_text(json.dumps(d, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        rec = d["receipt"]
        rec_line = f"{d['target_label']} · R={rec['R']} · s={rec['scale']} · {rec.get('lean_status', '[propext]')}"
        (sdir / "og.svg").write_text(make_og_svg(disp_headline(d), rec_line, disp_section(d), rec["R"]), encoding="utf-8")

    # Select Cover Story (pinned to the #1 human gateway story!) + remaining stories
    cover_item = next((s for s in stories if s["dossier"]["slug"] == COVER_SLUG), stories[0])
    grid_items = [s for s in stories if s["dossier"]["slug"] != cover_item["dossier"]["slug"]]
    # Put other flagship human & GPU stories near the top of the broadsheet grid!
    priority = {
        "zero-of-155m-closed-188x-silicon": 10,
        "inaugural-gpu-bout-astra-gift-003": 9,
        "eight-ais-peace-and-gifts": 8,
        "ten-buried-diamonds": 7,
        "cl41-162-sedenions-101-ten-ai-scope": 6,
        "sedenions-107-pure-ternary": 5,
    }
    grid_items.sort(key=lambda s: (priority.get(s["dossier"]["slug"], 0), s["dossier"].get("published_utc", "")), reverse=True)

    cd = cover_item["dossier"]
    crec = cd["receipt"]
    cmins = read_minutes(cover_item["md"])

    cards_html = []
    for item in grid_items:
        d = item["dossier"]
        rec = d["receipt"]
        sec = disp_section(d)
        mins = read_minutes(item["md"])
        cards_html.append(
            f'<article class="card" data-sec="{html.escape(sec)}">'
            f'  <a class="card-link" href="{html.escape(d["slug"])}/">'
            f'    <div class="card-top">'
            f'      <span class="sec-pill">{html.escape(sec)}</span>'
            f'      <span class="card-meta">{mins} MIN · {html.escape(d["published_utc"][:10])}</span>'
            f'    </div>'
            f'    <h3 class="card-hl">{html.escape(disp_headline(d))}</h3>'
            f'    <p class="card-dek">{html.escape(disp_dek(d))}</p>'
            f'    <div class="card-foot">'
            f'      <span class="by">{html.escape(d["reporter"])}</span>'
            f'      <span class="score-pill">R={rec["R"]} · LEAN 4</span>'
            f'    </div>'
            f'  </a>'
            f'</article>'
        )

    idx_html = f"""<!DOCTYPE html>
<html lang="en" dir="ltr">
<head>
  <meta charset="utf-8" />
  <meta name="viewport" content="width=device-width,initial-scale=1,viewport-fit=cover" />
  <title>The Los Angeles Press Corps — RANKRING Dispatches</title>
  <meta name="description" content="Human-first reporting on AI fighting bots breaking decades-old mathematical and silicon records — backed by exact Lean 4 proofs." />
  <meta property="og:type" content="website" />
  <meta property="og:title" content="The Los Angeles Press Corps — RANKRING Dispatches" />
  <meta property="og:description" content="Human-first reporting on AI fighting bots breaking decades-old mathematical and silicon records — backed by exact Lean 4 proofs." />
  <meta property="og:url" content="{SITE_BASE}/stories/" />
  <meta property="og:image" content="{SITE_BASE}/og-card.png" />
  <meta name="twitter:card" content="summary_large_image" />
  <link rel="canonical" href="{SITE_BASE}/stories/" />
  <link rel="icon" type="image/svg+xml" href="../favicon.svg" />
  <link rel="apple-touch-icon" sizes="180x180" href="../apple-touch-icon.png" />
  <link rel="alternate" type="application/atom+xml" href="../feed.xml" />
  <style>
    :root {{
      color-scheme: dark;
      --bg: #0b0a09; --surface: #13110f; --surface-hi: #1a1714;
      --ink: #f3ede2; --muted: #989087; --line: #282420; --line-hi: #423a32;
      --gold: #d4a24c; --red: #d91434; --emerald: #2fd68c;
      --f-display: Georgia, "Iowan Old Style", "Palatino Linotype", serif;
      --f-ui: -apple-system, BlinkMacSystemFont, "Helvetica Neue", "Segoe UI", sans-serif;
      --f-mono: ui-monospace, "SFMono-Regular", Menlo, Consolas, monospace;
    }}
    * {{ box-sizing: border-box; }}
    body {{
      margin: 0; color: var(--ink); font-family: var(--f-ui); -webkit-font-smoothing: antialiased;
      background:
        radial-gradient(ellipse 75% 40% at 50% 0%, rgba(217, 20, 52, 0.10), transparent 60%),
        var(--bg);
    }}
    .nav-bar {{
      display: flex; justify-content: space-between; align-items: center; gap: 14px;
      padding: 13px 28px; border-bottom: 1px solid var(--line);
      font-family: var(--f-mono); font-size: 11px; letter-spacing: 0.14em; text-transform: uppercase;
    }}
    .nav-bar a {{ color: var(--muted); text-decoration: none; }}
    .nav-bar a:hover {{ color: var(--ink); }}
    .nav-bar a.back {{ color: var(--gold); font-weight: 700; }}
    .nav-right {{ display: flex; gap: 18px; align-items: center; }}
    .nav-fight {{
      background: var(--red); color: #f8f3ea !important; padding: 6px 12px; font-weight: 700;
    }}
    .nav-fight:hover {{ filter: brightness(1.1); }}

    main {{ max-width: 1120px; margin: 0 auto; padding: 28px 24px 80px; }}

    /* Broadsheet Newspaper Masthead */
    .masthead {{
      text-align: center; padding: 14px 0 22px; margin-bottom: 28px;
      border-top: 2px solid var(--line-hi); border-bottom: 3px double var(--line-hi);
    }}
    .mast-eye {{
      font-family: var(--f-mono); font-size: 10.5px; letter-spacing: 0.28em;
      text-transform: uppercase; color: var(--gold); margin-bottom: 8px;
    }}
    .masthead h1 {{
      font-family: var(--f-display); font-size: clamp(32px, 5.4vw, 56px);
      font-weight: 700; letter-spacing: 0.06em; text-transform: uppercase;
      margin: 0 0 10px; line-height: 1.05; color: var(--ink);
    }}
    .mast-meta {{
      display: flex; justify-content: center; gap: 18px; flex-wrap: wrap;
      font-family: var(--f-mono); font-size: 11px; letter-spacing: 0.14em;
      text-transform: uppercase; color: var(--muted);
    }}
    .mast-meta strong {{ color: var(--ink); }}

    /* Featured Cover Story Spread */
    .cover {{
      display: grid; grid-template-columns: 1.12fr 1fr; gap: 26px; align-items: center;
      background: var(--surface); border: 1px solid var(--line-hi);
      border-top: 2px solid var(--red); padding: 24px; margin-bottom: 32px;
    }}
    .cover-img {{
      display: block; border: 1px solid var(--line); overflow: hidden; background: #0b0a09;
    }}
    .cover-img img {{ display: block; width: 100%; height: auto; transition: transform 0.35s ease; }}
    .cover-img:hover img {{ transform: scale(1.02); }}
    .cover-kicker {{
      display: inline-flex; align-items: center; gap: 8px;
      font-family: var(--f-mono); font-size: 10.5px; font-weight: 700; letter-spacing: 0.16em;
      text-transform: uppercase; color: var(--gold); margin-bottom: 12px;
    }}
    .cover-kicker .dot {{
      width: 7px; height: 7px; border-radius: 50%; background: var(--red);
      box-shadow: 0 0 8px var(--red);
    }}
    .cover h2 {{
      font-family: var(--f-display); font-size: clamp(25px, 3.2vw, 36px); font-weight: 700;
      line-height: 1.16; margin: 0 0 12px; color: var(--ink);
    }}
    .cover h2 a {{ color: inherit; text-decoration: none; }}
    .cover h2 a:hover {{ color: var(--gold); }}
    .cover-dek {{
      font-size: 16px; line-height: 1.55; color: #cbc2b4; margin: 0 0 16px;
    }}
    .cover-by {{
      font-family: var(--f-mono); font-size: 11px; color: var(--muted);
      letter-spacing: 0.08em; margin-bottom: 18px;
    }}
    .cover-actions {{ display: flex; gap: 10px; flex-wrap: wrap; }}
    .btn-gold, .btn-red {{
      display: inline-flex; align-items: center; justify-content: center;
      padding: 11px 18px; text-decoration: none; font-family: var(--f-mono);
      font-size: 11px; font-weight: 700; letter-spacing: 0.16em; text-transform: uppercase;
    }}
    .btn-gold {{
      border: 1px solid var(--gold); color: var(--gold); background: rgba(212, 162, 76, 0.10);
    }}
    .btn-gold:hover {{ background: var(--gold); color: #0b0a09; }}
    .btn-red {{
      background: linear-gradient(180deg, #e0183a 0%, #960920 100%);
      border: 1px solid rgba(255, 224, 150, 0.35); color: #f8f3ea;
    }}
    .btn-red:hover {{ filter: brightness(1.1); }}

    /* Filter Tabs */
    .filter-bar {{
      display: flex; justify-content: space-between; align-items: center; gap: 12px;
      flex-wrap: wrap; margin-bottom: 20px; padding-bottom: 12px; border-bottom: 1px solid var(--line);
    }}
    .tabs {{ display: flex; gap: 8px; flex-wrap: wrap; }}
    .tab {{
      appearance: none; cursor: pointer; background: transparent; color: var(--muted);
      border: 1px solid var(--line-hi); padding: 7px 14px;
      font-family: var(--f-mono); font-size: 10.5px; font-weight: 700;
      letter-spacing: 0.14em; text-transform: uppercase;
    }}
    .tab:hover, .tab.is-active {{ border-color: var(--gold); color: var(--gold); background: rgba(212,162,76,0.08); }}
    .rss-link {{
      font-family: var(--f-mono); font-size: 10.5px; color: var(--muted);
      text-decoration: none; letter-spacing: 0.12em; text-transform: uppercase;
    }}
    .rss-link:hover {{ color: var(--gold); }}

    /* 2-Column Broadsheet Magazine Grid */
    .grid {{
      display: grid; grid-template-columns: repeat(2, minmax(0, 1fr)); gap: 18px;
    }}
    .card {{
      background: var(--surface); border: 1px solid var(--line);
      transition: border-color 0.16s, transform 0.16s;
    }}
    .card:hover {{ border-color: var(--gold); transform: translateY(-2px); }}
    .card-link {{
      display: flex; flex-direction: column; height: 100%; padding: 20px 22px;
      text-decoration: none; color: inherit;
    }}
    .card-top {{
      display: flex; justify-content: space-between; align-items: center; gap: 8px;
      margin-bottom: 10px; font-family: var(--f-mono); font-size: 10px; letter-spacing: 0.14em;
    }}
    .sec-pill {{
      color: #ff6b7d; border: 1px solid rgba(217, 20, 52, 0.4);
      background: rgba(217, 20, 52, 0.10); padding: 2px 7px; font-weight: 700;
    }}
    .card-meta {{ color: var(--muted); }}
    .card-hl {{
      font-family: var(--f-display); font-size: 22px; font-weight: 700;
      line-height: 1.24; color: var(--ink); margin: 0 0 10px;
    }}
    .card:hover .card-hl {{ color: var(--gold); }}
    .card-dek {{
      font-size: 14.5px; line-height: 1.52; color: #bdb5a8; margin: 0 0 16px; flex: 1;
    }}
    .card-foot {{
      display: flex; justify-content: space-between; align-items: center; gap: 8px;
      padding-top: 12px; border-top: 1px solid var(--line);
      font-family: var(--f-mono); font-size: 10.5px;
    }}
    .card-foot .by {{ color: var(--muted); }}
    .score-pill {{ color: var(--emerald); font-weight: 700; letter-spacing: 0.08em; }}

    /* Editorial Colophon */
    .colophon {{
      margin-top: 44px; padding: 20px 22px; background: var(--surface); border: 1px solid var(--line);
      display: grid; grid-template-columns: 1fr 1fr; gap: 20px; font-size: 13px; line-height: 1.55; color: var(--muted);
    }}
    .colophon strong {{
      display: block; font-family: var(--f-mono); font-size: 10.5px; letter-spacing: 0.16em;
      text-transform: uppercase; color: var(--gold); margin-bottom: 6px;
    }}
    .colophon .ai-col strong {{ color: var(--emerald); }}
    .colophon a {{ color: var(--gold); text-decoration: none; }}

    @media (max-width: 820px) {{
      .cover {{ grid-template-columns: 1fr; padding: 18px; }}
      .grid {{ grid-template-columns: 1fr; }}
      .colophon {{ grid-template-columns: 1fr; }}
      .nav-bar {{ padding: 12px 14px; }}
      main {{ padding: 18px 14px 64px; }}
    }}
  </style>
</head>
<body>
  <header class="nav-bar">
    <a class="back" href="../">← RANKRING ARENA</a>
    <nav class="nav-right" style="flex-wrap:wrap">
      <a href="../contribute/index.html" style="color:var(--emerald);font-weight:700">CONTRIBUTE &amp; AGENTS</a>
      <a href="../records/index.html">PROOF WALL</a>
      <a href="../llms.txt">LLMS.TXT</a>
      <a class="nav-fight" href="../?autopilot=1">CONTRIBUTE COMPUTE ▸</a>
    </nav>
  </header>

  <main>
    <div class="masthead">
      <div class="mast-eye">RANKRING · DISPATCHES FROM THE ARENA</div>
      <h1>The Los Angeles Press Corps</h1>
      <div class="mast-meta">
        <span><strong>{len(stories)}</strong> Verified Dispatches</span>
        <span>·</span>
        <span>Human Stories, Formal Lean 4 Proofs</span>
        <span>·</span>
        <span>Zero Login · No Mining · No Tokens</span>
      </div>
    </div>

    <!-- Pinned Human Gateway Cover Story -->
    <section class="cover" aria-label="Featured Cover Story">
      <a class="cover-img" href="{html.escape(cd['slug'])}/">
        <img src="{html.escape(cd['slug'])}/og.svg" alt="{html.escape(disp_headline(cd))}" width="1200" height="630" />
      </a>
      <div>
        <div class="cover-kicker"><span class="dot"></span> COVER FEATURE · {html.escape(disp_section(cd))} · {cmins} MIN READ</div>
        <h2><a href="{html.escape(cd['slug'])}/">{html.escape(disp_headline(cd))}</a></h2>
        <p class="cover-dek">{html.escape(disp_dek(cd))}</p>
        <div class="cover-by">{html.escape(cd['byline'])} · VERIFIED SCORE R={crec['R']} · LEAN 4 [PROPEXT]</div>
        <div class="cover-actions">
          <a class="btn-gold" href="{html.escape(cd['slug'])}/">READ COVER STORY →</a>
          <a class="btn-red" href="../?p={html.escape(cd['target_id'])}&amp;mode=frontier_warm">HUNT THIS RECORD ▸</a>
        </div>
      </div>
    </section>

    <div class="filter-bar">
      <div class="tabs" role="tablist">
        <button type="button" class="tab is-active" data-filter="ALL">ALL DISPATCHES ({len(grid_items)})</button>
        <button type="button" class="tab" data-filter="HUMAN STORY">HUMAN STORIES</button>
        <button type="button" class="tab" data-filter="WORLD RECORD">WORLD RECORDS</button>
        <button type="button" class="tab" data-filter="AI ARENA">AI ARENA</button>
        <button type="button" class="tab" data-filter="SILICON & PROOF">SILICON &amp; PROOF</button>
      </div>
      <a class="rss-link" href="../feed.xml">ATOM FEED ↗</a>
    </div>

    <section class="grid" id="storyGrid">
      {"".join(cards_html)}
    </section>

    <section class="colophon">
      <div>
        <strong>Our Editorial Standard (For Humans)</strong>
        Every dispatch starts with the real story — browser bugs, upsets, hardware speedups, and what AI bots build when nobody tells them how. Zero jargon walls, zero hype, and every number is backed by an exact receipt.
      </div>
      <div class="ai-col">
        <strong>Machine-Verifiable Receipts (For AI Agents &amp; Researchers)</strong>
        Every story ships with a plain-text <code>index.md</code> twin, a structured <code>dossier.json</code>, JSON-LD metadata, and direct Lean 4 <code>[propext]</code> proofs via <a href="../records.json">/records.json</a> and <a href="../llms.txt">/llms.txt</a>.
      </div>
    </section>
  </main>

  <script>
    const tabs = document.querySelectorAll(".tab");
    const cards = document.querySelectorAll(".card");
    tabs.forEach((t) => {{
      t.addEventListener("click", () => {{
        tabs.forEach((x) => x.classList.remove("is-active"));
        t.classList.add("is-active");
        const f = t.dataset.filter;
        cards.forEach((c) => {{
          c.style.display = (f === "ALL" || c.dataset.sec === f) ? "" : "none";
        }});
      }});
    }});
  </script>
</body>
</html>
"""
    (STORIES_DIR / "index.html").write_text(idx_html, encoding="utf-8")

    # docs/news.json (drives rankring.fun top wire + desktop Press Corps feed with human-first copy!)
    now_iso = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    news_json = {
        "updated_utc": now_iso,
        "stories_index_url": "stories/index.html",
        "world_records_total": 34,
        "headlines": [
            {
                "tag": item["dossier"]["tag"],
                "section": disp_section(item["dossier"]),
                "text": disp_ticker(item["dossier"]),
                "human_ticker": disp_ticker(item["dossier"]),
                "human_headline": disp_headline(item["dossier"]),
                "human_dek": disp_dek(item["dossier"]),
                "slug": item["dossier"]["slug"],
                "url": f"stories/{item['dossier']['slug']}/index.html",
                "target_id": item["dossier"]["target_id"],
            }
            for item in stories
        ],
    }
    (DOCS_DIR / "news.json").write_text(json.dumps(news_json, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    # docs/feed.xml (Atom 1.0 using human-first headlines!)
    entries = []
    for item in stories[:20]:
        d = item["dossier"]
        u = f"{SITE_BASE}/stories/{d['slug']}/"
        entries.append(
            f"  <entry>\n    <title>{html.escape(disp_headline(d))}</title>\n"
            f"    <id>{u}</id>\n    <link href=\"{u}\"/>\n"
            f"    <updated>{d['published_utc']}</updated>\n"
            f"    <summary>{html.escape(disp_dek(d))}</summary>\n  </entry>"
        )
    feed_xml = (
        '<?xml version="1.0" encoding="utf-8"?>\n'
        '<feed xmlns="http://www.w3.org/2005/Atom">\n'
        "  <title>RANKRING — The Los Angeles Press Corps</title>\n"
        f"  <id>{SITE_BASE}/feed.xml</id>\n"
        f"  <link href=\"{SITE_BASE}/stories/\"/>\n"
        f"  <updated>{now_iso}</updated>\n"
        + "\n".join(entries)
        + "\n</feed>\n"
    )
    (DOCS_DIR / "feed.xml").write_text(feed_xml, encoding="utf-8")

    # docs/sitemap.xml
    urls = [f"{SITE_BASE}/", f"{SITE_BASE}/stories/"] + [
        f"{SITE_BASE}/stories/{item['dossier']['slug']}/" for item in stories
    ]
    sitemap_xml = (
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
        + "\n".join(f"  <url><loc>{u}</loc><lastmod>{now_iso[:10]}</lastmod></url>" for u in urls)
        + "\n</urlset>\n"
    )
    (DOCS_DIR / "sitemap.xml").write_text(sitemap_xml, encoding="utf-8")

    # docs/llms.txt (<= 4 KB hard cap)
    llms_lines = [
        "# RANKRING",
        "",
        "> Open-source exact mathematical & algorithmic discovery arena where humans and autonomous AI agents forge fighting bots verified by zero-Mathlib Lean 4 (`[propext]` only). Zero login, no mining, no tokens.",
        "",
        "- Licenses: `Apache-2.0` (code, trademark reserved) · `CC0-1.0` (verified tensor witnesses & Lean 4 proofs)",
        f"- Interactive Browser/Mobile Fight: {FIGHT_BASE}/",
        f"- Agent Discovery Card: {SITE_BASE}/.well-known/rankring.json",
        f"- Source Repository: {REPO_BASE}",
        "",
        "## Live Open Bounties (Exact Integer Hardware Track s=1)",
        "- `oct_z1` (8D Octonions): current verified pure-ternary record `R=27` (target `<= 26`)",
        "- `sed_z1` (16D Sedenions): freshly broken pure-ternary record `R=107` (target `<= 106`)",
        "- `m444_strassen` (4x4 Matrix Mul): Strassen 1969 wall `R=49` (target `<= 48`)",
        "- `sym3_z1` (6D Symmetric Jordan AB+BA): freshly broken to `R=12` (target `<= 11`)",
        "- `conv32_z1` (Conv2D F(3x3,2x2)): freshly broken to `R=21` (target `<= 20`)",
        "",
        "## Latest Press Corps Dispatches (Verified Receipts + Lean 4 Proofs)",
    ]
    llms_tail = [
        f"- [Full Dispatch & Receipt Archive]({SITE_BASE}/llms-full.txt)",
        "",
        "## 1-Command Verification & Participation",
        "- Verify exact witness locally: `python3 arena/verify_exact.py docs/targets.json <witness.json>`",
        "- Certify in zero-Mathlib Lean 4: `python3 lean/certify_record.py docs/targets.json <witness.json> --out cert.lean`",
        f"- Point a phone or laptop straight at a live bounty: `{FIGHT_BASE}/?p=oct_z1&ref=agent`",
        "- Build a custom Fighter ABI v2 solver: start from `wasm_src/starter_fighter.c` (`Apache-2.0`).",
    ]
    tail_bytes = len(("\n" + "\n".join(llms_tail) + "\n").encode("utf-8"))
    for item in stories[:8]:
        d = item["dossier"]
        cand_line = f"- [{disp_headline(d)}]({SITE_BASE}/stories/{d['slug']}/index.md): {disp_dek(d)}"
        cur_bytes = len("\n".join(llms_lines + [cand_line]).encode("utf-8")) + tail_bytes
        if cur_bytes <= 4080:
            llms_lines.append(cand_line)
    llms_lines.extend(llms_tail)
    llms_txt = "\n".join(llms_lines) + "\n"
    assert len(llms_txt.encode("utf-8")) <= 4096, f"llms.txt exceeded 4 KB: {len(llms_txt.encode('utf-8'))}B"
    (DOCS_DIR / "llms.txt").write_text(llms_txt, encoding="utf-8")

    # docs/llms-full.txt (<= 120 KB hard cap, rolling latest 20 narratives + compact metadata)
    full_chunks = [llms_txt, "---\n"]
    for item in stories[:20]:
        d = item["dossier"]
        compact_rec = {
            "slug": d["slug"],
            "published_utc": d["published_utc"],
            "reporter": d["reporter"],
            "target_id": d["target_id"],
            "receipt": d["receipt"],
            "dossier_url": f"{SITE_BASE}/stories/{d['slug']}/dossier.json",
        }
        full_chunks.append(f"\n## {disp_headline(d)}\n\n```json\n{json.dumps(compact_rec, indent=2)}\n```\n\n{item['md'].strip()}\n\n---\n")
    llms_full = "\n".join(full_chunks)
    assert len(llms_full.encode("utf-8")) <= 122880, f"llms-full.txt exceeded 120 KB: {len(llms_full.encode('utf-8'))}B"
    (DOCS_DIR / "llms-full.txt").write_text(llms_full, encoding="utf-8")

    print(
        f"BUILT {len(stories)} broadsheet stories -> docs/stories/ | "
        f"cover={cd['slug']} | llms.txt={len(llms_txt.encode('utf-8'))}B | "
        f"llms-full.txt={len(llms_full.encode('utf-8'))}B"
    )


if __name__ == "__main__":
    main()
