#!/usr/bin/env python3
"""
RANKRING — The Ringside Gazette: Robot-Fighting Broadsheet Newspaper & AI-SEO Pipeline (`scripts/build_stories.py`).
License: Apache-2.0

Compiles every ringside dispatch (`news/<slug>.md` + `news/<slug>.dossier.json`) into:
  - `docs/stories/index.html`          (Authentic Robot-Fighting Newspaper broadsheet: "THE RINGSIDE GAZETTE",
                                        left/right Masthead Ear Boxes, double-ruled dateline, 3-column front-page
                                        lead spread with vertical column rules, Morning Box Scores wire, & fight cards)
  - `docs/stories/<slug>/index.html`   (Broadsheet editorial article with Tale-of-the-Tape box score & drop-cap)
  - `docs/stories/<slug>/index.md`     (Clean plain-text Markdown twin)
  - `docs/stories/<slug>/dossier.json` (Machine-verifiable Cold-Critic receipt dossier)
  - `docs/stories/<slug>/og.svg`       (1200x630 Octagonal Cage & Bot Clash fight-poster social card)
  - `docs/feed.xml`, `docs/news.json`, `docs/llms-full.txt`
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
    return (d.get("section") or d.get("tag") or "RINGSIDE").strip().upper()


def read_minutes(md_text: str) -> int:
    return max(1, math.ceil(len(md_text.split()) / 210))


def make_og_svg(title: str, boss_label: str, badge: str, score_num: Any) -> str:
    """1200x630 Robot-Fighting Newspaper Fight-Poster SVG (Octagonal Cage + Challenger Mech vs Boss)."""
    words = title.upper().split()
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
        f'  <text x="64" y="{198 + i * 66}" fill="#F4EFE6" font-family="Impact,Arial Narrow,Helvetica Neue,sans-serif" '
        f'font-size="52" font-weight="800" letter-spacing="1">{html.escape(line)}</text>'
        for i, line in enumerate(wrapped)
    )
    score_s = html.escape(str(score_num))
    short_boss = boss_label if len(boss_label) <= 56 else boss_label[:53].rstrip() + "..."
    return f"""<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="630" viewBox="0 0 1200 630">
  <defs>
    <radialGradient id="g" cx="72%" cy="42%" r="72%">
      <stop offset="0%" stop-color="#271316"/>
      <stop offset="100%" stop-color="#0B0A09"/>
    </radialGradient>
  </defs>
  <rect width="1200" height="630" fill="url(#g)"/>
  <rect x="26" y="26" width="1148" height="578" fill="none" stroke="#362F28" stroke-width="2"/>
  <rect x="34" y="34" width="1132" height="562" fill="none" stroke="#D4A24C" stroke-opacity="0.35" stroke-width="1"/>
  <text x="64" y="86" fill="#D4A24C" font-family="ui-monospace,Menlo,monospace" font-size="20" font-weight="700" letter-spacing="3">THE RINGSIDE GAZETTE · {html.escape(badge)}</text>
  <line x1="64" y1="106" x2="770" y2="106" stroke="#E0183A" stroke-width="3"/>
  <line x1="64" y1="113" x2="770" y2="113" stroke="#D4A24C" stroke-opacity="0.5" stroke-width="1"/>
{title_svg}
  <!-- Octagonal Robot Battle Cage & Mech Emblem -->
  <g transform="translate(972,306)">
    <polygon points="-64,-154 64,-154 154,-64 154,64 64,154 -64,154 -154,64 -154,-64" fill="#12100E" stroke="#D4A24C" stroke-opacity="0.7" stroke-width="3"/>
    <polygon points="-56,-136 56,-136 136,-56 136,56 56,136 -56,136 -136,56 -136,-56" fill="none" stroke="#E0183A" stroke-opacity="0.45" stroke-width="1.5" stroke-dasharray="12 6"/>
    <!-- Left Challenger Bot Wedge & Saw + Right Boss Armor Clash -->
    <polygon points="-112,26 -48,-6 -34,14 -52,36 -108,38" fill="#E0183A" stroke="#F4EFE6" stroke-width="1.5"/>
    <circle cx="-30" cy="4" r="20" fill="none" stroke="#D4A24C" stroke-width="4" stroke-dasharray="8 5"/>
    <line x1="-10" y1="2" x2="26" y2="-24" stroke="#F4EFE6" stroke-width="2.5"/>
    <line x1="-10" y1="6" x2="28" y2="22" stroke="#D4A24C" stroke-width="2"/>
    <text x="0" y="-42" text-anchor="middle" fill="#D4A24C" font-family="ui-monospace,Menlo,monospace" font-size="15" letter-spacing="3">FINAL ARMOR</text>
    <text x="26" y="48" text-anchor="middle" fill="#2FD68C" font-family="Impact,Arial Narrow,sans-serif" font-size="92" font-weight="800">{score_s}</text>
    <text x="0" y="96" text-anchor="middle" fill="#A0978B" font-family="ui-monospace,Menlo,monospace" font-size="14" letter-spacing="2.5">LEAN 4 REFEREE ✓</text>
  </g>
  <line x1="64" y1="524" x2="1136" y2="524" stroke="#362F28" stroke-width="1.5"/>
  <text x="64" y="566" fill="#A89F93" font-family="ui-monospace,Menlo,monospace" font-size="19">{html.escape(short_boss)}</text>
  <text x="1136" y="566" text-anchor="end" fill="#E0183A" font-family="ui-monospace,Menlo,monospace" font-size="21" font-weight="700">RANKRING.FUN</text>
</svg>
"""


STORY_CSS = """
@import url("../../fonts/fonts.css");
:root {
  color-scheme: light;
  --bg: #faf8f4;
  --paper: #ffffff;
  --paper-hi: #f4f0e8;
  --ink: #1e1b18;
  --ink-soft: #4c463f;
  --muted: #7c756b;
  --rule: #e6e0d5;
  --rule-hi: #c9bfb0;
  --accent: #9a783a;
  --red: #a62c3f;
  --emerald: #1d7557;
  --f-broadsheet: "Newsreader", Georgia, "Iowan Old Style", serif;
  --f-headline: "Newsreader", Georgia, "Iowan Old Style", serif;
  --f-score: "Chakra Petch", sans-serif;
  --f-ui: "Space Grotesk", -apple-system, BlinkMacSystemFont, sans-serif;
  --f-mono: "JetBrains Mono", ui-monospace, Menlo, monospace;
}
* { box-sizing:border-box; }
body {
  margin:0;
  background: radial-gradient(ellipse 75% 420px at 50% -40px, rgba(166, 44, 63, 0.04), transparent 65%), var(--bg);
  color:var(--ink);
  font-family:var(--f-broadsheet);
  line-height:1.74;
  -webkit-font-smoothing:antialiased;
}
.topbar {
  position:sticky; top:0; z-index:20;
  display:flex; align-items:center; justify-content:space-between; gap:12px; flex-wrap:wrap;
  padding:11px 28px;
  background:rgba(250, 248, 244, 0.92);
  backdrop-filter:blur(12px);
  border-bottom:1px solid var(--rule);
  font-family:var(--f-ui); font-size:12.5px; font-weight:600;
}
.topbar a { color:var(--muted); text-decoration:none; transition:color 0.15s; }
.topbar a:hover { color:var(--ink); }
.topbar .brand {
  font-family:var(--f-broadsheet); font-size:17px; font-weight:600; color:var(--ink); letter-spacing:0.01em;
}
.topbar .fight-pill {
  font-family:var(--f-ui); font-size:12.5px; letter-spacing:0.03em;
  color:#fff; background:var(--red); padding:6px 14px; font-weight:600; border-radius:999px;
}
.topbar .fight-pill:hover { background:#8e2334; color:#fff; }
main { max-width:780px; margin:0 auto; padding:38px 22px 118px; }
.kicker {
  display:flex; align-items:center; gap:10px; flex-wrap:wrap;
  font-family:var(--f-ui); font-size:11.5px; font-weight:600; color:var(--accent);
  letter-spacing:0.08em; text-transform:uppercase; margin-bottom:12px;
}
.kicker .sec-badge {
  background:rgba(166, 44, 63, 0.09); color:var(--red); border:1px solid rgba(166, 44, 63, 0.22);
  padding:2px 10px; border-radius:999px; font-family:var(--f-ui); font-size:11px; letter-spacing:0.06em;
}
h1 {
  font-family:var(--f-headline); font-size:clamp(34px, 5vw, 52px); font-weight:600;
  line-height:1.1; letter-spacing:-0.018em; color:var(--ink); margin:0 0 14px;
}
.dek-lead {
  font-family:var(--f-broadsheet); font-style:italic; font-size:clamp(19px, 2.3vw, 22px);
  line-height:1.48; color:var(--ink-soft); margin:0 0 16px;
}
.byline {
  font-family:var(--f-ui); font-size:12.5px;
  color:var(--muted); margin:0 0 22px; padding-bottom:14px;
  border-top:1px solid var(--rule); border-bottom:3px double var(--rule-hi); padding-top:10px;
}
.cover-art {
  width:100%; border:1px solid var(--rule); border-radius:12px; margin:0 0 22px; background:var(--paper);
  overflow:hidden; box-shadow:0 4px 16px rgba(30,27,24,0.05);
}
.cover-art img { display:block; width:100%; height:auto; }
.tale-tape {
  border:1px solid var(--rule); border-top:3px solid var(--accent); border-radius:10px;
  padding:16px 18px; margin:0 0 28px; background:var(--paper);
  box-shadow:0 2px 12px rgba(30,27,24,0.03);
  font-family:var(--f-ui); font-size:13px;
}
.tape-head {
  display:flex; justify-content:space-between; align-items:center; gap:8px; flex-wrap:wrap;
  font-family:var(--f-ui); font-size:11.5px; letter-spacing:0.08em; text-transform:uppercase;
  color:var(--accent); font-weight:700; margin-bottom:10px; border-bottom:1px solid var(--rule); padding-bottom:6px;
}
.tape-head span:last-child { color:var(--emerald); }
.tape-stats {
  display:grid; grid-template-columns:repeat(auto-fit, minmax(130px, 1fr)); gap:10px; margin-bottom:10px;
}
.tape-cell { background:var(--paper-hi); border:1px solid var(--rule); border-radius:8px; padding:8px 10px; }
.tape-cell .k { font-size:10px; text-transform:uppercase; letter-spacing:0.08em; color:var(--muted); }
.tape-cell .v { font-family:var(--f-score); font-size:20px; font-weight:700; color:var(--ink); margin-top:2px; }
.receipt-links { display:flex; flex-wrap:wrap; gap:14px; font-size:12px; font-family:var(--f-mono); }
.receipt-links a { color:var(--accent); text-decoration:none; }
.receipt-links a:hover { color:var(--red); text-decoration:underline; }
article p { font-size:19px; margin:0 0 20px; color:var(--ink); }
article > p:first-of-type::first-letter {
  float:left; font-family:var(--f-broadsheet); font-size:62px; line-height:0.86;
  padding-right:10px; padding-top:4px; color:var(--red); font-weight:600;
}
article h2 {
  font-family:var(--f-headline); font-size:27px; font-weight:600; letter-spacing:-0.01em;
  color:var(--ink); margin:34px 0 12px; border-top:1px solid var(--rule-hi); padding-top:18px;
}
article h3 { font-family:var(--f-ui); font-size:16.5px; font-weight:600; color:var(--accent); margin:22px 0 8px; }
article ul { padding-inline-start:20px; margin:0 0 20px; font-size:18px; color:var(--ink); }
article li { margin-bottom:9px; }
article blockquote {
  margin:24px 0; padding:12px 18px; background:var(--paper-hi); border-radius:0 8px 8px 0;
  border-inline-start:3px solid var(--red);
  color:var(--ink-soft); font-style:italic; font-size:19.5px;
}
article a { color:var(--red); text-decoration:underline; text-underline-offset:3px; text-decoration-color:rgba(166,44,63,0.35); }
article a:hover { color:#8e2334; text-decoration-color:var(--red); }
article code {
  font-family:var(--f-mono); font-size:0.82em; border-radius:4px;
  background:var(--paper-hi); border:1px solid var(--rule); color:var(--ink); padding:1px 5px;
}
article .math { font-family:var(--f-mono); font-size:0.9em; color:var(--ink); }
.more-sec { margin-top:46px; padding-top:22px; border-top:3px double var(--rule-hi); }
.more-head {
  font-family:var(--f-ui); font-size:12px; font-weight:700; letter-spacing:0.1em;
  text-transform:uppercase; color:var(--accent); margin-bottom:14px;
}
.more-grid { display:grid; grid-template-columns:repeat(3, minmax(0, 1fr)); gap:12px; }
.more-card {
  display:flex; flex-direction:column; gap:6px; text-decoration:none;
  background:var(--paper); border:1px solid var(--rule); border-radius:10px; padding:14px;
  transition:border-color 0.15s, box-shadow 0.15s;
}
.more-card:hover { border-color:var(--rule-hi); box-shadow:0 4px 16px rgba(30,27,24,0.06); }
.more-tag { font-family:var(--f-ui); font-size:10.5px; letter-spacing:0.08em; color:var(--red); text-transform:uppercase; font-weight:700; }
.more-hl { font-family:var(--f-broadsheet); font-size:15.5px; font-weight:600; line-height:1.3; color:var(--ink); }
.ai-box {
  margin-top:32px; border-top:1px solid var(--rule); padding-top:16px;
  font-family:var(--f-mono); font-size:11px; color:var(--muted); line-height:1.65;
}
.ai-box a { color:var(--accent); text-decoration:none; }
.sticky-cta {
  position:fixed; inset-inline:0; bottom:0; z-index:30;
  padding:10px 16px calc(10px + env(safe-area-inset-bottom));
  background:rgba(250, 248, 244, 0.94); backdrop-filter:blur(10px);
  border-top:1px solid var(--rule);
  display:flex; justify-content:center; gap:10px;
}
.sticky-cta a.fight-btn {
  flex:1; max-width:360px; display:flex; align-items:center; justify-content:center; height:44px;
  background:var(--red); border:none; border-radius:999px;
  color:#fff; font-family:var(--f-ui); font-weight:600; font-size:14px;
  letter-spacing:0.02em; text-decoration:none;
}
.sticky-cta a.fight-btn:hover { background:#8e2334; }
.sticky-cta button.share-btn {
  height:44px; padding:0 18px; background:var(--paper); color:var(--ink); border-radius:999px;
  border:1px solid var(--rule-hi); font-family:var(--f-ui); font-size:13.5px; font-weight:600;
  cursor:pointer;
}
@media (max-width: 680px) {
  .topbar { padding:10px 14px; }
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
                "publisher": {"@type": "Organization", "name": "The Ringside Gazette — RANKRING"},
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

    mh = dossier.get("media_hooks") or {}
    hero_src = mh.get("hero_image") or "og.svg"
    vid_url = mh.get("video_url")
    if vid_url:
        media_block = (
            '<figure class="cover-art">'
            f'<video controls playsinline preload="metadata" poster="{html.escape(hero_src)}" style="width:100%;border-radius:8px;display:block;">'
            f'<source src="{html.escape(vid_url)}" type="video/mp4" />'
            '</video></figure>'
        )
    else:
        media_block = (
            '<figure class="cover-art">'
            f'<img src="{html.escape(hero_src)}" alt="{html.escape(title)}" width="1200" height="630" loading="eager" style="width:100%;height:auto;border-radius:8px;" />'
            '</figure>'
        )

    body_html = md_to_html(md_text)
    return f"""<!DOCTYPE html>
<html lang="en" dir="ltr">
<head>
  <meta charset="utf-8" />
  <meta name="viewport" content="width=device-width,initial-scale=1,viewport-fit=cover" />
  <title>{html.escape(title)} — The Ringside Gazette</title>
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
    <a class="brand" href="../index.html">← The Ringside Gazette</a>
    <nav style="display:flex;align-items:center;gap:16px;flex-wrap:wrap">
      <a href="../../help/index.html">How It Works</a>
      <a href="../../records/index.html">Records</a>
      <a href="../../contribute/index.html">Build a Bot</a>
      <a class="fight-pill" href="../../?p={html.escape(target_id)}">FIGHT THIS BOSS ▸</a>
    </nav>
  </header>
  <main>
    <div class="kicker">
      <span class="sec-badge">{html.escape(section)}</span>
      <span>{mins} MIN RINGSIDE READ</span>
      <span>·</span>
      <span>LOS ANGELES ARENA DESK</span>
    </div>
    <h1>{html.escape(title)}</h1>
    <p class="dek-lead">{html.escape(dek)}</p>
    <p class="byline">By {html.escape(byline)} · Filed {html.escape(date_nice)}</p>
    {media_block}
    <section class="tale-tape" aria-label="Official Ringside Box Score">
      <div class="tape-head">
        <span>TALE OF THE TAPE · {html.escape(dossier.get("target_short") or dossier["target_label"])}</span>
        <span>OFFICIAL REFEREE: LEAN 4 ✓</span>
      </div>
      <div class="tape-stats">
        <div class="tape-cell"><div class="k">Final Armor (Score)</div><div class="v">{rec["R"]}</div></div>
        <div class="tape-cell"><div class="k">Track / Scale</div><div class="v">s = {rec["scale"]}</div></div>
        {"<div class='tape-cell'><div class='k'>Peak Entry |c|</div><div class='v'>" + str(rec["max_abs"]) + "</div></div>" if rec.get("max_abs") is not None else ""}
        {"<div class='tape-cell'><div class='k'>Nonzero Terms</div><div class='v'>" + str(rec["nnz"]) + "</div></div>" if rec.get("nnz") is not None else ""}
      </div>
      <div class="receipt-links">{" ".join(anchor_links)}</div>
    </section>
    <article>{body_html}</article>
    <section class="more-sec">
      <div class="more-head">MORE FROM THE RINGSIDE GAZETTE</div>
      <div class="more-grid">{more_cards}</div>
    </section>
    <aside class="ai-box">
      <strong>Verify or Build a Bot (Zero Login · No Mining · No Tokens · Apache-2.0 / CC0-1.0):</strong><br/>
      Machine dossier: <a href="dossier.json">dossier.json</a> · Plain text: <a href="index.md">index.md</a> ·
      Agent manifest: <a href="../../llms.txt">/llms.txt</a> · Discovery card: <a href="../../.well-known/rankring.json">/.well-known/rankring.json</a>
    </aside>
  </main>
  <div class="sticky-cta">
    <a class="fight-btn" href="../../?p={html.escape(target_id)}">FIGHT THIS BOSS IN YOUR BROWSER ▸</a>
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


def render_standings_section() -> str:
    """Load data/standings.json, mirror to docs/standings.json, and render broadsheet boxing rankings."""
    st_src = ROOT / "data" / "standings.json"
    if not st_src.exists():
        return ""
    raw = st_src.read_text(encoding="utf-8")
    (DOCS_DIR / "standings.json").write_text(raw, encoding="utf-8")
    data = json.loads(raw)
    div_blocks: List[str] = []
    for d in data.get("divisions", []):
        champ = d.get("champion") or d.get("title_status", "VACANT")
        rows_html: List[str] = []
        for f in d.get("fighters", []):
            rk = "C" if f.get("is_champion") else f"#{f.get('rank', '-')}"
            w, l, dr = int(f.get("wins", 0)), int(f.get("losses", 0)), int(f.get("draws", 0))
            fts, nc = int(f.get("fts", 0)), int(f.get("nc", 0))
            rec_str = f"{w}-{l}-{dr}"
            extras = []
            if fts:
                extras.append(f"{fts} FTS")
            if nc:
                extras.append(f"{nc} NC")
            if extras:
                rec_str += f" ({', '.join(extras)})"
            badges = " ".join(
                f'<span style="font-size:10px;padding:1px 5px;border:1px solid var(--gold);color:var(--gold);border-radius:3px;margin-left:4px;">{html.escape(b)}</span>'
                for b in f.get("badges", [])
            )
            rows_html.append(
                "<tr>"
                f"<td style='padding:6px 8px;font-weight:700;color:var(--gold);white-space:nowrap;'>{html.escape(rk)}</td>"
                f"<td style='padding:6px 8px;'><strong>{html.escape(f['name'])}</strong>{badges}<div style='font-size:11px;opacity:.75;'>{html.escape(f.get('spec',''))}</div></td>"
                f"<td style='padding:6px 8px;font-family:monospace;font-weight:700;white-space:nowrap;'>{html.escape(rec_str)}</td>"
                f"<td style='padding:6px 8px;font-size:12px;opacity:.85;'>{html.escape(f.get('last_bout',''))}</td>"
                "</tr>"
            )
        div_blocks.append(
            "<div style='border:1px solid rgba(255,255,255,.14);border-radius:8px;padding:14px 16px;background:rgba(255,255,255,.02);'>"
            "<div style='display:flex;justify-content:space-between;align-items:baseline;flex-wrap:wrap;gap:6px;border-bottom:1px solid rgba(255,255,255,.12);padding-bottom:8px;margin-bottom:8px;'>"
            f"<div><span style='font-size:11px;letter-spacing:.08em;color:var(--gold);font-weight:700;'>{html.escape(d['code'])} DIVISION</span>"
            f"<h3 style='margin:2px 0 0;font-size:18px;'>{html.escape(d['name'])}</h3></div>"
            f"<div style='font-size:12px;color:var(--gold);font-weight:700;'>TITLE: {html.escape(str(champ))}</div>"
            "</div>"
            f"<div style='font-size:11px;opacity:.72;margin-bottom:10px;'>{html.escape(d.get('weight_limit',''))}</div>"
            "<table style='width:100%;border-collapse:collapse;font-size:13px;'>"
            "<thead><tr style='text-align:left;border-bottom:1px solid rgba(255,255,255,.12);font-size:11px;opacity:.7;text-transform:uppercase;'>"
            "<th style='padding:4px 8px;'>Rk</th><th style='padding:4px 8px;'>Fighter</th><th style='padding:4px 8px;'>W-L-D</th><th style='padding:4px 8px;'>Last Sanctioned Activity</th>"
            "</tr></thead>"
            f"<tbody>{''.join(rows_html)}</tbody></table></div>"
        )
    return (
        "<section id='standings' style='margin:34px 0 28px;border-top:2px solid var(--gold);padding-top:20px;' aria-label='Official Division Standings and Titles'>"
        "<div style='display:flex;justify-content:space-between;align-items:baseline;flex-wrap:wrap;gap:8px;margin-bottom:14px;'>"
        "<div><div style='font-size:11px;letter-spacing:.12em;color:var(--gold);font-weight:700;'>OFFICIAL CHAMPIONSHIP LEDGER · BOXING RECORD STANDARD</div>"
        "<h2 style='margin:4px 0 0;font-size:26px;'>Division Rankings, Titles &amp; Fighter Records</h2></div>"
        "<div style='font-size:12px;opacity:.8;'>Flat-file ledger: <a href='../standings.json' style='color:var(--gold);'>standings.json ↗</a> · W-L-D (FTS = First-to-Solve, NC = No Contest)</div>"
        "</div>"
        "<div style='display:grid;grid-template-columns:repeat(auto-fit,minmax(360px,1fr));gap:16px;'>"
        f"{''.join(div_blocks)}"
        "</div></section>"
    )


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

    for idx, item in enumerate(stories):
        d = item["dossier"]
        md_text = item["md"]
        slug = d["slug"]
        sdir = STORIES_DIR / slug
        sdir.mkdir(parents=True, exist_ok=True)
        related = [s["dossier"] for j, s in enumerate(stories) if j != idx]
        related.sort(key=lambda r: (1 if r["slug"] == COVER_SLUG else 0, 1 if "RINGSIDE" in disp_section(r) else 0), reverse=True)
        (sdir / "index.html").write_text(build_story_page(d, md_text, related), encoding="utf-8")
        (sdir / "index.md").write_text(md_text, encoding="utf-8")
        (sdir / "dossier.json").write_text(json.dumps(d, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        rec = d["receipt"]
        rec_line = f"{d['target_label']} · FINAL ARMOR {rec['R']} · s={rec['scale']} · {rec.get('lean_status', '[propext]')}"
        (sdir / "og.svg").write_text(make_og_svg(disp_headline(d), rec_line, disp_section(d), rec["R"]), encoding="utf-8")

    cover_item = next((s for s in stories if s["dossier"]["slug"] == COVER_SLUG), stories[0])
    other_items = [s for s in stories if s["dossier"]["slug"] != cover_item["dossier"]["slug"]]

    priority = {
        "sonnet-cycle-9": 12,
        "inaugural-gpu-bout-astra-gift-003": 11,
        "sedenions-107-pure-ternary": 10,
        "zero-of-155m-closed-188x-silicon": 9,
        "cl41-162-sedenions-101-ten-ai-scope": 8,
        "ten-buried-diamonds": 7,
        "sym3-12-strike": 6,
    }
    other_items.sort(key=lambda s: (priority.get(s["dossier"]["slug"], 0), s["dossier"].get("published_utc", "")), reverse=True)

    wire_items = other_items[:4]
    grid_items = other_items

    cd = cover_item["dossier"]
    crec = cd["receipt"]
    cmins = read_minutes(cover_item["md"])

    wire_html = "".join(
        f'<a class="wire-item" href="{html.escape(w["dossier"]["slug"])}/">'
        f'  <div class="wire-kicker"><span>{html.escape(disp_section(w["dossier"]))}</span><span class="wire-score">FINAL: {w["dossier"]["receipt"]["R"]}</span></div>'
        f'  <div class="wire-hl">{html.escape(disp_headline(w["dossier"]))}</div>'
        f'</a>'
        for w in wire_items
    )

    cards_html = []
    for item in grid_items:
        d = item["dossier"]
        rec = d["receipt"]
        sec = disp_section(d)
        mins = read_minutes(item["md"])
        boss_short = d.get("target_short") or d["target_id"].upper()
        cards_html.append(
            f'<article class="np-card" data-sec="{html.escape(sec)}">'
            f'  <a class="np-link" href="{html.escape(d["slug"])}/">'
            f'    <div class="np-top">'
            f'      <span class="np-sec">{html.escape(sec)}</span>'
            f'      <span class="np-time">{mins} MIN · {html.escape(d["published_utc"][:10])}</span>'
            f'    </div>'
            f'    <h3 class="np-hl">{html.escape(disp_headline(d))}</h3>'
            f'    <p class="np-dek">{html.escape(disp_dek(d))}</p>'
            f'    <div class="np-boxscore">'
            f'      <span>BOSS: <strong>{html.escape(boss_short)}</strong></span>'
            f'      <span class="np-final">ARMOR {rec["R"]} · LEAN 4 ✓</span>'
            f'    </div>'
            f'  </a>'
            f'</article>'
        )

    idx_html = f"""<!DOCTYPE html>
<html lang="en" dir="ltr">
<head>
  <meta charset="utf-8" />
  <meta name="viewport" content="width=device-width,initial-scale=1,viewport-fit=cover" />
  <title>The Ringside Gazette — RANKRING Robot-Fighting Newspaper</title>
  <meta name="description" content="Ringside fight reports, upsets, box scores, and post-bout teardowns from RANKRING's mathematical robot combat arena — verified by Lean 4." />
  <meta property="og:type" content="website" />
  <meta property="og:title" content="The Ringside Gazette — RANKRING Robot-Fighting Daily" />
  <meta property="og:description" content="Upsets, knockouts, scrap-heap teardowns, and Lean 4 box scores from the mathematical robot-fighting cage." />
  <meta property="og:url" content="{SITE_BASE}/stories/" />
  <meta property="og:image" content="{SITE_BASE}/og-card.png" />
  <meta name="twitter:card" content="summary_large_image" />
  <link rel="canonical" href="{SITE_BASE}/stories/" />
  <link rel="icon" type="image/svg+xml" href="../favicon.svg" />
  <link rel="apple-touch-icon" sizes="180x180" href="../apple-touch-icon.png" />
  <link rel="alternate" type="application/atom+xml" href="../feed.xml" />
  <style>
    @import url("../fonts/fonts.css");
    :root {{
      color-scheme: light;
      --bg: #faf8f4;
      --paper: #ffffff;
      --paper-hi: #f4f0e8;
      --ink: #1e1b18;
      --ink-soft: #4c463f;
      --muted: #7c756b;
      --rule: #e6e0d5;
      --rule-hi: #c9bfb0;
      --gold: #9a783a;
      --red: #a62c3f;
      --emerald: #1d7557;
      --f-broadsheet: "Newsreader", Georgia, "Iowan Old Style", serif;
      --f-headline: "Newsreader", Georgia, "Iowan Old Style", serif;
      --f-score: "Chakra Petch", sans-serif;
      --f-ui: "Space Grotesk", -apple-system, sans-serif;
      --f-mono: "JetBrains Mono", ui-monospace, monospace;
    }}
    * {{ box-sizing: border-box; }}
    body {{
      margin: 0; color: var(--ink); font-family: var(--f-broadsheet); -webkit-font-smoothing: antialiased;
      background:
        radial-gradient(ellipse 75% 420px at 50% -40px, rgba(166, 44, 63, 0.04), transparent 65%),
        var(--bg);
    }}
    .nav-bar {{
      position: sticky; top: 0; z-index: 30;
      display: flex; justify-content: space-between; align-items: center; gap: 14px; flex-wrap: wrap;
      padding: 11px 28px; border-bottom: 1px solid var(--rule);
      background: rgba(250, 248, 244, 0.92); backdrop-filter: blur(12px);
      font-family: var(--f-ui); font-size: 12.5px; font-weight: 600;
    }}
    .nav-bar a {{ color: var(--muted); text-decoration: none; }}
    .nav-bar a:hover {{ color: var(--ink); }}
    .nav-bar a.back {{ color: var(--ink); font-weight: 600; }}
    .nav-right {{ display: flex; gap: 18px; align-items: center; flex-wrap: wrap; }}
    .nav-fight {{
      font-family: var(--f-ui); font-size: 12.5px; letter-spacing: 0.02em;
      background: var(--red); color: #fff !important; padding: 6px 14px; font-weight: 600; border-radius: 999px;
    }}
    .nav-fight:hover {{ background: #8e2334; }}

    main {{ max-width: 1220px; margin: 0 auto; padding: 24px 24px 84px; }}

    /* Authentic Broadsheet Newspaper Masthead with Left & Right Ear Boxes */
    .masthead {{
      display: grid; grid-template-columns: 230px 1fr 230px; gap: 18px; align-items: center;
      padding: 18px 0 20px; border-top: 2px solid var(--ink);
    }}
    .ear-box {{
      border: 1px solid var(--rule); border-radius: 10px; background: var(--paper); padding: 11px 13px;
      font-family: var(--f-ui); font-size: 11.5px; line-height: 1.42;
      box-shadow: 0 2px 10px rgba(30,27,24,0.03);
    }}
    .ear-kicker {{
      font-family: var(--f-ui); font-size: 10.5px; font-weight: 700; letter-spacing: 0.08em;
      text-transform: uppercase; color: var(--red); margin-bottom: 3px;
    }}
    .ear-box.is-right .ear-kicker {{ color: var(--emerald); }}
    .ear-box strong {{ color: var(--ink); display: block; margin-bottom: 3px; }}
    .ear-box a {{ color: var(--gold); text-decoration: none; font-weight: 600; font-size: 11px; }}
    .mast-center {{ text-align: center; }}
    .mast-eye {{
      font-family: var(--f-ui); font-size: 10.5px; font-weight: 600; letter-spacing: 0.2em;
      text-transform: uppercase; color: var(--gold); margin-bottom: 4px;
    }}
    .masthead h1 {{
      font-family: var(--f-broadsheet); font-size: clamp(34px, 5vw, 58px);
      font-weight: 600; letter-spacing: -0.015em;
      margin: 0; line-height: 1.02; color: var(--ink);
    }}
    .mast-motto {{
      font-style: italic; font-size: 15px; color: var(--muted); margin-top: 6px;
    }}
    .dateline-strip {{
      display: flex; justify-content: space-between; align-items: center; gap: 14px; flex-wrap: wrap;
      padding: 8px 4px; margin-bottom: 26px;
      border-top: 3px double var(--rule-hi); border-bottom: 1.5px solid var(--ink);
      font-family: var(--f-ui); font-size: 11px; font-weight: 600; letter-spacing: 0.09em;
      text-transform: uppercase; color: var(--ink-soft);
    }}

    /* 3-Column Broadsheet Front-Page Spread with Vertical Column Rules */
    .front-spread {{
      display: grid; grid-template-columns: 260px 1fr 260px; gap: 0;
      border-bottom: 3px double var(--rule-hi); padding-bottom: 28px; margin-bottom: 28px;
    }}
    .col-wire {{
      padding-right: 20px; border-right: 1px solid var(--rule);
      display: flex; flex-direction: column; gap: 14px;
    }}
    .col-lead {{
      padding: 0 26px; border-right: 1px solid var(--rule);
    }}
    .col-corner {{
      padding-left: 20px; display: flex; flex-direction: column; gap: 16px;
    }}
    .col-label {{
      font-family: var(--f-ui); font-size: 11px; font-weight: 700; letter-spacing: 0.1em;
      text-transform: uppercase; color: var(--gold);
      border-bottom: 1.5px solid var(--red); padding-bottom: 5px; margin-bottom: 4px;
    }}
    .wire-item {{
      display: block; text-decoration: none; color: inherit;
      padding-bottom: 13px; border-bottom: 1px dotted var(--rule-hi);
    }}
    .wire-item:last-child {{ border-bottom: none; }}
    .wire-kicker {{
      display: flex; justify-content: space-between; align-items: center;
      font-family: var(--f-ui); font-size: 10.5px; font-weight: 700; letter-spacing: 0.06em;
      color: var(--red); text-transform: uppercase; margin-bottom: 4px;
    }}
    .wire-score {{ font-family: var(--f-score); font-size: 11px; color: var(--emerald); }}
    .wire-hl {{
      font-family: var(--f-broadsheet); font-size: 16px; font-weight: 600; line-height: 1.3; color: var(--ink);
    }}
    .wire-item:hover .wire-hl {{ color: var(--red); }}

    /* Center Lead Banner Story */
    .lead-flag {{
      display: inline-flex; align-items: center; gap: 8px; border-radius: 999px;
      font-family: var(--f-ui); font-size: 10.5px; font-weight: 700; letter-spacing: 0.08em;
      text-transform: uppercase; color: var(--red); background: rgba(166, 44, 63, 0.09);
      border: 1px solid rgba(166, 44, 63, 0.22); padding: 3px 11px; margin-bottom: 12px;
    }}
    .col-lead h2 {{
      font-family: var(--f-headline); font-size: clamp(28px, 3.2vw, 42px); font-weight: 600;
      line-height: 1.1; margin: 0 0 12px; letter-spacing: -0.015em;
    }}
    .col-lead h2 a {{ color: var(--ink); text-decoration: none; }}
    .col-lead h2 a:hover {{ color: var(--red); }}
    .lead-poster {{
      display: block; border: 1px solid var(--rule); border-radius: 12px; margin-bottom: 14px;
      background: var(--paper-hi); overflow: hidden; box-shadow: 0 4px 16px rgba(30,27,24,0.05);
    }}
    .lead-poster img {{ display: block; width: 100%; height: auto; }}
    .lead-dek {{ font-size: 18px; line-height: 1.54; color: var(--ink-soft); margin: 0 0 12px; }}
    .lead-by {{
      font-family: var(--f-ui); font-size: 12px; color: var(--muted); margin-bottom: 14px;
    }}
    .lead-btns {{ display: flex; gap: 10px; flex-wrap: wrap; }}
    .btn-read, .btn-ring {{
      display: inline-flex; align-items: center; justify-content: center; border-radius: 999px;
      padding: 9px 18px; text-decoration: none; font-family: var(--f-ui);
      font-size: 13px; font-weight: 600; letter-spacing: 0.01em;
    }}
    .btn-read {{ border: 1px solid var(--rule-hi); color: var(--ink); background: var(--paper); }}
    .btn-read:hover {{ border-color: var(--gold); color: var(--gold); }}
    .btn-ring {{ background: var(--red); color: #fff; }}
    .btn-ring:hover {{ background: #8e2334; }}

    /* Right Column Coach's Corner */
    .primer-box {{
      background: var(--paper); border: 1px solid var(--rule); border-radius: 12px; padding: 15px 16px;
      font-family: var(--f-ui); font-size: 13px; line-height: 1.55; color: var(--ink-soft);
      box-shadow: 0 2px 10px rgba(30,27,24,0.03);
    }}
    .primer-box h3 {{
      font-family: var(--f-broadsheet); font-size: 18px; font-weight: 600;
      color: var(--ink); margin: 0 0 8px;
    }}
    .primer-box p {{ margin: 0 0 10px; }}
    .primer-link {{
      display: inline-block; font-family: var(--f-ui); font-size: 12px; font-weight: 600;
      color: var(--red); text-decoration: none;
    }}
    .primer-link:hover {{ text-decoration: underline; }}

    /* Section Filter Strip */
    .section-strip {{
      display: flex; justify-content: space-between; align-items: center; gap: 12px; flex-wrap: wrap;
      margin-bottom: 20px;
    }}
    .tabs {{ display: flex; gap: 8px; flex-wrap: wrap; }}
    .tab {{
      appearance: none; cursor: pointer; background: var(--paper); color: var(--ink-soft);
      border: 1px solid var(--rule); border-radius: 999px; padding: 6px 14px;
      font-family: var(--f-ui); font-size: 12px; font-weight: 600;
    }}
    .tab:hover {{ border-color: var(--rule-hi); color: var(--ink); }}
    .tab.is-active {{ border-color: var(--ink); background: var(--ink); color: #fff; }}

    /* 3-Column Newspaper Dispatch Grid */
    .np-grid {{
      display: grid; grid-template-columns: repeat(3, minmax(0, 1fr)); gap: 18px;
    }}
    .np-card {{
      background: var(--paper); border: 1px solid var(--rule); border-radius: 14px;
      box-shadow: 0 2px 12px rgba(30,27,24,0.03);
      transition: border-color 0.15s, transform 0.15s, box-shadow 0.15s;
    }}
    .np-card:hover {{ border-color: var(--rule-hi); transform: translateY(-2px); box-shadow: 0 8px 24px rgba(30,27,24,0.07); }}
    .np-link {{
      display: flex; flex-direction: column; height: 100%; padding: 18px 18px 15px;
      text-decoration: none; color: inherit;
    }}
    .np-top {{
      display: flex; justify-content: space-between; align-items: center; gap: 8px;
      margin-bottom: 8px; padding-bottom: 6px; border-bottom: 1px solid var(--rule);
    }}
    .np-sec {{
      font-family: var(--f-ui); font-size: 10.5px; font-weight: 700; letter-spacing: 0.08em;
      text-transform: uppercase; color: var(--red);
    }}
    .np-time {{ font-family: var(--f-ui); font-size: 11px; color: var(--muted); }}
    .np-hl {{
      font-family: var(--f-headline); font-size: 20px; font-weight: 600;
      line-height: 1.24; letter-spacing: -0.01em;
      color: var(--ink); margin: 0 0 10px;
    }}
    .np-card:hover .np-hl {{ color: var(--red); }}
    .np-dek {{
      font-family: var(--f-broadsheet); font-size: 15.5px; line-height: 1.5;
      color: var(--ink-soft); margin: 0 0 14px; flex: 1;
    }}
    .np-boxscore {{
      display: flex; justify-content: space-between; align-items: center; gap: 8px;
      padding: 7px 10px; background: var(--paper-hi); border: 1px solid var(--rule); border-radius: 8px;
      font-family: var(--f-score); font-size: 11.5px; color: var(--muted);
    }}
    .np-boxscore strong {{ color: var(--ink); }}
    .np-final {{ color: var(--emerald); font-weight: 700; }}

    @media (max-width: 1000px) {{
      .masthead {{ grid-template-columns: 1fr; text-align: center; }}
      .ear-box {{ display: none; }}
      .front-spread {{ grid-template-columns: 1fr; gap: 22px; }}
      .col-wire, .col-lead {{ padding: 0 0 20px; border-right: none; border-bottom: 1px solid var(--rule-hi); }}
      .col-corner {{ padding: 0; }}
      .np-grid {{ grid-template-columns: repeat(2, minmax(0, 1fr)); }}
    }}
    @media (max-width: 640px) {{
      .np-grid {{ grid-template-columns: 1fr; }}
      .nav-bar {{ padding: 10px 14px; }}
      main {{ padding: 16px 14px 64px; }}
    }}
  </style>
</head>
<body>
  <header class="nav-bar">
    <a class="back" href="../">← BACK TO THE RING</a>
    <nav class="nav-right">
      <a href="../help/index.html">How It Works</a>
      <a href="../records/index.html">Records</a>
      <a href="../contribute/index.html">Build a Bot</a>
      <a class="nav-fight" href="../">FIGHT NOW ▸</a>
    </nav>
  </header>

  <main>
    <div class="masthead">
      <div class="ear-box">
        <div class="ear-kicker">TONIGHT'S MAIN EVENT</div>
        <strong>HYDRA-V2 vs. 16D SEDENIONS</strong>
        <div>Record to Beat: 107 Armor</div>
        <a href="../?p=sed_z1">STEP INTO CAGE →</a>
      </div>
      <div class="mast-center">
        <div class="mast-eye">OFFICIAL ROBOT-COMBAT &amp; MATH-PROOF DAILY</div>
        <h1>The Ringside Gazette</h1>
        <div class="mast-motto">“Every Hit Checked in Exact Arithmetic · Every Record Sealed in Lean 4”</div>
      </div>
      <div class="ear-box is-right">
        <div class="ear-kicker">REFEREE SCOREBOARD</div>
        <strong>46 RECORDS CERTIFIED</strong>
        <div>0 Judges · 0 Tokens · Public Domain</div>
        <a href="../records/index.html">INSPECT PROOF WALL →</a>
      </div>
    </div>

    <div class="dateline-strip">
      <span>VOL. I · ISSUE 13 · LOS ANGELES</span>
      <span>{len(stories)} VERIFIED RINGSIDE REPORTS</span>
      <span>FREE RINGSIDE EDITION · <a href="../feed.xml" style="color:var(--gold);text-decoration:none;">ATOM WIRE ↗</a></span>
    </div>

    <!-- 3-Column Front-Page Broadsheet Spread -->
    <section class="front-spread" aria-label="Front Page Spread">
      <aside class="col-wire">
        <div class="col-label">MORNING BOX SCORES</div>
        {wire_html}
      </aside>

      <article class="col-lead">
        <span class="lead-flag">FRONT PAGE EXCLUSIVE · {html.escape(disp_section(cd))}</span>
        <h2><a href="{html.escape(cd['slug'])}/">{html.escape(disp_headline(cd))}</a></h2>
        <a class="lead-poster" href="{html.escape(cd['slug'])}/">
          <img src="{html.escape(cd['slug'])}/og.svg" alt="{html.escape(disp_headline(cd))}" width="1200" height="630" />
        </a>
        <p class="lead-dek">{html.escape(disp_dek(cd))}</p>
        <div class="lead-by">By {html.escape(cd['byline'])} · {cmins} min read · Final Armor: {crec['R']} (Lean 4 Verified)</div>
        <div class="lead-btns">
          <a class="btn-read" href="{html.escape(cd['slug'])}/">READ FULL RINGSIDE STORY →</a>
          <a class="btn-ring" href="../?p={html.escape(cd['target_id'])}">FIGHT THIS BOSS ▸</a>
        </div>
      </article>

      <aside class="col-corner">
        <div class="col-label">NEW TO THE RING?</div>
        <div class="primer-box">
          <h3>What Is Mathematical Robot Fighting?</h3>
          <p>
            Every boss in RANKRING is a real multiplication problem from 3D robotics, AI, or physics—plated in heavy armor (one plate per multiplication).
          </p>
          <p>
            Tap <strong>FIGHT</strong> or leave <strong>IDLE</strong> running: a 30 KB robot inside your browser tries millions of legal moves per second to rip armor plates off without changing a single answer.
          </p>
          <a class="primer-link" href="../help/index.html">READ THE 60-SECOND GUIDE →</a>
        </div>
        <div class="primer-box">
          <h3>Enter Your Own Fighter</h3>
          <p>
            Anyone—or any AI coding agent—can enter a custom C99/WebAssembly bot or Python solver into the cage.
          </p>
          <a class="primer-link" href="../contribute/index.html">OPEN BOT LOCKER →</a>
        </div>
      </aside>
    </section>

    <div class="section-strip">
      <div class="tabs" role="tablist">
        <button type="button" class="tab is-active" data-filter="ALL">ALL RINGSIDE REPORTS ({len(grid_items)})</button>
        <button type="button" class="tab" data-filter="TITLE">TITLE FIGHTS</button>
        <button type="button" class="tab" data-filter="UPSET">UPSETS &amp; HEAVYWEIGHTS</button>
        <button type="button" class="tab" data-filter="BOT">TEARDOWNS &amp; TACTICS</button>
      </div>
    </div>

    <section class="np-grid" id="storyGrid">
      {"".join(cards_html)}
    </section>

    {render_standings_section()}
  </main>

  <script>
    const tabs = document.querySelectorAll(".tab");
    const cards = document.querySelectorAll(".np-card");
    tabs.forEach((t) => {{
      t.addEventListener("click", () => {{
        tabs.forEach((x) => x.classList.remove("is-active"));
        t.classList.add("is-active");
        const f = t.dataset.filter;
        cards.forEach((c) => {{
          const sec = c.dataset.sec || "";
          let show = f === "ALL";
          if (f === "TITLE") show = sec.includes("TITLE") || sec.includes("MAIN") || sec.includes("SPECIAL") || sec.includes("4:03");
          if (f === "UPSET") show = sec.includes("UPSET") || sec.includes("HEAVY") || sec.includes("COUNCIL");
          if (f === "BOT") show = sec.includes("BOT") || sec.includes("GYM") || sec.includes("CORNER") || sec.includes("REFEREE");
          c.style.display = show ? "" : "none";
        }});
      }});
    }});
  </script>
</body>
</html>
"""
    (STORIES_DIR / "index.html").write_text(idx_html, encoding="utf-8")

    now_iso = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    news_json = {
        "updated_utc": now_iso,
        "stories_index_url": "stories/index.html",
        "world_records_total": 34,
        "lean4_proofs_total": 46,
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
                "score": item["dossier"]["receipt"]["R"],
            }
            for item in stories
        ],
    }
    (DOCS_DIR / "news.json").write_text(json.dumps(news_json, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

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
        "  <title>The Ringside Gazette — RANKRING</title>\n"
        f"  <id>{SITE_BASE}/feed.xml</id>\n"
        f"  <link href=\"{SITE_BASE}/stories/\"/>\n"
        f"  <updated>{now_iso}</updated>\n"
        + "\n".join(entries)
        + "\n</feed>\n"
    )
    (DOCS_DIR / "feed.xml").write_text(feed_xml, encoding="utf-8")

    # docs/llms-full.txt (<= 120 KB hard cap, rolling latest 20 narratives + compact metadata)
    llms_header = f"# RANKRING — The Ringside Gazette Full Archive\nSource: {SITE_BASE}/stories/\n---\n"
    full_chunks = [llms_header]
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
        f"BUILT {len(stories)} Ringside Gazette stories -> docs/stories/ | "
        f"cover={cd['slug']} | llms-full.txt={len(llms_full.encode('utf-8'))}B"
    )


if __name__ == "__main__":
    main()
