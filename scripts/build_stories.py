#!/usr/bin/env python3
"""
RANKRING — Story-First Static HTML & AI-SEO Pipeline (`scripts/build_stories.py`).
License: Apache-2.0

Compiles every Los Angeles Press Corps dispatch (`news/<slug>.md` + `news/<slug>.dossier.json`)
from ONE canonical AST into:
  - `docs/stories/<slug>/index.html`   (Mobile-first semantic HTML, inline `[propext]` receipt card,
                                        JSON-LD NewsArticle + ScholarlyArticle + Dataset,
                                        sticky mobile `FIGHT THIS BOSS ON YOUR PHONE` CTA)
  - `docs/stories/<slug>/index.md`     (Clean plain-text Markdown twin)
  - `docs/stories/<slug>/dossier.json` (Machine-verifiable Cold-Critic receipt dossier)
  - `docs/stories/<slug>/og.svg`       (1200x630 crisp `#050608` typographic social card)
  - `docs/stories/index.html`          (Reverse-chronological mobile ledger of dispatches)
  - `docs/feed.xml`                    (Atom 1.0 syndication feed)
  - `docs/sitemap.xml`                 (Canonical sitemap)
  - `docs/llms.txt`                    (<= 4 KB concise AI discovery manifest)
  - `docs/llms-full.txt`               (<= 120 KB rolling latest 20 stories + compact receipts, ZERO raw tensors)
  - `docs/.well-known/rankring.json`(Machine-readable Agent Discovery Card)
  - `docs/news.json`                   (Ticker feed pointing directly to mobile-first `stories/<slug>/`)
"""
from __future__ import annotations

import html
import json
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

    def inline(txt: str) -> str:
        s = html.escape(txt, quote=False)
        # Display math $$...$$ and inline math $...$ (ignoring escaped \$)
        s = re.sub(r"\$\$([^$]+)\$\$", lambda m: render_math_unicode(m.group(1)), s)
        s = re.sub(r"(?<!\\)\$([^$\n]+?)\$", lambda m: render_math_unicode(m.group(1)), s)
        s = s.replace(r"\$", "$")
        # Markdown links [label](url)
        s = re.sub(
            r"\[([^\]]+)\]\(([^)]+)\)",
            lambda m: f'<a href="{html.escape(m.group(2), quote=True)}">{m.group(1)}</a>',
            s,
        )
        # Bold **text**
        s = re.sub(r"\*\*([^*]+)\*\*", r"<strong>\1</strong>", s)
        # Italic *text*
        s = re.sub(r"(?<!\*)\*([^*]+)\*(?!\*)", r"<em>\1</em>", s)
        # Inline code `text`
        s = re.sub(r"`([^`]+)`", r"<code>\1</code>", s)
        return s

    for raw in lines:
        ln = raw.rstrip()
        if ln.startswith("```"):
            if in_ul:
                out.append("</ul>")
                in_ul = False
            if not in_code:
                out.append("<pre><code>")
                in_code = True
            else:
                out.append("</code></pre>")
                in_code = False
            continue
        if in_code:
            out.append(html.escape(ln))
            continue
        if not ln.strip():
            if in_ul:
                out.append("</ul>")
                in_ul = False
            continue
        if ln.startswith("# "):
            continue  # H1 rendered in editorial header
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


def make_og_svg(title: str, receipt_line: str, badge: str) -> str:
    """Deterministic 1200x630 Stone-palette (#0b0a09 / #d4a24c / #c8102e) OpenGraph card."""
    words = title.split()
    wrapped: List[str] = []
    cur = ""
    for w in words:
        if len(cur) + len(w) + 1 <= 28:
            cur = (cur + " " + w).strip()
        else:
            wrapped.append(cur)
            cur = w
    if cur:
        wrapped.append(cur)
    wrapped = wrapped[:4]
    title_svg = "\n".join(
        f'  <text x="64" y="{175 + i * 68}" fill="#F3EDE2" font-family="Georgia,serif" '
        f'font-size="50" font-weight="700">{html.escape(line)}</text>'
        for i, line in enumerate(wrapped)
    )
    return f"""<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="630" viewBox="0 0 1200 630">
  <rect width="1200" height="630" fill="#0B0A09"/>
  <rect x="28" y="28" width="1144" height="574" fill="none" stroke="#282420" stroke-width="2"/>
  <path d="M28,52 L28,28 L52,28 M1148,28 L1172,28 L1172,52 M28,578 L28,602 L52,602 M1148,602 L1172,602 L1172,578" fill="none" stroke="#D4A24C" stroke-width="2.5"/>
  <text x="64" y="92" fill="#D4A24C" font-family="ui-monospace,SFMono-Regular,Menlo,monospace" font-size="21" letter-spacing="3">RANKRING · LOS ANGELES PRESS CORPS · {html.escape(badge)}</text>
  <line x1="64" y1="112" x2="1136" y2="112" stroke="#C8102E" stroke-width="1.5" stroke-opacity="0.75"/>
{title_svg}
  <!-- Forged Brass Wireframe Glyph -->
  <g transform="translate(970,315)" stroke="#D4A24C" stroke-opacity="0.72" fill="none" stroke-width="1.8">
    <circle cx="0" cy="0" r="138" stroke="#F3EDE2" stroke-opacity="0.14" stroke-width="1"/>
    <polygon points="0,-130 92,-92 130,0 92,92 0,130 -92,92 -130,0 -92,-92"/>
    <polygon points="0,-84 59,-59 84,0 59,59 0,84 -59,59 -84,0 -59,-59" stroke="#C8102E" stroke-opacity="0.55"/>
    <circle cx="0" cy="0" r="7" fill="#D4A24C"/>
  </g>
  <line x1="64" y1="518" x2="1136" y2="518" stroke="#282420" stroke-width="1"/>
  <text x="64" y="564" fill="#8D867E" font-family="ui-monospace,SFMono-Regular,Menlo,monospace" font-size="23">{html.escape(receipt_line)}</text>
</svg>
"""


STORY_CSS = """
:root {
  color-scheme: dark;
  --bg: #0b0a09;
  --surface: #12100e;
  --ink: #f3ede2;
  --muted: #8d867e;
  --line: #282420;
  --line-hi: #3e3730;
  --accent: #d4a24c;
  --red: #c8102e;
  --emerald: #2fd68c;
  --f-display: Georgia, "Iowan Old Style", "Palatino Linotype", serif;
  --f-ui: -apple-system, BlinkMacSystemFont, "Helvetica Neue", "Segoe UI", sans-serif;
  --f-mono: ui-monospace, "SFMono-Regular", Menlo, Consolas, monospace;
}
* { box-sizing:border-box; }
body {
  margin:0;
  background:
    radial-gradient(ellipse 70% 45% at 50% 0%, rgba(200, 16, 46, 0.08), transparent 62%),
    var(--bg);
  color:var(--ink);
  font-family:var(--f-display);
  line-height:1.72;
  -webkit-font-smoothing:antialiased;
}
.topbar {
  position:sticky; top:0; z-index:20;
  display:flex; align-items:center; justify-content:space-between; gap:12px;
  padding:14px 28px;
  background:rgba(11, 10, 9, 0.94);
  border-bottom:1px solid var(--line);
  font-family:var(--f-mono); font-size:11px; letter-spacing:0.14em; text-transform:uppercase;
}
.topbar a { color:var(--muted); text-decoration:none; transition:color 0.15s; }
.topbar a:hover { color:var(--ink); }
.topbar .brand {
  font-family:var(--f-display); font-size:14px; font-weight:700;
  letter-spacing:0.26em; color:var(--ink);
}
main { max-width:690px; margin:0 auto; padding:32px 20px 112px; }
.kicker {
  font-family:var(--f-mono); font-size:11px; color:var(--accent);
  letter-spacing:0.18em; text-transform:uppercase; margin-bottom:12px;
}
h1 {
  font-family:var(--f-ui); font-size:clamp(30px,6vw,44px); font-weight:800;
  line-height:1.12; letter-spacing:0.025em; text-transform:uppercase;
  color:var(--ink); margin:0 0 14px;
}
.byline {
  font-family:var(--f-mono); font-size:11.5px; letter-spacing:0.06em;
  color:var(--muted); margin:0 0 24px;
}
.receipt {
  border:1px solid var(--line-hi); border-top:2px solid var(--accent);
  padding:16px 18px; margin:20px 0 28px;
  font-family:var(--f-mono); font-size:12.5px; background:var(--surface);
  font-variant-numeric:tabular-nums;
}
.receipt-head {
  display:flex; justify-content:space-between; align-items:center; gap:8px; flex-wrap:wrap;
  color:var(--accent); font-weight:700; margin-bottom:10px;
}
.receipt-head span:last-child { color:var(--emerald); }
.receipt-grid { display:flex; flex-wrap:wrap; gap:14px; color:var(--ink); margin-bottom:10px; }
.receipt-links { display:flex; flex-wrap:wrap; gap:14px; font-size:11.5px; }
.receipt-links a { color:var(--accent); text-decoration:none; }
.receipt-links a:hover { color:var(--ink); text-decoration:underline; }
article p { font-size:18px; margin:0 0 18px; color:#ebe4d7; }
article h2 {
  font-family:var(--f-ui); font-size:21px; font-weight:700; letter-spacing:-0.01em;
  color:var(--ink); margin:32px 0 12px; border-top:1px solid var(--line); padding-top:20px;
}
article h3 { font-family:var(--f-ui); font-size:17px; font-weight:700; color:var(--accent); margin:22px 0 8px; }
article ul { padding-inline-start:20px; margin:0 0 18px; font-size:17px; color:#ebe4d7; }
article li { margin-bottom:9px; }
article blockquote {
  margin:22px 0; padding:6px 0 6px 18px;
  border-inline-start:2px solid var(--red);
  color:#dfd7c8; font-style:italic;
}
article a { color:var(--accent); text-decoration:underline; text-underline-offset:3px; }
article a:hover { color:var(--ink); }
article code {
  font-family:var(--f-mono); font-size:0.86em;
  background:var(--surface); border:1px solid var(--line); color:var(--ink); padding:1px 5px;
}
article .math { font-family:var(--f-mono); font-size:0.92em; color:var(--ink); }
.ai-box {
  margin-top:36px; border-top:1px solid var(--line); padding-top:18px;
  font-family:var(--f-mono); font-size:11.5px; color:var(--muted); line-height:1.6;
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
  flex:1; max-width:460px; display:flex; align-items:center; justify-content:center; height:48px;
  background:linear-gradient(180deg, #d91434 0%, #9c0a22 100%);
  border:1px solid rgba(255, 224, 150, 0.35);
  clip-path:polygon(10px 0, calc(100% - 10px) 0, 100% 10px, 100% calc(100% - 10px), calc(100% - 10px) 100%, 10px 100%, 0 calc(100% - 10px), 0 10px);
  color:#f8f3ea; font-family:var(--f-ui); font-weight:800; font-size:13.5px;
  letter-spacing:0.22em; text-decoration:none; white-space:nowrap;
}
.sticky-cta a.fight-btn:hover { filter:brightness(1.1); }
.sticky-cta button.share-btn {
  height:48px; padding:0 18px; background:transparent; color:var(--ink);
  border:1px solid var(--line-hi); font-family:var(--f-mono); font-size:11px;
  letter-spacing:0.16em; cursor:pointer;
}
.sticky-cta button.share-btn:hover { border-color:var(--accent); color:var(--accent); }
"""


def build_story_page(dossier: Dict[str, Any], md_text: str) -> str:
    slug = dossier["slug"]
    title = dossier["headline"]
    dek = dossier["dek"]
    byline = dossier["byline"]
    date_iso = dossier["published_utc"]
    target_id = dossier["target_id"]
    tag = dossier["tag"]
    rec = dossier["receipt"]
    canonical = f"{SITE_BASE}/stories/{slug}/"
    fight_href = f"{FIGHT_BASE}/?p={target_id}&story={slug}&ref=story"

    # Build receipt line & links
    r_parts = [f"R {rec['R']}", f"s {rec['scale']}"]
    if rec.get("max_abs") is not None:
        r_parts.append(f"max|c| {rec['max_abs']}")
    if rec.get("nnz") is not None:
        r_parts.append(f"nnz {rec['nnz']}")
    receipt_line = "  ·  ".join(r_parts) + "  ·  [propext]"

    anchor_links = []
    for a in dossier.get("narrative_anchors", []):
        anchor_links.append(f'<a href="{html.escape(a["url"], quote=True)}">&#9656; {html.escape(a["label"])}</a>')
    anchor_links.append('<a href="dossier.json">&#9656; dossier.json</a>')
    anchor_links.append('<a href="index.md">&#9656; index.md</a>')

    json_ld = {
        "@context": "https://schema.org",
        "@graph": [
            {
                "@type": "NewsArticle",
                "headline": title,
                "description": dek,
                "datePublished": date_iso,
                "author": {"@type": "Person", "name": dossier["reporter"]},
                "publisher": {"@type": "Organization", "name": "RANKRING"},
                "isAccessibleForFree": True,
                "mainEntityOfPage": canonical,
                "image": f"{canonical}og.svg",
            },
            {
                "@type": "ScholarlyArticle",
                "name": title,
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
  <title>{html.escape(title)} — RANKRING</title>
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
    <a class="brand" href="{FIGHT_BASE}/">RANKRING</a>
    <nav style="display:flex;gap:16px">
      <a href="../../records/index.html">RECORDS</a>
      <a href="../index.html">DISPATCHES</a>
      <a href="{FIGHT_BASE}/?p={html.escape(target_id)}&story={html.escape(slug)}">FIGHT</a>
    </nav>
  </header>
  <main>
    <div class="kicker">{html.escape(tag)} · LOS ANGELES PRESS CORPS</div>
    <h1>{html.escape(title)}</h1>
    <p class="byline">{html.escape(byline)} · {html.escape(date_iso)}</p>
    <section class="receipt" aria-label="Verified mathematical receipt">
      <div class="receipt-head">
        <span>{html.escape(dossier["target_label"])}</span>
        <span>VERIFIED · {html.escape(rec.get("lean_status", "[propext]"))}</span>
      </div>
      <div class="receipt-grid">
        <span><bdi dir="ltr">R {rec["R"]}</bdi></span>
        <span><bdi dir="ltr">s {rec["scale"]}</bdi></span>
        {"<span><bdi dir='ltr'>max|c| " + str(rec["max_abs"]) + "</bdi></span>" if rec.get("max_abs") is not None else ""}
        {"<span><bdi dir='ltr'>nnz " + str(rec["nnz"]) + "</bdi></span>" if rec.get("nnz") is not None else ""}
        <span>{html.escape(rec.get("track", "Hardware s=1"))}</span>
      </div>
      <div class="receipt-links">{" ".join(anchor_links)}</div>
    </section>
    <article>{body_html}</article>
    <aside class="ai-box">
      <strong>Verify or Enter (Zero Login · No Mining · No Tokens · Apache-2.0 / CC0-1.0):</strong><br/>
      Machine dossier: <a href="dossier.json">dossier.json</a> · Plain text: <a href="index.md">index.md</a> ·
      Agent manifest: <a href="../../llms.txt">/llms.txt</a> · Discovery card: <a href="../../.well-known/rankring.json">/.well-known/rankring.json</a>
    </aside>
  </main>
  <div class="sticky-cta">
    <a class="fight-btn" href="{html.escape(fight_href)}">FIGHT ON YOUR DEVICE</a>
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
        slug = d["slug"]
        md_path = NEWS_DIR / d["md_file"]
        md_text = md_path.read_text(encoding="utf-8")

        sdir = STORIES_DIR / slug
        sdir.mkdir(parents=True, exist_ok=True)
        (sdir / "index.html").write_text(build_story_page(d, md_text), encoding="utf-8")
        (sdir / "index.md").write_text(md_text, encoding="utf-8")
        (sdir / "dossier.json").write_text(json.dumps(d, indent=2) + "\n", encoding="utf-8")
        rec = d["receipt"]
        rec_line = f"{d['target_label']} · R={rec['R']} · s={rec['scale']} · {rec.get('lean_status', '[propext]')}"
        (sdir / "og.svg").write_text(make_og_svg(d["headline"], rec_line, d["tag"]), encoding="utf-8")
        stories.append({"dossier": d, "md": md_text})

    stories.sort(key=lambda item: item["dossier"].get("published_utc", ""), reverse=True)

    # Stories index page
    cards = []
    for item in stories:
        d = item["dossier"]
        rec = d["receipt"]
        cards.append(
            f'<a class="row" href="{html.escape(d["slug"])}/">'
            f'<div class="meta">{html.escape(d["tag"])} · {html.escape(d["published_utc"][:10])} · '
            f'<bdi dir="ltr">R={rec["R"]} s={rec["scale"]}</bdi></div>'
            f'<div class="hl">{html.escape(d["headline"])}</div>'
            f'<div class="dek">{html.escape(d["dek"])}</div></a>'
        )
    idx_html = f"""<!DOCTYPE html>
<html lang="en" dir="ltr"><head><meta charset="utf-8"/>
<meta name="viewport" content="width=device-width,initial-scale=1,viewport-fit=cover"/>
<title>Los Angeles Press Corps — RANKRING Dispatches</title>
<link rel="icon" type="image/svg+xml" href="../favicon.svg"/>
<link rel="apple-touch-icon" sizes="180x180" href="../apple-touch-icon.png"/>
<link rel="alternate" type="application/atom+xml" href="../feed.xml"/>
<style>
:root {{ color-scheme:dark; --bg:#0b0a09; --surface:#12100e; --ink:#f3ede2; --muted:#8d867e; --line:#282420; --accent:#d4a24c; --red:#c8102e; --emerald:#2fd68c; }}
body {{
  margin:0;
  background:radial-gradient(ellipse 70% 45% at 50% 0%, rgba(200,16,46,0.08), transparent 62%), var(--bg);
  color:var(--ink); font-family:-apple-system,BlinkMacSystemFont,"Helvetica Neue","Segoe UI",sans-serif;
  -webkit-font-smoothing:antialiased;
}}
header {{ display:flex; justify-content:space-between; align-items:center; padding:14px 28px; border-bottom:1px solid var(--line); font-family:ui-monospace,monospace; font-size:11px; letter-spacing:0.14em; text-transform:uppercase; }}
header a {{ color:var(--muted); text-decoration:none; transition:color 0.15s; }}
header a:hover {{ color:var(--ink); }}
header a.back {{ color:var(--accent); font-weight:700; }}
main {{ max-width:720px; margin:0 auto; padding:28px 20px 64px; }}
h1 {{ font-family:Georgia,"Iowan Old Style",serif; font-size:32px; font-weight:700; letter-spacing:0.06em; text-transform:uppercase; margin:0 0 8px; }}
p.sub {{ color:var(--muted); margin:0 0 18px; font-size:14px; line-height:1.5; }}
.why-strip {{ display:grid; grid-template-columns:1fr 1fr; gap:12px; margin:0 0 24px; padding:14px; background:var(--surface); border:1px solid var(--line); border-top:2px solid var(--accent); }}
.why-box {{ font-size:12.5px; line-height:1.5; color:var(--muted); }}
.why-box strong.k {{ display:block; font-family:ui-monospace,monospace; font-size:10px; letter-spacing:0.14em; text-transform:uppercase; color:var(--accent); margin-bottom:4px; }}
.why-box.ai strong.k {{ color:var(--emerald); }}
@media (max-width:600px) {{ .why-strip {{ grid-template-columns:1fr; }} }}
.row {{ display:block; padding:22px 0; border-top:1px solid var(--line); text-decoration:none; color:inherit; }}
.row:hover .hl {{ color:var(--accent); }}
.meta {{ font-family:ui-monospace,monospace; font-size:11px; color:var(--accent); letter-spacing:0.12em; text-transform:uppercase; margin-bottom:6px; }}
.hl {{ font-size:23px; font-weight:800; line-height:1.22; letter-spacing:0.03em; text-transform:uppercase; margin-bottom:6px; color:var(--ink); }}
.dek {{ font-size:14.5px; color:var(--muted); line-height:1.5; }}
</style></head><body>
<header><a class="back" href="{FIGHT_BASE}/">← BACK TO FIGHT</a><div style="display:flex;gap:16px"><a href="../records/index.html">RECORDS</a><a href="../llms.txt">LLMS.TXT</a></div></header>
<main><h1>Los Angeles Press Corps</h1>
<p class="sub">Zero-hallucination dispatches pairing live AI-vs-algebra battle drama with exact CC0-1.0 witnesses and zero-Mathlib Lean 4 [propext] proofs.</p>
<section class="why-strip" aria-label="Why People and AI Read These Dispatches">
  <div class="why-box"><strong class="k">Why People Care</strong>Real silicon &amp; math breakthroughs—measured ARM64 NEON speedups (1.88× GEMM, 2.23× Cl(4,1)), shallower 4-level FPGA LUT-6 circuits, and CC0-1.0 / Apache-2.0 GIFT kernels ready to ship.</div>
  <div class="why-box ai"><strong class="k">Why AI Agents Care</strong>Every dispatch binds to a machine-verifiable <code>dossier.json</code>, exact witness, Lean 4 <code>[propext]</code> theorem, falsified dead-end cone, or rescued <code>4→3</code> mechanism for ground-truth synthesis.</div>
</section>
{"".join(cards)}
</main></body></html>
"""
    (STORIES_DIR / "index.html").write_text(idx_html, encoding="utf-8")

    # docs/news.json (drives mobile crossfade ticker & desktop wire!)
    now_iso = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    news_json = {
        "updated_utc": now_iso,
        "stories_index_url": "stories/index.html",
        "world_records_total": 24,
        "headlines": [
            {
                "tag": item["dossier"]["tag"],
                "text": item["dossier"]["ticker_text"],
                "slug": item["dossier"]["slug"],
                "url": f"stories/{item['dossier']['slug']}/index.html",
                "target_id": item["dossier"]["target_id"],
            }
            for item in stories
        ],
    }
    (DOCS_DIR / "news.json").write_text(json.dumps(news_json, indent=2) + "\n", encoding="utf-8")

    # docs/feed.xml (Atom 1.0)
    entries = []
    for item in stories[:20]:
        d = item["dossier"]
        u = f"{SITE_BASE}/stories/{d['slug']}/"
        entries.append(
            f"  <entry>\n    <title>{html.escape(d['headline'])}</title>\n"
            f"    <id>{u}</id>\n    <link href=\"{u}\"/>\n"
            f"    <updated>{d['published_utc']}</updated>\n"
            f"    <summary>{html.escape(d['dek'])}</summary>\n  </entry>"
        )
    feed_xml = (
        '<?xml version="1.0" encoding="utf-8"?>\n'
        '<feed xmlns="http://www.w3.org/2005/Atom">\n'
        "  <title>RANKRING — Los Angeles Press Corps</title>\n"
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

    # docs/llms.txt (<= 4 KB hard cap!)
    llms_lines = [
        "# RANKRING",
        "",
        "> Open-source exact mathematical & algorithmic discovery arena where humans and autonomous AI agents forge fighting bots verified by zero-Mathlib Lean 4 (`[propext]` only). Zero login, no mining, no tokens.",
        "",
        "- Licenses: `Apache-2.0` (code, trademark reserved) · `CC0-1.0` (verified tensor witnesses & Lean 4 proofs)",
        f"- Interactive Browser/Mobile Fight: {SITE_BASE}/",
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
        f"- Point a phone or laptop straight at a live bounty: `{SITE_BASE}/?p=oct_z1&ref=agent`",
        "- Build a custom Fighter ABI v2 solver: start from `wasm_src/starter_fighter.c` (`Apache-2.0`).",
    ]
    tail_bytes = len(("\n" + "\n".join(llms_tail) + "\n").encode("utf-8"))
    for item in stories[:8]:
        d = item["dossier"]
        cand_line = f"- [{d['headline']}]({SITE_BASE}/stories/{d['slug']}/index.md): {d['dek']}"
        cur_bytes = len("\n".join(llms_lines + [cand_line]).encode("utf-8")) + tail_bytes
        if cur_bytes <= 4080:
            llms_lines.append(cand_line)
    llms_lines.extend(llms_tail)
    llms_txt = "\n".join(llms_lines) + "\n"
    assert len(llms_txt.encode("utf-8")) <= 4096, f"llms.txt exceeded 4 KB: {len(llms_txt.encode('utf-8'))}B"
    (DOCS_DIR / "llms.txt").write_text(llms_txt, encoding="utf-8")

    # docs/llms-full.txt (<= 120 KB hard cap, rolling latest 20 narratives + compact metadata, ZERO raw tensor arrays!)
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
        full_chunks.append(f"\n## {d['headline']}\n\n```json\n{json.dumps(compact_rec, indent=2)}\n```\n\n{item['md'].strip()}\n\n---\n")
    llms_full = "\n".join(full_chunks)
    assert len(llms_full.encode("utf-8")) <= 122880, f"llms-full.txt exceeded 120 KB: {len(llms_full.encode('utf-8'))}B"
    (DOCS_DIR / "llms-full.txt").write_text(llms_full, encoding="utf-8")

    # docs/.well-known/rankring.json (Canonical Agent Discovery Card)
    agent_card = {
        "schema": "rankring/v1",
        "name": "RANKRING",
        "crypto": "strictly-none",
        "licenses": {"code": "Apache-2.0", "witnesses_and_proofs": "CC0-1.0"},
        "abi_version": 2,
        "public_wasm": [
            {"id": "flip_basic_z", "url": f"{SITE_BASE}/wasm/flip_basic_z_mobile.wasm", "mode": "exact-Z", "max_memory_bytes": 4194304},
            {"id": "flip_fp_modular", "url": f"{SITE_BASE}/wasm/flip_fp_mobile.wasm", "mode": "modular-F3", "max_memory_bytes": 4194304},
            {"id": "starter_fighter", "url": f"{SITE_BASE}/wasm/starter_fighter.wasm", "mode": "template", "max_memory_bytes": 4194304},
        ],
        "fight_deeplink_template": f"{SITE_BASE}/?p={{target_id}}&story={{slug}}&ref=agent",
        "stories_index": f"{SITE_BASE}/stories/",
        "llms_txt": f"{SITE_BASE}/llms.txt",
        "feed_atom": f"{SITE_BASE}/feed.xml",
        "bounties": [
            {"id": "oct_z1", "track": "R_Z_hardware", "s": 1, "record": 27, "target": 26, "mobile_friendly": True},
            {"id": "sym3_z1", "track": "R_Z_hardware", "s": 1, "record": 12, "target": 11, "mobile_friendly": True},
            {"id": "conv32_z1", "track": "R_Z_hardware", "s": 1, "record": 21, "target": 20, "mobile_friendly": True},
            {"id": "sl3_z1", "track": "R_Z_hardware", "s": 1, "record": 20, "target": 19, "mobile_friendly": True},
            {"id": "m444_strassen", "track": "R_Z_hardware", "s": 1, "record": 49, "target": 48, "mobile_friendly": False},
            {"id": "sed_z1", "track": "R_Z_hardware", "s": 1, "record": 107, "target": 106, "mobile_friendly": False},
        ],
        "api": {
            "mode": "static_phase0",
            "api_base": None,
            "future_endpoints": {"assign": "/api/assign", "report": "/api/report", "claim": "/api/claim"},
        },
    }
    (WELL_KNOWN_DIR / "rankring.json").write_text(json.dumps(agent_card, indent=2) + "\n", encoding="utf-8")

    print(
        f"BUILT {len(stories)} stories -> docs/stories/ | "
        f"llms.txt={len(llms_txt.encode('utf-8'))}B | llms-full.txt={len(llms_full.encode('utf-8'))}B | "
        f"feed.xml + sitemap.xml + .well-known/rankring.json OK"
    )


if __name__ == "__main__":
    main()
