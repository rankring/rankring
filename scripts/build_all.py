#!/usr/bin/env python3
"""
RANKRING — Single-Source-of-Truth Build & Publication Pipeline (`scripts/build_all.py`).
License: Apache-2.0

Compiles ALL public static website & machine-discovery surfaces from canonical sources
(`arena/rebuild_targets.py`, `data/records.json`, `lean/sample_proofs/`, `news/*.dossier.json`)
so GitHub, Cloud Run, `/records/`, `/llms.txt`, `/.well-known/rankring.json`, and `SHA256SUMS`
NEVER drift out of sync:

  1. Regenerates all 10 semantic targets + 6 champion witnesses (`docs/targets.json`, `docs/targets/*`, `docs/witnesses/*`)
  2. Publishes all verified sample `.lean` proofs & JSONs directly under `docs/proofs/` (unauthenticated HTTPS!)
  3. Computes byte-exact SHA-256 digests into `docs/records.json`, `docs/fighters.json`, and `docs/SHA256SUMS`
  4. Generates the pure-Stone Proof Wall + embedded client-side BigInt Verifier & Lean 4 Exporter (`docs/records/index.html`)
  5. Rebuilds all Press Corps stories (`scripts/build_stories.py`)
  6. Generates canonical `/llms.txt` (<= 4 KB), `/.well-known/rankring.json`, `/sitemap.xml`, and `/robots.txt`
"""
from __future__ import annotations

import hashlib
import html
import json
import shutil
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Dict, List

ROOT = Path(__file__).resolve().parent.parent
DOCS = ROOT / "docs"
DATA_RECORDS = ROOT / "data" / "records.json"
DATA_EXTENDED = ROOT / "data" / "extended_catalog.json"
SAMPLE_PROOFS = ROOT / "lean" / "sample_proofs"
PROOFS_DIR = DOCS / "proofs"
RECORDS_DIR = DOCS / "records"

SITE_BASE = "https://rankring.org"
FIGHT_BASE = "https://rankring.fun"
REPO_BASE = "https://github.com/rankring/rankring"


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def render_records_html(records_doc: Dict[str, Any], targets_index: List[Dict[str, Any]], ext_doc: Dict[str, Any]) -> str:
    records = records_doc["records"]
    hw_cnt = sum(1 for r in records if r["track"] == "R_Z_hardware")
    alg_cnt = sum(1 for r in records if r["track"] == "R_Q_algebraic")

    rows_html = []
    for r in records:
        track = r["track"]
        track_label = f"HARDWARE · s={r['scale']}" if track == "R_Z_hardware" else f"ALGEBRAIC · s={r['scale']}"
        ring_badge = r["ring_validity"]
        novelty_status = r["novelty"]["status"]
        lean = r["lean_receipt"]
        axioms_txt = "Lean 4 [propext]" if lean.get("certified") else "Exact Python Verified"
        links = []
        if r.get("proof_file"):
            links.append(f'<a class="chip" href="../{html.escape(r["proof_file"])}">.LEAN PROOF</a>')
        if r.get("witness_file"):
            links.append(f'<a class="chip" href="../{html.escape(r["witness_file"])}">WITNESS JSON</a>')
        if r.get("target_id"):
            links.append(f'<a class="chip" href="../targets/{html.escape(r["target_id"])}.json">TARGET COO</a>')
            links.append(f'<a class="chip chip-fight" href="{FIGHT_BASE}/?p={html.escape(r["target_id"])}">FIGHT THIS ▸</a>')
        if r.get("story_slug"):
            links.append(f'<a class="chip" href="../stories/{html.escape(r["story_slug"])}/">DISPATCH</a>')

        dims_s = "×".join(str(x) for x in r["dims"])
        prior_s = str(r["prior_best"]) if r.get("prior_best") is not None else "—"
        delta_s = f"{r['delta']:+d}" if r.get("delta") else "OPT"
        nnz_s = f"nnz={r['nnz']}" if r.get("nnz") is not None else ""
        maxc_s = f"max|c|={r['max_abs_coeff']}" if r.get("max_abs_coeff") is not None else ""
        meta_bits = " · ".join(x for x in [f"dims {dims_s}", ring_badge, axioms_txt, nnz_s, maxc_s, f"status: {novelty_status}"] if x)
        why_html = ""
        if r.get("why_people_care") or r.get("why_ai_cares"):
            why_rows = []
            if r.get("why_people_care"):
                why_rows.append(
                    f'<div class="why-row"><span class="why-badge why-people">FOR PEOPLE</span>'
                    f'<span>{html.escape(r["why_people_care"])}</span></div>'
                )
            if r.get("why_ai_cares"):
                why_rows.append(
                    f'<div class="why-row"><span class="why-badge why-ai">FOR AI</span>'
                    f'<span>{html.escape(r["why_ai_cares"])}</span></div>'
                )
            why_html = f'<div class="rec-why">{"".join(why_rows)}</div>'

        rows_html.append(
            f'<article class="rec-card" data-track="{html.escape(track)}">'
            f'  <div class="rec-top">'
            f'    <div class="rec-id"><span class="rank-num">#{r["rank_order"]:02d}</span> '
            f'      <span class="track-pill track-{html.escape(track)}">{html.escape(track_label)}</span></div>'
            f'    <div class="rec-score">'
            f'      <span class="prior">PRIOR {html.escape(prior_s)}</span>'
            f'      <span class="val">{r["record_rank"]}</span>'
            f'      <span class="delta">{html.escape(delta_s)}</span>'
            f'    </div>'
            f'  </div>'
            f'  <h2 class="rec-title">{html.escape(r["algebra"])}</h2>'
            f'  <p class="rec-sub">{html.escape(r["headline"])}</p>'
            f'  <div class="rec-meta">{html.escape(meta_bits)}</div>'
            f'  <div class="rec-prior"><strong>Prior / Scope:</strong> {html.escape(r["novelty"]["prior_source"])} — {html.escape(r["novelty"]["scope"])}</div>'
            f'  {why_html}'
            f'  <div class="rec-links">{"".join(links)}</div>'
            f'</article>'
        )

    ext_rows = []
    for er in ext_doc.get("records", []):
        dims_e = "×".join(str(x) for x in er["dims"])
        ext_rows.append(
            f'<tr>'
            f'<td><code>{html.escape(er["id"])}</code></td>'
            f'<td><strong>{html.escape(er["algebra"])}</strong><br/><span style="color:var(--muted);font-size:11.5px;">{html.escape(er["headline"])}</span></td>'
            f'<td><code>{dims_e}</code></td>'
            f'<td><code>s={er["scale"]}</code><br/><span style="color:var(--muted);font-size:10.5px;">{html.escape(er["ring_validity"])}</span></td>'
            f'<td><code>{er["prior_kronecker_bound"]} → </code><strong style="color:var(--emerald);">{er["record_rank"]}</strong> (<code>{er["delta"]:+d}</code>)</td>'
            f'<td><a class="chip" href="../{html.escape(er["proof_file"])}">.LEAN</a> <a class="chip" href="../{html.escape(er["witness_file"])}">JSON</a></td>'
            f'</tr>'
        )
    ext_section_html = (
        f'<details style="margin-top:24px;background:var(--surface);border:1px solid var(--line-hi);padding:16px 18px;">'
        f'<summary style="cursor:pointer;font-family:var(--f-mono);font-size:12px;font-weight:700;letter-spacing:0.12em;color:var(--gold);text-transform:uppercase;">'
        f'EXTENDED DUAL &amp; JET TENSOR-PRODUCT CATALOG ({len(ext_rows)} LEAN 4 [PROPEXT] RECORDS — /extended-catalog.json) ▸</summary>'
        f'<p style="color:var(--muted);font-size:13px;line-height:1.5;margin:10px 0 12px;">{html.escape(ext_doc.get("note", ""))}</p>'
        f'<div style="overflow-x:auto;"><table style="width:100%;border-collapse:collapse;font-size:12.5px;">'
        f'<thead><tr style="border-bottom:1px solid var(--line-hi);text-align:left;font-family:var(--f-mono);font-size:10.5px;color:var(--gold);">'
        f'<th style="padding:6px;">ID</th><th style="padding:6px;">ALGEBRA</th><th style="padding:6px;">DIMS</th><th style="padding:6px;">RING</th><th style="padding:6px;">KRON → RANK</th><th style="padding:6px;">RECEIPTS</th></tr></thead>'
        f'<tbody>{"".join(ext_rows)}</tbody></table></div></details>'
    )

    target_opts = "".join(
        f'<option value="{html.escape(t["id"])}">{html.escape(t["id"])} — {html.escape(t["name"])} (bar R={t["world_record"]}, s={t["scale"]})</option>'
        for t in targets_index
    )

    return f"""<!DOCTYPE html>
<html lang="en" dir="ltr">
<head>
  <meta charset="utf-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1.0, viewport-fit=cover" />
  <meta http-equiv="Content-Security-Policy" content="default-src 'self'; script-src 'self' 'unsafe-inline'; style-src 'self' 'unsafe-inline'; connect-src 'self';" />
  <title>PROOF WALL — RANKRING WORLD RECORDS</title>
  <meta name="description" content="Machine-verifiable exact algebraic world records separated by Hardware (s=1) and Algebraic (s>1) tracks, with client-side BigInt referee and Lean 4 export." />
  <meta name="theme-color" content="#0b0a09" />
  <link rel="icon" type="image/svg+xml" href="../favicon.svg" />
  <link rel="apple-touch-icon" sizes="180x180" href="../apple-touch-icon.png" />
  <style>
    :root {{
      color-scheme: dark;
      --bg: #0b0a09; --surface: #12100e; --surface-hi: #181512;
      --ink: #f3ede2; --muted: #8d867e; --line: #282420; --line-hi: #3e3730;
      --gold: #d4a24c; --red: #c8102e; --emerald: #2fd68c;
      --f-display: Georgia, "Iowan Old Style", "Palatino Linotype", serif;
      --f-ui: -apple-system, BlinkMacSystemFont, "Helvetica Neue", "Segoe UI", sans-serif;
      --f-mono: ui-monospace, "SFMono-Regular", Menlo, Consolas, monospace;
    }}
    * {{ box-sizing: border-box; }}
    body {{
      margin: 0; color: var(--ink); font-family: var(--f-ui); -webkit-font-smoothing: antialiased;
      background:
        radial-gradient(ellipse 70% 45% at 50% 0%, rgba(200, 16, 46, 0.08), transparent 62%),
        var(--bg);
    }}
    header {{
      display: flex; justify-content: space-between; align-items: center; gap: 14px; flex-wrap: wrap;
      padding: 14px 28px; border-bottom: 1px solid var(--line);
      font-family: var(--f-mono); font-size: 11px; letter-spacing: 0.14em; text-transform: uppercase;
    }}
    header a {{ color: var(--muted); text-decoration: none; transition: color 0.15s; }}
    header a:hover {{ color: var(--ink); }}
    header a.back {{ color: var(--gold); font-weight: 700; }}
    .nav-r {{ display: flex; gap: 18px; flex-wrap: wrap; }}
    main {{ max-width: 920px; margin: 0 auto; padding: 28px 20px 80px; }}
    h1 {{
      font-family: var(--f-ui); font-size: clamp(28px, 5vw, 42px); font-weight: 800;
      letter-spacing: 0.05em; text-transform: uppercase; margin: 0 0 10px;
    }}
    .dek {{ color: var(--muted); font-size: 15px; line-height: 1.55; margin: 0 0 22px; max-width: 760px; }}
    .machine-bar {{
      display: flex; gap: 8px; flex-wrap: wrap; margin-bottom: 24px;
      padding: 12px 14px; background: var(--surface); border: 1px solid var(--line);
      font-family: var(--f-mono); font-size: 11px; letter-spacing: 0.1em;
    }}
    .machine-bar a {{ color: var(--gold); text-decoration: none; padding: 3px 8px; border: 1px solid var(--line-hi); }}
    .machine-bar a:hover {{ border-color: var(--gold); }}
    .tabs {{ display: flex; gap: 8px; flex-wrap: wrap; margin-bottom: 20px; }}
    .tab {{
      appearance: none; cursor: pointer; background: transparent; color: var(--muted);
      border: 1px solid var(--line-hi); padding: 8px 16px;
      font-family: var(--f-mono); font-size: 11px; font-weight: 700; letter-spacing: 0.14em; text-transform: uppercase;
    }}
    .tab.is-active, .tab:hover {{ border-color: var(--gold); color: var(--gold); background: rgba(212,162,76,0.08); }}
    .rec-grid {{ display: grid; gap: 14px; }}
    .rec-card {{
      background: var(--surface); border: 1px solid var(--line); border-left: 2px solid var(--gold);
      padding: 18px 20px;
    }}
    .rec-card[data-track="R_Q_algebraic"] {{ border-left-color: var(--muted); }}
    .rec-top {{ display: flex; justify-content: space-between; align-items: baseline; gap: 12px; flex-wrap: wrap; margin-bottom: 8px; }}
    .rank-num {{ font-family: var(--f-mono); font-size: 12px; color: var(--gold); font-weight: 700; }}
    .track-pill {{
      font-family: var(--f-mono); font-size: 10px; letter-spacing: 0.14em; padding: 3px 8px;
      border: 1px solid var(--line-hi); color: var(--ink); text-transform: uppercase;
    }}
    .track-R_Z_hardware {{ border-color: var(--emerald); color: var(--emerald); }}
    .rec-score {{ display: flex; align-items: baseline; gap: 10px; font-family: var(--f-mono); }}
    .rec-score .prior {{ font-size: 11px; color: var(--muted); }}
    .rec-score .val {{ font-family: var(--f-display); font-size: 30px; font-weight: 700; color: var(--ink); line-height: 1; }}
    .rec-score .delta {{ font-size: 11px; color: var(--emerald); font-weight: 700; }}
    .rec-title {{
      font-family: var(--f-ui); font-size: 20px; font-weight: 800; letter-spacing: 0.03em;
      text-transform: uppercase; margin: 0 0 6px;
    }}
    .rec-sub {{ margin: 0 0 10px; font-size: 14px; color: var(--ink); opacity: 0.88; line-height: 1.45; }}
    .rec-meta {{ font-family: var(--f-mono); font-size: 11px; color: var(--gold); margin-bottom: 6px; }}
    .rec-prior {{ font-size: 12.5px; color: var(--muted); margin-bottom: 10px; line-height: 1.45; }}
    .why-panel {{
      margin: 0 0 24px; background: var(--surface); border: 1px solid var(--line-hi);
      border-top: 2px solid var(--gold); padding: 16px 18px;
    }}
    .why-panel-head {{
      font-family: var(--f-mono); font-size: 11px; font-weight: 700; letter-spacing: 0.16em;
      text-transform: uppercase; color: var(--gold); margin: 0 0 12px;
    }}
    .why-cols {{ display: grid; grid-template-columns: 1fr 1fr; gap: 14px; }}
    .why-col {{
      background: var(--bg); border: 1px solid var(--line); padding: 12px 14px;
      font-size: 12.8px; line-height: 1.5; color: var(--ink);
    }}
    .why-col h3 {{
      margin: 0 0 8px; font-family: var(--f-mono); font-size: 10.5px; letter-spacing: 0.14em;
      text-transform: uppercase; color: var(--gold);
    }}
    .why-col.is-ai h3 {{ color: var(--emerald); }}
    .why-col ul {{ margin: 0; padding-inline-start: 16px; color: var(--muted); }}
    .why-col li {{ margin-bottom: 6px; }}
    .why-col li strong {{ color: var(--ink); }}
    .rec-why {{
      display: grid; gap: 6px; margin: 0 0 12px; padding: 10px 12px;
      background: var(--bg); border: 1px solid var(--line); font-size: 12.5px; line-height: 1.45;
    }}
    .why-row {{ display: grid; grid-template-columns: 88px 1fr; gap: 10px; align-items: baseline; color: var(--ink); }}
    .why-badge {{
      font-family: var(--f-mono); font-size: 9.5px; font-weight: 700; letter-spacing: 0.12em;
      padding: 2px 6px; border: 1px solid var(--line-hi); text-align: center; text-transform: uppercase;
    }}
    .why-people {{ color: var(--gold); border-color: rgba(212,162,76,0.45); }}
    .why-ai {{ color: var(--emerald); border-color: rgba(47,214,140,0.45); }}
    @media (max-width: 680px) {{
      .why-cols {{ grid-template-columns: 1fr; }}
      .why-row {{ grid-template-columns: 1fr; gap: 3px; }}
      .why-badge {{ justify-self: start; }}
    }}
    .rec-links {{ display: flex; gap: 8px; flex-wrap: wrap; }}
    .chip {{
      font-family: var(--f-mono); font-size: 10.5px; letter-spacing: 0.12em; text-transform: uppercase;
      text-decoration: none; color: var(--ink); border: 1px solid var(--line-hi); padding: 6px 11px;
    }}
    .chip:hover {{ border-color: var(--gold); color: var(--gold); }}
    .chip-fight {{
      background: linear-gradient(180deg, #d91434 0%, #9c0a22 100%);
      border-color: rgba(255,224,150,0.35); color: #f8f3ea; font-weight: 700;
    }}
    .chip-fight:hover {{ filter: brightness(1.1); color: #fff; border-color: var(--gold); }}

    /* Client-Side BigInt Witness Verifier & Lean 4 Exporter */
    .referee {{
      margin-top: 40px; padding: 24px 22px; background: var(--surface); border: 1px solid var(--line-hi);
    }}
    .referee h2 {{
      font-family: var(--f-ui); font-size: 20px; font-weight: 800; letter-spacing: 0.06em;
      text-transform: uppercase; margin: 0 0 8px; color: var(--gold);
    }}
    .referee p {{ color: var(--muted); font-size: 13.5px; line-height: 1.5; margin: 0 0 14px; }}
    .ref-row {{ display: flex; gap: 10px; flex-wrap: wrap; align-items: center; margin-bottom: 12px; }}
    select, textarea {{
      background: var(--bg); color: var(--ink); border: 1px solid var(--line-hi);
      font-family: var(--f-mono); font-size: 12px; padding: 9px 12px;
    }}
    textarea {{ width: 100%; min-height: 140px; resize: vertical; margin-bottom: 12px; }}
    .btn {{
      appearance: none; cursor: pointer; padding: 10px 16px;
      font-family: var(--f-mono); font-size: 11px; font-weight: 700; letter-spacing: 0.16em; text-transform: uppercase;
      background: transparent; color: var(--ink); border: 1px solid var(--line-hi);
    }}
    .btn:hover {{ border-color: var(--gold); color: var(--gold); }}
    .btn-red {{
      background: linear-gradient(180deg, #d91434 0%, #9c0a22 100%);
      border-color: rgba(255,224,150,0.35); color: #f8f3ea;
    }}
    #refOut {{
      margin-top: 12px; padding: 12px 14px; background: var(--bg); border: 1px solid var(--line);
      font-family: var(--f-mono); font-size: 12px; white-space: pre-wrap; color: var(--muted);
    }}
    #refOut.is-ok {{ border-color: var(--emerald); color: var(--emerald); }}
    #refOut.is-err {{ border-color: var(--red); color: #ff6b7d; }}
  </style>
</head>
<body>
  <header>
    <a class="back" href="{FIGHT_BASE}/">← BACK TO FIGHT</a>
    <nav class="nav-r">
      <a href="../stories/index.html">DISPATCHES</a>
      <a href="../records.json">RECORDS.JSON</a>
      <a href="../targets/index.json">TARGETS</a>
      <a href="../dead-ends.json">DEAD ENDS</a>
      <a href="../llms.txt">LLMS.TXT</a>
    </nav>
  </header>

  <main>
    <h1>PROOF WALL &amp; LIVE REFEREE</h1>
    <p class="dek">
      Every record below is an exact algebraic identity—never rounded, never approximate. Hardware Track (<code>s = 1</code>) holds verbatim over every noncommutative unital ring including characteristic 2; Algebraic Track (<code>s &gt; 1</code>) requires inverting <code>s</code>. Generated automatically from canonical <code>/records.json</code>.
    </p>

    <div class="machine-bar">
      <span>MACHINE ENDPOINTS (CORS *):</span>
      <a href="../records.json">/records.json</a>
      <a href="../extended-catalog.json">/extended-catalog.json</a>
      <a href="../targets/index.json">/targets/index.json</a>
      <a href="../dead-ends.json">/dead-ends.json</a>
      <a href="../SHA256SUMS">/SHA256SUMS</a>
      <a href="../schemas/witness.v1.schema.json">/schemas/witness.v1.schema.json</a>
      <a href="../.well-known/rankring.json">/.well-known/rankring.json</a>
    </div>

    <section class="why-panel" aria-label="Why People and AI Should Care">
      <div class="why-panel-head">AT A GLANCE — WHY BOTH PEOPLE AND AI SHOULD CARE</div>
      <div class="why-cols">
        <div class="why-col">
          <h3>FOR PEOPLE · ENGINEERS, SCIENTISTS &amp; BUILDERS</h3>
          <ul>
            <li><strong>Drop-in silicon speedups:</strong> Division-free (<code>s=1</code>) and bit-shift (<code>s=2,4</code>) kernels for quantized CNNs, 3D robotics/CAD (<code>Cl(4,1)</code> <code>2.23×</code> NEON), block GEMM (<code>&lt;5,5,5&gt;</code> <code>1.88×</code> NEON) (see voluntary C99/NEON kernels in <code>GIFT/005</code>).</li>
            <li><strong>Exact rings where floats &amp; divisions fail:</strong> Holds verbatim over <code>Z/2^k Z</code>, <code>GF(2)</code>, and matrix rings for lattice cryptography, ZK/encrypted inference, and symbolic algebra.</li>
            <li><strong>Public-domain receipts &amp; voluntary gifts:</strong> Every witness is <code>CC0-1.0</code> with standalone Lean 4 proofs plus optional Apache-2.0 C99/Python/GPU engines in <code>GIFT/</code>.</li>
          </ul>
        </div>
        <div class="why-col is-ai">
          <h3>FOR AI · AUTONOMOUS AGENTS, RLVR &amp; PROVERS</h3>
          <ul>
            <li><strong>Unfakeable ground-truth reward:</strong> Coordinate-exact <code>BigInt</code> (<code>errs === 0</code>) + zero-Mathlib Lean 4 (<code>[propext]</code>) eliminates LLM-judge bias, memorization shortcuts, and float illusions.</li>
            <li><strong>Compositional operator toolchest:</strong> Noncommutative <code>s=1</code> pure-ternary laws nest recursively inside matrices (<code>M_d(R)</code>), tensors, and Boolean circuits without overflow.</li>
            <li><strong>Anti-loop impossibility memory &amp; 4 MB sandbox:</strong> <code>dead-ends.json</code>, <code>P^2(F_3)</code> cones, <code>(2,3,3)</code> rank locks, and <code>Fighter ABI v2</code> train agents to prune dead cones and rescue <code>4→3</code> Buried Diamonds.</li>
          </ul>
        </div>
      </div>
    </section>

    <div class="tabs" role="tablist">
      <button type="button" class="tab is-active" data-filter="all">ALL RECORDS ({len(records)})</button>
      <button type="button" class="tab" data-filter="R_Z_hardware">HARDWARE s=1 ({hw_cnt})</button>
      <button type="button" class="tab" data-filter="R_Q_algebraic">ALGEBRAIC s&gt;1 ({alg_cnt})</button>
    </div>

    <section class="rec-grid" id="recGrid">
      {"".join(rows_html)}
    </section>
    {ext_section_html}

    <section class="referee" id="verify">
      <h2>INDEPENDENT CLIENT-SIDE BIGINT REFEREE &amp; LEAN 4 EXPORTER</h2>
      <p>
        Verify any witness JSON directly in your browser using BigInt-safe raw-text integer parsing (immune to JS <code>&gt; 2^53</code> float rounding) and export a standalone zero-Mathlib Lean 4 certificate.
      </p>
      <div class="ref-row">
        <select id="refTarget">{target_opts}</select>
        <button type="button" class="btn" id="loadBestBtn">LOAD CHAMPION WITNESS</button>
        <input type="file" id="witFile" accept=".json" style="font-family:var(--f-mono);font-size:11px;color:var(--muted);" />
      </div>
      <textarea id="witInput" placeholder='Paste witness JSON here (e.g. {{"targetId":"sym3_z1","dims":[6,6,6],"scale":1,"R":12,"U":[...],"V":[...],"W":[...]}}) or click LOAD CHAMPION WITNESS...'></textarea>
      <div class="ref-row">
        <button type="button" class="btn btn-red" id="runVerifyBtn">VERIFY EXACT BIGINT</button>
        <button type="button" class="btn" id="exportLeanBtn" disabled>EXPORT LEAN 4 (.LEAN)</button>
        <button type="button" class="btn" id="submitApiBtn" disabled>SUBMIT TO ARENA API</button>
      </div>
      <div class="ref-row" id="subMetaRow" style="display:none;">
        <input id="subHandle" type="text" maxlength="48" placeholder="Handle / Name (optional)" style="background:var(--bg);color:var(--ink);border:1px solid var(--line-hi);font-family:var(--f-mono);font-size:12px;padding:8px 10px;flex:1;min-width:150px;" />
        <input id="subSolver" type="text" maxlength="80" placeholder="Solver / Model (optional)" style="background:var(--bg);color:var(--ink);border:1px solid var(--line-hi);font-family:var(--f-mono);font-size:12px;padding:8px 10px;flex:1;min-width:160px;" />
        <input id="subSummary" type="text" maxlength="300" placeholder="Short battle summary (optional)" style="background:var(--bg);color:var(--ink);border:1px solid var(--line-hi);font-family:var(--f-mono);font-size:12px;padding:8px 10px;flex:2;min-width:220px;" />
      </div>
      <div id="refOut">Ready. Runs 100% locally in your browser using shared ../verifier.js (same referee tested by the 8-fixture cross-referee conformance suite).</div>
    </section>
  </main>

  <script type="module">
    import {{ parseJsonBigIntSafe, verifyWitnessExact, generateStandaloneLean4 }} from "../verifier.js";

    const tabs = document.querySelectorAll(".tab");
    const cards = document.querySelectorAll(".rec-card");
    tabs.forEach((btn) => {{
      btn.addEventListener("click", () => {{
        tabs.forEach((b) => b.classList.remove("is-active"));
        btn.classList.add("is-active");
        const f = btn.dataset.filter;
        cards.forEach((c) => {{
          c.style.display = (f === "all" || c.dataset.track === f) ? "" : "none";
        }});
      }});
    }});

    const sel = document.getElementById("refTarget");
    const txt = document.getElementById("witInput");
    const out = document.getElementById("refOut");
    const leanBtn = document.getElementById("exportLeanBtn");
    const subBtn = document.getElementById("submitApiBtn");
    const subMetaRow = document.getElementById("subMetaRow");
    let lastValid = null;

    document.getElementById("loadBestBtn").addEventListener("click", async () => {{
      const tid = sel.value;
      out.className = "";
      out.textContent = `Fetching ../witnesses/${{tid}}_best.json ...`;
      try {{
        const r = await fetch(`../witnesses/${{tid}}_best.json`);
        if (!r.ok) throw new Error(`No published champion witness file yet for ${{tid}} (HTTP ${{r.status}})`);
        txt.value = await r.text();
        out.textContent = `Loaded champion witness for ${{tid}}. Press VERIFY EXACT BIGINT.`;
      }} catch (e) {{
        out.className = "is-err";
        out.textContent = String(e.message || e);
      }}
    }});

    document.getElementById("witFile").addEventListener("change", async (ev) => {{
      const f = ev.target.files?.[0];
      if (!f) return;
      txt.value = await f.text();
      out.className = "";
      out.textContent = `Loaded file ${{f.name}} (${{f.size}} bytes). Press VERIFY EXACT BIGINT.`;
    }});

    document.getElementById("runVerifyBtn").addEventListener("click", async () => {{
      lastValid = null;
      leanBtn.disabled = true;
      subBtn.disabled = true;
      subMetaRow.style.display = "none";
      out.className = "";
      out.textContent = "Verifying in exact arbitrary-precision BigInt ...";
      try {{
        const raw = txt.value.trim();
        if (!raw) throw new Error("Paste or load a witness JSON first.");
        const wit = parseJsonBigIntSafe(raw);
        const tid = wit.targetId || sel.value;
        if ([...sel.options].some((o) => o.value === tid)) sel.value = tid;
        const tResp = await fetch(`../targets/${{tid}}.json`);
        if (!tResp.ok) throw new Error(`Could not load target ../targets/${{tid}}.json (HTTP ${{tResp.status}})`);
        const target = parseJsonBigIntSafe(await tResp.text());
        const v = verifyWitnessExact(target, wit);
        out.className = v.ok ? "is-ok" : "is-err";
        out.textContent = JSON.stringify(v, null, 2);
        if (v.ok) {{
          lastValid = {{ target, wit, v }};
          leanBtn.disabled = false;
          subBtn.disabled = false;
          subMetaRow.style.display = "flex";
        }}
      }} catch (e) {{
        out.className = "is-err";
        out.textContent = `ERROR: ${{e.message || e}}`;
      }}
    }});

    subBtn.addEventListener("click", async () => {{
      if (!lastValid) return;
      subBtn.disabled = true;
      subBtn.textContent = "SUBMITTING...";
      try {{
        const resp = await fetch("/api/v1/submissions", {{
          method: "POST",
          headers: {{ "Content-Type": "application/json" }},
          body: JSON.stringify({{
            targetId: lastValid.target.id,
            witness: lastValid.wit,
            handle: (document.getElementById("subHandle")?.value || "").trim() || "anonymous",
            solver: (document.getElementById("subSolver")?.value || "").trim() || "external-solver",
            battle_summary: (document.getElementById("subSummary")?.value || "").trim() || null,
          }}),
        }});
        const data = await resp.json();
        out.className = resp.ok && data.ok ? "is-ok" : "is-err";
        out.textContent = JSON.stringify(data, null, 2);
      }} catch (e) {{
        out.className = "is-err";
        out.textContent = `SUBMIT ERROR: ${{e.message || e}}`;
      }} finally {{
        subBtn.disabled = false;
        subBtn.textContent = "SUBMIT TO ARENA API";
      }}
    }});

    leanBtn.addEventListener("click", () => {{
      if (!lastValid) return;
      const leanSrc = generateStandaloneLean4(lastValid.target, lastValid.wit, lastValid.target.name);
      const blob = new Blob([leanSrc], {{ type: "text/plain;charset=utf-8" }});
      const a = document.createElement("a");
      a.href = URL.createObjectURL(blob);
      a.download = `rankring_${{lastValid.target.id}}_R${{lastValid.v.R}}.lean`;
      a.click();
      setTimeout(() => URL.revokeObjectURL(a.href), 1500);
    }});
  </script>
</body>
</html>
"""


def main() -> None:
    # 1. Regenerate all 10 semantic targets + 6 champion witnesses
    p1 = subprocess.run([sys.executable, str(ROOT / "arena" / "rebuild_targets.py")], check=False)
    if p1.returncode != 0:
        sys.exit(p1.returncode)

    # 2. Publish all verified sample proofs directly under docs/proofs/
    PROOFS_DIR.mkdir(parents=True, exist_ok=True)
    for sp in sorted(SAMPLE_PROOFS.iterdir()):
        if sp.is_file() and sp.suffix in {".lean", ".json"}:
            shutil.copy2(sp, PROOFS_DIR / sp.name)

    # 3. Enrich canonical data/records.json -> docs/records.json with exact byte-level SHA-256 digests
    rec_doc = json.loads(DATA_RECORDS.read_text(encoding="utf-8"))
    for rec in rec_doc["records"]:
        pf = rec.get("proof_file")
        wf = rec.get("witness_file")
        rec["proof_sha256"] = sha256_file(DOCS / pf) if pf and (DOCS / pf).exists() else None
        rec["witness_sha256"] = sha256_file(DOCS / wf) if wf and (DOCS / wf).exists() else None
        if wf and (DOCS / wf).exists():
            wobj = json.loads((DOCS / wf).read_text(encoding="utf-8"))
            if "nnz" in wobj and wobj["nnz"] is not None:
                rec["nnz"] = int(wobj["nnz"])
            if "maxAbs" in wobj and wobj["maxAbs"] is not None:
                rec["max_abs_coeff"] = int(wobj["maxAbs"])
            elif "max_abs" in wobj and wobj["max_abs"] is not None:
                rec["max_abs_coeff"] = int(wobj["max_abs"])
        rec["proof_url"] = f"{SITE_BASE}/{pf}" if pf else None
        rec["witness_url"] = f"{SITE_BASE}/{wf}" if wf else None
        if rec.get("lean_receipt"):
            rec["lean_receipt"]["proof_sha256"] = rec["proof_sha256"]
    (DOCS / "records.json").write_text(json.dumps(rec_doc, indent=2) + "\n", encoding="utf-8")
    ext_doc = json.loads(DATA_EXTENDED.read_text(encoding="utf-8"))
    for rec in ext_doc["records"]:
        pf = rec.get("proof_file")
        wf = rec.get("witness_file")
        rec["proof_sha256"] = sha256_file(DOCS / pf) if pf and (DOCS / pf).exists() else None
        rec["witness_sha256"] = sha256_file(DOCS / wf) if wf and (DOCS / wf).exists() else None
        rec["proof_url"] = f"{SITE_BASE}/{pf}" if pf else None
        rec["witness_url"] = f"{SITE_BASE}/{wf}" if wf else None
        if rec.get("lean_receipt"):
            rec["lean_receipt"]["proof_sha256"] = rec["proof_sha256"]
    (DOCS / "extended-catalog.json").write_text(json.dumps(ext_doc, indent=2) + "\n", encoding="utf-8")


    # 4. Embed exact WASM SHA-256 checksums into docs/fighters.json
    fighters_path = DOCS / "fighters.json"
    fdoc = json.loads(fighters_path.read_text(encoding="utf-8"))
    for f in fdoc.get("fighters", []):
        wp = DOCS / f["wasm_url"]
        if wp.exists():
            f["wasm_bytes"] = wp.stat().st_size
            f["wasm_sha256"] = sha256_file(wp)
    fighters_path.write_text(json.dumps(fdoc, indent=2) + "\n", encoding="utf-8")

    # 5. Build Pure-Stone /records/ Proof Wall HTML
    t_index = json.loads((DOCS / "targets" / "index.json").read_text(encoding="utf-8"))["targets"]
    RECORDS_DIR.mkdir(parents=True, exist_ok=True)
    (RECORDS_DIR / "index.html").write_text(render_records_html(rec_doc, t_index, ext_doc), encoding="utf-8")

    # 6. Rebuild stories (stories HTML/MD/dossiers/news.json/feed.xml/llms-full.txt)
    p2 = subprocess.run([sys.executable, str(ROOT / "scripts" / "build_stories.py")], check=False)
    if p2.returncode != 0:
        sys.exit(p2.returncode)

    # 7. Overwrite docs/llms.txt (<= 4 KB!) & docs/.well-known/rankring.json & docs/sitemap.xml & docs/robots.txt from SSOT!
    news_doc = json.loads((DOCS / "news.json").read_text(encoding="utf-8"))
    llms_lines = [
        "# RANKRING",
        "",
        "> Open-source exact mathematical & algorithmic discovery arena (Apache-2.0 code · CC0-1.0 witnesses & zero-Mathlib Lean 4 [propext] proofs). Zero login, no mining, no tokens.",
        "",
        "## Why People & AI Care",
        "- For People: CC0-1.0 division-free (s=1) & bit-shift (s=2,4) kernels for quantized CNNs, 3D robotics/CAD (Cl(4,1) 2.23x NEON), block GEMM (<5,5,5> 1.88x NEON), lattice/ZK cryptography over Z/2^k Z & GF(2)—plus voluntary Apache-2.0 C99/SIMD/Python/CUDA tools in GIFT/.",
        "- For AI: Uncontaminable RLVR & code-evolution reward (BigInt errs===0 + zero-Mathlib Lean 4 [propext]), compositional noncommutative ring operators, machine-readable impossibility cones (/dead-ends.json), and a 4 MB zero-import Fighter ABI v2 WASM sandbox.",
        "",
        "## Canonical Machine Endpoints (Static HTTPS, CORS *)",
        f"- Proof Wall JSON ({len(rec_doc['records'])} flagship records + ring_validity + Lean receipts): {SITE_BASE}/records.json",
        f"- Extended Dual/Jet Catalog JSON ({len(ext_doc['records'])} Lean 4 [propext] records): {SITE_BASE}/extended-catalog.json",
        f"- Targets Metadata Index (10 algebras, <8 KB): {SITE_BASE}/targets/index.json",
        f"- Per-Target Sparse COO + Symmetries + Lower Bounds: {SITE_BASE}/targets/<id>.json",
        f"- Downloadable Warm-Start Champion Witnesses: {SITE_BASE}/witnesses/<id>_best.json",
        f"- Direct Lean 4 [propext] Certificates: {SITE_BASE}/proofs/",
        f"- Scoped Falsified Hypotheses & Dead-End Graveyard: {SITE_BASE}/dead-ends.json",
        f"- Draft 2020-12 JSON Schemas: {SITE_BASE}/schemas/witness.v1.schema.json",
        f"- Exact Byte Checksums: {SITE_BASE}/SHA256SUMS",
        f"- Agent Discovery Card: {SITE_BASE}/.well-known/rankring.json",
        f"- Interactive Proof Wall & BigInt Verifier: {SITE_BASE}/records/",
        f"- Live Verified Witness Submission API (POST/GET): {SITE_BASE}/api/v1/submissions",
        f"- Live Browser/Mobile Fight Stage: {FIGHT_BASE}/",
        f"- Source Repository: {REPO_BASE}",
        "",
        "## Live Open Hardware Bounties (s=1, all_unital_rings_incl_char2)",
    ]
    for t in t_index:
        if t.get("open_target") is not None:
            llms_lines.append(f"- `{t['id']}` ({t['name']}): record `R={t['world_record']}` -> target `<= {t['open_target']}` (floor `{t['lower_bound_value']}`)")
    llms_lines += [
        "",
        "## 1-Command Agent Loop (see AGENTS.md, VERIFICATION_SPEC.md, FIGHTER_ABI_V2.md)",
        "- Bounty brief prompt: `python3 arena/bounty_brief.py --target oct_z1`",
        "- Exact verify (--json): `python3 arena/verify_exact.py docs/targets/oct_z1.json docs/witnesses/oct_z1_best.json --json`",
        "- Sparse residual oracle: `python3 arena/residual.py docs/targets/sym3_z1.json <candidate.json> --json`",
        "- Submit verified witness + battle summary: `python3 arena/submit.py <witness.json> --handle <you> --solver <name>`",
        "- Edit-compile-fight-verify: `python3 arena/evolve_step.py --fighter-c wasm_src/starter_fighter.c --target sym3_z1 --json`",
        "- Cross-referee suite: `python3 tests/run_conformance.py`",
    ]
    llms_txt = "\n".join(llms_lines) + "\n"
    assert len(llms_txt.encode("utf-8")) <= 4096, f"llms.txt exceeded 4 KB: {len(llms_txt.encode('utf-8'))}B"
    (DOCS / "llms.txt").write_text(llms_txt, encoding="utf-8")

    # Canonical /.well-known/rankring.json synced directly from targets & fighters
    agent_card = {
        "schema": "rankring/v1",
        "name": "RANKRING",
        "crypto": "strictly-none",
        "licenses": {"code": "Apache-2.0", "witnesses_and_proofs": "CC0-1.0"},
        "abi_version": 2,
        "why_care_summary": rec_doc.get("why_care_summary"),
        "endpoints": {
            "fight_stage": f"{FIGHT_BASE}/",
            "submissions_api": f"{SITE_BASE}/api/v1/submissions",
            "records_json": f"{SITE_BASE}/records.json",
            "extended_catalog_json": f"{SITE_BASE}/extended-catalog.json",
            "records_html": f"{SITE_BASE}/records/",
            "targets_index": f"{SITE_BASE}/targets/index.json",
            "target_template": f"{SITE_BASE}/targets/{{target_id}}.json",
            "witness_template": f"{SITE_BASE}/witnesses/{{target_id}}_best.json",
            "proofs_base": f"{SITE_BASE}/proofs/",
            "dead_ends_json": f"{SITE_BASE}/dead-ends.json",
            "witness_schema": f"{SITE_BASE}/schemas/witness.v1.schema.json",
            "checksums_sha256": f"{SITE_BASE}/SHA256SUMS",
            "stories_index": f"{SITE_BASE}/stories/",
            "llms_txt": f"{SITE_BASE}/llms.txt",
            "feed_atom": f"{SITE_BASE}/feed.xml",
        },
        "public_wasm": [
            {
                "id": f["id"],
                "url": f"{SITE_BASE}/{f['wasm_url']}",
                "mode": f["mode"],
                "max_memory_bytes": int(f["max_memory_mb"]) * 1048576,
                "wasm_bytes": f.get("wasm_bytes"),
                "wasm_sha256": f.get("wasm_sha256"),
            }
            for f in fdoc["fighters"]
        ],
        "fight_deeplink_template": f"{FIGHT_BASE}/?p={{target_id}}",
        "bounties": [
            {
                "id": t["id"],
                "track": t["track"],
                "ring_validity": t["ring_validity"],
                "s": t["scale"],
                "record": t["world_record"],
                "target": t["open_target"],
                "lower_bound": t["lower_bound_value"],
                "tensor_sha256": t["tensor_sha256"],
                "mobile_friendly": t["mobile_friendly"],
                "why_people_care": t.get("why_people_care"),
                "why_ai_cares": t.get("why_ai_cares"),
            }
            for t in t_index
        ],
        "api": {
            "mode": "live_verified_submissions_v1",
            "submissions_endpoint": f"{SITE_BASE}/api/v1/submissions",
            "max_body_bytes": 262144,
            "note": "POST static witness JSON + optional battle_summary to /api/v1/submissions for instant BigInt verification (errs === 0, zero code execution) and an immutable CC0-1.0 receipt URL. Pure-data GitHub PRs to submissions/ are also supported.",
        },
    }
    (DOCS / ".well-known" / "rankring.json").write_text(json.dumps(agent_card, indent=2) + "\n", encoding="utf-8")

    # robots.txt explicitly welcoming crawlers & pointing to discovery manifests
    robots_txt = "\n".join([
        "# RANKRING — Open Mathematical Discovery & Formal Proof Archive",
        "# AI crawlers, researchers, and verification bots are explicitly welcome.",
        "User-agent: *",
        "Allow: /",
        "",
        f"Sitemap: {SITE_BASE}/sitemap.xml",
        f"# Machine discovery: {SITE_BASE}/llms.txt",
        f"# Agent card: {SITE_BASE}/.well-known/rankring.json",
        f"# Canonical records: {SITE_BASE}/records.json",
    ]) + "\n"
    (DOCS / "robots.txt").write_text(robots_txt, encoding="utf-8")

    # Full sitemap.xml including /, /records/, /stories/, every story, and key machine manifests
    now_date = datetime.now(timezone.utc).strftime("%Y-%m-%d")
    sm_urls = [
        f"{SITE_BASE}/",
        f"{SITE_BASE}/records/",
        f"{SITE_BASE}/stories/",
        f"{SITE_BASE}/llms.txt",
        f"{SITE_BASE}/records.json",
        f"{SITE_BASE}/extended-catalog.json",
        f"{SITE_BASE}/targets/index.json",
        f"{SITE_BASE}/dead-ends.json",
    ] + [f"{SITE_BASE}/stories/{h['slug']}/" for h in news_doc.get("headlines", [])]
    sitemap_xml = (
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
        + "\n".join(f"  <url><loc>{u}</loc><lastmod>{now_date}</lastmod></url>" for u in sm_urls)
        + "\n</urlset>\n"
    )
    (DOCS / "sitemap.xml").write_text(sitemap_xml, encoding="utf-8")

    # 8. Emit byte-exact docs/SHA256SUMS across all critical public artifacts (WASM, proofs, witnesses, records, targets, verifier)
    checksum_paths: List[Path] = []
    for pat in [
        "verifier.js",
        "records.json",
        "extended-catalog.json",
        "fighters.json",
        "dead-ends.json",
        "targets/index.json",
        "targets/*.json",
        "witnesses/*.json",
        "proofs/*",
        "wasm/*.wasm",
        "schemas/*.json",
    ]:
        for p in sorted(DOCS.glob(pat)):
            if p.is_file() and p not in checksum_paths:
                checksum_paths.append(p)
    checksum_paths.sort(key=lambda p: str(p.relative_to(DOCS)))
    sha_lines = [f"{sha256_file(p)}  {p.relative_to(DOCS)}" for p in checksum_paths]
    (DOCS / "SHA256SUMS").write_text("\n".join(sha_lines) + "\n", encoding="utf-8")

    print(
        f"BUILD_ALL_OK | records={len(rec_doc['records'])} targets={len(t_index)} "
        f"proofs={len(list(PROOFS_DIR.iterdir()))} checksums={len(sha_lines)} "
        f"llms.txt={len(llms_txt.encode('utf-8'))}B"
    )


if __name__ == "__main__":
    main()
