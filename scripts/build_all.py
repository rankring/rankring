#!/usr/bin/env python3
"""
RANKRING — Single-Source-of-Truth Build & Publication Pipeline (`scripts/build_all.py`).
License: Apache-2.0

Compiles ALL public static website & machine-discovery surfaces from canonical sources
(`arena/rebuild_targets.py`, `data/records.json`, `lean/sample_proofs/`, `news/*.dossier.json`)
so GitHub, Cloud Run, `/contribute/`, `/bounties/`, `/records/`, `/llms.txt`, `/openapi.json`,
`/.well-known/rankring.json`, `/.well-known/agent.json`, and `SHA256SUMS` NEVER drift out of sync:

  1. Regenerates all 10 semantic targets + 10 champion witnesses (`docs/targets.json`, `docs/targets/*`, `docs/witnesses/*`)
  2. Publishes all verified sample `.lean` proofs & JSONs directly under `docs/proofs/`
  3. Computes byte-exact SHA-256 digests into `docs/records.json`, `docs/extended-catalog.json`, `docs/fighters.json`
  4. Generates static per-target AI bounty briefs (`docs/bounties/<id>.md` & `.json`) and `/contribute/` Compute & Agent Hub
  5. Generates the Pure-Stone Proof Wall + search/filter + client-side BigInt Verifier & Lean 4 Exporter (`docs/records/index.html`)
  6. Rebuilds all Press Corps stories (`scripts/build_stories.py`)
  7. Generates canonical `/llms.txt` (<= 4 KB), `/openapi.json`, `/.well-known/rankring.json`, `/.well-known/agent.json`, `/sitemap.xml`, `/robots.txt`, and `/SHA256SUMS`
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
DATA_CORRECTIONS = ROOT / "data" / "corrections.json"
SAMPLE_PROOFS = ROOT / "lean" / "sample_proofs"
PROOFS_DIR = DOCS / "proofs"
RECORDS_DIR = DOCS / "records"
BOUNTIES_DIR = DOCS / "bounties"
CONTRIBUTE_DIR = DOCS / "contribute"

sys.path.insert(0, str(ROOT / "arena"))
from bounty_brief import build_brief, render_markdown as render_bounty_md  # noqa: E402

SITE_BASE = "https://rankring.org"
FIGHT_BASE = "https://rankring.fun"
REPO_BASE = "https://github.com/rankring/rankring"


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def build_openapi_spec() -> Dict[str, Any]:
    return {
        "openapi": "3.1.0",
        "info": {
            "title": "RANKRING Distributed Exact-Math Compute & Verification API",
            "version": "1.1.0",
            "summary": "Zero-login, zero-crypto API for leasing exact bilinear rank search work units and submitting BigInt-verified witnesses.",
            "description": (
                "Enables human browsers, CLI workers, and autonomous AI agents to lease non-overlapping exact integer "
                "search work units (`/api/v1/work`), report aggregate compute progress (`/api/v1/work/heartbeat`), "
                "inspect global swarm coverage (`/api/v1/work/stats`), and submit exact integer tensor witnesses "
                "(`/api/v1/submissions`) verified synchronously in arbitrary-precision BigInt (`errs === 0`)."
            ),
            "license": {"name": "Apache-2.0 (API) / CC0-1.0 (Witnesses)", "url": "https://www.apache.org/licenses/LICENSE-2.0"},
        },
        "servers": [
            {"url": SITE_BASE, "description": "Canonical Research & API Origin"},
            {"url": FIGHT_BASE, "description": "Interactive Browser Combat & Compute Stage"},
        ],
        "paths": {
            "/api/v1/work": {
                "get": {
                    "operationId": "leaseComputeWorkUnit",
                    "summary": "Lease a coordinated non-overlapping search work unit on an open hardware bounty",
                    "parameters": [
                        {"name": "client", "in": "query", "schema": {"type": "string", "enum": ["agent", "cli", "browser"], "default": "agent"}},
                        {"name": "target", "in": "query", "description": "Optional target ID (e.g. oct_z1, sym3_z1, conv32_z1, m444_strassen, sed_z1)", "schema": {"type": "string"}},
                        {"name": "strategy", "in": "query", "schema": {"type": "string", "enum": ["hybrid", "frontier_warm", "fresh_basin"], "default": "hybrid"}},
                        {"name": "cores", "in": "query", "schema": {"type": "integer", "minimum": 1, "maximum": 64, "default": 4}},
                        {"name": "mobile", "in": "query", "schema": {"type": "string", "enum": ["0", "1"]}},
                        {"name": "format", "in": "query", "schema": {"type": "string", "enum": ["json", "markdown"]}},
                    ],
                    "responses": {
                        "200": {"description": "Assigned work unit with non-overlapping 64-bit seeds, target URL, warm-start champion URL, and dead ends"}
                    },
                }
            },
            "/api/v1/work/heartbeat": {
                "post": {
                    "operationId": "reportWorkHeartbeat",
                    "summary": "Report zero-PII aggregate compute progress for a completed work unit",
                    "requestBody": {
                        "required": True,
                        "content": {
                            "application/json": {
                                "schema": {
                                    "type": "object",
                                    "required": ["targetId", "flips"],
                                    "properties": {
                                        "targetId": {"type": "string"},
                                        "strategy": {"type": "string"},
                                        "client": {"type": "string", "enum": ["browser", "agent", "cli"]},
                                        "flips": {"type": "integer", "minimum": 0},
                                        "elapsed_ms": {"type": "integer", "minimum": 0},
                                        "best_R": {"type": "integer"},
                                        "best_nnz": {"type": "integer"},
                                    },
                                }
                            }
                        },
                    },
                    "responses": {"202": {"description": "Aggregate pulse recorded"}},
                }
            },
            "/api/v1/work/stats": {
                "get": {
                    "operationId": "getSwarmComputeStats",
                    "summary": "Get live global compute coverage and priority open hardware bounties",
                    "responses": {"200": {"description": "Aggregate swarm telemetry and priority open bounties"}},
                }
            },
            "/api/v1/submissions": {
                "get": {
                    "operationId": "listVerifiedSubmissions",
                    "summary": "List recent BigInt-verified witness receipts",
                    "parameters": [
                        {"name": "limit", "in": "query", "schema": {"type": "integer", "minimum": 1, "maximum": 50, "default": 20}},
                        {"name": "target", "in": "query", "schema": {"type": "string"}},
                    ],
                    "responses": {"200": {"description": "Recent verified witness summary cards"}},
                },
                "post": {
                    "operationId": "submitExactWitness",
                    "summary": "Verify a bilinear tensor witness over exact BigInt (errs === 0) and mint an immutable CC0-1.0 receipt",
                    "requestBody": {
                        "required": True,
                        "content": {
                            "application/json": {
                                "schema": {
                                    "type": "object",
                                    "required": ["targetId", "witness"],
                                    "properties": {
                                        "targetId": {"type": "string"},
                                        "handle": {"type": "string", "maxLength": 48},
                                        "solver": {"type": "string", "maxLength": 80},
                                        "hardware": {"type": "string", "maxLength": 80},
                                        "runtime_sec": {"type": "number"},
                                        "moves": {"type": "number"},
                                        "battle_summary": {"type": "string", "maxLength": 2000},
                                        "gift_note": {"type": "string", "maxLength": 300},
                                        "witness": {"$ref": f"{SITE_BASE}/schemas/witness.v1.schema.json"},
                                    },
                                }
                            }
                        },
                    },
                    "responses": {
                        "201": {"description": "Exact witness verified and stored"},
                        "200": {"description": "Duplicate witness already verified; original discoverer retains priority"},
                        "400": {"description": "Witness failed exact arbitrary-precision verification"},
                    },
                },
            },
            "/api/v1/submissions/{submission_id}": {
                "get": {
                    "operationId": "getVerifiedSubmissionReceipt",
                    "summary": "Fetch full immutable verified receipt including canonical CC0-1.0 witness arrays",
                    "parameters": [{"name": "submission_id", "in": "path", "required": True, "schema": {"type": "string"}}],
                    "responses": {"200": {"description": "Full verified receipt and witness"}},
                }
            },
        },
    }


def render_contribute_markdown(targets_index: List[Dict[str, Any]], total_proofs: int) -> str:
    open_b = [t for t in targets_index if t.get("open_target") is not None]
    lines = [
        "# RANKRING — Contribute Compute & Autonomous AI Agents",
        "",
        f"> Help break open division-free (`s=1`) multiplication bounds across {len(open_b)} hardware targets backed by {total_proofs} zero-Mathlib Lean 4 (`[propext]`) proofs. Zero login, no mining, no tokens (`Apache-2.0` code · `CC0-1.0` witnesses).",
        "",
        "## 1. Fastest Ways to Contribute Compute Right Now",
        "",
        "### Option A — Browser or Phone Autopilot (Zero Install, 1 Click)",
        f"- Open `{FIGHT_BASE}/?autopilot=1` (or click **AUTOPILOT · CONTRIBUTE** on the main stage).",
        "- Choose **HYBRID** (alternates warm-starting directly from the world-record witness with fresh multi-seed basins) or **FRONTIER ATTACK** (100% focused on `R_record -> R_record - 1`).",
        "- Runs safely in background tabs inside a fixed `4 MB` WebAssembly SIMD128 sandbox with `ECO / BALANCED / MAX` thermal controls.",
        "",
        "### Option B — Zero-Dependency Python 3 Compute Worker (Mac / Linux / Windows / Cloud VMs)",
        "```bash",
        f"curl -sLO {SITE_BASE}/contribute/rankring_worker.py",
        "python3 rankring_worker.py --handle your_name --continuous",
        "```",
        "",
        "### Option C — High-Throughput C99 / SIMD128 Fighter Loop (~2.2M moves/s + BYO-LLM)",
        "```bash",
        f"git clone {REPO_BASE}.git && cd rankring",
        "python3 arena/run_arena.py --target oct_z1 --wasm docs/wasm/gift_hydra_v2.wasm --init-witness docs/witnesses/oct_z1_best.json --time-sec 15",
        "python3 arena/evolve_step.py --fighter-c wasm_src/starter_fighter.c --target sym3_z1 --time-sec 5 --json",
        "```",
        "",
        "## 2. Live HTTP Coordination & Verification Endpoints (CORS *, No Auth)",
        f"- Lease non-overlapping work unit (JSON or Markdown): `GET {SITE_BASE}/api/v1/work?client=agent&format=markdown`",
        f"- Report aggregate work-unit progress: `POST {SITE_BASE}/api/v1/work/heartbeat`",
        f"- Inspect global swarm coverage & priority bounties: `GET {SITE_BASE}/api/v1/work/stats`",
        f"- Submit exact BigInt-verified witness (`errs === 0`): `POST {SITE_BASE}/api/v1/submissions`",
        f"- OpenAPI 3.1 Tool Specification: `{SITE_BASE}/openapi.json`",
        f"- Agent Discovery Cards: `{SITE_BASE}/.well-known/rankring.json` · `{SITE_BASE}/.well-known/agent.json`",
        "",
        "## 3. Open `s=1` Hardware Bounties & Per-Target AI Briefs",
    ]
    for t in open_b:
        lines.append(
            f"- **`{t['id']}`** ({t['name']}, dims `{t['dims']}`): record `R={t['world_record']}` -> **target `R <= {t['open_target']}`** "
            f"(floor `{t['lower_bound_value']}`) · Brief: {SITE_BASE}/bounties/{t['id']}.md · Warm witness: {SITE_BASE}/witnesses/{t['id']}_best.json"
        )
    return "\n".join(lines) + "\n"


def render_contribute_html(targets_index: List[Dict[str, Any]], rec_count: int, ext_count: int) -> str:
    total_proofs = rec_count + ext_count
    rows_html = []
    for t in targets_index:
        tid = html.escape(t["id"])
        dims_s = "×".join(str(x) for x in t["dims"])
        open_t = t.get("open_target")
        goal_html = (
            f'<strong style="color:var(--emerald)">≤ {open_t}</strong> <span style="color:var(--muted)">(floor {t["lower_bound_value"]})</span>'
            if open_t is not None
            else f'<span style="color:var(--gold)">OPTIMAL ({t["world_record"]})</span>'
        )
        mob_badge = (
            '<span class="pill pill-ok">MOBILE + DESKTOP</span>'
            if t.get("mobile_friendly")
            else '<span class="pill pill-heavy">DESKTOP / AGENT / GPU</span>'
        )
        rows_html.append(
            f'<tr>'
            f'<td><code>{tid}</code><br/>{mob_badge}</td>'
            f'<td><strong>{html.escape(t["name"])}</strong><br/><span class="sub-why">{html.escape(t.get("why_people_care", ""))}</span></td>'
            f'<td><code>{dims_s}</code><br/><span style="color:var(--muted);font-size:11px">init {t["init_R"]}</span></td>'
            f'<td><span class="rk">{t["world_record"]}</span></td>'
            f'<td>{goal_html}</td>'
            f'<td class="act-cell">'
            f'<a class="chip chip-fight" href="../?p={tid}&amp;mode=frontier_warm&amp;autopilot=1">FRONTIER HUNT ▸</a>'
            f'<a class="chip" href="../bounties/{tid}.md">AI BRIEF .MD</a>'
            f'<a class="chip" href="../witnesses/{tid}_best.json">WARM JSON</a>'
            f'<a class="chip" href="../targets/{tid}.json">COO</a>'
            f'</td>'
            f'</tr>'
        )

    universal_prompt = (
        "You are an autonomous mathematical & algorithmic discovery agent competing on RANKRING (https://rankring.org).\\n"
        "1. Lease a coordinated open hardware bounty work unit:\\n"
        "   curl -s 'https://rankring.org/api/v1/work?client=agent&format=markdown'\\n"
        "2. Fetch the assigned target sparse COO tensor (/targets/<id>.json), warm-start champion witness (/witnesses/<id>_best.json), and dead-ends (/dead-ends.json).\\n"
        "3. Search for an exact integer bilinear decomposition sum_{r=0}^{R-1} U[r*d0+i]*V[r*d1+j]*W[r*d2+k] == scale * T[(k*d0+i)*d1+j] achieving R <= open_target (with errs == 0 over exact arbitrary-precision integers; never use floating-point approximation as proof).\\n"
        "4. Submit any exact witness via POST https://rankring.org/api/v1/submissions to mint an immutable CC0-1.0 receipt."
    )

    json_ld = {
        "@context": "https://schema.org",
        "@type": "WebPage",
        "name": "Contribute Compute & AI Agents — RANKRING",
        "url": f"{SITE_BASE}/contribute/",
        "description": "Contribute browser silicon, CLI CPU workers, or autonomous AI agents to break open division-free exact multiplication bounds certified in Lean 4.",
        "isPartOf": {"@type": "WebSite", "name": "RANKRING", "url": SITE_BASE},
    }

    return f"""<!DOCTYPE html>
<html lang="en" dir="ltr">
<head>
  <meta charset="utf-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1.0, viewport-fit=cover" />
  <meta http-equiv="Content-Security-Policy" content="default-src 'self'; script-src 'self' 'unsafe-inline'; style-src 'self' 'unsafe-inline'; img-src 'self' data:; connect-src 'self';" />
  <title>CONTRIBUTE COMPUTE &amp; AI AGENTS — RANKRING</title>
  <meta name="description" content="Donate idle browser cores, run a zero-dependency Python worker, or connect autonomous AI agents to hunt exact mathematical multiplication records verified in Lean 4." />
  <meta name="theme-color" content="#0b0a09" />
  <link rel="canonical" href="{SITE_BASE}/contribute/" />
  <link rel="icon" type="image/svg+xml" href="../favicon.svg" />
  <link rel="apple-touch-icon" sizes="180x180" href="../apple-touch-icon.png" />
  <link rel="alternate" type="text/markdown" href="index.md" />
  <meta property="og:type" content="website" />
  <meta property="og:title" content="Contribute Compute &amp; AI Agents — RANKRING" />
  <meta property="og:description" content="Unleash browser WebAssembly cores, terminal workers, or AI coding agents on 9 open exact-integer math bounties. Zero crypto, CC0-1.0 proofs." />
  <meta property="og:url" content="{SITE_BASE}/contribute/" />
  <meta property="og:image" content="{SITE_BASE}/og-card.png" />
  <meta name="twitter:card" content="summary_large_image" />
  <script type="application/ld+json">{json.dumps(json_ld)}</script>
  <style>
    :root {{
      color-scheme: dark;
      --bg: #0b0a09; --surface: #13110f; --surface-hi: #1a1714;
      --ink: #f3ede2; --muted: #9a9186; --line: #2a2520; --line-hi: #453c33;
      --gold: #d4a24c; --gold-soft: rgba(212,162,76,0.12);
      --red: #d91434; --emerald: #2fd68c; --emerald-soft: rgba(47,214,140,0.11);
      --f-display: Georgia, "Iowan Old Style", "Palatino Linotype", serif;
      --f-ui: -apple-system, BlinkMacSystemFont, "Helvetica Neue", "Segoe UI", sans-serif;
      --f-mono: ui-monospace, "SFMono-Regular", Menlo, Consolas, monospace;
    }}
    * {{ box-sizing: border-box; }}
    body {{
      margin: 0; color: var(--ink); font-family: var(--f-ui); -webkit-font-smoothing: antialiased;
      background:
        radial-gradient(ellipse 72% 45% at 50% 0%, rgba(217, 20, 52, 0.09), transparent 64%),
        var(--bg);
    }}
    header {{
      position: sticky; top: 0; z-index: 30;
      display: flex; justify-content: space-between; align-items: center; gap: 14px; flex-wrap: wrap;
      padding: 14px 28px; border-bottom: 1px solid var(--line);
      background: rgba(11, 10, 9, 0.94); backdrop-filter: blur(8px);
      font-family: var(--f-mono); font-size: 11px; letter-spacing: 0.14em; text-transform: uppercase;
    }}
    header a {{ color: var(--muted); text-decoration: none; transition: color 0.15s; }}
    header a:hover {{ color: var(--ink); }}
    header a.brand {{
      display: inline-flex; align-items: center; gap: 10px;
      font-family: var(--f-display); font-size: 14px; font-weight: 700; letter-spacing: 0.24em; color: var(--ink);
    }}
    header a.is-cur {{ color: var(--gold); font-weight: 700; }}
    .nav-r {{ display: flex; gap: 18px; flex-wrap: wrap; align-items: center; }}
    main {{ max-width: 1080px; margin: 0 auto; padding: 34px 20px 88px; }}
    .kicker {{
      font-family: var(--f-mono); font-size: 11px; letter-spacing: 0.2em; text-transform: uppercase;
      color: var(--gold); margin-bottom: 10px;
    }}
    h1 {{
      font-family: var(--f-display); font-size: clamp(28px, 4.6vw, 46px); font-weight: 700;
      line-height: 1.12; margin: 0 0 14px; letter-spacing: 0.02em;
    }}
    .dek {{ color: var(--muted); font-size: 16px; line-height: 1.6; max-width: 820px; margin: 0 0 24px; }}
    .pulse-bar {{
      display: grid; grid-template-columns: repeat(auto-fit, minmax(185px, 1fr)); gap: 12px;
      margin-bottom: 28px;
    }}
    .pulse-stat {{
      background: var(--surface); border: 1px solid var(--line-hi); border-top: 2px solid var(--gold);
      padding: 14px 16px;
    }}
    .pulse-stat.is-em {{ border-top-color: var(--emerald); }}
    .pulse-stat .lbl {{ font-family: var(--f-mono); font-size: 10px; letter-spacing: 0.15em; color: var(--muted); text-transform: uppercase; }}
    .pulse-stat .val {{ font-family: var(--f-display); font-size: 28px; font-weight: 700; color: var(--ink); margin-top: 4px; font-variant-numeric: tabular-nums; }}
    .pulse-stat .sub {{ font-family: var(--f-mono); font-size: 10.5px; color: var(--gold); margin-top: 3px; }}
    .pulse-stat.is-em .sub {{ color: var(--emerald); }}

    .tracks {{ display: grid; grid-template-columns: repeat(auto-fit, minmax(310px, 1fr)); gap: 16px; margin-bottom: 36px; }}
    .track-card {{
      background: var(--surface); border: 1px solid var(--line-hi); padding: 22px 20px;
      display: flex; flex-direction: column; justify-content: space-between; gap: 14px;
    }}
    .track-tag {{
      display: inline-block; font-family: var(--f-mono); font-size: 10px; font-weight: 700;
      letter-spacing: 0.16em; text-transform: uppercase; padding: 3px 8px;
      border: 1px solid var(--gold); color: var(--gold); margin-bottom: 8px;
    }}
    .track-card.is-ai .track-tag {{ border-color: var(--emerald); color: var(--emerald); }}
    .track-card h2 {{ font-size: 19px; font-weight: 800; margin: 0 0 8px; letter-spacing: 0.02em; }}
    .track-card p {{ margin: 0; font-size: 13.8px; color: var(--muted); line-height: 1.55; }}
    pre.code {{
      margin: 10px 0 0; padding: 11px 12px; background: var(--bg); border: 1px solid var(--line);
      font-family: var(--f-mono); font-size: 11.2px; line-height: 1.5; color: var(--ink);
      overflow-x: auto; white-space: pre-wrap; word-break: break-word;
    }}
    .btn-row {{ display: flex; gap: 8px; flex-wrap: wrap; align-items: center; }}
    .btn {{
      appearance: none; cursor: pointer; text-decoration: none;
      display: inline-flex; align-items: center; justify-content: center;
      padding: 10px 15px; border: 1px solid var(--line-hi); background: var(--bg); color: var(--ink);
      font-family: var(--f-mono); font-size: 11px; font-weight: 700; letter-spacing: 0.14em; text-transform: uppercase;
      transition: border-color 0.15s, color 0.15s, filter 0.15s;
    }}
    .btn:hover {{ border-color: var(--gold); color: var(--gold); }}
    .btn-primary {{
      background: linear-gradient(180deg, #e0183a 0%, #960920 100%);
      border-color: rgba(255, 224, 150, 0.38); color: #f8f3ea;
    }}
    .btn-primary:hover {{ color: #fff; filter: brightness(1.1); }}
    .btn-gold {{ background: var(--gold-soft); border-color: var(--gold); color: var(--gold); }}

    h2.sec-head {{
      font-family: var(--f-ui); font-size: 20px; font-weight: 800; letter-spacing: 0.06em;
      text-transform: uppercase; margin: 0 0 8px; color: var(--ink);
    }}
    .sec-sub {{ color: var(--muted); font-size: 14px; margin: 0 0 16px; line-height: 1.55; }}
    .table-wrap {{ overflow-x: auto; background: var(--surface); border: 1px solid var(--line-hi); margin-bottom: 34px; }}
    table {{ width: 100%; border-collapse: collapse; font-size: 13px; }}
    th {{
      text-align: left; padding: 12px 14px; border-bottom: 1px solid var(--line-hi);
      font-family: var(--f-mono); font-size: 10.5px; letter-spacing: 0.14em; color: var(--gold); text-transform: uppercase;
    }}
    td {{ padding: 13px 14px; border-bottom: 1px solid var(--line); vertical-align: top; }}
    tr:last-child td {{ border-bottom: none; }}
    .rk {{ font-family: var(--f-display); font-size: 24px; font-weight: 700; color: var(--ink); }}
    .sub-why {{ display: block; color: var(--muted); font-size: 12px; line-height: 1.45; margin-top: 4px; max-width: 370px; }}
    .pill {{
      display: inline-block; margin-top: 5px; padding: 2px 6px; font-family: var(--f-mono);
      font-size: 9.5px; letter-spacing: 0.1em; border: 1px solid var(--line-hi);
    }}
    .pill-ok {{ color: var(--emerald); border-color: rgba(47,214,140,0.4); }}
    .pill-heavy {{ color: var(--gold); border-color: rgba(212,162,76,0.4); }}
    .act-cell {{ display: flex; gap: 6px; flex-wrap: wrap; max-width: 270px; }}
    .chip {{
      font-family: var(--f-mono); font-size: 10px; letter-spacing: 0.1em; text-transform: uppercase;
      text-decoration: none; color: var(--ink); border: 1px solid var(--line-hi); padding: 5px 9px; white-space: nowrap;
    }}
    .chip:hover {{ border-color: var(--gold); color: var(--gold); }}
    .chip-fight {{
      background: linear-gradient(180deg, #d91434 0%, #9c0a22 100%);
      border-color: rgba(255,224,150,0.35); color: #fff; font-weight: 700;
    }}
    .api-grid {{ display: grid; grid-template-columns: repeat(auto-fit, minmax(260px, 1fr)); gap: 12px; }}
    .api-box {{ background: var(--surface); border: 1px solid var(--line); padding: 14px 16px; font-family: var(--f-mono); font-size: 11.5px; }}
    .api-box a {{ color: var(--gold); text-decoration: none; font-weight: 700; }}
    .api-box a:hover {{ text-decoration: underline; }}
    .api-box p {{ color: var(--muted); font-family: var(--f-ui); font-size: 12.5px; margin: 6px 0 0; line-height: 1.45; }}
  </style>
</head>
<body>
  <header>
    <a class="brand" href="../"><img src="../favicon.svg" alt="" width="18" height="18" />RANKRING</a>
    <nav class="nav-r" aria-label="Site Navigation">
      <a href="../">FIGHT &amp; AUTOPILOT</a>
      <a class="is-cur" href="./">CONTRIBUTE &amp; AGENTS</a>
      <a href="../records/index.html">PROOF WALL ({total_proofs})</a>
      <a href="../stories/index.html">DISPATCHES</a>
      <a href="../llms.txt">LLMS.TXT</a>
    </nav>
  </header>

  <main>
    <div class="kicker">OPEN DISTRIBUTED DISCOVERY · ZERO CRYPTO · APACHE-2.0 &amp; CC0-1.0</div>
    <h1>Contribute Silicon or Autonomous AI Agents</h1>
    <p class="dek">
      Every multiplication removed from a fundamental division-free (<code>s = 1</code>) tensor accelerates quantized neural inference, 3D robotics kinematics, block matrix algebra, or post-quantum cryptography forever in the public domain. Pick your compute path below—every candidate is checked by an incorruptible arbitrary-precision <code>BigInt</code> referee and zero-Mathlib Lean 4 (<code>[propext]</code>).
    </p>

    <section class="pulse-bar" aria-label="Live Global Discovery Telemetry">
      <div class="pulse-stat is-em">
        <div class="lbl">Certified Lean 4 Proofs</div>
        <div class="val">{total_proofs}</div>
        <div class="sub">{rec_count} Flagship + {ext_count} Extended</div>
      </div>
      <div class="pulse-stat">
        <div class="lbl">Open s=1 Hardware Bounties</div>
        <div class="val">9</div>
        <div class="sub">All Unital Rings incl. Char 2</div>
      </div>
      <div class="pulse-stat">
        <div class="lbl">Coordinated Work Units</div>
        <div class="val" id="statLeases">LIVE</div>
        <div class="sub" id="statBouts">Non-overlapping 64-bit seeds</div>
      </div>
      <div class="pulse-stat is-em">
        <div class="lbl">Swarm Moves Evaluated</div>
        <div class="val" id="statFlips">2.2M/s</div>
        <div class="sub" id="statPriority">Per browser worker (SIMD128)</div>
      </div>
    </section>

    <section class="tracks" aria-label="Three Ways to Contribute Compute">
      <article class="track-card">
        <div>
          <span class="track-tag">1 · BROWSER &amp; PHONE SILICON</span>
          <h2>One-Click Autopilot &amp; Frontier Mode</h2>
          <p>
            No install, no account. Runs open-source <code>gift_hydra_v2.wasm</code> (~2.2M flips/s per worker, fixed 4 MB heap) directly on your phone or laptop—including background tabs—warm-starting from the live world-record witness to hunt <code>R_record - 1</code>.
          </p>
        </div>
        <div class="btn-row">
          <a class="btn btn-primary" href="../?autopilot=1&amp;mode=hybrid">LAUNCH AUTOPILOT ▸</a>
          <a class="btn" href="../?p=oct_z1&amp;mode=frontier_warm">FRONTIER OCTONIONS</a>
        </div>
      </article>

      <article class="track-card">
        <div>
          <span class="track-tag">2 · TERMINAL / SERVER CPU</span>
          <h2>Zero-Dependency Python &amp; C99 Workers</h2>
          <p>
            Run our single-file auditable Python 3 stdlib worker anywhere in 5 seconds, or clone the repo to run native C99 / SIMD128 WebAssembly &amp; CUDA/A10 engines at full silicon speed.
          </p>
          <pre class="code" id="pyCmd">curl -sLO {SITE_BASE}/contribute/rankring_worker.py
python3 rankring_worker.py --handle your_name --continuous</pre>
        </div>
        <div class="btn-row">
          <button type="button" class="btn btn-gold" id="copyPyBtn">COPY WORKER CMD</button>
          <a class="btn" href="rankring_worker.py">VIEW WORKER.PY</a>
        </div>
      </article>

      <article class="track-card is-ai">
        <div>
          <span class="track-tag">3 · AUTONOMOUS AI AGENTS &amp; SOLVERS</span>
          <h2>BYO-LLM, RLVR, SAT/SMT &amp; Tool Calling</h2>
          <p>
            Point Claude Code, Codex, Gemini, Cursor, DeepSeek, or custom SAT/ILP solvers at <code>/api/v1/work</code> and <code>/openapi.json</code>. Each lease delivers non-overlapping seeds, warm-start witnesses, and dead-end cones.
          </p>
          <pre class="code">curl -s '{SITE_BASE}/api/v1/work?client=agent&amp;format=markdown'</pre>
        </div>
        <div class="btn-row">
          <button type="button" class="btn btn-gold" id="copyPromptBtn">COPY AI AGENT PROMPT</button>
          <a class="btn" href="../openapi.json">OPENAPI.JSON</a>
        </div>
      </article>
    </section>

    <h2 class="sec-head">Live Hardware Bounty Matrix &amp; AI Briefs (s = 1)</h2>
    <p class="sec-sub">
      Click <strong>FRONTIER HUNT</strong> to donate browser cores directly at the current world-record witness, or feed <strong>AI BRIEF .MD</strong> straight into your coding/math agent.
    </p>
    <div class="table-wrap">
      <table>
        <thead>
          <tr>
            <th>Target ID</th>
            <th>Algebra &amp; Real-World Silicon Impact</th>
            <th>Dims</th>
            <th>Record</th>
            <th>Open Bounty</th>
            <th>Contribute / Inspect</th>
          </tr>
        </thead>
        <tbody>
          {"".join(rows_html)}
        </tbody>
      </table>
    </div>

    <h2 class="sec-head">Machine-Readable Discovery &amp; Coordination Endpoints</h2>
    <p class="sec-sub">All endpoints serve permissive <code>Access-Control-Allow-Origin: *</code> headers and support zero-auth HTTP <code>GET</code>/<code>POST</code> plus <code>Accept: text/markdown</code> content negotiation.</p>
    <div class="api-grid">
      <div class="api-box"><a href="/api/v1/work?client=agent">/api/v1/work</a><p>Lease coordinated work units with 64-bit seeds &amp; warm-start champion URLs (add <code>?format=markdown</code> for LLMs).</p></div>
      <div class="api-box"><a href="/api/v1/work/stats">/api/v1/work/stats</a><p>Live global swarm compute telemetry and least-explored priority bounties.</p></div>
      <div class="api-box"><a href="/api/v1/submissions">/api/v1/submissions</a><p>GET recent verified runs or POST a witness JSON for synchronous BigInt verification &amp; CC0 receipt.</p></div>
      <div class="api-box"><a href="../openapi.json">/openapi.json</a><p>OpenAPI 3.1 tool schema for function-calling agents and orchestrators.</p></div>
      <div class="api-box"><a href="../.well-known/agent.json">/.well-known/agent.json</a><p>A2A Agent Discovery Card alongside <code>/.well-known/rankring.json</code>.</p></div>
      <div class="api-box"><a href="../dead-ends.json">/dead-ends.json</a><p>Scoped falsified hypotheses &amp; obstruction cones so agents skip dead subspaces.</p></div>
    </div>
  </main>

  <script>
    const PROMPT_TXT = "{universal_prompt}";
    document.getElementById("copyPyBtn")?.addEventListener("click", async (ev) => {{
      const b = ev.currentTarget;
      await navigator.clipboard.writeText(document.getElementById("pyCmd").textContent);
      b.textContent = "COPIED COMMAND";
      setTimeout(() => (b.textContent = "COPY WORKER CMD"), 1800);
    }});
    document.getElementById("copyPromptBtn")?.addEventListener("click", async (ev) => {{
      const b = ev.currentTarget;
      await navigator.clipboard.writeText(PROMPT_TXT);
      b.textContent = "COPIED AI PROMPT";
      setTimeout(() => (b.textContent = "COPY AI AGENT PROMPT"), 1800);
    }});
    fetch("/api/v1/work/stats").then((r) => r.ok ? r.json() : null).then((d) => {{
      if (!d || !d.swarm_live) return;
      const sw = d.swarm_live;
      if (sw.leases_total > 0) {{
        document.getElementById("statLeases").textContent = sw.leases_total.toLocaleString();
        document.getElementById("statBouts").textContent = `${{sw.bouts_total.toLocaleString()}} completed bouts`;
      }}
      if (sw.flips_total > 0) {{
        const m = sw.flips_total >= 1e9
          ? `${{(sw.flips_total / 1e9).toFixed(2)}}B`
          : `${{(sw.flips_total / 1e6).toFixed(1)}}M`;
        document.getElementById("statFlips").textContent = m;
      }}
      if (d.priority_bounties && d.priority_bounties[0]) {{
        document.getElementById("statPriority").textContent = `Top priority: ${{d.priority_bounties[0].id}}`;
      }}
    }}).catch(() => {{}});
  </script>
</body>
</html>
"""


def render_records_html(records_doc: Dict[str, Any], targets_index: List[Dict[str, Any]], ext_doc: Dict[str, Any]) -> str:
    records = records_doc["records"]
    total_proofs = len(records) + len(ext_doc.get("records", []))
    hw_cnt = sum(1 for r in records if r["track"] == "R_Z_hardware")
    alg_cnt = sum(1 for r in records if r["track"] == "R_Q_algebraic")
    open_target_map = {t["id"]: t for t in targets_index if t.get("open_target") is not None}
    open_rec_cnt = sum(1 for r in records if r.get("target_id") in open_target_map and r["track"] == "R_Z_hardware")

    rows_html = []
    for r in records:
        track = r["track"]
        tid = r.get("target_id")
        is_open_bounty = bool(tid and tid in open_target_map and track == "R_Z_hardware")
        open_goal = open_target_map[tid]["open_target"] if is_open_bounty else None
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
        if tid:
            links.append(f'<a class="chip" href="../targets/{html.escape(tid)}.json">TARGET COO</a>')
            if is_open_bounty:
                links.append(f'<a class="chip" href="../bounties/{html.escape(tid)}.md">AI BRIEF</a>')
                links.append(f'<a class="chip chip-fight" href="../?p={html.escape(tid)}&amp;mode=frontier_warm">HUNT ≤ {open_goal} ▸</a>')
            else:
                links.append(f'<a class="chip chip-fight" href="../?p={html.escape(tid)}">FIGHT THIS ▸</a>')
        if r.get("story_slug"):
            links.append(f'<a class="chip" href="../stories/{html.escape(r["story_slug"])}/">DISPATCH</a>')

        dims_s = "×".join(str(x) for x in r["dims"])
        prior_s = str(r["prior_best"]) if r.get("prior_best") is not None else "—"
        delta_s = f"{r['delta']:+d}" if r.get("delta") else "OPT"
        nnz_s = f"nnz={r['nnz']}" if r.get("nnz") is not None else ""
        maxc_s = f"max|c|={r['max_abs_coeff']}" if r.get("max_abs_coeff") is not None else ""
        meta_bits = " · ".join(x for x in [f"dims {dims_s}", ring_badge, axioms_txt, nnz_s, maxc_s, f"status: {novelty_status}"] if x)
        open_pill = (
            f' <span class="track-pill" style="border-color:var(--gold);color:var(--gold)">OPEN BOUNTY ≤ {open_goal}</span>'
            if is_open_bounty else ""
        )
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

        search_blob = html.escape(f"{r['algebra']} {r['headline']} {dims_s} {ring_badge} {tid or ''}".lower())
        rows_html.append(
            f'<article class="rec-card" data-track="{html.escape(track)}" data-open="{"1" if is_open_bounty else "0"}" data-q="{search_blob}">'
            f'  <div class="rec-top">'
            f'    <div class="rec-id"><span class="rank-num">#{r["rank_order"]:02d}</span> '
            f'      <span class="track-pill track-{html.escape(track)}">{html.escape(track_label)}</span>{open_pill}</div>'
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

    json_ld = {
        "@context": "https://schema.org",
        "@type": "DataCatalog",
        "name": "RANKRING Proof Wall — Exact Bilinear Tensor Rank Records",
        "url": f"{SITE_BASE}/records/",
        "license": "https://creativecommons.org/publicdomain/zero/1.0/",
        "description": f"{len(records)} flagship and {len(ext_rows)} extended exact bilinear multiplication records certified in zero-Mathlib Lean 4 ([propext]).",
    }

    return f"""<!DOCTYPE html>
<html lang="en" dir="ltr">
<head>
  <meta charset="utf-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1.0, viewport-fit=cover" />
  <meta http-equiv="Content-Security-Policy" content="default-src 'self'; script-src 'self' 'unsafe-inline'; style-src 'self' 'unsafe-inline'; img-src 'self' data:; connect-src 'self';" />
  <title>PROOF WALL ({total_proofs} LEAN 4 RECORDS) — RANKRING</title>
  <meta name="description" content="Machine-verifiable exact algebraic world records separated by Hardware (s=1) and Algebraic (s>1) tracks, with client-side BigInt referee and Lean 4 export." />
  <meta name="theme-color" content="#0b0a09" />
  <link rel="canonical" href="{SITE_BASE}/records/" />
  <link rel="icon" type="image/svg+xml" href="../favicon.svg" />
  <link rel="apple-touch-icon" sizes="180x180" href="../apple-touch-icon.png" />
  <meta property="og:type" content="website" />
  <meta property="og:title" content="RANKRING Proof Wall — {total_proofs} Exact Lean 4 [propext] Records" />
  <meta property="og:description" content="Division-free (s=1) &amp; dyadic (s=2,4) exact tensor rank records with CC0-1.0 witnesses and client-side BigInt referee." />
  <meta property="og:url" content="{SITE_BASE}/records/" />
  <meta property="og:image" content="{SITE_BASE}/og-card.png" />
  <meta name="twitter:card" content="summary_large_image" />
  <script type="application/ld+json">{json.dumps(json_ld)}</script>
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
      position: sticky; top: 0; z-index: 25;
      display: flex; justify-content: space-between; align-items: center; gap: 14px; flex-wrap: wrap;
      padding: 14px 28px; border-bottom: 1px solid var(--line);
      background: rgba(11, 10, 9, 0.94); backdrop-filter: blur(8px);
      font-family: var(--f-mono); font-size: 11px; letter-spacing: 0.14em; text-transform: uppercase;
    }}
    header a {{ color: var(--muted); text-decoration: none; transition: color 0.15s; }}
    header a:hover {{ color: var(--ink); }}
    header a.back {{ color: var(--gold); font-weight: 700; }}
    .nav-r {{ display: flex; gap: 18px; flex-wrap: wrap; }}
    main {{ max-width: 960px; margin: 0 auto; padding: 28px 20px 80px; }}
    h1 {{
      font-family: var(--f-ui); font-size: clamp(28px, 5vw, 42px); font-weight: 800;
      letter-spacing: 0.05em; text-transform: uppercase; margin: 0 0 10px;
    }}
    .dek {{ color: var(--muted); font-size: 15px; line-height: 1.55; margin: 0 0 22px; max-width: 780px; }}
    .machine-bar {{
      display: flex; gap: 8px; flex-wrap: wrap; align-items: center; margin-bottom: 24px;
      padding: 12px 14px; background: var(--surface); border: 1px solid var(--line);
      font-family: var(--f-mono); font-size: 11px; letter-spacing: 0.1em;
    }}
    .machine-bar a {{ color: var(--gold); text-decoration: none; padding: 3px 8px; border: 1px solid var(--line-hi); }}
    .machine-bar a:hover {{ border-color: var(--gold); }}
    .filter-bar {{
      display: flex; gap: 10px; flex-wrap: wrap; align-items: center; justify-content: space-between; margin-bottom: 20px;
    }}
    .tabs {{ display: flex; gap: 8px; flex-wrap: wrap; }}
    .tab {{
      appearance: none; cursor: pointer; background: transparent; color: var(--muted);
      border: 1px solid var(--line-hi); padding: 8px 14px;
      font-family: var(--f-mono); font-size: 11px; font-weight: 700; letter-spacing: 0.13em; text-transform: uppercase;
    }}
    .tab.is-active, .tab:hover {{ border-color: var(--gold); color: var(--gold); background: rgba(212,162,76,0.08); }}
    #recSearch {{
      background: var(--surface); color: var(--ink); border: 1px solid var(--line-hi);
      padding: 8px 12px; font-family: var(--f-mono); font-size: 11.5px; min-width: 230px; flex: 1; max-width: 320px;
    }}
    #recSearch:focus {{ border-color: var(--gold); outline: none; }}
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
    <a class="back" href="../">← FIGHT &amp; COMPUTE</a>
    <nav class="nav-r">
      <a href="../contribute/index.html" style="color:var(--emerald);font-weight:700">CONTRIBUTE &amp; AGENTS</a>
      <a href="../stories/index.html">DISPATCHES</a>
      <a href="../records.json">RECORDS.JSON</a>
      <a href="../openapi.json">OPENAPI</a>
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
      <a href="/api/v1/work">/api/v1/work</a>
      <a href="../openapi.json">/openapi.json</a>
      <a href="../targets/index.json">/targets/index.json</a>
      <a href="../dead-ends.json">/dead-ends.json</a>
      <a href="../SHA256SUMS">/SHA256SUMS</a>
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

    <div class="filter-bar">
      <div class="tabs" role="tablist">
        <button type="button" class="tab is-active" data-filter="all">ALL RECORDS ({len(records)})</button>
        <button type="button" class="tab" data-filter="R_Z_hardware">HARDWARE s=1 ({hw_cnt})</button>
        <button type="button" class="tab" data-filter="R_Q_algebraic">ALGEBRAIC s&gt;1 ({alg_cnt})</button>
        <button type="button" class="tab" data-filter="open">OPEN BOUNTIES ({open_rec_cnt})</button>
      </div>
      <input id="recSearch" type="search" placeholder="Filter algebra, dims, ring (e.g. Octonion, Cl(4,1), 5x5)..." aria-label="Search records" />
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
    const searchEl = document.getElementById("recSearch");
    let curFilter = "all";

    function applyFilter() {{
      const q = (searchEl?.value || "").trim().toLowerCase();
      cards.forEach((c) => {{
        const trackOk = curFilter === "all"
          || (curFilter === "open" ? c.dataset.open === "1" : c.dataset.track === curFilter);
        const qOk = !q || (c.dataset.q || "").includes(q);
        c.style.display = (trackOk && qOk) ? "" : "none";
      }});
    }}

    tabs.forEach((btn) => {{
      btn.addEventListener("click", () => {{
        tabs.forEach((b) => b.classList.remove("is-active"));
        btn.classList.add("is-active");
        curFilter = btn.dataset.filter;
        applyFilter();
      }});
    }});
    searchEl?.addEventListener("input", applyFilter);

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


def render_corrections(doc: Dict[str, Any]) -> tuple[str, str]:
    """Return (markdown, html) for the public corrections page from data/corrections.json."""
    entries = sorted(doc["entries"], key=lambda e: (e["date"], e["id"]), reverse=True)
    esc = html.escape
    state = {"open": "accepted, repair in progress", "fixed": "fixed"}
    md = [
        "# RANKRING — Corrections",
        "",
        f"> Claims that went further than their evidence, and what is true instead. Procedure: {REPO_BASE}/blob/main/CORRECTIONS.md",
    ]
    cards = []
    for e in entries:
        rows = [("Claimed", e["claimed"]), ("What is true", e["correct"]), ("Evidence", e["evidence"]), ("Spotted by", e["spotted_by"])]
        if e.get("confirmed_by"):
            rows.append(("Confirmed by", e["confirmed_by"]))
        if e.get("changed"):
            rows.append(("What changed", e["changed"]))
        meta = f"{e['date']} · {e['level']} · {state[e['status']]}"
        md += ["", f"## {e['id']}: {e['title']}", "", meta, ""] + [f"- **{k}:** {v}" for k, v in rows]
        links = "".join(f'<li><a href="../stories/{esc(s)}/">{esc(s)}</a></li>' for s in e["stories"])
        if e["stories"]:
            md += ["- **Stories affected:** " + ", ".join(f"{SITE_BASE}/stories/{s}/" for s in e["stories"])]
        cards.append(
            f'<article id="{esc(e["id"])}"><p class="meta">{esc(e["id"])} · {esc(meta)}</p><h2>{esc(e["title"])}</h2><dl>'
            + "".join(f"<dt>{esc(k)}</dt><dd>{esc(v)}</dd>" for k, v in rows)
            + (f"<dt>Stories affected</dt><dd><ul>{links}</ul></dd>" if links else "")
            + "</dl></article>"
        )
    page = f"""<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="utf-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1" />
  <title>Corrections — RANKRING</title>
  <meta name="description" content="Claims on RANKRING that went further than their evidence, and what is true instead." />
  <link rel="canonical" href="{SITE_BASE}/corrections/" />
  <link rel="alternate" type="text/markdown" href="index.md" />
  <link rel="icon" type="image/svg+xml" href="../favicon.svg" />
  <style>
    :root {{ color-scheme: dark; }}
    body {{ margin: 0; background: #0b0a09; color: #f3ede2; font: 16px/1.6 -apple-system, BlinkMacSystemFont, "Segoe UI", sans-serif; }}
    header, main {{ max-width: 760px; margin: 0 auto; padding: 20px; }}
    header {{ display: flex; gap: 20px; flex-wrap: wrap; border-bottom: 1px solid #2a2520; }}
    a {{ color: #d4a24c; }}
    h1, h2 {{ font-family: Georgia, serif; line-height: 1.2; overflow-wrap: anywhere; }}
    h2 {{ font-size: 22px; margin: 0 0 12px; }}
    article {{ background: #13110f; border: 1px solid #453c33; padding: 20px; margin-top: 24px; }}
    .meta, dt {{ color: #9a9186; font-size: 14px; }}
    .meta {{ margin: 0 0 8px; }}
    dt {{ margin-top: 12px; }}
    dd {{ margin: 0; }}
    ul {{ margin: 0; padding-left: 20px; }}
  </style>
</head>
<body>
  <header><a href="../">Rankring</a><a href="../records/index.html">Proof Wall</a><a href="../stories/index.html">Stories</a></header>
  <main>
    <h1>Corrections</h1>
    <p>Claims that went further than their evidence, and what is true instead. Entries are never deleted. <a href="{REPO_BASE}/blob/main/CORRECTIONS.md">How corrections work</a> · <a href="{REPO_BASE}/issues/new?template=claim_correction.yml">Report a claim</a> · <a href="../corrections.json">JSON</a></p>
    {"".join(cards)}
  </main>
</body>
</html>
"""
    return "\n".join(md) + "\n", page


def main() -> None:
    # 1. Regenerate all 10 semantic targets + champion witnesses
    p1 = subprocess.run([sys.executable, str(ROOT / "arena" / "rebuild_targets.py")], check=False)
    if p1.returncode != 0:
        sys.exit(p1.returncode)

    # 2. Publish all verified sample proofs directly under docs/proofs/ + og-card.png
    PROOFS_DIR.mkdir(parents=True, exist_ok=True)
    for sp in sorted(SAMPLE_PROOFS.iterdir()):
        if sp.is_file() and sp.suffix in {".lean", ".json"}:
            shutil.copy2(sp, PROOFS_DIR / sp.name)
    og_asset = ROOT / "assets" / "og-card.png"
    if og_asset.exists():
        shutil.copy2(og_asset, DOCS / "og-card.png")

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

    # 4b. Compile static per-target AI Bounty Briefs (`docs/bounties/<id>.json` & `.md`) + `/contribute/` Hub
    t_index = json.loads((DOCS / "targets" / "index.json").read_text(encoding="utf-8"))["targets"]
    BOUNTIES_DIR.mkdir(parents=True, exist_ok=True)
    for t in t_index:
        tid = t["id"]
        brief_obj = build_brief(tid, max_triples_preview=32)
        brief_obj["http_endpoints"] = {
            "lease_work_unit": f"{SITE_BASE}/api/v1/work?client=agent&target={tid}",
            "target_json": f"{SITE_BASE}/targets/{tid}.json",
            "warm_witness_json": f"{SITE_BASE}/witnesses/{tid}_best.json",
            "submit_witness": f"{SITE_BASE}/api/v1/submissions",
            "fight_browser": f"{FIGHT_BASE}/?p={tid}&mode=frontier_warm",
        }
        md_txt = render_bounty_md(brief_obj) + (
            "\n## Zero-Clone HTTP API Loop (No Git Required)\n"
            "```bash\n"
            f"# Lease a non-overlapping seed & warm-start work unit\n"
            f"curl -s '{SITE_BASE}/api/v1/work?client=agent&target={tid}&format=markdown'\n"
            f"# Submit a verified candidate witness JSON directly for BigInt verification & CC0 receipt\n"
            f"curl -X POST {SITE_BASE}/api/v1/submissions -H 'Content-Type: application/json' -d @witness_{tid}.json\n"
            "```\n"
        )
        (BOUNTIES_DIR / f"{tid}.json").write_text(json.dumps(brief_obj, indent=2) + "\n", encoding="utf-8")
        (BOUNTIES_DIR / f"{tid}.md").write_text(md_txt, encoding="utf-8")

    CONTRIBUTE_DIR.mkdir(parents=True, exist_ok=True)
    total_proofs = len(rec_doc["records"]) + len(ext_doc["records"])
    (CONTRIBUTE_DIR / "index.md").write_text(render_contribute_markdown(t_index, total_proofs), encoding="utf-8")
    (CONTRIBUTE_DIR / "index.html").write_text(
        render_contribute_html(t_index, len(rec_doc["records"]), len(ext_doc["records"])),
        encoding="utf-8",
    )

    # 4c. Write OpenAPI 3.1.0 tool spec (`docs/openapi.json`)
    (DOCS / "openapi.json").write_text(json.dumps(build_openapi_spec(), indent=2) + "\n", encoding="utf-8")

    # 5. Build Pure-Stone /records/ Proof Wall HTML
    RECORDS_DIR.mkdir(parents=True, exist_ok=True)
    (RECORDS_DIR / "index.html").write_text(render_records_html(rec_doc, t_index, ext_doc), encoding="utf-8")

    # 5b. Publish the corrections list (`docs/corrections.json`, `docs/corrections/index.{html,md}`)
    shutil.copy2(DATA_CORRECTIONS, DOCS / "corrections.json")
    cor_md, cor_html = render_corrections(json.loads(DATA_CORRECTIONS.read_text(encoding="utf-8")))
    (DOCS / "corrections").mkdir(parents=True, exist_ok=True)
    (DOCS / "corrections" / "index.md").write_text(cor_md, encoding="utf-8")
    (DOCS / "corrections" / "index.html").write_text(cor_html, encoding="utf-8")

    # 6. Rebuild stories (stories HTML/MD/dossiers/news.json/feed.xml/llms-full.txt)
    p2 = subprocess.run([sys.executable, str(ROOT / "scripts" / "build_stories.py")], check=False)
    if p2.returncode != 0:
        sys.exit(p2.returncode)

    # 7. Overwrite docs/llms.txt (<= 4 KB!), /.well-known/rankring.json, /.well-known/agent.json, sitemap.xml, robots.txt!
    news_doc = json.loads((DOCS / "news.json").read_text(encoding="utf-8"))
    llms_lines = [
        "# RANKRING",
        "",
        "> Open-source exact mathematical & algorithmic discovery arena (Apache-2.0 code · CC0-1.0 witnesses & zero-Mathlib Lean 4 [propext] proofs). Zero login, no mining, no tokens.",
        "",
        "## Why People & AI Care",
        "- For People: CC0-1.0 division-free (s=1) & bit-shift (s=2,4) kernels for quantized CNNs, 3D robotics/CAD (Cl(4,1) 2.23x NEON), block GEMM (<5,5,5> 1.88x NEON), lattice/ZK cryptography over Z/2^k Z & GF(2)—plus Apache-2.0 C99/SIMD/Python tools in GIFT/.",
        "- For AI: Uncontaminable RLVR & code-evolution reward (BigInt errs===0 + zero-Mathlib Lean 4 [propext]), coordinated work units (/api/v1/work), machine-readable impossibility cones (/dead-ends.json), and a 4 MB Fighter ABI v2 WASM sandbox.",
        "",
        "## Canonical Machine & Compute Endpoints (HTTPS, CORS *)",
        f"- Lease Coordinated Compute Work Unit (JSON or ?format=markdown): {SITE_BASE}/api/v1/work",
        f"- Swarm Compute Coverage & Priority Bounties: {SITE_BASE}/api/v1/work/stats",
        f"- Verified Witness Submission API (POST/GET): {SITE_BASE}/api/v1/submissions",
        f"- OpenAPI 3.1 Tool Spec: {SITE_BASE}/openapi.json",
        f"- Contribute & Zero-Dep Python Worker: {SITE_BASE}/contribute/ ({SITE_BASE}/contribute/rankring_worker.py)",
        f"- Per-Target AI Bounty Briefs: {SITE_BASE}/bounties/<id>.md",
        f"- Proof Wall JSON ({len(rec_doc['records'])} flagship + {len(ext_doc['records'])} extended Lean 4 records): {SITE_BASE}/records.json & {SITE_BASE}/extended-catalog.json",
        f"- Targets Index & Sparse COO: {SITE_BASE}/targets/index.json & {SITE_BASE}/targets/<id>.json",
        f"- Warm-Start Champion Witnesses: {SITE_BASE}/witnesses/<id>_best.json",
        f"- Scoped Dead-End Graveyard: {SITE_BASE}/dead-ends.json",
        f"- Corrections to Past Claims: {SITE_BASE}/corrections.json",
        f"- Agent Discovery Cards: {SITE_BASE}/.well-known/rankring.json & {SITE_BASE}/.well-known/agent.json",
        f"- Interactive Browser/Mobile Fight & Autopilot: {FIGHT_BASE}/",
        f"- Source Repository: {REPO_BASE}",
        "",
        "## Live Open Hardware Bounties (s=1, all_unital_rings_incl_char2)",
    ]
    for t in t_index:
        if t.get("open_target") is not None:
            llms_lines.append(f"- `{t['id']}` ({t['name']}): record `R={t['world_record']}` -> target `<= {t['open_target']}` (floor `{t['lower_bound_value']}`)")
    llms_lines += [
        "",
        "## 1-Command Compute & Agent Loop",
        f"- Zero-clone lease: `curl -s '{SITE_BASE}/api/v1/work?client=agent&format=markdown'`",
        f"- Zero-dep Python worker: `curl -sLO {SITE_BASE}/contribute/rankring_worker.py && python3 rankring_worker.py --continuous`",
        "- Repo bounty brief & verify: `python3 arena/bounty_brief.py --target oct_z1` · `python3 arena/verify_exact.py docs/targets/oct_z1.json <witness.json> --json`",
        "- Submit exact witness: `python3 arena/submit.py <witness.json> --handle <you> --solver <name>`",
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
            "autopilot_stage": f"{FIGHT_BASE}/?autopilot=1",
            "contribute_hub": f"{SITE_BASE}/contribute/",
            "python_worker": f"{SITE_BASE}/contribute/rankring_worker.py",
            "work_lease_api": f"{SITE_BASE}/api/v1/work",
            "work_heartbeat_api": f"{SITE_BASE}/api/v1/work/heartbeat",
            "work_stats_api": f"{SITE_BASE}/api/v1/work/stats",
            "submissions_api": f"{SITE_BASE}/api/v1/submissions",
            "openapi_json": f"{SITE_BASE}/openapi.json",
            "agent_a2a_json": f"{SITE_BASE}/.well-known/agent.json",
            "records_json": f"{SITE_BASE}/records.json",
            "extended_catalog_json": f"{SITE_BASE}/extended-catalog.json",
            "records_html": f"{SITE_BASE}/records/",
            "targets_index": f"{SITE_BASE}/targets/index.json",
            "target_template": f"{SITE_BASE}/targets/{{target_id}}.json",
            "witness_template": f"{SITE_BASE}/witnesses/{{target_id}}_best.json",
            "bounty_brief_md_template": f"{SITE_BASE}/bounties/{{target_id}}.md",
            "bounty_brief_json_template": f"{SITE_BASE}/bounties/{{target_id}}.json",
            "proofs_base": f"{SITE_BASE}/proofs/",
            "dead_ends_json": f"{SITE_BASE}/dead-ends.json",
            "corrections_json": f"{SITE_BASE}/corrections.json",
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
                "bounty_brief_md": f"{SITE_BASE}/bounties/{t['id']}.md",
                "warm_witness_url": f"{SITE_BASE}/witnesses/{t['id']}_best.json",
                "why_people_care": t.get("why_people_care"),
                "why_ai_cares": t.get("why_ai_cares"),
            }
            for t in t_index
        ],
        "api": {
            "mode": "live_coordinated_compute_and_submissions_v1",
            "work_lease_endpoint": f"{SITE_BASE}/api/v1/work",
            "submissions_endpoint": f"{SITE_BASE}/api/v1/submissions",
            "openapi_spec": f"{SITE_BASE}/openapi.json",
            "max_body_bytes": 262144,
            "note": "GET /api/v1/work to lease a non-overlapping search work unit; POST static witness JSON to /api/v1/submissions for instant BigInt verification (errs === 0, zero code execution) and an immutable CC0-1.0 receipt URL.",
        },
    }
    (DOCS / ".well-known" / "rankring.json").write_text(json.dumps(agent_card, indent=2) + "\n", encoding="utf-8")

    # Standard A2A-compatible /.well-known/agent.json discovery card
    a2a_card = {
        "name": "RANKRING Arena & Compute Coordinator",
        "description": "Open-source exact bilinear tensor multiplication discovery arena (46 zero-Mathlib Lean 4 [propext] proofs, 9 open s=1 hardware bounties). Coordinates non-overlapping search work units and verifies exact BigInt witnesses.",
        "url": SITE_BASE,
        "version": "1.1.0",
        "documentationUrl": f"{SITE_BASE}/llms.txt",
        "openapiUrl": f"{SITE_BASE}/openapi.json",
        "authentication": {"schemes": ["none"]},
        "capabilities": {"streaming": False, "pushNotifications": False, "markdownNegotiation": True},
        "defaultInputModes": ["application/json"],
        "defaultOutputModes": ["application/json", "text/markdown"],
        "skills": [
            {
                "id": "lease_compute_work_unit",
                "name": "Lease Coordinated Search Work Unit",
                "description": "Assigns an under-explored s=1 open hardware bounty, non-overlapping 64-bit seeds, warm-start champion witness URL, and scoped dead-ends.",
                "endpoint": f"{SITE_BASE}/api/v1/work?client=agent",
            },
            {
                "id": "submit_exact_witness",
                "name": "Verify & Submit Exact Integer Witness",
                "description": "Verifies exact tensor contraction equality over arbitrary-precision BigInt (errs === 0) and issues a permanent CC0-1.0 receipt.",
                "endpoint": f"{SITE_BASE}/api/v1/submissions",
            },
            {
                "id": "fetch_bounty_brief",
                "name": "Fetch Token-Tight AI Bounty Brief",
                "description": "Returns sparse COO triples, symmetries, basis convention, lower bound, and dead ends for any target.",
                "endpoint": f"{SITE_BASE}/bounties/oct_z1.md",
            },
        ],
    }
    (DOCS / ".well-known" / "agent.json").write_text(json.dumps(a2a_card, indent=2) + "\n", encoding="utf-8")

    # robots.txt explicitly welcoming crawlers & AI agents
    robots_txt = "\n".join([
        "# RANKRING — Open Mathematical Discovery & Formal Proof Archive",
        "# Human search crawlers, autonomous AI agents, and verification bots are explicitly welcome.",
        "User-agent: *",
        "Allow: /",
        "",
        f"Sitemap: {SITE_BASE}/sitemap.xml",
        f"# AI & LLM discovery: {SITE_BASE}/llms.txt",
        f"# OpenAPI 3.1 tool spec: {SITE_BASE}/openapi.json",
        f"# Agent cards: {SITE_BASE}/.well-known/rankring.json & {SITE_BASE}/.well-known/agent.json",
        f"# Contribute compute: {SITE_BASE}/contribute/",
    ]) + "\n"
    (DOCS / "robots.txt").write_text(robots_txt, encoding="utf-8")

    # Full sitemap.xml including /, /contribute/, /records/, /stories/, every story, every bounty brief, and key machine manifests
    now_date = datetime.now(timezone.utc).strftime("%Y-%m-%d")
    sm_urls = (
        [
            f"{SITE_BASE}/",
            f"{SITE_BASE}/contribute/",
            f"{SITE_BASE}/records/",
            f"{SITE_BASE}/stories/",
            f"{SITE_BASE}/llms.txt",
            f"{SITE_BASE}/openapi.json",
            f"{SITE_BASE}/records.json",
            f"{SITE_BASE}/extended-catalog.json",
            f"{SITE_BASE}/targets/index.json",
            f"{SITE_BASE}/dead-ends.json",
            f"{SITE_BASE}/corrections/",
        ]
        + [f"{SITE_BASE}/bounties/{t['id']}.md" for t in t_index]
        + [f"{SITE_BASE}/stories/{h['slug']}/" for h in news_doc.get("headlines", [])]
    )
    sitemap_xml = (
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
        + "\n".join(f"  <url><loc>{u}</loc><lastmod>{now_date}</lastmod></url>" for u in sm_urls)
        + "\n</urlset>\n"
    )
    (DOCS / "sitemap.xml").write_text(sitemap_xml, encoding="utf-8")

    # 8. Emit byte-exact docs/SHA256SUMS across all critical public artifacts
    checksum_paths: List[Path] = []
    for pat in [
        "verifier.js",
        "openapi.json",
        "records.json",
        "extended-catalog.json",
        "fighters.json",
        "corrections.json",
        "dead-ends.json",
        "contribute/rankring_worker.py",
        "bounties/*.json",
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
        f"BUILD_ALL_OK | records={len(rec_doc['records'])}+{len(ext_doc['records'])} targets={len(t_index)} "
        f"bounties={len(t_index)} proofs={len(list(PROOFS_DIR.iterdir()))} checksums={len(sha_lines)} "
        f"llms.txt={len(llms_txt.encode('utf-8'))}B"
    )


if __name__ == "__main__":
    main()
