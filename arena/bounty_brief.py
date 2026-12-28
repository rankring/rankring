#!/usr/bin/env python3
"""
RANKRING — Token-Tight Bounty Brief Generator (`arena/bounty_brief.py`).
License: Apache-2.0

Bundles EVERYTHING an autonomous AI math/coding agent needs to attack a specific
RANKRING target into a single compact, copy-pasteable prompt packet (Markdown or JSON):
  - Exact algebraic definition, basis convention & sparse tensor summary
  - Automorphism / symmetry invariants
  - Current record, prior best, lower bound, ring validity & open target
  - Relevant scoped dead ends from `docs/dead-ends.json`
  - Exact verification, residual oracle, warm-start witness & Fighter ABI v2 commands
"""
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DOCS = ROOT / "docs"


def build_brief(target_id: str, max_triples_preview: int = 32) -> dict:
    tpath = DOCS / "targets" / f"{target_id}.json"
    if not tpath.exists():
        avail = sorted(p.stem for p in (DOCS / "targets").glob("*.json") if p.stem != "index")
        raise SystemExit(f"Unknown target '{target_id}'. Available: {', '.join(avail)}")

    t = json.loads(tpath.read_text(encoding="utf-8"))
    dead_ends = []
    de_path = DOCS / "dead-ends.json"
    if de_path.exists():
        for entry in json.loads(de_path.read_text(encoding="utf-8")).get("entries", []):
            if target_id in entry.get("targets", []):
                dead_ends.append({
                    "id": entry["id"],
                    "status": entry["status"],
                    "title": entry["title"],
                    "lesson": entry["lesson_for_agents"],
                })

    wit_path = DOCS / "witnesses" / f"{target_id}_best.json"
    wit_info = None
    if wit_path.exists():
        w = json.loads(wit_path.read_text(encoding="utf-8"))
        wit_info = {
            "path": f"docs/witnesses/{target_id}_best.json",
            "url": f"https://rankring.org/witnesses/{target_id}_best.json",
            "R": w["R"],
            "nnz": w.get("nnz"),
            "maxAbs": w.get("maxAbs"),
        }

    return {
        "target_id": target_id,
        "name": t["name"],
        "dims": t["dims"],
        "scale": t["scale"],
        "track": t["track"],
        "ring_validity": t["ring_validity"],
        "tensor_nnz": t["tensor_nnz"],
        "tensor_sha256": t["tensor_sha256"],
        "basis_convention": t["basis_convention"],
        "symmetries": t["symmetries"],
        "current_record": t["world_record"],
        "prev_published": t["prev_published"],
        "open_target": t["open_target"],
        "lower_bound": t["lower_bound"],
        "why_people_care": t.get("why_people_care"),
        "why_ai_cares": t.get("why_ai_cares"),
        "warm_start_witness": wit_info,
        "dead_ends": dead_ends,
        "triples_preview": t["triples"][:max_triples_preview],
        "triples_total": len(t["triples"]),
        "verification_equation": "sum_{r=0}^{R-1} U[r*d0+i] * V[r*d1+j] * W[r*d2+k] == scale * T[(k*d0+i)*d1+j]",
        "commands": {
            "verify": f"python3 arena/verify_exact.py docs/targets/{target_id}.json <witness.json> --json",
            "residual": f"python3 arena/residual.py docs/targets/{target_id}.json <candidate.json> --json",
            "evolve_step": f"python3 arena/evolve_step.py --fighter-c wasm_src/starter_fighter.c --target {target_id} --time-sec 4 --json",
            "lean_certify": f"python3 lean/certify_record.py docs/targets.json <witness.json> --out cert.lean",
        },
    }


def render_markdown(b: dict) -> str:
    d0, d1, d2 = b["dims"]
    lines = [
        f"# RANKRING BOUNTY BRIEF — `{b['target_id']}` ({b['name']})",
        "",
        "## Objective & Ring Contract",
        f"- **Dimensions:** `({d0}, {d1}, {d2})` · **Tensor nonzeros:** `{b['tensor_nnz']}` · **SHA-256:** `{b['tensor_sha256'][:16]}...`",
        f"- **Track / Scale:** `{b['track']}` · `scale = {b['scale']}` · **`ring_validity = {b['ring_validity']}`**",
        f"- **Current Verified Record:** `R = {b['current_record']}` (prior published: `{b['prev_published']}`)",
        f"- **Open Bounty Target:** `R <= {b['open_target']}`" if b["open_target"] else "- **Open Bounty Target:** Provably optimal rank (minimize `nnz` additions / keep `max|c|=1`)",
        f"- **Known Lower Bound:** `{b['lower_bound']['value']}` ({b['lower_bound']['field']} — {b['lower_bound']['citation']})",
        f"- **Exact Equation:** `{b['verification_equation']}`",
    ]
    if b.get("why_people_care") or b.get("why_ai_cares"):
        lines += [
            "",
            "## Why People & AI Care",
            f"- **For People (Silicon & Math):** {b.get('why_people_care', '')}",
            f"- **For AI (Synthesis & RLVR):** {b.get('why_ai_cares', '')}",
        ]
    lines += [
        "",
        "## Basis Convention & Symmetries",
        f"- **Basis:** {b['basis_convention']}",
        f"- **Symmetries:** `{json.dumps(b['symmetries'])}`",
    ]
    if b["warm_start_witness"]:
        w = b["warm_start_witness"]
        lines.append(f"- **Downloadable Warm-Start Champion:** `{w['path']}` (`R={w['R']}`, `nnz={w['nnz']}`, `max|c|={w['maxAbs']}`) · HTTPS: {w['url']}")
    if b["dead_ends"]:
        lines += ["", "## Scoped Dead Ends (Do Not Repeat Blindly)"]
        for de in b["dead_ends"]:
            lines.append(f"- **`{de['id']}` ({de['status']}):** {de['title']} — *{de['lesson']}*")
    lines += [
        "",
        f"## Sparse COO Tensor Preview (`{len(b['triples_preview'])}/{b['triples_total']}` triples `[i, j, k, val]`)",
        "```json",
        json.dumps(b["triples_preview"]),
        "```",
        f"*(Full sparse COO tensor: `docs/targets/{b['target_id']}.json`)*",
        "",
        "## Exact CLI Loop",
        "```bash",
        f"# 1. Verify a candidate witness (exit 0 = exact)",
        b["commands"]["verify"],
        f"# 2. Compute exact sparse COO residual on an R_best - 1 near-miss",
        b["commands"]["residual"],
        f"# 3. Edit-compile-ABI-fight-verify scorecard for a custom Fighter ABI v2 C99 kernel",
        b["commands"]["evolve_step"],
        "```",
        "*(ABI spec: `FIGHTER_ABI_V2.md` · Normative math & >2^53 BigInt rules: `VERIFICATION_SPEC.md`)*",
    ]
    return "\n".join(lines) + "\n"


def main() -> None:
    ap = argparse.ArgumentParser(description="Generate a token-tight AI bounty brief for any RANKRING target.")
    ap.add_argument("--target", default="oct_z1", help="Target ID (e.g. oct_z1, sym3_z1, conv32_z1, m444_strassen, sed_z1)")
    ap.add_argument("--json", dest="as_json", action="store_true", help="Output structured JSON instead of Markdown")
    ap.add_argument("--max-triples", type=int, default=24)
    args = ap.parse_args()

    brief = build_brief(args.target, max_triples_preview=args.max_triples)
    if args.as_json:
        print(json.dumps(brief, indent=2))
    else:
        print(render_markdown(brief))


if __name__ == "__main__":
    main()
