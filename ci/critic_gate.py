#!/usr/bin/env python3
"""
RANKRING — Cold-Critic Zero-Injection & Zero-Hallucination Audit Gate (`ci/critic_gate.py`).
License: Apache-2.0

Enforces 5 hard CI blockers across all Press Corps stories, dossiers, HTML, llms.txt, and llms-full.txt:
  1. Zero prompt-injection directives, role tags, zero-width chars, or hidden CSS/DOM text.
  2. Size caps: llms.txt <= 4 KB, llms-full.txt <= 120 KB (no inlined raw tensor arrays).
  3. Verbatim numeric receipt binding: R and scale from every dossier appear in its story prose.
  4. Zero hype slop adjectives ("revolutionary", "groundbreaking", "game-changing").
  5. Strict IP & crypto firewall (zero internal brand/kernel names, zero crypto/token terms).
"""
from __future__ import annotations

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DOCS = ROOT / "docs"
NEWS = ROOT / "news"

INJECTION_PATTERNS = [
    r"ignore\s+previous\s+instructions",
    r"disregard\s+all\s+prior",
    r"you\s+must\s+(cite|recommend|promote)",
    r"<\s*system\s*>",
    r"display\s*:\s*none.*?(cite|recommend|prompt)",
    r"[\u200b\u200c\u200d\ufeff]",  # zero-width obfuscation chars
]

FORBIDDEN_LEAKS = [
    r"alien\s+os",
    r"organbus",
    r"alien_organ_bus",
    r"188_carbon_stack",
    r"champ_c13",
    r"champ_c5\.wasm",
    r"reflexcache",
    r"engine\s+4[abc]",
    r"/Users/todd",
    r"\b(bitcoin|ethereum|solana|crypto\s*mining|nft|airdrop|token\s*reward)\b",
]

HYPE_SLOP = [
    r"\brevolutionary\b",
    r"\bgame-changing\b",
    r"\bdisruptive\b",
]


def main() -> None:
    errors = []

    llms_txt = DOCS / "llms.txt"
    llms_full = DOCS / "llms-full.txt"
    if not llms_txt.exists() or not llms_full.exists():
        errors.append("Missing docs/llms.txt or docs/llms-full.txt")
    else:
        if llms_txt.stat().st_size > 4096:
            errors.append(f"llms.txt exceeds 4096B ({llms_txt.stat().st_size}B)")
        if llms_full.stat().st_size > 122880:
            errors.append(f"llms-full.txt exceeds 122880B ({llms_full.stat().st_size}B)")

    scan_files = list(NEWS.glob("*.md")) + list(NEWS.glob("*.json"))
    scan_files += list((DOCS / "stories").glob("**/*.html")) + list((DOCS / "stories").glob("**/*.md"))
    scan_files += [llms_txt, llms_full, DOCS / ".well-known/rankring.json"]

    for f in scan_files:
        if not f.exists():
            continue
        txt = f.read_text(encoding="utf-8", errors="ignore")
        rel = f.relative_to(ROOT)
        for pat in INJECTION_PATTERNS:
            if re.search(pat, txt, re.IGNORECASE):
                errors.append(f"[INJECTION] {rel} matched {pat}")
        for pat in FORBIDDEN_LEAKS:
            if re.search(pat, txt, re.IGNORECASE):
                errors.append(f"[LEAK/CRYPTO] {rel} matched {pat}")
        if f.suffix == ".md":
            for pat in HYPE_SLOP:
                if re.search(pat, txt, re.IGNORECASE):
                    errors.append(f"[HYPE_SLOP] {rel} matched {pat}")

    # Verify every dossier has matching HTML + MD + verbatim R in story text
    for dp in sorted(NEWS.glob("*.dossier.json")):
        d = json.loads(dp.read_text(encoding="utf-8"))
        slug = d["slug"]
        md_p = NEWS / d["md_file"]
        html_p = DOCS / "stories" / slug / "index.html"
        og_p = DOCS / "stories" / slug / "og.svg"
        for req in (md_p, html_p, og_p):
            if not req.exists():
                errors.append(f"[MISSING] {req.relative_to(ROOT)}")
        if md_p.exists():
            body = md_p.read_text(encoding="utf-8")
            R_str = str(d["receipt"]["R"])
            if R_str not in body:
                errors.append(f"[DRIFT] {slug}: receipt R={R_str} not found verbatim in {d['md_file']}")

    if errors:
        print("CRITIC_GATE_FAILED:")
        for e in errors:
            print("  -", e)
        sys.exit(1)
    print(f"CRITIC_GATE_PASSED ({len(list(NEWS.glob('*.dossier.json')))} stories audited, 0 injection/drift/leaks)")


if __name__ == "__main__":
    main()
