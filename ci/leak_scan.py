#!/usr/bin/env python3
"""
RANKRING — Public Repository Security & IP Firewall Scanner (`ci/leak_scan.py`).
License: Apache-2.0

Scans all public repo files (excluding explicitly private launch checklists) and
must print `ZERO_LEAKS_FOUND` with exit code 0 before any git push.
"""
from __future__ import annotations

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PRIVATE_SKIP = {
    "GITHUB_SECURITY_LAUNCH_CHECKLIST.md",
    "PRIVATE_X_LAUNCH_PLAYBOOK.md",
    "ci/leak_scan.py",
    "ci/critic_gate.py",
}

DENY_PATTERNS = [
    (r"/Users/todd", "Local absolute username path"),
    (r"AIza[0-9A-Za-z\-_]{35}", "Google API key pattern"),
    (r"sk-[A-Za-z0-9]{20,}", "Secret API key pattern"),
    (r"ghp_[A-Za-z0-9]{30,}", "GitHub PAT pattern"),
    (r"alien\s+os", "Private internal project name"),
    (r"organbus|alien_organ_bus", "Private OrganBus internal name"),
    (r"188_carbon_stack|187_autonomous_kernel|191_corpus_math|192_certified|193_unified|194_operad", "Private internal experiment directory"),
    (r"champ_c5\.wasm|champ_c13", "Private evolved WASM/champion reference"),
    (r"tdfine@gmail\.com|013273-07D1CD|llm-test-431822|alien-os-vault", "Private GCP account/project ID"),
    (r"\b(bitcoin|ethereum|solana|monero|crypto\s*mining|proof-of-work\s+coin)\b", "Forbidden crypto reference"),
]

TEXT_EXTS = {".md", ".html", ".js", ".mjs", ".css", ".json", ".py", ".c", ".h", ".sh", ".yml", ".yaml", ".xml", ".txt", ".svg", ".lean", ".webmanifest"}


def main() -> None:
    leaks = []
    scanned = 0
    for p in sorted(ROOT.rglob("*")):
        if not p.is_file() or ".git" in p.parts:
            continue
        rel = str(p.relative_to(ROOT))
        if rel in PRIVATE_SKIP or p.name in PRIVATE_SKIP:
            continue
        if p.suffix.lower() not in TEXT_EXTS and p.name not in {"LICENSE", "NOTICE"}:
            continue
        scanned += 1
        txt = p.read_text(encoding="utf-8", errors="ignore")
        for pat, desc in DENY_PATTERNS:
            m = re.search(pat, txt, re.IGNORECASE)
            if m:
                leaks.append(f"{rel}: {desc} -> {m.group(0)!r}")
    if leaks:
        print(f"LEAKS_DETECTED ({len(leaks)}):")
        for l in leaks:
            print("  -", l)
        sys.exit(1)
    print(f"ZERO_LEAKS_FOUND (scanned {scanned} public files)")


if __name__ == "__main__":
    main()
