#!/usr/bin/env python3
"""
RANKRING — Cross-Referee Conformance Runner (Python vs Node/Browser BigInt JS).
License: Apache-2.0

Runs EVERY fixture in `tests/conformance_corpus/` through BOTH `arena/verify_exact.py`
and `tests/run_conformance.mjs` (which exercises `docs/verifier.js`) and asserts 100%
bit-identical `(ok, exitCode, errs, ring_validity)` agreement on every case!
"""
from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CORPUS_DIR = ROOT / "tests" / "conformance_corpus"
sys.path.insert(0, str(ROOT / "arena"))
from verify_exact import verify_witness_dict  # noqa: E402


def main() -> None:
    fixtures = sorted(CORPUS_DIR.glob("*.json"))
    if not fixtures:
        raise SystemExit("No fixtures found in tests/conformance_corpus/. Run tests/build_conformance_corpus.py first.")

    # Run Node/Browser JS verifier across the entire corpus
    p = subprocess.run(["node", str(ROOT / "tests" / "run_conformance.mjs"), "--json"], capture_output=True, text=True)
    if p.returncode != 0:
        print(p.stdout)
        print(p.stderr, file=sys.stderr)
        raise SystemExit(f"JS conformance runner failed (exit {p.returncode})")
    js_results = {row["name"]: row for row in json.loads(p.stdout)["results"]}

    failures = []
    for fpath in fixtures:
        fx = json.loads(fpath.read_text(encoding="utf-8"))
        name = fx["name"]
        exp = fx["expected"]
        py_res = verify_witness_dict(fx["target"], fx["witness"])
        js_res = js_results[name]

        # 1. Check Python vs expected
        if py_res["ok"] != exp["ok"] or py_res["exitCode"] != exp["exitCode"]:
            failures.append(f"{name}: Python mismatch got=({py_res['ok']},{py_res['exitCode']}) exp={exp}")
        if "errs" in exp and py_res.get("errs") != exp["errs"]:
            failures.append(f"{name}: Python errs={py_res.get('errs')} != exp {exp['errs']}")
        if "ring_validity" in exp and py_res.get("ring_validity") != exp["ring_validity"]:
            failures.append(f"{name}: Python ring={py_res.get('ring_validity')} != exp {exp['ring_validity']}")

        # 2. Check Python === JS verbatim agreement
        for key in ("ok", "exitCode", "errs", "ring_validity", "track"):
            if py_res.get(key) != js_res.get(key):
                failures.append(f"{name}: CROSS-REFEREE DRIFT on '{key}': py={py_res.get(key)!r} vs js={js_res.get(key)!r}")

        print(f"  [AGREE] {name:40s} ok={str(py_res['ok']):5s} exit={py_res['exitCode']} errs={py_res.get('errs')} ring={py_res.get('ring_validity')}")

    if failures:
        print("\nCONFORMANCE_FAILED:")
        for fl in failures:
            print("  -", fl)
        sys.exit(1)
    print(f"CROSS_REFEREE_CONFORMANCE_PASSED ({len(fixtures)}/{len(fixtures)} fixtures identical in Python & JS BigInt)")


if __name__ == "__main__":
    main()
