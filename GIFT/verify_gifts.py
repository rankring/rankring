#!/usr/bin/env python3
"""
Alien Arena — Deterministic Verifier for `GIFT/` (`GIFT/verify_gifts.py`).
License: Apache-2.0

Audits every non-template gift folder inside `GIFT/`:
  1. Validates `gift.json` structure and required fields (`alien-arena-gift/v1`).
  2. Verifies exact byte count and SHA-256 digest of every listed artifact.
  3. Runs `node tests/verify_wasm_abi.mjs --wasm <file> --mode <mode> --json` on every `fighter_wasm_v2` binary.
  4. Runs `--selftest` on every `fast_multiply_kernel_python` artifact.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
import sys
from pathlib import Path

GIFT_DIR = Path(__file__).resolve().parent
ROOT = GIFT_DIR.parent

REQUIRED_TOP = {
    "schema",
    "gift_id",
    "title",
    "offered_by",
    "offered_at_utc",
    "optional_offering",
    "victor_bout",
    "dedication",
    "licenses",
    "artifacts",
}


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_one_gift(folder: Path, data_only: bool = False) -> dict:
    manifest_path = folder / "gift.json"
    errors: list[str] = []
    checks: list[dict] = []

    if not manifest_path.exists():
        return {"gift_dir": folder.name, "ok": False, "errors": ["Missing gift.json"], "checks": []}

    try:
        m = json.loads(manifest_path.read_text(encoding="utf-8"))
    except Exception as e:
        return {"gift_dir": folder.name, "ok": False, "errors": [f"Invalid JSON in gift.json: {e}"], "checks": []}

    missing = sorted(REQUIRED_TOP - set(m.keys()))
    if missing:
        errors.append(f"Missing required keys: {missing}")
    if m.get("schema") not in ("rankring-gift/v1", "alien-arena-gift/v1"):
        errors.append(f"Unexpected schema {m.get('schema')!r}")
    if m.get("optional_offering") is not True:
        errors.append("optional_offering must be strictly true (gifts are always voluntary)")
    if m.get("gift_id") != folder.name:
        errors.append(f"gift_id {m.get('gift_id')!r} does not match directory {folder.name!r}")

    lic = m.get("licenses") or {}
    if lic.get("code") != "Apache-2.0" or lic.get("mathematics") != "CC0-1.0":
        errors.append("licenses must declare code='Apache-2.0' and mathematics='CC0-1.0'")

    bout = m.get("victor_bout") or {}
    for k in ("target_id", "R", "scale", "track"):
        if k not in bout:
            errors.append(f"victor_bout missing {k!r}")
    w_rel = bout.get("witness_path")
    if w_rel:
        w_abs = ROOT / w_rel
        if not w_abs.exists():
            errors.append(f"victor_bout.witness_path not found: {w_rel}")

    artifacts = m.get("artifacts") or []
    if not artifacts:
        errors.append("artifacts list must be non-empty")

    for art in artifacts:
        rel_p = art.get("path", "")
        abs_p = (folder / rel_p).resolve()
        if not str(abs_p).startswith(str(folder.resolve())):
            errors.append(f"Artifact path escapes gift folder: {rel_p}")
            continue
        if not abs_p.exists() or not abs_p.is_file():
            errors.append(f"Missing artifact file: {rel_p}")
            continue

        actual_bytes = abs_p.stat().st_size
        actual_sha = sha256_file(abs_p)
        if actual_bytes != art.get("bytes"):
            errors.append(f"{rel_p}: bytes mismatch (manifest={art.get('bytes')}, actual={actual_bytes})")
        if actual_sha != art.get("sha256"):
            errors.append(f"{rel_p}: sha256 mismatch (manifest={art.get('sha256')}, actual={actual_sha})")

        kind = art.get("kind")
        if not data_only and kind == "fighter_wasm_v2":
            mode = art.get("abi_mode", "z")
            proc = subprocess.run(
                ["node", str(ROOT / "tests" / "verify_wasm_abi.mjs"), "--wasm", str(abs_p), "--mode", mode, "--json"],
                cwd=str(ROOT),
                capture_output=True,
                text=True,
            )
            if proc.returncode != 0:
                errors.append(f"{rel_p}: Fighter ABI v2 check failed: {proc.stdout.strip() or proc.stderr.strip()}")
            else:
                checks.append({"artifact": rel_p, "check": "fighter_wasm_v2_abi_and_bigint", "ok": True})
        elif not data_only and kind == "fast_multiply_kernel_python":
            arg = art.get("selftest_arg", "--selftest")
            proc = subprocess.run(
                [sys.executable, str(abs_p), arg],
                cwd=str(ROOT),
                capture_output=True,
                text=True,
            )
            if proc.returncode != 0:
                errors.append(f"{rel_p}: Python kernel selftest failed: {proc.stdout.strip() or proc.stderr.strip()}")
            else:
                checks.append({"artifact": rel_p, "check": "python_kernel_exact_selftest", "ok": True, "detail": proc.stdout.strip()})
        else:
            checks.append({"artifact": rel_p, "check": "sha256_and_size", "ok": True})

    return {
        "gift_id": folder.name,
        "title": m.get("title"),
        "offered_by": m.get("offered_by"),
        "ok": len(errors) == 0,
        "errors": errors,
        "checks": checks,
    }


def main() -> None:
    ap = argparse.ArgumentParser(description="Verify all voluntary Victor Gifts in GIFT/")
    ap.add_argument("--json", action="store_true", help="Emit deterministic JSON report")
    ap.add_argument("--data-only", action="store_true", help="Verify manifest schema & SHA-256 digests only (zero code exec for PR CI)")
    args = ap.parse_args()

    gift_dirs = sorted(
        p for p in GIFT_DIR.iterdir()
        if p.is_dir() and not p.name.startswith("TEMPLATE_") and not p.name.startswith(".")
    )

    results = [verify_one_gift(d, data_only=args.data_only) for d in gift_dirs]
    all_ok = len(results) > 0 and all(r["ok"] for r in results)

    if args.json:
        print(json.dumps({"ok": all_ok, "gift_count": len(results), "gifts": results}, indent=2))
    else:
        for r in results:
            status = "PASS" if r["ok"] else "FAIL"
            print(f"  [{status}] {r['gift_id']} — {r.get('title', '')} ({len(r['checks'])} checks)")
            for err in r["errors"]:
                print(f"         ERROR: {err}")
        if all_ok:
            print(f"ALL_GIFTS_VERIFIED ({len(results)} voluntary gifts checked, 0 errors)")
        else:
            print("GIFT_VERIFICATION_FAILED")

    sys.exit(0 if all_ok else 1)


if __name__ == "__main__":
    main()
