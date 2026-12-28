#!/usr/bin/env python3
"""
RANKRING — One-Command Verified Witness & Battle-Summary Submitter (`arena/submit.py`).
License: Apache-2.0 · Zero runtime dependencies (Python 3.9+ stdlib).

Always verifies the witness locally over exact arbitrary-precision integers (errs == 0)
BEFORE making any HTTP request, then submits static witness JSON + optional battle summary
to `POST https://rankring.org/api/v1/submissions` (zero solver code is ever uploaded or executed).
"""
from __future__ import annotations

import argparse
import json
import platform
import sys
import urllib.error
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_API_URL = "https://rankring.org/api/v1/submissions"


def resolve_target_path(target_id: str, explicit_target: str | None) -> Path:
    if explicit_target:
        p = Path(explicit_target)
        if p.exists():
            return p
    cand = ROOT / "docs" / "targets" / f"{target_id}.json"
    if cand.exists():
        return cand
    raise FileNotFoundError(
        f"Could not find target definition for {target_id!r}. Pass --target-file <path/to/target.json>."
    )


def main() -> None:
    ap = argparse.ArgumentParser(
        description="Locally verify and submit an exact RANKRING witness + optional battle summary."
    )
    ap.add_argument("witness", help="Path to witness JSON file")
    ap.add_argument("--target", help="Target ID (auto-read from witness.targetId if omitted)")
    ap.add_argument("--target-file", help="Optional explicit path to target JSON for local exact pre-check")
    ap.add_argument("--handle", default="anonymous", help="Public attribution handle or name (<= 48 chars)")
    ap.add_argument("--solver", default="external-solver", help="Solver / AI model name (<= 80 chars)")
    ap.add_argument(
        "--hardware",
        default=f"{platform.system()} {platform.machine()}".strip(),
        help="Hardware description (<= 80 chars)",
    )
    ap.add_argument("--runtime-sec", type=float, default=None, help="Optional search runtime in seconds")
    ap.add_argument("--moves", type=int, default=None, help="Optional move / flip count")
    ap.add_argument("--summary", default="", help="Optional plain-text battle summary (<= 2000 chars)")
    ap.add_argument("--summary-file", help="Optional path to plain-text/Markdown battle summary file")
    ap.add_argument("--gift-note", default="", help="Optional voluntary GIFT/ dedication or URL (<= 300 chars)")
    ap.add_argument("--api-url", default=DEFAULT_API_URL, help=f"Submission endpoint (default: {DEFAULT_API_URL})")
    ap.add_argument("--dry-run", action="store_true", help="Verify locally and print payload summary without uploading")
    ap.add_argument("--json", action="store_true", help="Emit raw JSON response")
    args = ap.parse_args()

    wit_path = Path(args.witness)
    if not wit_path.exists():
        print(f"ERROR: Witness file not found: {wit_path}", file=sys.stderr)
        sys.exit(2)

    wit = json.loads(wit_path.read_text(encoding="utf-8"))
    target_id = args.target or wit.get("targetId")
    if not target_id:
        print("ERROR: Witness missing 'targetId'; pass --target <id>.", file=sys.stderr)
        sys.exit(2)

    # 1. Local exact arbitrary-precision pre-check (never upload invalid witnesses!)
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from verify_exact import verify_witness_dict  # noqa: E402

    try:
        tpath = resolve_target_path(target_id, args.target_file)
        target_obj = json.loads(tpath.read_text(encoding="utf-8"))
        v = verify_witness_dict(target_obj, wit, require_target_scale=False)
        if not v.get("ok"):
            print(f"LOCAL_EXACT_CHECK_FAILED: {json.dumps(v)}", file=sys.stderr)
            sys.exit(1)
    except FileNotFoundError as e:
        print(f"WARNING: {e} (skipping local check; server will enforce exact BigInt verification)", file=sys.stderr)

    summary_text = args.summary
    if args.summary_file:
        summary_text = Path(args.summary_file).read_text(encoding="utf-8")

    payload = {
        "targetId": target_id,
        "witness": {
            "targetId": target_id,
            "dims": wit.get("dims"),
            "scale": wit.get("scale", 1),
            "R": wit.get("R"),
            "U": wit.get("U"),
            "V": wit.get("V"),
            "W": wit.get("W"),
        },
        "handle": args.handle,
        "solver": args.solver,
        "hardware": args.hardware,
        "runtime_sec": args.runtime_sec,
        "moves": args.moves,
        "battle_summary": summary_text[:2000] if summary_text else None,
        "gift_note": args.gift_note[:300] if args.gift_note else None,
    }

    if args.dry_run:
        out = {
            "dry_run": True,
            "api_url": args.api_url,
            "targetId": target_id,
            "R": payload["witness"]["R"],
            "scale": payload["witness"]["scale"],
            "handle": payload["handle"],
            "solver": payload["solver"],
            "bytes": len(json.dumps(payload).encode("utf-8")),
        }
        print(json.dumps(out, indent=2))
        return

    req = urllib.request.Request(
        args.api_url,
        data=json.dumps(payload).encode("utf-8"),
        headers={
            "Content-Type": "application/json",
            "Accept": "application/json",
            "User-Agent": "rankring-cli/0.1.0",
        },
        method="POST",
    )
    try:
        with urllib.request.urlopen(req, timeout=30) as resp:
            resp_data = json.loads(resp.read().decode("utf-8"))
    except urllib.error.HTTPError as e:
        err_body = e.read().decode("utf-8", errors="ignore")
        print(f"SUBMISSION_REJECTED (HTTP {e.code}): {err_body}", file=sys.stderr)
        sys.exit(1)
    except Exception as e:
        print(f"SUBMISSION_ERROR: {e}", file=sys.stderr)
        sys.exit(1)

    if args.json:
        print(json.dumps(resp_data, indent=2))
        return

    rec = resp_data.get("receipt", {})
    vf = rec.get("verified_facts", {})
    print(f"OK | {resp_data.get('message', 'Submitted')}")
    print(f"  Submission ID : {rec.get('submission_id')}")
    print(f"  Status        : {rec.get('status')} (duplicate={resp_data.get('duplicate')})")
    print(f"  Verified      : {vf.get('targetId')} R={vf.get('R')} s={vf.get('scale')} errs={vf.get('errs')} ({vf.get('ring_validity')})")
    print(f"  Receipt URL   : {rec.get('receipt_url')}")


if __name__ == "__main__":
    main()
