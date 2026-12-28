#!/usr/bin/env python3
"""
RANKRING — One-Shot LLM Edit → Compile → ABI Gate → Fight → Verify Harness (`arena/evolve_step.py`).
License: Apache-2.0

Designed for autonomous coding & math agents iterating on Fighter ABI v2 kernels:
  1. Compiles a candidate C99 fighter to fixed 4 MB SIMD128 WASM (or accepts prebuilt --wasm)
  2. Runs the strict Fighter ABI v2 sandbox compliance gate (`tests/verify_wasm_abi.mjs`)
  3. Runs timed exact bouts across 1+ seeds (optionally warm-starting from `--init-witness`)
  4. Independently verifies every returned witness over exact arbitrary-precision Python ints
  5. Emits ONE compact, machine-parseable JSON scorecard (plus optional `--save-witness`)

Exit codes:
  0 = compiled + ABI passed + exact verified (beat or tied target bar if `--require-record` not set)
  1 = witness algebraic verification failed
  2 = invalid arguments / input error
  4 = compile or ABI compliance failure
"""
from __future__ import annotations

import argparse
import hashlib
import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any, Dict

ROOT = Path(__file__).resolve().parent.parent
TARGETS_JSON = ROOT / "docs" / "targets.json"
ABI_GATE = ROOT / "tests" / "verify_wasm_abi.mjs"

sys.path.insert(0, str(ROOT / "arena"))
from run_arena import NODE_HARNESS, compile_fighter_c  # noqa: E402
from verify_exact import verify_witness_dict  # noqa: E402


def main() -> None:
    ap = argparse.ArgumentParser(description="One-shot edit-compile-ABI-fight-verify scorecard for LLM agents.")
    ap.add_argument("--fighter-c", default="", help="Path to Fighter ABI v2 C99 source file")
    ap.add_argument("--wasm", default="", help="Path to precompiled Fighter ABI v2 .wasm (alternative to --fighter-c)")
    ap.add_argument("--target", default="sym3_z1", help="Target ID from docs/targets.json")
    ap.add_argument("--mode", choices=["z", "fp"], default="z")
    ap.add_argument("--time-sec", type=float, default=3.0)
    ap.add_argument("--seeds", default="18601,18602", help="Comma-separated integer seeds")
    ap.add_argument("--init-witness", default="", help="Optional warm-start witness JSON (overrides target init_R/U/V/W)")
    ap.add_argument("--save-witness", default="", help="Optional path to write best verified witness JSON")
    ap.add_argument("--json", dest="as_json", action="store_true", help="Emit strict JSON scorecard")
    args = ap.parse_args()

    if not args.fighter_c and not args.wasm:
        args.wasm = str(ROOT / "docs" / "wasm" / "flip_basic_z_mobile.wasm")

    tmap = {t["id"]: t for t in json.loads(TARGETS_JSON.read_text(encoding="utf-8"))["targets"]}
    if args.target not in tmap:
        out = {"ok": False, "stage": "args", "error": f"Unknown target '{args.target}'"}
        print(json.dumps(out))
        sys.exit(2)
    target = dict(tmap[args.target])

    if args.init_witness:
        warm = json.loads(Path(args.init_witness).read_text(encoding="utf-8"))
        wcheck = verify_witness_dict(target, warm, mode=args.mode)
        if not wcheck["ok"]:
            out = {"ok": False, "stage": "init_witness", "error": "Warm-start witness failed exact check", "verdict": wcheck}
            print(json.dumps(out))
            sys.exit(2)
        target["init_R"] = int(warm["R"])
        target["U"] = warm["U"]
        target["V"] = warm["V"]
        target["W"] = warm["W"]

    seeds = [int(s.strip()) for s in args.seeds.split(",") if s.strip()]
    node = shutil.which("node")
    if not node:
        print(json.dumps({"ok": False, "stage": "env", "error": "node not found in PATH"}))
        sys.exit(2)

    with tempfile.TemporaryDirectory() as td:
        tdir = Path(td)
        if args.fighter_c:
            wasm_path = tdir / "candidate.wasm"
            try:
                compile_fighter_c(Path(args.fighter_c), wasm_path)
            except Exception as exc:
                out = {"ok": False, "stage": "compile", "error": str(exc)}
                print(json.dumps(out, indent=2))
                sys.exit(4)
        else:
            wasm_path = Path(args.wasm).resolve()

        wasm_bytes = wasm_path.read_bytes()
        wasm_sha256 = hashlib.sha256(wasm_bytes).hexdigest()

        # Step 1: Mandatory Fighter ABI v2 Sandbox Gate
        abi_p = subprocess.run(
            [node, str(ABI_GATE), "--wasm", str(wasm_path), "--mode", args.mode, "--target", args.target, "--json"],
            capture_output=True,
            text=True,
        )
        if abi_p.returncode != 0:
            out = {
                "ok": False,
                "stage": "abi_gate",
                "wasm_sha256": wasm_sha256,
                "error": (abi_p.stdout or abi_p.stderr).strip()[:1000],
            }
            print(json.dumps(out, indent=2))
            sys.exit(4)

        # Step 2: Multi-seed timed bouts + exact Python verification
        harness_js = tdir / "harness.mjs"
        harness_js.write_text(NODE_HARNESS, encoding="utf-8")
        target_file = tdir / "target.json"
        target_file.write_text(json.dumps(target), encoding="utf-8")

        seed_runs = []
        best_run: Dict[str, Any] | None = None
        best_wit: Dict[str, Any] | None = None

        for sd in seeds:
            out_json = tdir / f"res_{sd}.json"
            p = subprocess.run(
                [node, str(harness_js), str(wasm_path), str(target_file), str(out_json), str(int(args.time_sec * 1000)), str(sd), args.mode],
                capture_output=True,
                text=True,
            )
            if p.returncode != 0:
                out = {"ok": False, "stage": "run", "seed": sd, "error": p.stderr.strip()[:500]}
                print(json.dumps(out, indent=2))
                sys.exit(4)
            res = json.loads(out_json.read_text(encoding="utf-8"))
            cand_wit = {
                "schema": "rankring-witness/v1",
                "targetId": target["id"],
                "dims": target["dims"],
                "scale": 1 if args.mode == "fp" else target["scale"],
                "R": int(res["R"]),
                "U": res["U"],
                "V": res["V"],
                "W": res["W"],
                "mode": args.mode,
                "seed": sd,
                "wasm_sha256": wasm_sha256,
            }
            verdict = verify_witness_dict(target, cand_wit, mode=args.mode)
            run_rec = {
                "seed": sd,
                "init_R": target["init_R"],
                "best_R": int(res["R"]),
                "drops": int(res["drops"]),
                "flips": int(res["flips"]),
                "flips_per_sec": round(float(res["flips_per_sec"]), 1),
                "exact_ok": verdict["ok"],
                "errs": verdict.get("errs"),
                "nnz": verdict.get("nnz"),
                "maxAbs": verdict.get("maxAbs"),
            }
            seed_runs.append(run_rec)
            if not verdict["ok"]:
                out = {"ok": False, "stage": "verify", "wasm_sha256": wasm_sha256, "runs": seed_runs, "verdict": verdict}
                print(json.dumps(out, indent=2))
                sys.exit(1)
            if best_run is None or (run_rec["best_R"], run_rec["nnz"]) < (best_run["best_R"], best_run["nnz"]):
                best_run = run_rec
                best_wit = {**cand_wit, "nnz": verdict["nnz"], "maxAbs": verdict["maxAbs"], "track": verdict["track"], "ring_validity": verdict["ring_validity"]}

        if args.save_witness and best_wit is not None:
            Path(args.save_witness).write_text(json.dumps(best_wit, indent=2) + "\n", encoding="utf-8")

        scorecard = {
            "ok": True,
            "stage": "complete",
            "targetId": target["id"],
            "mode": args.mode,
            "world_record": target["world_record"],
            "init_R": target["init_R"],
            "best_R": best_run["best_R"],
            "delta_vs_record": best_run["best_R"] - int(target["world_record"]),
            "beat_record": best_run["best_R"] < int(target["world_record"]),
            "best_nnz": best_run["nnz"],
            "best_maxAbs": best_run["maxAbs"],
            "mean_flips_per_sec": round(sum(r["flips_per_sec"] for r in seed_runs) / len(seed_runs), 1),
            "wasm_bytes": len(wasm_bytes),
            "wasm_sha256": wasm_sha256,
            "warm_started": bool(args.init_witness),
            "saved_witness": args.save_witness or None,
            "runs": seed_runs,
        }
        if args.as_json:
            print(json.dumps(scorecard, indent=2))
        else:
            print(
                f"EVOLVE_STEP_OK | target={scorecard['targetId']} R: {scorecard['init_R']}->{scorecard['best_R']} "
                f"(bar={scorecard['world_record']}, delta={scorecard['delta_vs_record']:+d}) "
                f"nnz={scorecard['best_nnz']} {scorecard['mean_flips_per_sec']:,.0f} flips/s wasm={scorecard['wasm_bytes']}B"
            )


if __name__ == "__main__":
    main()
