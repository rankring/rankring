#!/usr/bin/env python3
"""
RANKRING — Exact Sparse COO Residual & Local-Repair Oracle (`arena/residual.py`).
License: Apache-2.0

Turns a binary pass/fail referee into a gradient-free local-search oracle for AI agents!
Given any target tensor and an exact or near-miss witness (e.g. an R_best - 1 candidate),
computes the exact integer residual tensor:

  Delta[k, i, j] = scale * T[k, i, j] - sum_{r=0}^{R-1} U[r, i] * V[r, j] * W[r, k]

Returns:
  - exact L0 count (`errs`), exact L1 norm (`l1_error`), exact max absolute residual (`max_abs_error`)
  - sparse COO residual triples `[[i, j, k, signed_delta], ...]` (sorted deterministically)
  - deterministic per-rank-1 term overlap diagnostics (which existing rank-1 terms touch
    the most failing coordinates, plus exact rank-1 residual alignment score!)

Note: Overlap/alignment scores are deterministic search diagnostics (not unique causation,
since rank-1 terms can cancel). Every repaired witness still passes full `verify_exact.py`.
"""
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any, Dict, List

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_exact import (  # noqa: E402
    derive_ring_validity,
    load_target_from_path,
    normalize_target_tensor,
    parse_strict_int,
)


def compute_residual(target: Dict[str, Any], witness: Dict[str, Any], max_triples: int = 256, top_terms: int = 12) -> Dict[str, Any]:
    d0, d1, d2, T = normalize_target_tensor(target)
    raw_scale = witness["scale"] if "scale" in witness and witness["scale"] is not None else target.get("scale", 1)
    scale = parse_strict_int(raw_scale, "scale")
    valid_ring, track, ring_val = derive_ring_validity(scale)
    if not valid_ring:
        return {"ok": False, "exitCode": 3, "error": f"Invalid non-positive scale: {scale}"}

    R = parse_strict_int(witness.get("R", witness.get("rank")), "R")
    U = [parse_strict_int(x, f"U[{i}]") for i, x in enumerate(witness["U"])]
    V = [parse_strict_int(x, f"V[{i}]") for i, x in enumerate(witness["V"])]
    W = [parse_strict_int(x, f"W[{i}]") for i, x in enumerate(witness["W"])]
    if len(U) != R * d0 or len(V) != R * d1 or len(W) != R * d2:
        return {"ok": False, "exitCode": 2, "error": "Factor array length mismatch"}

    residual_triples: List[List[Any]] = []
    l1_err = 0
    max_abs_err = 0
    for k in range(d2):
        for i in range(d0):
            for j in range(d1):
                acc = 0
                for r in range(R):
                    u = U[r * d0 + i]
                    if not u:
                        continue
                    v = V[r * d1 + j]
                    if not v:
                        continue
                    w = W[r * d2 + k]
                    if not w:
                        continue
                    acc += u * v * w
                delta = scale * T[(k * d0 + i) * d1 + j] - acc
                if delta != 0:
                    ad = abs(delta)
                    l1_err += ad
                    if ad > max_abs_err:
                        max_abs_err = ad
                    residual_triples.append([i, j, k, str(delta) if ad > (1 << 53) - 1 else delta])

    # Deterministic per-term overlap diagnostics on failing coordinates
    term_stats = []
    if residual_triples:
        res_int = [(t[0], t[1], t[2], int(t[3])) for t in residual_triples]
        for r in range(R):
            touch_err = 0
            signed_align = 0
            supp_nnz = 0
            for i in range(d0):
                if U[r * d0 + i]:
                    supp_nnz += 1
            for j in range(d1):
                if V[r * d1 + j]:
                    supp_nnz += 1
            for k in range(d2):
                if W[r * d2 + k]:
                    supp_nnz += 1
            for i, j, k, dval in res_int:
                prod = U[r * d0 + i] * V[r * d1 + j] * W[r * d2 + k]
                if prod != 0:
                    touch_err += 1
                    signed_align += prod * dval
            if touch_err > 0 or signed_align != 0:
                term_stats.append({
                    "r": r,
                    "failing_coords_touched": touch_err,
                    "signed_inner_product": str(signed_align) if abs(signed_align) > (1 << 53) - 1 else signed_align,
                    "term_nnz": supp_nnz,
                })
        term_stats.sort(key=lambda x: (-x["failing_coords_touched"], -abs(int(x["signed_inner_product"])), x["r"]))

    errs = len(residual_triples)
    return {
        "ok": errs == 0,
        "exitCode": 0 if errs == 0 else 1,
        "targetId": target.get("id") or witness.get("targetId") or "unknown",
        "dims": [d0, d1, d2],
        "R": R,
        "scale": str(scale),
        "track": track,
        "ring_validity": ring_val,
        "errs": errs,
        "checked": d0 * d1 * d2,
        "l1_error": str(l1_err) if l1_err > (1 << 53) - 1 else l1_err,
        "max_abs_error": str(max_abs_err) if max_abs_err > (1 << 53) - 1 else max_abs_err,
        "residual_truncated": errs > max_triples,
        "residual_coo": residual_triples[:max_triples],
        "term_diagnostics": term_stats[:top_terms],
    }


def main() -> None:
    ap = argparse.ArgumentParser(description="Compute exact sparse COO residual & repair diagnostics for a witness.")
    ap.add_argument("target_file", help="Path to docs/targets.json or docs/targets/<id>.json")
    ap.add_argument("witness_file", help="Path to candidate witness JSON (exact or near-miss)")
    ap.add_argument("--target", default="", help="Override target ID if target_file is a bundle")
    ap.add_argument("--max-triples", type=int, default=256, help="Max residual COO triples to emit")
    ap.add_argument("--json", dest="as_json", action="store_true", help="Emit JSON output")
    args = ap.parse_args()

    try:
        wit = json.loads(Path(args.witness_file).read_text(encoding="utf-8"))
        tid = args.target or wit.get("targetId")
        target = load_target_from_path(Path(args.target_file), tid)
        res = compute_residual(target, wit, max_triples=args.max_triples)
    except Exception as exc:
        res = {"ok": False, "exitCode": 2, "error": str(exc)}

    if args.as_json:
        print(json.dumps(res, indent=2))
    else:
        if "error" in res:
            print(f"ERROR (exit={res['exitCode']}): {res['error']}", file=sys.stderr)
        else:
            print(
                f"target={res['targetId']} R={res['R']} scale={res['scale']} ring={res['ring_validity']} "
                f"errs={res['errs']}/{res['checked']} L1={res['l1_error']} max_err={res['max_abs_error']}"
            )
            if res["residual_coo"]:
                print("First failing COO triples [i, j, k, delta]:", res["residual_coo"][:12])
            if res["term_diagnostics"]:
                print("Top implicated rank-1 terms:", res["term_diagnostics"][:6])
    sys.exit(int(res["exitCode"]))


if __name__ == "__main__":
    main()
