#!/usr/bin/env python3
"""
RANKRING — Independent Arbitrary-Precision Python Exact Tensor Equality Verifier.
License: Apache-2.0

Normative equation (see VERIFICATION_SPEC.md):
  sum_{r=0}^{R-1} U[r*d0 + i] * V[r*d1 + j] * W[r*d2 + k] == scale * T[(k*d0 + i)*d1 + j]

Exit codes:
  0 = exact match (errs == 0)
  1 = algebraic mismatch (errs > 0)
  2 = malformed input / schema / type error
  3 = invalid scale (<= 0) or ring_validity/track contradiction
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

INT_RE = re.compile(r"^-?(?:0|[1-9][0-9]*)$")
MAX_ENTRIES = 2_000_000
MAX_BIT_LEN = 4096


def derive_ring_validity(scale: int) -> Tuple[bool, str, str]:
    """Derive exact (valid, track, ring_validity) strictly from positive integer scale."""
    if not isinstance(scale, int) or isinstance(scale, bool) or scale <= 0:
        return (False, "invalid", "invalid")
    if scale == 1:
        return (True, "R_Z_hardware", "all_unital_rings_incl_char2")
    if (scale & (scale - 1)) == 0:
        return (True, "R_Q_algebraic", "Z[1/2]")
    return (True, "R_Q_algebraic", f"Z[1/{scale}]")


def parse_strict_int(val: Any, label: str = "value") -> int:
    """Parse exact integer from JSON int or canonical base-10 string; reject bool/float."""
    if isinstance(val, bool):
        raise TypeError(f"Boolean not allowed for {label}")
    if isinstance(val, int):
        if val.bit_length() > MAX_BIT_LEN:
            raise ValueError(f"{label} exceeds bit-length safety cap ({MAX_BIT_LEN} bits)")
        return val
    if isinstance(val, str) and INT_RE.match(val):
        n = int(val)
        if n.bit_length() > MAX_BIT_LEN:
            raise ValueError(f"{label} exceeds bit-length safety cap ({MAX_BIT_LEN} bits)")
        return n
    raise TypeError(f"Non-integer value for {label}: {val!r}")


def normalize_target_tensor(target: Dict[str, Any]) -> Tuple[int, int, int, List[int]]:
    """Expand dense T or sparse COO triples [[i,j,k,val], ...] into flat integer T."""
    dims = target.get("dims")
    if not isinstance(dims, list) or len(dims) != 3:
        raise ValueError("Target must provide dims: [d0, d1, d2]")
    d0 = parse_strict_int(dims[0], "dims[0]")
    d1 = parse_strict_int(dims[1], "dims[1]")
    d2 = parse_strict_int(dims[2], "dims[2]")
    if d0 <= 0 or d1 <= 0 or d2 <= 0 or max(d0, d1, d2) > 1024:
        raise ValueError(f"Invalid dims: {dims}")
    total = d0 * d1 * d2
    if "T" in target and target["T"] is not None:
        raw_T = target["T"]
        if not isinstance(raw_T, list) or len(raw_T) != total:
            raise ValueError(f"Target T length mismatch: expected {total}")
        return d0, d1, d2, [parse_strict_int(x, f"T[{idx}]") for idx, x in enumerate(raw_T)]
    if "triples" in target and target["triples"] is not None:
        T = [0] * total
        seen = set()
        for t_idx, row in enumerate(target["triples"]):
            if not isinstance(row, list) or len(row) != 4:
                raise ValueError(f"Malformed triple at index {t_idx}")
            ii = parse_strict_int(row[0], f"triples[{t_idx}][0]")
            jj = parse_strict_int(row[1], f"triples[{t_idx}][1]")
            kk = parse_strict_int(row[2], f"triples[{t_idx}][2]")
            vv = parse_strict_int(row[3], f"triples[{t_idx}][3]")
            if not (0 <= ii < d0 and 0 <= jj < d1 and 0 <= kk < d2):
                raise ValueError(f"Triple out of bounds at index {t_idx}")
            flat = (kk * d0 + ii) * d1 + jj
            if flat in seen:
                raise ValueError(f"Duplicate COO triple ({ii},{jj},{kk})")
            seen.add(flat)
            T[flat] = vv
        return d0, d1, d2, T
    raise ValueError("Target must provide dense T or sparse triples")


def verify_flat_exact_int(
    dims: Sequence[int],
    scale: int,
    T: Sequence[int],
    R: int,
    U: Sequence[int],
    V: Sequence[int],
    W: Sequence[int],
    mod_p: int = 0,
) -> Tuple[bool, int, int, int]:
    """Return (ok, errors, max_abs, nnz) using native arbitrary-precision Python ints."""
    n1, n2, n3 = int(dims[0]), int(dims[1]), int(dims[2])
    if scale <= 0 or R < 1 or len(U) != R * n1 or len(V) != R * n2 or len(W) != R * n3:
        return (False, n1 * n2 * n3, 0, 0)

    max_abs = 0
    nnz = 0
    for arr in (U, V, W):
        for x in arr:
            if not isinstance(x, int) or isinstance(x, bool):
                return (False, n1 * n2 * n3, 0, 0)
            ax = abs(x)
            if ax:
                nnz += 1
                if ax > max_abs:
                    max_abs = ax

    errs = 0
    for k in range(n3):
        for i in range(n1):
            for j in range(n2):
                s = 0
                for r in range(R):
                    u = U[r * n1 + i]
                    if u:
                        v = V[r * n2 + j]
                        if v:
                            w = W[r * n3 + k]
                            if w:
                                s += u * v * w
                want = scale * T[(k * n1 + i) * n2 + j]
                if mod_p > 0:
                    if (s % mod_p) != (want % mod_p):
                        errs += 1
                elif s != want:
                    errs += 1
    return (errs == 0, errs, max_abs, nnz)


def verify_witness_dict(
    target: Dict[str, Any],
    witness: Dict[str, Any],
    *,
    mode: Optional[str] = None,
    mod_p: int = 0,
    require_target_scale: bool = False,
) -> Dict[str, Any]:
    """Full normative verification returning a structured verdict dict + exitCode."""
    eff_mode = mode or (witness.get("mode") if isinstance(witness, dict) else None) or "z"
    eff_mod = int(mod_p or (witness.get("modP", 3) if eff_mode == "fp" and isinstance(witness, dict) else 0))

    try:
        d0, d1, d2, T = normalize_target_tensor(target)
        if not isinstance(witness, dict):
            return {"ok": False, "exitCode": 2, "error": "Witness must be a JSON object"}

        if "dims" in witness and witness["dims"] is not None:
            wdims = witness["dims"]
            if not isinstance(wdims, list) or len(wdims) != 3 or [parse_strict_int(x) for x in wdims] != [d0, d1, d2]:
                return {"ok": False, "exitCode": 2, "error": f"Witness dims {wdims} != target dims {[d0, d1, d2]}"}

        raw_scale = witness["scale"] if "scale" in witness and witness["scale"] is not None else target.get("scale", 1)
        scale = parse_strict_int(raw_scale, "scale")
        valid_ring, track, ring_val = derive_ring_validity(scale)
        if not valid_ring:
            return {"ok": False, "exitCode": 3, "error": f"Invalid non-positive scale: {scale}"}

        if witness.get("ring_validity") and witness["ring_validity"] != ring_val:
            return {
                "ok": False,
                "exitCode": 3,
                "error": f"Declared ring_validity '{witness['ring_validity']}' contradicts scale={scale} ('{ring_val}')",
            }
        if witness.get("track") and witness["track"] != track:
            return {
                "ok": False,
                "exitCode": 3,
                "error": f"Declared track '{witness['track']}' contradicts scale={scale} ('{track}')",
            }
        if require_target_scale and eff_mode == "z" and "scale" in target:
            t_scale = parse_strict_int(target["scale"], "target.scale")
            if scale != t_scale:
                return {
                    "ok": False,
                    "exitCode": 3,
                    "error": f"Witness scale={scale} does not match required target scale={t_scale}",
                }

        raw_R = witness["R"] if "R" in witness and witness["R"] is not None else witness.get("rank")
        R = parse_strict_int(raw_R, "R")
        if R < 1 or R > 4096:
            return {"ok": False, "exitCode": 2, "error": f"Invalid rank R={R}"}

        U_raw, V_raw, W_raw = witness.get("U"), witness.get("V"), witness.get("W")
        if not (isinstance(U_raw, list) and isinstance(V_raw, list) and isinstance(W_raw, list)):
            return {"ok": False, "exitCode": 2, "error": "Witness must provide flat arrays U, V, W"}
        if len(U_raw) != R * d0 or len(V_raw) != R * d1 or len(W_raw) != R * d2:
            return {
                "ok": False,
                "exitCode": 2,
                "error": f"Array length mismatch: got ({len(U_raw)},{len(V_raw)},{len(W_raw)}), expected ({R*d0},{R*d1},{R*d2})",
            }
        if len(U_raw) + len(V_raw) + len(W_raw) > MAX_ENTRIES:
            return {"ok": False, "exitCode": 2, "error": "Witness exceeds safety entry cap"}

        U = [parse_strict_int(x, f"U[{i}]") for i, x in enumerate(U_raw)]
        V = [parse_strict_int(x, f"V[{i}]") for i, x in enumerate(V_raw)]
        W = [parse_strict_int(x, f"W[{i}]") for i, x in enumerate(W_raw)]

        nnz = 0
        max_abs = 0
        for arr in (U, V, W):
            for x in arr:
                ax = abs(x)
                if ax:
                    nnz += 1
                    if ax > max_abs:
                        max_abs = ax

        errs = 0
        first_mismatch = None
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
                    want = scale * T[(k * d0 + i) * d1 + j]
                    eq = ((acc % eff_mod) == (want % eff_mod)) if eff_mod > 0 else (acc == want)
                    if not eq:
                        errs += 1
                        if first_mismatch is None:
                            first_mismatch = {
                                "i": i,
                                "j": j,
                                "k": k,
                                "got": str(acc),
                                "expected": str(want),
                                "delta": str(want - acc),
                            }

        ok = errs == 0
        return {
            "ok": ok,
            "exitCode": 0 if ok else 1,
            "targetId": target.get("id") or witness.get("targetId") or "unknown",
            "dims": [d0, d1, d2],
            "R": R,
            "scale": str(scale),
            "mode": eff_mode,
            "track": track,
            "ring_validity": ring_val,
            "errs": errs,
            "checked": d0 * d1 * d2,
            "nnz": nnz,
            "maxAbs": str(max_abs),
            "firstMismatch": first_mismatch,
        }
    except Exception as exc:
        return {"ok": False, "exitCode": 2, "error": str(exc)}


def load_target_from_path(target_path: Path, target_id: Optional[str] = None) -> Dict[str, Any]:
    data = json.loads(target_path.read_text(encoding="utf-8"))
    if "targets" in data and isinstance(data["targets"], list):
        by_id = {t["id"]: t for t in data["targets"]}
        if not target_id or target_id not in by_id:
            raise KeyError(f"Target '{target_id}' not found in {target_path}")
        return by_id[target_id]
    return data


def main() -> None:
    ap = argparse.ArgumentParser(description="Verify an RANKRING witness over exact arbitrary-precision integers.")
    ap.add_argument("target_file", help="Path to docs/targets.json or single docs/targets/<id>.json")
    ap.add_argument("witness_file", help="Path to witness JSON file")
    ap.add_argument("--target", default="", help="Override target ID if target_file is a bundle")
    ap.add_argument("--mode", choices=["z", "fp"], default="", help="Override mode (default: witness.mode or z)")
    ap.add_argument("--require-target-scale", action="store_true", help="Fail with exit 3 if witness.scale != target.scale")
    ap.add_argument("--json", dest="as_json", action="store_true", help="Emit strict machine-readable JSON verdict")
    args = ap.parse_args()

    try:
        wit = json.loads(Path(args.witness_file).read_text(encoding="utf-8"))
        tid = args.target or (wit.get("targetId") if isinstance(wit, dict) else None)
        target = load_target_from_path(Path(args.target_file), tid)
    except Exception as exc:
        res = {"ok": False, "exitCode": 2, "error": str(exc)}
        if args.as_json:
            print(json.dumps(res))
        else:
            print(f"ERROR: {exc}", file=sys.stderr)
        sys.exit(2)

    res = verify_witness_dict(
        target,
        wit,
        mode=args.mode or None,
        require_target_scale=args.require_target_scale,
    )
    if args.as_json:
        print(json.dumps(res))
    else:
        if "error" in res:
            print(f"INVALID (exit={res['exitCode']}): {res['error']}")
        else:
            bar = target.get("world_record", "?")
            print(
                f"target={res['targetId']} R={res['R']} (bar={bar}) scale={res['scale']} "
                f"ring={res['ring_validity']} exact={res['ok']} errs={res['errs']} "
                f"max|c|={res['maxAbs']} nnz={res['nnz']}"
            )
    sys.exit(int(res["exitCode"]))


if __name__ == "__main__":
    main()
