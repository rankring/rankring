#!/usr/bin/env python3
"""
RANKRING Gift #004 — Exact Anatomy & Flattening-Rank Obstruction Verifier for 16D Sedenions R = 107
License: Apache-2.0 (Code) / CC0-1.0 (Mathematical Findings)

Verifies three exact findings discovered with the 8-AI Council on `sed_z1_r107_ternary_witness.json`:
  1. All 4,096/4,096 entries of 16D Sedenions hold in pure ternary {-1, 0, +1} at R = 107, s = 1.
  2. Partitioning by Cayley-Dickson octonion halves (L = e0..e7, H = e8..e15) yields four 26-term
     quadrants (LLL=26, HLH=26, LHH=26, HHL+HHLH=22+4=26 -> 104) plus 3 scalar-pair (e0, e8)
     cross-quadrant ghost-annihilation bridge terms (r = 52, 54, 55 -> 104 + 3 = 107).
  3. Exact rational Gaussian elimination proves the 3-term bridge tensor T_{[52,54,55]} has
     matricization flattening ranks (mode-W, mode-U, mode-V) = (2, 3, 3) over Q, proving no
     2-term replacement exists without thawing the 104-term octonion quadrant core.
"""
from __future__ import annotations

import json
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent


def exact_matrix_rank_q(rows: list[list[int]]) -> int:
    """Exact rank over Q using arbitrary-precision Fractions (zero NumPy dependency)."""
    mat = [[Fraction(x) for x in row] for row in rows if any(x != 0 for x in row)]
    if not mat:
        return 0
    m, n = len(mat), len(mat[0])
    rank = 0
    for col in range(n):
        pivot = None
        for r in range(rank, m):
            if mat[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            continue
        mat[rank], mat[pivot] = mat[pivot], mat[rank]
        pv = mat[rank][col]
        for r in range(rank + 1, m):
            if mat[r][col] != 0:
                fac = mat[r][col] / pv
                for c in range(col, n):
                    mat[r][c] -= fac * mat[rank][c]
        rank += 1
    return rank


def selftest() -> None:
    wit = json.loads((ROOT / "docs/proofs/sed_z1_r107_ternary_witness.json").read_text(encoding="utf-8"))
    tgt = json.loads((ROOT / "docs/targets/sed_z1.json").read_text(encoding="utf-8"))
    U, V, W = wit["U"], wit["V"], wit["W"]
    T = tgt["T"]
    assert wit["R"] == 107 and wit["scale"] == 1
    assert set(U + V + W) <= {-1, 0, 1}

    # 1. Verify all 4,096 Sedenion entries
    for k in range(16):
        for i in range(16):
            for j in range(16):
                lhs = sum(U[16 * r + i] * V[16 * r + j] * W[16 * r + k] for r in range(107))
                assert lhs == T[(k * 16 + i) * 16 + j]

    # 2. Verify 4 x 26 + 3 = 107 Cayley-Dickson half census
    def htag(vec: list[int]) -> str:
        lo = any(vec[:8])
        hi = any(vec[8:])
        return "LH" if (lo and hi) else ("L" if lo else "H")

    counts: dict[tuple[str, str, str], list[int]] = {}
    for r in range(107):
        tag = (htag(U[16*r:16*r+16]), htag(V[16*r:16*r+16]), htag(W[16*r:16*r+16]))
        counts.setdefault(tag, []).append(r)

    assert len(counts[("L", "L", "L")]) == 26
    assert len(counts[("H", "L", "H")]) == 26
    assert len(counts[("L", "H", "H")]) == 26
    assert len(counts[("H", "H", "L")]) + len(counts[("H", "H", "LH")]) == 26
    bridge_3 = sorted(
        counts[("LH", "H", "H")] + counts[("LH", "L", "L")] + counts[("H", "LH", "LH")]
    )
    assert bridge_3 == [52, 54, 55]

    # 3. Exact Q-flattening ranks of the 3-term scalar bridge [52, 54, 55]
    sub = [[[0] * 16 for _ in range(16)] for _ in range(16)]  # [k][i][j]
    for r in bridge_3:
        for k in range(16):
            wk = W[16 * r + k]
            if wk == 0:
                continue
            for i in range(16):
                ui = U[16 * r + i]
                if ui == 0:
                    continue
                for j in range(16):
                    sub[k][i][j] += ui * V[16 * r + j] * wk

    flat_w = [[sub[k][i][j] for i in range(16) for j in range(16)] for k in range(16)]
    flat_u = [[sub[k][i][j] for k in range(16) for j in range(16)] for i in range(16)]
    flat_v = [[sub[k][i][j] for k in range(16) for i in range(16)] for j in range(16)]
    ranks = (exact_matrix_rank_q(flat_w), exact_matrix_rank_q(flat_u), exact_matrix_rank_q(flat_v))
    assert ranks == (2, 3, 3), f"Unexpected flattening ranks: {ranks}"
    print(f"SEDENIONS_107_BRIDGE_THEOREM_OK (4x26+3=107 verified, Q-flattening ranks={ranks} => 104-core rank-3 locked)")


if __name__ == "__main__":
    if "--selftest" in sys.argv or len(sys.argv) == 1:
        selftest()
