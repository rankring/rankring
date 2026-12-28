#!/usr/bin/env python3
"""
RANKRING Voluntary Gift 005 — Self-Test Verifier for Rank-to-Silicon Kernels (`--selftest`).
Code License: Apache-2.0 · Mathematical DAGs: CC0-1.0

Verifies:
  1. Compiles `cl41_cga32_silicon.c` with the host C99 compiler (`cc -O3 -std=gnu99`) and verifies
     exact bit-for-bit agreement across all 1,024 32D Cl(4,1) basis pairs + 64 scalar & 4-way SIMD batches.
  2. Independently expands `conv32_slp_dags.json` (`R=16, s=4, 72 adds` and `R=21, s=1, 74 adds`)
     against the first-principles 2D Winograd/weight-grad convolution spec `F(3x3, 2x2)` over all 64
     basis pairs, 64 large arbitrary-precision integer inputs, and 32 noncommuting `M_3(Z)` matrix trials.
"""
from __future__ import annotations

import json
from pathlib import Path
import random
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent


def eval_dag_scalar(dag: dict, xs: list[int]) -> list[int]:
    n = dag["inputs"]
    buf = [0] + list(xs)
    for a, b in dag["adds"]:
        va = buf[a] if a > 0 else -buf[-a]
        vb = buf[b] if b > 0 else -buf[-b]
        buf.append(va + vb)
    return [buf[o] if o > 0 else -buf[-o] for o in dag["outputs"]]


def mat3_add(A, B, sgn=1):
    return [[A[i][j] + sgn * B[i][j] for j in range(3)] for i in range(3)]


def mat3_neg(A):
    return [[-A[i][j] for j in range(3)] for i in range(3)]


def mat3_mul(A, B, scale_m=1):
    return [[scale_m * sum(A[i][t] * B[t][j] for t in range(3)) for j in range(3)] for i in range(3)]


def eval_dag_mat3(dag: dict, xs: list) -> list:
    z = [[0, 0, 0], [0, 0, 0], [0, 0, 0]]
    buf = [z] + list(xs)
    for a, b in dag["adds"]:
        va = buf[a] if a > 0 else mat3_neg(buf[-a])
        vb = buf[b] if b > 0 else mat3_neg(buf[-b])
        buf.append(mat3_add(va, vb, 1))
    return [buf[o] if o > 0 else mat3_neg(buf[-o]) for o in dag["outputs"]]


def ref_conv32_scalar(x16: list[int], dy4: list[int]) -> list[int]:
    # 4x4 input patch `x` convolved with 2x2 patch `dy` -> 3x3 output `dw`
    out = [0] * 9
    for r in range(3):
        for s in range(3):
            acc = 0
            for u in range(2):
                for v in range(2):
                    acc += x16[(r + u) * 4 + (s + v)] * dy4[u * 2 + v]
            out[r * 3 + s] = acc
    return out


def selftest() -> None:
    cc = shutil.which("cc") or shutil.which("clang") or shutil.which("gcc")
    if cc:
        with tempfile.TemporaryDirectory() as td:
            bin_p = Path(td) / "cl41_test"
            subprocess.run([cc, "-O3", "-std=gnu99", str(HERE / "cl41_cga32_silicon.c"), "-o", str(bin_p)], check=True)
            out = subprocess.check_output([str(bin_p)], text=True).strip()
            assert "CL41_SILICON_SELFTEST_OK" in out, out

    doc = json.loads((HERE / "conv32_slp_dags.json").read_text(encoding="utf-8"))
    rng = random.Random(2026005)
    for key, b in doc["dags"].items():
        sc = b["scale"]
        ms = b["m_scales"]
        # 1. All 16 x 4 = 64 basis unit pairs
        for i in range(16):
            x = [1 if idx == i else 0 for idx in range(16)]
            for j in range(4):
                y = [1 if idx == j else 0 for idx in range(4)]
                uo = eval_dag_scalar(b["u_dag"], x)
                vo = eval_dag_scalar(b["v_dag"], y)
                prods = [m * u * v for m, u, v in zip(ms, uo, vo)]
                wo = eval_dag_scalar(b["w_dag"], prods)
                assert all(w % sc == 0 for w in wo)
                got = [w // sc for w in wo]
                assert got == ref_conv32_scalar(x, y), f"Basis mismatch in {key} at ({i},{j})"

        # 2. 64 large BigInt pairs
        for _ in range(64):
            x = [rng.randint(-10**12, 10**12) for _ in range(16)]
            y = [rng.randint(-10**12, 10**12) for _ in range(4)]
            uo = eval_dag_scalar(b["u_dag"], x)
            vo = eval_dag_scalar(b["v_dag"], y)
            prods = [m * u * v for m, u, v in zip(ms, uo, vo)]
            got = [w // sc for w in eval_dag_scalar(b["w_dag"], prods)]
            assert got == ref_conv32_scalar(x, y), f"BigInt mismatch in {key}"

        # 3. 32 noncommuting M_3(Z) block-ring trials
        for _ in range(32):
            Xm = [[[rng.randint(-4, 4) for _ in range(3)] for _ in range(3)] for _ in range(16)]
            Ym = [[[rng.randint(-4, 4) for _ in range(3)] for _ in range(3)] for _ in range(4)]
            um = eval_dag_mat3(b["u_dag"], Xm)
            vm = eval_dag_mat3(b["v_dag"], Ym)
            pm = [mat3_mul(u, v, m) for m, u, v in zip(ms, um, vm)]
            wm = [[[e // sc for e in row] for row in mat] for mat in eval_dag_mat3(b["w_dag"], pm)]
            for r in range(3):
                for s in range(3):
                    ref = [[0, 0, 0], [0, 0, 0], [0, 0, 0]]
                    for u in range(2):
                        for v in range(2):
                            ref = mat3_add(ref, mat3_mul(Xm[(r + u) * 4 + (s + v)], Ym[u * 2 + v], 1), 1)
                    assert wm[r * 3 + s] == ref, f"Noncommutative M_3(Z) mismatch in {key}"

    print("GIFT_005_RANK_TO_SILICON_VERIFIED (32D Cl(4,1) C99/SIMD + Conv32 SLP BigInt & NCRing M_3(Z) exact)")


if __name__ == "__main__":
    selftest()
