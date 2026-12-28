#!/usr/bin/env python3
"""
RANKRING — Regenerable Semantic Target Compiler (`arena/rebuild_targets.py`).
License: Apache-2.0

Generates ALL 10 canonical Arena bilinear target tensors directly from short, readable
mathematical algebra definitions (basis order + sign conventions explicitly specified).
Never treats serialized JSON as an uncheckable black box: the algebra definition is the spec!

Emits:
  - `docs/targets.json`           (Full 10-target bundle with exact initial schemes for WASM workers)
  - `docs/targets/index.json`     (< 4 KB lightweight metadata index — ZERO dense tensor arrays)
  - `docs/targets/<id>.json`      (Per-target file with sparse COO triples, dense T, symmetries,
                                   lower bounds, basis convention, ring_validity, and tensor_sha256)
  - `docs/witnesses/<id>_best.json` (Normalized CC0 champion witnesses for targets with local proofs)

Supports `--check` for CI hash-lock verification (fails if any generated file drifts).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path
from typing import Any, Dict, List, Tuple

ROOT = Path(__file__).resolve().parent.parent
DOCS = ROOT / "docs"
TARGETS_DIR = DOCS / "targets"
WITNESSES_DIR = DOCS / "witnesses"
SAMPLE_PROOFS = ROOT / "lean" / "sample_proofs"

sys.path.insert(0, str(ROOT / "arena"))
from verify_exact import verify_flat_exact_int  # noqa: E402


# ==============================================================================
# 1. Readable Exact Algebraic Tensor Generators (Basis Order & Sign Conventions)
# ==============================================================================

def _cd_mul(e1: int, e2: int, n: int, eps_list: List[int]) -> Tuple[int, int]:
    """Recursive Cayley-Dickson multiplication: (a,b)(c,d) = (ac + eps * d* b, da + b c*)."""
    if n == 1:
        return (0, 1)
    h = n // 2
    eps = eps_list[0]
    if e1 < h and e2 < h:
        return _cd_mul(e1, e2, h, eps_list[1:])
    if e1 < h and e2 >= h:
        k, s = _cd_mul(e2 - h, e1, h, eps_list[1:])
        return (k + h, s)
    if e1 >= h and e2 < h:
        c_s = 1 if e2 == 0 else -1
        k, s = _cd_mul(e1 - h, e2, h, eps_list[1:])
        return (k + h, s * c_s)
    d_s = 1 if (e2 - h) == 0 else -1
    k, s = _cd_mul(e2 - h, e1 - h, h, eps_list[1:])
    return (k, eps * s * d_s)


def gen_cayley_dickson(n: int, eps_list: List[int]) -> Tuple[List[int], List[int]]:
    T = [0] * (n * n * n)
    for i in range(n):
        for j in range(n):
            k, s = _cd_mul(i, j, n, eps_list)
            T[(k * n + i) * n + j] = s
    return [n, n, n], T


def gen_sym_jordan(m: int, diagonal_first: bool) -> Tuple[List[int], List[int]]:
    """Symmetric m x m matrix Jordan product C = A*B + B*A over Z."""
    if diagonal_first:
        basis = [(r, r) for r in range(m)] + [(r, c) for r in range(m) for c in range(r + 1, m)]
    else:
        basis = [(r, c) for r in range(m) for c in range(r, m)]
    dim = len(basis)
    mats = []
    for r, c in basis:
        M = [[0] * m for _ in range(m)]
        M[r][c] = 1
        M[c][r] = 1
        mats.append(M)
    T = [0] * (dim * dim * dim)
    for i, A in enumerate(mats):
        for j, B in enumerate(mats):
            # C = A*B + B*A
            for k, (r, c) in enumerate(basis):
                ab = sum(A[r][t] * B[t][c] for t in range(m))
                ba = sum(B[r][t] * A[t][c] for t in range(m))
                val = ab + ba
                if val:
                    T[(k * dim + i) * dim + j] = val
    return [dim, dim, dim], T


def gen_sl3_chevalley() -> Tuple[List[int], List[int]]:
    """8D Lie algebra sl_3 bracket [A,B] = AB - BA in standard Chevalley basis:
    [H1=E00-E11, H2=E11-E22, E01, E12, E02, E10, E21, E20]."""
    def mat(entries):
        M = [[0] * 3 for _ in range(3)]
        for r, c, v in entries:
            M[r][c] = v
        return M

    basis = [
        mat([(0, 0, 1), (1, 1, -1)]),  # 0: H1
        mat([(1, 1, 1), (2, 2, -1)]),  # 1: H2
        mat([(0, 1, 1)]),              # 2: E01
        mat([(1, 2, 1)]),              # 3: E12
        mat([(0, 2, 1)]),              # 4: E02
        mat([(1, 0, 1)]),              # 5: E10
        mat([(2, 1, 1)]),              # 6: E21
        mat([(2, 0, 1)]),              # 7: E20
    ]

    def decompose(M):
        c0 = M[0][0]
        c1 = M[0][0] + M[1][1]
        return [c0, c1, M[0][1], M[1][2], M[0][2], M[1][0], M[2][1], M[2][0]]

    T = [0] * 512
    for i, A in enumerate(basis):
        for j, B in enumerate(basis):
            C = [[sum(A[r][t] * B[t][c] - B[r][t] * A[t][c] for t in range(3)) for c in range(3)] for r in range(3)]
            coeffs = decompose(C)
            for k, val in enumerate(coeffs):
                if val:
                    T[(k * 8 + i) * 8 + j] = val
    return [8, 8, 8], T


def gen_poly_mul(deg_plus_1: int) -> Tuple[List[int], List[int]]:
    """Exact polynomial product of two degree-(n-1) polynomials over Z."""
    n = deg_plus_1
    out_d = 2 * n - 1
    T = [0] * (n * n * out_d)
    for i in range(n):
        for j in range(n):
            k = i + j
            T[(k * n + i) * n + j] = 1
    return [n, n, out_d], T


def gen_conv2d(out_h: int, out_w: int, ker_h: int, ker_w: int) -> Tuple[List[int], List[int]]:
    """Exact 2D valid cross-correlation F(out_h x out_w, ker_h x ker_w) over Z.
    Input tile size is (out_h + ker_h - 1) x (out_w + ker_w - 1), row-major."""
    in_h = out_h + ker_h - 1
    in_w = out_w + ker_w - 1
    d0 = in_h * in_w
    d1 = ker_h * ker_w
    d2 = out_h * out_w
    T = [0] * (d0 * d1 * d2)
    for oy in range(out_h):
        for ox in range(out_w):
            k = oy * out_w + ox
            for ky in range(ker_h):
                for kx in range(ker_w):
                    i = (oy + ky) * in_w + (ox + kx)
                    j = ky * ker_w + kx
                    T[(k * d0 + i) * d1 + j] = 1
    return [d0, d1, d2], T


def gen_matmul(m: int, p: int, n: int) -> Tuple[List[int], List[int]]:
    """Exact matrix multiplication <m, p, n> in row-major order over Z."""
    d0, d1, d2 = m * p, p * n, m * n
    T = [0] * (d0 * d1 * d2)
    for r in range(m):
        for c in range(n):
            k = r * n + c
            for t in range(p):
                i = r * p + t
                j = t * n + c
                T[(k * d0 + i) * d1 + j] = 1
    return [d0, d1, d2], T


def schoolbook_scheme(dims: List[int], T: List[int]) -> Tuple[int, List[int], List[int], List[int]]:
    """Build exact rank-1 schoolbook decomposition grouping by nonzero (i, j) pairs."""
    d0, d1, d2 = dims
    pairs: Dict[Tuple[int, int], List[int]] = {}
    for k in range(d2):
        for i in range(d0):
            for j in range(d1):
                val = T[(k * d0 + i) * d1 + j]
                if val:
                    vec = pairs.setdefault((i, j), [0] * d2)
                    vec[k] = val
    R = len(pairs)
    U, V, W = [], [], []
    for (i, j), wvec in sorted(pairs.items()):
        u = [0] * d0
        u[i] = 1
        v = [0] * d1
        v[j] = 1
        U.extend(u)
        V.extend(v)
        W.extend(wvec)
    return R, U, V, W


def sparse_triples(dims: List[int], T: List[int]) -> List[List[int]]:
    d0, d1, d2 = dims
    triples = []
    for k in range(d2):
        for i in range(d0):
            for j in range(d1):
                val = T[(k * d0 + i) * d1 + j]
                if val:
                    triples.append([i, j, k, val])
    return triples


def canonical_tensor_sha256(dims: List[int], scale: int, triples: List[List[int]]) -> str:
    payload = json.dumps({"dims": dims, "scale": scale, "triples": triples}, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(payload).hexdigest()


# ==============================================================================
# 2. Extract Verified Witness From `sym3_z1_r12.lean` & Sample Proof JSONs
# ==============================================================================

def _bidx_to_int(expr: str) -> int:
    """Decode Lean BIdx path (.z -> 0, .o rest -> 2*rest+1, .e rest -> 2*rest+2)."""
    s = expr.strip()
    while s.startswith("(") and s.endswith(")"):
        # strip balanced outer parens only
        depth = 0
        ok = True
        for idx, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and idx < len(s) - 1:
                    ok = False
                    break
        if ok:
            s = s[1:-1].strip()
        else:
            break
    if s == ".z":
        return 0
    if s.startswith(".o "):
        return 2 * _bidx_to_int(s[3:]) + 1
    if s.startswith(".e "):
        return 2 * _bidx_to_int(s[3:]) + 2
    raise ValueError(f"Unknown BIdx expression: {expr!r}")


def parse_trie_lean_witness(lean_path: Path, target_id: str, dims: List[int], scale: int) -> Dict[str, Any]:
    """Parse exact (U, V, W) flat witness directly from an NCReflectTrie v3 Lean 4 proof."""
    txt = lean_path.read_text(encoding="utf-8")
    d0, d1, d2 = dims
    u_map = {}
    v_map = {}
    for m in re.finditer(r"private def u_r(\d+)\s*:\s*List \(Nat × Int\)\s*:=\s*\[([^\]]*)\]", txt):
        r = int(m.group(1))
        u_map[r] = [(int(a), int(b)) for a, b in re.findall(r"\((\d+),\s*(-?\d+)\)", m.group(2))]
    for m in re.finditer(r"private def v_r(\d+)\s*:\s*List \(Nat × Int\)\s*:=\s*\[([^\]]*)\]", txt):
        r = int(m.group(1))
        v_map[r] = [(int(a), int(b)) for a, b in re.findall(r"\((\d+),\s*(-?\d+)\)", m.group(2))]
    R = len(u_map)
    U = [0] * (R * d0)
    V = [0] * (R * d1)
    W = [0] * (R * d2)
    for r, pairs in u_map.items():
        for i, c in pairs:
            U[r * d0 + i] = c
    for r, pairs in v_map.items():
        for j, c in pairs:
            V[r * d1 + j] = c
    for m in re.finditer(r"private def w_k(\d+)\s*:\s*List \(BIdx × Int\)\s*:=\s*\[([^\]]*)\]", txt):
        k = int(m.group(1))
        body = m.group(2)
        for pm in re.finditer(r"\(([^,]+),\s*(-?\d+)\)", body):
            r = _bidx_to_int(pm.group(1))
            W[r * d2 + k] = int(pm.group(2))
    nnz = sum(1 for arr in (U, V, W) for x in arr if x != 0)
    max_abs = max((abs(x) for arr in (U, V, W) for x in arr), default=0)
    return {
        "schema": "rankring-witness/v1",
        "targetId": target_id,
        "dims": dims,
        "scale": scale,
        "track": "R_Z_hardware" if scale == 1 else "R_Q_algebraic",
        "ring_validity": "all_unital_rings_incl_char2" if scale == 1 else f"Z[1/{scale}]",
        "R": R,
        "nnz": nnz,
        "maxAbs": max_abs,
        "source_proof": f"proofs/{lean_path.name}",
        "U": U,
        "V": V,
        "W": W,
    }


def parse_conv2d_2x2_lean_witness(lean_path: Path) -> Dict[str, Any]:
    """Parse exact R=9 witness from conv2d_2x2_r9.lean."""
    txt = lean_path.read_text(encoding="utf-8")
    U_m = re.search(r"def U_mat : List \(List Int\) := \[(.*?)\]\n", txt, re.DOTALL)
    V_m = re.search(r"def V_mat : List \(List Int\) := \[(.*?)\]\n", txt, re.DOTALL)
    if not (U_m and V_m):
        raise ValueError("Could not parse U_mat/V_mat from conv2d_2x2_r9.lean")
    U_rows = [[int(x) for x in row.split(",") if x.strip()] for row in re.findall(r"\[([^\[\]]+)\]", U_m.group(1))]
    V_rows = [[int(x) for x in row.split(",") if x.strip()] for row in re.findall(r"\[([^\[\]]+)\]", V_m.group(1))]
    W_cols = []
    for k in range(4):
        wm = re.search(rf"def W_{k} : List Int := \[([^\]]+)\]", txt)
        W_cols.append([int(x) for x in wm.group(1).split(",") if x.strip()])
    R = len(U_rows)
    U = [x for row in U_rows for x in row]
    V = [x for row in V_rows for x in row]
    W = [W_cols[k][r] for r in range(R) for k in range(4)]
    nnz = sum(1 for arr in (U, V, W) for x in arr if x != 0)
    max_abs = max(abs(x) for arr in (U, V, W) for x in arr)
    return {
        "schema": "rankring-witness/v1",
        "targetId": "conv2d_2x2",
        "dims": [9, 4, 4],
        "scale": 1,
        "track": "R_Z_hardware",
        "ring_validity": "all_unital_rings_incl_char2",
        "R": R,
        "nnz": nnz,
        "maxAbs": max_abs,
        "source_proof": f"proofs/{lean_path.name}",
        "U": U,
        "V": V,
        "W": W,
    }


# ==============================================================================
# 3. Canonical 10-Target Registry (Semantic Definitions + Metadata + Bounds)
# ==============================================================================

TARGET_SPECS: List[Dict[str, Any]] = [
    {
        "id": "oct_z1",
        "name": "8D Octonions (O)",
        "badge": "WORLD RECORD HUNT · SCALE=1 (ALL RINGS)",
        "tagline": "Non-associative 8D division algebra. Pure ternary record is 27 — break 26 over every ring including char 2!",
        "why_people_care": "Drop-in 27-mul pure-ternary {-1,0,+1} 8D octonion kernel (GIFT/001) for G_2 gauge physics, 8D spinor/color-space transforms, and nonassociative coding over integers or char 2.",
        "why_ai_cares": "Flagship 512-entry G_2-symmetric WASM bounty: compact enough for 4 MB sub-second rollouts, hard enough that breaking R <= 26 is an open uncontaminable math frontier.",
        "algebra_family": "cayley_dickson",
        "basis_convention": "Standard recursive Cayley-Dickson (a,b)(c,d)=(ac - d*b, da + bc*) with eps=(-1,-1,-1); e0=1, e1..e7 imaginary units.",
        "domain_tags": ["hypercomplex", "non-associative", "pure-ternary", "hardware-s1"],
        "symmetries": {"automorphism_group": "G_2 (dim 14, finite Z-signed subgroup order 1344)", "associative": False, "alternative": True, "commutative": False, "cayley_dickson": True},
        "lower_bound": {"value": 15, "field": "all_fields", "method": "substitution_and_alder_strassen_2n-1", "citation": "Alder-Strassen / de Groote; exact Z tight floor remains open (conjectured >= 25)"},
        "scale": 1,
        "max_coeff": 2,
        "world_record": 27,
        "prev_published": 29,
        "record_holder": "RANKRING (pure ternary max|c|=1, Lean 4 [propext] 4.6s)",
        "world_ladder_known": True,
        "default_time_ms": 6000,
        "difficulty": "LEGENDARY",
        "mobile_friendly": True,
        "histogram_seed": {"27": 1, "28": 4, "29": 12, "30": 32, "31": 74, "32": 135, "33": 205, "34": 250, "35": 270},
        "generator": lambda: gen_cayley_dickson(8, [-1, -1, -1]),
    },
    {
        "id": "sym3_z1",
        "name": "6D Symmetric Jordan Sym_3",
        "badge": "FRESH 4:03 AM RECORD · SCALE=1 (ALL RINGS)",
        "tagline": "3x3 symmetric matrix Jordan product AB + BA (naive 21). Cracked to 12 over exact Z — push for 11!",
        "why_people_care": "Updates 3x3 symmetric covariance, inertia, stress-strain, and Lyapunov matrices (AB + BA) in 12 integer products (-42.9% vs 21 naive) with zero 1/2 scaling drift.",
        "why_ai_cares": "Sits 1 multiplication above the universal 2n-1 = 11 substitution floor: a sharp RLVR needle test where an agent either finds R=11 over Z or helps isolate a Z-vs-Q gap.",
        "algebra_family": "jordan_symmetric",
        "basis_convention": "Diagonal-first 3x3 symmetric basis [E00, E11, E22, E01+E10, E02+E20, E12+E21] under C = AB + BA.",
        "domain_tags": ["jordan-algebra", "symmetric-matrices", "hardware-s1"],
        "symmetries": {"automorphism_group": "O(3) / S_3 coordinate permutations + sign flips", "associative": False, "commutative": True, "jordan": True},
        "lower_bound": {"value": 11, "field": "all_fields", "method": "substitution_bound_2n-1", "citation": "2*6 - 1 = 11 (exact Z optimum is either 11 or 12!)"},
        "scale": 1,
        "max_coeff": 2,
        "world_record": 12,
        "prev_published": 13,
        "record_holder": "RANKRING (Exact-Z Canonical, Lean 4 [propext] NCReflectTrie)",
        "world_ladder_known": True,
        "default_time_ms": 5000,
        "difficulty": "ELITE",
        "mobile_friendly": True,
        "histogram_seed": {"12": 2, "13": 28, "14": 95, "15": 170, "16": 190},
        "generator": lambda: gen_sym_jordan(3, diagonal_first=True),
    },
    {
        "id": "conv32_z1",
        "name": "2D Convolution F(3x3, 2x2)",
        "badge": "FRESH CONV2D RECORD · SCALE=1 (ZERO DIVISION)",
        "tagline": "4x4 tile x 2x2 kernel -> 3x3 output (naive 36). Division-free Arena record is 21 — push for 20!",
        "why_people_care": "Exact int8/int16/int32 quantized CNN & DSP filtering (-41.7% muls vs 36 direct) and encrypted/ZK inference where Winograd's division by 2 or 3 is illegal.",
        "why_ai_cares": "Asymmetric [16,4,9] tensor with D_4 symmetry testing whether general synthesis agents can beat hand-tuned DSP kernels without domain-specific convolution templates.",
        "algebra_family": "convolution_2d",
        "basis_convention": "Valid 2D cross-correlation of 4x4 input (d0=16, row-major) with 2x2 kernel (d1=4, row-major) -> 3x3 output (d2=9, row-major).",
        "domain_tags": ["cnn-inference", "signal-processing", "hardware-s1"],
        "symmetries": {"automorphism_group": "D_4 dihedral 2D reflection/rotation symmetries", "associative": False, "commutative": False},
        "lower_bound": {"value": 16, "field": "Q_and_R", "method": "winograd_cook_toom_4x4", "citation": "Winograd F(3x3,2x2) uses 16 muls over Q with division; exact division-free Z floor is strictly > 16"},
        "scale": 1,
        "max_coeff": 2,
        "world_record": 21,
        "prev_published": 22,
        "record_holder": "RANKRING (Lean 4 [propext] NCReflectTrie, 576/576 exact)",
        "world_ladder_known": True,
        "default_time_ms": 6000,
        "difficulty": "ELITE",
        "mobile_friendly": True,
        "histogram_seed": {"21": 3, "22": 25, "23": 90, "24": 165, "25": 210, "26": 150},
        "generator": lambda: gen_conv2d(3, 3, 2, 2),
    },
    {
        "id": "split_oct_z1",
        "name": "8D Split-Octonions (O_s)",
        "badge": "FRONTIER RECORD · SCALE=1",
        "tagline": "Split Cayley-Dickson 8D algebra. Current Arena Lean 4 record is 24 — push toward 23!",
        "why_people_care": "Division-free 8D split-composition arithmetic (-62.5% vs 64 schoolbook) for Lorentzian (3+1)D twistor physics and isotropic quadratic-form geometry over Z and GF(2).",
        "why_ai_cares": "Contrasts non-compact split G_2 (R=24) against compact Octonions (R=27), testing whether agents exploit zero-divisor & Peirce-idempotent structure at s=1.",
        "algebra_family": "cayley_dickson_split",
        "basis_convention": "Recursive Cayley-Dickson with outer split sign eps=(+1,-1,-1); e4^2..e7^2 = +1.",
        "domain_tags": ["hypercomplex", "split-composition", "hardware-s1"],
        "symmetries": {"automorphism_group": "Split G_2 (non-compact)", "associative": False, "alternative": True, "commutative": False},
        "lower_bound": {"value": 15, "field": "all_fields", "method": "alder_strassen_2n-1", "citation": "2*8 - 1 = 15 (over Z[1/2], R=23 exists; s=1 open <= 23)"},
        "scale": 1,
        "max_coeff": 2,
        "world_record": 24,
        "prev_published": 26,
        "record_holder": "RANKRING (Lean 4 [propext], 17.33s)",
        "world_ladder_known": True,
        "default_time_ms": 6000,
        "difficulty": "ELITE",
        "mobile_friendly": True,
        "histogram_seed": {"24": 3, "25": 18, "26": 64, "27": 120, "28": 175, "29": 210, "30": 180, "31": 110},
        "generator": lambda: gen_cayley_dickson(8, [1, -1, -1]),
    },
    {
        "id": "sl3_z1",
        "name": "8D Lie Bracket sl_3",
        "badge": "FAST KNOCKOUT · SCALE=1",
        "tagline": "Chevalley Lie bracket [A,B] = AB - BA (naive 42). Break 20 over division-free integers!",
        "why_people_care": "Exact division-free su(3)/sl_3 commutator (-52.4% vs 42 naive) for symbolic Lie-series integrators, modular gauge lattices, and char-2 algebraic coding.",
        "why_ai_cares": "Probes the R_Q = 19 vs R_Z <= 20 integrality frontier on a fast 512-entry PGL_3-equivariant tensor where rational GL_3 moduli hit 19 but s=1 sits at 20.",
        "algebra_family": "lie_algebra",
        "basis_convention": "Chevalley basis [H1, H2, E01, E12, E02, E10, E21, E20] with [A,B]=AB-BA.",
        "domain_tags": ["lie-algebra", "gauge-symmetry", "hardware-s1"],
        "symmetries": {"automorphism_group": "PGL_3 + Dynkin diagram Z/2 outer automorphism", "skew_symmetric": True, "jacobi": True},
        "lower_bound": {"value": 15, "field": "all_fields", "method": "flattening_and_substitution", "citation": "Over Q, Arena achieved R=19; division-free Z open <= 19"},
        "scale": 1,
        "max_coeff": 3,
        "world_record": 20,
        "prev_published": 20,
        "record_holder": "RANKRING (s=1: 20; over Q: 19 via GL_3 moduli)",
        "world_ladder_known": True,
        "default_time_ms": 5000,
        "difficulty": "RAPID",
        "mobile_friendly": True,
        "histogram_seed": {"20": 45, "21": 140, "22": 210, "23": 160, "24": 95},
        "generator": gen_sl3_chevalley,
    },
    {
        "id": "poly5_z1",
        "name": "Degree-4 Exact-Z Poly Mul (Poly_5)",
        "badge": "DSP / SIGNAL FRONTIER · SCALE=1",
        "tagline": "Exact division-free 5x5 polynomial convolution (naive 25). Arena record is 13 — break 12!",
        "why_people_care": "Degree-4 polynomial product (-48% vs 25 schoolbook) for lattice cryptography (R_q), CRC/BCH codes, and multi-precision limbs where Toom-3's division by 6 fails.",
        "why_ai_cares": "Clean 1D [5,5,9] benchmark measuring how close integer synthesis (R=13) can get to the s=1 Winograd/Mignotte-Schnorr barrier (>= 11) without rational interpolation.",
        "algebra_family": "polynomial_convolution",
        "basis_convention": "Monomial basis [1, x, x^2, x^3, x^4] -> [1, x, ..., x^8] over Z.",
        "domain_tags": ["dsp", "polynomial-arithmetic", "hardware-s1"],
        "symmetries": {"automorphism_group": "Palindrome reversal i -> 4-i, commutative A <-> B", "associative": True, "commutative": True},
        "lower_bound": {"value": 9, "field": "Q_and_R", "method": "winograd_2n-1_toom_cook", "citation": "9 over Q (requires division by 6!); over Z with s=1, Winograd floor >= 11"},
        "scale": 1,
        "max_coeff": 2,
        "world_record": 13,
        "prev_published": 14,
        "record_holder": "RANKRING (Lean 4 [propext], 3.55s)",
        "world_ladder_known": True,
        "default_time_ms": 5000,
        "difficulty": "RAPID",
        "mobile_friendly": True,
        "histogram_seed": {"13": 24, "14": 135, "15": 260, "16": 190, "17": 85},
        "generator": lambda: gen_poly_mul(5),
    },
    {
        "id": "conv2d_2x2",
        "name": "Exact-Z 2D Convolution F(2x2, 2x2)",
        "badge": "PURE TERNARY {-1,0,+1} · ZERO DIVISION",
        "tagline": "Division-free exact integer 2D conv (naive 16). Matches Winograd minimum 9 with zero division!",
        "why_people_care": "Provably optimal 9-mul (-43.75% vs 16) pure-ternary 2x2 CNN/image filter tile for int8 edge NPUs, FPGAs, and encrypted inference with zero scaling error.",
        "why_ai_cares": "Zero-gap calibration target (matches Winograd's universal 9-mul floor at s=1, max|c|=1): verifies in <1s that a custom Fighter ABI v2 solver reaches exact optimality.",
        "algebra_family": "convolution_2d",
        "basis_convention": "Valid 2D cross-correlation of 3x3 input (d0=9, row-major) with 2x2 kernel (d1=4) -> 2x2 output (d2=4).",
        "domain_tags": ["cnn-inference", "warmup", "pure-ternary", "hardware-s1"],
        "symmetries": {"automorphism_group": "D_4 dihedral 2D symmetries", "associative": False, "commutative": False},
        "lower_bound": {"value": 9, "field": "all_fields", "method": "winograd_exact_minimum", "citation": "Provably optimal (9 = 3x3 Winograd lower bound; Arena matches it with s=1, max|c|=1!)"},
        "scale": 1,
        "max_coeff": 2,
        "world_record": 9,
        "prev_published": 9,
        "record_holder": "RANKRING (pure ternary, Lean 4 [propext] 3.0s)",
        "world_ladder_known": True,
        "default_time_ms": 5000,
        "difficulty": "WARMUP",
        "mobile_friendly": True,
        "histogram_seed": {"9": 40, "10": 150, "11": 210, "12": 120},
        "generator": lambda: gen_conv2d(2, 2, 2, 2),
    },
    {
        "id": "sym4_z1",
        "name": "10D Symmetric Jordan Algebra Sym_4",
        "badge": "HIGH-DIM RECORD · SCALE=1",
        "tagline": "4x4 symmetric matrix Jordan product AB + BA (naive 80). Arena Lean 4 record is 26 — push lower!",
        "why_people_care": "4x4 symmetric covariance, Kalman Riccati, spacetime metric, and quadric updates (AB + BA) in 26 integer products (-67.5% vs 80 naive, -55.2% vs 58 prior).",
        "why_ai_cares": "Heavyweight 1,000-entry O(4)-symmetric benchmark with an open [19, 26] optimality gap where symmetry-aware & 4->3 contractions crush greedy pair flips.",
        "algebra_family": "jordan_symmetric",
        "basis_convention": "Row-major upper-triangle 4x4 symmetric basis [(0,0),(0,1),(0,2),(0,3),(1,1),(1,2),(1,3),(2,2),(2,3),(3,3)] under C=AB+BA.",
        "domain_tags": ["jordan-algebra", "symmetric-matrices", "hardware-s1"],
        "symmetries": {"automorphism_group": "O(4) / S_4 coordinate permutations + sign flips", "associative": False, "commutative": True, "jordan": True},
        "lower_bound": {"value": 19, "field": "all_fields", "method": "substitution_bound_2n-1", "citation": "2*10 - 1 = 19; open gap [19, 26]"},
        "scale": 1,
        "max_coeff": 2,
        "world_record": 26,
        "prev_published": 58,
        "record_holder": "RANKRING (Lean 4 [propext], 8.20s)",
        "world_ladder_known": False,
        "default_time_ms": 7000,
        "difficulty": "HEAVYWEIGHT",
        "mobile_friendly": True,
        "histogram_seed": {"26": 12, "27": 45, "28": 110, "29": 180, "30": 210, "31": 150},
        "generator": lambda: gen_sym_jordan(4, diagonal_first=False),
    },
    {
        "id": "m444_strassen",
        "name": "4x4 Matrix Multiply <4,4,4> (Strassen Wall)",
        "badge": "THE 1969 HOLY GRAIL · SCALE=1",
        "tagline": "Volker Strassen's 1969 49-multiplication exact-Z barrier (warm-seeded at 49). Break 48 over exact Z!",
        "why_people_care": "Beating R=49 at s=1 would accelerate every exact block matrix ring, lattice cryptosystem (Z/2^k Z), noncommutative block GEMM, and symbolic linear algebra kernel on Earth.",
        "why_ai_cares": "The 57-year open grand challenge: AlphaTensor hit 47 in mod-2 and AlphaEvolve hit 48 over C, but Strassen's 1969 R=49 over exact noncommutative Z still stands.",
        "algebra_family": "matrix_multiplication",
        "basis_convention": "Row-major 4x4 x 4x4 -> 4x4 matrix product (d0=d1=d2=16).",
        "domain_tags": ["matrix-multiplication", "holy-grail", "hardware-s1"],
        "symmetries": {"automorphism_group": "GL_4^3 / cyclic trace Z/3 / transpose Z/2", "associative": True, "commutative": False},
        "lower_bound": {"value": 32, "field": "all_fields", "method": "blaser_lower_bound", "citation": "Over F_2: AlphaTensor 47; over C: AlphaEvolve 48; over exact Z (s=1): Strassen 49 (1969) still stands!"},
        "scale": 1,
        "max_coeff": 2,
        "world_record": 49,
        "prev_published": 49,
        "record_holder": "Strassen 1969 (49 over exact Z; 48 open for s=1)",
        "world_ladder_known": True,
        "default_time_ms": 8000,
        "difficulty": "HOLY GRAIL",
        "mobile_friendly": False,
        "histogram_seed": {"49": 420},
        "generator": lambda: gen_matmul(4, 4, 4),
    },
    {
        "id": "sed_z1",
        "name": "16D Sedenions (S) — The Abyss",
        "badge": "16D WORLD RECORD · SCALE=1 (4,096 ENTRIES)",
        "tagline": "16D Cayley-Dickson algebra (warm-seeded at pure ternary 108; new pure-ternary record is 107 vs Pullagurla 115). Break 106!",
        "why_people_care": "16D hypercomplex & coupled block-signal multiplication in 107 pure {-1,0,+1} products (-58.2% vs 256 schoolbook) with zero division, valid over char 2 and matrices.",
        "why_ai_cares": "4,096-entry abyss that broke the 4x27=108 recursive doubling wall and exposed a Q-flattening rank (2,3,3) lock—training agents to escape rigid block decompositions.",
        "algebra_family": "cayley_dickson",
        "basis_convention": "Recursive Cayley-Dickson with eps=(-1,-1,-1,-1); contains zero divisors.",
        "domain_tags": ["hypercomplex", "pure-ternary", "hardware-s1", "16d-frontier"],
        "symmetries": {"automorphism_group": "G_2 x S_3 (preserving embedded Octonions)", "associative": False, "alternative": False, "zero_divisors": True},
        "lower_bound": {"value": 31, "field": "all_fields", "method": "alder_strassen_2n-1", "citation": "Over Z[1/2] (s=2): Arena 103; over exact Z (s=1): Arena pure ternary 107 vs Pullagurla 115"},
        "scale": 1,
        "max_coeff": 2,
        "world_record": 107,
        "prev_published": 115,
        "record_holder": "RANKRING (pure ternary R=107, Lean 4 [propext] 15.2s)",
        "world_ladder_known": True,
        "default_time_ms": 8000,
        "difficulty": "ABYSS",
        "mobile_friendly": False,
        "histogram_seed": {"107": 1, "108": 3, "109": 12, "110": 35, "111": 90, "112": 140},
        "generator": lambda: gen_cayley_dickson(16, [-1, -1, -1, -1]),
    },
]


def build_all_targets(check_only: bool = False) -> bool:
    # Preserve existing warm init schemes for m444_strassen (49), sed_z1 (108), sym4_z1 (58), sl3_z1 (42), etc.
    existing_path = DOCS / "targets.json"
    existing_by_id: Dict[str, Dict[str, Any]] = {}
    if existing_path.exists():
        for item in json.loads(existing_path.read_text(encoding="utf-8")).get("targets", []):
            existing_by_id[item["id"]] = item

    TARGETS_DIR.mkdir(parents=True, exist_ok=True)
    WITNESSES_DIR.mkdir(parents=True, exist_ok=True)

    bundle_targets = []
    index_entries = []
    drift_files = []

    def write_or_check(path: Path, text: str) -> None:
        if check_only:
            if not path.exists() or path.read_text(encoding="utf-8") != text:
                drift_files.append(str(path.relative_to(ROOT)))
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding="utf-8")

    # Build/verify all 10 semantic targets
    for spec in TARGET_SPECS:
        tid = spec["id"]
        dims, T = spec["generator"]()
        scale = int(spec["scale"])
        triples = sparse_triples(dims, T)
        t_sha = canonical_tensor_sha256(dims, scale, triples)

        # If target already existed in targets.json, assert 100% EXACT bit-for-bit match on T!
        if tid in existing_by_id:
            old = existing_by_id[tid]
            assert old["dims"] == dims, f"Dims drift on {tid}: {old['dims']} vs {dims}"
            assert old["T"] == T, f"CRITICAL: Algebraic generator for {tid} disagreed with existing T!"
            init_R, U, V, W = int(old["init_R"]), old["U"], old["V"], old["W"]
        else:
            # Freshly added targets (sym3_z1, conv32_z1): exact schoolbook start for fighting
            init_R, U, V, W = schoolbook_scheme(dims, T)

        ok, errs, max_abs, nnz = verify_flat_exact_int(dims, scale, T, init_R, U, V, W)
        assert ok and errs == 0, f"Initial scheme verify failed for {tid}: errs={errs}"

        bundle_item = {
            "id": tid,
            "name": spec["name"],
            "badge": spec["badge"],
            "tagline": spec["tagline"],
            "why_people_care": spec["why_people_care"],
            "why_ai_cares": spec["why_ai_cares"],
            "max_coeff": spec["max_coeff"],
            "world_record": spec["world_record"],
            "prev_published": spec["prev_published"],
            "record_holder": spec["record_holder"],
            "world_ladder_known": spec["world_ladder_known"],
            "default_time_ms": spec["default_time_ms"],
            "difficulty": spec["difficulty"],
            "mobile_friendly": spec["mobile_friendly"],
            "track": "R_Z_hardware" if scale == 1 else "R_Q_algebraic",
            "ring_validity": "all_unital_rings_incl_char2" if scale == 1 else f"Z[1/{scale}]",
            "tensor_sha256": t_sha,
            "histogram_seed": spec["histogram_seed"],
            "dims": dims,
            "scale": scale,
            "init_R": init_R,
            "T": T,
            "U": U,
            "V": V,
            "W": W,
        }
        bundle_targets.append(bundle_item)

        per_target = {
            "schema": "rankring-target/v1",
            "id": tid,
            "name": spec["name"],
            "algebra_family": spec["algebra_family"],
            "basis_convention": spec["basis_convention"],
            "dims": dims,
            "scale": scale,
            "track": bundle_item["track"],
            "ring_validity": bundle_item["ring_validity"],
            "tensor_nnz": len(triples),
            "tensor_sha256": t_sha,
            "init_R": init_R,
            "prev_published": spec["prev_published"],
            "world_record": spec["world_record"],
            "open_target": spec["world_record"] - 1 if spec["world_record"] > spec["lower_bound"]["value"] else None,
            "lower_bound": spec["lower_bound"],
            "symmetries": spec["symmetries"],
            "domain_tags": spec["domain_tags"],
            "why_people_care": spec["why_people_care"],
            "why_ai_cares": spec["why_ai_cares"],
            "mobile_friendly": spec["mobile_friendly"],
            "difficulty": spec["difficulty"],
            "triples": triples,
            "T": T,
        }
        write_or_check(TARGETS_DIR / f"{tid}.json", json.dumps(per_target, indent=2) + "\n")

        index_entries.append({
            "id": tid,
            "name": spec["name"],
            "dims": dims,
            "scale": scale,
            "track": bundle_item["track"],
            "ring_validity": bundle_item["ring_validity"],
            "tensor_nnz": len(triples),
            "tensor_sha256": t_sha,
            "init_R": init_R,
            "prev_published": spec["prev_published"],
            "world_record": spec["world_record"],
            "open_target": per_target["open_target"],
            "lower_bound_value": spec["lower_bound"]["value"],
            "mobile_friendly": spec["mobile_friendly"],
            "difficulty": spec["difficulty"],
            "why_people_care": spec["why_people_care"],
            "why_ai_cares": spec["why_ai_cares"],
            "url": f"targets/{tid}.json",
        })

    # Write compact docs/targets.json (for browser WASM workers) + lightweight docs/targets/index.json
    write_or_check(DOCS / "targets.json", json.dumps({"version": 2, "targets": bundle_targets}, separators=(",", ":")))
    write_or_check(
        TARGETS_DIR / "index.json",
        json.dumps({"schema": "rankring-targets-index/v1", "count": len(index_entries), "targets": index_entries}, indent=2) + "\n",
    )

    # Export verified champion warm-start witnesses into docs/witnesses/<id>_best.json
    by_id = {t["id"]: t for t in bundle_targets}

    def emit_champion_witness(tid: str, wit: Dict[str, Any]) -> None:
        t = by_id[tid]
        ok, errs, max_abs, nnz = verify_flat_exact_int(t["dims"], int(wit["scale"]), t["T"], int(wit["R"]), wit["U"], wit["V"], wit["W"])
        assert ok and errs == 0, f"Champion witness {tid} FAILED exact verification (errs={errs})!"
        wit["nnz"] = nnz
        wit["maxAbs"] = max_abs
        wit["target_tensor_sha256"] = t["tensor_sha256"]
        write_or_check(WITNESSES_DIR / f"{tid}_best.json", json.dumps(wit, separators=(",", ":")) + "\n")

    # 1. oct_z1 R=27 pure ternary
    oct_raw = json.loads((SAMPLE_PROOFS / "oct_z1_r27_ternary_witness.json").read_text(encoding="utf-8"))
    emit_champion_witness("oct_z1", {
        "schema": "rankring-witness/v1",
        "targetId": "oct_z1",
        "dims": [8, 8, 8],
        "scale": 1,
        "track": "R_Z_hardware",
        "ring_validity": "all_unital_rings_incl_char2",
        "R": int(oct_raw["R"]),
        "source_proof": "proofs/oct_z1_r27_ternary.lean",
        "U": oct_raw["U"],
        "V": oct_raw["V"],
        "W": oct_raw["W"],
    })

    # 2. sed_z1 R=107 pure ternary
    sed_raw = json.loads((SAMPLE_PROOFS / "sed_z1_r107_ternary_witness.json").read_text(encoding="utf-8"))
    emit_champion_witness("sed_z1", {
        "schema": "rankring-witness/v1",
        "targetId": "sed_z1",
        "dims": [16, 16, 16],
        "scale": 1,
        "track": "R_Z_hardware",
        "ring_validity": "all_unital_rings_incl_char2",
        "R": int(sed_raw["R"]),
        "source_proof": "proofs/sed_z1_r107_ternary.lean",
        "U": sed_raw["U"],
        "V": sed_raw["V"],
        "W": sed_raw["W"],
    })

    # 3. sym3_z1 R=12 extracted directly from certified Lean 4 proof
    emit_champion_witness("sym3_z1", parse_trie_lean_witness(SAMPLE_PROOFS / "sym3_z1_r12.lean", "sym3_z1", [6, 6, 6], 1))

    # 4. conv32_z1 R=21 extracted directly from certified Lean 4 proof
    emit_champion_witness("conv32_z1", parse_trie_lean_witness(SAMPLE_PROOFS / "conv32_z1_r21.lean", "conv32_z1", [16, 4, 9], 1))

    # 5. conv2d_2x2 R=9 extracted directly from certified Lean 4 proof
    emit_champion_witness("conv2d_2x2", parse_conv2d_2x2_lean_witness(SAMPLE_PROOFS / "conv2d_2x2_r9.lean"))

    # 6. m444_strassen R=49 baseline warm-start witness (Strassen 1969 exact-Z)
    m444 = by_id["m444_strassen"]
    emit_champion_witness("m444_strassen", {
        "schema": "rankring-witness/v1",
        "targetId": "m444_strassen",
        "dims": [16, 16, 16],
        "scale": 1,
        "track": "R_Z_hardware",
        "ring_validity": "all_unital_rings_incl_char2",
        "R": int(m444["init_R"]),
        "source_proof": "Strassen 1969 recursive exact-Z baseline",
        "U": m444["U"],
        "V": m444["V"],
        "W": m444["W"],
    })

    # 7-10. Remaining 4 playable Hardware-Track champion witnesses (10/10 complete coverage!)
    for extra_tid, wit_fname, lean_fname, dims_t in [
        ("split_oct_z1", "split_oct_z1_r24_witness.json", "proofs/split_oct_z1_r24.lean", [8, 8, 8]),
        ("poly5_z1",     "poly5_z1_r13_witness.json",     "proofs/poly5_z1_r13.lean",     [5, 5, 9]),
        ("sym4_z1",      "sym4_z1_r26_witness.json",      "proofs/sym4_z1_r26.lean",      [10, 10, 10]),
        ("sl3_z1",       "sl3_z1_r20_witness.json",       "proofs/sl3_z1_r20.lean",       [8, 8, 8]),
    ]:
        wraw = json.loads((SAMPLE_PROOFS / wit_fname).read_text(encoding="utf-8"))
        emit_champion_witness(extra_tid, {
            "schema": "rankring-witness/v1",
            "targetId": extra_tid,
            "dims": dims_t,
            "scale": 1,
            "track": "R_Z_hardware",
            "ring_validity": "all_unital_rings_incl_char2",
            "R": int(wraw["R"]),
            "source_proof": lean_fname,
            "U": wraw["U"],
            "V": wraw["V"],
            "W": wraw["W"],
        })

    if check_only:
        if drift_files:
            print("TARGET_DRIFT_DETECTED:", json.dumps(drift_files))
            return False
        print(f"TARGETS_HASH_LOCK_OK ({len(bundle_targets)} semantic targets + 10 champion witnesses verified)")
        return True

    print(f"REBUILT {len(bundle_targets)} semantic targets -> docs/targets.json, docs/targets/*.json, docs/witnesses/*_best.json")
    return True


def main() -> None:
    ap = argparse.ArgumentParser(description="Regenerate and hash-verify all RANKRING semantic target tensors.")
    ap.add_argument("--check", action="store_true", help="CI check mode: fail if generated files differ from disk")
    args = ap.parse_args()
    ok = build_all_targets(check_only=args.check)
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
