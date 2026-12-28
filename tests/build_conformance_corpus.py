#!/usr/bin/env python3
"""
RANKRING — Cross-Referee Adversarial Conformance Corpus Builder (`tests/build_conformance_corpus.py`).
License: Apache-2.0

Builds 8 shared test fixtures (positive + adversarial corruptions, including the JS >2^53
JSON.parse float64 silent rounding trap!) that Python (`arena/verify_exact.py`) and
JavaScript (`docs/verifier.js`) MUST adjudicate with 100% identical exit codes and verdicts.
"""
from __future__ import annotations

import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CORPUS_DIR = ROOT / "tests" / "conformance_corpus"


def build() -> None:
    CORPUS_DIR.mkdir(parents=True, exist_ok=True)
    conv = json.loads((ROOT / "docs" / "targets" / "conv2d_2x2.json").read_text(encoding="utf-8"))
    conv_wit = json.loads((ROOT / "docs" / "witnesses" / "conv2d_2x2_best.json").read_text(encoding="utf-8"))
    sym3 = json.loads((ROOT / "docs" / "targets" / "sym3_z1.json").read_text(encoding="utf-8"))
    sym3_wit = json.loads((ROOT / "docs" / "witnesses" / "sym3_z1_best.json").read_text(encoding="utf-8"))

    # Tiny 2x2x1 scalar dot-product target T[0,0,0]=1, T[0,1,1]=1 for surgical edge-case fixtures
    tiny_target = {
        "id": "tiny_2x2_dot",
        "dims": [2, 2, 1],
        "scale": 1,
        "triples": [[0, 0, 0, 1], [1, 1, 0, 1]],
    }

    fixtures = [
        {
            "name": "01_valid_s1_conv2d_2x2",
            "description": "Valid division-free pure-ternary s=1 witness (all unital rings incl. char 2)",
            "expected": {"ok": True, "exitCode": 0, "errs": 0, "ring_validity": "all_unital_rings_incl_char2"},
            "target": {"id": conv["id"], "dims": conv["dims"], "scale": 1, "triples": conv["triples"]},
            "witness": conv_wit,
        },
        {
            "name": "02_valid_s2_dyadic",
            "description": "Valid algebraic s=2 (Z[1/2]) witness where sum UVW == 2*T",
            "expected": {"ok": True, "exitCode": 0, "errs": 0, "ring_validity": "Z[1/2]"},
            "target": tiny_target,
            "witness": {
                "targetId": "tiny_2x2_dot",
                "dims": [2, 2, 1],
                "scale": 2,
                "track": "R_Q_algebraic",
                "ring_validity": "Z[1/2]",
                "R": 2,
                "U": [2, 0, 0, 1],
                "V": [1, 0, 0, 2],
                "W": [1, 1],
            },
        },
        {
            "name": "03_corrupt_bigint_gt_2p53_trap",
            "description": "JS JSON.parse() float64 trap: 2^60 + (-(2^60 - 1)) = 1 != 0; naive JSON.parse rounds both to 2^60 and falsely accepts!",
            "expected": {"ok": False, "exitCode": 1, "errs": 1, "ring_validity": "all_unital_rings_incl_char2"},
            "target": {
                "id": "tiny_1x1_zero",
                "dims": [1, 1, 1],
                "scale": 1,
                "T": [0],
            },
            # Raw JSON integers > 2^53-1! 1152921504606846976 + (-1152921504606846975) = 1 != 0.
            "witness": {
                "targetId": "tiny_1x1_zero",
                "dims": [1, 1, 1],
                "scale": 1,
                "R": 2,
                "U": [1152921504606846976, -1152921504606846975],
                "V": [1, 1],
                "W": [1, 1],
            },
        },
        {
            "name": "04_corrupt_single_entry_sign",
            "description": "Valid Sym_3 R=12 witness with a single sign corrupted in U[0]",
            "expected": {"ok": False, "exitCode": 1},
            "target": {"id": sym3["id"], "dims": sym3["dims"], "scale": 1, "triples": sym3["triples"]},
            "witness": {**sym3_wit, "U": [(-sym3_wit["U"][i] if i == 4 else sym3_wit["U"][i]) for i in range(len(sym3_wit["U"]))]},
        },
        {
            "name": "05_corrupt_swapped_axes",
            "description": "Non-symmetric conv2d_2x2 with (i,j) axes swapped in T -> must fail cleanly",
            "expected": {"ok": False, "exitCode": 1},
            "target": {
                "id": "conv2d_2x2_transposed",
                "dims": [4, 9, 4],
                "scale": 1,
                "triples": [[j, i, k, v] for i, j, k, v in conv["triples"]],
            },
            "witness": {**conv_wit, "dims": [4, 9, 4], "U": conv_wit["V"], "V": conv_wit["U"], "W": [x if idx != 0 else x + 1 for idx, x in enumerate(conv_wit["W"])]},
        },
        {
            "name": "06_reject_scale_zero",
            "description": "Non-positive scale=0 must be strictly rejected with exitCode=3",
            "expected": {"ok": False, "exitCode": 3},
            "target": tiny_target,
            "witness": {
                "targetId": "tiny_2x2_dot",
                "dims": [2, 2, 1],
                "scale": 0,
                "R": 1,
                "U": [0, 0],
                "V": [0, 0],
                "W": [0],
            },
        },
        {
            "name": "07_reject_ring_validity_contradiction",
            "description": "scale=2 witness falsely claiming all_unital_rings_incl_char2 must fail with exitCode=3",
            "expected": {"ok": False, "exitCode": 3},
            "target": tiny_target,
            "witness": {
                "targetId": "tiny_2x2_dot",
                "dims": [2, 2, 1],
                "scale": 2,
                "ring_validity": "all_unital_rings_incl_char2",
                "R": 2,
                "U": [2, 0, 0, 1],
                "V": [1, 0, 0, 2],
                "W": [1, 1],
            },
        },
        {
            "name": "08_reject_malformed_boolean_entry",
            "description": "JSON boolean inside U array must fail with exitCode=2 (schema/type error)",
            "expected": {"ok": False, "exitCode": 2},
            "target": tiny_target,
            "witness": {
                "targetId": "tiny_2x2_dot",
                "dims": [2, 2, 1],
                "scale": 1,
                "R": 1,
                "U": [True, 0],
                "V": [1, 0],
                "W": [1],
            },
        },
    ]

    for fx in fixtures:
        (CORPUS_DIR / f"{fx['name']}.json").write_text(json.dumps(fx, indent=2) + "\n", encoding="utf-8")
    print(f"BUILT {len(fixtures)} cross-referee conformance fixtures -> tests/conformance_corpus/")


if __name__ == "__main__":
    build()
