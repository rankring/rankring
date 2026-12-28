#!/usr/bin/env python3
"""Export curated exact-Z frontier targets into docs/targets.json for the RANKRING WASM app.
License: Apache-2.0
"""
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_OUT = ROOT / "docs" / "targets.json"

CURATED = [
    {
        "id": "oct_z1",
        "name": "8D Octonions (O)",
        "badge": "WORLD RECORD HUNT · SCALE=1 (ALL RINGS)",
        "tagline": "Non-associative 8D division algebra. Beat 27 without division by 2 to make history over every ring including char 2!",
        "rel_file": "inputs_dev/oct_z1.txt",
        "max_coeff": 2,
        "world_record": 27,
        "prev_published": 29,
        "record_holder": "RANKRING (pure ternary max|c|=1, Lean 4 [propext] 4.6s)",
        "world_ladder_known": True,
        "default_time_ms": 6000,
        "difficulty": "LEGENDARY",
        "histogram_seed": {"27": 1, "28": 4, "29": 12, "30": 35, "31": 75, "32": 130, "33": 195, "34": 240, "35": 210},
    },
    {
        "id": "split_oct_z1",
        "name": "8D Split-Octonions (O_s)",
        "badge": "FRONTIER RECORD · SCALE=1",
        "tagline": "Split Cayley-Dickson 8D algebra. Current Arena Lean 4 record is 24 — push toward 23!",
        "rel_file": "inputs_dev/split_oct_z1.txt",
        "max_coeff": 2,
        "world_record": 24,
        "prev_published": 26,
        "record_holder": "RANKRING (Lean 4 [propext], 17.33s)",
        "world_ladder_known": True,
        "default_time_ms": 6000,
        "difficulty": "ELITE",
        "histogram_seed": {"24": 3, "25": 18, "26": 64, "27": 120, "28": 175, "29": 210, "30": 180, "31": 110},
    },
    {
        "id": "sl3_z1",
        "name": "8D Lie Bracket sl_3",
        "badge": "FAST KNOCKOUT · SCALE=1",
        "tagline": "Chevalley Lie bracket [A,B] = AB - BA (naive 42). Break 20 over division-free integers!",
        "rel_file": "inputs_dev/sl3_z1.txt",
        "max_coeff": 3,
        "world_record": 20,
        "prev_published": 20,
        "record_holder": "RANKRING (s=1: 20; over Q: 19 via GL_3 moduli)",
        "world_ladder_known": True,
        "default_time_ms": 5000,
        "difficulty": "RAPID",
        "histogram_seed": {"20": 45, "21": 140, "22": 210, "23": 160, "24": 95},
    },
    {
        "id": "poly5_z1",
        "name": "Degree-4 Exact-Z Poly Mul (Poly_5)",
        "badge": "DSP / SIGNAL FRONTIER · SCALE=1",
        "tagline": "Exact division-free 5x5 polynomial convolution (naive 25). Arena record is 13 — break 12!",
        "rel_file": "inputs_dev/poly5_z1.txt",
        "max_coeff": 2,
        "world_record": 13,
        "prev_published": 14,
        "record_holder": "RANKRING (Lean 4 [propext], 3.55s)",
        "world_ladder_known": True,
        "default_time_ms": 5000,
        "difficulty": "RAPID",
        "histogram_seed": {"13": 24, "14": 135, "15": 260, "16": 190, "17": 85},
    },
    {
        "id": "conv2d_2x2",
        "name": "Exact-Z 2D Convolution F(2x2, 2x2)",
        "badge": "PURE TERNARY {-1,0,+1} · ZERO DIVISION",
        "tagline": "Division-free exact integer 2D conv (naive 16). Matches Winograd minimum 9 with zero division!",
        "rel_file": "inputs_val/conv2d_2x2_val.txt",
        "max_coeff": 2,
        "world_record": 9,
        "prev_published": 9,
        "record_holder": "RANKRING (pure ternary, Lean 4 [propext] 3.0s)",
        "world_ladder_known": True,
        "default_time_ms": 5000,
        "difficulty": "WARMUP",
        "histogram_seed": {"9": 40, "10": 150, "11": 210, "12": 120},
    },
    {
        "id": "sym4_z1",
        "name": "10D Symmetric Jordan Algebra Sym_4",
        "badge": "HIGH-DIM RECORD · SCALE=1",
        "tagline": "4x4 symmetric matrix Jordan product AB + BA (naive 80). Arena Lean 4 record is 26 — push lower!",
        "rel_file": "inputs_dev/sym4_z1.txt",
        "max_coeff": 2,
        "world_record": 26,
        "prev_published": 58,
        "record_holder": "RANKRING (Lean 4 [propext], 8.20s)",
        "world_ladder_known": False,
        "default_time_ms": 7000,
        "difficulty": "HEAVYWEIGHT",
        "histogram_seed": {"26": 12, "27": 45, "28": 110, "29": 180, "30": 210, "31": 150},
    },
    {
        "id": "m444_strassen",
        "name": "4x4 Matrix Multiply <4,4,4> (Strassen Wall)",
        "badge": "THE 1969 HOLY GRAIL · SCALE=1",
        "tagline": "Volker Strassen's 1969 49-multiplication exact-Z barrier (warm-seeded at 49). Break 48 over exact Z!",
        "rel_file": "inputs_hunt/hunt_m444_s1.txt",
        "max_coeff": 2,
        "world_record": 49,
        "prev_published": 49,
        "record_holder": "Strassen 1969 (49 over exact Z; 48 open for s=1)",
        "world_ladder_known": True,
        "default_time_ms": 8000,
        "difficulty": "HOLY GRAIL",
        "histogram_seed": {"49": 420},
    },
    {
        "id": "sed_z1",
        "name": "16D Sedenions (S) — The Abyss",
        "badge": "16D WORLD RECORD · SCALE=1 (4,096 ENTRIES)",
        "tagline": "16-dimensional Cayley-Dickson algebra (pure ternary 108 vs Pullagurla 115). Break 107!",
        "rel_file": "inputs_hunt/hunt_sed_s1.txt",
        "max_coeff": 2,
        "world_record": 108,
        "prev_published": 115,
        "record_holder": "RANKRING (pure ternary 4x27=108, Lean 4 [propext])",
        "world_ladder_known": True,
        "default_time_ms": 8000,
        "difficulty": "ABYSS",
        "histogram_seed": {"108": 12, "109": 45, "110": 95, "111": 210, "112": 180, "113": 140},
    },
]


def parse_scheme_txt(path: Path) -> dict:
    toks = [int(x) for x in path.read_text().split()]
    idx = 0
    n1, n2, n3, scale, init_R = toks[idx : idx + 5]
    idx += 5
    T_len = n3 * n1 * n2
    T = toks[idx : idx + T_len]
    idx += T_len
    U = toks[idx : idx + init_R * n1]
    idx += init_R * n1
    V = toks[idx : idx + init_R * n2]
    idx += init_R * n2
    W_kr = toks[idx : idx + n3 * init_R]
    idx += n3 * init_R
    assert idx == len(toks), f"Token mismatch in {path}: {idx} vs {len(toks)}"
    W = [W_kr[k * init_R + r] for r in range(init_R) for k in range(n3)]
    for k in range(n3):
        for i in range(n1):
            for j in range(n2):
                s = 0
                for r in range(init_R):
                    u = U[r * n1 + i]
                    if u:
                        v = V[r * n2 + j]
                        if v:
                            w = W[r * n3 + k]
                            if w:
                                s += u * v * w
                assert s == scale * T[(k * n1 + i) * n2 + j], f"Init verify failed for {path}"
    return {
        "dims": [n1, n2, n3],
        "scale": scale,
        "init_R": init_R,
        "T": T,
        "U": U,
        "V": V,
        "W": W,
    }


def main() -> None:
    ap = argparse.ArgumentParser(description="Pack exact-Z scheme .txt files into docs/targets.json.")
    ap.add_argument("--inputs-dir", required=True, help="Directory containing inputs_dev/, inputs_val/, inputs_hunt/")
    ap.add_argument("--out", default=str(DEFAULT_OUT), help="Output JSON path (default: docs/targets.json)")
    args = ap.parse_args()
    inputs_dir = Path(args.inputs_dir)
    out_path = Path(args.out)

    out_targets = []
    for spec in CURATED:
        p = inputs_dir / spec["rel_file"]
        if not p.exists():
            print(f"SKIP missing {p}", file=sys.stderr)
            continue
        parsed = parse_scheme_txt(p)
        item = {k: v for k, v in spec.items() if k != "rel_file"}
        item.update(parsed)
        out_targets.append(item)
        print(f"PACKED {item['id']:15s} dims={item['dims']} init_R={item['init_R']} bar={item['world_record']}")

    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps({"version": 1, "targets": out_targets}, separators=(",", ":")))
    print(f"WROTE {out_path} ({out_path.stat().st_size / 1024:.1f} KB, {len(out_targets)} targets)")


if __name__ == "__main__":
    main()
