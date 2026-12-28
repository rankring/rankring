#!/usr/bin/env python3
"""
RANKRING — Plug-and-Play BYO-LLM & BYO-Solver Arena Hook (`byo_llm_example.py`).
License: Apache-2.0

Shows how to wire ANY LLM (OpenAI / Anthropic / Gemini / local Ollama / CLI agent)
or ANY external solver (Rust, Zig, C++, Python, SAT/SMT, FLINT) into RANKRING's
exact arbitrary-precision verification loop in < 100 lines of zero-dependency Python.

Usage:
  # 1. Benchmark ANY external solver command that writes a witness JSON:
  python3 arena/byo_llm_example.py --target oct_z1 --solver-cmd "python3 my_sat_solver.py {target_json} {out_witness}"

  # 2. Run a 1-round BYO-LLM Fighter ABI v2 bout using ANY local/cloud LLM CLI
  #    that reads a prompt on stdin and writes an improved C fighter to stdout:
  python3 arena/byo_llm_example.py --target oct_z1 --llm-cmd "ollama run qwen2.5-coder:32b"
"""
from __future__ import annotations

import argparse
import json
import subprocess
import sys
import tempfile
from pathlib import Path

from verify_exact import verify_flat_exact_int

ROOT = Path(__file__).resolve().parent.parent
TARGETS_JSON = ROOT / "docs" / "targets.json"
RUN_ARENA = ROOT / "arena" / "run_arena.py"
STARTER_FIGHTER = ROOT / "wasm_src" / "starter_fighter.c"


def run_external_solver(target_id: str, solver_cmd: str) -> int:
    targets = {t["id"]: t for t in json.loads(TARGETS_JSON.read_text())["targets"]}
    if target_id not in targets:
        raise SystemExit(f"Unknown target '{target_id}'. Check docs/targets.json.")
    target = targets[target_id]

    with tempfile.TemporaryDirectory(prefix="aa_ext_") as td:
        t_path = Path(td) / f"{target_id}.json"
        w_path = Path(td) / "witness.json"
        t_path.write_text(json.dumps(target))
        cmd = solver_cmd.format(target_json=str(t_path), out_witness=str(w_path))
        print(f"[BYO-SOLVER] Running: {cmd}")
        p = subprocess.run(cmd, shell=True)
        if p.returncode != 0 or not w_path.exists():
            print(f"[BYO-SOLVER] Failed (rc={p.returncode}, witness_exists={w_path.exists()})")
            return 1
        wit = json.loads(w_path.read_text())
        ok, errs, max_abs, nnz = verify_flat_exact_int(
            target["dims"], int(target["scale"]), target["T"],
            int(wit["R"]), wit["U"], wit["V"], wit["W"]
        )
        print(
            f"[REFEREE] target={target_id} R={wit['R']} (bar={target['world_record']}) "
            f"exact={ok} errs={errs} max|c|={max_abs} nnz={nnz}"
        )
        if ok and int(wit["R"]) < int(target["world_record"]):
            print("NEW WORLD RECORD! Certify with: python3 lean/certify_record.py docs/targets.json <witness.json> --out Record.lean --verify")
        return 0 if ok else 1


def run_byo_llm(target_id: str, llm_cmd: str, time_sec: float) -> int:
    baseline_src = STARTER_FIGHTER.read_text()
    prompt = (
        "You are entering RANKRING. Below is the clean Apache-2.0 Fighter ABI v2 C99 starter (`starter_fighter.c`).\n"
        "Return ONLY a complete, self-contained C99 Fighter ABI v2 source file (no markdown fences, no libc headers) "
        "that reduces exact integer tensor rank faster while staying within fixed 4 MB static WASM memory and 100% exact arithmetic.\n\n"
        + baseline_src
    )
    print(f"[BYO-LLM] Asking contender via: {llm_cmd}")
    p = subprocess.run(llm_cmd, shell=True, input=prompt, text=True, capture_output=True)
    if p.returncode != 0 or not p.stdout.strip():
        print(f"[BYO-LLM] Command failed (rc={p.returncode}): {p.stderr[:300]}")
        return 1
    cand_src = p.stdout.strip()
    if cand_src.startswith("```"):
        cand_src = "\n".join(cand_src.splitlines()[1:-1])

    with tempfile.TemporaryDirectory(prefix="aa_llm_") as td:
        cand_c = Path(td) / "candidate_fighter.c"
        cand_c.write_text(cand_src + "\n")
        print(f"[ARENA] Compiling & benchmarking candidate fighter on {target_id} ({time_sec}s)...")
        r = subprocess.run(
            [
                sys.executable, str(RUN_ARENA),
                "--target", target_id,
                "--fighter-c", str(cand_c),
                "--time-sec", str(time_sec),
            ]
        )
        return r.returncode


def main() -> None:
    ap = argparse.ArgumentParser(description="Hook any external solver or LLM into RANKRING.")
    ap.add_argument("--target", default="oct_z1")
    ap.add_argument("--solver-cmd", default="", help="Shell template with {target_json} and {out_witness}")
    ap.add_argument("--llm-cmd", default="", help="CLI command reading prompt on stdin, writing C fighter on stdout")
    ap.add_argument("--time-sec", type=float, default=4.0)
    args = ap.parse_args()

    if args.solver_cmd:
        sys.exit(run_external_solver(args.target, args.solver_cmd))
    if args.llm_cmd:
        sys.exit(run_byo_llm(args.target, args.llm_cmd, args.time_sec))
    ap.print_help()


if __name__ == "__main__":
    main()
