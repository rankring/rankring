#!/usr/bin/env python3
"""
RANKRING — Plug-and-Play Local Fighter Runner (Fighter ABI v2 + Exact Python Referee).
License: Apache-2.0

Examples:
  # List all curated frontier targets:
  python3 arena/run_arena.py --list

  # Run the built-in Apache-2.0 exact-Z WASM fighter locally on 8D Octonions:
  python3 arena/run_arena.py --target oct_z1 --time-sec 4

  # Compile and pit your own Fighter ABI v2 C file (derived from wasm_src/starter_fighter.c):
  python3 arena/run_arena.py --target split_oct_z1 --fighter-c wasm_src/starter_fighter.c --time-sec 4
"""
from __future__ import annotations

import argparse
import json
import shutil
import subprocess
import tempfile
from pathlib import Path

from verify_exact import verify_flat_exact_int

ROOT = Path(__file__).resolve().parent.parent
TARGETS_JSON = ROOT / "docs" / "targets.json"
DEFAULT_WASM = ROOT / "docs" / "wasm" / "flip_basic_z_mobile.wasm"

NODE_HARNESS = r"""
import fs from "node:fs";
const [wasmPath, targetJsonPath, outPath, timeMsStr, seedStr, modeStr] = process.argv.slice(2);
const target = JSON.parse(fs.readFileSync(targetJsonPath, "utf8"));
const timeMs = Math.max(50, parseInt(timeMsStr, 10) || 4000);
const seed = parseInt(seedStr, 10) || 18601;
const modP = modeStr === "fp" ? 3 : 0;

const buf = fs.readFileSync(wasmPath);
const mod = new WebAssembly.Module(buf);
let drops = 0;
const inst = new WebAssembly.Instance(mod, {
  env: {
    js_now_ms: () => performance.now(),
    js_on_drop: () => { drops++; },
  },
});
const ex = inst.exports;
const [d0, d1, d2] = target.dims;
const r0 = target.init_R;
const uvwPtr = ex.arena_get_buf_ptr(1) >> 2;
const mem = new Int32Array(ex.memory.buffer);
let o = uvwPtr;
for (let i = 0; i < target.U.length; i++) mem[o++] = target.U[i];
for (let i = 0; i < target.V.length; i++) mem[o++] = target.V[i];
for (let i = 0; i < target.W.length; i++) mem[o++] = target.W[i];

const param = modP > 0 ? modP : target.scale;
let curR = ex.arena_init(d0, d1, d2, r0, param, target.max_coeff || 4, seed, 999);
const t0 = performance.now();
while (performance.now() - t0 < timeMs) {
  curR = ex.arena_step_ms(modP, 25);
}
const elapsedSec = (performance.now() - t0) / 1000.0;
const outR = ex.arena_export_uvw();
const outU = Array.from(mem.slice(uvwPtr, uvwPtr + outR * d0));
const outV = Array.from(mem.slice(uvwPtr + outR * d0, uvwPtr + outR * (d0 + d1)));
const outW = Array.from(mem.slice(uvwPtr + outR * (d0 + d1), uvwPtr + outR * (d0 + d1 + d2)));
const flips = Number(BigInt(ex.arena_get_flips_lo() >>> 0) + (BigInt(ex.arena_get_flips_hi() >>> 0) << 32n));
fs.writeFileSync(outPath, JSON.stringify({
  R: outR,
  drops,
  flips,
  elapsed_sec: elapsedSec,
  flips_per_sec: flips / Math.max(0.001, elapsedSec),
  U: outU,
  V: outV,
  W: outW,
}));
"""


def find_wasm_clang() -> str:
    """Locate a clang binary with wasm32 support (preferring Homebrew LLVM on macOS)."""
    import os
    candidates = [
        os.environ.get("CLANG_WASM", ""),
        "/opt/homebrew/opt/llvm/bin/clang",
        "/usr/local/opt/llvm/bin/clang",
        shutil.which("clang-21") or "",
        shutil.which("clang-20") or "",
        shutil.which("clang-19") or "",
        shutil.which("clang") or "",
    ]
    for c in candidates:
        if c and Path(c).is_file():
            return c
    raise RuntimeError("`clang` with wasm32 target not found. On macOS install Homebrew LLVM (`brew install llvm`).")


def compile_fighter_c(src_c: Path, out_wasm: Path) -> None:
    clang = find_wasm_clang()
    cmd = [
        clang, "--target=wasm32", "-O3", "-msimd128", "-fno-exceptions", "-nostdlib",
        "-Wl,--no-entry", "-Wl,--initial-memory=4194304", "-Wl,--max-memory=4194304",
        "-Wl,--stack-first", "-Wl,-z,stack-size=131072", "-Wl,--allow-undefined",
        str(src_c), "-o", str(out_wasm),
    ]
    p = subprocess.run(cmd, capture_output=True, text=True)
    if p.returncode != 0:
        raise RuntimeError(f"WASM compile failed ({clang}):\n{p.stderr}")


def main() -> None:
    ap = argparse.ArgumentParser(description="Run any RANKRING Fighter ABI v2 WASM or C fighter locally.")
    ap.add_argument("--target", default="oct_z1", help="Target ID from docs/targets.json (use --list to view)")
    ap.add_argument("--list", action="store_true", help="List available frontier targets")
    ap.add_argument("--wasm", default=str(DEFAULT_WASM), help="Path to a Fighter ABI v2 .wasm binary")
    ap.add_argument("--fighter-c", default="", help="Optional C source file (ABI v2) to compile and fight")
    ap.add_argument("--mode", choices=["z", "fp"], default="z", help="Arithmetic mode (z=exact integer, fp=mod 3)")
    ap.add_argument("--time-sec", type=float, default=4.0)
    ap.add_argument("--seed", type=int, default=18601)
    ap.add_argument("--init-witness", default="", help="Optional warm-start witness JSON to resume from")
    ap.add_argument("--save-witness", default="", help="Optional path to save verified witness JSON")
    ap.add_argument("--json", dest="as_json", action="store_true", help="Emit strict machine-readable JSON output")
    args = ap.parse_args()

    tlist = json.loads(TARGETS_JSON.read_text())["targets"]
    tmap = {t["id"]: t for t in tlist}
    if args.list:
        if args.as_json:
            print(json.dumps([{"id": t["id"], "dims": t["dims"], "scale": t["scale"], "init_R": t["init_R"], "world_record": t["world_record"], "name": t["name"]} for t in tlist], indent=2))
            return
        for t in tlist:
            print(f"  {t['id']:15s} dims={str(t['dims']):12s} init_R={t['init_R']:3d} world_bar={t['world_record']:3d} | {t['name']}")
        return
    if args.target not in tmap:
        raise SystemExit(f"Unknown target '{args.target}'. Run with --list to see valid IDs.")

    target = dict(tmap[args.target])
    if args.init_witness:
        warm = json.loads(Path(args.init_witness).read_text(encoding="utf-8"))
        ok_w, errs_w, _, _ = verify_flat_exact_int(target["dims"], 1 if args.mode == "fp" else target["scale"], target["T"], int(warm["R"]), warm["U"], warm["V"], warm["W"], mod_p=3 if args.mode == "fp" else 0)
        if not ok_w:
            raise SystemExit(f"Warm-start witness {args.init_witness} failed exact verification (errs={errs_w})")
        target["init_R"] = int(warm["R"])
        target["U"] = warm["U"]
        target["V"] = warm["V"]
        target["W"] = warm["W"]

    node = shutil.which("node")
    if not node:
        raise SystemExit("`node` (>= 18) is required to run Fighter ABI v2 WASM binaries locally.")

    with tempfile.TemporaryDirectory(prefix="rankring_") as td:
        td_path = Path(td)
        wasm_path = Path(args.wasm)
        if args.fighter_c:
            wasm_path = td_path / "custom_fighter.wasm"
            if not args.as_json:
                print(f"[BUILD] Compiling {Path(args.fighter_c).name} -> fixed 4 MB WASM ...")
            compile_fighter_c(Path(args.fighter_c), wasm_path)

        harness_mjs = td_path / "run_wasm.mjs"
        target_json = td_path / "target.json"
        out_json = td_path / "out.json"
        harness_mjs.write_text(NODE_HARNESS, encoding="utf-8")
        target_json.write_text(json.dumps(target), encoding="utf-8")

        if not args.as_json:
            print(f"[FIGHT] {target['name']} (bar R={target['world_record']}) · {wasm_path.name} · {args.time_sec}s ...")
        p = subprocess.run(
            [node, str(harness_mjs), str(wasm_path), str(target_json), str(out_json),
             str(int(args.time_sec * 1000)), str(args.seed), args.mode],
            capture_output=True, text=True,
        )
        if p.returncode != 0 or not out_json.exists():
            raise RuntimeError(f"Fighter failed (rc={p.returncode}):\n{p.stderr}\n{p.stdout}")

        res = json.loads(out_json.read_text())
        best_R = int(res["R"])
        ok, errs, max_abs, nnz = verify_flat_exact_int(
            target["dims"],
            1 if args.mode == "fp" else int(target["scale"]),
            target["T"],
            best_R,
            res["U"],
            res["V"],
            res["W"],
            mod_p=3 if args.mode == "fp" else 0,
        )

        fps = float(res.get("flips_per_sec", 0.0))
        if args.save_witness and ok:
            wit = {
                "schema": "rankring-witness/v1",
                "targetId": target["id"],
                "dims": target["dims"],
                "scale": 1 if args.mode == "fp" else target["scale"],
                "track": "R_Z_hardware" if target["scale"] == 1 else "R_Q_algebraic",
                "ring_validity": "all_unital_rings_incl_char2" if target["scale"] == 1 else f"Z[1/{target['scale']}]",
                "R": best_R,
                "nnz": nnz,
                "maxAbs": max_abs,
                "U": res["U"],
                "V": res["V"],
                "W": res["W"],
            }
            Path(args.save_witness).write_text(json.dumps(wit, indent=2) + "\n")

        if args.as_json:
            print(json.dumps({
                "ok": ok,
                "targetId": target["id"],
                "mode": args.mode,
                "init_R": target["init_R"],
                "best_R": best_R,
                "world_record": target["world_record"],
                "errs": errs,
                "nnz": nnz,
                "maxAbs": max_abs,
                "drops": int(res["drops"]),
                "flips": int(res["flips"]),
                "flips_per_sec": round(fps, 1),
                "saved_witness": args.save_witness or None,
            }, indent=2))
            if not ok:
                raise SystemExit(1)
            return

        print(
            f"[RESULT] R={best_R} (bar={target['world_record']}) | exact_python={ok} (errs={errs}) | "
            f"nnz={nnz} max|c|={max_abs} | {fps/1e3:.1f}k flips/s | drops={res['drops']}"
        )
        if not ok:
            raise SystemExit("ERROR: Independent arbitrary-precision verification FAILED!")
        if args.mode == "z" and best_R < int(target["world_record"]):
            print(f"NEW WORLD RECORD DETECTED! R={best_R} < {target['world_record']}! Certify with lean/certify_record.py!")
        if args.save_witness:
            print(f"[SAVED] Verified witness -> {args.save_witness}")


if __name__ == "__main__":
    main()
