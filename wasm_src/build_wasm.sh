#!/usr/bin/env bash
set -euo pipefail
# Reproducible zero-dependency Apache-2.0 Fighter ABI v2 WASM build for RANKRING.
# Produces fixed 4 MB (64-page, zero memory.grow) mobile-safe SIMD128 binaries.
# Requires clang + wasm-ld (LLVM >= 16).
SRC_DIR="$(cd "$(dirname "$0")" && pwd)"
OUT_DIR="${1:-$SRC_DIR/../docs/wasm}"
mkdir -p "$OUT_DIR"

COMMON_FLAGS=(
  --target=wasm32
  -O3
  -msimd128
  -fno-exceptions
  -nostdlib
  -Wall
  -Wextra
  -Wl,--no-entry
  -Wl,--initial-memory=4194304
  -Wl,--max-memory=4194304
  -Wl,--stack-first
  -Wl,-z,stack-size=131072
  -Wl,--allow-undefined
)

clang "${COMMON_FLAGS[@]}" "$SRC_DIR/gift_hydra_v2.c"   -o "$OUT_DIR/gift_hydra_v2.wasm"
clang "${COMMON_FLAGS[@]}" "$SRC_DIR/flip_basic_z.c"    -o "$OUT_DIR/flip_basic_z_mobile.wasm"
clang "${COMMON_FLAGS[@]}" "$SRC_DIR/flip_fp_modular.c" -o "$OUT_DIR/flip_fp_mobile.wasm"
clang "${COMMON_FLAGS[@]}" "$SRC_DIR/starter_fighter.c" -o "$OUT_DIR/starter_fighter.wasm"

for f in "$OUT_DIR"/gift_hydra_v2.wasm "$OUT_DIR"/flip_basic_z_mobile.wasm "$OUT_DIR"/flip_fp_mobile.wasm "$OUT_DIR"/starter_fighter.wasm; do
  (sha256sum "$f" 2>/dev/null || shasum -a 256 "$f")
  ls -lh "$f"
done
