# Fighter ABI v2 — Normative WebAssembly Specification

License: `Apache-2.0`

**Fighter ABI v2** is the deliberately tiny, zero-bloat WebAssembly contract that lets any exact algebraic search solver (written in C99, Rust, Zig, or WAT) run identically in mobile Safari, desktop browsers, Node.js, and the RANKRING CLI harness.

---

## 1. Hard Sandbox & Memory Limits
1. **Fixed `4 MB` Static Linear Memory:**
   - Exact size: `4,194,304` bytes (`64` WebAssembly pages of `64 KiB`).
   - `--initial-memory=4194304 --max-memory=4194304`.
   - **Zero `memory.grow`** (prevents iOS Safari / mobile WebView jetsam kills).
   - **Zero `libc`, zero `malloc`, zero WASI.** All state lives in static arrays inside linear memory.
2. **Strict Host Import Allowlist (ONLY 2 functions, module `"env"`):**
   - `env.js_now_ms() -> f64` — monotonic wall-clock milliseconds.
   - `env.js_on_drop(newR: i32, nnz: i32) -> void` — optional callback invoked whenever your fighter strictly reduces `R`.
   - Any extra import (WASI, filesystem, network, clock, random) fails `tests/verify_wasm_abi.mjs` immediately.
3. **Non-Blocking `25 ms` Quanta:**
   - `arena_step_ms(mode, budget_ms)` MUST check `js_now_ms()` periodically and yield control back to the host within `budget_ms` (typically `25 ms`) so browser UIs and `STOP` buttons stay instantaneous.

---

## 2. Required Exports (12 Symbols)

| Export Symbol | Signature | Contract |
| :--- | :--- | :--- |
| `memory` | `WebAssembly.Memory` | Exported fixed `4,194,304`-byte linear memory. |
| `arena_get_abi_version` | `() -> i32` | MUST return `2`. |
| `arena_get_max_n` | `() -> i32` | Maximum supported tensor dimension $\max(d_0, d_1, d_2)$ (recommended `>= 16`). |
| `arena_get_max_r` | `() -> i32` | Maximum supported rank $R$ (recommended `>= 256`). |
| `arena_get_buf_ptr` | `(which: i32) -> i32` | Byte offset of 4-byte-aligned `Int32Array` exchange buffer. `which == 1` returns the `[U \| V \| W]` buffer pointer. |
| `arena_init` | `(d0, d1, d2, R0, param, max_coeff, seed_lo, target_idx: i32) -> i32` | Reads initial `[U \| V \| W]` from `arena_get_buf_ptr(1)` (`R0*(d0+d1+d2)` signed `i32`s), initializes internal state, returns active starting rank `<= R0` (or `<= 0` on error). For exact-Z mode, `param = scale` (`>= 1`); for modular mode, `param = modP` (e.g. `3`). |
| `arena_step_ms` | `(mode: i32, budget_ms: i32) -> i32` | Runs search for at most `budget_ms` ms (`mode == 0`: exact $\mathbb{Z}$; `mode > 0`: modular $\mathbb{F}_{\text{mode}}$). Returns current best rank `bestR`. |
| `arena_export_uvw` | `() -> i32` | Writes best valid `(U, V, W)` into `arena_get_buf_ptr(1)` in flat `i32` order `[U \| V \| W]` and returns `bestR`. |
| `arena_get_best_R` | `() -> i32` | Current best verified rank. |
| `arena_get_best_nnz` | `() -> i32` | Nonzero count across `U, V, W` of current best scheme. |
| `arena_get_flips_lo` | `() -> i32` | Low 32 bits of unsigned 64-bit move/mutation counter. |
| `arena_get_flips_hi` | `() -> i32` | High 32 bits of unsigned 64-bit move/mutation counter. |

---

## 3. Exact Exchange Buffer Memory Map (`which == 1`)

Let `base = arena_get_buf_ptr(1) >> 2` (index into `new Int32Array(memory.buffer)`).
Given dims `(d0, d1, d2)` and rank `R`:

```text
Offset (in i32 words from base)          Length        Layout
-------------------------------------------------------------------------
[0 .. R*d0 - 1]                          R * d0        U[r * d0 + i]
[R*d0 .. R*(d0+d1) - 1]                  R * d1        V[r * d1 + j]
[R*(d0+d1) .. R*(d0+d1+d2) - 1]          R * d2        W[r * d2 + k]
```

**Algebraic Invariant:** Every exported `(U, V, W)` MUST satisfy the normative equation in `VERIFICATION_SPEC.md`:
$$\sum_{r=0}^{R-1} U[r\cdot d_0 + i]\, V[r\cdot d_1 + j]\, W[r\cdot d_2 + k] = s \cdot T[(k\cdot d_0 + i)\cdot d_1 + j].$$
The host verifies every finished bout independently with exact arbitrary-precision `BigInt` (`errs === 0`).

---

## 4. Reference Build Recipes (C99, Rust, Zig)

### C99 (`clang` — verified reference template: `wasm_src/starter_fighter.c`)
```bash
clang --target=wasm32 -O3 -msimd128 -fno-exceptions -nostdlib \
  -Wl,--no-entry,--initial-memory=4194304,--max-memory=4194304,--stack-first,-z,stack-size=131072,--allow-undefined \
  wasm_src/starter_fighter.c -o my_fighter.wasm
```

### Rust (`no_std`, `wasm32-unknown-unknown`)
```bash
rustc --target wasm32-unknown-unknown --crate-type cdylib -C opt-level=3 \
  -C target-feature=+simd128 \
  -C link-arg=--initial-memory=4194304 -C link-arg=--max-memory=4194304 \
  my_fighter.rs -o my_fighter.wasm
```
*(Export all 12 symbols with `#[no_mangle] pub extern "C" fn ...` and declare `extern "C" { fn js_now_ms() -> f64; fn js_on_drop(r: i32, nnz: i32); }`.)*

### Zig (`wasm32-freestanding`)
```bash
zig build-exe my_fighter.zig -target wasm32-freestanding -O ReleaseFast \
  -fno-entry --export-dynamic --initial-memory=4194304 --max-memory=4194304
```

---

## 5. Automated ABI Compliance Gate
Test **any** custom Fighter ABI v2 `.wasm` binary locally before running a full bout:

```bash
node tests/verify_wasm_abi.mjs --wasm path/to/my_fighter.wasm --mode z
```

The gate checks:
1. Strict 2-function import allowlist (`env.js_now_ms`, `env.js_on_drop`).
2. All 12 required exports + `arena_get_abi_version() === 2`.
3. Exact `4,194,304`-byte linear memory (zero `memory.grow`).
4. Non-blocking `25 ms` step execution across curated targets.
5. Independent arbitrary-precision `BigInt` exact equality (`errs === 0`).
