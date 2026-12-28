# Security Policy — RANKRING

## Trust Model
1. **Untrusted Browser Witnesses:** The GitHub Pages WASM Arena executes entirely client-side inside the visitor's browser sandbox. Any submitted tensor decomposition `(U, V, W, scale)` is treated as **strictly untrusted integer data** and is re-verified from scratch using independent arbitrary-precision integer arithmetic and sandboxed zero-Mathlib Lean 4 `[propext]` before being credited on any leaderboard.
2. **Reproducible Open WASM Binaries:** Every `.wasm` fighter under `docs/wasm/` is compiled deterministically from Apache-2.0 sources (`wasm_src/flip_basic_z.c`, `wasm_src/flip_fp_modular.c`, `wasm_src/starter_fighter.c`) via `wasm_src/build_wasm.sh` into fixed `4 MB` static-memory SIMD128 binaries (zero `memory.grow`, zero network imports).
3. **BYO-LLM / BYO-Solver Local Runner:** When running untrusted LLM-generated C/Rust/Python solver patches locally, always run inside a container or sandbox with no network access and no access to host credentials.

## Reporting a Vulnerability
Please report security issues privately via GitHub's **Private Vulnerability Reporting** tab on this repository (do not open public issues for security vulnerabilities).
