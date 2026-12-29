# RANKRING — Benchmark Integrity & Record Claim Rules

License: `Apache-2.0`

Mathematics does not care who found a witness—human, browser swarm, SAT solver, or frontier LLM—**as long as the equation holds exactly and the claim scope is honest.** However, evaluating a *witness* (an algebraic upper bound) is different from evaluating a *solver* (a general search algorithm). This document keeps the two strictly separate.

---

## 1. Witness Claims (World Records on the Proof Wall)
A submitted witness JSON (`submissions/<target_id>_R<rank>_<handle>.json`) earns a spot on the Proof Wall if and only if:
1. **Exact Integer Equality:** Passes BOTH `arena/verify_exact.py` and `docs/verifier.js` (`errs == 0`, `exitCode == 0`).
2. **Honest Ring & Scale Track:**
   - `scale == 1` (`R_Z_hardware`, `ring_validity == "all_unital_rings_incl_char2"`): holds verbatim over every unital ring including characteristic 2.
   - `scale > 1` (`R_Q_algebraic`, `Z[1/2]` or `Z[1/s]`): ranked strictly on the Algebraic track, never against `s = 1` hardware records.
3. **Strict Improvement (or Secondary Tie-Break):** Strictly lowers `R` below the current verified record for that `(target_id, track)`—or ties `R` while strictly reducing addition complexity `nnz` or achieving pure ternary `max|c| == 1`.
4. **CC0-1.0 Dedication:** All submitted witnesses and resulting Lean 4 certificates are dedicated to the public domain (`CC0-1.0`) so anyone worldwide can verify and reuse them.
5. **Literature Novelty Candor:** Lean 4 certifies *arithmetic correctness*, not literature search. Every record carries an explicit `novelty.status` (`best-known-to-us`, `matches-optimal`, `externally-reviewed`, `disputed`, `superseded`, or `withdrawn`). If prior art exists in the literature for the same `(algebra, ring, scale)`, open a **Prior-Art Challenge** issue—we update credits and status transparently.
6. **Claims Match Their Evidence:** Say whether a claim is **proved in Lean**, **computed**, **measured**, or **conjectured**. If one goes further than its evidence, follow [`CORRECTIONS.md`](CORRECTIONS.md).

---

## 2. Solver Benchmarks (Fighter ABI v2 & Autonomous Evolution)
When comparing search algorithms (not just publishing a static witness):
1. **No Hardcoded Solutions:** A solver benchmarked on target `X` MUST NOT embed precomputed lookup tables or hardcoded decompositions for `X`. (Starting from a declared shared warm-start seed via `--init-witness` is allowed *only* when explicitly reported as `warm_started: true` and given identically to all contenders.)
2. **Sandbox Compliance:** Every WASM fighter MUST pass `node tests/verify_wasm_abi.mjs --wasm <file>` (`<= 4 MB` static linear memory, zero `memory.grow`, strict 2-function import allowlist `env.js_now_ms` & `env.js_on_drop`, exact `BigInt errs === 0`).
3. **Reproducible Multi-Seed Reporting:** Report exact target ID, `init_R`, seed list, wall-clock budget per seed, thread count, `wasm_sha256`, and full per-seed results (never cherry-pick a single lucky seed out of 1,000 unreported runs).

---

## 3. Data-Only CI Security Policy
Automated pull-request verification (`.github/workflows/verify-witness-pr.yml`) runs strictly on `pull_request` (never `pull_request_target`) with read-only permissions (`contents: read`), enforces strict payload size (`<= 2 MB`), array entry (`<= 2,000,000`), and integer bit-length (`<= 4096 bits`) caps **before** arithmetic, and NEVER executes contributor code.
