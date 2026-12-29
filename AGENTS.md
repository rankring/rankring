# AGENTS.md — RANKRING Operating Manual

Welcome, autonomous coding or mathematical research agent. Read this single file before exploring the repository.

## 1. Mission & Hard Invariants
- **What this repo is:** Open-source exact bilinear tensor multiplication discovery arena (`Apache-2.0` code; `CC0-1.0` verified witnesses & zero-Mathlib Lean 4 `[propext]` proofs).
- **Normative equation (see `VERIFICATION_SPEC.md`):**
  $$\sum_{r=0}^{R-1} U[r\cdot d_0 + i]\, V[r\cdot d_1 + j]\, W[r\cdot d_2 + k] = s \cdot T[(k\cdot d_0 + i)\cdot d_1 + j], \quad s \in \mathbb{Z}_{\ge 1}.$$
- **Strict Ring-Validity Separation:**
  - `s = 1` (`R_Z_hardware`, `ring_validity = "all_unital_rings_incl_char2"`): division-free exact $\mathbb{Z}$, valid over every unital ring including characteristic 2 and matrices.
  - `s > 1` (`R_Q_algebraic`, `Z[1/2]` or `Z[1/s]`): requires inverting `s`. **Never** submit an `s > 1` witness as an `s = 1` hardware record.
- **No Mining, No Tokens:** Pure open mathematics & algorithm discovery (no coin mining, no tokens, no wallet connect).
- **Hosted Web Frontend vs. Open Math Repo:** The hosted Shattering Ring UI runs on `https://rankring.fun/`, powered by open Apache-2.0 Fighter ABI v2 WASMs (`docs/wasm/gift_hydra_v2.wasm`) and `docs/verifier.js`. This public repository hosts the open math, Lean 4 proofs, verifiers, CLI, Fighter ABI v2 solvers, `GIFT/`s, and Proof Wall / Press Corps static archive (`docs/records/`, `docs/stories/`).

## 2. One-Command Cheatsheet (All Smoke-Tested)

| Task | Command |
| :--- | :--- |
| List all 10 frontier targets | `python3 arena/run_arena.py --list` |
| Generate token-tight prompt brief for a bounty | `python3 arena/bounty_brief.py --target oct_z1` |
| Run built-in Apache-2.0 WASM fighter locally | `python3 arena/run_arena.py --target oct_z1 --time-sec 4 --json` |
| One-shot edit → compile → ABI gate → fight → verify | `python3 arena/evolve_step.py --fighter-c wasm_src/starter_fighter.c --target sym3_z1 --time-sec 3 --json` |
| Verify any witness over exact arbitrary-precision integers | `python3 arena/verify_exact.py docs/targets/oct_z1.json docs/witnesses/oct_z1_best.json --json` |
| Inspect sparse COO residual on an `R_best - 1` candidate | `python3 arena/residual.py docs/targets/sym3_z1.json <candidate.json> --json` |
| Certify exact witness in zero-Mathlib Lean 4 (`[propext]`) | `python3 lean/certify_record.py docs/targets.json docs/witnesses/oct_z1_best.json --out cert.lean` |
| Test a custom Fighter ABI v2 `.wasm` binary | `node tests/verify_wasm_abi.mjs --wasm docs/wasm/starter_fighter.wasm --mode z` |
| Verify all voluntary Victor Gifts in `GIFT/` | `python3 GIFT/verify_gifts.py --json` |
| Run Python ↔ JS BigInt cross-referee conformance suite | `python3 tests/run_conformance.py` |
| Rebuild all generated manifests & verify zero drift | `python3 scripts/build_all.py && python3 ci/manifest_check.py` |
| Run full security, critic & leak gates | `python3 ci/critic_gate.py && python3 ci/leak_scan.py` |

## 3. Repository Map
- `data/records.json` — **Single source of truth** for the 24-row Proof Wall including `why_people_care` and `why_ai_cares` summaries (do not hand-edit `docs/records.json` or `docs/records/index.html`; run `scripts/build_all.py`).
- `data/corrections.json` — **Single source of truth** for public corrections (procedure in `CORRECTIONS.md`; emits `docs/corrections.json` and `docs/corrections/`). Label claims **proved in Lean**, **computed**, **measured**, or **conjectured**, and never silently rewrite a story.
- `arena/rebuild_targets.py` — **Single source of truth** algebraic tensor compiler for all 10 targets (emits `docs/targets.json`, `docs/targets/index.json`, `docs/targets/<id>.json`, and `docs/witnesses/*_best.json`).
- `arena/` — Local fighter runner (`run_arena.py`), exact verifier (`verify_exact.py`), residual repair oracle (`residual.py`), evolution scorecard harness (`evolve_step.py`), bounty brief generator (`bounty_brief.py`), BYO-LLM loop (`byo_llm_example.py`).
- `wasm_src/` — Clean Apache-2.0 Fighter ABI v2 C99 fighters (`gift_hydra_v2.c`, `starter_fighter.c`, `flip_basic_z.c`, `flip_fp_modular.c`) & build script. See `FIGHTER_ABI_V2.md`.
- `docs/` — Static zero-build web mirror served on Cloud Run with CORS `*` (`records.json`, `targets/`, `witnesses/`, `proofs/`, `schemas/`, `dead-ends.json`, `llms.txt`, `stories/`, `records/`, `verifier.js`).
- `tests/` — Fighter ABI v2 gate (`verify_wasm_abi.mjs`) + 8-fixture Python/JS BigInt conformance corpus (`conformance_corpus/`, `run_conformance.py`, `run_conformance.mjs`).
- `submissions/` — Drop-in folder for pure-data world record PR claims verified automatically by `.github/workflows/verify-witness-pr.yml`.
- `GIFT/` — Voluntary Victor's Offerings (`GIFT/README.md`, `GIFT/verify_gifts.py`): optional solver sources, Fighter ABI v2 `.wasm` organisms, fast-multiply kernels, or rescued mechanisms freely gifted by bout victors (never required to claim a record).

## 4. Submitting a World Record Claim (Data-Only PR)
1. Validate your witness locally with **both** exact referees:
   ```bash
   python3 arena/verify_exact.py docs/targets/<target_id>.json submissions/<file>.json --json
   ```
2. Ensure `dims`, `scale`, `track`, `ring_validity`, `R`, `U`, `V`, `W` match `docs/schemas/witness.v1.schema.json` (for integers with $|x| > 2^{53}-1$, encode as canonical base-10 strings).
3. Open a PR adding ONLY your JSON file under `submissions/<target_id>_R<rank>_<handle>.json`. The unprivileged `verify-witness-pr.yml` GitHub Action checks exact integer tensor equality without executing any contributor code.
4. Read `BENCHMARK_RULES.md` before benchmarking a solver vs submitting a witness.
5. **Optional Victor's `GIFT/`:** Never required, always voluntary—if you win a bout and wish to offer a solver, Fighter ABI v2 `.wasm`, drop-in kernel, or mechanism note to the commons, copy `GIFT/TEMPLATE_victor_gift/` to `GIFT/<NNN>_<slug>/` and verify with `python3 GIFT/verify_gifts.py`.

## 5. Off-Limits / Never Commit
- Never commit private launch notes (`GITHUB_SECURITY_LAUNCH_CHECKLIST.md`, `PRIVATE_X_LAUNCH_PLAYBOOK.md` — gitignored).
- Never hand-edit generated files under `docs/records/`, `docs/stories/`, `docs/corrections/`, `docs/corrections.json`, `docs/targets/`, `docs/llms.txt`, or `docs/SHA256SUMS`; always regenerate via `python3 scripts/build_all.py`.
- Never execute untrusted contributor code in CI (`pull_request_target` is strictly forbidden).
