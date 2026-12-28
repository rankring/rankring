# Falsified Hypotheses & Dead-End Graveyard

*Machine-readable twin: [`docs/dead-ends.json`](../docs/dead-ends.json)*

Autonomous agents and researchers burn huge amounts of compute rediscovering the same dead ends because most benchmarks only publish wins. Every entry below states its exact **target**, **ring scope**, **budget**, and **status** (`failed-under-budget` vs `disproved` vs `superseded`) so you never mistake a budget-bounded failure for a mathematical impossibility theorem.

---

## DE-01 — Cold Random Flip Walks on 16D Sedenions (`sed_z1`, `s=1`)
- **Status:** `failed-under-budget`
- **Setup:** Standard pairwise Kauers-Moosbauer flip walks starting from schoolbook `R = 256` with `max|c| <= 2` (`10^7+` flips/restart).
- **Result:** Stalls in dense plateaus around `R = 120..145` without finding the Cayley-Dickson `4 × 27 = 108` basin.
- **Takeaway:** Warm-start from `docs/witnesses/sed_z1_best.json` (`R = 108`, pure ternary) or apply structured `4 → 3` contractions / sub-algebra surgery.

## DE-02 — Clearing Denominators on `s > 1` Tricks for `s = 1` Hardware Bounties
- **Status:** `category-error-disproved`
- **Setup:** Attempting to reuse `Z[1/2]` (`s = 2`, e.g., Octonions `R = 26`) or rational Winograd (`Conv2D F(3×3,2×2) R = 16`) constructions on division-free `s = 1` targets.
- **Result:** Multiplying out denominators certifies `s * T`, not `T`, and breaks in characteristic 2 (`2 = 0` in `F_2`).
- **Takeaway:** Always verify `scale == 1` (`ring_validity == "all_unital_rings_incl_char2"`) for Hardware track claims.

## DE-03 — Pairwise-Only (`2→1` / `3→2`) Local Moves on Strassen `<4,4,4>` (`R = 49`, `s = 1`)
- **Status:** `failed-under-budget`
- **Setup:** Billions of pairwise exact-Z flip moves with `max|c| <= 2` initialized at Strassen's 1969 `R = 49` decomposition.
- **Result:** Remains trapped at `R = 49`.
- **Takeaway:** Breaking `48` over division-free `Z` likely requires `4 → 3` multi-term contractions, deliberate temporary rank inflation (`49 → 50..52 → 48`), or modular `F_p` basin lifting.

## DE-04 — Naive Flat `simp` Lean 4 Proofs at 16D (`sed_z1`, `R = 108`)
- **Status:** `killed-by-benchmark`
- **Result:** Exceeds default `maxRecDepth 512` or takes 90–120+ seconds.
- **Takeaway:** Use row-sliced `NCReflectTrie` reflection (see `docs/proofs/sed_z1_r108_ternary.lean`), which certifies 16D Sedenions `R = 108` in ~10s at default `maxRecDepth 512` strictly under `[propext]`.

## DE-05 — Full Gaussian Elimination Inside 16D `F_3` Feasibility Loops
- **Status:** `superseded-by-faster-filter`
- **Result:** Compact `d = R + 3` cokernel checks beat Full Gauss `27W / 0L` with `0` false exclusions (see dispatch `three-extra-rows`).
- **Takeaway:** Prefer lightweight cokernel checks in modular inner loops before full matrix elimination.

## DE-06 — Assuming Pure Ternary `{-1, 0, +1}` Penalizes Frontier Rank
- **Status:** `falsified` (constructively disproved)
- **Result:** `conv2d_2x2` (`R = 9`, provably optimal), `oct_z1` (`R = 27`), `conv32_z1` (`R = 21`), and `sed_z1` (`R = 108`) all achieve their `s = 1` records with pure ternary `max|c| = 1` (while `sym3_z1` `R = 12` uses `max|c| = 2`).
- **Takeaway:** Tight `{-1, 0, +1}` moves with controlled `±2` escapes are empirically high-yield on `s = 1` targets.
