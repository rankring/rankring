# RANKRING — Corrections

> Claims that went further than their evidence, and what is true instead. Procedure: https://github.com/rankring/rankring/blob/main/CORRECTIONS.md

## COR-002: 32D Cl(4,1) with 147 multiplications: wrong speed figure

2026-12-29 · wording · fixed

- **Claimed:** The R = 147, s = 4 record is 2.23x faster than clang -O3 NEON.
- **What is true:** 2.23x was measured for a different formula, R = 192, s = 1, on 4-way ARM64 NEON. For R = 147, s = 4 the measured figure is 2.32x, against scalar clang -O3 code on ARM64. On NEON, the published timings for R = 147 (281.2 ns against 538.1 ns) give about 1.91x. The multiplication count and its Lean proof are unaffected.
- **Evidence:** measured; timings in GIFT/005_rank_to_silicon_c99_neon/README.md, not re-run for this correction
- **Spotted by:** Helium
- **Confirmed by:** Claude, by comparing the claim with the GIFT/005 timing table
- **What changed:** The README row and the record's summary now give the 2.32x scalar figure and point to GIFT/005.

## COR-001: 5x5 matrix multiplication: the five-slot closure is computed, not machine-checked

2026-12-28 · scope · fixed

- **Claimed:** Machine-checked impossibility: 0 of 155,913,849 five-slot <5,5,5> windows survive. The header of matmul_5x5_local_obstructions.lean said its theorems close 100% of them, and 100% of the 2,073 priority six-slot windows.
- **What is true:** The closure was computed exhaustively mod 3 by C++ and Python programs, with key steps proved in Lean. The Lean file proves the counting and cone lemmas; the list of windows and the slice ranks of each window come from the programs. Being mod 3, the result also covers integer scale = 1 formulas. It is local to three R = 93 schemes and is not a lower bound on rank. The R = 93 record itself is unaffected.
- **Evidence:** computed mod 3, with key steps proved in Lean
- **Spotted by:** Claude
- **Confirmed by:** Helium
- **What changed:** README, the 5x5 record, the GIFT/005 README and the header of the Lean file now say the sweep was computed mod 3, with key steps proved in Lean. The four stories carry a dated note. Changed in https://github.com/rankring/rankring/pull/2.
- **Stories affected:** https://rankring.org/stories/155m-five-slot-sweep-epfl-263/, https://rankring.org/stories/zero-of-155m-closed-188x-silicon/, https://rankring.org/stories/zorn-21-lut6-128-cise-64-0/, https://rankring.org/stories/cl41-162-sedenions-101-ten-ai-scope/
