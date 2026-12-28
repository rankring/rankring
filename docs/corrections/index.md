# RANKRING — Corrections

> Claims that went further than their evidence, and what is true instead. Procedure: https://github.com/rankring/rankring/blob/main/CORRECTIONS.md

## COR-001: 5x5 matrix multiplication: the five-slot closure is computed, not machine-checked

2026-12-28 · scope · accepted, repair in progress

- **Claimed:** Machine-checked impossibility: 0 of 155,913,849 five-slot <5,5,5> windows survive. The header of matmul_5x5_local_obstructions.lean said its theorems close 100% of them, and 100% of the 2,073 priority six-slot windows.
- **What is true:** The closure was computed exhaustively mod 3 by C++ and Python programs, with key steps proved in Lean. The Lean file proves the counting and cone lemmas; the list of windows and the slice ranks of each window come from the programs. Being mod 3, the result also covers integer scale = 1 formulas. It is local to three R = 93 schemes and is not a lower bound on rank. The R = 93 record itself is unaffected.
- **Evidence:** computed mod 3, with key steps proved in Lean
- **Spotted by:** Claude
- **Stories affected:** https://rankring.org/stories/155m-five-slot-sweep-epfl-263/, https://rankring.org/stories/zero-of-155m-closed-188x-silicon/, https://rankring.org/stories/zorn-21-lut6-128-cise-64-0/, https://rankring.org/stories/cl41-162-sedenions-101-ten-ai-scope/
