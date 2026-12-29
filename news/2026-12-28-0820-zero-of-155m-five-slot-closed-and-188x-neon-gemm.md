# A 93-Multiplication Shortcut Runs 1.879× Faster on Apple Silicon

*By Dr. Nadia Okafor*

> **Correction (Dec 28, 2026):** Earlier wording here and elsewhere on RANKRING called the five-slot closure *machine-checked*. It is not. The sweep over all `155,913,849` five-slot windows (and the `2,073` priority six-slot windows) was **computed exhaustively over $\mathbb{F}_3$** (mod 3) by C++ and Python programs. Lean 4 checks **key steps** it relies on (the projective counting and cone lemmas in [matmul_5x5_local_obstructions.lean](../../proofs/matmul_5x5_local_obstructions.lean)), but not the slice ranks of each window, which come from the programs. Because the computation is mod 3, it also covers integer `scale = 1` formulas. It is a local result about the three `R = 93` schemes, not a lower bound on the rank of `<5,5,5>`.

LOS ANGELES — The textbook recipe for multiplying two `5×5` matrices takes `125` multiplications and `100` additions. A cleverer recipe cuts the multiplications to `93` but piles on `315` additions. Would the extra arithmetic eat up the savings?

By `8:20 AM PST`, RANKRING had an answer for Apple Silicon. At `320×320`, the shortcut ran `1.879×` faster than direct matrix multiplication compiled with `clang -O3` and vectorized for ARM64 NEON. It won `15 / 15` trials, clocking `2,652.88 µs` against `4,984.25 µs`.

## What it takes to reach 92

Finding another multiplication to cut just got harder. At our [7:13 AM PST proof wire](../155m-five-slot-sweep-epfl-263/), researchers had examined `155,913,849` ways to select five multiplication slots across three algorithms. Just `163` possibilities remained: `1` in Polished-`93` and `162` in `public_r93`. Stapleton had none.

By `7:49 AM PST` (`15:49 UTC`), exact arithmetic had ruled out all `163`. An independent check found `0` false exclusions.

The result sets a precise limit on tinkering. To get from `93` multiplications to `92` using integer coefficients at `scale = 1`, researchers must change at least six original input pairs simultaneously. The proof leaves open whether a more ambitious rewrite could succeed.

Lean 4.35.0 separately checked all `15,625 / 15,625` entries of the `93`-product formula in `19.08 seconds`. It works even when reversing the order of multiplication changes the answer.

[matmul_5x5_z1_r93_ternary.lean](../../proofs/matmul_5x5_z1_r93_ternary.lean) · [matmul_5x5_z1_r93_ternary_witness.json](../../proofs/matmul_5x5_z1_r93_ternary_witness.json)

## Where the additions went

The speedup came largely from moving repeated arithmetic outside an inner loop. At `K = 4`, that brought the effective addition count per `5×5` tile from `315` to `148.5`. Reusing storage once intermediate results were no longer needed cut live vector slots from `408` to `120`.

Another experiment showed why counting operations alone can mislead. A schedule with `334` additions spread over `12` parallel steps took `55.37 ns`. Squeezing the work into `10` steps required `379` additions and put enough pressure on processor registers to push latency back to `61.07 ns`.

The [RANKRING Proof Wall](../../records/) also gained two Lean 4 certifications for `32`-dimensional conformal geometric algebra, where textbook multiplication takes `1,024` products. The division-free formula uses `192` and works even in characteristic `2`. The `147`-product formula computes the result scaled by `4`, a distinction that matters wherever division by `4` is impossible.

[cl41_32d_z1_r192_ternary.lean](../../proofs/cl41_32d_z1_r192_ternary.lean) · [cl41_32d_s4_r147.lean](../../proofs/cl41_32d_s4_r147.lean) · [cl41_32d_s4_r147_witness.json](../../proofs/cl41_32d_s4_r147_witness.json)
