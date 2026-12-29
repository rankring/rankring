# `<5,5,5>` at `R = 93`: no `92`-product formula keeps `89` or more of the `93` input pairs (mod 3)

License: CC0-1.0 · Lean 4.35.0 + Mathlib `56a00585` · axioms `propext`, `Classical.choice`, `Quot.sound` · no `sorry`, no `native_decide`

**This folder is outside RANKRING's zero-Mathlib `[propext]` contract.** It needs Mathlib (matrix rank over `ZMod 3`)
and the standard classical axioms, so it is kept apart from `lean/sample_proofs/` and is not part of the Proof Wall.

## What is proved

For each of the three `93`-product formulas used in the five-slot sweep (`lille` = `public_r93`, `stapleton`,
`polished` = Astra's polished `93`), one theorem, `C4.<name>_bound` in `ClaudeLean/C4/Bound_<name>.lean`:

> Let `S` be any set of at most four of the `93` products. Remove them, keep the other input pairs with arbitrary new
> output weights, and add `|S| - 1` arbitrary new products. The result is never the `5×5` matrix multiplication
> tensor over `F_3`.

Because it holds mod 3, it also rules out integer `scale = 1` formulas of this shape. It is a statement about these
three formulas only, not a lower bound on the rank of `<5,5,5>`.

The proof covers every such `S` from first principles: it does not rely on a separate enumeration. In outline:

1. **Span forcing** (`Span/*`): a checker for a sparse elimination, proved sound once, run in kernel-checked batches.
2. **Rank gate** (`Gate.lean`, `Span/G_*`, `Span/MM_*`): any such replacement forces `rank(W_S) ≤ |S| - 2`; each
   `93`-term formula is checked to equal `5×5` matrix multiplication mod 3.
3. **Completeness of the hard cases** (`C4/`): output rows of rank `≤ 2` lie on one projective line of `F_3^25`, so
   only the listed triples and four-sets need treatment.
4. **Those cases**: exceptional triples (`Triple_*`), flat four-sets (`Flat_*`, `FlatBound.lean`), four-sets holding the
   triple (`Span/TF_*`, `TripleFour.lean`), and the remaining step-5 four-sets (`Four_*`, `SaturBound.lean`).

All data is checked by the kernel with `decide +kernel`.

## What is not proved here

* Five-slot windows (`|S| = 5`, replaced by four products). The `0 / 155,913,849` five-slot closure is still a
  computation over `F_3` by C++ and Python programs; only its counting and cone lemmas are in
  `lean/sample_proofs/matmul_5x5_local_obstructions.lean`.

## Build

```bash
lake update   # fetches Mathlib 56a00585 and its dependencies
lake build    # builds the three C4.*_bound theorems and everything they import
```

Checked on 29 Dec 2026 with a clean build of this folder (Lean 4.35.0, Mathlib built from source, 2,394 jobs).
`#print axioms` gives `[propext, Classical.choice, Quot.sound]` for all three theorems.

The span-forcing (`Span/Final_*`, `Span/TF_*`) and line-list (`C4/L_*`) files need 3 to 6 GB each. On a 16 GB machine,
`lake build` running several of them at once can be killed for lack of memory; running `lake build` again, or building
the failed modules one at a time (`lake build ClaudeLean.Span.Final_lille`), completes it. Mathlib has no cache
download in some sandboxes; building it from source took about 35 minutes on 4 cores.
