# Gift 005 — Rank-to-Silicon Shared-Addition SLPs & C99 / 128-Bit SIMD Kernels (`32D Cl(4,1)` & `Conv32`)

**Voluntary Offering (`optional_offering: true`) · Code: `Apache-2.0` · Mathematical Witnesses & SLPs: `CC0-1.0`**

## Scope & Honest Measurement Note

Bilinear multiplication rank ($R$) is an exact, hardware-independent mathematical invariant verified by RANKRING's referee. **Fewer multiplications do not automatically produce faster machine code.** Turning a low-rank witness into a wall-clock speedup requires:
1. Extracting shared linear subexpressions (`U`, `V`, `W` straight-line programs) so linear-combination additions do not overwhelm the saved multiplications,
2. Fusing row greatest-common-divisors into power-of-2 shift multipliers so `U`, `V`, `W` stay pure ternary `{-1, 0, +1}`, and
3. Matching the scale track (`s = 1` vs `s = 2, 4`) to the target CPU's shift and SIMD execution ports.

This voluntary `GIFT/` package ships the compiled C99 / 128-bit SIMD (`v4i32` / ARM64 NEON / x86 SSE4) kernels and straight-line program DAGs alongside an automated C99 + `BigInt` + noncommutative $M_3(\mathbb{Z})$ verifier (`verify_rank_to_silicon.py`), keeping hardware-specific benchmarks cleanly separated from the Proof Wall.

## Included Kernels & Measured Apple Silicon (`clang -O3`, ARM64) Reference Timings

| Kernel | Dims | Scale | Muls ($R$ vs Naive) | Compiled Shared Adds `[U, V, W]` | Total Unfused Ops | Reference ARM64 Timing (`clang -O3`) |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| `cl41_r147_s4_scalar` | `32×32×32` | `4` (`>>2`) | **`147`** vs `1,024` (`-85.6%`) | **`833`** (`[225, 230, 378]`) | **`980` (`< 1,024` FMAs)** | **`261.3 ns` vs `605.5 ns` (`2.32×` scalar)** |
| `cl41_r192_s1_simd4` | `32×32×32` | `1` (exact) | **`192`** vs `1,024` (`-81.3%`) | **`847`** (`[202, 236, 409]`) | `1,039` (`0` shifts) | **`241.3 ns` vs `538.1 ns` (`2.23×` 4-way NEON)** |
| `conv32_s4_r16` | `16×4×9` | `4` (`>>2`) | **`16`** vs `36` (`-55.6%`) | **`72`** (`[32, 12, 28]`) | `88` | `1.19×–1.32×` packed NEON (`C >= 64×64`) |
| `conv32_s1_r21` | `16×4×9` | `1` (exact) | **`21`** vs `36` (`-41.7%`) | **`74`** (`[31, 10, 33]`) | `95` (`0` shifts) | Exact over all unital rings incl. `char 2` |

### Barrel-Shifter vs. ASIMD Shift-Port Asymmetry
On scalar ARM64 integer ALUs, `ADD`/`SUB` instructions fold barrel-shifted register operands for free, so two-shift `s = 4, R = 147` (`980` total ops) beats division-free `s = 1, R = 192` (`261.3 ns` vs `284.9 ns`). On 4-way ARM64 NEON (`int32x4`), vector `ADD`/`SUB` lacks shifted-register operands, so division-free `s = 1, R = 192` (`0` shifts, depth `31` vs `45`) wins (`241.3 ns` vs `281.2 ns`).

### Companion Scoped Local-Obstruction Certificate (`<5,5,5>` at `R = 93`)
Also shipped under [`../../docs/proofs/matmul_5x5_local_obstructions.lean`](../../docs/proofs/matmul_5x5_local_obstructions.lean) is a standalone zero-Mathlib Lean 4.35.0 proof of the $\mathbb{P}^1(\mathbb{F}_3)$, $\mathbb{P}^2(\mathbb{F}_3)$ (`2,380`- and `8,568`-multiset cones), and $\mathbb{P}^3(\mathbb{F}_3)$ (`40`-line `Sum >= 136`) local-window obstructions used by the sweep that closed `100%` of `5`-slot (`0 / 155,913,849`) and priority output-rank `<= 3` `6`-slot (`0 / 2,073`) local windows on `<5,5,5>` (`R = 93`). The sweep itself was computed exhaustively mod 3 by C++ and Python programs; the Lean file proves its key counting and cone steps, not the per-window slice ranks. Those results rule out specified local window moves, not global lower-rank `<5,5,5>` decompositions.

## Run Verification & Local Benchmark

```bash
python3 GIFT/005_rank_to_silicon_c99_neon/verify_rank_to_silicon.py --selftest
cc -O3 -std=gnu99 GIFT/005_rank_to_silicon_c99_neon/cl41_cga32_silicon.c -o /tmp/cl41_bench && /tmp/cl41_bench --bench
```
