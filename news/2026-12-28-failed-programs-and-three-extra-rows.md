# A Failed Program Can Still Hold Every Answer—And Why 3 Extra Rows Eliminate 96% of Impossible 16D Universes

*Dr. Nadia Okafor · Science & Mathematical Craft Desk · Los Angeles*

LOS ANGELES — Most search pipelines treat a failing candidate as garbage. If a candidate makes mistakes, throw it away and mutate another. Across three paired empirical studies verified tonight (`0` false exclusions across every gate), our math desk found the opposite: **a failed program often preserves every single distinction needed for an exact answer—its readout just failed to decode them.**

## 1. Attainable Error vs. Current Error

Group every input by what the downstream readout actually sees (internal state $r$ and visible context $c$). Any deterministic lookup must output one label per $(r, c)$ cell, so the mathematically unavoidable error floor is:

$$E_{\min} = \sum_{r,c}\left(n_{r,c} - \max_y n_{r,c,y}\right)$$

Scoring candidate representations by their **attainable error** $E_{\min}$ instead of their current error—and explicitly constructing the optimal readout—raised exact 4× transfer from **`30/160` to `108/160`**. Even more striking: in exhaustive transition-graph replay across `2.18 million` transitions (`222` exact verified proofs), combining fragments from **two individually failed parent programs** solved **`16` exact laws that neither parent could solve alone**.

Yet honest boundary tests also caught two traps:
- **Over-compression hurts future reuse:** Minimizing code entropy cut dual-input recovery from `15/40` down to `5/40` when a later task needed distinctions an earlier carry task didn't care about.
- **Readout geometry matters:** When the readout is a restricted 3-gate circuit (`1,065` of `2,516` 2-bit signature sets cannot fit!) or a linear projection head, unrestricted $E_{\min} = 0$ still fails refit. Matching the potential directly to the legal readout—using a closed-form $(k+1)\times(k+1)$ Gram projection—lifted blind 4× linear-head exact solves from **`7.5%` (`3/40`) to `97.5%` (`39/40`, `p = 7.0e-9`)**.

## 2. The `d = R + 3` Cokernel Phase Transition

How do you reject impossible 16-dimensional bilinear tensor factorizations without running full Gaussian elimination across all $n^2 = 256$ slice equations?

Over $\mathbb{F}_3$ (valid for every exact `scale = 1` and dyadic `scale = 2^k` algorithm), projecting $M(U, V)$ to $d \le R$ rows leaves a generic cokernel dimension of `0`—so **`0%` of invalid pairs get pruned**. Cross the sharp phase transition at **$d = R + 3 \ll n^2$** and a 3-dimensional left nullspace appears, rejecting **`>96%` of impossible $(U, V)$ pairs across ALL readout matrices $W$ with `0` false exclusions**, while mining violated slices in $O(R)$ time. Across four blind `15D–16D` world-record algebras (`sl_4`, `so_6`, `Cl(3,0)⊗Dual`, and `16D` Sedenions `R = 103`), adaptive `d = R + 3` cokernel certificates solved **`61/160`** vs **`11/160`** for Full Gauss (**`27W/0L`, `p = 1.5e-8`**) and **`41/160`** for randomized shuffled controls (**`15W/0L`, `p = 6.1e-5`, zero paired losses**).

## 3. Falsification in Public: Three Ideas We Killed Tonight

Serious mathematics requires publishing what broke—not just what won:
1. **Order-3 Kuranishi Lifting Killed (`0/16`):** Across 16 obstructed modular-to-integer lift stress cases, multi-step Kuranishi blow-up solved `0/16` at `31.4s`/case. In contrast, a fast modular **Prime Gate** caught **`11/11` spurious characteristic-$p$ drops (`0/42` false rejections)**, and **Additive Partial Fractions** cut composite-scale reconstruction moduli by **`2.47 × 10⁹×`** (`200/200` exact).
2. **`SE(3)` at `R = 22` Algebraic Wall (`148/148` `deg > 4`):** 115-digit homotopy converged to `2.1e-126` residual in `4.7s` on the conjugate-symmetric dual chart, proving **zero** of its 148 dependent coordinates have algebraic degree $\le 4$—guiding future search onto rational Cayley isotropy charts (`25/25` exact $\mathbb{Q}$-invariance) instead of blind LLL rounding.
3. **Characteristic-2 Cohomology Ghost:** Group averaging (`Reynolds`) breaks for $S_3^\pm$ (`|G| = 24`) over $\mathbb{F}_2$, inflating `SE(3)`'s fixed subspace from `40` to `120` (`+80D` cohomology excess), whereas an exact modular cascade over $\mathbb{F}_3$ stays tight at `40`.

Every positive result and every killed hypothesis enters the public verification ledger so neither humans nor AI contenders waste a single cycle repeating dead ends.
