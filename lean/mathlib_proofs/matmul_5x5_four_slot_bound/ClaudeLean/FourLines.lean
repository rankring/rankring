import ClaudeLean.SliceBound

/-!
# Four functionals of a plane over `ZMod 3`

For functionals `α, γ` and the four combinations `α, γ, α+γ, α+2γ`, any vector pairs
nontrivially with at most three of them. Hence `m` new terms give at most `3 m`
nonzero pairings in total, and four slice bounds summing to `3 m + 1` are impossible.
-/

open Finset

namespace ClaudeLean

theorem zmod3_at_most_three (x y : ZMod 3) :
    (if x ≠ 0 then 1 else 0) + (if y ≠ 0 then 1 else 0) + (if x + y ≠ 0 then 1 else 0) +
      (if x + 2 * y ≠ 0 then 1 else 0) ≤ 3 := by
  revert x y; decide

variable {C κ : Type*} [Fintype C] [Fintype κ] [DecidableEq κ]

def pairCount (w' : κ → C → ZMod 3) (ℓ : C → ZMod 3) : ℕ :=
  (Finset.univ.filter (fun j => ∑ c, w' j c * ℓ c ≠ 0)).card

theorem four_count_le (w' : κ → C → ZMod 3) (α γ : C → ZMod 3) :
    pairCount w' α + pairCount w' γ + pairCount w' (α + γ) + pairCount w' (α + 2 • γ) ≤
      3 * Fintype.card κ := by
  classical
  unfold pairCount
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hconst : 3 * Fintype.card κ = ∑ _j : κ, 3 := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  rw [hconst]
  refine Finset.sum_le_sum (fun j _ => ?_)
  have e3 : ∑ c, w' j c * (α + γ) c = (∑ c, w' j c * α c) + ∑ c, w' j c * γ c := by
    simp [mul_add, Finset.sum_add_distrib]
  have e4 : ∑ c, w' j c * (α + 2 • γ) c = (∑ c, w' j c * α c) + 2 * ∑ c, w' j c * γ c := by
    simp [mul_add, Finset.sum_add_distrib, Finset.mul_sum, two_mul, add_mul, mul_two]
  rw [e3, e4]
  exact zmod3_at_most_three _ _

end ClaudeLean
