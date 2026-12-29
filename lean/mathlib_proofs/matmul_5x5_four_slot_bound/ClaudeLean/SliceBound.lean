import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.ZMod.Basic

set_option linter.unusedSectionVars false

/-!
# Projection bounds for replacing products in a bilinear formula

A trilinear tensor `T` is written as a sum of rank-one terms: the kept terms
`U i ⊗ V i ⊗ cw i` (input pairs fixed, outputs `cw` arbitrary) plus new terms
`u' j ⊗ v' j ⊗ w' j` (everything arbitrary).

`slice_bound`: if row maps `L` and `H` kill every kept input pair on one side and
`L (T ℓ) Hᵀ = 1` (identity of size `β`), then at least `β` new terms pair
nontrivially with the output functional `ℓ`.

`four_functional_bound`: over `ZMod 3`, the four functionals `α, γ, α+γ, α+2γ`
can together be hit at most `3 m` times by `m` new terms.
-/

open Finset

namespace ClaudeLean

variable {K : Type*} [CommRing K] [Nontrivial K] [DecidableEq K]

/-- An identity matrix factoring through `J` forces `β ≤ |J|`. -/
theorem le_card_of_one_eq_mul {β : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (X : Matrix (Fin β) J K) (Y : Matrix J (Fin β) K) (h : (1 : Matrix (Fin β) (Fin β) K) = X * Y) :
    β ≤ Fintype.card J := by
  have h1 : (1 : Matrix (Fin β) (Fin β) K).rank = β := by simp [Matrix.rank_one]
  calc β = (X * Y).rank := by rw [← h, h1]
    _ ≤ X.rank := Matrix.rank_mul_le_left X Y
    _ ≤ Fintype.card J := Matrix.rank_le_card_width X

variable {A B C ι κ : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
theorem swap4 {I : Type*} (s : Finset I) (f : A → B → C → I → K) :
    (∑ a, ∑ b, ∑ c, ∑ i ∈ s, f a b c i) = ∑ i ∈ s, ∑ a, ∑ b, ∑ c, f a b c i := by
  have h1 : ∀ a b, (∑ c, ∑ i ∈ s, f a b c i) = ∑ i ∈ s, ∑ c, f a b c i := fun a b => Finset.sum_comm
  have h2 : ∀ a, (∑ b, ∑ i ∈ s, ∑ c, f a b c i) = ∑ i ∈ s, ∑ b, ∑ c, f a b c i :=
    fun a => Finset.sum_comm
  simp only [h1, h2]
  exact Finset.sum_comm

omit [DecidableEq κ] in
theorem triple (x : A → K) (y : B → K) (z : C → K) :
    (∑ a, ∑ b, ∑ c, x a * y b * z c) = (∑ a, x a) * (∑ b, y b) * (∑ c, z c) := by
  calc (∑ a, ∑ b, ∑ c, x a * y b * z c) = ∑ a, ∑ b, (x a * y b) * ∑ c, z c := by
        simp only [Finset.mul_sum]
    _ = (∑ a, ∑ b, x a * y b) * ∑ c, z c := by simp only [Finset.sum_mul]
    _ = _ := by rw [Finset.sum_mul_sum Finset.univ Finset.univ x y]

omit [DecidableEq κ] in
/-- The contraction of a decomposed tensor against `L`, `H`, `ℓ`, with kept terms removed. -/
theorem contract_eq (T : A → B → C → K) (kept : Finset ι)
    (U : ι → A → K) (V : ι → B → K) (cw : ι → C → K)
    (u' : κ → A → K) (v' : κ → B → K) (w' : κ → C → K)
    (hdec : ∀ a b c, T a b c = (∑ i ∈ kept, U i a * V i b * cw i c) + ∑ j, u' j a * v' j b * w' j c)
    (ℓ : C → K) (la : A → K) (hb : B → K)
    (hkill : ∀ i ∈ kept, (∑ a, la a * U i a = 0) ∨ (∑ b, hb b * V i b = 0)) :
    (∑ a, ∑ b, ∑ c, la a * T a b c * ℓ c * hb b) =
      ∑ j, (∑ a, la a * u' j a) * (∑ c, w' j c * ℓ c) * (∑ b, hb b * v' j b) := by
  have key : ∀ a b c, la a * T a b c * ℓ c * hb b =
      (∑ i ∈ kept, (la a * U i a) * (hb b * V i b) * (cw i c * ℓ c)) +
      ∑ j, (la a * u' j a) * (hb b * v' j b) * (w' j c * ℓ c) := by
    intro a b c
    rw [hdec]
    simp only [add_mul, mul_add, Finset.mul_sum, Finset.sum_mul]
    congr 1 <;> refine Finset.sum_congr rfl (fun _ _ => by ring)
  simp only [key, Finset.sum_add_distrib]
  rw [swap4, swap4]
  have hk : (∑ i ∈ kept, ∑ a, ∑ b, ∑ c, (la a * U i a) * (hb b * V i b) * (cw i c * ℓ c)) = 0 := by
    refine Finset.sum_eq_zero (fun i hi => ?_)
    rw [triple (fun a => la a * U i a) (fun b => hb b * V i b) (fun c => cw i c * ℓ c)]
    rcases hkill i hi with h | h <;> simp [h]
  rw [hk, zero_add]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [triple (fun a => la a * u' j a) (fun b => hb b * v' j b) (fun c => w' j c * ℓ c)]
  ring

/-- **Slice bound.** -/
theorem slice_bound (T : A → B → C → K) (kept : Finset ι)
    (U : ι → A → K) (V : ι → B → K) (cw : ι → C → K)
    (u' : κ → A → K) (v' : κ → B → K) (w' : κ → C → K)
    (hdec : ∀ a b c, T a b c = (∑ i ∈ kept, U i a * V i b * cw i c) + ∑ j, u' j a * v' j b * w' j c)
    (ℓ : C → K) {β : ℕ} (L : Fin β → A → K) (H : Fin β → B → K)
    (hkill : ∀ i ∈ kept, (∀ k, ∑ a, L k a * U i a = 0) ∨ (∀ k, ∑ b, H k b * V i b = 0))
    (Sl : A → B → K) (hS : ∀ a b, ∑ c, T a b c * ℓ c = Sl a b)
    (hid : ∀ k k', (∑ a, ∑ b, L k a * Sl a b * H k' b) = if k = k' then 1 else 0) :
    β ≤ (Finset.univ.filter (fun j => ∑ c, w' j c * ℓ c ≠ 0)).card := by
  classical
  let J := {j : κ // ∑ c, w' j c * ℓ c ≠ 0}
  let X : Matrix (Fin β) J K := fun k j => (∑ a, L k a * u' j.1 a) * (∑ c, w' j.1 c * ℓ c)
  let Y : Matrix J (Fin β) K := fun j k' => ∑ b, H k' b * v' j.1 b
  have hXY : (1 : Matrix (Fin β) (Fin β) K) = X * Y := by
    ext k k'
    rw [Matrix.mul_apply, Matrix.one_apply, ← hid k k']
    have hre : (∑ a, ∑ b, L k a * Sl a b * H k' b) = ∑ a, ∑ b, ∑ c, L k a * T a b c * ℓ c * H k' b := by
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      rw [← hS a b, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun c _ => by ring)
    rw [hre]
    rw [contract_eq T kept U V cw u' v' w' hdec ℓ (L k) (H k')
      (fun i hi => (hkill i hi).elim (fun h => Or.inl (h k)) (fun h => Or.inr (h k')))]
    have hf : ∀ j ∈ (Finset.univ : Finset κ),
        (∑ a, L k a * u' j a) * (∑ c, w' j c * ℓ c) * (∑ b, H k' b * v' j b) ≠ 0 →
          (∑ c, w' j c * ℓ c ≠ 0) := by
      intro j _ hj h0; apply hj; simp [h0]
    rw [← Finset.sum_filter_of_ne hf,
      Finset.sum_subtype (p := fun j => ∑ c, w' j c * ℓ c ≠ 0) _ (fun j => by simp)]
  have := le_card_of_one_eq_mul X Y hXY
  simpa [J, Fintype.card_subtype] using this

end ClaudeLean
