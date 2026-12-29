import ClaudeLean.SliceBound

/-!
# One saturation step

If the projection `D' T(ℓ) Hᵀ = I_r` holds and the null vectors `W t` of `D' T(ℓ)` carry a
functional `Ψ` that vanishes on every kept product but not on the target, then at least
`r + 1` new terms pair nontrivially with `ℓ`.

Reason: with exactly `r` active new terms `x_j ⊗ y_j`, the `r × r` matrix `D' x` is
invertible, so `D' T W t = 0` forces `y_j · W t = 0`; then `Ψ` sees only kept terms.
-/

set_option linter.unusedSectionVars false

open Finset

namespace ClaudeLean

variable {K : Type*} [CommRing K] [Nontrivial K] [DecidableEq K]
variable {A B C ι κ : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype κ] [DecidableEq κ]

theorem contract_full (T : A → B → C → K) (kept : Finset ι)
    (U : ι → A → K) (V : ι → B → K) (cw : ι → C → K)
    (u' : κ → A → K) (v' : κ → B → K) (w' : κ → C → K)
    (hdec : ∀ a b c, T a b c = (∑ i ∈ kept, U i a * V i b * cw i c) + ∑ j, u' j a * v' j b * w' j c)
    (ℓ : C → K) (la : A → K) (hb : B → K) :
    (∑ a, ∑ b, ∑ c, la a * T a b c * ℓ c * hb b) =
      (∑ i ∈ kept, (∑ a, la a * U i a) * (∑ b, hb b * V i b) * (∑ c, cw i c * ℓ c)) +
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
  congr 1
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [triple (fun a => la a * U i a) (fun b => hb b * V i b) (fun c => cw i c * ℓ c)]
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [triple (fun a => la a * u' j a) (fun b => hb b * v' j b) (fun c => w' j c * ℓ c)]
    ring

/-- A square factorisation of the identity through `J` with `|J| = r` makes the left factor injective. -/
theorem left_inj_of_one_eq_mul [IsStablyFiniteRing K] {r : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (hJ : Fintype.card J = r) (X : Matrix (Fin r) J K) (Y : Matrix J (Fin r) K)
    (h : X * Y = 1) (y : J → K) (hy : X.mulVec y = 0) : y = 0 := by
  have hYX : Y * X = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq (Fin r) J K (A := X) (B := Y) (by simp [hJ])).mp h
  have : y = (Y * X).mulVec y := by rw [hYX, Matrix.one_mulVec]
  rw [this, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_zero]

/-- **Saturated slice bound.** -/
theorem slice_bound_sat [IsStablyFiniteRing K] (T : A → B → C → K) (kept : Finset ι)
    (U : ι → A → K) (V : ι → B → K) (cw : ι → C → K)
    (u' : κ → A → K) (v' : κ → B → K) (w' : κ → C → K)
    (hdec : ∀ a b c, T a b c = (∑ i ∈ kept, U i a * V i b * cw i c) + ∑ j, u' j a * v' j b * w' j c)
    (ℓ : C → K) {r nz : ℕ} (L : Fin r → A → K) (H : Fin r → B → K)
    (W : Fin nz → B → K) (Ψ : Fin nz → A → K)
    (hkill : ∀ i ∈ kept, (∀ k, ∑ a, L k a * U i a = 0) ∨
      ((∀ k, ∑ b, H k b * V i b = 0) ∧ (∀ t, ∑ b, W t b * V i b = 0)))
    (Sl : A → B → K) (hS : ∀ a b, ∑ c, T a b c * ℓ c = Sl a b)
    (hid : ∀ k k', (∑ a, ∑ b, L k a * Sl a b * H k' b) = if k = k' then 1 else 0)
    (hnull : ∀ k t, (∑ a, ∑ b, L k a * Sl a b * W t b) = 0)
    (hpsi : ∀ i ∈ kept, (∑ t, (∑ a, Ψ t a * U i a) * (∑ b, W t b * V i b)) = 0)
    (htarget : (∑ t, ∑ a, ∑ b, Ψ t a * Sl a b * W t b) ≠ 0) :
    r + 1 ≤ (Finset.univ.filter (fun j => ∑ c, w' j c * ℓ c ≠ 0)).card := by
  classical
  have hre : ∀ (la : A → K) (hb : B → K),
      (∑ a, ∑ b, la a * Sl a b * hb b) = ∑ a, ∑ b, ∑ c, la a * T a b c * ℓ c * hb b := by
    intro la hb
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    rw [← hS a b, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun c _ => by ring)
  have hbase := slice_bound T kept U V cw u' v' w' hdec ℓ L H
    (fun i hi => (hkill i hi).elim Or.inl (fun h => Or.inr h.1)) Sl hS hid
  by_contra hlt
  push Not at hlt
  have hcard : (Finset.univ.filter (fun j => ∑ c, w' j c * ℓ c ≠ 0)).card = r := by omega
  let J := {j : κ // ∑ c, w' j c * ℓ c ≠ 0}
  have hJ : Fintype.card J = r := by simpa [J, Fintype.card_subtype] using hcard
  let X : Matrix (Fin r) J K := fun k j => (∑ a, L k a * u' j.1 a) * (∑ c, w' j.1 c * ℓ c)
  let Y : Matrix J (Fin r) K := fun j k' => ∑ b, H k' b * v' j.1 b
  -- sums over all `j` reduce to the active ones
  have hsub : ∀ (g : κ → K), (∀ j, ∑ c, w' j c * ℓ c = 0 → g j = 0) →
      ∑ j, g j = ∑ j : J, g j.1 := by
    intro g hg
    have hf : ∀ j ∈ (Finset.univ : Finset κ), g j ≠ 0 → (∑ c, w' j c * ℓ c ≠ 0) :=
      fun j _ hj h0 => hj (hg j h0)
    rw [← Finset.sum_filter_of_ne hf,
      Finset.sum_subtype (p := fun j => ∑ c, w' j c * ℓ c ≠ 0) _ (fun j => by simp)]
  have hXY : X * Y = 1 := by
    ext k k'
    rw [Matrix.mul_apply, Matrix.one_apply, ← hid k k', hre,
      contract_eq T kept U V cw u' v' w' hdec ℓ (L k) (H k')
        (fun i hi => (hkill i hi).elim (fun h => Or.inl (h k)) (fun h => Or.inr (h.1 k'))),
      hsub _ (fun j hj => by simp [hj])]
  -- every null vector annihilates the active right factors
  have hzero : ∀ t (j : J), ∑ b, W t b * v' j.1 b = 0 := by
    intro t
    have hy : X.mulVec (fun j : J => ∑ b, W t b * v' j.1 b) = 0 := by
      ext k
      have h0 := hnull k t
      rw [hre, contract_eq T kept U V cw u' v' w' hdec ℓ (L k) (W t)
        (fun i hi => (hkill i hi).elim (fun h => Or.inl (h k)) (fun h => Or.inr (h.2 t))),
        hsub _ (fun j hj => by simp [hj])] at h0
      simpa [Matrix.mulVec, dotProduct, X] using h0
    intro j
    exact congrFun (left_inj_of_one_eq_mul hJ X Y hXY _ hy) j
  apply htarget
  have hfull : ∀ t, (∑ a, ∑ b, Ψ t a * Sl a b * W t b) =
      (∑ i ∈ kept, (∑ a, Ψ t a * U i a) * (∑ b, W t b * V i b) * (∑ c, cw i c * ℓ c)) := by
    intro t
    rw [hre, contract_full T kept U V cw u' v' w' hdec ℓ (Ψ t) (W t),
      hsub _ (fun j hj => by simp [hj])]
    have : ∑ j : J, (∑ a, Ψ t a * u' j.1 a) * (∑ c, w' j.1 c * ℓ c) * (∑ b, W t b * v' j.1 b) = 0 :=
      Finset.sum_eq_zero (fun j _ => by rw [hzero t j, mul_zero])
    rw [this, add_zero]
  simp only [hfull]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun i hi => ?_)
  rw [← Finset.sum_mul, hpsi i hi, zero_mul]

/-- The same with the roles of the two input sides exchanged. -/
theorem slice_bound_sat' [IsStablyFiniteRing K] (T : A → B → C → K) (kept : Finset ι)
    (U : ι → A → K) (V : ι → B → K) (cw : ι → C → K)
    (u' : κ → A → K) (v' : κ → B → K) (w' : κ → C → K)
    (hdec : ∀ a b c, T a b c = (∑ i ∈ kept, U i a * V i b * cw i c) + ∑ j, u' j a * v' j b * w' j c)
    (ℓ : C → K) {r nz : ℕ} (L : Fin r → B → K) (H : Fin r → A → K)
    (W : Fin nz → A → K) (Ψ : Fin nz → B → K)
    (hkill : ∀ i ∈ kept, (∀ k, ∑ b, L k b * V i b = 0) ∨
      ((∀ k, ∑ a, H k a * U i a = 0) ∧ (∀ t, ∑ a, W t a * U i a = 0)))
    (Sl : A → B → K) (hS : ∀ a b, ∑ c, T a b c * ℓ c = Sl a b)
    (hid : ∀ k k', (∑ b, ∑ a, L k b * Sl a b * H k' a) = if k = k' then 1 else 0)
    (hnull : ∀ k t, (∑ b, ∑ a, L k b * Sl a b * W t a) = 0)
    (hpsi : ∀ i ∈ kept, (∑ t, (∑ b, Ψ t b * V i b) * (∑ a, W t a * U i a)) = 0)
    (htarget : (∑ t, ∑ b, ∑ a, Ψ t b * Sl a b * W t a) ≠ 0) :
    r + 1 ≤ (Finset.univ.filter (fun j => ∑ c, w' j c * ℓ c ≠ 0)).card :=
  slice_bound_sat (fun b a c => T a b c) kept V U cw v' u' w'
    (fun b a c => by
      rw [hdec]
      congr 1 <;> exact Finset.sum_congr rfl (fun _ _ => by ring))
    ℓ L H W Ψ hkill (fun b a => Sl a b) (fun b a => hS a b) hid hnull hpsi htarget

end ClaudeLean
