import ClaudeLean.MatMul5

/-!
# Flattening bound (BOUND.md step 4)

If `D` (β rows) kills the left form of every kept term, the projected tensor
`Σ_a D_k a T a · ·` is carried by the new terms alone. If `β` of its entries, read at
positions `(bt t, ct t)` and recombined by `g`, give the identity, then at least `β` new
terms are needed. `flat_bound_right` is the same with `D` on the right forms.
-/

open Finset

namespace ClaudeLean

variable {K : Type*} [CommRing K] [Nontrivial K] [DecidableEq K]
variable {A B C ι κ : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype κ] [DecidableEq κ]

theorem flat_bound_left (T : A → B → C → K) (kept : Finset ι)
    (U : ι → A → K) (V : ι → B → K) (cw : ι → C → K)
    (u' : κ → A → K) (v' : κ → B → K) (w' : κ → C → K)
    (hdec : ∀ a b c, T a b c = (∑ i ∈ kept, U i a * V i b * cw i c) + ∑ j, u' j a * v' j b * w' j c)
    {β : ℕ} (D : Fin β → A → K) (hkill : ∀ i ∈ kept, ∀ k, ∑ a, D k a * U i a = 0)
    (bt : Fin β → B) (ct : Fin β → C) (g : Fin β → Fin β → K)
    (hid : ∀ k k', ∑ t, (∑ a, D k a * T a (bt t) (ct t)) * g t k' = if k = k' then 1 else 0) :
    β ≤ Fintype.card κ := by
  let X : Matrix (Fin β) κ K := fun k j => ∑ a, D k a * u' j a
  let Y : Matrix κ (Fin β) K := fun j k' => ∑ t, v' j (bt t) * w' j (ct t) * g t k'
  apply le_card_of_one_eq_mul X Y
  ext k k'
  rw [Matrix.one_apply, ← hid k k', Matrix.mul_apply]
  have hT : ∀ t, ∑ a, D k a * T a (bt t) (ct t) = ∑ j, (∑ a, D k a * u' j a) * (v' j (bt t) * w' j (ct t)) := by
    intro t
    simp_rw [hdec, mul_add, Finset.sum_add_distrib]
    have h0 : ∑ a, D k a * ∑ i ∈ kept, U i a * V i (bt t) * cw i (ct t) = 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro i hi
      have := hkill i hi k
      calc ∑ a, D k a * (U i a * V i (bt t) * cw i (ct t))
          = (∑ a, D k a * U i a) * (V i (bt t) * cw i (ct t)) := by
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _; ring
        _ = 0 := by rw [this, zero_mul]
    rw [h0, zero_add]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro a _
    ring
  simp_rw [hT, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  simp only [X, Y]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro t _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro x _
  ring

theorem flat_bound_right (T : A → B → C → K) (kept : Finset ι)
    (U : ι → A → K) (V : ι → B → K) (cw : ι → C → K)
    (u' : κ → A → K) (v' : κ → B → K) (w' : κ → C → K)
    (hdec : ∀ a b c, T a b c = (∑ i ∈ kept, U i a * V i b * cw i c) + ∑ j, u' j a * v' j b * w' j c)
    {β : ℕ} (D : Fin β → B → K) (hkill : ∀ i ∈ kept, ∀ k, ∑ b, D k b * V i b = 0)
    (at' : Fin β → A) (ct : Fin β → C) (g : Fin β → Fin β → K)
    (hid : ∀ k k', ∑ t, (∑ b, D k b * T (at' t) b (ct t)) * g t k' = if k = k' then 1 else 0) :
    β ≤ Fintype.card κ := by
  let X : Matrix (Fin β) κ K := fun k j => ∑ b, D k b * v' j b
  let Y : Matrix κ (Fin β) K := fun j k' => ∑ t, u' j (at' t) * w' j (ct t) * g t k'
  apply le_card_of_one_eq_mul X Y
  ext k k'
  rw [Matrix.one_apply, ← hid k k', Matrix.mul_apply]
  have hT : ∀ t, ∑ b, D k b * T (at' t) b (ct t) = ∑ j, (∑ b, D k b * v' j b) * (u' j (at' t) * w' j (ct t)) := by
    intro t
    simp_rw [hdec, mul_add, Finset.sum_add_distrib]
    have h0 : ∑ b, D k b * ∑ i ∈ kept, U i (at' t) * V i b * cw i (ct t) = 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro i hi
      have := hkill i hi k
      calc ∑ b, D k b * (U i (at' t) * V i b * cw i (ct t))
          = (∑ b, D k b * V i b) * (U i (at' t) * cw i (ct t)) := by
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro b _; ring
        _ = 0 := by rw [this, zero_mul]
    rw [h0, zero_add]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro b _
    ring
  simp_rw [hT, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  simp only [X, Y]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro t _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro x _
  ring

end ClaudeLean

namespace ClaudeLean

/-- Step 4 with projections on both sides, `D` on the left forms (rows of the flattening),
`Q` on the right forms. -/
theorem flat2_left {R m β γ : ℕ} (U V : Fin R → Fin 25 → ZMod 3) (kept : Finset (Fin R))
    (D : Fin β → Fin 25 → ZMod 3) (Q : Fin γ → Fin 25 → ZMod 3)
    (hkill : ∀ i ∈ kept, (∀ k, ∑ a, D k a * U i a = 0) ∨ (∀ s, ∑ b, Q s b * V i b = 0))
    (st : Fin β → Fin γ) (ct : Fin β → ℕ) (g : Fin β → Fin β → ZMod 3)
    (hid : ∀ k k', ∑ t, (∑ a, ∑ b, D k a * mmSl (e25 (ct t)) a b * Q (st t) b) * g t k' =
      if k = k' then 1 else 0)
    (hm : m < β) :
    ¬ ∃ (cw : Fin R → Fin 25 → ZMod 3) (u' v' w' : Fin m → Fin 25 → ZMod 3),
      ∀ a b c, mm a b c = (∑ i ∈ kept, U i a * V i b * cw i c) + ∑ j, u' j a * v' j b * w' j c := by
  rintro ⟨cw, u', v', w', h⟩
  let X : Matrix (Fin β) (Fin m) (ZMod 3) := fun k j => ∑ a, D k a * u' j a
  let Y : Matrix (Fin m) (Fin β) (ZMod 3) := fun j k' =>
    ∑ t, (∑ c, w' j c * e25 (ct t) c) * (∑ b, Q (st t) b * v' j b) * g t k'
  have h1 : (1 : Matrix (Fin β) (Fin β) (ZMod 3)) = X * Y := by
    ext k k'
    rw [Matrix.one_apply, ← hid k k', Matrix.mul_apply]
    have hc : ∀ t, (∑ a, ∑ b, D k a * mmSl (e25 (ct t)) a b * Q (st t) b) =
        ∑ j, (∑ a, D k a * u' j a) * (∑ c, w' j c * e25 (ct t) c) * (∑ b, Q (st t) b * v' j b) := by
      intro t
      rw [← contract_eq mm kept U V cw u' v' w' h (e25 (ct t)) (D k) (Q (st t))
        (fun i hi => (hkill i hi).elim (fun h => Or.inl (h k)) (fun h => Or.inr (h (st t))))]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      rw [← mm_slice, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro c _
      ring
    simp_rw [hc]
    rw [Finset.sum_congr rfl (fun t _ => Finset.sum_mul _ _ _)]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    simp only [X, Y]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro t _
    ring
  have := le_card_of_one_eq_mul X Y h1
  simp only [Fintype.card_fin] at this
  omega

/-- The same with `D` on the right forms. -/
theorem flat2_right {R m β γ : ℕ} (U V : Fin R → Fin 25 → ZMod 3) (kept : Finset (Fin R))
    (D : Fin β → Fin 25 → ZMod 3) (Q : Fin γ → Fin 25 → ZMod 3)
    (hkill : ∀ i ∈ kept, (∀ s, ∑ a, Q s a * U i a = 0) ∨ (∀ k, ∑ b, D k b * V i b = 0))
    (st : Fin β → Fin γ) (ct : Fin β → ℕ) (g : Fin β → Fin β → ZMod 3)
    (hid : ∀ k k', ∑ t, (∑ a, ∑ b, Q (st t) a * mmSl (e25 (ct t)) a b * D k b) * g t k' =
      if k = k' then 1 else 0)
    (hm : m < β) :
    ¬ ∃ (cw : Fin R → Fin 25 → ZMod 3) (u' v' w' : Fin m → Fin 25 → ZMod 3),
      ∀ a b c, mm a b c = (∑ i ∈ kept, U i a * V i b * cw i c) + ∑ j, u' j a * v' j b * w' j c := by
  rintro ⟨cw, u', v', w', h⟩
  let X : Matrix (Fin β) (Fin m) (ZMod 3) := fun k j => ∑ b, D k b * v' j b
  let Y : Matrix (Fin m) (Fin β) (ZMod 3) := fun j k' =>
    ∑ t, (∑ a, Q (st t) a * u' j a) * (∑ c, w' j c * e25 (ct t) c) * g t k'
  have h1 : (1 : Matrix (Fin β) (Fin β) (ZMod 3)) = X * Y := by
    ext k k'
    rw [Matrix.one_apply, ← hid k k', Matrix.mul_apply]
    have hc : ∀ t, (∑ a, ∑ b, Q (st t) a * mmSl (e25 (ct t)) a b * D k b) =
        ∑ j, (∑ a, Q (st t) a * u' j a) * (∑ c, w' j c * e25 (ct t) c) * (∑ b, D k b * v' j b) := by
      intro t
      rw [← contract_eq mm kept U V cw u' v' w' h (e25 (ct t)) (Q (st t)) (D k)
        (fun i hi => (hkill i hi).elim (fun h => Or.inl (h (st t))) (fun h => Or.inr (h k)))]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      rw [← mm_slice, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro c _
      ring
    simp_rw [hc]
    rw [Finset.sum_congr rfl (fun t _ => Finset.sum_mul _ _ _)]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    simp only [X, Y]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro t _
    ring
  have := le_card_of_one_eq_mul X Y h1
  simp only [Fintype.card_fin] at this
  omega

end ClaudeLean
