import ClaudeLean.MMCheck
import ClaudeLean.SliceBound
import ClaudeLean.MatMul5
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Four-sets containing the exceptional triple (BOUND.md step 4, first part)

The triple's projection `L, H` kills every other old term, and the projected target is
`P ⊗ ω` with `P = 1` (one output direction `ω`). With three new terms the projected
rank-one matrices must be independent, which forces every new output to be a multiple of
`ω`. The dual functionals `ψ` then force the fourth removed output row to be a multiple of
`ω` too, which the data rule out.
-/

namespace GateL
open Finset Span ClaudeLean

theorem mm_cast (a b c : Fin 25) : mm a b c = ((mmT a.val b.val c.val : ℕ) : ZMod 3) := by
  unfold mm mmT; split_ifs <;> simp

/-- If `X D Yᵀ = 1` with `D` diagonal, then `X C Yᵀ = 0` with `C` diagonal forces `C = 0`. -/
theorem diag_zero (X Y : Matrix (Fin 3) (Fin 3) (ZMod 3)) (d c : Fin 3 → ZMod 3)
    (h1 : X * Matrix.diagonal d * Y.transpose = 1) (h0 : X * Matrix.diagonal c * Y.transpose = 0) :
    c = 0 := by
  have hA : (Matrix.diagonal d * Y.transpose) * X = 1 :=
    mul_eq_one_comm.mp (by rw [← Matrix.mul_assoc, h1])
  have hB : Y.transpose * (X * Matrix.diagonal d) = 1 := mul_eq_one_comm.mp h1
  have : Matrix.diagonal c = (Matrix.diagonal d * Y.transpose) * (X * Matrix.diagonal c * Y.transpose) *
      (X * Matrix.diagonal d) := by
    calc Matrix.diagonal c = 1 * Matrix.diagonal c * 1 := by simp
      _ = ((Matrix.diagonal d * Y.transpose) * X) * Matrix.diagonal c * (Y.transpose * (X * Matrix.diagonal d)) := by
          rw [hA, hB]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [h0] at this
  simpa using this

theorem triple_four {R : ℕ} (U V W : List (List ℕ)) (P : List (List (ℕ × ℕ × ℕ)))
    (hP : psiOK R U V P = true) (htens : ∀ p < 25, tensOK R U V W p = true)
    (L H : Fin 3 → Fin 25 → ZMod 3) (ω : Fin 25 → ZMod 3) (j0 : Fin 25) (hω : ω j0 = 1)
    (tri : Finset (Fin R))
    (hkill : ∀ i, i ∉ tri → (∀ k, ∑ a, L k a * uF U i a = 0) ∨ (∀ k, ∑ b, H k b * uF V i b = 0))
    (hsl : ∀ c : Fin 25, ∀ k k', ∑ a, ∑ b, L k a * mmSl (e25 c.val) a b * H k' b =
      if k = k' then ω c else 0)
    (hnp : ∀ x, x ∉ tri → ∀ α : ZMod 3, ∃ r, uF W x r ≠ α * ω r)
    (x : Fin R) (hx : x ∉ tri)
    (w' : Fin R → Fin 25 → ZMod 3) (a b z : Fin 3 → Fin 25 → ZMod 3)
    (hMM : ∀ p q r : Fin 25, ((mmT p.val q.val r.val : ℕ) : ZMod 3) =
      ∑ i ∈ (insert x tri)ᶜ, uF U i p * uF V i q * w' i r + ∑ j, a j p * b j q * z j r) :
    False := by
  set S := insert x tri with hSdef
  have hT : Gate.HT (uF U) (uF V) (uF W) S w' a b z :=
    fun p q r => (tens_of U V W htens p q r).trans (hMM p q r)
  -- decomposition of mm with kept = Sᶜ
  have hdec : ∀ p q r, mm p q r = (∑ i ∈ Sᶜ, uF U i p * uF V i q * w' i r) + ∑ j, a j p * b j q * z j r := by
    intro p q r; rw [mm_cast]; exact hMM p q r
  set X : Matrix (Fin 3) (Fin 3) (ZMod 3) := Matrix.of fun k j => ∑ p, L k p * a j p with hX
  set Y : Matrix (Fin 3) (Fin 3) (ZMod 3) := Matrix.of fun k' j => ∑ q, H k' q * b j q with hY
  have hcon : ∀ c : Fin 25, ∀ k k', ∑ j, X k j * z j c * Y k' j = if k = k' then ω c else 0 := by
    intro c k k'
    rw [← hsl c k k']
    have := contract_eq mm Sᶜ (uF U) (uF V) w' a b z hdec (e25 c.val) (L k) (H k')
      (fun i hi => by
        have hi' : i ∉ tri := fun h => (Finset.mem_compl.mp hi) (Finset.mem_insert_of_mem h)
        exact (hkill i hi').elim (fun h => Or.inl (h k)) (fun h => Or.inr (h k')))
    have hl : ∑ p, ∑ q, ∑ r, L k p * mm p q r * e25 c.val r * H k' q =
        ∑ p, ∑ q, L k p * mmSl (e25 c.val) p q * H k' q := by
      apply Finset.sum_congr rfl; intro p _
      apply Finset.sum_congr rfl; intro q _
      rw [← mm_slice, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro r _
      ring
    rw [← hl, this]
    apply Finset.sum_congr rfl; intro j _
    have he : ∑ r, z j r * e25 c.val r = z j c := by
      rw [Finset.sum_eq_single c]
      · simp [e25]
      · intro r _ hr; simp [e25, Fin.val_ne_of_ne hr]
      · simp
    rw [he, hX, hY]; simp only [Matrix.of_apply]
  have hmat : ∀ c : Fin 25, X * Matrix.diagonal (fun j => z j c) * Y.transpose = ω c • 1 := by
    intro c
    ext k k'
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    exact (hcon c k k').trans (by split_ifs <;> simp)
  have h1 := hmat j0
  rw [hω, one_smul] at h1
  have hzprop : ∀ j c, z j c = ω c * z j j0 := by
    intro j c
    have h0 : X * Matrix.diagonal (fun j => z j c - ω c * z j j0) * Y.transpose = 0 := by
      have e : Matrix.diagonal (fun j => z j c - ω c * z j j0) =
          Matrix.diagonal (fun j => z j c) - ω c • Matrix.diagonal (fun j => z j j0) := by
        ext i i'; simp [Matrix.diagonal_apply]; split_ifs <;> ring
      rw [e, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hmat c, h1, sub_self]
    have := congrFun (diag_zero X Y _ _ h1 h0) j
    simp at this
    exact sub_eq_zero.mp this
  -- the fourth removed row
  have hxS : x ∈ S := Finset.mem_insert_self x tri
  obtain ⟨r, hr⟩ := hnp x hx (∑ j, (∑ p, ∑ q, psiF P x p q * (a j p * b j q)) * z j j0)
  apply hr
  rw [Gate.psi_identity (uF U) (uF V) (uF W) S w' a b z (psiF P) (hpsi_of U V P hP) hT x r,
    ite_eq_left_iff.mpr (fun h => absurd hxS h), zero_add, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro j _
  rw [hzprop j r]; ring

end GateL
