import ClaudeLean.GateLists
import Mathlib.Tactic.LinearCombination

/-! Completeness of the four-set list (BOUND.md step 2, "every rank-two four-set is found"):
generic part. Output rows `w i = sc i • P (pt i)` with `P` a list of distinct projective points.
If the rows of `S` have rank ≤ 2, every row of `S` lies on one projective line. -/

namespace C4
open Matrix

abbrev V25 := Fin 25 → ZMod 3

lemma z3cases (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by revert a; decide
lemma z3sq (a : ZMod 3) (h : a ≠ 0) : a * a = 1 := by revert a; decide

section
variable {n : ℕ} (P : Fin n → V25) (pt : Fin 93 → Fin n) (sc : Fin 93 → ZMod 3)
  (w : Fin 93 → V25)

/-- rank lower bound from independent rows. -/
theorem rank_ge {K : Type*} [Field K] [DecidableEq K] (w : Fin 93 → Fin 25 → K)
    (S : Finset (Fin 93)) {k : ℕ} (f : Fin k → S)
    (hind : LinearIndependent K (fun i => w (f i).1)) : k ≤ (Gate.WS w S).rank := by
  have h1 : ((Gate.WS w S).submatrix f (Equiv.refl (Fin 25))).rank ≤ (Gate.WS w S).rank :=
    Matrix.rank_submatrix_le (Gate.WS w S) f (Equiv.refl (Fin 25))
  have h2 : ((Gate.WS w S).submatrix f (Equiv.refl (Fin 25))).rank = k := by
    rw [Matrix.rank_eq_finrank_span_row]
    have := linearIndependent_iff_card_eq_finrank_span.mp hind
    rw [Fintype.card_fin] at this
    exact this.symm
  omega

variable (hw : ∀ i, w i = sc i • P (pt i)) (hsc : ∀ i, sc i ≠ 0)
  (hnz : ∀ a, P a ≠ 0) (hinj : ∀ a b, P a = P b → a = b) (hneg : ∀ a b, P a ≠ (2 : ZMod 3) • P b)

include hnz hinj hneg in
theorem pt_cases (a d : Fin n) (α : ZMod 3) (h : P d = α • P a) : d = a := by
  rcases z3cases α with rfl | rfl | rfl
  · exact absurd (by simpa using h) (hnz d)
  · exact hinj _ _ (by simpa using h)
  · exact absurd h (hneg d a)

include hw hsc hnz hinj hneg in
theorem pair_ind (x y : Fin 93) (hxy : pt x ≠ pt y) :
    LinearIndependent (ZMod 3) ![w x, w y] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  rw [hw x, hw y, smul_smul, smul_smul] at hst
  by_cases ht : t * sc y = 0
  · rw [ht, zero_smul, add_zero] at hst
    have hs : s * sc x = 0 := by
      by_contra hs; exact hnz _ ((smul_eq_zero.mp hst).resolve_left hs)
    exact ⟨(mul_eq_zero.mp hs).resolve_right (hsc x), (mul_eq_zero.mp ht).resolve_right (hsc y)⟩
  · exfalso
    have hq := z3sq _ ht
    have : P (pt y) = (-(t * sc y) * (s * sc x)) • P (pt x) := by
      funext j
      have := congrFun hst j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination (t * sc y) * this - P (pt y) j * hq
    exact hxy (pt_cases P hnz hinj hneg _ _ _ this).symm

variable (LS : Fin n → Fin n → List (Fin n))
  (hab : ∀ a b, a ∈ LS a b ∧ b ∈ LS a b)
  (hline : ∀ a b d (α β : ZMod 3), α ≠ 0 → β ≠ 0 → P d = α • P a + β • P b → d ∈ LS a b)

include hw hsc hnz hinj hneg hab hline in
theorem third_on_line (x y k : Fin 93) (hxy : pt x ≠ pt y)
    (hdep : ¬ LinearIndependent (ZMod 3) ![w x, w y, w k]) : pt k ∈ LS (pt x) (pt y) := by
  rw [Fintype.linearIndependent_iff] at hdep
  push_neg at hdep
  obtain ⟨g, hg, hne⟩ := hdep
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hg
  have hpair := pair_ind P pt sc w hw hsc hnz hinj hneg x y hxy
  rw [LinearIndependent.pair_iff] at hpair
  by_cases h2 : g 2 * sc k = 0
  · exfalso
    have hg2 : g 2 = 0 := (mul_eq_zero.mp h2).resolve_right (hsc k)
    rw [hg2, zero_smul, add_zero] at hg
    obtain ⟨h0, h1⟩ := hpair _ _ hg
    obtain ⟨i, hi⟩ := hne
    fin_cases i
    · exact hi h0
    · exact hi h1
    · exact hi hg2
  · have hq := z3sq _ h2
    set t := g 2 * sc k
    have hP : P (pt k) = (-(t * (g 0 * sc x))) • P (pt x) + (-(t * (g 1 * sc y))) • P (pt y) := by
      funext j
      have := congrFun hg j
      rw [hw x, hw y, hw k] at this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination t * this - P (pt k) j * hq
    set α := -(t * (g 0 * sc x))
    set β := -(t * (g 1 * sc y))
    by_cases hα : α = 0
    · rw [hα, zero_smul, zero_add] at hP
      rw [pt_cases P hnz hinj hneg _ _ _ hP]; exact (hab _ _).2
    by_cases hβ : β = 0
    · rw [hβ, zero_smul, add_zero] at hP
      rw [pt_cases P hnz hinj hneg _ _ _ hP]; exact (hab _ _).1
    exact hline _ _ _ _ _ hα hβ hP

include hw hsc hnz hinj hneg hab hline in
/-- **Rank ≤ 2 forces a line.** -/
theorem on_line (S : Finset (Fin 93)) (hr : (Gate.WS w S).rank ≤ 2) (x : Fin 93) (hx : x ∈ S) :
    ∃ b, ∀ k ∈ S, pt k ∈ LS (pt x) b := by
  by_cases h : ∃ y ∈ S, pt y ≠ pt x
  · obtain ⟨y, hy, hyx⟩ := h
    refine ⟨pt y, fun k hk => ?_⟩
    by_contra hk'
    have hind : LinearIndependent (ZMod 3) ![w x, w y, w k] := by
      by_contra hd; exact hk' (third_on_line P pt sc w hw hsc hnz hinj hneg LS hab hline x y k
        (Ne.symm hyx) hd)
    have := rank_ge (K := ZMod 3) w S ![⟨x, hx⟩, ⟨y, hy⟩, ⟨k, hk⟩] (by
      convert hind using 1; funext i; fin_cases i <;> rfl)
    omega
  · push_neg at h
    exact ⟨pt x, fun k hk => by rw [h k hk]; exact (hab _ _).1⟩

include hw hsc hnz hinj hneg in
/-- **Rank ≤ 1 forces one point.** -/
theorem on_point (S : Finset (Fin 93)) (hr : (Gate.WS w S).rank ≤ 1) (x : Fin 93) (hx : x ∈ S) :
    ∀ k ∈ S, pt k = pt x := by
  intro k hk
  by_contra hne
  have := rank_ge (K := ZMod 3) w S ![⟨x, hx⟩, ⟨k, hk⟩] (by
    convert pair_ind P pt sc w hw hsc hnz hinj hneg x k (Ne.symm hne) using 1
    funext i; fin_cases i <;> rfl)
  omega

include hw hsc hnz in
theorem rank_pos (S : Finset (Fin 93)) (x : Fin 93) (hx : x ∈ S) : 1 ≤ (Gate.WS w S).rank := by
  apply rank_ge (K := ZMod 3) w S ![⟨x, hx⟩]
  rw [linearIndependent_unique_iff]
  simp only [Matrix.cons_val_fin_one]
  rw [hw x]; exact smul_ne_zero (hsc x) (hnz _)

end
end C4
