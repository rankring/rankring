import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.ZMod.Basic

set_option linter.unusedSectionVars false

/-!
# The rank gate (step 2 of Astra's BOUND.md)

An `R`-term formula `T = Σ_i u_i ⊗ v_i ⊗ w_i` with independent matrices `M_i = u_i v_iᵀ`
(witnessed by dual functionals `ψ`). Suppose another formula keeps the pairs `(u_i, v_i)` for
`i ∉ S`, with arbitrary new outputs `w'`, and adds `m` arbitrary new terms `a_j ⊗ b_j ⊗ z_j`.

* `gate_le`: the rows `w_i, i ∈ S` have rank at most `m`.
* `gate_lt`: if moreover every rank-one matrix in the span of the `M_i` is supported on one
  component (step 1), and the rows `w_i` are independent on each component, then with
  `m + 1 = |S|` the rank is at most `m - 1`.
-/

namespace Gate
open Finset Matrix

variable {K : Type*} [Field K] [DecidableEq K]
variable {R n m : ℕ} (u v w : Fin R → Fin n → K) (S : Finset (Fin R))
  (w' : Fin R → Fin n → K) (a b z : Fin m → Fin n → K) (ψ : Fin R → Fin n → Fin n → K)

def Hψ : Prop := ∀ l i, ∑ p, ∑ q, ψ l p q * (u i p * v i q) = if l = i then 1 else 0

def HT : Prop := ∀ p q r, ∑ i, u i p * v i q * w i r =
  ∑ i ∈ Sᶜ, u i p * v i q * w' i r + ∑ j, a j p * b j q * z j r

theorem swap3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (F : α → β → γ → K) :
    ∑ p, ∑ q, ∑ i, F p q i = ∑ i, ∑ p, ∑ q, F p q i := by
  calc ∑ p, ∑ q, ∑ i, F p q i = ∑ p, ∑ i, ∑ q, F p q i :=
        Finset.sum_congr rfl (fun p _ => Finset.sum_comm)
    _ = ∑ i, ∑ p, ∑ q, F p q i := Finset.sum_comm

/-- `ψ_l` applied to a sum of `M_i` with coefficients. -/
theorem psi_apply (hψ : Hψ u v ψ) (l : Fin R) (f : Fin R → K) :
    ∑ p, ∑ q, ψ l p q * (∑ i, f i * (u i p * v i q)) = f l := by
  have : ∑ p, ∑ q, ψ l p q * (∑ i, f i * (u i p * v i q)) =
      ∑ i, f i * ∑ p, ∑ q, ψ l p q * (u i p * v i q) := by
    simp_rw [Finset.mul_sum]
    rw [swap3]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro p _
    apply Finset.sum_congr rfl; intro q _
    ring
  rw [this]
  simp_rw [hψ l]
  simp

/-- Applying `ψ_l` to the identity at output coordinate `r`. -/
theorem psi_identity (hψ : Hψ u v ψ) (hT : HT u v w S w' a b z) (l : Fin R) (r : Fin n) :
    w l r = (if l ∈ S then 0 else w' l r) +
      ∑ j, (∑ p, ∑ q, ψ l p q * (a j p * b j q)) * z j r := by
  have key : ∀ p q, ∑ i, u i p * v i q * w i r =
      ∑ i, (if i ∈ S then 0 else w' i r) * (u i p * v i q) + ∑ j, a j p * b j q * z j r := by
    intro p q
    rw [hT p q r]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ S)]
    have h1 : ∑ i ∈ Finset.univ.filter (fun i => i ∈ S),
        (if i ∈ S then 0 else w' i r) * (u i p * v i q) = 0 := by
      apply Finset.sum_eq_zero; intro i hi; simp at hi; simp [hi]
    rw [h1, zero_add]
    have : Finset.univ.filter (fun i => ¬ i ∈ S) = Sᶜ := by ext; simp
    rw [this]
    apply Finset.sum_congr rfl; intro i hi
    simp at hi; simp [hi]; ring
  have lhs := psi_apply u v ψ hψ l (fun i => w i r)
  have rhs := psi_apply u v ψ hψ l (fun i => if i ∈ S then 0 else w' i r)
  calc w l r = ∑ p, ∑ q, ψ l p q * (∑ i, w i r * (u i p * v i q)) := lhs.symm
    _ = ∑ p, ∑ q, ψ l p q * ((∑ i, (if i ∈ S then 0 else w' i r) * (u i p * v i q)) +
          ∑ j, a j p * b j q * z j r) := by
        apply Finset.sum_congr rfl; intro p _
        apply Finset.sum_congr rfl; intro q _
        rw [← key p q]
        congr 1; apply Finset.sum_congr rfl; intro i _; ring
    _ = (if l ∈ S then 0 else w' l r) + ∑ j, (∑ p, ∑ q, ψ l p q * (a j p * b j q)) * z j r := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        rw [rhs]
        congr 1
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [swap3]
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro p _
        apply Finset.sum_congr rfl; intro q _
        ring

/-- the rows `w_i, i ∈ S` -/
def WS : Matrix S (Fin n) K := fun l r => w l.1 r

theorem gate_le (hψ : Hψ u v ψ) (hT : HT u v w S w' a b z) :
    (WS w S).rank ≤ m := by
  have hfac : WS w S = (Matrix.of fun (l : S) (j : Fin m) =>
      ∑ p, ∑ q, ψ l.1 p q * (a j p * b j q)) * (Matrix.of fun j r => z j r) := by
    ext l r
    rw [WS, psi_identity u v w S w' a b z ψ hψ hT l.1 r, ite_eq_left_iff.mpr (fun h => absurd l.2 h), zero_add]
    simp [Matrix.mul_apply]
  rw [hfac]
  calc _ ≤ (Matrix.of fun j r => z j r : Matrix (Fin m) (Fin n) K).rank := Matrix.rank_mul_le_right _ _
    _ ≤ Fintype.card (Fin m) := Matrix.rank_le_card_height _
    _ = m := Fintype.card_fin m


theorem card_le_of_one_eq_mul {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (X : Matrix I J K) (Y : Matrix J I K) (h : (1 : Matrix I I K) = X * Y) :
    Fintype.card I ≤ Fintype.card J := by
  calc Fintype.card I = (1 : Matrix I I K).rank := (Matrix.rank_one).symm
    _ = (X * Y).rank := by rw [← h]
    _ ≤ X.rank := Matrix.rank_mul_le_left X Y
    _ ≤ Fintype.card J := Matrix.rank_le_card_width X

theorem exists_right_inv {m n : ℕ} (Z : Matrix (Fin m) (Fin n) K) (h : m ≤ Z.rank) :
    ∃ G : Matrix (Fin n) (Fin m) K, Z * G = 1 := by
  have hle := Z.rank_le_card_height
  have hrange : LinearMap.range Z.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    unfold Matrix.rank at h hle
    simp only [Fintype.card_fin] at hle
    omega
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective Z.mulVecLin hrange
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  have : Z * LinearMap.toMatrix' g = LinearMap.toMatrix' (Z.mulVecLin ∘ₗ g) := by
    rw [LinearMap.toMatrix'_comp, ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']
  rw [this, hg, LinearMap.toMatrix'_id]

/-- the outputs the kept terms keep: zero on `S` -/
def sOut (l : Fin R) (r : Fin n) : K := if l ∈ S then 0 else w' l r

theorem key_identity (hT : HT u v w S w' a b z) (p q r : Fin n) :
    ∑ i, (w i r - sOut S w' i r) * (u i p * v i q) = ∑ j, a j p * b j q * z j r := by
  have h := hT p q r
  have hs : ∑ i ∈ Sᶜ, u i p * v i q * w' i r = ∑ i, sOut S w' i r * (u i p * v i q) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ S)]
    have h1 : ∑ i ∈ Finset.univ.filter (fun i => i ∈ S), sOut S w' i r * (u i p * v i q) = 0 := by
      apply Finset.sum_eq_zero; intro i hi; simp at hi; simp [sOut, hi]
    rw [h1, zero_add]
    have : Finset.univ.filter (fun i => ¬ i ∈ S) = Sᶜ := by ext; simp
    rw [this]
    apply Finset.sum_congr rfl; intro i hi
    simp at hi; simp [sOut, hi]; ring
  rw [hs] at h
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  have h' : ∑ i, w i r * (u i p * v i q) = ∑ i, u i p * v i q * w i r := by
    apply Finset.sum_congr rfl; intro i _; ring
  rw [h', h, add_sub_cancel_left]


/-- `Σ c_i M_i` -/
def Xc (c : Fin R → K) (p q : Fin n) : K := ∑ i, c i * (u i p * v i q)

/-- **The gate.** With step 1 (`hstep1`) and independent output rows on each component
(`hind`), a replacement of the `|S| = m + 1` slots in `S` by `m` new terms needs
`rank W_S < m`. Together with `gate_le` this is `rank W_S ≤ |S| - 2`. -/
theorem gate_lt (hψ : Hψ u v ψ) (hT : HT u v w S w' a b z) (comp : Fin R → ℕ)
    (hstep1 : ∀ c : Fin R → K, (∀ p p' q q', Xc u v c p q * Xc u v c p' q' -
        Xc u v c p q' * Xc u v c p' q = 0) → ∀ i i', comp i ≠ comp i' → c i * c i' = 0)
    (hind : ∀ κ, ∃ Y : Fin n → Fin R → K, ∀ l l', comp l = κ → comp l' = κ →
        ∑ r, w l r * Y r l' = if l = l' then 1 else 0)
    (hk : m + 1 = S.card) :
    (WS w S).rank < m := by
  by_contra hcon
  push Not at hcon
  -- factor W_S = Ψ Z and get a right inverse of Z
  set Zm : Matrix (Fin m) (Fin n) K := Matrix.of fun j r => z j r with hZm
  have hfac : WS w S = (Matrix.of fun (l : S) (j : Fin m) =>
      ∑ p, ∑ q, ψ l.1 p q * (a j p * b j q)) * Zm := by
    ext l r
    rw [WS, psi_identity u v w S w' a b z ψ hψ hT l.1 r, ite_eq_left_iff.mpr (fun h => absurd l.2 h),
      zero_add]
    simp [Matrix.mul_apply, hZm]
  have hZ : m ≤ Zm.rank := by
    calc m ≤ (WS w S).rank := hcon
      _ = _ := by rw [hfac]
      _ ≤ Zm.rank := Matrix.rank_mul_le_right _ _
  obtain ⟨G, hG⟩ := exists_right_inv Zm hZ
  -- coefficients of the new products in the old span
  let cc : Fin m → Fin R → K := fun j i => ∑ r, G r j * (w i r - sOut S w' i r)
  have hN : ∀ j p q, a j p * b j q = Xc u v (cc j) p q := by
    intro j p q
    unfold Xc
    have : ∑ i, cc j i * (u i p * v i q) = ∑ r, G r j * ∑ i, (w i r - sOut S w' i r) * (u i p * v i q) := by
      simp only [cc]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro r _
      apply Finset.sum_congr rfl; intro i _
      ring
    rw [this]
    simp_rw [key_identity u v w S w' a b z hT p q]
    have : ∑ r, G r j * ∑ j', a j' p * b j' q * z j' r =
        ∑ j', a j' p * b j' q * (Zm * G) j' j := by
      simp_rw [Finset.mul_sum, Matrix.mul_apply, hZm, Matrix.of_apply]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j' _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro r _
      ring
    rw [this, hG]
    simp [Matrix.one_apply]
  have hpsiN : ∀ l j, ∑ p, ∑ q, ψ l p q * (a j p * b j q) = cc j l := by
    intro l j
    simp_rw [hN j]
    exact psi_apply u v ψ hψ l (cc j)
  have hw : ∀ l r, w l r = sOut S w' l r + ∑ j, cc j l * z j r := by
    intro l r
    rw [psi_identity u v w S w' a b z ψ hψ hT l r]
    simp_rw [hpsiN]
    rfl
  -- step 1: each new product lives in one component
  have hdisj : ∀ j i i', comp i ≠ comp i' → cc j i * cc j i' = 0 := by
    intro j
    apply hstep1
    intro p p' q q'
    rw [← hN, ← hN, ← hN, ← hN]
    ring
  -- counting per component
  let C : ℕ → Finset (Fin R) := fun κ => Finset.univ.filter (fun i => comp i = κ)
  let J : ℕ → Finset (Fin m) := fun κ => Finset.univ.filter (fun j => ∃ l ∈ C κ, cc j l ≠ 0)
  let CS : ℕ → Finset (Fin R) := fun κ => Sᶜ.filter (fun i => comp i = κ)
  have hcount : ∀ κ, (C κ).card ≤ (CS κ).card + (J κ).card := by
    intro κ
    obtain ⟨Y, hY⟩ := hind κ
    let A : Matrix (C κ) ((CS κ) ⊕ (J κ)) K := fun l x =>
      match x with
      | Sum.inl i => if l.1 = i.1 then 1 else 0
      | Sum.inr j => cc j.1 l.1
    let B : Matrix ((CS κ) ⊕ (J κ)) (Fin n) K := fun x r =>
      match x with
      | Sum.inl i => w' i.1 r
      | Sum.inr j => z j.1 r
    let Y' : Matrix (Fin n) (C κ) K := fun r l => Y r l.1
    have hAB : ∀ (l : C κ) r, (A * B) l r = w l.1 r := by
      intro l r
      have hl : comp l.1 = κ := (Finset.mem_filter.mp l.2).2
      rw [Matrix.mul_apply, Fintype.sum_sum_type, hw l.1 r]
      congr 1
      · -- kept part
        simp only [A, B]
        by_cases hS : l.1 ∈ S
        · simp only [sOut, hS, ite_true]
          apply Finset.sum_eq_zero
          intro i _
          have hi : i.1 ∉ S := Finset.mem_compl.mp (Finset.mem_filter.mp i.2).1
          have : l.1 ≠ i.1 := fun h => hi (h ▸ hS)
          simp [this]
        · simp only [sOut, hS, ite_false]
          have hmem : l.1 ∈ CS κ := by simp [CS, hS, hl]
          rw [Finset.sum_eq_single ⟨l.1, hmem⟩]
          · simp
          · intro i _ hi
            have : l.1 ≠ i.1 := fun h => hi (Subtype.ext h.symm)
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
      · -- new part: terms outside J vanish
        simp only [A, B]
        rw [show (∑ x : J κ, cc x.1 l.1 * z x.1 r) = ∑ j ∈ J κ, cc j l.1 * z j r from
          Finset.sum_coe_sort (J κ) (fun j => cc j l.1 * z j r)]
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        have : cc j l.1 = 0 := by
          by_contra h
          exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.1, l.2, h⟩)
        simp [this]
    have h1 : (1 : Matrix (C κ) (C κ) K) = A * (B * Y') := by
      rw [← Matrix.mul_assoc]
      ext l l'
      have hl : comp l.1 = κ := (Finset.mem_filter.mp l.2).2
      have hl' : comp l'.1 = κ := (Finset.mem_filter.mp l'.2).2
      rw [Matrix.mul_apply]
      simp_rw [hAB]
      simp only [Y']
      rw [hY l.1 l'.1 hl hl']
      by_cases h : l = l'
      · subst h; simp
      · rw [Matrix.one_apply_ne h, ite_eq_right_iff.mpr (fun e => absurd (Subtype.ext e) h)]
    have := card_le_of_one_eq_mul A (B * Y') h1
    simpa [Fintype.card_sum, Fintype.card_coe] using this
  have hsumC : (Finset.univ : Finset (Fin R)).card = ∑ κ ∈ Finset.univ.image comp, (C κ).card :=
    Finset.card_eq_sum_card_image comp Finset.univ
  have hsumCS : Sᶜ.card = ∑ κ ∈ Finset.univ.image comp, (CS κ).card :=
    Finset.card_eq_sum_card_fiberwise (fun i _ => Finset.mem_image_of_mem comp (Finset.mem_univ i))
  have hdJ : ((Finset.univ.image comp : Finset ℕ) : Set ℕ).PairwiseDisjoint J := by
    intro κ _ κ' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro j hj hj'
    obtain ⟨l, hl, hcl⟩ := (Finset.mem_filter.mp hj).2
    obtain ⟨l', hl', hcl'⟩ := (Finset.mem_filter.mp hj').2
    have e1 : comp l = κ := (Finset.mem_filter.mp hl).2
    have e2 : comp l' = κ' := (Finset.mem_filter.mp hl').2
    exact mul_ne_zero hcl hcl' (hdisj j l l' (by rw [e1, e2]; exact hne))
  have hsumJ : ∑ κ ∈ Finset.univ.image comp, (J κ).card ≤ m := by
    rw [← Finset.card_biUnion hdJ]
    calc _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
      _ = m := by simp
  have hcs : Sᶜ.card = R - S.card := by rw [Finset.card_compl, Fintype.card_fin]
  have htot : R ≤ (R - S.card) + m := by
    calc R = (Finset.univ : Finset (Fin R)).card := by simp
      _ = ∑ κ ∈ Finset.univ.image comp, (C κ).card := hsumC
      _ ≤ ∑ κ ∈ Finset.univ.image comp, ((CS κ).card + (J κ).card) :=
          Finset.sum_le_sum (fun κ _ => hcount κ)
      _ = Sᶜ.card + ∑ κ ∈ Finset.univ.image comp, (J κ).card := by
          rw [Finset.sum_add_distrib, hsumCS]
      _ ≤ (R - S.card) + m := by rw [hcs]; omega
  have hSR : S.card ≤ R := by simpa using Finset.card_le_univ S
  omega

end Gate
