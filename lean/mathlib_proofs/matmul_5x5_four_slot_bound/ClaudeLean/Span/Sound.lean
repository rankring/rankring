import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import ClaudeLean.Span.Check

/-!
# Soundness of the span checker

`dot r f` is the value of the sparse row `r` (codes `i*128+j`) on an assignment `f` of the
pair monomials. Everything here is about arbitrary data; `true` answers of the checker
(evaluated by the kernel in the chunk files) are turned into statements below.
-/

namespace Span
open Finset

def dot (r : Row) (f : ℕ → ZMod 3) : ZMod 3 :=
  ∑ i ∈ range 128, ∑ j ∈ range 128, ((coef r (i * 128 + j) : ℕ) : ZMod 3) * f (i * 128 + j)

theorem coef_eq_zero_of_forall_ne (r : Row) (q : ℕ) (h : ∀ p ∈ r, p.1 ≠ q) : coef r q = 0 := by
  induction r with
  | nil => rfl
  | cons p r ih =>
    simp only [coef]
    rw [if_neg (h p (by simp))]
    exact ih (fun p' hp' => h p' (by simp [hp']))

theorem exists_key_of_coef_ne (r : Row) (q : ℕ) (h : coef r q ≠ 0) : ∃ p ∈ r, p.1 = q := by
  by_contra hc
  push Not at hc
  exact h (coef_eq_zero_of_forall_ne r q hc)

theorem cast_eq_of_mod (a b : ℕ) (h : a % 3 = b % 3) : ((a : ℕ) : ZMod 3) = (b : ZMod 3) :=
  (ZMod.natCast_eq_natCast_iff' a b 3).mpr h

theorem cast_ne_zero_of_mod (a : ℕ) (h : a % 3 ≠ 0) : ((a : ℕ) : ZMod 3) ≠ 0 := by
  intro h0
  apply h
  have := (ZMod.natCast_eq_natCast_iff' a 0 3).mp (by simpa using h0)
  simpa using this

theorem mod_eq_zero_of_cast (a : ℕ) (h : ((a : ℕ) : ZMod 3) = 0) : a % 3 = 0 := by
  have := (ZMod.natCast_eq_natCast_iff' a 0 3).mp (by simpa using h)
  simpa using this

theorem addOK_spec (k : ℕ) (a b d : Row) (h : addOK k a b d = true) (q : ℕ) :
    ((coef d q : ℕ) : ZMod 3) = (coef a q : ZMod 3) + (k : ZMod 3) * (coef b q : ZMod 3) := by
  unfold addOK at h
  rw [List.all_eq_true] at h
  by_cases hq : ∃ p ∈ a ++ b ++ d, p.1 = q
  · obtain ⟨p, hp, rfl⟩ := hq
    have := h p hp
    simp only [beq_iff_eq] at this
    have := cast_eq_of_mod _ _ this
    push_cast at this
    exact this
  · push Not at hq
    have ha : coef a q = 0 := coef_eq_zero_of_forall_ne a q (fun p hp => hq p (by simp [hp]))
    have hb : coef b q = 0 := coef_eq_zero_of_forall_ne b q (fun p hp => hq p (by simp [hp]))
    have hd : coef d q = 0 := coef_eq_zero_of_forall_ne d q (fun p hp => hq p (by simp [hp]))
    simp [ha, hb, hd]

theorem dot_of_addOK (k : ℕ) (a b d : Row) (h : addOK k a b d = true) (f : ℕ → ZMod 3) :
    dot d f = dot a f + (k : ZMod 3) * dot b f := by
  unfold dot
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [addOK_spec k a b d h]
  ring

theorem applyOps_sound (F : Tr Row) (f : ℕ → ZMod 3) (hist : List (ℕ × ℕ))
    (hF : ∀ p ∈ hist, dot (F.get [] depth p.2) f = 0) :
    ∀ (cur fin : Row), applyOps F cur hist fin = true → dot cur f = 0 → dot fin f = 0 := by
  induction hist with
  | nil =>
    intro cur fin h hc
    simp only [applyOps, decide_eq_true_eq] at h
    rw [← h]; exact hc
  | cons p rest ih =>
    intro cur fin h hc
    obtain ⟨k, r⟩ := p
    simp only [applyOps, Bool.and_eq_true] at h
    apply ih (fun p hp => hF p (by simp [hp])) _ fin h.2
    rw [dot_of_addOK k _ _ _ h.1, hc, hF (k, r) (by simp)]
    ring


/-! ## The minor equations -/

def entZ (U : List (List ℕ)) (i a : ℕ) : ZMod 3 := (ent U i a : ZMod 3)

/-- the matrix `Σ c_i u_i v_iᵀ` -/
def X (n : ℕ) (U V : List (List ℕ)) (c : ℕ → ZMod 3) (p q : ℕ) : ZMod 3 :=
  ∑ i ∈ range n, c i * entZ U i p * entZ V i q

/-- pair monomials, indexed by codes -/
def y (n : ℕ) (c : ℕ → ZMod 3) (q : ℕ) : ZMod 3 :=
  if q / 128 < q % 128 ∧ q % 128 < n then c (q / 128) * c (q % 128) else 0

def D (U V : List (List ℕ)) (a b d e i j : ℕ) : ZMod 3 :=
  (entZ U i a * entZ U j b - entZ U i b * entZ U j a) *
  (entZ V i d * entZ V j e - entZ V i e * entZ V j d)

theorem sum_split {R : Type*} [AddCommMonoid R] (s : Finset ℕ) (G : ℕ → ℕ → R) :
    ∑ i ∈ s, ∑ j ∈ s, G i j =
      ∑ i ∈ s, ∑ j ∈ s, (if i < j then G i j + G j i else 0) + ∑ i ∈ s, G i i := by
  have h1 : ∀ i j, G i j = (if i < j then G i j else 0) + (if j < i then G i j else 0) +
      (if i = j then G i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · subst h; simp
    · simp [h, h.ne', not_lt.mpr h.le]
  have h2 : ∑ i ∈ s, ∑ j ∈ s, (if j < i then G i j else 0) =
      ∑ i ∈ s, ∑ j ∈ s, (if i < j then G j i else 0) := Finset.sum_comm
  have h3 : ∑ i ∈ s, ∑ j ∈ s, (if i = j then G i j else 0) = ∑ i ∈ s, G i i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_ite_eq]
    simp [hi]
  calc ∑ i ∈ s, ∑ j ∈ s, G i j
      = ∑ i ∈ s, ∑ j ∈ s, ((if i < j then G i j else 0) + (if j < i then G i j else 0) +
          (if i = j then G i j else 0)) := by
        apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; exact h1 i j
    _ = ∑ i ∈ s, ∑ j ∈ s, (if i < j then G i j else 0) +
        ∑ i ∈ s, ∑ j ∈ s, (if j < i then G i j else 0) +
        ∑ i ∈ s, ∑ j ∈ s, (if i = j then G i j else 0) := by
        simp only [Finset.sum_add_distrib]
    _ = ∑ i ∈ s, ∑ j ∈ s, (if i < j then G i j + G j i else 0) + ∑ i ∈ s, G i i := by
        rw [h2, h3, ← Finset.sum_add_distrib]
        congr 1
        apply Finset.sum_congr rfl; intro i _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        split_ifs <;> simp

theorem minor_expand (n : ℕ) (U V : List (List ℕ)) (c : ℕ → ZMod 3) (a b d e : ℕ) :
    X n U V c a d * X n U V c b e - X n U V c a e * X n U V c b d =
      ∑ i ∈ range n, ∑ j ∈ range n, (if i < j then D U V a b d e i j * (c i * c j) else 0) := by
  unfold X
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  rw [sum_split]
  have hdiag : ∑ i ∈ range n, (c i * entZ U i a * entZ V i d * (c i * entZ U i b * entZ V i e) -
      c i * entZ U i a * entZ V i e * (c i * entZ U i b * entZ V i d)) = 0 := by
    apply Finset.sum_eq_zero; intro i _; ring
  rw [hdiag, add_zero]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  split_ifs
  · unfold D; ring
  · rfl

theorem mcN_cast (U V : List (List ℕ)) (a b d e i j : ℕ) :
    ((mcN U V a b d e i j : ℕ) : ZMod 3) = D U V a b d e i j := by
  unfold mcN D entZ
  rw [ZMod.natCast_mod]
  push_cast
  have h2 : (2 : ZMod 3) = -1 := by decide
  rw [h2]; ring


theorem mem_supp {n : ℕ} {U V : List (List ℕ)} {a b d e i : ℕ} :
    i ∈ supp n U V a b d e ↔ i < n ∧ (ent U i a % 3 ≠ 0 ∨ ent U i b % 3 ≠ 0) ∧
      (ent V i d % 3 ≠ 0 ∨ ent V i e % 3 ≠ 0) := by
  unfold supp
  simp [List.mem_filter, List.mem_range]

theorem entZ_zero {U : List (List ℕ)} {i a : ℕ} (h : ent U i a % 3 = 0) : entZ U i a = 0 := by
  unfold entZ
  rw [← ZMod.natCast_mod, h]; simp

theorem D_zero_left {U V : List (List ℕ)} {n a b d e i j : ℕ} (hi : i < n)
    (h : i ∉ supp n U V a b d e) : D U V a b d e i j = 0 := by
  rw [mem_supp] at h
  push Not at h
  have h := h hi
  by_cases hu : ent U i a % 3 ≠ 0 ∨ ent U i b % 3 ≠ 0
  · have hv := h hu
    unfold D; rw [entZ_zero hv.1, entZ_zero hv.2]; ring
  · push Not at hu
    unfold D; rw [entZ_zero hu.1, entZ_zero hu.2]; ring

theorem D_zero_right {U V : List (List ℕ)} {n a b d e i j : ℕ} (hj : j < n)
    (h : j ∉ supp n U V a b d e) : D U V a b d e i j = 0 := by
  rw [mem_supp] at h
  push Not at h
  have h := h hj
  by_cases hu : ent U j a % 3 ≠ 0 ∨ ent U j b % 3 ≠ 0
  · have hv := h hu
    unfold D; rw [entZ_zero hv.1, entZ_zero hv.2]; ring
  · push Not at hu
    unfold D; rw [entZ_zero hu.1, entZ_zero hu.2]; ring

theorem rowOK_coef {n : ℕ} {U V : List (List ℕ)} {a b d e : ℕ} {r : Row}
    (h : rowOK n U V a b d e r = true) (i j : ℕ) (hij : i < j) (hj : j < n) (hj128 : j < 128) :
    ((coef r (i * 128 + j) : ℕ) : ZMod 3) = D U V a b d e i j := by
  unfold rowOK at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  by_cases hS : i ∈ supp n U V a b d e ∧ j ∈ supp n U V a b d e
  · have := h1 i hS.1 j hS.2
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at this
    rcases this with h | h
    · exact absurd hij h
    · rw [cast_eq_of_mod _ _ h, mcN_cast]
  · have hc : coef r (i * 128 + j) = 0 := by
      apply coef_eq_zero_of_forall_ne
      intro p hp hpq
      have := h2 p hp
      simp only [List.contains_iff_mem] at this
      apply hS
      rw [hpq] at this
      have e1 : (i * 128 + j) / 128 = i := by omega
      have e2 : (i * 128 + j) % 128 = j := by omega
      rw [e1, e2] at this
      exact this
    rw [hc]
    rw [not_and_or] at hS
    rcases hS with hS | hS
    · rw [D_zero_left (by omega) hS]; simp
    · rw [D_zero_right hj hS]; simp

theorem dot_y_of_rowOK {n : ℕ} (hn : n ≤ 128) {U V : List (List ℕ)} {a b d e : ℕ} {r : Row}
    (h : rowOK n U V a b d e r = true) (c : ℕ → ZMod 3) :
    dot r (y n c) = X n U V c a d * X n U V c b e - X n U V c a e * X n U V c b d := by
  rw [minor_expand]
  unfold dot
  have hy : ∀ i j, j < 128 → y n c (i * 128 + j) = if i < j ∧ j < n then c i * c j else 0 := by
    intro i j hj
    unfold y
    have e1 : (i * 128 + j) / 128 = i := by omega
    have e2 : (i * 128 + j) % 128 = j := by omega
    rw [e1, e2]
  have step1 : ∀ i ∈ range 128, ∑ j ∈ range 128, ((coef r (i * 128 + j) : ℕ) : ZMod 3) * y n c (i * 128 + j)
      = ∑ j ∈ range 128, (if i < j ∧ j < n then D U V a b d e i j * (c i * c j) else 0) := by
    intro i _
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [hy i j hj]
    split_ifs with hc
    · rw [rowOK_coef h i j hc.1 hc.2 hj]
    · simp
  rw [Finset.sum_congr rfl step1]
  have hsub : range n ⊆ range 128 := Finset.range_subset_range.mpr hn
  symm
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      by_cases hij : i < j
      · simp [hij, hj]
      · simp [hij]
    · intro j _ hj
      rw [Finset.mem_range] at hj
      simp; intro _ h; omega
  · intro i _ hi
    rw [Finset.mem_range] at hi
    apply Finset.sum_eq_zero
    intro j _
    simp; intro h1 h2; omega


/-! ## Chunks, history order, and the triangular finish -/

theorem chunkOK_append (n N : ℕ) (U V : List (List ℕ)) (F : Tr Row) (tau : Tr ℕ) (l1 l2 : List RowData) :
    ∀ s, chunkOK n N U V F tau s (l1 ++ l2) =
      (chunkOK n N U V F tau s l1 && chunkOK n N U V F tau (s + l1.length) l2) := by
  induction l1 with
  | nil => intro s; simp [chunkOK]
  | cons x xs ih =>
    intro s
    simp only [List.cons_append, chunkOK, ih, List.length_cons, Bool.and_assoc]
    rw [show s + 1 + xs.length = s + (xs.length + 1) by omega]

theorem chunkOK_get (n N : ℕ) (U V : List (List ℕ)) (F : Tr Row) (tau : Tr ℕ) :
    ∀ (l : List RowData) (s : ℕ), chunkOK n N U V F tau s l = true →
      ∀ m (hm : m < l.length), (l[m]).1 = s + m ∧ rowDataOK n N U V F tau l[m] = true := by
  intro l
  induction l with
  | nil => intro s _ m hm; simp at hm
  | cons x xs ih =>
    intro s h m hm
    simp only [chunkOK, Bool.and_eq_true, beq_iff_eq] at h
    cases m with
    | zero => simp [h.1.1, h.1.2]
    | succ m =>
      have := ih (s + 1) h.2 m (by simpa using hm)
      simp only [List.getElem_cons_succ]
      exact ⟨by rw [this.1]; omega, this.2⟩

/-- every final row holds, by induction on its pivot time -/
theorem final_rows_hold (n N : ℕ) (hn : n ≤ 128) (U V : List (List ℕ)) (F : Tr Row) (tau : Tr ℕ)
    (l : List RowData) (hl : l.length = N) (h : chunkOK n N U V F tau 0 l = true)
    (c : ℕ → ZMod 3)
    (hX : ∀ a b d e, X n U V c a d * X n U V c b e - X n U V c a e * X n U V c b d = 0) :
    ∀ o, o < N → dot (F.get [] depth o) (y n c) = 0 := by
  have key : ∀ t, ∀ o, o < N → tau.get 0 depth o = t → dot (F.get [] depth o) (y n c) = 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro o ho ht
      have hg := chunkOK_get n N U V F tau l 0 h o (by omega)
      obtain ⟨hidx, hok⟩ := hg
      simp only [zero_add] at hidx
      unfold rowDataOK at hok
      simp only [Bool.and_eq_true, List.all_eq_true] at hok
      obtain ⟨⟨hrow, hhist⟩, happ⟩ := hok
      rw [hidx] at hhist happ
      apply applyOps_sound F (y n c) _ _ _ _ happ
      · rw [dot_y_of_rowOK hn hrow c]; exact hX _ _ _ _
      · intro p hp
        have := hhist p hp
        simp only [decide_eq_true_eq] at this
        exact ih _ (by rw [← ht]; exact this.2) p.2 this.1 rfl
  intro o ho
  exact key _ o ho rfl

theorem sum_grid_single (g : ℕ → ZMod 3) (c : ℕ) (hc : c < 16384) (h : ∀ q, q ≠ c → g q = 0) :
    ∑ i ∈ range 128, ∑ j ∈ range 128, g (i * 128 + j) = g c := by
  rw [Finset.sum_eq_single (c / 128)]
  · rw [Finset.sum_eq_single (c % 128)]
    · congr 1; omega
    · intro j _ hj; apply h; omega
    · intro hj; simp at hj; omega
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j hj
    simp at hj
    apply h; omega
  · intro hi; simp at hi; omega

theorem triOK_get (t : Tr Row) (ca po : Tr ℕ) (N : ℕ) :
    ∀ (L : List (ℕ × ℕ)) (k : ℕ), triOK t ca po N k L = true → ∀ m (hm : m < L.length),
      let R := t.get [] depth (L[m]).1
      let c := (L[m]).2
      ca.get none' depth (k + m) = c ∧ c < 16384 ∧ k + m < N ∧ coef R c % 3 ≠ 0 ∧
        ∀ p ∈ R, coef R p.1 % 3 = 0 ∨ (k + m + 1 ≤ po.get 0 depth p.1 ∧ po.get 0 depth p.1 ≤ N ∧
          ca.get none' depth (po.get 0 depth p.1 - 1) = p.1) := by
  intro L
  induction L with
  | nil => intro k _ m hm; simp at hm
  | cons x xs ih =>
    intro k h m hm
    obtain ⟨r, c⟩ := x
    simp only [triOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, ne_eq,
      List.all_eq_true, Bool.or_eq_true] at h
    cases m with
    | zero =>
      simp only [List.getElem_cons_zero, add_zero]
      refine ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, ?_⟩
      intro p hp
      rcases h.1.2 p hp with h' | h'
      · left; exact h'
      · right; exact ⟨h'.1.1, h'.1.2, h'.2⟩
    | succ m =>
      have := ih (k + 1) h.2 m (by simpa using hm)
      simp only [List.getElem_cons_succ]
      rw [show k + (m + 1) = k + 1 + m by omega]
      exact this

/-- downward induction over pivot positions -/
theorem pivots_zero (t : Tr Row) (ca po : Tr ℕ) (L : List (ℕ × ℕ)) (f : ℕ → ZMod 3)
    (h : triOK t ca po L.length 0 L = true)
    (hold : ∀ m (hm : m < L.length), dot (t.get [] depth (L[m]).1) f = 0) :
    ∀ m, m < L.length → f (ca.get none' depth m) = 0 := by
  have hg := triOK_get t ca po L.length L 0 h
  have main : ∀ d, ∀ m, m < L.length → L.length - m ≤ d → f (ca.get none' depth m) = 0 := by
    intro d
    induction d with
    | zero => intro m hm hd; omega
    | succ d ih =>
      intro m hm hd
      obtain ⟨hca, hc, _, hcoef, hkeys⟩ := hg m hm
      simp only [zero_add] at hca hkeys
      set R := t.get [] depth (L[m]).1
      set c := (L[m]).2
      have hR := hold m hm
      unfold dot at hR
      rw [sum_grid_single (fun q => ((coef R q : ℕ) : ZMod 3) * f q) c hc] at hR
      · rw [hca]
        have mz : ∀ a b : ZMod 3, a * b = 0 → a = 0 ∨ b = 0 := by decide
        rcases mz _ _ hR with h0 | h0
        · exact absurd h0 (cast_ne_zero_of_mod _ hcoef)
        · exact h0
      · intro q hq
        by_cases hz : ((coef R q : ℕ) : ZMod 3) = 0
        · simp [hz]
        · have hmod : coef R q % 3 ≠ 0 := fun h' => hz (by rw [← ZMod.natCast_mod, h']; simp)
          have hne : coef R q ≠ 0 := fun h' => hmod (by rw [h'])
          obtain ⟨p, hp, rfl⟩ := exists_key_of_coef_ne R q hne
          rcases hkeys p hp with h' | ⟨h1, h2, h3⟩
          · exact absurd h' hmod
          · have hne' : po.get 0 depth p.1 - 1 ≠ m := by
              intro heq; rw [heq, hca] at h3; exact hq h3.symm
            have := ih (po.get 0 depth p.1 - 1) (by omega) (by omega)
            rw [h3] at this
            simp [this]
  intro m hm
  exact main _ m hm le_rfl

theorem crossOK_spec (n : ℕ) (comp : List ℕ) (ca po : Tr ℕ) (N : ℕ)
    (h : crossOK n comp ca po N = true) (i j : ℕ) (hij : i < j) (hj : j < n)
    (hc : comp.getD i 0 ≠ comp.getD j 0) :
    1 ≤ po.get 0 depth (i * 128 + j) ∧ po.get 0 depth (i * 128 + j) ≤ N ∧
      ca.get none' depth (po.get 0 depth (i * 128 + j) - 1) = i * 128 + j := by
  unfold crossOK at h
  simp only [List.all_eq_true, List.mem_range] at h
  have := h i (by omega) j hj
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq,
    Bool.and_eq_true, decide_eq_true_eq] at this
  rcases this with (h1 | h1) | h1
  · exact absurd hij h1
  · exact absurd h1 hc
  · exact ⟨h1.1.1, h1.1.2, h1.2⟩

/-- **Step 1 (span forcing).** If the chunk checks and the final check pass, then for any
coefficients `c` making `Σ c_i u_i v_iᵀ` rank at most one (all 2×2 minors vanish),
every crossing pair has `c_i c_j = 0`. -/
theorem span_forcing (n N : ℕ) (U V : List (List ℕ)) (F : Tr Row) (tau : Tr ℕ)
    (comp : List ℕ) (piv : List (ℕ × ℕ)) (l : List RowData)
    (hl : l.length = N) (h : chunkOK n N U V F tau 0 l = true)
    (hfin : finalOK2 n N comp piv F = true)
    (c : ℕ → ZMod 3)
    (hX : ∀ a b d e, X n U V c a d * X n U V c b e - X n U V c a e * X n U V c b d = 0) :
    ∀ i j, i < j → j < n → comp.getD i 0 ≠ comp.getD j 0 → c i * c j = 0 := by
  unfold finalOK2 at hfin
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hfin
  obtain ⟨⟨hn, hpiv⟩, htri, hcross⟩ := hfin
  have hrows := final_rows_hold n N hn U V F tau l hl h c hX
  set tr := mkTrees 0 piv .nil .nil
  have hz := pivots_zero F tr.1 tr.2 piv (y n c) htri
    (fun m hm => hrows _ (by simpa using hpiv _ (List.getElem_mem hm)))
  intro i j hij hj hc
  obtain ⟨h1, h2, h3⟩ := crossOK_spec n comp tr.1 tr.2 piv.length hcross i j hij hj hc
  have := hz (tr.2.get 0 depth (i * 128 + j) - 1) (by omega)
  rw [h3] at this
  unfold y at this
  have e1 : (i * 128 + j) / 128 = i := by omega
  have e2 : (i * 128 + j) % 128 = j := by omega
  rw [e1, e2, if_pos ⟨hij, hj⟩] at this
  exact this


theorem chunkOK_append_true {n N : ℕ} {U V : List (List ℕ)} {F : Tr Row} {tau : Tr ℕ}
    {l1 l2 : List RowData} {s t : ℕ} (h1 : chunkOK n N U V F tau s l1 = true)
    (ht : s + l1.length = t) (h2 : chunkOK n N U V F tau t l2 = true) :
    chunkOK n N U V F tau s (l1 ++ l2) = true := by
  rw [chunkOK_append, h1, ht, h2]; rfl

end Span
