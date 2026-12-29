import ClaudeLean.Gate
import Mathlib.Algebra.Field.ZMod
import ClaudeLean.Span.Sound

/-!
# The rank gate for formulas given as lists

Bridges list data (as in the span certificates) to `Gate.gate_lt`. The dual functionals `ψ`
and the per-component inverses `Y` are sparse lists checked by `psiOK` and `yOK`.
-/

namespace GateL
open Finset Span

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- formula entries as functions -/
def uF {R : ℕ} (U : List (List ℕ)) (i : Fin R) (p : Fin 25) : ZMod 3 := entZ U i.val p.val

def psiRow (L : List (ℕ × ℕ × ℕ)) (p q : Fin 25) : ZMod 3 :=
  (L.map fun e => if e.1 = p.val ∧ e.2.1 = q.val then ((e.2.2 : ℕ) : ZMod 3) else 0).sum

def psiF {R : ℕ} (P : List (List (ℕ × ℕ × ℕ))) (l : Fin R) (p q : Fin 25) : ZMod 3 :=
  psiRow (P.getD l.val []) p q

def yRow (L : List (ℕ × ℕ)) (r : Fin 25) : ZMod 3 :=
  (L.map fun e => if e.1 = r.val then ((e.2 : ℕ) : ZMod 3) else 0).sum

def yF {R : ℕ} (Yd : List (List (ℕ × ℕ))) (r : Fin 25) (l : Fin R) : ZMod 3 := yRow (Yd.getD l.val []) r

def psiOK (R : ℕ) (U V : List (List ℕ)) (P : List (List (ℕ × ℕ × ℕ))) : Bool :=
  (List.range R).all fun l =>
    ((P.getD l []).all fun e => decide (e.1 < 25) && decide (e.2.1 < 25)) &&
    (List.range R).all fun i =>
      ((P.getD l []).map fun e => e.2.2 * ent U i e.1 * ent V i e.2.1).sum % 3 == if l = i then 1 else 0

def yOK (R : ℕ) (W : List (List ℕ)) (comp : List ℕ) (Yd : List (List (ℕ × ℕ))) : Bool :=
  (List.range R).all fun l' =>
    ((Yd.getD l' []).all fun e => decide (e.1 < 25)) &&
    (List.range R).all fun l =>
      comp.getD l 0 != comp.getD l' 0 ||
      ((Yd.getD l' []).map fun e => ent W l e.1 * e.2).sum % 3 == if l = l' then 1 else 0

def lenOK (U : List (List ℕ)) : Bool := U.all fun r => decide (r.length ≤ 25)

theorem psiRow_sum (L : List (ℕ × ℕ × ℕ)) (hL : ∀ e ∈ L, e.1 < 25 ∧ e.2.1 < 25)
    (g : ℕ → ℕ → ZMod 3) :
    ∑ p : Fin 25, ∑ q : Fin 25, psiRow L p q * g p.val q.val =
      (L.map fun e => ((e.2.2 : ℕ) : ZMod 3) * g e.1 e.2.1).sum := by
  induction L with
  | nil => simp only [psiRow, List.map_nil, List.sum_nil, zero_mul, Finset.sum_const_zero]
  | cons e L ih =>
    have hL' : ∀ e ∈ L, e.1 < 25 ∧ e.2.1 < 25 := fun e' he' => hL e' (by simp [he'])
    have he := hL e (by simp)
    have ih := ih hL'
    unfold psiRow at ih ⊢
    rw [List.map_cons, List.sum_cons, ← ih]
    have h1 : ∀ p q : Fin 25, (List.map (fun e' => if e'.1 = p.val ∧ e'.2.1 = q.val then
        ((e'.2.2 : ℕ) : ZMod 3) else 0) (e :: L)).sum * g p.val q.val
       = (if e.1 = p.val ∧ e.2.1 = q.val then ((e.2.2 : ℕ) : ZMod 3) else 0) * g p.val q.val +
         (List.map (fun e' => if e'.1 = p.val ∧ e'.2.1 = q.val then ((e'.2.2 : ℕ) : ZMod 3) else 0)
           L).sum * g p.val q.val := by
      intro p q; rw [List.map_cons, List.sum_cons, add_mul]
    simp_rw [h1, Finset.sum_add_distrib]
    rw [add_left_inj]
    rw [Finset.sum_eq_single ⟨e.1, he.1⟩]
    · rw [Finset.sum_eq_single ⟨e.2.1, he.2⟩]
      · simp only [and_self, ite_true]
      · intro q _ hq
        have : ¬ (e.1 = e.1 ∧ e.2.1 = q.val) := fun h => hq (Fin.ext h.2.symm)
        rw [if_neg this, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro p _ hp
      apply Finset.sum_eq_zero
      intro q _
      have : ¬ (e.1 = p.val ∧ e.2.1 = q.val) := fun h => hp (Fin.ext h.1.symm)
      rw [if_neg this, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem yRow_sum (L : List (ℕ × ℕ)) (hL : ∀ e ∈ L, e.1 < 25) (g : ℕ → ZMod 3) :
    ∑ r : Fin 25, g r.val * yRow L r = (L.map fun e => g e.1 * ((e.2 : ℕ) : ZMod 3)).sum := by
  induction L with
  | nil => simp only [yRow, List.map_nil, List.sum_nil, mul_zero, Finset.sum_const_zero]
  | cons e L ih =>
    have hL' : ∀ e ∈ L, e.1 < 25 := fun e' he' => hL e' (by simp [he'])
    have he := hL e (by simp)
    have ih := ih hL'
    unfold yRow at ih ⊢
    rw [List.map_cons, List.sum_cons, ← ih]
    have h1 : ∀ r : Fin 25, g r.val * (List.map (fun e' => if e'.1 = r.val then
        ((e'.2 : ℕ) : ZMod 3) else 0) (e :: L)).sum
       = g r.val * (if e.1 = r.val then ((e.2 : ℕ) : ZMod 3) else 0) +
         g r.val * (List.map (fun e' => if e'.1 = r.val then ((e'.2 : ℕ) : ZMod 3) else 0) L).sum := by
      intro r; rw [List.map_cons, List.sum_cons, mul_add]
    simp_rw [h1, Finset.sum_add_distrib]
    rw [add_left_inj]
    rw [Finset.sum_eq_single ⟨e.1, he⟩]
    · simp only [ite_true]
    · intro r _ hr
      have : ¬ (e.1 = r.val) := fun h => hr (Fin.ext h.symm)
      rw [if_neg this, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem hpsi_of {R : ℕ} (U V : List (List ℕ)) (P : List (List (ℕ × ℕ × ℕ)))
    (h : psiOK R U V P = true) :
    Gate.Hψ (uF (R := R) U) (uF V) (psiF P) := by
  intro l i
  unfold psiOK at h
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨hb, hv⟩ := h l.val l.isLt
  have := psiRow_sum (P.getD l.val []) hb (fun p q => entZ U i.val p * entZ V i.val q)
  simp only [psiF, uF]
  rw [this]
  have hv := hv i.val i.isLt
  have hc : ((((P.getD l.val []).map fun e => e.2.2 * ent U i.val e.1 * ent V i.val e.2.1).sum : ℕ)
      : ZMod 3) = if l = i then 1 else 0 := by
    rw [← ZMod.natCast_mod, hv]
    by_cases hli : l = i
    · subst hli; simp
    · have : l.val ≠ i.val := fun h' => hli (Fin.ext h')
      simp [hli, this]
  rw [Nat.cast_list_sum, List.map_map] at hc
  rw [← hc]
  congr 1
  apply List.map_congr_left
  intro e _
  simp only [Function.comp, entZ]
  push_cast
  ring

theorem hind_of {R : ℕ} (W : List (List ℕ)) (comp : List ℕ) (Yd : List (List (ℕ × ℕ)))
    (h : yOK R W comp Yd = true) (κ : ℕ) :
    ∃ Y : Fin 25 → Fin R → ZMod 3, ∀ l l' : Fin R, comp.getD l.val 0 = κ → comp.getD l'.val 0 = κ →
      ∑ r, uF W l r * Y r l' = if l = l' then 1 else 0 := by
  refine ⟨yF Yd, ?_⟩
  intro l l' hl hl'
  unfold yOK at h
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at h
  obtain ⟨hb, hv⟩ := h l'.val l'.isLt
  have := yRow_sum (Yd.getD l'.val []) hb (fun r => entZ W l.val r)
  simp only [yF, uF]
  rw [this]
  rcases hv l.val l.isLt with hv | hv
  · exact absurd (hl.trans hl'.symm) hv
  have hc : ((((Yd.getD l'.val []).map fun e => ent W l.val e.1 * e.2).sum : ℕ) : ZMod 3) =
      if l = l' then 1 else 0 := by
    rw [← ZMod.natCast_mod, hv]
    by_cases hli : l = l'
    · subst hli; simp
    · have : l.val ≠ l'.val := fun h' => hli (Fin.ext h')
      simp [hli, this]
  rw [Nat.cast_list_sum, List.map_map] at hc
  rw [← hc]
  congr 1
  apply List.map_congr_left
  intro e _
  simp only [Function.comp, entZ]
  push_cast
  ring

theorem ent_zero_of_ge (U : List (List ℕ)) (hl : lenOK U = true) (i a : ℕ) (ha : 25 ≤ a) :
    ent U i a = 0 := by
  unfold lenOK at hl
  rw [List.all_eq_true] at hl
  unfold ent
  rw [List.getD_eq_getElem?_getD (l := U.getD i [])]
  have hlen : (U.getD i []).length ≤ 25 := by
    rw [List.getD_eq_getElem?_getD]
    by_cases hi : i < U.length
    · rw [List.getElem?_eq_getElem hi]
      have := hl _ (List.getElem_mem hi)
      simpa using this
    · rw [List.getElem?_eq_none (by omega)]; simp
  rw [List.getElem?_eq_none (by omega)]
  rfl

theorem X_zero_of_ge {R : ℕ} (U V : List (List ℕ)) (hU : lenOK U = true) (hV : lenOK V = true)
    (c : ℕ → ZMod 3) (a d : ℕ) (h : 25 ≤ a ∨ 25 ≤ d) : X R U V c a d = 0 := by
  unfold X
  apply Finset.sum_eq_zero
  intro i _
  rcases h with h | h
  · simp [entZ, ent_zero_of_ge U hU i a h]
  · simp [entZ, ent_zero_of_ge V hV i d h]

theorem step1_bridge {R : ℕ} (U V : List (List ℕ)) (comp : List ℕ)
    (hU : lenOK U = true) (hV : lenOK V = true)
    (hspan : ∀ c : ℕ → ZMod 3, (∀ a b d e, X R U V c a d * X R U V c b e -
        X R U V c a e * X R U V c b d = 0) →
      ∀ i j, i < j → j < R → comp.getD i 0 ≠ comp.getD j 0 → c i * c j = 0) :
    ∀ c : Fin R → ZMod 3, (∀ p p' q q', Gate.Xc (uF U) (uF V) c p q * Gate.Xc (uF U) (uF V) c p' q' -
        Gate.Xc (uF U) (uF V) c p q' * Gate.Xc (uF U) (uF V) c p' q = 0) →
      ∀ i i', comp.getD i.val 0 ≠ comp.getD i'.val 0 → c i * c i' = 0 := by
  intro c hc
  let c' : ℕ → ZMod 3 := fun n => if h : n < R then c ⟨n, h⟩ else 0
  have hXeq : ∀ a d (ha : a < 25) (hd : d < 25),
      X R U V c' a d = Gate.Xc (uF U) (uF V) c ⟨a, ha⟩ ⟨d, hd⟩ := by
    intro a d ha hd
    unfold X Gate.Xc
    rw [Finset.sum_range (fun i => c' i * entZ U i a * entZ V i d)]
    apply Finset.sum_congr rfl
    intro i _
    simp only [c', uF, dif_pos i.isLt]
    ring
  have hmin : ∀ a b d e, X R U V c' a d * X R U V c' b e - X R U V c' a e * X R U V c' b d = 0 := by
    intro a b d e
    by_cases ha : a < 25
    · by_cases hb : b < 25
      · by_cases hd : d < 25
        · by_cases he : e < 25
          · rw [hXeq a d ha hd, hXeq b e hb he, hXeq a e ha he, hXeq b d hb hd]
            exact hc _ _ _ _
          · rw [X_zero_of_ge U V hU hV c' b e (Or.inr (by omega)),
              X_zero_of_ge U V hU hV c' a e (Or.inr (by omega))]; ring
        · rw [X_zero_of_ge U V hU hV c' a d (Or.inr (by omega)),
            X_zero_of_ge U V hU hV c' b d (Or.inr (by omega))]; ring
      · rw [X_zero_of_ge U V hU hV c' b e (Or.inl (by omega)),
          X_zero_of_ge U V hU hV c' b d (Or.inl (by omega))]; ring
    · rw [X_zero_of_ge U V hU hV c' a d (Or.inl (by omega)),
        X_zero_of_ge U V hU hV c' a e (Or.inl (by omega))]; ring
  have hs := hspan c' hmin
  intro i i' hne
  rcases lt_trichotomy i.val i'.val with hlt | heq | hgt
  · have := hs i.val i'.val hlt i'.isLt hne
    simpa [c', dif_pos i.isLt, dif_pos i'.isLt] using this
  · exact absurd (by rw [heq]) hne
  · have := hs i'.val i.val hgt i.isLt (Ne.symm hne)
    simp only [c', dif_pos i.isLt, dif_pos i'.isLt] at this
    rw [mul_comm]; exact this

/-- **Rank gate for a formula given as lists.** -/
theorem gate_lists {R : ℕ} (U V W : List (List ℕ)) (comp : List ℕ)
    (P : List (List (ℕ × ℕ × ℕ))) (Yd : List (List (ℕ × ℕ)))
    (hP : psiOK R U V P = true) (hY : yOK R W comp Yd = true)
    (hU : lenOK U = true) (hV : lenOK V = true)
    (hspan : ∀ c : ℕ → ZMod 3, (∀ a b d e, X R U V c a d * X R U V c b e -
        X R U V c a e * X R U V c b d = 0) →
      ∀ i j, i < j → j < R → comp.getD i 0 ≠ comp.getD j 0 → c i * c j = 0)
    (S : Finset (Fin R)) {m : ℕ} (w' : Fin R → Fin 25 → ZMod 3) (a b z : Fin m → Fin 25 → ZMod 3)
    (hT : Gate.HT (uF U) (uF V) (uF W) S w' a b z) (hk : m + 1 = S.card) :
    (Gate.WS (uF W) S).rank < m :=
  Gate.gate_lt (uF U) (uF V) (uF W) S w' a b z (psiF P) (hpsi_of U V P hP) hT
    (fun i => comp.getD i.val 0) (step1_bridge U V comp hU hV hspan) (hind_of W comp Yd hY) hk

end GateL
