import ClaudeLean.GateLists
import Mathlib.Tactic.IntervalCases

/-! The 93-term list formulas compute 5×5 matrix multiplication (mod 3), and the gate restated
for any formula of the matrix multiplication tensor. -/

namespace GateL
open Finset Span

def mmT (p q r : ℕ) : ℕ := if p / 5 = r / 5 ∧ p % 5 = q / 5 ∧ q % 5 = r % 5 then 1 else 0

def natSum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => natSum f k + f k

theorem natSum_eq (f : ℕ → ℕ) (k : ℕ) : natSum f k = ∑ i ∈ range k, f i := by
  induction k with
  | zero => rfl
  | succ k ih => rw [natSum, ih, Finset.sum_range_succ]

def tensOK (R : ℕ) (U V W : List (List ℕ)) (p : ℕ) : Bool :=
  (List.range 25).all fun q => (List.range 25).all fun r =>
    natSum (fun i => ent U i p * ent V i q * ent W i r) R % 3 == mmT p q r

theorem tens_of {R : ℕ} (U V W : List (List ℕ)) (h : ∀ p < 25, tensOK R U V W p = true)
    (p q r : Fin 25) :
    ∑ i : Fin R, uF U i p * uF V i q * uF W i r = ((mmT p.val q.val r.val : ℕ) : ZMod 3) := by
  have hp := h p.val p.isLt
  unfold tensOK at hp
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hp
  have := hp q.val q.isLt r.val r.isLt
  rw [← this, ZMod.natCast_mod, natSum_eq, Nat.cast_sum,
    Finset.sum_range (fun i => ((ent U i p * ent V i q * ent W i r : ℕ) : ZMod 3))]
  apply Finset.sum_congr rfl
  intro i _
  simp [uF, entZ]

/-- Gate for formulas of the matrix multiplication tensor itself. -/
theorem gate_mm {R : ℕ} (U V W : List (List ℕ)) (comp : List ℕ)
    (P : List (List (ℕ × ℕ × ℕ))) (Yd : List (List (ℕ × ℕ)))
    (hP : psiOK R U V P = true) (hY : yOK R W comp Yd = true)
    (hU : lenOK U = true) (hV : lenOK V = true)
    (htens : ∀ p < 25, tensOK R U V W p = true)
    (hspan : ∀ c : ℕ → ZMod 3, (∀ a b d e, X R U V c a d * X R U V c b e -
        X R U V c a e * X R U V c b d = 0) →
      ∀ i j, i < j → j < R → comp.getD i 0 ≠ comp.getD j 0 → c i * c j = 0)
    (S : Finset (Fin R)) {m : ℕ} (w' : Fin R → Fin 25 → ZMod 3) (a b z : Fin m → Fin 25 → ZMod 3)
    (hMM : ∀ p q r : Fin 25, ((mmT p.val q.val r.val : ℕ) : ZMod 3) =
      ∑ i ∈ Sᶜ, uF U i p * uF V i q * w' i r + ∑ j, a j p * b j q * z j r)
    (hk : m + 1 = S.card) :
    (Gate.WS (uF W) S).rank < m :=
  gate_lists U V W comp P Yd hP hY hU hV hspan S w' a b z
    (fun p q r => (tens_of U V W htens p q r).trans (hMM p q r)) hk

end GateL
