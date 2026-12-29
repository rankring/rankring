import ClaudeLean.Span.MM_polished
import ClaudeLean.TripleFour

/-! BOUND.md step 4, first part, for `polished`: no four-set containing the exceptional triple
[38, 56, 66] can be replaced by 3 new products (any outputs for the 89 kept pairs). -/

namespace Span
open ClaudeLean
set_option maxRecDepth 200000

def polishedLd : List (List ℕ) := [[0,0,1,0,0,0,0,2,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0], [0,0,0,1,0,0,0,0,2,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0], [1,0,0,0,0,2,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0]]
def polishedHd : List (List ℕ) := [[0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0], [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0], [0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def polishedL (k : Fin 3) (a : Fin 25) : ZMod 3 := get2 polishedLd k.1 a.1
def polishedH (k : Fin 3) (a : Fin 25) : ZMod 3 := get2 polishedHd k.1 a.1
def polishedom : Fin 25 → ZMod 3 := fun c => get2 [[0,0,1,0,0,0,0,2,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0]] 0 c.1
def polishedtri : Finset (Fin 93) := {38, 56, 66}

theorem polished_tkill : ∀ i, i ∉ polishedtri → (∀ k, ∑ a, polishedL k a * GateL.uF polishedU i a = 0) ∨
    (∀ k, ∑ b, polishedH k b * GateL.uF polishedV i b = 0) := by
  unfold GateL.uF entZ ent; decide +kernel
theorem polished_tsl : ∀ c : Fin 25, ∀ k k', ∑ a, ∑ b, polishedL k a * mmSl (e25 c.val) a b * polishedH k' b =
    if k = k' then polishedom c else 0 := by decide +kernel
theorem polished_tnp : ∀ x, x ∉ polishedtri → ∀ α : ZMod 3, ∃ r, GateL.uF polishedW x r ≠ α * polishedom r := by
  unfold GateL.uF entZ ent; decide +kernel

/-- **Step 4 (triple part) for `polished`.** -/
theorem polished_triple_four (x : Fin 93) (hx : x ∉ polishedtri)
    (w' : Fin 93 → Fin 25 → ZMod 3) (a b z : Fin 3 → Fin 25 → ZMod 3)
    (hMM : ∀ p q r : Fin 25, ((GateL.mmT p.val q.val r.val : ℕ) : ZMod 3) =
      ∑ i ∈ (insert x polishedtri)ᶜ, GateL.uF polishedU i p * GateL.uF polishedV i q * w' i r +
        ∑ j, a j p * b j q * z j r) : False :=
  GateL.triple_four polishedU polishedV polishedW polishedPsi polished_psiOK polished_tens polishedL polishedH polishedom ⟨2, by norm_num⟩
    (by decide +kernel) polishedtri polished_tkill polished_tsl polished_tnp x hx w' a b z hMM
end Span
