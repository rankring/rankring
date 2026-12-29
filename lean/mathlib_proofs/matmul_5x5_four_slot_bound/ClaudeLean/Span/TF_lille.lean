import ClaudeLean.Span.MM_lille
import ClaudeLean.TripleFour

/-! BOUND.md step 4, first part, for `lille`: no four-set containing the exceptional triple
[56, 62, 86] can be replaced by 3 new products (any outputs for the 89 kept pairs). -/

namespace Span
open ClaudeLean
set_option maxRecDepth 200000

def lilleLd : List (List ℕ) := [[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,2,0,0,0,0], [0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,2,0,0,0], [0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,2,0,0]]
def lilleHd : List (List ℕ) := [[0,0,0,1,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [0,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,0,0,0]]
def lilleL (k : Fin 3) (a : Fin 25) : ZMod 3 := get2 lilleLd k.1 a.1
def lilleH (k : Fin 3) (a : Fin 25) : ZMod 3 := get2 lilleHd k.1 a.1
def lilleom : Fin 25 → ZMod 3 := fun c => get2 [[0,0,0,1,2,0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,0,0,0,2,1]] 0 c.1
def lilletri : Finset (Fin 93) := {56, 62, 86}

theorem lille_tkill : ∀ i, i ∉ lilletri → (∀ k, ∑ a, lilleL k a * GateL.uF lilleU i a = 0) ∨
    (∀ k, ∑ b, lilleH k b * GateL.uF lilleV i b = 0) := by
  unfold GateL.uF entZ ent; decide +kernel
theorem lille_tsl : ∀ c : Fin 25, ∀ k k', ∑ a, ∑ b, lilleL k a * mmSl (e25 c.val) a b * lilleH k' b =
    if k = k' then lilleom c else 0 := by decide +kernel
theorem lille_tnp : ∀ x, x ∉ lilletri → ∀ α : ZMod 3, ∃ r, GateL.uF lilleW x r ≠ α * lilleom r := by
  unfold GateL.uF entZ ent; decide +kernel

/-- **Step 4 (triple part) for `lille`.** -/
theorem lille_triple_four (x : Fin 93) (hx : x ∉ lilletri)
    (w' : Fin 93 → Fin 25 → ZMod 3) (a b z : Fin 3 → Fin 25 → ZMod 3)
    (hMM : ∀ p q r : Fin 25, ((GateL.mmT p.val q.val r.val : ℕ) : ZMod 3) =
      ∑ i ∈ (insert x lilletri)ᶜ, GateL.uF lilleU i p * GateL.uF lilleV i q * w' i r +
        ∑ j, a j p * b j q * z j r) : False :=
  GateL.triple_four lilleU lilleV lilleW lillePsi lille_psiOK lille_tens lilleL lilleH lilleom ⟨3, by norm_num⟩
    (by decide +kernel) lilletri lille_tkill lille_tsl lille_tnp x hx w' a b z hMM
end Span
