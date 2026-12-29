import ClaudeLean.Span.MM_stapleton
import ClaudeLean.TripleFour

/-! BOUND.md step 4, first part, for `stapleton`: no four-set containing the exceptional triple
[22, 37, 45] can be replaced by 3 new products (any outputs for the 89 kept pairs). -/

namespace Span
open ClaudeLean
set_option maxRecDepth 200000

def stapletonLd : List (List ℕ) := [[1,0,0,0,0,2,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0], [0,0,0,1,0,0,0,0,2,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0], [0,0,1,0,0,0,0,2,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0]]
def stapletonHd : List (List ℕ) := [[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0], [0,0,0,0,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0]]
def stapletonL (k : Fin 3) (a : Fin 25) : ZMod 3 := get2 stapletonLd k.1 a.1
def stapletonH (k : Fin 3) (a : Fin 25) : ZMod 3 := get2 stapletonHd k.1 a.1
def stapletonom : Fin 25 → ZMod 3 := fun c => get2 [[0,0,0,0,1,0,0,0,0,2,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0]] 0 c.1
def stapletontri : Finset (Fin 93) := {22, 37, 45}

theorem stapleton_tkill : ∀ i, i ∉ stapletontri → (∀ k, ∑ a, stapletonL k a * GateL.uF stapletonU i a = 0) ∨
    (∀ k, ∑ b, stapletonH k b * GateL.uF stapletonV i b = 0) := by
  unfold GateL.uF entZ ent; decide +kernel
theorem stapleton_tsl : ∀ c : Fin 25, ∀ k k', ∑ a, ∑ b, stapletonL k a * mmSl (e25 c.val) a b * stapletonH k' b =
    if k = k' then stapletonom c else 0 := by decide +kernel
theorem stapleton_tnp : ∀ x, x ∉ stapletontri → ∀ α : ZMod 3, ∃ r, GateL.uF stapletonW x r ≠ α * stapletonom r := by
  unfold GateL.uF entZ ent; decide +kernel

/-- **Step 4 (triple part) for `stapleton`.** -/
theorem stapleton_triple_four (x : Fin 93) (hx : x ∉ stapletontri)
    (w' : Fin 93 → Fin 25 → ZMod 3) (a b z : Fin 3 → Fin 25 → ZMod 3)
    (hMM : ∀ p q r : Fin 25, ((GateL.mmT p.val q.val r.val : ℕ) : ZMod 3) =
      ∑ i ∈ (insert x stapletontri)ᶜ, GateL.uF stapletonU i p * GateL.uF stapletonV i q * w' i r +
        ∑ j, a j p * b j q * z j r) : False :=
  GateL.triple_four stapletonU stapletonV stapletonW stapletonPsi stapleton_psiOK stapleton_tens stapletonL stapletonH stapletonom ⟨4, by norm_num⟩
    (by decide +kernel) stapletontri stapleton_tkill stapleton_tsl stapleton_tnp x hx w' a b z hMM
end Span
