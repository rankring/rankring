import ClaudeLean.FourLines

/-! The 5×5 matrix multiplication tensor over `ZMod 3`, in the layout of the team's
formula files: `T[i*5+j, j*5+k, i*5+k] = 1`, all other entries `0`. -/

namespace ClaudeLean

def mm (a b c : Fin 25) : ZMod 3 :=
  if a.1 / 5 = c.1 / 5 ∧ a.1 % 5 = b.1 / 5 ∧ b.1 % 5 = c.1 % 5 then 1 else 0

def idx (a b : Fin 25) : Fin 25 := ⟨5 * (a.1 / 5) + b.1 % 5, by omega⟩

theorem mm_eq : ∀ a b c : Fin 25,
    mm a b c = if a.1 % 5 = b.1 / 5 then (if c = idx a b then 1 else 0) else 0 := by
  decide +kernel

def mmSl (ℓ : Fin 25 → ZMod 3) (a b : Fin 25) : ZMod 3 :=
  if a.1 % 5 = b.1 / 5 then ℓ (idx a b) else 0

theorem mm_slice (ℓ : Fin 25 → ZMod 3) (a b : Fin 25) : ∑ c, mm a b c * ℓ c = mmSl ℓ a b := by
  simp only [mm_eq, mmSl]
  split_ifs <;> simp

/-- Read entry `(i, j)` of a list of rows as an element of `ZMod 3`. -/
def get2 (M : List (List ℕ)) (i j : ℕ) : ZMod 3 := ((M.getD i []).getD j 0 : ℕ)

def e25 (j : ℕ) : Fin 25 → ZMod 3 := fun c => if c.1 = j then 1 else 0

end ClaudeLean

namespace ClaudeLean

/-- Four certified slice bounds on the plane `α, γ` exceeding `3 m` rule out every
decomposition of the 5×5 tensor that keeps the input pairs in `kept` and adds `m` products. -/
theorem no_replacement_of_certs {R m b1 b2 b3 b4 : ℕ}
    (U V : Fin R → Fin 25 → ZMod 3) (kept : Finset (Fin R)) (α γ : Fin 25 → ZMod 3)
    (L1 : Fin b1 → Fin 25 → ZMod 3) (H1 : Fin b1 → Fin 25 → ZMod 3)
    (L2 : Fin b2 → Fin 25 → ZMod 3) (H2 : Fin b2 → Fin 25 → ZMod 3)
    (L3 : Fin b3 → Fin 25 → ZMod 3) (H3 : Fin b3 → Fin 25 → ZMod 3)
    (L4 : Fin b4 → Fin 25 → ZMod 3) (H4 : Fin b4 → Fin 25 → ZMod 3)
    (k1 : ∀ i ∈ kept, (∀ k, ∑ a, L1 k a * U i a = 0) ∨ (∀ k, ∑ b, H1 k b * V i b = 0))
    (k2 : ∀ i ∈ kept, (∀ k, ∑ a, L2 k a * U i a = 0) ∨ (∀ k, ∑ b, H2 k b * V i b = 0))
    (k3 : ∀ i ∈ kept, (∀ k, ∑ a, L3 k a * U i a = 0) ∨ (∀ k, ∑ b, H3 k b * V i b = 0))
    (k4 : ∀ i ∈ kept, (∀ k, ∑ a, L4 k a * U i a = 0) ∨ (∀ k, ∑ b, H4 k b * V i b = 0))
    (i1 : ∀ k k', (∑ a, ∑ b, L1 k a * mmSl α a b * H1 k' b) = if k = k' then 1 else 0)
    (i2 : ∀ k k', (∑ a, ∑ b, L2 k a * mmSl γ a b * H2 k' b) = if k = k' then 1 else 0)
    (i3 : ∀ k k', (∑ a, ∑ b, L3 k a * mmSl (α + γ) a b * H3 k' b) = if k = k' then 1 else 0)
    (i4 : ∀ k k', (∑ a, ∑ b, L4 k a * mmSl (α + 2 • γ) a b * H4 k' b) = if k = k' then 1 else 0)
    (hsum : 3 * m < b1 + b2 + b3 + b4) :
    ¬ ∃ (cw : Fin R → Fin 25 → ZMod 3) (u' v' w' : Fin m → Fin 25 → ZMod 3),
      ∀ a b c, mm a b c = (∑ i ∈ kept, U i a * V i b * cw i c) + ∑ j, u' j a * v' j b * w' j c := by
  rintro ⟨cw, u', v', w', h⟩
  have h1 := slice_bound mm kept U V cw u' v' w' h α L1 H1 k1 (mmSl α) (mm_slice α) i1
  have h2 := slice_bound mm kept U V cw u' v' w' h γ L2 H2 k2 (mmSl γ) (mm_slice γ) i2
  have h3 := slice_bound mm kept U V cw u' v' w' h (α + γ) L3 H3 k3 _ (mm_slice _) i3
  have h4 := slice_bound mm kept U V cw u' v' w' h (α + 2 • γ) L4 H4 k4 _ (mm_slice _) i4
  have hc := four_count_le w' α γ
  simp only [pairCount, Fintype.card_fin] at hc
  omega

end ClaudeLean
