import ClaudeLean.TripleFour

/-! Glue between the Span-form hypothesis (`∑ i ∈ Sᶜ`, `mmT`) and the per-set theorems
(`∑ i ∈ kept`, `mm`). -/

namespace C4
open ClaudeLean

theorem kept_eq (S : Finset (Fin 93)) (l : List ℕ) (h : S.image Fin.val = l.toFinset) :
    (Finset.univ.filter fun i : Fin 93 => i.1 ∉ l) = Sᶜ := by
  ext i
  have : i ∈ S ↔ i.1 ∈ S.image Fin.val := by
    constructor
    · intro hi; exact Finset.mem_image_of_mem _ hi
    · intro hi; obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hi; rwa [← Fin.ext he]
  rw [h, List.mem_toFinset] at this
  simp [this]

theorem adapt (UL VL : List (List ℕ)) (U V : Fin 93 → Fin 25 → ZMod 3)
    (hU : ∀ i p, U i p = GateL.uF UL i p) (hV : ∀ i p, V i p = GateL.uF VL i p)
    (S kept : Finset (Fin 93)) (hk : kept = Sᶜ) {k : ℕ}
    (w' : Fin 93 → Fin 25 → ZMod 3) (a b z : Fin k → Fin 25 → ZMod 3)
    (hMM : ∀ p q r : Fin 25, ((GateL.mmT p.val q.val r.val : ℕ) : ZMod 3) =
      ∑ i ∈ Sᶜ, GateL.uF UL i p * GateL.uF VL i q * w' i r + ∑ j, a j p * b j q * z j r) :
    ∃ (cw : Fin 93 → Fin 25 → ZMod 3) (u' v' w'' : Fin k → Fin 25 → ZMod 3),
      ∀ p q r, mm p q r = (∑ i ∈ kept, U i p * V i q * cw i r) + ∑ j, u' j p * v' j q * w'' j r :=
  ⟨w', a, b, z, fun p q r => by
    rw [GateL.mm_cast, hMM, hk]; simp only [hU, hV]⟩

theorem tri_split (S trif : Finset (Fin 93)) (triN : Finset ℕ) (hN : triN = trif.image Fin.val)
    (h3 : trif.card = 3) (hS : S.card = 4) (hsub : triN ⊆ S.image Fin.val) :
    ∃ x, x ∉ trif ∧ S = insert x trif := by
  have hts : trif ⊆ S := by
    intro t ht
    have : t.1 ∈ S.image Fin.val := hsub (hN ▸ Finset.mem_image_of_mem _ ht)
    obtain ⟨s, hs, he⟩ := Finset.mem_image.mp this
    rwa [← Fin.ext he]
  have hc : (S \ trif).card = 1 := by rw [Finset.card_sdiff_of_subset hts, hS, h3]
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc
  have hxS : x ∈ S \ trif := by rw [hx]; exact Finset.mem_singleton_self x
  refine ⟨x, (Finset.mem_sdiff.mp hxS).2, ?_⟩
  rw [Finset.insert_eq, ← hx, Finset.sdiff_union_of_subset hts]
end C4
