import ClaudeLean.C4.Lists

/-! Completeness: a set of at most four output rows whose rank is at most |S| - 2 lies in the
finite lists that BOUND.md step 4 and step 3 treat. -/

namespace C4
set_option linter.unusedSectionVars false

variable {n : ℕ} [NeZero n] (D : Data n) (w : Fin 93 → V25)
  (hw : ∀ i j, w i j = D.sc i * D.P (D.pt i) j) (hsc : ∀ i, D.sc i ≠ 0)
  (hpt : ∀ a, D.ptChk a = true)
  (hinjc : ∀ a b : Fin n, D.cdl.getD a.1 0 = D.cdl.getD b.1 0 → a = b)
  (hnegc : ∀ a b : Fin n, D.cdl.getD a.1 0 ≠ D.ndl.getD b.1 0)
  (hrows : ∀ i : Fin 93, i.1 ∈ D.rows (D.pt i).1)

include hw in
theorem hw' : ∀ i, w i = D.sc i • D.P (D.pt i) := fun i => funext fun j => by
  rw [hw]; rfl

theorem card_image_le (S : Finset (Fin 93)) (L : List ℕ) (h : S.image Fin.val ⊆ L.toFinset) :
    S.card ≤ L.length := by
  have := Finset.card_le_card h
  rw [Finset.card_image_of_injective _ Fin.val_injective] at this
  exact this.trans (List.toFinset_card_le L)

include hw hsc hpt in
theorem two_none (S : Finset (Fin 93)) (hS : 0 < S.card) : 1 ≤ (Gate.WS w S).rank := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hS
  exact rank_pos D.P D.pt D.sc w (hw' D w hw) hsc (P_nz D hpt) S x hx

include hw hsc hpt hinjc hnegc hrows in
theorem three_cover (bigs : List (List ℕ)) (tri : Finset ℕ)
    (htrip : ∀ p : Fin n, (D.rows p.1).length < 3 ∨ (D.rows p.1).toFinset = tri) (htri3 : tri.card ≤ 3)
    (S : Finset (Fin 93)) (hS : S.card = 3) (hr : (Gate.WS w S).rank ≤ 1) :
    S.image Fin.val = tri := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have h := on_point D.P D.pt D.sc w (hw' D w hw) hsc (P_nz D hpt) (P_inj D hpt hinjc)
    (P_neg D hpt hnegc) S hr x hx
  have hsub : S.image Fin.val ⊆ (D.rows (D.pt x).1).toFinset := by
    intro k hk
    obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hk
    rw [List.mem_toFinset, ← h k' hk']; exact hrows k'
  rcases htrip (D.pt x) with hl | he
  · have := card_image_le S _ hsub; omega
  · rw [he] at hsub
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_image_of_injective _ Fin.val_injective, hS]; exact htri3

include hw hsc hpt hinjc hnegc hrows in
theorem four_cover (bigs : List (List ℕ)) (hline : ∀ a b, D.lineChk bigs a b = true)
    (hlt : ∀ a b : Fin n, ∀ p ∈ D.lsN a b, p < n)
    (S : Finset (Fin 93)) (hS : S.card = 4) (hr : (Gate.WS w S).rank ≤ 2) :
    ∃ R ∈ bigs, S.image Fin.val ⊆ R.toFinset := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨b, hb⟩ := on_line D.P D.pt D.sc w (hw' D w hw) hsc (P_nz D hpt) (P_inj D hpt hinjc)
    (P_neg D hpt hnegc) D.LS (ab_ok D bigs hline) (line_ok D hpt bigs hline) S hr x hx
  have hsub : S.image Fin.val ⊆ (D.Rp (D.pt x) b).toFinset := by
    intro k hk
    obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hk
    have h1 := hb k' hk'
    simp only [Data.LS, List.mem_map] at h1
    obtain ⟨p, hp, hpe⟩ := h1
    have hpn := hlt _ _ p hp
    have : p = (D.pt k').1 := by rw [← hpe, Fin.val_ofNat, Nat.mod_eq_of_lt hpn]
    rw [List.mem_toFinset, Data.Rp, List.mem_flatMap]
    exact ⟨p, hp, this ▸ hrows k'⟩
  have hl := hline (D.pt x) b
  simp only [Data.lineChk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.elem_eq_mem] at hl
  rcases hl.2 with h4 | hm
  · have := card_image_le S _ hsub; omega
  · exact ⟨_, hm, hsub⟩
end C4
