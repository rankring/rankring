import ClaudeLean.C4.Enc

/-! List-level checks for the four-set completeness, and their soundness. -/

namespace C4
set_option linter.unusedSectionVars false

/-- walk the code list: every code in `cs` sits at an index listed in `ls` -/
def chk (cs ls : List ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | c :: rest, d => (!(cs.contains c) || ls.contains d) && chk cs ls rest (d + 1)

theorem chk_spec (cs ls : List ℕ) : ∀ (l : List ℕ) (k : ℕ), chk cs ls l k = true →
    ∀ i (h : i < l.length), l[i] ∈ cs → k + i ∈ ls
  | [], _, _, i, h, _ => absurd h (by simp)
  | c :: rest, k, hc, i, h, hm => by
    simp only [chk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      List.elem_eq_mem, decide_eq_true_eq] at hc
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hm
      rcases hc.1 with h1 | h1
      · simp at h1; exact absurd hm h1
      · simpa using h1
    | succ i =>
      have := chk_spec cs ls rest (k + 1) hc.2 i (by simpa using h) (by simpa using hm)
      rwa [show k + (i + 1) = k + 1 + i by omega]

variable {n : ℕ} [NeZero n]

structure Data (n : ℕ) where
  pd : List (List ℕ)
  cdl : List ℕ
  ndl : List ℕ
  ptd : List ℕ
  scd : List ℕ
  lsd : List (List (List ℕ))
  rp : List (List ℕ)

variable (D : Data n)

def Data.P (a : Fin n) : V25 := vecOf (D.pd.getD a.1 [])
def Data.pt (i : Fin 93) : Fin n := Fin.ofNat n (D.ptd.getD i.1 0)
def Data.sc (i : Fin 93) : ZMod 3 := ((D.scd.getD i.1 0 : ℕ) : ZMod 3)
def Data.lsN (a b : Fin n) : List ℕ := (D.lsd.getD a.1 []).getD b.1 []
def Data.LS (a b : Fin n) : List (Fin n) := (D.lsN a b).map (Fin.ofNat n)
def Data.rows (p : ℕ) : List ℕ := D.rp.getD p []
def Data.Rp (a b : Fin n) : List ℕ := (D.lsN a b).flatMap D.rows

def Data.codes (a b : Fin n) : List ℕ :=
  let la := D.pd.getD a.1 []; let lb := D.pd.getD b.1 []
  [Nat.ofDigits 3 (comb 1 1 la lb), Nat.ofDigits 3 (comb 1 2 la lb),
   Nat.ofDigits 3 (comb 2 1 la lb), Nat.ofDigits 3 (comb 2 2 la lb)]

/-- the per-pair check -/
def Data.lineChk (bigs : List (List ℕ)) (a b : Fin n) : Bool :=
  chk (D.codes a b) (D.lsN a b) D.cdl 0 && (D.lsN a b).contains a.1 && (D.lsN a b).contains b.1 &&
  (decide ((D.Rp a b).length < 4) || bigs.contains (D.Rp a b))

/-- the per-point checks -/
def Data.ptChk (a : Fin n) : Bool :=
  digOK (D.pd.getD a.1 []) && D.cdl.length == n &&
  D.cdl.getD a.1 0 == Nat.ofDigits 3 (D.pd.getD a.1 []) &&
  D.ndl.getD a.1 0 == Nat.ofDigits 3 (comb 2 0 (D.pd.getD a.1 []) (D.pd.getD a.1 [])) &&
  D.cdl.getD a.1 0 != 0

theorem enc_zero : enc 0 = 0 := by unfold enc; decide

section
variable (hpt : ∀ a, D.ptChk a = true)
  (hinjc : ∀ a b : Fin n, D.cdl.getD a.1 0 = D.cdl.getD b.1 0 → a = b)
  (hnegc : ∀ a b : Fin n, D.cdl.getD a.1 0 ≠ D.ndl.getD b.1 0)

include hpt in
theorem dig (a : Fin n) : digOK (D.pd.getD a.1 []) = true := by
  have := hpt a; simp only [Data.ptChk, Bool.and_eq_true] at this; exact this.1.1.1.1

include hpt in
theorem enc_P (a : Fin n) : enc (D.P a) = D.cdl.getD a.1 0 := by
  have := hpt a; simp only [Data.ptChk, Bool.and_eq_true, beq_iff_eq] at this
  rw [Data.P, enc_vecOf _ (dig D hpt a), this.1.1.2]

include hpt in
theorem P_nz (a : Fin n) : D.P a ≠ 0 := by
  intro h
  have h1 := enc_P D hpt a
  rw [h, enc_zero] at h1
  have := hpt a; simp only [Data.ptChk, Bool.and_eq_true, bne_iff_ne] at this
  exact this.2 h1.symm

include hpt hinjc in
theorem P_inj (a b : Fin n) (h : D.P a = D.P b) : a = b := by
  apply hinjc; rw [← enc_P D hpt, ← enc_P D hpt, h]

include hpt hnegc in
theorem P_neg (a b : Fin n) : D.P a ≠ (2 : ZMod 3) • D.P b := by
  intro h
  have h1 := enc_P D hpt a
  have h2 : (2 : ZMod 3) • D.P b = ((2 : ℕ) : ZMod 3) • D.P b + ((0 : ℕ) : ZMod 3) • D.P b := by
    simp
  rw [h, h2, Data.P, enc_comb 2 0 _ _ (dig D hpt b) (dig D hpt b)] at h1
  have := hpt b; simp only [Data.ptChk, Bool.and_eq_true, beq_iff_eq] at this
  rw [← this.1.2] at h1
  exact hnegc a b h1.symm

lemma z3nat (α : ZMod 3) (h : α ≠ 0) : α = ((α.val : ℕ) : ZMod 3) ∧ (α.val = 1 ∨ α.val = 2) := by
  revert α; decide

variable (bigs : List (List ℕ)) (hline : ∀ a b, D.lineChk bigs a b = true)

include hpt hline in
theorem line_ok (a b d : Fin n) (α β : ZMod 3) (hα : α ≠ 0) (hβ : β ≠ 0)
    (h : D.P d = α • D.P a + β • D.P b) : d ∈ D.LS a b := by
  have hl := hline a b
  simp only [Data.lineChk, Bool.and_eq_true] at hl
  have hc := chk_spec _ _ D.cdl 0 hl.1.1.1
  obtain ⟨ha1, ha2⟩ := z3nat α hα
  obtain ⟨hb1, hb2⟩ := z3nat β hβ
  have he := congrArg enc h
  rw [enc_P D hpt, ha1, hb1, Data.P, Data.P, enc_comb _ _ _ _ (dig D hpt a) (dig D hpt b)] at he
  have hlen : D.cdl.length = n := by
    have := hpt a; simp only [Data.ptChk, Bool.and_eq_true, beq_iff_eq] at this; exact this.1.1.1.2
  have hd : d.1 < D.cdl.length := by rw [hlen]; exact d.2
  have hmem : D.cdl[d.1] ∈ D.codes a b := by
    rw [← getD_eq hd, he]
    simp only [Data.codes]
    rcases ha2 with h1 | h1 <;> rcases hb2 with h2 | h2 <;> simp [h1, h2]
  have := hc d.1 hd hmem
  rw [zero_add] at this
  simp only [Data.LS, List.mem_map]
  exact ⟨d.1, this, by simp⟩

include hline in
theorem ab_ok (a b : Fin n) : a ∈ D.LS a b ∧ b ∈ D.LS a b := by
  have hl := hline a b
  simp only [Data.lineChk, Bool.and_eq_true, List.elem_eq_mem, decide_eq_true_eq] at hl
  simp only [Data.LS, List.mem_map]
  exact ⟨⟨a.1, hl.1.1.2, by simp⟩, ⟨b.1, hl.1.2, by simp⟩⟩
end
end C4
