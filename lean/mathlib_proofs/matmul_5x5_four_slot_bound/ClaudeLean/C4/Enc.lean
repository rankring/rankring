import ClaudeLean.C4.Basic
import Mathlib.Data.Nat.Digits.Defs

/-! Base-3 codes of vectors in F_3^25 and list arithmetic, so the kernel can compare points fast. -/

namespace C4

theorem getD_eq {l : List ℕ} {i : ℕ} (h : i < l.length) : l.getD i 0 = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

def enc (v : V25) : ℕ := Nat.ofDigits 3 (List.ofFn fun j => (v j).val)

theorem enc_inj {v w : V25} (h : enc v = enc w) : v = w := by
  unfold enc at h
  have hl := Nat.ofDigits_inj_of_len_eq (b := 3) (by norm_num) (by simp)
    (fun x hx => by obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx; exact ZMod.val_lt _)
    (fun x hx => by obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx; exact ZMod.val_lt _) h
  funext j
  have := congrArg (fun l => l.getD j.1 0) hl
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at this
  simp at this
  exact ZMod.val_injective _ this

def vecOf (l : List ℕ) : V25 := fun j => ((l.getD j.1 0 : ℕ) : ZMod 3)

def digOK (l : List ℕ) : Bool := l.length == 25 && l.all (· < 3)

theorem ofFn_vecOf (l : List ℕ) (hl : digOK l = true) :
    (List.ofFn fun j => (vecOf l j).val) = l := by
  unfold digOK at hl
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hl
  obtain ⟨hlen, hd⟩ := hl
  apply List.ext_getElem (by simp [hlen])
  intro i h1 h2
  simp only [List.getElem_ofFn, vecOf]
  rw [getD_eq h2, ZMod.val_natCast]
  exact Nat.mod_eq_of_lt (hd _ (List.getElem_mem h2))

theorem enc_vecOf (l : List ℕ) (hl : digOK l = true) : enc (vecOf l) = Nat.ofDigits 3 l := by
  unfold enc; rw [ofFn_vecOf l hl]

def comb (α β : ℕ) (la lb : List ℕ) : List ℕ := List.zipWith (fun x y => (α * x + β * y) % 3) la lb

theorem comb_ok (α β : ℕ) (la lb : List ℕ) (ha : digOK la = true) (hb : digOK lb = true) :
    digOK (comb α β la lb) = true := by
  unfold digOK at *
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at *
  refine ⟨by simp [comb, ha.1, hb.1], fun x hx => ?_⟩
  unfold comb at hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  simp only [List.getElem_zipWith]
  exact Nat.mod_lt _ (by norm_num)

theorem vecOf_comb (α β : ℕ) (la lb : List ℕ) (ha : digOK la = true) (hb : digOK lb = true) :
    vecOf (comb α β la lb) = (α : ZMod 3) • vecOf la + (β : ZMod 3) • vecOf lb := by
  unfold digOK at ha hb
  simp only [Bool.and_eq_true, beq_iff_eq] at ha hb
  funext j
  have hja : j.1 < la.length := by rw [ha.1]; exact j.2
  have hjb : j.1 < lb.length := by rw [hb.1]; exact j.2
  have hjc : j.1 < (comb α β la lb).length := by simp [comb, ha.1, hb.1]
  simp only [vecOf, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [getD_eq hja, getD_eq hjb, getD_eq hjc]
  simp only [comb, List.getElem_zipWith]
  rw [ZMod.natCast_mod]; push_cast; ring

/-- the code of `α • P a + β • P b`, computed on digit lists -/
theorem enc_comb (α β : ℕ) (la lb : List ℕ) (ha : digOK la = true) (hb : digOK lb = true) :
    enc ((α : ZMod 3) • vecOf la + (β : ZMod 3) • vecOf lb) = Nat.ofDigits 3 (comb α β la lb) := by
  rw [← vecOf_comb α β la lb ha hb, enc_vecOf _ (comb_ok α β la lb ha hb)]

end C4
