import ClaudeLean.C4.T_stapleton
import ClaudeLean.Span.MM_stapleton
import ClaudeLean.Span.TF_stapleton
import ClaudeLean.Triple_Stapleton_22_37_45
import ClaudeLean.Flat_Stapleton_3_30_43_46
import ClaudeLean.Flat_Stapleton_3_30_43_58
import ClaudeLean.Flat_Stapleton_3_30_46_58
import ClaudeLean.Flat_Stapleton_3_43_46_58
import ClaudeLean.Flat_Stapleton_7_33_63_85
import ClaudeLean.Flat_Stapleton_8_22_31_37
import ClaudeLean.Flat_Stapleton_8_22_31_45
import ClaudeLean.Flat_Stapleton_18_35_42_55
import ClaudeLean.Flat_Stapleton_19_23_33_63
import ClaudeLean.Flat_Stapleton_22_30_45_58
import ClaudeLean.Flat_Stapleton_22_33_37_63
import ClaudeLean.Flat_Stapleton_22_33_45_63
import ClaudeLean.Flat_Stapleton_22_35_37_42
import ClaudeLean.Flat_Stapleton_22_35_42_45
import ClaudeLean.Flat_Stapleton_22_37_43_46
import ClaudeLean.Flat_Stapleton_30_33_58_63
import ClaudeLean.Flat_Stapleton_30_35_42_58
import ClaudeLean.Flat_Stapleton_30_37_45_58
import ClaudeLean.Flat_Stapleton_30_43_46_58
import ClaudeLean.Flat_Stapleton_33_36_63_75
import ClaudeLean.Flat_Stapleton_33_37_45_63
import ClaudeLean.Flat_Stapleton_33_43_46_63
import ClaudeLean.Flat_Stapleton_35_37_42_45
import ClaudeLean.Flat_Stapleton_35_42_53_66
import ClaudeLean.Flat_Stapleton_43_46_52_73
import ClaudeLean.Flat_Stapleton_43_46_68_88
import ClaudeLean.Four_Stapleton_8_31_37_45
import ClaudeLean.Four_Stapleton_20_21_30_58
import ClaudeLean.Four_Stapleton_22_30_37_58
import ClaudeLean.Four_Stapleton_22_43_45_46
import ClaudeLean.Four_Stapleton_33_35_42_63
import ClaudeLean.Four_Stapleton_35_42_43_46
import ClaudeLean.Four_Stapleton_37_43_45_46

/-! **BOUND.md, steps 1 to 4, as one theorem for `stapleton`.** No formula of 5×5 matrix multiplication
over F_3 with 92 products keeps 89 or more of the 93 input pairs of `stapleton` (any output weights,
any new pairs). Equivalently: removing any set S of at most four products and adding |S| - 1 new
ones never gives the matrix multiplication tensor. -/

namespace C4
set_option maxRecDepth 200000

theorem stapleton_bound (S : Finset (Fin 93)) (hS : S.card ≤ 4) {m : ℕ} (w' : Fin 93 → Fin 25 → ZMod 3)
    (a b z : Fin m → Fin 25 → ZMod 3)
    (hMM : ∀ p q r : Fin 25, ((GateL.mmT p.val q.val r.val : ℕ) : ZMod 3) =
      ∑ i ∈ Sᶜ, GateL.uF Span.stapletonU i p * GateL.uF Span.stapletonV i q * w' i r + ∑ j, a j p * b j q * z j r)
    (hk : m + 1 = S.card) : False := by
  have hg := Span.stapleton_gate_mm S w' a b z hMM hk
  rcases (by omega : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4) with h | h | h | h
  · omega
  · have := two_none stapletonD _ stapleton_hw stapleton_sc stapleton_pt S (by omega); omega
  · obtain rfl : m = 2 := by omega
    have hT := three_cover stapletonD _ stapleton_hw stapleton_sc stapleton_pt stapleton_inj stapleton_neg stapleton_rows stapletonbigs stapletontri
      stapleton_trip (by decide) S h (by omega)
    exact ClaudeLean.Triple_Stapleton_22_37_45.no_replacement (adapt Span.stapletonU Span.stapletonV ClaudeLean.Triple_Stapleton_22_37_45.U ClaudeLean.Triple_Stapleton_22_37_45.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Triple_Stapleton_22_37_45.Ud = stapletonUd from rfl)).trans (stapleton_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Triple_Stapleton_22_37_45.Vd = stapletonVd from rfl)).trans (stapleton_Veq i p))
          S _ (kept_eq S ClaudeLean.Triple_Stapleton_22_37_45.S (by rw [hT]; decide)) w' a b z hMM)
  · obtain rfl : m = 3 := by omega
    obtain ⟨R, hR, hsub⟩ := four_cover stapletonD _ stapleton_hw stapleton_sc stapleton_pt stapleton_inj stapleton_neg stapleton_rows stapletonbigs
      stapleton_line stapleton_lt S h (by omega)
    have hmem : S.image Fin.val ∈ R.toFinset.powersetCard 4 := Finset.mem_powersetCard.mpr
      ⟨hsub, by rw [Finset.card_image_of_injective _ Fin.val_injective, h]⟩
    rcases stapleton_bigs R hR _ hmem with hL | htri
    · simp only [stapletonL4, Finset.mem_insert, Finset.mem_singleton] at hL
      rcases hL with hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT
      · exact ClaudeLean.Flat_Stapleton_3_30_43_46.no_replacement (adapt Span.stapletonU Span.stapletonV ClaudeLean.Flat_Stapleton_3_30_43_46.U ClaudeLean.Flat_Stapleton_3_30_43_46.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_3_30_43_46.Ud = stapletonUd from rfl)).trans (stapleton_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_3_30_43_46.Vd = stapletonVd from rfl)).trans (stapleton_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Stapleton_3_30_43_46.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Stapleton_3_30_43_58.no_replacement (adapt Span.stapletonU Span.stapletonV ClaudeLean.Flat_Stapleton_3_30_43_58.U ClaudeLean.Flat_Stapleton_3_30_43_58.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_3_30_43_58.Ud = stapletonUd from rfl)).trans (stapleton_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_3_30_43_58.Vd = stapletonVd from rfl)).trans (stapleton_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Stapleton_3_30_43_58.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Stapleton_3_30_46_58.no_replacement (adapt Span.stapletonU Span.stapletonV ClaudeLean.Flat_Stapleton_3_30_46_58.U ClaudeLean.Flat_Stapleton_3_30_46_58.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_3_30_46_58.Ud = stapletonUd from rfl)).trans (stapleton_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_3_30_46_58.Vd = stapletonVd from rfl)).trans (stapleton_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Stapleton_3_30_46_58.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Stapleton_3_43_46_58.no_replacement (adapt Span.stapletonU Span.stapletonV ClaudeLean.Flat_Stapleton_3_43_46_58.U ClaudeLean.Flat_Stapleton_3_43_46_58.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_3_43_46_58.Ud = stapletonUd from rfl)).trans (stapleton_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_3_43_46_58.Vd = stapletonVd from rfl)).trans (stapleton_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Stapleton_3_43_46_58.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Stapleton_7_33_63_85.no_replacement (adapt Span.stapletonU Span.stapletonV ClaudeLean.Flat_Stapleton_7_33_63_85.U ClaudeLean.Flat_Stapleton_7_33_63_85.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_7_33_63_85.Ud = stapletonUd from rfl)).trans (stapleton_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_7_33_63_85.Vd = stapletonVd from rfl)).trans (stapleton_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Stapleton_7_33_63_85.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Stapleton_8_22_31_37.no_replacement (adapt Span.stapletonU Span.stapletonV ClaudeLean.Flat_Stapleton_8_22_31_37.U ClaudeLean.Flat_Stapleton_8_22_31_37.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_8_22_31_37.Ud = stapletonUd from rfl)).trans (stapleton_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_8_22_31_37.Vd = stapletonVd from rfl)).trans (stapleton_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Stapleton_8_22_31_37.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Stapleton_8_22_31_45.no_replacement (adapt Span.stapletonU Span.stapletonV ClaudeLean.Flat_Stapleton_8_22_31_45.U ClaudeLean.Flat_Stapleton_8_22_31_45.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_8_22_31_45.Ud = stapletonUd from rfl)).trans (stapleton_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_8_22_31_45.Vd = stapletonVd from rfl)).trans (stapleton_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Stapleton_8_22_31_45.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Stapleton_18_35_42_55.no_replacement (adapt Span.stapletonU Span.stapletonV ClaudeLean.Flat_Stapleton_18_35_42_55.U ClaudeLean.Flat_Stapleton_18_35_42_55.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_18_35_42_55.Ud = stapletonUd from rfl)).trans (stapleton_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_18_35_42_55.Vd = stapletonVd from rfl)).trans (stapleton_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Stapleton_18_35_42_55.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Stapleton_19_23_33_63.no_replacement (adapt Span.stapletonU Span.stapletonV ClaudeLean.Flat_Stapleton_19_23_33_63.U ClaudeLean.Flat_Stapleton_19_23_33_63.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_19_23_33_63.Ud = stapletonUd from rfl)).trans (stapleton_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_19_23_33_63.Vd = stapletonVd from rfl)).trans (stapleton_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Stapleton_19_23_33_63.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Stapleton_22_30_45_58.no_replacement (adapt Span.stapletonU Span.stapletonV ClaudeLean.Flat_Stapleton_22_30_45_58.U ClaudeLean.Flat_Stapleton_22_30_45_58.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_22_30_45_58.Ud = stapletonUd from rfl)).trans (stapleton_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_22_30_45_58.Vd = stapletonVd from rfl)).trans (stapleton_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Stapleton_22_30_45_58.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Stapleton_22_33_37_63.no_replacement (adapt Span.stapletonU Span.stapletonV ClaudeLean.Flat_Stapleton_22_33_37_63.U ClaudeLean.Flat_Stapleton_22_33_37_63.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_22_33_37_63.Ud = stapletonUd from rfl)).trans (stapleton_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_22_33_37_63.Vd = stapletonVd from rfl)).trans (stapleton_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Stapleton_22_33_37_63.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Stapleton_22_33_45_63.no_replacement (adapt Span.stapletonU Span.stapletonV ClaudeLean.Flat_Stapleton_22_33_45_63.U ClaudeLean.Flat_Stapleton_22_33_45_63.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_22_33_45_63.Ud = stapletonUd from rfl)).trans (stapleton_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_22_33_45_63.Vd = stapletonVd from rfl)).trans (stapleton_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Stapleton_22_33_45_63.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Stapleton_22_35_37_42.no_replacement (adapt Span.stapletonU Span.stapletonV ClaudeLean.Flat_Stapleton_22_35_37_42.U ClaudeLean.Flat_Stapleton_22_35_37_42.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_22_35_37_42.Ud = stapletonUd from rfl)).trans (stapleton_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_22_35_37_42.Vd = stapletonVd from rfl)).trans (stapleton_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Stapleton_22_35_37_42.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Stapleton_22_35_42_45.no_replacement (adapt Span.stapletonU Span.stapletonV ClaudeLean.Flat_Stapleton_22_35_42_45.U ClaudeLean.Flat_Stapleton_22_35_42_45.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_22_35_42_45.Ud = stapletonUd from rfl)).trans (stapleton_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_22_35_42_45.Vd = stapletonVd from rfl)).trans (stapleton_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Stapleton_22_35_42_45.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Stapleton_22_37_43_46.no_replacement (adapt Span.stapletonU Span.stapletonV ClaudeLean.Flat_Stapleton_22_37_43_46.U ClaudeLean.Flat_Stapleton_22_37_43_46.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_22_37_43_46.Ud = stapletonUd from rfl)).trans (stapleton_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_22_37_43_46.Vd = stapletonVd from rfl)).trans (stapleton_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Stapleton_22_37_43_46.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Stapleton_30_33_58_63.no_replacement (adapt Span.stapletonU Span.stapletonV ClaudeLean.Flat_Stapleton_30_33_58_63.U ClaudeLean.Flat_Stapleton_30_33_58_63.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_30_33_58_63.Ud = stapletonUd from rfl)).trans (stapleton_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_30_33_58_63.Vd = stapletonVd from rfl)).trans (stapleton_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Stapleton_30_33_58_63.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Stapleton_30_35_42_58.no_replacement (adapt Span.stapletonU Span.stapletonV ClaudeLean.Flat_Stapleton_30_35_42_58.U ClaudeLean.Flat_Stapleton_30_35_42_58.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_30_35_42_58.Ud = stapletonUd from rfl)).trans (stapleton_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_30_35_42_58.Vd = stapletonVd from rfl)).trans (stapleton_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Stapleton_30_35_42_58.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Stapleton_30_37_45_58.no_replacement (adapt Span.stapletonU Span.stapletonV ClaudeLean.Flat_Stapleton_30_37_45_58.U ClaudeLean.Flat_Stapleton_30_37_45_58.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_30_37_45_58.Ud = stapletonUd from rfl)).trans (stapleton_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_30_37_45_58.Vd = stapletonVd from rfl)).trans (stapleton_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Stapleton_30_37_45_58.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Stapleton_30_43_46_58.no_replacement (adapt Span.stapletonU Span.stapletonV ClaudeLean.Flat_Stapleton_30_43_46_58.U ClaudeLean.Flat_Stapleton_30_43_46_58.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_30_43_46_58.Ud = stapletonUd from rfl)).trans (stapleton_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_30_43_46_58.Vd = stapletonVd from rfl)).trans (stapleton_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Stapleton_30_43_46_58.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Stapleton_33_36_63_75.no_replacement (adapt Span.stapletonU Span.stapletonV ClaudeLean.Flat_Stapleton_33_36_63_75.U ClaudeLean.Flat_Stapleton_33_36_63_75.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_33_36_63_75.Ud = stapletonUd from rfl)).trans (stapleton_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_33_36_63_75.Vd = stapletonVd from rfl)).trans (stapleton_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Stapleton_33_36_63_75.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Stapleton_33_37_45_63.no_replacement (adapt Span.stapletonU Span.stapletonV ClaudeLean.Flat_Stapleton_33_37_45_63.U ClaudeLean.Flat_Stapleton_33_37_45_63.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_33_37_45_63.Ud = stapletonUd from rfl)).trans (stapleton_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_33_37_45_63.Vd = stapletonVd from rfl)).trans (stapleton_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Stapleton_33_37_45_63.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Stapleton_33_43_46_63.no_replacement (adapt Span.stapletonU Span.stapletonV ClaudeLean.Flat_Stapleton_33_43_46_63.U ClaudeLean.Flat_Stapleton_33_43_46_63.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_33_43_46_63.Ud = stapletonUd from rfl)).trans (stapleton_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_33_43_46_63.Vd = stapletonVd from rfl)).trans (stapleton_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Stapleton_33_43_46_63.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Stapleton_35_37_42_45.no_replacement (adapt Span.stapletonU Span.stapletonV ClaudeLean.Flat_Stapleton_35_37_42_45.U ClaudeLean.Flat_Stapleton_35_37_42_45.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_35_37_42_45.Ud = stapletonUd from rfl)).trans (stapleton_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_35_37_42_45.Vd = stapletonVd from rfl)).trans (stapleton_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Stapleton_35_37_42_45.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Stapleton_35_42_53_66.no_replacement (adapt Span.stapletonU Span.stapletonV ClaudeLean.Flat_Stapleton_35_42_53_66.U ClaudeLean.Flat_Stapleton_35_42_53_66.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_35_42_53_66.Ud = stapletonUd from rfl)).trans (stapleton_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_35_42_53_66.Vd = stapletonVd from rfl)).trans (stapleton_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Stapleton_35_42_53_66.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Stapleton_43_46_52_73.no_replacement (adapt Span.stapletonU Span.stapletonV ClaudeLean.Flat_Stapleton_43_46_52_73.U ClaudeLean.Flat_Stapleton_43_46_52_73.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_43_46_52_73.Ud = stapletonUd from rfl)).trans (stapleton_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_43_46_52_73.Vd = stapletonVd from rfl)).trans (stapleton_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Stapleton_43_46_52_73.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Stapleton_43_46_68_88.no_replacement (adapt Span.stapletonU Span.stapletonV ClaudeLean.Flat_Stapleton_43_46_68_88.U ClaudeLean.Flat_Stapleton_43_46_68_88.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_43_46_68_88.Ud = stapletonUd from rfl)).trans (stapleton_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Stapleton_43_46_68_88.Vd = stapletonVd from rfl)).trans (stapleton_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Stapleton_43_46_68_88.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Four_Stapleton_8_31_37_45.no_replacement (adapt Span.stapletonU Span.stapletonV ClaudeLean.Four_Stapleton_8_31_37_45.U ClaudeLean.Four_Stapleton_8_31_37_45.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Stapleton_8_31_37_45.Ud = stapletonUd from rfl)).trans (stapleton_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Stapleton_8_31_37_45.Vd = stapletonVd from rfl)).trans (stapleton_Veq i p))
          S _ (kept_eq S ClaudeLean.Four_Stapleton_8_31_37_45.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Four_Stapleton_20_21_30_58.no_replacement (adapt Span.stapletonU Span.stapletonV ClaudeLean.Four_Stapleton_20_21_30_58.U ClaudeLean.Four_Stapleton_20_21_30_58.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Stapleton_20_21_30_58.Ud = stapletonUd from rfl)).trans (stapleton_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Stapleton_20_21_30_58.Vd = stapletonVd from rfl)).trans (stapleton_Veq i p))
          S _ (kept_eq S ClaudeLean.Four_Stapleton_20_21_30_58.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Four_Stapleton_22_30_37_58.no_replacement (adapt Span.stapletonU Span.stapletonV ClaudeLean.Four_Stapleton_22_30_37_58.U ClaudeLean.Four_Stapleton_22_30_37_58.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Stapleton_22_30_37_58.Ud = stapletonUd from rfl)).trans (stapleton_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Stapleton_22_30_37_58.Vd = stapletonVd from rfl)).trans (stapleton_Veq i p))
          S _ (kept_eq S ClaudeLean.Four_Stapleton_22_30_37_58.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Four_Stapleton_22_43_45_46.no_replacement (adapt Span.stapletonU Span.stapletonV ClaudeLean.Four_Stapleton_22_43_45_46.U ClaudeLean.Four_Stapleton_22_43_45_46.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Stapleton_22_43_45_46.Ud = stapletonUd from rfl)).trans (stapleton_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Stapleton_22_43_45_46.Vd = stapletonVd from rfl)).trans (stapleton_Veq i p))
          S _ (kept_eq S ClaudeLean.Four_Stapleton_22_43_45_46.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Four_Stapleton_33_35_42_63.no_replacement (adapt Span.stapletonU Span.stapletonV ClaudeLean.Four_Stapleton_33_35_42_63.U ClaudeLean.Four_Stapleton_33_35_42_63.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Stapleton_33_35_42_63.Ud = stapletonUd from rfl)).trans (stapleton_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Stapleton_33_35_42_63.Vd = stapletonVd from rfl)).trans (stapleton_Veq i p))
          S _ (kept_eq S ClaudeLean.Four_Stapleton_33_35_42_63.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Four_Stapleton_35_42_43_46.no_replacement (adapt Span.stapletonU Span.stapletonV ClaudeLean.Four_Stapleton_35_42_43_46.U ClaudeLean.Four_Stapleton_35_42_43_46.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Stapleton_35_42_43_46.Ud = stapletonUd from rfl)).trans (stapleton_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Stapleton_35_42_43_46.Vd = stapletonVd from rfl)).trans (stapleton_Veq i p))
          S _ (kept_eq S ClaudeLean.Four_Stapleton_35_42_43_46.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Four_Stapleton_37_43_45_46.no_replacement (adapt Span.stapletonU Span.stapletonV ClaudeLean.Four_Stapleton_37_43_45_46.U ClaudeLean.Four_Stapleton_37_43_45_46.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Stapleton_37_43_45_46.Ud = stapletonUd from rfl)).trans (stapleton_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Stapleton_37_43_45_46.Vd = stapletonVd from rfl)).trans (stapleton_Veq i p))
          S _ (kept_eq S ClaudeLean.Four_Stapleton_37_43_45_46.S (by rw [hT]; decide)) w' a b z hMM)
    · obtain ⟨x, hx, rfl⟩ := tri_split S Span.stapletontri stapletontri (by decide) (by decide) h htri
      exact Span.stapleton_triple_four x hx w' a b z hMM
end C4
