import ClaudeLean.C4.T_polished
import ClaudeLean.Span.MM_polished
import ClaudeLean.Span.TF_polished
import ClaudeLean.Triple_Polished_38_56_66
import ClaudeLean.Flat_Polished_2_10_58_71
import ClaudeLean.Flat_Polished_10_12_39_71
import ClaudeLean.Flat_Polished_10_12_39_91
import ClaudeLean.Flat_Polished_10_12_71_91
import ClaudeLean.Flat_Polished_10_18_71_82
import ClaudeLean.Flat_Polished_10_32_71_84
import ClaudeLean.Flat_Polished_10_38_66_71
import ClaudeLean.Flat_Polished_10_39_71_91
import ClaudeLean.Flat_Polished_10_62_71_86
import ClaudeLean.Flat_Polished_11_34_38_56
import ClaudeLean.Flat_Polished_11_34_38_66
import ClaudeLean.Flat_Polished_11_34_56_66
import ClaudeLean.Flat_Polished_12_20_39_40
import ClaudeLean.Flat_Polished_12_32_39_84
import ClaudeLean.Flat_Polished_12_33_39_50
import ClaudeLean.Flat_Polished_12_38_39_56
import ClaudeLean.Flat_Polished_12_38_39_66
import ClaudeLean.Flat_Polished_12_39_46_54
import ClaudeLean.Flat_Polished_12_39_71_91
import ClaudeLean.Flat_Polished_30_32_33_50
import ClaudeLean.Flat_Polished_30_32_33_84
import ClaudeLean.Flat_Polished_30_32_50_84
import ClaudeLean.Flat_Polished_33_38_50_66
import ClaudeLean.Flat_Polished_33_50_56_66
import ClaudeLean.Flat_Polished_38_56_62_86
import ClaudeLean.Flat_Polished_38_62_66_86
import ClaudeLean.Flat_Polished_43_57_62_86
import ClaudeLean.Four_Polished_0_32_59_84
import ClaudeLean.Four_Polished_4_32_42_84
import ClaudeLean.Four_Polished_10_33_50_71
import ClaudeLean.Four_Polished_10_38_56_71
import ClaudeLean.Four_Polished_10_56_66_71
import ClaudeLean.Four_Polished_12_39_56_66
import ClaudeLean.Four_Polished_12_39_62_86
import ClaudeLean.Four_Polished_30_33_50_84
import ClaudeLean.Four_Polished_31_33_44_50
import ClaudeLean.Four_Polished_32_33_50_84
import ClaudeLean.Four_Polished_32_38_56_84
import ClaudeLean.Four_Polished_32_38_66_84
import ClaudeLean.Four_Polished_32_56_66_84
import ClaudeLean.Four_Polished_32_62_84_86
import ClaudeLean.Four_Polished_33_38_50_56
import ClaudeLean.Four_Polished_33_50_62_86
import ClaudeLean.Four_Polished_45_62_81_86
import ClaudeLean.Four_Polished_56_62_66_86

/-! **BOUND.md, steps 1 to 4, as one theorem for `polished`.** No formula of 5×5 matrix multiplication
over F_3 with 92 products keeps 89 or more of the 93 input pairs of `polished` (any output weights,
any new pairs). Equivalently: removing any set S of at most four products and adding |S| - 1 new
ones never gives the matrix multiplication tensor. -/

namespace C4
set_option maxRecDepth 200000

theorem polished_bound (S : Finset (Fin 93)) (hS : S.card ≤ 4) {m : ℕ} (w' : Fin 93 → Fin 25 → ZMod 3)
    (a b z : Fin m → Fin 25 → ZMod 3)
    (hMM : ∀ p q r : Fin 25, ((GateL.mmT p.val q.val r.val : ℕ) : ZMod 3) =
      ∑ i ∈ Sᶜ, GateL.uF Span.polishedU i p * GateL.uF Span.polishedV i q * w' i r + ∑ j, a j p * b j q * z j r)
    (hk : m + 1 = S.card) : False := by
  have hg := Span.polished_gate_mm S w' a b z hMM hk
  rcases (by omega : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4) with h | h | h | h
  · omega
  · have := two_none polishedD _ polished_hw polished_sc polished_pt S (by omega); omega
  · obtain rfl : m = 2 := by omega
    have hT := three_cover polishedD _ polished_hw polished_sc polished_pt polished_inj polished_neg polished_rows polishedbigs polishedtri
      polished_trip (by decide) S h (by omega)
    exact ClaudeLean.Triple_Polished_38_56_66.no_replacement (adapt Span.polishedU Span.polishedV ClaudeLean.Triple_Polished_38_56_66.U ClaudeLean.Triple_Polished_38_56_66.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Triple_Polished_38_56_66.Ud = polishedUd from rfl)).trans (polished_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Triple_Polished_38_56_66.Vd = polishedVd from rfl)).trans (polished_Veq i p))
          S _ (kept_eq S ClaudeLean.Triple_Polished_38_56_66.S (by rw [hT]; decide)) w' a b z hMM)
  · obtain rfl : m = 3 := by omega
    obtain ⟨R, hR, hsub⟩ := four_cover polishedD _ polished_hw polished_sc polished_pt polished_inj polished_neg polished_rows polishedbigs
      polished_line polished_lt S h (by omega)
    have hmem : S.image Fin.val ∈ R.toFinset.powersetCard 4 := Finset.mem_powersetCard.mpr
      ⟨hsub, by rw [Finset.card_image_of_injective _ Fin.val_injective, h]⟩
    rcases polished_bigs R hR _ hmem with hL | htri
    · simp only [polishedL4, Finset.mem_insert, Finset.mem_singleton] at hL
      rcases hL with hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT | hT
      · exact ClaudeLean.Flat_Polished_2_10_58_71.no_replacement (adapt Span.polishedU Span.polishedV ClaudeLean.Flat_Polished_2_10_58_71.U ClaudeLean.Flat_Polished_2_10_58_71.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_2_10_58_71.Ud = polishedUd from rfl)).trans (polished_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_2_10_58_71.Vd = polishedVd from rfl)).trans (polished_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Polished_2_10_58_71.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Polished_10_12_39_71.no_replacement (adapt Span.polishedU Span.polishedV ClaudeLean.Flat_Polished_10_12_39_71.U ClaudeLean.Flat_Polished_10_12_39_71.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_10_12_39_71.Ud = polishedUd from rfl)).trans (polished_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_10_12_39_71.Vd = polishedVd from rfl)).trans (polished_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Polished_10_12_39_71.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Polished_10_12_39_91.no_replacement (adapt Span.polishedU Span.polishedV ClaudeLean.Flat_Polished_10_12_39_91.U ClaudeLean.Flat_Polished_10_12_39_91.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_10_12_39_91.Ud = polishedUd from rfl)).trans (polished_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_10_12_39_91.Vd = polishedVd from rfl)).trans (polished_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Polished_10_12_39_91.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Polished_10_12_71_91.no_replacement (adapt Span.polishedU Span.polishedV ClaudeLean.Flat_Polished_10_12_71_91.U ClaudeLean.Flat_Polished_10_12_71_91.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_10_12_71_91.Ud = polishedUd from rfl)).trans (polished_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_10_12_71_91.Vd = polishedVd from rfl)).trans (polished_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Polished_10_12_71_91.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Polished_10_18_71_82.no_replacement (adapt Span.polishedU Span.polishedV ClaudeLean.Flat_Polished_10_18_71_82.U ClaudeLean.Flat_Polished_10_18_71_82.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_10_18_71_82.Ud = polishedUd from rfl)).trans (polished_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_10_18_71_82.Vd = polishedVd from rfl)).trans (polished_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Polished_10_18_71_82.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Polished_10_32_71_84.no_replacement (adapt Span.polishedU Span.polishedV ClaudeLean.Flat_Polished_10_32_71_84.U ClaudeLean.Flat_Polished_10_32_71_84.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_10_32_71_84.Ud = polishedUd from rfl)).trans (polished_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_10_32_71_84.Vd = polishedVd from rfl)).trans (polished_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Polished_10_32_71_84.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Polished_10_38_66_71.no_replacement (adapt Span.polishedU Span.polishedV ClaudeLean.Flat_Polished_10_38_66_71.U ClaudeLean.Flat_Polished_10_38_66_71.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_10_38_66_71.Ud = polishedUd from rfl)).trans (polished_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_10_38_66_71.Vd = polishedVd from rfl)).trans (polished_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Polished_10_38_66_71.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Polished_10_39_71_91.no_replacement (adapt Span.polishedU Span.polishedV ClaudeLean.Flat_Polished_10_39_71_91.U ClaudeLean.Flat_Polished_10_39_71_91.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_10_39_71_91.Ud = polishedUd from rfl)).trans (polished_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_10_39_71_91.Vd = polishedVd from rfl)).trans (polished_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Polished_10_39_71_91.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Polished_10_62_71_86.no_replacement (adapt Span.polishedU Span.polishedV ClaudeLean.Flat_Polished_10_62_71_86.U ClaudeLean.Flat_Polished_10_62_71_86.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_10_62_71_86.Ud = polishedUd from rfl)).trans (polished_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_10_62_71_86.Vd = polishedVd from rfl)).trans (polished_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Polished_10_62_71_86.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Polished_11_34_38_56.no_replacement (adapt Span.polishedU Span.polishedV ClaudeLean.Flat_Polished_11_34_38_56.U ClaudeLean.Flat_Polished_11_34_38_56.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_11_34_38_56.Ud = polishedUd from rfl)).trans (polished_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_11_34_38_56.Vd = polishedVd from rfl)).trans (polished_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Polished_11_34_38_56.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Polished_11_34_38_66.no_replacement (adapt Span.polishedU Span.polishedV ClaudeLean.Flat_Polished_11_34_38_66.U ClaudeLean.Flat_Polished_11_34_38_66.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_11_34_38_66.Ud = polishedUd from rfl)).trans (polished_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_11_34_38_66.Vd = polishedVd from rfl)).trans (polished_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Polished_11_34_38_66.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Polished_11_34_56_66.no_replacement (adapt Span.polishedU Span.polishedV ClaudeLean.Flat_Polished_11_34_56_66.U ClaudeLean.Flat_Polished_11_34_56_66.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_11_34_56_66.Ud = polishedUd from rfl)).trans (polished_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_11_34_56_66.Vd = polishedVd from rfl)).trans (polished_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Polished_11_34_56_66.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Polished_12_20_39_40.no_replacement (adapt Span.polishedU Span.polishedV ClaudeLean.Flat_Polished_12_20_39_40.U ClaudeLean.Flat_Polished_12_20_39_40.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_12_20_39_40.Ud = polishedUd from rfl)).trans (polished_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_12_20_39_40.Vd = polishedVd from rfl)).trans (polished_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Polished_12_20_39_40.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Polished_12_32_39_84.no_replacement (adapt Span.polishedU Span.polishedV ClaudeLean.Flat_Polished_12_32_39_84.U ClaudeLean.Flat_Polished_12_32_39_84.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_12_32_39_84.Ud = polishedUd from rfl)).trans (polished_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_12_32_39_84.Vd = polishedVd from rfl)).trans (polished_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Polished_12_32_39_84.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Polished_12_33_39_50.no_replacement (adapt Span.polishedU Span.polishedV ClaudeLean.Flat_Polished_12_33_39_50.U ClaudeLean.Flat_Polished_12_33_39_50.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_12_33_39_50.Ud = polishedUd from rfl)).trans (polished_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_12_33_39_50.Vd = polishedVd from rfl)).trans (polished_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Polished_12_33_39_50.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Polished_12_38_39_56.no_replacement (adapt Span.polishedU Span.polishedV ClaudeLean.Flat_Polished_12_38_39_56.U ClaudeLean.Flat_Polished_12_38_39_56.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_12_38_39_56.Ud = polishedUd from rfl)).trans (polished_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_12_38_39_56.Vd = polishedVd from rfl)).trans (polished_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Polished_12_38_39_56.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Polished_12_38_39_66.no_replacement (adapt Span.polishedU Span.polishedV ClaudeLean.Flat_Polished_12_38_39_66.U ClaudeLean.Flat_Polished_12_38_39_66.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_12_38_39_66.Ud = polishedUd from rfl)).trans (polished_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_12_38_39_66.Vd = polishedVd from rfl)).trans (polished_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Polished_12_38_39_66.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Polished_12_39_46_54.no_replacement (adapt Span.polishedU Span.polishedV ClaudeLean.Flat_Polished_12_39_46_54.U ClaudeLean.Flat_Polished_12_39_46_54.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_12_39_46_54.Ud = polishedUd from rfl)).trans (polished_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_12_39_46_54.Vd = polishedVd from rfl)).trans (polished_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Polished_12_39_46_54.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Polished_12_39_71_91.no_replacement (adapt Span.polishedU Span.polishedV ClaudeLean.Flat_Polished_12_39_71_91.U ClaudeLean.Flat_Polished_12_39_71_91.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_12_39_71_91.Ud = polishedUd from rfl)).trans (polished_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_12_39_71_91.Vd = polishedVd from rfl)).trans (polished_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Polished_12_39_71_91.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Polished_30_32_33_50.no_replacement (adapt Span.polishedU Span.polishedV ClaudeLean.Flat_Polished_30_32_33_50.U ClaudeLean.Flat_Polished_30_32_33_50.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_30_32_33_50.Ud = polishedUd from rfl)).trans (polished_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_30_32_33_50.Vd = polishedVd from rfl)).trans (polished_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Polished_30_32_33_50.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Polished_30_32_33_84.no_replacement (adapt Span.polishedU Span.polishedV ClaudeLean.Flat_Polished_30_32_33_84.U ClaudeLean.Flat_Polished_30_32_33_84.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_30_32_33_84.Ud = polishedUd from rfl)).trans (polished_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_30_32_33_84.Vd = polishedVd from rfl)).trans (polished_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Polished_30_32_33_84.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Polished_30_32_50_84.no_replacement (adapt Span.polishedU Span.polishedV ClaudeLean.Flat_Polished_30_32_50_84.U ClaudeLean.Flat_Polished_30_32_50_84.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_30_32_50_84.Ud = polishedUd from rfl)).trans (polished_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_30_32_50_84.Vd = polishedVd from rfl)).trans (polished_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Polished_30_32_50_84.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Polished_33_38_50_66.no_replacement (adapt Span.polishedU Span.polishedV ClaudeLean.Flat_Polished_33_38_50_66.U ClaudeLean.Flat_Polished_33_38_50_66.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_33_38_50_66.Ud = polishedUd from rfl)).trans (polished_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_33_38_50_66.Vd = polishedVd from rfl)).trans (polished_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Polished_33_38_50_66.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Polished_33_50_56_66.no_replacement (adapt Span.polishedU Span.polishedV ClaudeLean.Flat_Polished_33_50_56_66.U ClaudeLean.Flat_Polished_33_50_56_66.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_33_50_56_66.Ud = polishedUd from rfl)).trans (polished_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_33_50_56_66.Vd = polishedVd from rfl)).trans (polished_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Polished_33_50_56_66.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Polished_38_56_62_86.no_replacement (adapt Span.polishedU Span.polishedV ClaudeLean.Flat_Polished_38_56_62_86.U ClaudeLean.Flat_Polished_38_56_62_86.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_38_56_62_86.Ud = polishedUd from rfl)).trans (polished_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_38_56_62_86.Vd = polishedVd from rfl)).trans (polished_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Polished_38_56_62_86.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Polished_38_62_66_86.no_replacement (adapt Span.polishedU Span.polishedV ClaudeLean.Flat_Polished_38_62_66_86.U ClaudeLean.Flat_Polished_38_62_66_86.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_38_62_66_86.Ud = polishedUd from rfl)).trans (polished_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_38_62_66_86.Vd = polishedVd from rfl)).trans (polished_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Polished_38_62_66_86.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Polished_43_57_62_86.no_replacement (adapt Span.polishedU Span.polishedV ClaudeLean.Flat_Polished_43_57_62_86.U ClaudeLean.Flat_Polished_43_57_62_86.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_43_57_62_86.Ud = polishedUd from rfl)).trans (polished_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Polished_43_57_62_86.Vd = polishedVd from rfl)).trans (polished_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Polished_43_57_62_86.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Four_Polished_0_32_59_84.no_replacement (adapt Span.polishedU Span.polishedV ClaudeLean.Four_Polished_0_32_59_84.U ClaudeLean.Four_Polished_0_32_59_84.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Polished_0_32_59_84.Ud = polishedUd from rfl)).trans (polished_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Polished_0_32_59_84.Vd = polishedVd from rfl)).trans (polished_Veq i p))
          S _ (kept_eq S ClaudeLean.Four_Polished_0_32_59_84.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Four_Polished_4_32_42_84.no_replacement (adapt Span.polishedU Span.polishedV ClaudeLean.Four_Polished_4_32_42_84.U ClaudeLean.Four_Polished_4_32_42_84.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Polished_4_32_42_84.Ud = polishedUd from rfl)).trans (polished_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Polished_4_32_42_84.Vd = polishedVd from rfl)).trans (polished_Veq i p))
          S _ (kept_eq S ClaudeLean.Four_Polished_4_32_42_84.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Four_Polished_10_33_50_71.no_replacement (adapt Span.polishedU Span.polishedV ClaudeLean.Four_Polished_10_33_50_71.U ClaudeLean.Four_Polished_10_33_50_71.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Polished_10_33_50_71.Ud = polishedUd from rfl)).trans (polished_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Polished_10_33_50_71.Vd = polishedVd from rfl)).trans (polished_Veq i p))
          S _ (kept_eq S ClaudeLean.Four_Polished_10_33_50_71.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Four_Polished_10_38_56_71.no_replacement (adapt Span.polishedU Span.polishedV ClaudeLean.Four_Polished_10_38_56_71.U ClaudeLean.Four_Polished_10_38_56_71.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Polished_10_38_56_71.Ud = polishedUd from rfl)).trans (polished_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Polished_10_38_56_71.Vd = polishedVd from rfl)).trans (polished_Veq i p))
          S _ (kept_eq S ClaudeLean.Four_Polished_10_38_56_71.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Four_Polished_10_56_66_71.no_replacement (adapt Span.polishedU Span.polishedV ClaudeLean.Four_Polished_10_56_66_71.U ClaudeLean.Four_Polished_10_56_66_71.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Polished_10_56_66_71.Ud = polishedUd from rfl)).trans (polished_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Polished_10_56_66_71.Vd = polishedVd from rfl)).trans (polished_Veq i p))
          S _ (kept_eq S ClaudeLean.Four_Polished_10_56_66_71.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Four_Polished_12_39_56_66.no_replacement (adapt Span.polishedU Span.polishedV ClaudeLean.Four_Polished_12_39_56_66.U ClaudeLean.Four_Polished_12_39_56_66.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Polished_12_39_56_66.Ud = polishedUd from rfl)).trans (polished_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Polished_12_39_56_66.Vd = polishedVd from rfl)).trans (polished_Veq i p))
          S _ (kept_eq S ClaudeLean.Four_Polished_12_39_56_66.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Four_Polished_12_39_62_86.no_replacement (adapt Span.polishedU Span.polishedV ClaudeLean.Four_Polished_12_39_62_86.U ClaudeLean.Four_Polished_12_39_62_86.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Polished_12_39_62_86.Ud = polishedUd from rfl)).trans (polished_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Polished_12_39_62_86.Vd = polishedVd from rfl)).trans (polished_Veq i p))
          S _ (kept_eq S ClaudeLean.Four_Polished_12_39_62_86.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Four_Polished_30_33_50_84.no_replacement (adapt Span.polishedU Span.polishedV ClaudeLean.Four_Polished_30_33_50_84.U ClaudeLean.Four_Polished_30_33_50_84.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Polished_30_33_50_84.Ud = polishedUd from rfl)).trans (polished_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Polished_30_33_50_84.Vd = polishedVd from rfl)).trans (polished_Veq i p))
          S _ (kept_eq S ClaudeLean.Four_Polished_30_33_50_84.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Four_Polished_31_33_44_50.no_replacement (adapt Span.polishedU Span.polishedV ClaudeLean.Four_Polished_31_33_44_50.U ClaudeLean.Four_Polished_31_33_44_50.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Polished_31_33_44_50.Ud = polishedUd from rfl)).trans (polished_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Polished_31_33_44_50.Vd = polishedVd from rfl)).trans (polished_Veq i p))
          S _ (kept_eq S ClaudeLean.Four_Polished_31_33_44_50.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Four_Polished_32_33_50_84.no_replacement (adapt Span.polishedU Span.polishedV ClaudeLean.Four_Polished_32_33_50_84.U ClaudeLean.Four_Polished_32_33_50_84.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Polished_32_33_50_84.Ud = polishedUd from rfl)).trans (polished_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Polished_32_33_50_84.Vd = polishedVd from rfl)).trans (polished_Veq i p))
          S _ (kept_eq S ClaudeLean.Four_Polished_32_33_50_84.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Four_Polished_32_38_56_84.no_replacement (adapt Span.polishedU Span.polishedV ClaudeLean.Four_Polished_32_38_56_84.U ClaudeLean.Four_Polished_32_38_56_84.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Polished_32_38_56_84.Ud = polishedUd from rfl)).trans (polished_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Polished_32_38_56_84.Vd = polishedVd from rfl)).trans (polished_Veq i p))
          S _ (kept_eq S ClaudeLean.Four_Polished_32_38_56_84.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Four_Polished_32_38_66_84.no_replacement (adapt Span.polishedU Span.polishedV ClaudeLean.Four_Polished_32_38_66_84.U ClaudeLean.Four_Polished_32_38_66_84.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Polished_32_38_66_84.Ud = polishedUd from rfl)).trans (polished_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Polished_32_38_66_84.Vd = polishedVd from rfl)).trans (polished_Veq i p))
          S _ (kept_eq S ClaudeLean.Four_Polished_32_38_66_84.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Four_Polished_32_56_66_84.no_replacement (adapt Span.polishedU Span.polishedV ClaudeLean.Four_Polished_32_56_66_84.U ClaudeLean.Four_Polished_32_56_66_84.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Polished_32_56_66_84.Ud = polishedUd from rfl)).trans (polished_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Polished_32_56_66_84.Vd = polishedVd from rfl)).trans (polished_Veq i p))
          S _ (kept_eq S ClaudeLean.Four_Polished_32_56_66_84.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Four_Polished_32_62_84_86.no_replacement (adapt Span.polishedU Span.polishedV ClaudeLean.Four_Polished_32_62_84_86.U ClaudeLean.Four_Polished_32_62_84_86.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Polished_32_62_84_86.Ud = polishedUd from rfl)).trans (polished_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Polished_32_62_84_86.Vd = polishedVd from rfl)).trans (polished_Veq i p))
          S _ (kept_eq S ClaudeLean.Four_Polished_32_62_84_86.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Four_Polished_33_38_50_56.no_replacement (adapt Span.polishedU Span.polishedV ClaudeLean.Four_Polished_33_38_50_56.U ClaudeLean.Four_Polished_33_38_50_56.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Polished_33_38_50_56.Ud = polishedUd from rfl)).trans (polished_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Polished_33_38_50_56.Vd = polishedVd from rfl)).trans (polished_Veq i p))
          S _ (kept_eq S ClaudeLean.Four_Polished_33_38_50_56.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Four_Polished_33_50_62_86.no_replacement (adapt Span.polishedU Span.polishedV ClaudeLean.Four_Polished_33_50_62_86.U ClaudeLean.Four_Polished_33_50_62_86.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Polished_33_50_62_86.Ud = polishedUd from rfl)).trans (polished_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Polished_33_50_62_86.Vd = polishedVd from rfl)).trans (polished_Veq i p))
          S _ (kept_eq S ClaudeLean.Four_Polished_33_50_62_86.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Four_Polished_45_62_81_86.no_replacement (adapt Span.polishedU Span.polishedV ClaudeLean.Four_Polished_45_62_81_86.U ClaudeLean.Four_Polished_45_62_81_86.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Polished_45_62_81_86.Ud = polishedUd from rfl)).trans (polished_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Polished_45_62_81_86.Vd = polishedVd from rfl)).trans (polished_Veq i p))
          S _ (kept_eq S ClaudeLean.Four_Polished_45_62_81_86.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Four_Polished_56_62_66_86.no_replacement (adapt Span.polishedU Span.polishedV ClaudeLean.Four_Polished_56_62_66_86.U ClaudeLean.Four_Polished_56_62_66_86.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Polished_56_62_66_86.Ud = polishedUd from rfl)).trans (polished_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Polished_56_62_66_86.Vd = polishedVd from rfl)).trans (polished_Veq i p))
          S _ (kept_eq S ClaudeLean.Four_Polished_56_62_66_86.S (by rw [hT]; decide)) w' a b z hMM)
    · obtain ⟨x, hx, rfl⟩ := tri_split S Span.polishedtri polishedtri (by decide) (by decide) h htri
      exact Span.polished_triple_four x hx w' a b z hMM
end C4
