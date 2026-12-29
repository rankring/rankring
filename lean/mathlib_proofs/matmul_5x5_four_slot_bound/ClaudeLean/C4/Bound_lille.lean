import ClaudeLean.C4.T_lille
import ClaudeLean.Span.MM_lille
import ClaudeLean.Span.TF_lille
import ClaudeLean.Triple_Lille_56_62_86
import ClaudeLean.Flat_Lille_30_32_50_71
import ClaudeLean.Flat_Lille_34_38_56_62
import ClaudeLean.Flat_Lille_34_38_56_86
import ClaudeLean.Flat_Lille_34_38_62_86
import ClaudeLean.Flat_Lille_50_62_71_86
import ClaudeLean.Flat_Lille_56_62_66_69
import ClaudeLean.Flat_Lille_56_66_69_86
import ClaudeLean.Flat_Lille_62_66_69_86
import ClaudeLean.Four_Lille_50_56_62_71
import ClaudeLean.Four_Lille_50_56_71_86

/-! **BOUND.md, steps 1 to 4, as one theorem for `lille`.** No formula of 5×5 matrix multiplication
over F_3 with 92 products keeps 89 or more of the 93 input pairs of `lille` (any output weights,
any new pairs). Equivalently: removing any set S of at most four products and adding |S| - 1 new
ones never gives the matrix multiplication tensor. -/

namespace C4
set_option maxRecDepth 200000

theorem lille_bound (S : Finset (Fin 93)) (hS : S.card ≤ 4) {m : ℕ} (w' : Fin 93 → Fin 25 → ZMod 3)
    (a b z : Fin m → Fin 25 → ZMod 3)
    (hMM : ∀ p q r : Fin 25, ((GateL.mmT p.val q.val r.val : ℕ) : ZMod 3) =
      ∑ i ∈ Sᶜ, GateL.uF Span.lilleU i p * GateL.uF Span.lilleV i q * w' i r + ∑ j, a j p * b j q * z j r)
    (hk : m + 1 = S.card) : False := by
  have hg := Span.lille_gate_mm S w' a b z hMM hk
  rcases (by omega : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4) with h | h | h | h
  · omega
  · have := two_none lilleD _ lille_hw lille_sc lille_pt S (by omega); omega
  · obtain rfl : m = 2 := by omega
    have hT := three_cover lilleD _ lille_hw lille_sc lille_pt lille_inj lille_neg lille_rows lillebigs lilletri
      lille_trip (by decide) S h (by omega)
    exact ClaudeLean.Triple_Lille_56_62_86.no_replacement (adapt Span.lilleU Span.lilleV ClaudeLean.Triple_Lille_56_62_86.U ClaudeLean.Triple_Lille_56_62_86.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Triple_Lille_56_62_86.Ud = lilleUd from rfl)).trans (lille_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Triple_Lille_56_62_86.Vd = lilleVd from rfl)).trans (lille_Veq i p))
          S _ (kept_eq S ClaudeLean.Triple_Lille_56_62_86.S (by rw [hT]; decide)) w' a b z hMM)
  · obtain rfl : m = 3 := by omega
    obtain ⟨R, hR, hsub⟩ := four_cover lilleD _ lille_hw lille_sc lille_pt lille_inj lille_neg lille_rows lillebigs
      lille_line lille_lt S h (by omega)
    have hmem : S.image Fin.val ∈ R.toFinset.powersetCard 4 := Finset.mem_powersetCard.mpr
      ⟨hsub, by rw [Finset.card_image_of_injective _ Fin.val_injective, h]⟩
    rcases lille_bigs R hR _ hmem with hL | htri
    · simp only [lilleL4, Finset.mem_insert, Finset.mem_singleton] at hL
      rcases hL with hT | hT | hT | hT | hT | hT | hT | hT | hT | hT
      · exact ClaudeLean.Flat_Lille_30_32_50_71.no_replacement (adapt Span.lilleU Span.lilleV ClaudeLean.Flat_Lille_30_32_50_71.U ClaudeLean.Flat_Lille_30_32_50_71.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Lille_30_32_50_71.Ud = lilleUd from rfl)).trans (lille_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Lille_30_32_50_71.Vd = lilleVd from rfl)).trans (lille_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Lille_30_32_50_71.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Lille_34_38_56_62.no_replacement (adapt Span.lilleU Span.lilleV ClaudeLean.Flat_Lille_34_38_56_62.U ClaudeLean.Flat_Lille_34_38_56_62.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Lille_34_38_56_62.Ud = lilleUd from rfl)).trans (lille_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Lille_34_38_56_62.Vd = lilleVd from rfl)).trans (lille_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Lille_34_38_56_62.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Lille_34_38_56_86.no_replacement (adapt Span.lilleU Span.lilleV ClaudeLean.Flat_Lille_34_38_56_86.U ClaudeLean.Flat_Lille_34_38_56_86.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Lille_34_38_56_86.Ud = lilleUd from rfl)).trans (lille_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Lille_34_38_56_86.Vd = lilleVd from rfl)).trans (lille_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Lille_34_38_56_86.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Lille_34_38_62_86.no_replacement (adapt Span.lilleU Span.lilleV ClaudeLean.Flat_Lille_34_38_62_86.U ClaudeLean.Flat_Lille_34_38_62_86.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Lille_34_38_62_86.Ud = lilleUd from rfl)).trans (lille_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Lille_34_38_62_86.Vd = lilleVd from rfl)).trans (lille_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Lille_34_38_62_86.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Lille_50_62_71_86.no_replacement (adapt Span.lilleU Span.lilleV ClaudeLean.Flat_Lille_50_62_71_86.U ClaudeLean.Flat_Lille_50_62_71_86.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Lille_50_62_71_86.Ud = lilleUd from rfl)).trans (lille_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Lille_50_62_71_86.Vd = lilleVd from rfl)).trans (lille_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Lille_50_62_71_86.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Lille_56_62_66_69.no_replacement (adapt Span.lilleU Span.lilleV ClaudeLean.Flat_Lille_56_62_66_69.U ClaudeLean.Flat_Lille_56_62_66_69.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Lille_56_62_66_69.Ud = lilleUd from rfl)).trans (lille_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Lille_56_62_66_69.Vd = lilleVd from rfl)).trans (lille_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Lille_56_62_66_69.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Lille_56_66_69_86.no_replacement (adapt Span.lilleU Span.lilleV ClaudeLean.Flat_Lille_56_66_69_86.U ClaudeLean.Flat_Lille_56_66_69_86.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Lille_56_66_69_86.Ud = lilleUd from rfl)).trans (lille_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Lille_56_66_69_86.Vd = lilleVd from rfl)).trans (lille_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Lille_56_66_69_86.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Flat_Lille_62_66_69_86.no_replacement (adapt Span.lilleU Span.lilleV ClaudeLean.Flat_Lille_62_66_69_86.U ClaudeLean.Flat_Lille_62_66_69_86.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Lille_62_66_69_86.Ud = lilleUd from rfl)).trans (lille_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Flat_Lille_62_66_69_86.Vd = lilleVd from rfl)).trans (lille_Veq i p))
          S _ (kept_eq S ClaudeLean.Flat_Lille_62_66_69_86.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Four_Lille_50_56_62_71.no_replacement (adapt Span.lilleU Span.lilleV ClaudeLean.Four_Lille_50_56_62_71.U ClaudeLean.Four_Lille_50_56_62_71.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Lille_50_56_62_71.Ud = lilleUd from rfl)).trans (lille_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Lille_50_56_62_71.Vd = lilleVd from rfl)).trans (lille_Veq i p))
          S _ (kept_eq S ClaudeLean.Four_Lille_50_56_62_71.S (by rw [hT]; decide)) w' a b z hMM)
      · exact ClaudeLean.Four_Lille_50_56_71_86.no_replacement (adapt Span.lilleU Span.lilleV ClaudeLean.Four_Lille_50_56_71_86.U ClaudeLean.Four_Lille_50_56_71_86.V
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Lille_50_56_71_86.Ud = lilleUd from rfl)).trans (lille_Ueq i p))
          (fun i p => (congrArg (fun M => ClaudeLean.get2 M i.1 p.1) (show ClaudeLean.Four_Lille_50_56_71_86.Vd = lilleVd from rfl)).trans (lille_Veq i p))
          S _ (kept_eq S ClaudeLean.Four_Lille_50_56_71_86.S (by rw [hT]; decide)) w' a b z hMM)
    · obtain ⟨x, hx, rfl⟩ := tri_split S Span.lilletri lilletri (by decide) (by decide) h htri
      exact Span.lille_triple_four x hx w' a b z hMM
end C4
