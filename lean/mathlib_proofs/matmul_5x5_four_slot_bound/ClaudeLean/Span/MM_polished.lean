import ClaudeLean.Span.Final_polished
import ClaudeLean.MMCheck
namespace Span
set_option maxRecDepth 2000000
theorem polished_tens0 : GateL.tensOK 93 polishedU polishedV polishedW 0 = true := by decide +kernel
theorem polished_tens1 : GateL.tensOK 93 polishedU polishedV polishedW 1 = true := by decide +kernel
theorem polished_tens2 : GateL.tensOK 93 polishedU polishedV polishedW 2 = true := by decide +kernel
theorem polished_tens3 : GateL.tensOK 93 polishedU polishedV polishedW 3 = true := by decide +kernel
theorem polished_tens4 : GateL.tensOK 93 polishedU polishedV polishedW 4 = true := by decide +kernel
theorem polished_tens5 : GateL.tensOK 93 polishedU polishedV polishedW 5 = true := by decide +kernel
theorem polished_tens6 : GateL.tensOK 93 polishedU polishedV polishedW 6 = true := by decide +kernel
theorem polished_tens7 : GateL.tensOK 93 polishedU polishedV polishedW 7 = true := by decide +kernel
theorem polished_tens8 : GateL.tensOK 93 polishedU polishedV polishedW 8 = true := by decide +kernel
theorem polished_tens9 : GateL.tensOK 93 polishedU polishedV polishedW 9 = true := by decide +kernel
theorem polished_tens10 : GateL.tensOK 93 polishedU polishedV polishedW 10 = true := by decide +kernel
theorem polished_tens11 : GateL.tensOK 93 polishedU polishedV polishedW 11 = true := by decide +kernel
theorem polished_tens12 : GateL.tensOK 93 polishedU polishedV polishedW 12 = true := by decide +kernel
theorem polished_tens13 : GateL.tensOK 93 polishedU polishedV polishedW 13 = true := by decide +kernel
theorem polished_tens14 : GateL.tensOK 93 polishedU polishedV polishedW 14 = true := by decide +kernel
theorem polished_tens15 : GateL.tensOK 93 polishedU polishedV polishedW 15 = true := by decide +kernel
theorem polished_tens16 : GateL.tensOK 93 polishedU polishedV polishedW 16 = true := by decide +kernel
theorem polished_tens17 : GateL.tensOK 93 polishedU polishedV polishedW 17 = true := by decide +kernel
theorem polished_tens18 : GateL.tensOK 93 polishedU polishedV polishedW 18 = true := by decide +kernel
theorem polished_tens19 : GateL.tensOK 93 polishedU polishedV polishedW 19 = true := by decide +kernel
theorem polished_tens20 : GateL.tensOK 93 polishedU polishedV polishedW 20 = true := by decide +kernel
theorem polished_tens21 : GateL.tensOK 93 polishedU polishedV polishedW 21 = true := by decide +kernel
theorem polished_tens22 : GateL.tensOK 93 polishedU polishedV polishedW 22 = true := by decide +kernel
theorem polished_tens23 : GateL.tensOK 93 polishedU polishedV polishedW 23 = true := by decide +kernel
theorem polished_tens24 : GateL.tensOK 93 polishedU polishedV polishedW 24 = true := by decide +kernel

theorem polished_tens : ∀ p < 25, GateL.tensOK 93 polishedU polishedV polishedW p = true := by
  intro p hp
  interval_cases p
  · exact polished_tens0
  · exact polished_tens1
  · exact polished_tens2
  · exact polished_tens3
  · exact polished_tens4
  · exact polished_tens5
  · exact polished_tens6
  · exact polished_tens7
  · exact polished_tens8
  · exact polished_tens9
  · exact polished_tens10
  · exact polished_tens11
  · exact polished_tens12
  · exact polished_tens13
  · exact polished_tens14
  · exact polished_tens15
  · exact polished_tens16
  · exact polished_tens17
  · exact polished_tens18
  · exact polished_tens19
  · exact polished_tens20
  · exact polished_tens21
  · exact polished_tens22
  · exact polished_tens23
  · exact polished_tens24

/-- **Rank gate for `polished`, for any formula of 5×5 matrix multiplication (mod 3)** that keeps
the input pairs outside `S` and adds `|S| - 1` new terms: the removed output rows have rank
at most `|S| - 2`. -/
theorem polished_gate_mm (S : Finset (Fin 93)) {m : ℕ} (w' : Fin 93 → Fin 25 → ZMod 3)
    (a b z : Fin m → Fin 25 → ZMod 3)
    (hMM : ∀ p q r : Fin 25, ((GateL.mmT p.val q.val r.val : ℕ) : ZMod 3) =
      ∑ i ∈ Sᶜ, GateL.uF polishedU i p * GateL.uF polishedV i q * w' i r + ∑ j, a j p * b j q * z j r)
    (hk : m + 1 = S.card) :
    (Gate.WS (GateL.uF polishedW) S).rank < m :=
  GateL.gate_mm polishedU polishedV polishedW polishedcomp polishedPsi polishedY polished_psiOK polished_yOK polished_lenU polished_lenV polished_tens
    polished_span_forcing S w' a b z hMM hk
end Span
