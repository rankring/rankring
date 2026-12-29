import ClaudeLean.Span.Final_lille
import ClaudeLean.MMCheck
namespace Span
set_option maxRecDepth 2000000
theorem lille_tens0 : GateL.tensOK 93 lilleU lilleV lilleW 0 = true := by decide +kernel
theorem lille_tens1 : GateL.tensOK 93 lilleU lilleV lilleW 1 = true := by decide +kernel
theorem lille_tens2 : GateL.tensOK 93 lilleU lilleV lilleW 2 = true := by decide +kernel
theorem lille_tens3 : GateL.tensOK 93 lilleU lilleV lilleW 3 = true := by decide +kernel
theorem lille_tens4 : GateL.tensOK 93 lilleU lilleV lilleW 4 = true := by decide +kernel
theorem lille_tens5 : GateL.tensOK 93 lilleU lilleV lilleW 5 = true := by decide +kernel
theorem lille_tens6 : GateL.tensOK 93 lilleU lilleV lilleW 6 = true := by decide +kernel
theorem lille_tens7 : GateL.tensOK 93 lilleU lilleV lilleW 7 = true := by decide +kernel
theorem lille_tens8 : GateL.tensOK 93 lilleU lilleV lilleW 8 = true := by decide +kernel
theorem lille_tens9 : GateL.tensOK 93 lilleU lilleV lilleW 9 = true := by decide +kernel
theorem lille_tens10 : GateL.tensOK 93 lilleU lilleV lilleW 10 = true := by decide +kernel
theorem lille_tens11 : GateL.tensOK 93 lilleU lilleV lilleW 11 = true := by decide +kernel
theorem lille_tens12 : GateL.tensOK 93 lilleU lilleV lilleW 12 = true := by decide +kernel
theorem lille_tens13 : GateL.tensOK 93 lilleU lilleV lilleW 13 = true := by decide +kernel
theorem lille_tens14 : GateL.tensOK 93 lilleU lilleV lilleW 14 = true := by decide +kernel
theorem lille_tens15 : GateL.tensOK 93 lilleU lilleV lilleW 15 = true := by decide +kernel
theorem lille_tens16 : GateL.tensOK 93 lilleU lilleV lilleW 16 = true := by decide +kernel
theorem lille_tens17 : GateL.tensOK 93 lilleU lilleV lilleW 17 = true := by decide +kernel
theorem lille_tens18 : GateL.tensOK 93 lilleU lilleV lilleW 18 = true := by decide +kernel
theorem lille_tens19 : GateL.tensOK 93 lilleU lilleV lilleW 19 = true := by decide +kernel
theorem lille_tens20 : GateL.tensOK 93 lilleU lilleV lilleW 20 = true := by decide +kernel
theorem lille_tens21 : GateL.tensOK 93 lilleU lilleV lilleW 21 = true := by decide +kernel
theorem lille_tens22 : GateL.tensOK 93 lilleU lilleV lilleW 22 = true := by decide +kernel
theorem lille_tens23 : GateL.tensOK 93 lilleU lilleV lilleW 23 = true := by decide +kernel
theorem lille_tens24 : GateL.tensOK 93 lilleU lilleV lilleW 24 = true := by decide +kernel

theorem lille_tens : ∀ p < 25, GateL.tensOK 93 lilleU lilleV lilleW p = true := by
  intro p hp
  interval_cases p
  · exact lille_tens0
  · exact lille_tens1
  · exact lille_tens2
  · exact lille_tens3
  · exact lille_tens4
  · exact lille_tens5
  · exact lille_tens6
  · exact lille_tens7
  · exact lille_tens8
  · exact lille_tens9
  · exact lille_tens10
  · exact lille_tens11
  · exact lille_tens12
  · exact lille_tens13
  · exact lille_tens14
  · exact lille_tens15
  · exact lille_tens16
  · exact lille_tens17
  · exact lille_tens18
  · exact lille_tens19
  · exact lille_tens20
  · exact lille_tens21
  · exact lille_tens22
  · exact lille_tens23
  · exact lille_tens24

/-- **Rank gate for `lille`, for any formula of 5×5 matrix multiplication (mod 3)** that keeps
the input pairs outside `S` and adds `|S| - 1` new terms: the removed output rows have rank
at most `|S| - 2`. -/
theorem lille_gate_mm (S : Finset (Fin 93)) {m : ℕ} (w' : Fin 93 → Fin 25 → ZMod 3)
    (a b z : Fin m → Fin 25 → ZMod 3)
    (hMM : ∀ p q r : Fin 25, ((GateL.mmT p.val q.val r.val : ℕ) : ZMod 3) =
      ∑ i ∈ Sᶜ, GateL.uF lilleU i p * GateL.uF lilleV i q * w' i r + ∑ j, a j p * b j q * z j r)
    (hk : m + 1 = S.card) :
    (Gate.WS (GateL.uF lilleW) S).rank < m :=
  GateL.gate_mm lilleU lilleV lilleW lillecomp lillePsi lilleY lille_psiOK lille_yOK lille_lenU lille_lenV lille_tens
    lille_span_forcing S w' a b z hMM hk
end Span
