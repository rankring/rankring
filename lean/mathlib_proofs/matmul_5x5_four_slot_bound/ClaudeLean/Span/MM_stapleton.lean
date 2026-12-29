import ClaudeLean.Span.Final_stapleton
import ClaudeLean.MMCheck
namespace Span
set_option maxRecDepth 2000000
theorem stapleton_tens0 : GateL.tensOK 93 stapletonU stapletonV stapletonW 0 = true := by decide +kernel
theorem stapleton_tens1 : GateL.tensOK 93 stapletonU stapletonV stapletonW 1 = true := by decide +kernel
theorem stapleton_tens2 : GateL.tensOK 93 stapletonU stapletonV stapletonW 2 = true := by decide +kernel
theorem stapleton_tens3 : GateL.tensOK 93 stapletonU stapletonV stapletonW 3 = true := by decide +kernel
theorem stapleton_tens4 : GateL.tensOK 93 stapletonU stapletonV stapletonW 4 = true := by decide +kernel
theorem stapleton_tens5 : GateL.tensOK 93 stapletonU stapletonV stapletonW 5 = true := by decide +kernel
theorem stapleton_tens6 : GateL.tensOK 93 stapletonU stapletonV stapletonW 6 = true := by decide +kernel
theorem stapleton_tens7 : GateL.tensOK 93 stapletonU stapletonV stapletonW 7 = true := by decide +kernel
theorem stapleton_tens8 : GateL.tensOK 93 stapletonU stapletonV stapletonW 8 = true := by decide +kernel
theorem stapleton_tens9 : GateL.tensOK 93 stapletonU stapletonV stapletonW 9 = true := by decide +kernel
theorem stapleton_tens10 : GateL.tensOK 93 stapletonU stapletonV stapletonW 10 = true := by decide +kernel
theorem stapleton_tens11 : GateL.tensOK 93 stapletonU stapletonV stapletonW 11 = true := by decide +kernel
theorem stapleton_tens12 : GateL.tensOK 93 stapletonU stapletonV stapletonW 12 = true := by decide +kernel
theorem stapleton_tens13 : GateL.tensOK 93 stapletonU stapletonV stapletonW 13 = true := by decide +kernel
theorem stapleton_tens14 : GateL.tensOK 93 stapletonU stapletonV stapletonW 14 = true := by decide +kernel
theorem stapleton_tens15 : GateL.tensOK 93 stapletonU stapletonV stapletonW 15 = true := by decide +kernel
theorem stapleton_tens16 : GateL.tensOK 93 stapletonU stapletonV stapletonW 16 = true := by decide +kernel
theorem stapleton_tens17 : GateL.tensOK 93 stapletonU stapletonV stapletonW 17 = true := by decide +kernel
theorem stapleton_tens18 : GateL.tensOK 93 stapletonU stapletonV stapletonW 18 = true := by decide +kernel
theorem stapleton_tens19 : GateL.tensOK 93 stapletonU stapletonV stapletonW 19 = true := by decide +kernel
theorem stapleton_tens20 : GateL.tensOK 93 stapletonU stapletonV stapletonW 20 = true := by decide +kernel
theorem stapleton_tens21 : GateL.tensOK 93 stapletonU stapletonV stapletonW 21 = true := by decide +kernel
theorem stapleton_tens22 : GateL.tensOK 93 stapletonU stapletonV stapletonW 22 = true := by decide +kernel
theorem stapleton_tens23 : GateL.tensOK 93 stapletonU stapletonV stapletonW 23 = true := by decide +kernel
theorem stapleton_tens24 : GateL.tensOK 93 stapletonU stapletonV stapletonW 24 = true := by decide +kernel

theorem stapleton_tens : ∀ p < 25, GateL.tensOK 93 stapletonU stapletonV stapletonW p = true := by
  intro p hp
  interval_cases p
  · exact stapleton_tens0
  · exact stapleton_tens1
  · exact stapleton_tens2
  · exact stapleton_tens3
  · exact stapleton_tens4
  · exact stapleton_tens5
  · exact stapleton_tens6
  · exact stapleton_tens7
  · exact stapleton_tens8
  · exact stapleton_tens9
  · exact stapleton_tens10
  · exact stapleton_tens11
  · exact stapleton_tens12
  · exact stapleton_tens13
  · exact stapleton_tens14
  · exact stapleton_tens15
  · exact stapleton_tens16
  · exact stapleton_tens17
  · exact stapleton_tens18
  · exact stapleton_tens19
  · exact stapleton_tens20
  · exact stapleton_tens21
  · exact stapleton_tens22
  · exact stapleton_tens23
  · exact stapleton_tens24

/-- **Rank gate for `stapleton`, for any formula of 5×5 matrix multiplication (mod 3)** that keeps
the input pairs outside `S` and adds `|S| - 1` new terms: the removed output rows have rank
at most `|S| - 2`. -/
theorem stapleton_gate_mm (S : Finset (Fin 93)) {m : ℕ} (w' : Fin 93 → Fin 25 → ZMod 3)
    (a b z : Fin m → Fin 25 → ZMod 3)
    (hMM : ∀ p q r : Fin 25, ((GateL.mmT p.val q.val r.val : ℕ) : ZMod 3) =
      ∑ i ∈ Sᶜ, GateL.uF stapletonU i p * GateL.uF stapletonV i q * w' i r + ∑ j, a j p * b j q * z j r)
    (hk : m + 1 = S.card) :
    (Gate.WS (GateL.uF stapletonW) S).rank < m :=
  GateL.gate_mm stapletonU stapletonV stapletonW stapletoncomp stapletonPsi stapletonY stapleton_psiOK stapleton_yOK stapleton_lenU stapleton_lenV stapleton_tens
    stapleton_span_forcing S w' a b z hMM hk
end Span
