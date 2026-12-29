import ClaudeLean.C4.D_lille
namespace C4
set_option maxRecDepth 200000
theorem lille_line_18 : ∀ a : Fin 90, 18 ≤ a.1 → a.1 < 24 → ∀ b, lilleD.lineChk lillebigs a b = true := by
  decide +kernel
end C4
