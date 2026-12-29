import ClaudeLean.C4.D_lille
namespace C4
set_option maxRecDepth 200000
theorem lille_line_78 : ∀ a : Fin 90, 78 ≤ a.1 → a.1 < 84 → ∀ b, lilleD.lineChk lillebigs a b = true := by
  decide +kernel
end C4
