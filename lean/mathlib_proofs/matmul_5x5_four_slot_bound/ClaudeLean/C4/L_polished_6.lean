import ClaudeLean.C4.D_polished
namespace C4
set_option maxRecDepth 200000
theorem polished_line_6 : ∀ a : Fin 86, 6 ≤ a.1 → a.1 < 12 → ∀ b, polishedD.lineChk polishedbigs a b = true := by
  decide +kernel
end C4
