import ClaudeLean.C4.D_polished
namespace C4
set_option maxRecDepth 200000
theorem polished_line_36 : ∀ a : Fin 86, 36 ≤ a.1 → a.1 < 42 → ∀ b, polishedD.lineChk polishedbigs a b = true := by
  decide +kernel
end C4
