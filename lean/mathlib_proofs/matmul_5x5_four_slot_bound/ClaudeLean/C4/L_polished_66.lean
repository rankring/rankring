import ClaudeLean.C4.D_polished
namespace C4
set_option maxRecDepth 200000
theorem polished_line_66 : ∀ a : Fin 86, 66 ≤ a.1 → a.1 < 72 → ∀ b, polishedD.lineChk polishedbigs a b = true := by
  decide +kernel
end C4
