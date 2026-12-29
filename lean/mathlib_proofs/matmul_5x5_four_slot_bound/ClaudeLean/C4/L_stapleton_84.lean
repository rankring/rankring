import ClaudeLean.C4.D_stapleton
namespace C4
set_option maxRecDepth 200000
theorem stapleton_line_84 : ∀ a : Fin 87, 84 ≤ a.1 → a.1 < 87 → ∀ b, stapletonD.lineChk stapletonbigs a b = true := by
  decide +kernel
end C4
