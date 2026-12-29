import ClaudeLean.C4.D_stapleton
namespace C4
set_option maxRecDepth 200000
theorem stapleton_line_42 : ∀ a : Fin 87, 42 ≤ a.1 → a.1 < 48 → ∀ b, stapletonD.lineChk stapletonbigs a b = true := by
  decide +kernel
end C4
