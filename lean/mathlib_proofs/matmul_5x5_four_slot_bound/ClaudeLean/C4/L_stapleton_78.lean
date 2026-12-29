import ClaudeLean.C4.D_stapleton
namespace C4
set_option maxRecDepth 200000
theorem stapleton_line_78 : ∀ a : Fin 87, 78 ≤ a.1 → a.1 < 84 → ∀ b, stapletonD.lineChk stapletonbigs a b = true := by
  decide +kernel
end C4
