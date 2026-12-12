/-
The enumeration from `Seed 1` (largest face with 4 vertices), checked against the archive `Quad`.
The `native_decide` runs the whole enumeration as compiled code.
-/
import KeplerTame.Computation.Fuel

namespace Tame

theorem check_quad : checkFrom 1 ixQuad fuel [Seed 1] = true := by native_decide

end Tame
