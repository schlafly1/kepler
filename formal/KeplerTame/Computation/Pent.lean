/-
The enumeration from `Seed 2` (largest face with 5 vertices), checked against the archive `Pent`.
The `native_decide` runs the whole enumeration as compiled code.
-/
import KeplerTame.Computation.Fuel

namespace Tame

theorem check_pent : checkFrom 2 ixPent fuel [Seed 2] = true := by native_decide

end Tame
