/-
The enumeration from `Seed 3` (largest face with 6 vertices), checked against the archive `Hex`.
The `native_decide` runs the whole enumeration as compiled code.
-/
import KeplerTame.Computation.Fuel

namespace Tame

theorem check_hex : checkFrom 3 ixHex fuel [Seed 3] = true := by native_decide

end Tame
