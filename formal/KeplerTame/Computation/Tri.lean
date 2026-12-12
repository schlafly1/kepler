/-
The enumeration from `Seed 0` (largest face with 3 vertices), checked against the archive `Tri`.
The `native_decide` runs the whole enumeration as compiled code.
-/
import KeplerTame.Computation.Fuel

namespace Tame

theorem check_tri : checkFrom 0 ixTri fuel [Seed 0] = true := by native_decide

end Tame
