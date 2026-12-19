/-
The check of a case of the linear programs: the rows of every case (`headRowsAll`) and the rows
of the case (`caseRows`) have no solution.  No Mathlib.
-/
import KeplerTame.LpCase
import KeplerTame.LpRealfp

namespace Tame

/-- All the rows of the case `c` of the graph `L`. -/
def allRows (L : Fgraph) (c : Case) : List SRow := headRowsAll L ++ caseRows L c

/-- The case `c` of the graph `L` is impossible: `y` is a certificate. -/
def caseCheck (L : Fgraph) (c : Case) (y : FloatArray) : Bool := leafCheck L (allRows L c) y

end Tame
