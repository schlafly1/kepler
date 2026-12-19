/-
The rows `crossdiag` and `yapex_sup_flat` of the linear programs of Flyspeck (`formal_lp`,
`lp_head_ineqs.hl`): two triangles with a common edge between `sqrt 8` and `3` long that is
shorter than the other diagonal of the quadrilateral.  No Mathlib.

`KeplerSample/LpCase3.lean` proves that the rows hold when the hypotheses do.
-/
import KeplerTame.LpCase2

namespace Tame

/-- `Σ a x ≤ β` for some `β` in `[lo, hi]`. -/
def SRow.leI (a : List (Var × Rat)) (lo hi : Rat) : SRow :=
  ⟨a.map fun p => (p.1, p.2, p.2), lo, hi, false⟩

/-- The faces and the positions of the dart `p`. -/
def findEdge (L : Fgraph) (p : Nat × Nat) : List (List Nat × Nat) :=
  L.flatMap fun l2 => ((List.range l2.length).filter fun k => edgeAt l2 k == p).map fun k => (l2, k)

/-- The constant of `crossdiag`, without `sqrt 8`. -/
def crossK : Rat := -(1903 / 1000) + 8 / 10 - 8 * (49688 / 100000)

/-- `crossdiag`, at the dart `edgeAt l (m + 1)`. -/
def rowsCross (L : Fgraph) (c : Case) (l : List Nat) : List SRow :=
  (List.range l.length).flatMap fun m =>
    if yeGeS8B c.hyps (edgeAt l (m + 1)).1 (edgeAt l (m + 1)).2 &&
        yeLeB c.hyps (edgeAt l (m + 1)).1 (edgeAt l (m + 1)).2 3 && eLe252 c l m then
      (findEdge L ((edgeAt l (m + 1)).2, (edgeAt l (m + 1)).1)).flatMap fun q =>
        if yeLeYeB c.hyps (edgeAt l (m + 1)).1 (edgeAt l (m + 1)).2 (edgeAt l m).1
            (edgeAt q.1 (q.2 + 1)).2 && eLe252 c q.1 (q.2 + 1) then
          [SRow.leI [(Var.azim (edgeAt l (m + 1)).1 (edgeAt l (m + 1)).2, -1),
            (Var.azim (edgeAt q.1 (q.2 + 1)).1 (edgeAt q.1 (q.2 + 1)).2, -1),
            (Var.yn (edgeAt l (m + 1)).1, 4 / 10),
            (Var.yn (edgeAt q.1 (q.2 + 1)).2, -(49688 / 100000)),
            (Var.yn (edgeAt l m).1, -(49688 / 100000)),
            (Var.ye (edgeAt l m).1 (edgeAt l m).2, -(49688 / 100000)),
            (Var.ye (edgeAt q.1 (q.2 + 1)).1 (edgeAt q.1 (q.2 + 1)).2, -(49688 / 100000)),
            (Var.ye (edgeAt l (m + 1)).1 (edgeAt l (m + 1)).2, 1)]
            (crossK + s8Lo) (crossK + s8Hi)]
        else []
    else []

/-- `yapex_sup_flat`, at the dart `edgeAt l (m + 1)` of a triangle; the common edge is
`edgeAt l (m + 2)`. -/
def rowsYapex (L : Fgraph) (c : Case) (l : List Nat) : List SRow :=
  if l.length = 3 then
    (List.range 3).flatMap fun m =>
      if yeGeS8B c.hyps (edgeAt l (m + 2)).1 (edgeAt l (m + 2)).2 &&
          yeLeB c.hyps (edgeAt l (m + 2)).1 (edgeAt l (m + 2)).2 3 && eLe252 c l m &&
          eLe252 c l (m + 1) then
        (findEdge L ((edgeAt l (m + 2)).2, (edgeAt l (m + 2)).1)).flatMap fun q =>
          if q.1.length = 3 && eLe252 c q.1 (q.2 + 1) && eLe252 c q.1 (q.2 + 2) &&
              yeLeYeB c.hyps (edgeAt l (m + 2)).1 (edgeAt l (m + 2)).2 (edgeAt l (m + 1)).1
                (edgeAt q.1 (q.2 + 2)).1 then
            [SRow.leI [(Var.ye (edgeAt l m).1 (edgeAt l m).2, -1),
              (Var.ye (edgeAt l (m + 1)).1 (edgeAt l (m + 1)).2, -1),
              (Var.ye (edgeAt q.1 (q.2 + 1)).1 (edgeAt q.1 (q.2 + 1)).2, -1),
              (Var.ye (edgeAt q.1 (q.2 + 2)).1 (edgeAt q.1 (q.2 + 2)).2, -1),
              (Var.ye (edgeAt l (m + 2)).1 (edgeAt l (m + 2)).2, 11 / 4)]
              (-(799 / 100) + 11 / 4 * s8Lo) (-(799 / 100) + 11 / 4 * s8Hi)]
          else []
      else []
  else []

/-- The rows of a case: all the rows that depend on the case. -/
def caseRows3 (L : Fgraph) (c : Case) : List SRow :=
  caseRows2 L c ++
    L.flatMap fun l => rowsCross L (closeCase L c) l ++ rowsYapex L (closeCase L c) l

end Tame
