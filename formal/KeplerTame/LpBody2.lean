/-
The special body inequalities of the linear programs of Flyspeck (`formal_lp/hypermap/ineqs/
lp_body_ineqs.hl`: `special_list`), which are not inequalities of a triangle: `ineq71` ...
`ineq74`, `ineq104`, `ineq105`, `ineq106` at a dart with conditions on the two edges at its node
and on the diagonal, and `ineq118`, `ineq119`, `ineq120` in a face with four darts.  No Mathlib.

`KeplerSample/LpBody2.lean` proves that the rows hold.
-/
import KeplerTame.LpBody

namespace Tame

/-- The row `k0 + k1 * sqrt 8 ≤ azim + c1 y1 + c2 y2 + c3 y3 + c5 y5 + c6 y6` at the dart
`edgeAt l (m + 1)`. -/
def apexRow (l : List Nat) (m : Nat) (c1 c2 c3 c5 c6 k0 k1 : Rat) : SRow :=
  SRow.leI [(Var.azim (edgeAt l (m + 1)).1 (edgeAt l (m + 1)).2, -1),
    (Var.yn (ix l (m + 1)), -c1), (Var.yn (ix l (m + 2)), -c2), (Var.yn (ix l m), -c3),
    (Var.ye (edgeAt l m).1 (edgeAt l m).2, -c5),
    (Var.ye (edgeAt l (m + 1)).1 (edgeAt l (m + 1)).2, -c6)]
    (-k0 - max (k1 * s8Lo) (k1 * s8Hi)) (-k0 - min (k1 * s8Lo) (k1 * s8Hi))

/-- The constant of `ineq71` and `ineq72`. -/
def k71 : Rat :=
  1448 / 1000 - 2 * (266 / 1000) + 2 * (295 / 1000) + 2 * (57 / 100) + 2 * (268 / 1000) +
    385 / 1000 * (252 / 100)

/-- `ineq71` ... `ineq74`, `ineq104`, `ineq105`, `ineq106` at the darts of the face `l`. -/
def rowsApex (c : Case) (l : List Nat) : List SRow :=
  (List.range l.length).flatMap fun m =>
    (if decide (3 < l.length) && eMid c l m && eLe252 c l (m + 1) then
      [apexRow l m (-(266 / 1000)) (57 / 100) (295 / 1000) (385 / 1000) (268 / 1000) k71 0]
    else []) ++
    ((if decide (3 < l.length) && eLe252 c l m && eMid c l (m + 1) then
      [apexRow l m (-(266 / 1000)) (295 / 1000) (57 / 100) (268 / 1000) (385 / 1000) k71 0]
    else []) ++
    ((if dGeS8 c l m && eMid c l m && eLe252 c l (m + 1) then
      [apexRow l m (-(266 / 1000)) (57 / 100) (295 / 1000) (385 / 1000) (268 / 1000)
        (k71 - 745 / 1000 * (252 / 100)) (745 / 1000)]
    else []) ++
    ((if dGeS8 c l m && eLe252 c l m && eMid c l (m + 1) then
      [apexRow l m (-(266 / 1000)) (295 / 1000) (57 / 100) (268 / 1000) (385 / 1000)
        (k71 - 745 / 1000 * (252 / 100)) (745 / 1000)]
    else []) ++
    ((if dGe3 c l m && eLe252 c l m && eLe252 c l (m + 1) then
      [apexRow l m (-(54 / 100)) (578 / 1000) (578 / 1000) (578 / 1000) (578 / 1000)
        (209 / 100 + 8 * (578 / 1000) - 2 * (54 / 100)) 0]
    else []) ++
    ((if dGeS8 c l m && eLe252 c l m && eLe252 c l (m + 1) then
      [apexRow l m (-(342 / 1000)) (458 / 1000) (458 / 1000) (458 / 1000) (458 / 1000)
        (191 / 100 + 8 * (458 / 1000) - 2 * (342 / 1000)) 0]
    else []) ++
    (if decide (3 < l.length) && eLe252 c l m && eLe252 c l (m + 1) then
      [apexRow l m (-(315 / 1000)) (402 / 1000) (402 / 1000) (402 / 1000) (402 / 1000)
        (1629 / 1000 + 8 * (402 / 1000) - 2 * (315 / 1000)) 0]
    else []))))))

/-- `ineq118`, `ineq119`, `ineq120` in a face with four darts whose edges are at most `2.52`
long. -/
def rowsQuad (c : Case) (l : List Nat) : List SRow :=
  if l.length = 4 && eLe252 c l 2 && eLe252 c l 3 && eLe252 c l 4 && eLe252 c l 5 then
    (if dGe3 c l 3 && dGe3 c l 4 then tauRow l (467 / 1000) else []) ++
      (List.range 4).flatMap fun m =>
        [SRow.le [(Var.tau (edgeAt l 0).1 (edgeAt l 0).2, -1),
            (Var.azim (edgeAt l (m + 4)).1 (edgeAt l (m + 4)).2, 453 / 1000)] (777 / 1000),
          SRow.le [(Var.tau (edgeAt l 0).1 (edgeAt l 0).2, -1),
            (Var.azim (edgeAt l (m + 4)).1 (edgeAt l (m + 4)).2, -(7573 / 10000))]
            (-(1433 / 1000))]
  else []

/-- The rows of the special body inequalities. -/
def rowsSpecial (L : Fgraph) (c : Case) : List SRow :=
  L.flatMap fun l => rowsApex c l ++ rowsQuad c l

end Tame
