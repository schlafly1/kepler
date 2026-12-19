/-
The rows of the linear programs of Flyspeck that contain the constant `sol0` or the variables
`rho`, `rhazim`, `tau` (`formal_lp`, `lp_head_ineqs.hl`), and the bounds of the variables that
`KeplerTame/LpRows.lean` does not give.  No Mathlib.

The constants `π`, `sol0 = 3 arccos (1/3) - π` and `const1 = sol0 / π` are enclosed in rational
intervals; `KeplerSample/LpConst.lean` proves the enclosures.
-/
import KeplerTame.LpRows

namespace Tame

/-- `0.5512849 < sol0 < 0.5512865`. -/
def sol0Lo : Rat := 5512849 / 10000000
def sol0Hi : Rat := 5512865 / 10000000

/-- An enclosure of `const1 = sol0 / π`. -/
def c1Lo : Rat := sol0Lo / piHi
def c1Hi : Rat := sol0Hi / piLo

/-- `tgt = 1.541`. -/
def tgtQ : Rat := 1541 / 1000

/-- `ln_lo`, `ln_hi`, `rho_lo`, `rho_hi`, `rho_def`. -/
def rowsRho (L : Fgraph) : List SRow :=
  (elemList L).flatMap fun i =>
    [SRow.le [(Var.ln i, -1)] 0, SRow.le [(Var.ln i, 1)] 1,
      SRow.le [(Var.rho i, -1)] (-1), SRow.le [(Var.rho i, 1)] (1 + c1Hi),
      ⟨[(Var.rho i, 1, 1), (Var.ln i, c1Lo, c1Hi)], 1 + c1Lo, 1 + c1Hi, true⟩]

/-- `rhazim_lo`, `rhazim_hi`, `RHB`. -/
def rowsRhazim (L : Fgraph) : List SRow :=
  (dartList L).flatMap fun d =>
    [SRow.le [(Var.rhazim d.1 d.2, -1)] 0,
      SRow.le [(Var.rhazim d.1 d.2, 1)] (piHi + sol0Hi),
      ⟨[(Var.rhazim d.1 d.2, 1, 1), (Var.azim d.1 d.2, -(1 + c1Hi), -(1 + c1Lo))], 0, 0, false⟩]

/-- `rhazim_sum`: the sum of `rhazim` at a node is `2 π rho`. -/
def rowsRhazimSum (L : Fgraph) : List SRow :=
  (elemList L).map fun i =>
    ⟨((nodeDarts L i).map fun d => (Var.rhazim d.1 d.2, (1 : Rat), (1 : Rat))) ++
      [(Var.rho i, -(2 * piHi), -(2 * piLo))], 0, 0, true⟩

/-- `sol_lo`, `sol_hi`, `tau_lo`, `tau_hi`, and `tau_sum`: the sum of `rhazim` over a face with
`k` darts is `tau + (k - 2) (π + sol0)`. -/
def rowFace (l : List Nat) : List SRow :=
  match l with
  | a :: b :: _ =>
    [SRow.le [(Var.sol a b, -1)] 0, SRow.le [(Var.sol a b, 1)] (4 * piHi),
      SRow.le [(Var.tau a b, -1)] 0, SRow.le [(Var.tau a b, 1)] tgtQ,
      SRow.eqI (((facePairs l).map fun d => (Var.rhazim d.1 d.2, (1 : Rat))) ++
          [(Var.tau a b, -1)])
        (((l.length - 2 : Nat) : Rat) * (piLo + sol0Lo))
        (((l.length - 2 : Nat) : Rat) * (piHi + sol0Hi))]
  | _ => []

def rowsFace (L : Fgraph) : List SRow := L.flatMap rowFace

/-- The rows of every case: those of `headRows`, and the rows of this file. -/
def headRowsAll (L : Fgraph) : List SRow :=
  headRows L ++ rowsRho L ++ rowsRhazim L ++ rowsRhazimSum L ++ rowsFace L

end Tame
