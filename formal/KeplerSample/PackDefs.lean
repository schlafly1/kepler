/-
The first half of the main statement, stage 9: the definitions of the packing chapter
(`packing/pack_defs.hl`, with `rogers`, `rcone_ge`, `rcone_gt` of `general/sphere.hl`).

Marchal's cells `mcell i V ul` of a list `ul` in `barV V 3`, their vertices `VX`, edges `edgeX`,
dihedral angles `dihX`, the function `gammaX`, and the cell cluster inequality.  The definitions
of `barV`, `omega_list_n`, `truncate_simplex`, `hl` are in `Rogers.lean` and `Xnhpwab.lean`.

HOL Light's `sum` over a set is `∑ᶠ` (both are `0` when the support is infinite); `CARD` is
`Set.ncard`; `NULLSET` is `volume X = 0`; `EL i ul` is `ul.getD i 0`.
-/
import KeplerSample.PackOuter
import KeplerSample.Marchal1

noncomputable section

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab
open scoped Classical

/-- `rogers V ul`. -/
def rogers (V : Set Space) (ul : List Space) : Set Space :=
  convexHull ℝ (omegaListN V ul '' {j | j < ul.length})

/-- `rcone_ge v w h`. -/
def rconeGe (v w : Space) (h : ℝ) : Set Space :=
  {x | inner ℝ (x - v) (w - v) ≥ dist x v * dist w v * h}

/-- `rcone_gt v w h`. -/
def rconeGt (v w : Space) (h : ℝ) : Set Space :=
  {x | inner ℝ (x - v) (w - v) > dist x v * dist w v * h}

/-- `mxi V ul`. -/
def mxi (V : Set Space) (ul : List Space) : Space :=
  if hl (truncateSimplex 2 ul) ≥ √2 then omegaListN V ul 2
  else Classical.epsilon fun p =>
    p ∈ convexHull ℝ {omegaListN V ul 2, omegaListN V ul 3} ∧ dist p ul.headI = √2

/-- `mcell0 V ul`. -/
def mcell0 (V : Set Space) (ul : List Space) : Set Space := rogers V ul \ ball ul.headI √2

/-- `mcell1 V ul`. -/
def mcell1 (V : Set Space) (ul : List Space) : Set Space :=
  if √2 ≤ hl ul then
    (rogers V ul ∩ closedBall ul.headI √2) \
      rconeGt ul.headI ul.tail.headI (hl (truncateSimplex 1 ul) / √2)
  else ∅

/-- `mcell2 V ul`. -/
def mcell2 (V : Set Space) (ul : List Space) : Set Space :=
  if hl (truncateSimplex 1 ul) < √2 ∧ √2 ≤ hl ul then
    rconeGe ul.headI ul.tail.headI (hl (truncateSimplex 1 ul) / √2) ∩
      rconeGe ul.tail.headI ul.headI (hl (truncateSimplex 1 ul) / √2) ∩
      affGe {ul.headI, ul.tail.headI} {mxi V ul, omegaListN V ul 3}
  else ∅

/-- `mcell3 V ul`. -/
def mcell3 (V : Set Space) (ul : List Space) : Set Space :=
  if hl (truncateSimplex 2 ul) < √2 ∧ √2 ≤ hl ul then
    convexHull ℝ ({v | v ∈ truncateSimplex 2 ul} ∪ {mxi V ul})
  else ∅

/-- `mcell4 V ul`. -/
def mcell4 (_V : Set Space) (ul : List Space) : Set Space :=
  if hl ul < √2 then convexHull ℝ {v | v ∈ ul} else ∅

/-- `mcell i V ul`. -/
def mcell (i : ℕ) (V : Set Space) (ul : List Space) : Set Space :=
  if i = 0 then mcell0 V ul else if i = 1 then mcell1 V ul else if i = 2 then mcell2 V ul
  else if i = 3 then mcell3 V ul else mcell4 V ul

/-- `mcell_set V`. -/
def mcellSet (V : Set Space) : Set (Set Space) :=
  {X | ∃ (i : ℕ) (ul : List Space), X = mcell i V ul ∧ BarV V 3 ul}

/-- `cell_params V X`. -/
def cellParams (V : Set Space) (X : Set Space) : ℕ × List Space :=
  Classical.epsilon fun p : ℕ × List Space => p.1 ≤ 4 ∧ BarV V 3 p.2 ∧ X = mcell p.1 V p.2

/-- `NULLSET X`. -/
def NullSet (X : Set Space) : Prop := volume X = 0

/-- `VX V X`, the vertices of a cell. -/
def VX (V : Set Space) (X : Set Space) : Set Space :=
  if NullSet X then ∅
  else if (cellParams V X).1 = 0 then ∅
  else {v | v ∈ truncateSimplex ((cellParams V X).1 - 1) (cellParams V X).2}

/-- `edgeX V X`, the edges of a cell. -/
def edgeX (V : Set Space) (X : Set Space) : Set (Set Space) :=
  {e | ∃ u v, u ∈ VX V X ∧ v ∈ VX V X ∧ u ≠ v ∧ e = {u, v}}

/-- `total_solid V X`. -/
def totalSolid (V : Set Space) (X : Set Space) : ℝ := ∑ᶠ x ∈ VX V X, sol x X

/-- `dihu2 V ul`. -/
def dihu2 (V : Set Space) (ul : List Space) : ℝ :=
  dihV (ul.getD 0 0) (ul.getD 1 0) (mxi V ul) (omegaListN V ul 3)

/-- `dihu3 V ul`. -/
def dihu3 (V : Set Space) (ul : List Space) : ℝ :=
  dihV (ul.getD 0 0) (ul.getD 1 0) (ul.getD 2 0) (mxi V ul)

/-- `dihu4 ul`. -/
def dihu4 (ul : List Space) : ℝ :=
  dihV (ul.getD 0 0) (ul.getD 1 0) (ul.getD 2 0) (ul.getD 3 0)

/-- `cell_params_d V X vl`. -/
def cellParamsD (V : Set Space) (X : Set Space) (vl : List Space) : ℕ × List Space :=
  Classical.epsilon fun p : ℕ × List Space =>
    p.1 ≤ 4 ∧ BarV V 3 p.2 ∧ X = mcell p.1 V p.2 ∧ vl <+: p.2

/-- `dihX V X (v0, v1)`. -/
def dihX (V : Set Space) (X : Set Space) (v0 v1 : Space) : ℝ :=
  if NullSet X then 0
  else if (cellParamsD V X [v0, v1]).1 = 2 then dihu2 V (cellParamsD V X [v0, v1]).2
  else if (cellParamsD V X [v0, v1]).1 = 3 then dihu3 V (cellParamsD V X [v0, v1]).2
  else if (cellParamsD V X [v0, v1]).1 = 4 then dihu4 (cellParamsD V X [v0, v1]).2
  else 0

/-- HOL Light's abstraction over a pair set, `\{u, v}. t u v`: a function `f` on sets with
`f {u, v} = t u v` for all `u`, `v`, chosen by `Classical.epsilon`. -/
def pairFun (t : Space → Space → ℝ) : Set Space → ℝ :=
  Classical.epsilon fun f : Set Space → ℝ => ∀ u v, f {u, v} = t u v

/-- The sum over the edges in `gammaX V X f`. -/
def edgeSum (V : Set Space) (X : Set Space) (f : ℝ → ℝ) : ℝ :=
  ∑ᶠ e ∈ edgeX V X,
    pairFun (fun u v => if ({u, v} : Set Space) ∈ edgeX V X then dihX V X u v * f (hl [u, v])
      else 0) e

/-- `gammaX V X f`. -/
def gammaX (V : Set Space) (X : Set Space) (f : ℝ → ℝ) : ℝ :=
  vol X - 2 * Flyspeck.mm1 / π * totalSolid V X + 8 * Flyspeck.mm2 / π * edgeSum V X f

/-- `critical_edgeX V X`. -/
def criticalEdgeX (V : Set Space) (X : Set Space) : Set (Set Space) :=
  {e | ∃ u v, e = {u, v} ∧ ({u, v} : Set Space) ∈ edgeX V X ∧ Flyspeck.hminus ≤ hl [u, v] ∧
    hl [u, v] ≤ Flyspeck.hplus}

/-- `subcritical_edgeX V X`. -/
def subcriticalEdgeX (V : Set Space) (X : Set Space) : Set (Set Space) :=
  {e | ∃ u v, e = {u, v} ∧ ({u, v} : Set Space) ∈ edgeX V X ∧ hl [u, v] < Flyspeck.hminus}

/-- `critical_weight V X`. -/
def criticalWeight (V : Set Space) (X : Set Space) : ℝ := 1 / ((criticalEdgeX V X).ncard : ℝ)

/-- `cell_cluster V e`. -/
def cellCluster (V : Set Space) (e : Set Space) : Set (Set Space) :=
  {X | e ∈ criticalEdgeX V X ∧ X ∈ mcellSet V}

/-- `beta_bump_v1 V e X`. -/
def betaBumpV1 (V : Set Space) (e : Set Space) (X : Set Space) : ℝ :=
  if X ∈ mcellSet V ∧ ¬ NullSet X ∧ e ∈ criticalEdgeX V X ∧ VX V X \ e ∈ criticalEdgeX V X ∧
      ∀ f ∈ edgeX V X, f = e ∨ f = VX V X \ e ∨ f ∈ subcriticalEdgeX V X then
    Flyspeck.bump (radV e) - Flyspeck.bump (radV (VX V X \ e))
  else 0

/-- `cluster_gamma V e Z`. -/
def clusterGamma (V : Set Space) (e : Set Space) (Z : Set (Set Space)) : ℝ :=
  ∑ᶠ X ∈ Z, (gammaX V X lmfun * criticalWeight V X + betaBumpV1 V e X)

/-- `cell_cluster_inequality V`. -/
def CellClusterInequality (V : Set Space) : Prop :=
  ∀ e : Set Space, clusterGamma V e (cellCluster V e) ≥ 0

/-- `Pack_concl.TSKAJXY_statement`. -/
def TSKAJXY_statement : Prop :=
  ∀ (V : Set Space) (X : Set Space), Saturated V → Packing V → X ∈ mcellSet V →
    criticalEdgeX V X = ∅ → gammaX V X lmfun ≥ 0

end Kepler.Sample
