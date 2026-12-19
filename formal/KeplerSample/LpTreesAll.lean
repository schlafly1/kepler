/-
Every graph of the archive has a case tree that passes the check, and so
`linear_programming_results` holds for the archive.
Written by `scripts/lp_pack.py`; the trees are in `data/lp_trees.tar.xz`.
-/
import KeplerSample.LpTree
import KeplerTame.Computation.LpTrees.Length
import KeplerTame.Computation.LpTrees.B000
import KeplerTame.Computation.LpTrees.B001
import KeplerTame.Computation.LpTrees.B002
import KeplerTame.Computation.LpTrees.B003
import KeplerTame.Computation.LpTrees.B004
import KeplerTame.Computation.LpTrees.B005
import KeplerTame.Computation.LpTrees.B006
import KeplerTame.Computation.LpTrees.B007
import KeplerTame.Computation.LpTrees.B008
import KeplerTame.Computation.LpTrees.B009
import KeplerTame.Computation.LpTrees.B010
import KeplerTame.Computation.LpTrees.B011
import KeplerTame.Computation.LpTrees.B012
import KeplerTame.Computation.LpTrees.B013
import KeplerTame.Computation.LpTrees.B014
import KeplerTame.Computation.LpTrees.B015
import KeplerTame.Computation.LpTrees.B016
import KeplerTame.Computation.LpTrees.B017

namespace Kepler.Sample

/-- The graph `j` of the archive has a case tree that passes the check. -/
def HasTree (j : Nat) : Prop :=
  ∀ L, Tame.Archive[j]? = some L → ∃ cmds, Tame.treeCheck L cmds = true

theorem hasTree_of_batch {a n : Nat} {s : String} (h : Tame.batchCheck a n s = true)
    {j : Nat} (h1 : a ≤ j) (h2 : j < a + n) : HasTree j := by
  intro L hL
  have hi : j - a < n := by omega
  have h' := List.all_eq_true.1 h (j - a) (List.mem_range.2 hi)
  have hj : a + (j - a) = j := by omega
  rw [hj, hL] at h'
  split at h'
  · rename_i L' t e1 e2
    cases e1
    unfold Tame.treeCheckText at h'
    split at h'
    · exact ⟨_, h'⟩
    · exact absurd h' Bool.false_ne_true
  · exact absurd h' Bool.false_ne_true

theorem hasTree_lt_0 : ∀ j, j < 0 → HasTree j := fun j h => absurd h (Nat.not_lt_zero j)

theorem hasTree_lt_3 : ∀ j, j < 3 → HasTree j := fun j h =>
  if h' : j < 0 then hasTree_lt_0 j h'
  else hasTree_of_batch Tame.lpTrees000 (Nat.le_of_not_lt h') h

theorem hasTree_lt_422 : ∀ j, j < 422 → HasTree j := fun j h =>
  if h' : j < 3 then hasTree_lt_3 j h'
  else hasTree_of_batch Tame.lpTrees001 (Nat.le_of_not_lt h') h

theorem hasTree_lt_686 : ∀ j, j < 686 → HasTree j := fun j h =>
  if h' : j < 422 then hasTree_lt_422 j h'
  else hasTree_of_batch Tame.lpTrees002 (Nat.le_of_not_lt h') h

theorem hasTree_lt_1151 : ∀ j, j < 1151 → HasTree j := fun j h =>
  if h' : j < 686 then hasTree_lt_686 j h'
  else hasTree_of_batch Tame.lpTrees003 (Nat.le_of_not_lt h') h

theorem hasTree_lt_2360 : ∀ j, j < 2360 → HasTree j := fun j h =>
  if h' : j < 1151 then hasTree_lt_1151 j h'
  else hasTree_of_batch Tame.lpTrees004 (Nat.le_of_not_lt h') h

theorem hasTree_lt_3700 : ∀ j, j < 3700 → HasTree j := fun j h =>
  if h' : j < 2360 then hasTree_lt_2360 j h'
  else hasTree_of_batch Tame.lpTrees005 (Nat.le_of_not_lt h') h

theorem hasTree_lt_4929 : ∀ j, j < 4929 → HasTree j := fun j h =>
  if h' : j < 3700 then hasTree_lt_3700 j h'
  else hasTree_of_batch Tame.lpTrees006 (Nat.le_of_not_lt h') h

theorem hasTree_lt_6379 : ∀ j, j < 6379 → HasTree j := fun j h =>
  if h' : j < 4929 then hasTree_lt_4929 j h'
  else hasTree_of_batch Tame.lpTrees007 (Nat.le_of_not_lt h') h

theorem hasTree_lt_7764 : ∀ j, j < 7764 → HasTree j := fun j h =>
  if h' : j < 6379 then hasTree_lt_6379 j h'
  else hasTree_of_batch Tame.lpTrees008 (Nat.le_of_not_lt h') h

theorem hasTree_lt_9140 : ∀ j, j < 9140 → HasTree j := fun j h =>
  if h' : j < 7764 then hasTree_lt_7764 j h'
  else hasTree_of_batch Tame.lpTrees009 (Nat.le_of_not_lt h') h

theorem hasTree_lt_10514 : ∀ j, j < 10514 → HasTree j := fun j h =>
  if h' : j < 9140 then hasTree_lt_9140 j h'
  else hasTree_of_batch Tame.lpTrees010 (Nat.le_of_not_lt h') h

theorem hasTree_lt_11906 : ∀ j, j < 11906 → HasTree j := fun j h =>
  if h' : j < 10514 then hasTree_lt_10514 j h'
  else hasTree_of_batch Tame.lpTrees011 (Nat.le_of_not_lt h') h

theorem hasTree_lt_13137 : ∀ j, j < 13137 → HasTree j := fun j h =>
  if h' : j < 11906 then hasTree_lt_11906 j h'
  else hasTree_of_batch Tame.lpTrees012 (Nat.le_of_not_lt h') h

theorem hasTree_lt_14054 : ∀ j, j < 14054 → HasTree j := fun j h =>
  if h' : j < 13137 then hasTree_lt_13137 j h'
  else hasTree_of_batch Tame.lpTrees013 (Nat.le_of_not_lt h') h

theorem hasTree_lt_15389 : ∀ j, j < 15389 → HasTree j := fun j h =>
  if h' : j < 14054 then hasTree_lt_14054 j h'
  else hasTree_of_batch Tame.lpTrees014 (Nat.le_of_not_lt h') h

theorem hasTree_lt_16801 : ∀ j, j < 16801 → HasTree j := fun j h =>
  if h' : j < 15389 then hasTree_lt_15389 j h'
  else hasTree_of_batch Tame.lpTrees015 (Nat.le_of_not_lt h') h

theorem hasTree_lt_18283 : ∀ j, j < 18283 → HasTree j := fun j h =>
  if h' : j < 16801 then hasTree_lt_16801 j h'
  else hasTree_of_batch Tame.lpTrees016 (Nat.le_of_not_lt h') h

theorem hasTree_lt_19715 : ∀ j, j < 19715 → HasTree j := fun j h =>
  if h' : j < 18283 then hasTree_lt_18283 j h'
  else hasTree_of_batch Tame.lpTrees017 (Nat.le_of_not_lt h') h

/-- Every graph of the archive has a case tree that passes the check. -/
theorem archive_trees : ∀ L ∈ Tame.Archive, ∃ cmds, Tame.treeCheck L cmds = true := by
  intro L hL
  obtain ⟨j, hj, e⟩ := List.getElem_of_mem hL
  have hj' := hj
  rw [Tame.archive_length] at hj'
  exact hasTree_lt_19715 j hj' L (by rw [List.getElem?_eq_getElem hj, e])

/-- `linear_programming_results` for the archive. -/
theorem linearProgrammingResults_archive (K : Flyspeck.P_kcblrqc_ineq_def) :
    LinearProgrammingResults Tame.Archive :=
  lp_results_of_trees K archive_trees

end Kepler.Sample
