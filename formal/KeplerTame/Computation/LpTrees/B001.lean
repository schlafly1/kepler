/-
The case trees of the graphs 3 to 421 of the archive pass the check.
Written by `scripts/lp_pack.py`; the trees are in `data/lp_trees.tar.xz`.
-/
import KeplerTame.LpTreeText

namespace Tame

theorem lpTrees001 :
    batchCheck 3 419 (include_str "../../../data/lp_trees/b001.txt") = true := by
  native_decide

end Tame
