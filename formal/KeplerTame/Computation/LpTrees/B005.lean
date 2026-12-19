/-
The case trees of the graphs 2360 to 3699 of the archive pass the check.
Written by `scripts/lp_pack.py`; the trees are in `data/lp_trees.tar.xz`.
-/
import KeplerTame.LpTreeText

namespace Tame

theorem lpTrees005 :
    batchCheck 2360 1340 (include_str "../../../data/lp_trees/b005.txt") = true := by
  native_decide

end Tame
