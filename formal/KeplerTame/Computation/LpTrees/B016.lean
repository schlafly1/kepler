/-
The case trees of the graphs 16801 to 18282 of the archive pass the check.
Written by `scripts/lp_pack.py`; the trees are in `data/lp_trees.tar.xz`.
-/
import KeplerTame.LpTreeText

namespace Tame

theorem lpTrees016 :
    batchCheck 16801 1482 (include_str "../../../data/lp_trees/b016.txt") = true := by
  native_decide

end Tame
