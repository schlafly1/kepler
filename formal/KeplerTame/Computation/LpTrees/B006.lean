/-
The case trees of the graphs 3700 to 4928 of the archive pass the check.
Written by `scripts/lp_pack.py`; the trees are in `data/lp_trees.tar.xz`.
-/
import KeplerTame.LpTreeText

namespace Tame

theorem lpTrees006 :
    batchCheck 3700 1229 (include_str "../../../data/lp_trees/b006.txt") = true := by
  native_decide

end Tame
