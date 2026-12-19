/-
The case trees of the graphs 6379 to 7763 of the archive pass the check.
Written by `scripts/lp_pack.py`; the trees are in `data/lp_trees.tar.xz`.
-/
import KeplerTame.LpTreeText

namespace Tame

theorem lpTrees008 :
    batchCheck 6379 1385 (include_str "../../../data/lp_trees/b008.txt") = true := by
  native_decide

end Tame
