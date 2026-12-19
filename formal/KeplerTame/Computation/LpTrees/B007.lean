/-
The case trees of the graphs 4929 to 6378 of the archive pass the check.
Written by `scripts/lp_pack.py`; the trees are in `data/lp_trees.tar.xz`.
-/
import KeplerTame.LpTreeText

namespace Tame

theorem lpTrees007 :
    batchCheck 4929 1450 (include_str "../../../data/lp_trees/b007.txt") = true := by
  native_decide

end Tame
