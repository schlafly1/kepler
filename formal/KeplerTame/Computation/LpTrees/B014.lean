/-
The case trees of the graphs 14054 to 15388 of the archive pass the check.
Written by `scripts/lp_pack.py`; the trees are in `data/lp_trees.tar.xz`.
-/
import KeplerTame.LpTreeText

namespace Tame

theorem lpTrees014 :
    batchCheck 14054 1335 (include_str "../../../data/lp_trees/b014.txt") = true := by
  native_decide

end Tame
