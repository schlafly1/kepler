/-
The case trees of the graphs 18283 to 19714 of the archive pass the check.
Written by `scripts/lp_pack.py`; the trees are in `data/lp_trees.tar.xz`.
-/
import KeplerTame.LpTreeText

namespace Tame

theorem lpTrees017 :
    batchCheck 18283 1432 (include_str "../../../data/lp_trees/b017.txt") = true := by
  native_decide

end Tame
