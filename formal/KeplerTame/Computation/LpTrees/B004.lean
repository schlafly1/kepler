/-
The case trees of the graphs 1151 to 2359 of the archive pass the check.
Written by `scripts/lp_pack.py`; the trees are in `data/lp_trees.tar.xz`.
-/
import KeplerTame.LpTreeText

namespace Tame

theorem lpTrees004 :
    batchCheck 1151 1209 (include_str "../../../data/lp_trees/b004.txt") = true := by
  native_decide

end Tame
