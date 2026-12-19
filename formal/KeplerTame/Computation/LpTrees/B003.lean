/-
The case trees of the graphs 686 to 1150 of the archive pass the check.
Written by `scripts/lp_pack.py`; the trees are in `data/lp_trees.tar.xz`.
-/
import KeplerTame.LpTreeText

namespace Tame

theorem lpTrees003 :
    batchCheck 686 465 (include_str "../../../data/lp_trees/b003.txt") = true := by
  native_decide

end Tame
