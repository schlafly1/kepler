/-
The case trees of the graphs 9140 to 10513 of the archive pass the check.
Written by `scripts/lp_pack.py`; the trees are in `data/lp_trees.tar.xz`.
-/
import KeplerTame.LpTreeText

namespace Tame

theorem lpTrees010 :
    batchCheck 9140 1374 (include_str "../../../data/lp_trees/b010.txt") = true := by
  native_decide

end Tame
