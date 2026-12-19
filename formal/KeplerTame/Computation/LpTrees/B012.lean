/-
The case trees of the graphs 11906 to 13136 of the archive pass the check.
Written by `scripts/lp_pack.py`; the trees are in `data/lp_trees.tar.xz`.
-/
import KeplerTame.LpTreeText

namespace Tame

theorem lpTrees012 :
    batchCheck 11906 1231 (include_str "../../../data/lp_trees/b012.txt") = true := by
  native_decide

end Tame
