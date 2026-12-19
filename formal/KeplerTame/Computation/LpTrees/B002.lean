/-
The case trees of the graphs 422 to 685 of the archive pass the check.
Written by `scripts/lp_pack.py`; the trees are in `data/lp_trees.tar.xz`.
-/
import KeplerTame.LpTreeText

namespace Tame

theorem lpTrees002 :
    batchCheck 422 264 (include_str "../../../data/lp_trees/b002.txt") = true := by
  native_decide

end Tame
