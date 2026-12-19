/-
The case trees of the graphs 0 to 2 of the archive pass the check.
Written by `scripts/lp_pack.py`; the trees are in `data/lp_trees.tar.xz`.
-/
import KeplerTame.LpTreeText

namespace Tame

theorem lpTrees000 :
    batchCheck 0 3 (include_str "../../../data/lp_trees/b000.txt") = true := by
  native_decide

end Tame
