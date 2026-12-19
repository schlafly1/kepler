/-
The case trees of the graphs 15389 to 16800 of the archive pass the check.
Written by `scripts/lp_pack.py`; the trees are in `data/lp_trees.tar.xz`.
-/
import KeplerTame.LpTreeText

namespace Tame

theorem lpTrees015 :
    batchCheck 15389 1412 (include_str "../../../data/lp_trees/b015.txt") = true := by
  native_decide

end Tame
