/-
The case trees of the graphs 13137 to 14053 of the archive pass the check.
Written by `scripts/lp_pack.py`; the trees are in `data/lp_trees.tar.xz`.
-/
import KeplerTame.LpTreeText

namespace Tame

theorem lpTrees013 :
    batchCheck 13137 917 (include_str "../../../data/lp_trees/b013.txt") = true := by
  native_decide

end Tame
