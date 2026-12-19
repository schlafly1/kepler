/-
The case trees of the graphs 7764 to 9139 of the archive pass the check.
Written by `scripts/lp_pack.py`; the trees are in `data/lp_trees.tar.xz`.
-/
import KeplerTame.LpTreeText

namespace Tame

theorem lpTrees009 :
    batchCheck 7764 1376 (include_str "../../../data/lp_trees/b009.txt") = true := by
  native_decide

end Tame
