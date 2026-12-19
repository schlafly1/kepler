/-
The case trees of the graphs 10514 to 11905 of the archive pass the check.
Written by `scripts/lp_pack.py`; the trees are in `data/lp_trees.tar.xz`.
-/
import KeplerTame.LpTreeText

namespace Tame

theorem lpTrees011 :
    batchCheck 10514 1392 (include_str "../../../data/lp_trees/b011.txt") = true := by
  native_decide

end Tame
