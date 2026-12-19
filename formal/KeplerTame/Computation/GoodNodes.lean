/-
Every graph of the archive passes the check of `good_list_nodes`.  The check runs as compiled
code (`native_decide`).  Flyspeck checks, for each graph, the equation
`2 * (elements + faces) = darts + 4` and derives `good_list_nodes` from the planarity of the fan
(`contravening_lp_cond_alt`); here the nodes are checked directly.
-/
import KeplerTame.GoodNodes

namespace Tame

theorem archive_goodNodesB : Archive.all goodNodesB = true := by native_decide

end Tame
