/-
The number of graphs of the archive.  Written by `scripts/lp_pack.py`.
-/
import KeplerTame.Archive

namespace Tame

theorem archive_length : Archive.length = 19715 := by native_decide

end Tame
