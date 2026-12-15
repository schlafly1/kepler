/-
Every graph of the archive is a good list.  Flyspeck: `good_list_archive`
(`tame/good_list_archive.hl`).  The check runs as compiled code (`native_decide`).
-/
import KeplerTame.GoodList

namespace Tame

theorem archive_goodListB : Archive.all goodListB = true := by native_decide

end Tame
