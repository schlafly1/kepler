/-
Sample port: the 23 reductions of `ScsArrows` together (`local/JEJTVGB.hl`), from
`main_nonlinear_terminal_v11`.

* `scsArrows`: the structure `ScsArrows`, from the theorems with the names of its fields.
* `lpMainEstimate_of_tm`: the main estimate, with `scsTerminals` and `LFLACKU`.
-/
import KeplerSample.ArrowCut
import KeplerSample.DeformQuad
import KeplerSample.Nwdgkxh
import KeplerSample.Yobimpp
import KeplerSample.Miqmcsn
import KeplerSample.Hijqaha
import KeplerSample.Oehdben
import KeplerSample.HexTerminal
import KeplerSample.Lflacku

namespace Kepler.Sample

/-- The 23 reductions, from the nonlinear inequalities. -/
theorem scsArrows (tm : Flyspeck.P_main_nonlinear_terminal_v11) : ScsArrows where
  OEHDBEN := OEHDBEN tm
  OTMTOTJ1 := OTMTOTJ1
  OTMTOTJ2 := OTMTOTJ2
  OTMTOTJ3 := OTMTOTJ3
  OTMTOTJ4 := OTMTOTJ4
  HIJQAHA := HIJQAHA tm
  CNICGSF1 := CNICGSF1
  CNICGSF2 := CNICGSF2
  CNICGSF3 := CNICGSF3
  CNICGSF4 := CNICGSF4
  CNICGSF5 := CNICGSF5
  FYSSVEV := FYSSVEV
  ARDBZYE := ARDBZYE tm
  AUEAHEH := AUEAHEH
  VQFYMZY := VQFYMZY
  BNAWVNH := BNAWVNH
  RAWZDIB := RAWZDIB
  MFKLVDK := MFKLVDK
  RYPDIXT := RYPDIXT
  NWDGKXH := NWDGKXH tm
  YOBIMPP := YOBIMPP tm
  MIQMCSN := MIQMCSN tm
  BKOSSGE := BKOSSGE

/-- The main estimate, from the nonlinear inequalities. -/
theorem lpMainEstimate_of_tm (tm : Flyspeck.P_main_nonlinear_terminal_v11) : lpMainEstimate :=
  lpMainEstimate_of_terminal tm (scsArrows tm) (scsTerminals tm)

end Kepler.Sample
