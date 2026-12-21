/-
The first half of the main statement, stage 52: the estimates of the model at a critical
edge, and the cell cluster inequality (Flyspeck `real_model_v11`, `OXLZLEZ` in
`packing/OXLZLEZ3.hl`).

* `LeafEnum.cc_realModel`: the 33 clauses of `Oxl.RealModel` for the data `LeafEnum.cc`.
* `edgeModel`: `EdgeModel_concl`.
* `OXLZLEZ`: `OXLZLEZ_concl`, the cell cluster inequality, from the nonlinear inequalities.
* `kepler_conjecture_of_nonlinear`: the Kepler conjecture, from the nonlinear inequalities
  and the classification of tame graphs.
-/
import KeplerSample.Ox3q1hEdge
import KeplerSample.SumGamma
import KeplerSample.Tskajxy2

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

namespace LeafEnum

variable {V : Set Space} {u v : Space} {n : ℕ} {f : ℕ → Space}

/-- `real_model_v11`. -/
theorem cc_realModel (E : LeafEnum V u v n f) (H : Flyspeck.P_pack_nonlinear_non_ox3q1h)
    (Hox : Flyspeck.P_ox3q1h) (hP : Packing V) (hS : Saturated V)
    (hlo : Flyspeck.hminus ≤ hl [u, v]) (hhi : hl [u, v] ≤ Flyspeck.hplus) :
    Oxl.RealModel E.cc where
  per_azim := E.cc_per_azim
  per_gg := E.cc_per_gg
  per_gg3a := E.cc_per_gg3a
  per_gg3b := E.cc_per_gg3b
  gckb := E.cc_gckb H hP hS hlo hhi
  azim_c4 := E.cc_azim_c4 H hP hS hlo hhi
  sum_azim := E.cc_sum_azim hP hS
  ox3q1h := E.cc_ox3q1h Hox hP hS hlo hhi
  gamma_qu := E.cc_gamma_qu H hP hS hlo hhi
  fhbv2 := E.cc_fhbv2 H hP hS hlo hhi
  fhbv2' := E.cc_fhbv2' H hP hS hlo hhi
  quqy := E.cc_quqy H hP hS hlo hhi
  quqy' := E.cc_quqy' H hP hS hlo hhi
  ztg4 := E.cc_ztg4 H hP hS hlo hhi
  azim1 := E.cc_azim1 H hP hS hlo hhi
  gaz4 := E.cc_gaz4 H hP hS hlo hhi
  gaz6 := E.cc_gaz6 H hP hS hlo hhi
  gamma_qx := E.cc_gamma_qx H hP hS hlo hhi
  g_qxd := E.cc_g_qxd H hP hS hlo hhi
  gamma10 := E.cc_gamma10 H hP hS hlo hhi
  gamma11 := E.cc_gamma11 H hP hS hlo hhi
  gamma8 := E.cc_gamma8 H hP hS hlo hhi
  gamma8b := E.cc_gamma8b H hP hS hlo hhi
  gaz9 := E.cc_gaz9 H hP hS hlo hhi
  azim2 := E.cc_azim2 H hP hS hlo hhi
  cell23 := E.cc_cell23 H hP hS hhi
  g3a_nonneg := E.cc_g3a_nonneg H hP hS
  g3b_nonneg := E.cc_g3b_nonneg H hP hS
  cell3_008 := E.cc_cell3_008 H hP hS hlo hhi
  pema := E.cc_pema H hP hS hlo hhi
  pemb := E.cc_pemb H hP hS hlo hhi
  tew := E.cc_tew H hP hS hlo hhi
  txq := E.cc_txq H hP hS hlo hhi

end LeafEnum

/-- The estimates of the model at a critical edge. -/
theorem edgeModel : EdgeModel_concl := fun H Hox _ hP hS _ _ _ _ E hlo hhi =>
  ⟨E.cc_realModel H Hox hP hS hlo hhi, E.cc_eta_small H hP hlo⟩

/-- `OXLZLEZ`: the cell cluster inequality. -/
theorem OXLZLEZ : OXLZLEZ_concl := OXLZLEZ_of_edgeModel edgeModel

/-- The Kepler conjecture, from the nonlinear inequalities and the classification of tame
graphs.  Every statement of the packing chapter is proved. -/
theorem kepler_conjecture_of_nonlinear (h : Flyspeck.TheNonlinearInequalities)
    (hclass : Tame.TameClassification) : KeplerConjecture :=
  kepler_conjecture_of_two h hclass OXLZLEZ TSKAJXY

end Kepler.Sample
