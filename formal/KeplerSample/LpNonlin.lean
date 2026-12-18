/-
Sample port, stage 5 of `linear_programming_results`: the variables of a dart as the functions
of the nonlinear inequalities (`formal_lp/hypermap/ineqs/lp_ineqs_proofs.vhl`, section
`Nonlinear`: subsections `V`, `Y` and `Dart`).

* `Hypermap.face_inv`, `fFan_fInv`: the face map after its inverse;
* `rhoFan_eq_rho` (`rho_fan_eq_rho`);
* `ys_eq`: the lengths at a dart `(v, w)`, with the node `azimCycle (EE v E) 0 v w` (Flyspeck's
  `sigma_fan (vec 0) V E v w`) before `v` in the face;
* `fInvFan_two` (`inverse_f_fan_pair_ext_power2`);
* `azim_fan_eq_dih_y`, `rhazim_fan_eq_rhazim`, `fan_delta_y_nonneg` (`delta_y_not_neg`).
-/
import KeplerSample.LpFace
import KeplerSample.DihY

namespace Kepler.Sample
open Set Function Real

/-- The face map after its inverse. -/
theorem Hypermap.face_inv {α : Type*} [Nonempty α] (H : Hypermap α) (d : α) :
    H.faceMap (inverseFn H.faceMap d) = d := by
  obtain ⟨z, hz⟩ := H.face_permutes.2.2 d
  exact Classical.epsilon_spec (p := fun x => H.faceMap x = d) ⟨z, hz⟩

variable {V : Set Space} {E : Set (Set Space)}

theorem fFan_fInv (d : Space × Space) : fFan V E (fInvFan V E d) = d :=
  Hypermap.face_inv _ d

/-- `rho_fan_eq_rho`. -/
theorem rhoFan_eq_rho (hsub : V ⊆ ballAnnulus) {v : Space} (hv : v ∈ V) :
    rhoFan v = Flyspeck.rho ‖v‖ := by
  rw [rho_lmfun (norm_bounds hsub hv).2]
  exact abs_of_nonneg (rho_pos hsub hv)

/-- `ys_eq`. -/
theorem ys_eq (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {v w : Space}
    (hd : (v, w) ∈ dartsOfHyp E V) :
    y1Fan (v, w) = ‖v‖ ∧ y2Fan (v, w) = ‖w‖ ∧
      y3Fan V E (v, w) = ‖azimCycle (EE v E) 0 v w‖ ∧
      y4'Fan V E (v, w) = dist w (azimCycle (EE v E) 0 v w) ∧
      y5Fan V E (v, w) = dist v (azimCycle (EE v E) 0 v w) ∧ y6Fan (v, w) = dist v w := by
  have e := (fInvFan_eq hfan hfs hd).1
  refine ⟨rfl, rfl, ?_, ?_, ?_, rfl⟩
  · unfold y3Fan
    rw [e]
  · unfold y4'Fan
    rw [e]
  · unfold y5Fan yeFan
    rw [e, dist_comm]

/-- `inverse_f_fan_pair_ext_power2`. -/
theorem fInvFan_two (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {v w : Space}
    (hd : (v, w) ∈ dartsOfHyp E V) :
    fInvFan V E (fInvFan V E (v, w)) =
      (azimCycle (EE (azimCycle (EE v E) 0 v w) E) 0 (azimCycle (EE v E) 0 v w) v,
        azimCycle (EE v E) 0 v w) := by
  obtain ⟨e, hm, -⟩ := fInvFan_eq hfan hfs hd
  rw [e, (fInvFan_eq hfan hfs hm).1]

section dart
variable {d : Space × Space}

/-- `azim_fan_eq_dih_y`. -/
theorem azim_fan_eq_dih_y (h : lpFan V E) (hd : d ∈ dartsOfHyp E V) :
    azimDart V E d = Flyspeck.dih_y (y1Fan d) (y2Fan d) (y3Fan V E d) (y4'Fan V E d)
      (y5Fan V E d) (y6Fan d) := by
  obtain ⟨v, w⟩ := d
  obtain ⟨e, hm, -⟩ := fInvFan_eq h.1 h.2.1 hd
  have hrp : ffOfHyp 0 V E (azimCycle (EE v E) 0 v w, v) = (v, w) := by
    rw [← (fan_elms h.1).2.2.2, ← e]
    exact fFan_fInv (v, w)
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ys_eq h.1 h.2.1 hd
  rw [azimDart_dih_y h.1 h.2.1 hm hrp, e1, e2, e3, e4, e5, e6]

/-- `rhazim_fan_eq_rhazim`. -/
theorem rhazim_fan_eq_rhazim (h : lpFan V E) (hd : d ∈ dartsOfHyp E V) :
    rhazimFan V E d = Flyspeck.rhazim (y1Fan d) (y2Fan d) (y3Fan V E d) (y4'Fan V E d)
      (y5Fan V E d) (y6Fan d) := by
  unfold Flyspeck.rhazim
  rw [← azim_fan_eq_dih_y h hd, rhazim_eq, rhoFan_eq_rho h.2.2.2.1 (dart_V h hd).1]
  rfl

/-- `delta_y_not_neg`. -/
theorem fan_delta_y_nonneg (h : lpFan V E) (hd : d ∈ dartsOfHyp E V) :
    0 ≤ Flyspeck.delta_y (y1Fan d) (y2Fan d) (y3Fan V E d) (y4'Fan V E d) (y5Fan V E d)
      (y6Fan d) := by
  obtain ⟨v, w⟩ := d
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ys_eq h.1 h.2.1 hd
  have e := delta_x_triple v w (azimCycle (EE v E) 0 v w)
  simp only [pow_two] at e
  unfold Flyspeck.delta_y
  rw [Flyspeck.Derive.delta_x_eq, e1, e2, e3, e4, e5, e6, e]
  nlinarith [mul_self_nonneg (triple v w (azimCycle (EE v E) 0 v w))]

end dart

end Kepler.Sample
