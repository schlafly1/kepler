/-
Sample port, stage 31 of `linear_programming_results`: two darts at a node, on the two sides of
an edge (`formal_lp/hypermap/ineqs/lp_ineqs_proofs2.vhl`, section `Crossdiag`:
`crossdiag_fan`).

* `dihV_triangle`: the triangle inequality of the dihedral angles at an edge;
* `dart_azim_dihV`: the angle of a dart of a fully surrounded fan is a dihedral angle;
* `crossdiag_fan` (the inequality `1085358243`).

Flyspeck deletes the edge between the two darts, proves that the result is a fan in which the
angle of the dart is the sum of the two angles (`fan_delete_edge`, `sigma_fan_delete1`,
`azim_dart_sum_delete`, with `azim_sum_sigma_fan` and the lemmas on `set_of_edge`), and bounds
the angle in that fan.  Here the sum of the two angles is bounded below with the triangle
inequality of angles, and those lemmas are not ported.  Flyspeck states `crossdiag_fan` for a
face with three darts, which is not used.  `crossdiag_list` is the same statement for the darts
of a list, with definitions that are not ported yet.
-/
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import KeplerSample.LpIneq104

namespace Kepler.Sample
open Set Function Real

/-- The triangle inequality of the dihedral angles at an edge. -/
theorem dihV_triangle (a b c e : Space) : dihV 0 a b e ≤ dihV 0 a b c + dihV 0 a c e := by
  simp only [dihV, arcV, sub_zero]
  exact InnerProductGeometry.angle_le_angle_add_angle _ _ _

variable {V : Set Space} {E : Set (Set Space)}

/-- The angle of a dart of a fully surrounded fan is a dihedral angle. -/
theorem dart_azim_dihV (h : lpFan V E) {w x : Space} (hd : (w, x) ∈ dartsOfHyp E V) :
    azimDart V E (w, x) = dihV 0 w x (azimCycle (EE w E) 0 w x) ∧
      (w, azimCycle (EE w E) 0 w x) ∈ dart1OfFan E := by
  obtain ⟨hx, -, hA, -⟩ := dart_facts h.1 h.2.1 hd
  have hlt := h.2.1 (w, x) (by rw [dartOfFan_eq h.1]; exact hd)
  have hm : azimCycle (EE w E) 0 w x ∈ EE w E :=
    (azimCycle_bijOn (fan_cyclicAt h.1 w)).mapsTo hx
  rw [hA] at hlt ⊢
  exact ⟨azim_eq_dihV (fan_dart1_nc h.1 (show (w, x) ∈ dart1OfFan E from hx))
    (fan_dart1_nc h.1 (show (w, azimCycle (EE w E) 0 w x) ∈ dart1OfFan E from hm)) hlt.le, hm⟩

/-- `crossdiag_fan`. -/
theorem crossdiag_fan (i : Flyspeck.r_1085358243) (h : lpFan V E) {d d2 d' : Space × Space}
    (hd : d ∈ dartsOfHyp E V) (hd2 : d2 = fFan V E ((hypermapOfFan V E).edgeMap d))
    (hd' : d' = fInvFan V E d) (hdiag : yeFan d ≤ yeFan (d'.1, d2.2))
    (lo : Flyspeck.sqrt8 ≤ yeFan d) (hi : yeFan d ≤ 3) (b5 : y5Fan V E d ≤ 252 / 100)
    (b6 : y6Fan d2 ≤ 252 / 100) :
    azimDart V E d + azimDart V E d2 - 1903 / 1000 - 4 / 10 * (y1Fan d - 2) +
      49688 / 100000 * (y2Fan d2 + y3Fan V E d + y5Fan V E d + y6Fan d2 - 8) -
      (y4Fan V E d' - Flyspeck.sqrt8) ≥ 0 := by
  obtain ⟨w, w'⟩ := d
  obtain ⟨hdart, hedge, -, -⟩ := fan_elms h.1
  have ye : ∀ p q : Space, yeFan (p, q) = dist p q := fun _ _ => rfl
  -- the dart before
  obtain ⟨ei, him, -⟩ := fInvFan_eq h.1 h.2.1 hd
  obtain ⟨a, ha⟩ : ∃ a, a = azimCycle (EE w E) 0 w w' := ⟨_, rfl⟩
  rw [← ha] at ei him
  rw [ei] at hd'
  subst hd'
  -- the dart on the other side of the edge
  have hrev : (w', w) ∈ dartsOfHyp E V := by
    have h2 := (hypermapOfFan V E).edge_permutes.mem (x := (w, w')) (by rw [hdart]; exact hd)
    rw [hdart, hedge, ee_dart hd] at h2
    exact h2
  have ee : (hypermapOfFan V E).edgeMap (w, w') = (w', w) := by rw [hedge, ee_dart hd]
  rw [ee] at hd2
  obtain ⟨v, hv⟩ : ∃ v, v = (fFan V E (w', w)).2 := ⟨_, rfl⟩
  have hf : fFan V E (w', w) = (w, v) := Prod.ext (fFan_fst h hrev) hv.symm
  rw [hf] at hd2
  subst hd2
  have hwv : (w, v) ∈ dartsOfHyp E V := by
    rw [← hf]
    exact fFan_mem h.1 hrev
  obtain ⟨ev, -, -⟩ := fInvFan_eq h.1 h.2.1 hwv
  have hcyc : azimCycle (EE w E) 0 w v = w' := by
    have e2 : fInvFan V E (w, v) = (w', w) := by rw [← hf, fInv_fFan]
    exact (Prod.mk.inj (ev.symm.trans e2)).1
  -- the angles
  obtain ⟨A1, m1⟩ := dart_azim_dihV h hd
  obtain ⟨A2, m2⟩ := dart_azim_dihV h hwv
  rw [← ha] at A1 m1
  rw [hcyc] at A2
  have nv : ¬ Collinear ℝ {0, w, v} :=
    fan_dart1_nc h.1 (show (w, v) ∈ dart1OfFan E from (dart_edge h.1 h.2.1 hwv).1)
  have na : ¬ Collinear ℝ {0, w, a} := fan_dart1_nc h.1 m1
  have T := dihV_triangle w v w' a
  have D := dihV_eq_dih_y_nc nv na
  -- the values
  have a4 : y4Fan V E (a, w) = dist w w' := by
    unfold y4Fan
    rw [← ei, fFan_fInv]
    rfl
  have a3 : y3Fan V E (w, w') = ‖a‖ := by
    unfold y3Fan
    rw [ei]
  have a5 : y5Fan V E (w, w') = dist w a := by
    unfold y5Fan
    rw [ei, ye, dist_comm]
  have a1 : y1Fan (w, w') = ‖w‖ := rfl
  have a2 : y2Fan (w, v) = ‖v‖ := rfl
  have a6 : y6Fan (w, v) = dist w v := rfl
  have ad : yeFan ((a, w).1, (w, v).2) = dist v a := by
    rw [ye]
    exact dist_comm _ _
  rw [ye] at lo hi hdiag
  rw [ad] at hdiag
  rw [a5] at b5
  rw [a6] at b6
  rw [A1, A2, a1, a2, a3, a4, a5, a6]
  -- the bounds
  have k : (252 : ℝ) / 100 ≤ 63 / 25 := by norm_num
  have nw := norm_bounds h.2.2.2.1 (dart_V h hd).1
  have nvv := norm_bounds h.2.2.2.1 (dart_V h hwv).2
  have naa := norm_bounds h.2.2.2.1 (dart_V h him).1
  have cw : 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 63 / 25 := ⟨nw.1, nw.2.trans k⟩
  have cv : 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 63 / 25 := ⟨nvv.1, nvv.2.trans k⟩
  have ca : 2 ≤ ‖a‖ ∧ ‖a‖ ≤ 63 / 25 := ⟨naa.1, naa.2.trans k⟩
  have l5 := ye_lo h him
  rw [ye, dist_comm] at l5
  have l6 := ye_lo h hwv
  rw [ye] at l6
  obtain ⟨r, hr⟩ : ∃ r, r = min (dist v a) 3 := ⟨_, rfl⟩
  have r1 : r ≤ dist v a := by
    rw [hr]
    exact min_le_left _ _
  have r2 : r ≤ 3 := by
    rw [hr]
    exact min_le_right _ _
  have r3 : dist w w' ≤ r := by
    rw [hr]
    exact le_min hdiag hi
  have s8 := sqrt8_lo
  have Dn := delta_y_nonneg4 0 w v a
  rw [dist_zero_right, dist_zero_right, dist_zero_right] at Dn
  have mono := dih_y_mono_le4 (y1 := ‖w‖) (y2 := ‖v‖) (y3 := ‖a‖) (y5 := dist w a)
    (y6 := dist w v) (a := r) (b := dist v a) (by linarith) r1 (ups_x_pos_of_nc nv)
    (ups_x_pos_of_nc na)
    (delta_y_pos_apex cw cv ca ⟨by linarith, r2⟩ ⟨l5, by linarith⟩ ⟨l6, by linarith⟩) Dn
  have key := i ‖w‖ ‖v‖ ‖a‖ r (dist w a) (dist w v)
  simp only [Flyspeck.ineq, Flyspeck.apex_sup_flat] at key
  have q := key cw cv ca ⟨lo.trans r3, r2⟩ ⟨l5, b5.trans k⟩ ⟨l6, b6.trans k⟩
  linarith

end Kepler.Sample
