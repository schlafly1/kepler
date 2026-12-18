/-
Sample port, stage 3 of `linear_programming_results`: the bounds of the variables of the linear
programs at a node and at a dart (`formal_lp/hypermap/ineqs/lp_ineqs_proofs.vhl`, sections `V`,
`Dart`, `StdDart`, `DartMore` and `Node`).

The inverse of the face map of a hypermap is `e ∘ n`, so that for a dart `(v, w)` of a fully
surrounded fan `fInvFan V E (v, w) = (azimCycle (EE v E) 0 v w, v)`.  The variables `y3Fan`,
`y4Fan`, ..., `azim2Fan`, ... are the variables `y1Fan`, `yeFan`, `azimDart`, `rhazimFan` at the
darts `fFan V E d`, `fInvFan V E d` and `fInvFan V E (fInvFan V E d)`: the bounds are stated
for a dart, with `fFan_mem` and `fInvFan_mem`.

* `Hypermap.inv_face`, `fFan_mem`, `fInvFan_eq`, `fInvFan_mem`;
* `ln_def`, `rho_def`, `ln_lo`, `ln_hi`, `rho_lo`, `rho_hi`;
* `azim_lo`, `azim_hi`, `rhazim_lo`, `rhazim_hi`, `ye_lo`, `y1_lo`, `y1_hi`, `y2_lo`, `y2_hi`,
  `y4'_lo`, `ye_hi_std`, `RHA`, `RHB`, `RHBLO`, `RHBHI`;
* `azim_sum`, `rhazim_sum`.
-/
import KeplerSample.LpCond

namespace Kepler.Sample
open Set Function Real

/-- The inverse of the face map is `e ∘ n`. -/
theorem Hypermap.inv_face {α : Type*} [Nonempty α] (H : Hypermap α) (d : α) :
    inverseFn H.faceMap d = H.edgeMap (H.nodeMap d) := by
  obtain ⟨z, hz⟩ := H.face_permutes.2.2 d
  have h1 : H.edgeMap (H.nodeMap d) = z := by
    rw [← hz]
    exact congrFun H.comp_eq z
  have h2 : H.faceMap (inverseFn H.faceMap d) = d :=
    Classical.epsilon_spec (p := fun x => H.faceMap x = d) ⟨z, hz⟩
  rw [h1]
  exact H.face_permutes.2.1 (h2.trans hz.symm)

variable {V : Set Space} {E : Set (Set Space)}

theorem fFan_mem (hfan : FAN 0 V E) {d : Space × Space} (hd : d ∈ dartsOfHyp E V) :
    fFan V E d ∈ dartsOfHyp E V := by
  have := (hypermapOfFan V E).face_permutes.mem (x := d) (by rw [(fan_elms hfan).1]; exact hd)
  rwa [(fan_elms hfan).1] at this

/-- `INVERSE_F_FAN_PAIR_EXT_EXPLICIT`. -/
theorem fInvFan_eq (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {v w : Space}
    (hd : (v, w) ∈ dartsOfHyp E V) :
    fInvFan V E (v, w) = (azimCycle (EE v E) 0 v w, v) ∧
      (azimCycle (EE v E) 0 v w, v) ∈ dartsOfHyp E V ∧ azimCycle (EE v E) 0 v w ≠ w := by
  obtain ⟨hdart, hedge, -, -⟩ := fan_elms hfan
  have h1 := fan_node_iter hfan hfs hd 1
  simp only [iterate_one] at h1
  have e : fInvFan V E (v, w) = (azimCycle (EE v E) 0 v w, v) := by
    unfold fInvFan fFan
    rw [Hypermap.inv_face, h1.1, hedge, ee_dart h1.2]
  have h2 := (hypermapOfFan V E).edge_permutes.mem
    (x := (v, azimCycle (EE v E) 0 v w)) (by rw [hdart]; exact h1.2)
  rw [hdart, hedge, ee_dart h1.2] at h2
  have h3 := dart_facts hfan hfs hd
  exact ⟨e, h2, (azimCycle_spec (fan_cyclicAt hfan v) h3.1 h3.2.1).1⟩

theorem fInvFan_mem (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {d : Space × Space}
    (hd : d ∈ dartsOfHyp E V) : fInvFan V E d ∈ dartsOfHyp E V := by
  obtain ⟨v, w⟩ := d
  rw [(fInvFan_eq hfan hfs hd).1]
  exact (fInvFan_eq hfan hfs hd).2.1

/-! ### Nodes -/

theorem norm_bounds (hsub : V ⊆ ballAnnulus) {v : Space} (hv : v ∈ V) :
    2 ≤ ‖v‖ ∧ ‖v‖ ≤ 252 / 100 := by
  have h := annulus_bounds hsub hv
  rw [dist_zero_right] at h
  refine ⟨h.1, ?_⟩
  have := h.2
  norm_num at this ⊢
  exact this

theorem const1_pos : 0 < sol0 / π := div_pos sol0_pos pi_pos

/-- `ln_def`. -/
theorem ln_def (hsub : V ⊆ ballAnnulus) {v : Space} (hv : v ∈ V) :
    lnFan v = (252 / 100 - ynFan v) / (52 / 100) :=
  lmfun_annulus (norm_bounds hsub hv).2

/-- `yn_lo`. -/
theorem yn_lo (hsub : V ⊆ ballAnnulus) {v : Space} (hv : v ∈ V) : 2 ≤ ynFan v :=
  (norm_bounds hsub hv).1

/-- `yn_hi`. -/
theorem yn_hi (hsub : V ⊆ ballAnnulus) {v : Space} (hv : v ∈ V) : ynFan v ≤ 252 / 100 :=
  (norm_bounds hsub hv).2

/-- `ln_lo`. -/
theorem ln_lo (hsub : V ⊆ ballAnnulus) {v : Space} (hv : v ∈ V) : 0 ≤ lnFan v := by
  rw [ln_def hsub hv]
  exact div_nonneg (by linarith [yn_hi hsub hv]) (by norm_num)

/-- `ln_hi`. -/
theorem ln_hi (hsub : V ⊆ ballAnnulus) {v : Space} (hv : v ∈ V) : lnFan v ≤ 1 := by
  rw [ln_def hsub hv, div_le_one (by norm_num)]
  linarith [yn_lo hsub hv]

/-- `rho_pos`. -/
theorem rho_pos (hsub : V ⊆ ballAnnulus) {v : Space} (hv : v ∈ V) :
    0 ≤ 1 + sol0 / π * (1 - lnFan v) := by
  have := mul_nonneg const1_pos.le (sub_nonneg.2 (ln_hi hsub hv))
  linarith

/-- `rho_def`. -/
theorem rho_def (hsub : V ⊆ ballAnnulus) {v : Space} (hv : v ∈ V) :
    rhoFan v = 1 + sol0 / π - lnFan v * (sol0 / π) := by
  unfold rhoFan
  rw [abs_of_nonneg (rho_pos hsub hv)]
  ring

/-- `rho_lo`. -/
theorem rho_lo (hsub : V ⊆ ballAnnulus) {v : Space} (hv : v ∈ V) : 1 ≤ rhoFan v := by
  unfold rhoFan
  rw [abs_of_nonneg (rho_pos hsub hv)]
  have := mul_nonneg const1_pos.le (sub_nonneg.2 (ln_hi hsub hv))
  linarith

/-- `rho_hi`. -/
theorem rho_hi (hsub : V ⊆ ballAnnulus) {v : Space} (hv : v ∈ V) :
    rhoFan v ≤ 1 + sol0 / π := by
  rw [rho_def hsub hv]
  have := mul_nonneg (ln_lo hsub hv) const1_pos.le
  linarith

/-- `rho218`. -/
noncomputable def rho218 : ℝ :=
  1 + sol0 / π - (252 / 100 - 218 / 100) / (52 / 100) * (sol0 / π)

/-! ### Darts -/

theorem rhazim_eq (d : Space × Space) : rhazimFan V E d = rhoFan d.1 * azimDart V E d := rfl

/-- `y3_def`. -/
theorem y3_def (d : Space × Space) : y3Fan V E d = y1Fan (fInvFan V E d) := rfl

/-- `y7_def`. -/
theorem y7_def (d : Space × Space) : y7Fan V E d = y1Fan (fInvFan V E (fInvFan V E d)) := rfl

/-- `y8_def`. -/
theorem y8_def (d : Space × Space) : y8Fan V E d = yeFan (fInvFan V E (fInvFan V E d)) := rfl

section dart
variable {d : Space × Space}

theorem fan_dart_ne (h : lpFan V E) (hd : d ∈ dartsOfHyp E V) : d.1 ≠ d.2 := by
  obtain ⟨v, w⟩ := d
  intro e
  have e' : v = w := e
  subst e'
  have h3 := (fan_cyclicAt h.1 v).2.1 v (dart_facts h.1 h.2.1 hd).1
  exact h3 (by simp [collinear_pair])

/-- `azim_lo`. -/
theorem azim_lo (h : lpFan V E) (hd : d ∈ dartsOfHyp E V) : 0 ≤ azimDart V E d := by
  obtain ⟨v, w⟩ := d
  rw [(dart_facts h.1 h.2.1 hd).2.2.1]
  exact azim_nonneg _ _ _ _

/-- `azim_hi`. -/
theorem azim_hi (h : lpFan V E) (hd : d ∈ dartsOfHyp E V) : azimDart V E d ≤ π :=
  (h.2.1 d (by rw [dartOfFan_eq h.1]; exact hd)).le

/-- `rhazim_lo`. -/
theorem rhazim_lo (h : lpFan V E) (hd : d ∈ dartsOfHyp E V) : 0 ≤ rhazimFan V E d :=
  mul_nonneg (abs_nonneg _) (azim_lo h hd)

theorem dart_V (h : lpFan V E) (hd : d ∈ dartsOfHyp E V) : d.1 ∈ V ∧ d.2 ∈ V := by
  obtain ⟨v, w⟩ := d
  exact fan_dart_mem h.1 h.2.1 hd

/-- `rhazim_hi`. -/
theorem rhazim_hi (h : lpFan V E) (hd : d ∈ dartsOfHyp E V) :
    rhazimFan V E d ≤ π + sol0 := by
  have hv := (dart_V h hd).1
  have h1 : rhoFan d.1 * azimDart V E d ≤ (1 + sol0 / π) * π :=
    mul_le_mul (rho_hi h.2.2.2.1 hv) (azim_hi h hd) (azim_lo h hd)
      (by linarith [const1_pos])
  have h2 : (1 + sol0 / π) * π = π + sol0 := by
    field_simp
  rw [rhazim_eq]
  linarith

/-- `ye_lo`. -/
theorem ye_lo (h : lpFan V E) (hd : d ∈ dartsOfHyp E V) : 2 ≤ yeFan d :=
  h.2.2.2.2 d.1 (dart_V h hd).1 d.2 (dart_V h hd).2 (fan_dart_ne h hd)

/-- `y1_lo`. -/
theorem y1_lo (h : lpFan V E) (hd : d ∈ dartsOfHyp E V) : 2 ≤ y1Fan d :=
  (norm_bounds h.2.2.2.1 (dart_V h hd).1).1

/-- `y1_hi`. -/
theorem y1_hi (h : lpFan V E) (hd : d ∈ dartsOfHyp E V) : y1Fan d ≤ 252 / 100 :=
  (norm_bounds h.2.2.2.1 (dart_V h hd).1).2

/-- `y2_lo`. -/
theorem y2_lo (h : lpFan V E) (hd : d ∈ dartsOfHyp E V) : 2 ≤ y2Fan d :=
  (norm_bounds h.2.2.2.1 (dart_V h hd).2).1

/-- `y2_hi`. -/
theorem y2_hi (h : lpFan V E) (hd : d ∈ dartsOfHyp E V) : y2Fan d ≤ 252 / 100 :=
  (norm_bounds h.2.2.2.1 (dart_V h hd).2).2

/-- `y4'_lo`. -/
theorem y4'_lo (h : lpFan V E) (hd : d ∈ dartsOfHyp E V) : 2 ≤ y4'Fan V E d := by
  obtain ⟨v, w⟩ := d
  obtain ⟨e, hm, hne⟩ := fInvFan_eq h.1 h.2.1 hd
  unfold y4'Fan
  rw [e]
  exact h.2.2.2.2 w (fan_dart_mem h.1 h.2.1 hd).2 _ (fan_dart_mem h.1 h.2.1 hm).1 (Ne.symm hne)

/-- `ye_hi_std`, `yy10_std`: an edge of the standard fan has length at most `2.52`. -/
theorem ye_hi_std (h : lpFan V (ESTD V)) (hd : d ∈ dartsOfHyp (ESTD V) V) :
    yeFan d ≤ 252 / 100 := by
  obtain ⟨v, w⟩ := d
  obtain ⟨a, b, -, -, -, hdist, e⟩ := (dart_facts h.1 h.2.1 hd).1
  unfold h0 at hdist
  unfold yeFan
  rcases pair_eq_pair_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · show dist v w ≤ 252 / 100
    linarith
  · show dist v w ≤ 252 / 100
    rw [dist_comm]
    linarith

/-- `RHA`. -/
theorem RHA (h : lpFan V E) (hd : d ∈ dartsOfHyp E V) : azimDart V E d ≤ rhazimFan V E d :=
  le_mul_of_one_le_left (azim_lo h hd) (rho_lo h.2.2.2.1 (dart_V h hd).1)

/-- `RHB`. -/
theorem RHB (h : lpFan V E) (hd : d ∈ dartsOfHyp E V) :
    rhazimFan V E d ≤ azimDart V E d * (1 + sol0 / π) := by
  rw [rhazim_eq, mul_comm]
  exact mul_le_mul_of_nonneg_left (rho_hi h.2.2.2.1 (dart_V h hd).1) (azim_lo h hd)

/-- `RHBLO`. -/
theorem RHBLO (h : lpFan V E) (hd : d ∈ dartsOfHyp E V) (hy : ynFan d.1 ≤ 218 / 100) :
    rhazimFan V E d ≤ azimDart V E d * rho218 := by
  have hv := (dart_V h hd).1
  have h1 : rhoFan d.1 ≤ rho218 := by
    rw [rho_def h.2.2.2.1 hv, ln_def h.2.2.2.1 hv]
    unfold rho218
    have h2 : (252 / 100 - 218 / 100) / (52 / 100) ≤ (252 / 100 - ynFan d.1) / (52 / 100) :=
      div_le_div_of_nonneg_right (by linarith) (by norm_num)
    have := mul_le_mul_of_nonneg_right h2 const1_pos.le
    linarith
  rw [rhazim_eq, mul_comm]
  exact mul_le_mul_of_nonneg_left h1 (azim_lo h hd)

/-- `RHBHI`. -/
theorem RHBHI (h : lpFan V E) (hd : d ∈ dartsOfHyp E V) (hy : 218 / 100 ≤ ynFan d.1) :
    azimDart V E d * rho218 ≤ rhazimFan V E d := by
  have hv := (dart_V h hd).1
  have h1 : rho218 ≤ rhoFan d.1 := by
    rw [rho_def h.2.2.2.1 hv, ln_def h.2.2.2.1 hv]
    unfold rho218
    have h2 : (252 / 100 - ynFan d.1) / (52 / 100) ≤ (252 / 100 - 218 / 100) / (52 / 100) :=
      div_le_div_of_nonneg_right (by linarith) (by norm_num)
    have := mul_le_mul_of_nonneg_right h2 const1_pos.le
    linarith
  rw [rhazim_eq, mul_comm (rhoFan d.1)]
  exact mul_le_mul_of_nonneg_left h1 (azim_lo h hd)

end dart

/-! ### Nodes of the hypermap -/

theorem fan_node_fst (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {v w : Space}
    (hd : (v, w) ∈ dartsOfHyp E V) {x : Space × Space}
    (hx : x ∈ (hypermapOfFan V E).node (v, w)) : x.1 = v ∧ x ∈ dartsOfHyp E V := by
  obtain ⟨n, rfl⟩ := mem_orbitMap.1 hx
  rw [(fan_node_iter hfan hfs hd n).1]
  exact ⟨rfl, (fan_node_iter hfan hfs hd n).2⟩

/-- `azim_sum`. -/
theorem azim_sum (h : lpFan V E) {v w : Space} (hd : (v, w) ∈ dartsOfHyp E V) :
    ∑ᶠ x ∈ (hypermapOfFan V E).node (v, w), azimDart V E x = 2 * π :=
  node_azim_sum h.1 h.2.1 ⟨(v, w), by rw [(fan_elms h.1).1]; exact hd, rfl⟩

/-- `rhazim_sum`. -/
theorem rhazim_sum (h : lpFan V E) {v w : Space} (hd : (v, w) ∈ dartsOfHyp E V) :
    ∑ᶠ x ∈ (hypermapOfFan V E).node (v, w), rhazimFan V E x = 2 * π * rhoFan v := by
  have hfin : ((hypermapOfFan V E).node (v, w)).Finite := by
    refine (hypermapOfFan V E).finite_dart.subset fun x hx => ?_
    rw [(fan_elms h.1).1]
    exact (fan_node_fst h.1 h.2.1 hd hx).2
  have e : ∑ᶠ x ∈ (hypermapOfFan V E).node (v, w), rhazimFan V E x =
      ∑ᶠ x ∈ (hypermapOfFan V E).node (v, w), rhoFan v * azimDart V E x :=
    finsum_mem_congr rfl fun x hx => by
      rw [rhazim_eq, (fan_node_fst h.1 h.2.1 hd hx).1]
  have e2 := azim_sum h hd
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at e2
  rw [e, finsum_mem_eq_finite_toFinset_sum _ hfin, ← Finset.mul_sum, e2]
  ring

end Kepler.Sample
