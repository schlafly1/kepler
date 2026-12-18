/-
Sample port, stage 7 of `linear_programming_results`: `tau` of a face with three darts, and the
darts of a face with four darts (`formal_lp/hypermap/ineqs/lp_ineqs_proofs.vhl`, sections
`Dart4` and `Tau`).

* `tauVEF_sum`: `tauVEF` of a face from the sum of `rhazimFan`;
* `dart3_tauVEF_eq_taum`, `dart3_tau_fan_eq_taum`;
* `quad_struct`: a face with four darts is `(v, w)`, `(w, c)`, `(c, u)`, `(u, v)`;
* `dart4_fFan_two` (`dart4_f_fan_pair_ext_power2`), `dart4_yf_eq`, `dart4_y_invf_eq`,
  `dart4_cross_eq_y4'`.
-/
import KeplerSample.LpTri

namespace Kepler.Sample
open Set Function Real

variable {V : Set Space} {E : Set (Set Space)}

/-- `tauVEF` of a face from the sum of `rhazimFan`. -/
theorem tauVEF_sum (h : lpFan V E) {f : Set (Space × Space)}
    (hf : f ∈ (hypermapOfFan V E).faceSet) :
    tauVEF V E f = ∑ᶠ x ∈ f, rhazimFan V E x - ((f.ncard : ℝ) - 2) * (π + sol0) := by
  have e : ∑ᶠ x ∈ f, rhazimFan V E x =
      ∑ᶠ x ∈ f, azimDart V E x * (1 + sol0 / π * (1 - lmfun (hDart x))) :=
    finsum_mem_congr rfl fun x hx => by
      have hv := (dart_V h (lp_face_darts h.1 hf x hx)).1
      have hp : 0 ≤ 1 + sol0 / π * (1 - lmfun (hDart x)) := rho_pos h.2.2.2.1 hv
      unfold rhazimFan
      rw [abs_of_nonneg hp, mul_comm]
  rw [e]
  unfold tauVEF
  ring

theorem fs_const1 : Flyspeck.const1 = sol0 / π := by
  rw [Flyspeck.Derive.const1_eq]
  rfl

/-- `dart3_tauVEF_eq_taum`. -/
theorem dart3_tauVEF_eq_taum (h : lpFan V E) {d : Space × Space} (hd : d ∈ dartsOfHyp E V)
    (h3 : ((hypermapOfFan V E).face d).ncard = 3) :
    tauVEF V E ((hypermapOfFan V E).face d) = Flyspeck.taum (y1Fan d) (y2Fan d) (y3Fan V E d)
      (y4Fan V E d) (y5Fan V E d) (y6Fan d) := by
  obtain ⟨v, w⟩ := d
  obtain ⟨c, m1, m2, f1, f2, f3, i1, i2, i3⟩ := tri_struct h hd h3
  obtain ⟨a3, a4, a5, a4'⟩ := ys_of i1 f1
  obtain ⟨b3, b4, b5, b4'⟩ := ys_of i3 f2
  obtain ⟨c3, c4, c5, c4'⟩ := ys_of i2 f3
  have hf : (hypermapOfFan V E).face (v, w) ∈ (hypermapOfFan V E).faceSet :=
    ⟨(v, w), by rw [(fan_elms h.1).1]; exact hd, rfl⟩
  have hvw : v ≠ w := fan_dart_ne h hd
  have hwc : w ≠ c := fan_dart_ne h m1
  have hcv : c ≠ v := fan_dart_ne h m2
  have n1 : (v, w) ∉ ({(w, c), (c, v)} : Set (Space × Space)) := by
    rintro (e | e)
    · exact hvw (congrArg Prod.fst e)
    · exact hcv (congrArg Prod.fst e).symm
  have n2 : (w, c) ≠ (c, v) := fun e => hwc (congrArg Prod.fst e)
  have e1 : y1Fan (v, w) = ‖v‖ := rfl
  have e2 : y2Fan (v, w) = ‖w‖ := rfl
  have e6 : y6Fan (v, w) = dist v w := rfl
  have e1' : y1Fan (w, c) = ‖w‖ := rfl
  have e2' : y2Fan (w, c) = ‖c‖ := rfl
  have e6' : y6Fan (w, c) = dist w c := rfl
  have e1'' : y1Fan (c, v) = ‖c‖ := rfl
  have e2'' : y2Fan (c, v) = ‖v‖ := rfl
  have e6'' : y6Fan (c, v) = dist c v := rfl
  have hpi : π ≠ 0 := pi_ne_zero
  rw [tauVEF_sum h hf, h3, tri_face_eq f1 f2 f3, finsum_mem_insert _ n1 (toFinite _),
    finsum_mem_pair n2, rhazim_fan_eq_rhazim h hd, rhazim_fan_eq_rhazim h m1,
    rhazim_fan_eq_rhazim h m2, a3, a4', a5, b3, b4', b5, c3, c4', c5, a4, e1, e2, e6, e1', e2',
    e6', e1'', e2'', e6'']
  unfold Flyspeck.taum Flyspeck.sol_y Flyspeck.lnazim Flyspeck.rhazim Flyspeck.rho
  rw [fs_const1]
  push_cast
  field_simp
  ring

/-- `dart3_tau_fan_eq_taum`. -/
theorem dart3_tau_fan_eq_taum (h : lpFan V E) (ht : lpTau V E) {d : Space × Space}
    (hd : d ∈ dartsOfHyp E V) (h3 : ((hypermapOfFan V E).face d).ncard = 3) :
    tauFan V E ((hypermapOfFan V E).face d) = Flyspeck.taum (y1Fan d) (y2Fan d) (y3Fan V E d)
      (y4Fan V E d) (y5Fan V E d) (y6Fan d) := by
  have hf : (hypermapOfFan V E).face d ∈ (hypermapOfFan V E).faceSet :=
    ⟨d, by rw [(fan_elms h.1).1]; exact hd, rfl⟩
  rw [tauFan_eq ht hf, dart3_tauVEF_eq_taum h hd h3]

/-! ### Faces with four darts -/

/-- The four darts of a face with four darts. -/
theorem quad_struct (h : lpFan V E) {v w : Space} (hd : (v, w) ∈ dartsOfHyp E V)
    (h4 : ((hypermapOfFan V E).face (v, w)).ncard = 4) :
    ∃ c u, (w, c) ∈ dartsOfHyp E V ∧ (c, u) ∈ dartsOfHyp E V ∧ (u, v) ∈ dartsOfHyp E V ∧
      (fFan V E (v, w) = (w, c) ∧ fFan V E (w, c) = (c, u) ∧ fFan V E (c, u) = (u, v) ∧
        fFan V E (u, v) = (v, w)) ∧
      (fInvFan V E (v, w) = (u, v) ∧ fInvFan V E (u, v) = (c, u) ∧
        fInvFan V E (c, u) = (w, c) ∧ fInvFan V E (w, c) = (v, w)) := by
  have hF : fFan V E = ffOfHyp 0 V E := (fan_elms h.1).2.2.2
  have h4' : (orbitMap (fFan V E) (v, w)).ncard = 4 := h4
  rw [hF] at h4'
  have hD : FaceData V E (v, w) (orbitMap (ffOfHyp 0 V E) (v, w))
      (nodesOf (orbitMap (ffOfHyp 0 V E) (v, w)))
      (edgesOf (orbitMap (ffOfHyp 0 V E) (v, w))) := ⟨h.1, h.2.1, hd, rfl, rfl, rfl⟩
  obtain ⟨K, hcard, -, hper, -⟩ := hD.period
  obtain rfl : K = 3 := by omega
  have hper4 : ffOfHyp 0 V E (ffOfHyp 0 V E (ffOfHyp 0 V E (ffOfHyp 0 V E (v, w)))) = (v, w) :=
    hper _ hD.mem0
  rw [← hF] at hper4
  have h1D := fFan_mem h.1 hd
  have h2D := fFan_mem h.1 h1D
  have h3D := fFan_mem h.1 h2D
  obtain ⟨c, hc⟩ : ∃ c, c = (fFan V E (v, w)).2 := ⟨_, rfl⟩
  have e1 : fFan V E (v, w) = (w, c) := by
    refine Prod.ext ?_ hc.symm
    rw [hF]
    exact ff_fst hd
  rw [e1] at h1D h2D h3D hper4
  obtain ⟨u, hu⟩ : ∃ u, u = (fFan V E (w, c)).2 := ⟨_, rfl⟩
  have e2 : fFan V E (w, c) = (c, u) := by
    refine Prod.ext ?_ hu.symm
    rw [hF]
    exact ff_fst h1D
  rw [e2] at h2D h3D hper4
  have e3a : (fFan V E (c, u)).1 = u := by
    rw [hF]
    exact ff_fst h2D
  have e3b : (fFan V E (c, u)).2 = v := by
    have := ff_fst h3D
    rw [← hF, hper4] at this
    exact this.symm
  have e3 : fFan V E (c, u) = (u, v) := Prod.ext e3a e3b
  rw [e3] at h3D hper4
  refine ⟨c, u, h1D, h2D, h3D, ⟨e1, e2, e3, hper4⟩, ?_, ?_, ?_, ?_⟩
  · rw [← hper4]
    exact fInv_fFan _
  · rw [← e3]
    exact fInv_fFan _
  · rw [← e2]
    exact fInv_fFan _
  · rw [← e1]
    exact fInv_fFan _

section dart
variable {d : Space × Space}

/-- `dart4_f_fan_pair_ext_power2`. -/
theorem dart4_fFan_two (h : lpFan V E) (hd : d ∈ dartsOfHyp E V)
    (h4 : ((hypermapOfFan V E).face d).ncard = 4) :
    fFan V E (fFan V E d) = fInvFan V E (fInvFan V E d) := by
  obtain ⟨v, w⟩ := d
  obtain ⟨c, u, -, -, -, ⟨f0, f1, -, -⟩, ⟨i0, i1, -, -⟩⟩ := quad_struct h hd h4
  rw [f0, f1, i0, i1]

/-- `dart4_yf_eq`. -/
theorem dart4_yf_eq (h : lpFan V E) (hd : d ∈ dartsOfHyp E V)
    (h4 : ((hypermapOfFan V E).face d).ncard = 4) :
    y1Fan (fFan V E d) = y2Fan d ∧ y2Fan (fFan V E d) = y7Fan V E d ∧
      y3Fan V E (fFan V E d) = y1Fan d ∧ y5Fan V E (fFan V E d) = y6Fan d ∧
      y6Fan (fFan V E d) = y9Fan V E d ∧ y7Fan V E (fFan V E d) = y3Fan V E d ∧
      y8Fan V E (fFan V E d) = y5Fan V E d ∧ y9Fan V E (fFan V E d) = y8Fan V E d := by
  obtain ⟨v, w⟩ := d
  obtain ⟨c, u, -, -, -, ⟨f0, f1, f2, f3⟩, ⟨i0, i1, i2, i3⟩⟩ := quad_struct h hd h4
  unfold y7Fan y8Fan y9Fan y3Fan y5Fan
  rw [f0, f1, i3, i0, i1]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `dart4_y_invf_eq`. -/
theorem dart4_y_invf_eq (h : lpFan V E) (hd : d ∈ dartsOfHyp E V)
    (h4 : ((hypermapOfFan V E).face d).ncard = 4) :
    y1Fan (fInvFan V E d) = y3Fan V E d ∧ y2Fan (fInvFan V E d) = y1Fan d ∧
      y3Fan V E (fInvFan V E d) = y7Fan V E d ∧ y5Fan V E (fInvFan V E d) = y8Fan V E d ∧
      y6Fan (fInvFan V E d) = y5Fan V E d ∧ y7Fan V E (fInvFan V E d) = y2Fan d ∧
      y8Fan V E (fInvFan V E d) = y9Fan V E d ∧ y9Fan V E (fInvFan V E d) = y6Fan d := by
  obtain ⟨v, w⟩ := d
  obtain ⟨c, u, -, -, -, ⟨f0, f1, f2, f3⟩, ⟨i0, i1, i2, i3⟩⟩ := quad_struct h hd h4
  unfold y7Fan y8Fan y9Fan y3Fan y5Fan
  rw [i0, i1, i2, f0, f3]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `dart4_cross_eq_y4'`. -/
theorem dart4_cross_eq_y4' (h : lpFan V E) (hd : d ∈ dartsOfHyp E V)
    (h4 : ((hypermapOfFan V E).face d).ncard = 4) :
    y4'Fan V E (fFan V E d) = y4'Fan V E (fInvFan V E d) := by
  obtain ⟨v, w⟩ := d
  obtain ⟨c, u, -, -, -, ⟨f0, f1, f2, f3⟩, ⟨i0, i1, i2, i3⟩⟩ := quad_struct h hd h4
  unfold y4'Fan
  rw [f0, i0, i3, i1]
  exact dist_comm _ _

end dart

end Kepler.Sample
