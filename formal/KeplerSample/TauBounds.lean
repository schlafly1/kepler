/-
Sample port, towards Flyspeck's `KCBLRQC` (`tame/ssreflect/KCBLRQC-compiled.hl`): the last
bounds of the averages at a node.

* `dart_azim_lt_pi`: the angle of a dart of a fully surrounded fan is less than `π`;
* `azimq_hi`, `azimr_hi`: the average angles of the quadrilaterals and of the exceptional faces
  at a node are at most `π`;
* `taup_lo`, `tauq_lo`, `taur_lo`: the averages of `tauVEF` over the triangles, the
  quadrilaterals and the exceptional faces at a node are at least `0`, `0.206` and `0.4819`.

The bounds of `tauVEF` are `adm1`, which has the hypothesis `lpMainEstimate`.
-/
import KeplerSample.AzimBounds

namespace Kepler.Sample
open Set Function Real

variable {V : Set Space} {E : Set (Set Space)}

/-- `azim_hi`: the angle of a dart of a fully surrounded fan. -/
theorem dart_azim_lt_pi (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {y : Space × Space}
    (hy : y ∈ dartsOfHyp E V) : azimDart V E y < π := by
  have h0 : y ∈ orbitMap (ffOfHyp 0 V E) y := ⟨0, le_rfl, rfl⟩
  obtain ⟨r, hro, hrp, -⟩ := face_prev hfan hfs hy h0
  obtain ⟨e, hlt, -⟩ := face_wedge hfan hfs hy hro hrp h0
  rw [e]; exact hlt

/-- `azimq_hi`. -/
theorem azimq_hi (h : contravening V) {d : Space × Space}
    (hd : d ∈ (hypermapOfFan V (ESTD V)).dart) : aAzim (fun n => n = 4) V d ≤ π := by
  refine aAzim_le _ hd pi_pos.le fun y hy => ?_
  have hyD := Hypermap.node_subset _ hd hy.1
  rw [(fan_elms (CONTRAVENING_FAN h)).1] at hyD
  exact (dart_azim_lt_pi (CONTRAVENING_FAN h) (CONTRAVENING_IMP_FULLY_SURROUNDED h) hyD).le

/-- `azimr_hi`. -/
theorem azimr_hi (h : contravening V) {d : Space × Space}
    (hd : d ∈ (hypermapOfFan V (ESTD V)).dart) : aAzim (fun n => n ≥ 5) V d ≤ π := by
  refine aAzim_le _ hd pi_pos.le fun y hy => ?_
  have hyD := Hypermap.node_subset _ hd hy.1
  rw [(fan_elms (CONTRAVENING_FAN h)).1] at hyD
  exact (dart_azim_lt_pi (CONTRAVENING_FAN h) (CONTRAVENING_IMP_FULLY_SURROUNDED h) hyD).le

/-! ### The averages of `tauVEF` -/

theorem aTau_ge (P : ℕ → Prop) {d : Space × Space}
    (hd : d ∈ (hypermapOfFan V (ESTD V)).dart) {c : ℝ}
    (hne : ((hypermapOfFan V (ESTD V)).nodeDarts P d).ncard ≠ 0)
    (hb : ∀ y ∈ (hypermapOfFan V (ESTD V)).nodeDarts P d,
      c ≤ tauVEF V (ESTD V) ((hypermapOfFan V (ESTD V)).face y)) :
    c ≤ aTau P V d := by
  have hfin := Hypermap.nodeDarts_finite (hypermapOfFan V (ESTD V)) hd P
  have hpos : (0 : ℝ) < ((hypermapOfFan V (ESTD V)).nodeDarts P d).ncard := by
    exact_mod_cast Nat.pos_of_ne_zero hne
  unfold aTau
  rw [le_div_iff₀ hpos, finsum_mem_eq_finite_toFinset_sum _ hfin, ncard_eq_toFinset_card _ hfin]
  have := Finset.card_nsmul_le_sum hfin.toFinset
    (fun y => tauVEF V (ESTD V) ((hypermapOfFan V (ESTD V)).face y)) c
    (fun y hy => hb y ((Finite.mem_toFinset hfin).1 hy))
  rw [nsmul_eq_mul] at this
  linarith

/-- `taup_lo`. -/
theorem taup_lo (h : contravening V) (hmain : lpMainEstimate) {d : Space × Space}
    (hd : d ∈ (hypermapOfFan V (ESTD V)).dart) : 0 ≤ aTau (fun n => n = 3) V d := by
  by_cases h0 : ((hypermapOfFan V (ESTD V)).nodeDarts (fun n => n = 3) d).ncard = 0
  · unfold aTau
    rw [h0]
    simp
  refine aTau_ge _ hd h0 fun y hy => ?_
  have h3 : ((hypermapOfFan V (ESTD V)).face y).ncard = 3 := hy.2
  have := adm1 h hmain y (Hypermap.node_subset _ hd hy.1)
  rw [h3] at this
  simpa [dTame] using this

/-- `tauq_lo`. -/
theorem tauq_lo (h : contravening V) (hmain : lpMainEstimate) {d : Space × Space}
    (hd : d ∈ (hypermapOfFan V (ESTD V)).dart)
    (hq : ((hypermapOfFan V (ESTD V)).setOfQuadrilateralsMeetingNode d).ncard ≠ 0) :
    206 / 1000 ≤ aTau (fun n => n = 4) V d := by
  rw [(type_card h hd).2.1] at hq
  refine aTau_ge _ hd hq fun y hy => ?_
  have h4 : ((hypermapOfFan V (ESTD V)).face y).ncard = 4 := hy.2
  have := adm1 h hmain y (Hypermap.node_subset _ hd hy.1)
  rw [h4] at this
  norm_num [dTame] at this
  linarith

/-- `taur_lo`. -/
theorem taur_lo (h : contravening V) (hmain : lpMainEstimate) {d : Space × Space}
    (hd : d ∈ (hypermapOfFan V (ESTD V)).dart)
    (hr : ((hypermapOfFan V (ESTD V)).setOfExceptionalMeetingNode d).ncard ≠ 0) :
    4819 / 10000 ≤ aTau (fun n => n ≥ 5) V d := by
  rw [(type_card h hd).2.2] at hr
  refine aTau_ge _ hd hr fun y hy => ?_
  have h5 : ((hypermapOfFan V (ESTD V)).face y).ncard ≥ 5 := hy.2
  have hyD := Hypermap.node_subset _ hd hy.1
  have h6 := (CRTTXAT h y hyD).2
  have := adm1 h hmain y hyD
  obtain e | e : ((hypermapOfFan V (ESTD V)).face y).ncard = 5 ∨
      ((hypermapOfFan V (ESTD V)).face y).ncard = 6 := by omega
  · rw [e] at this
    norm_num [dTame] at this
    linarith
  · rw [e] at this
    norm_num [dTame] at this
    linarith

end Kepler.Sample
