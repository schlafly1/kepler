/-
Sample port, stage 25 of `linear_programming_results`: the first two sections of
`formal_lp/hypermap/ineqs/lp_ineqs_proofs2.vhl` (`Misc`, `Fan`), without the lemmas on the fan
with an edge deleted.

* `atn2_acs` (`atn2_acs_lemma`), `dih_x_acs` (`dih_x_eq`), `dih_x_mono_le4`, `dih_y_mono_le4`:
  the dihedral angle does not decrease when the opposite edge grows;
* `azim_dart_eq_azim`;
* `fInvFan_dart1` (`INVERSE_F_FAN_PAIR_EXT_EXPLICIT`, for a fan that need not be fully
  surrounded), `ys_fan_eq`;
* `fan_delta_y_pos`, `fan_ups_x_pos`, `dih_y_le_azim_dart`.

`fan_delta_y_pos2` is `dart4_delta_cross` of `LpDiag.lean`.
-/
import KeplerSample.LpCondTrans
import KeplerSample.AzimBounds
import KeplerSample.TriTerminal
import KeplerSample.Owzlkvy

namespace Kepler.Sample
open Set Function Real

/-! ### The dihedral angle and the opposite edge -/

/-- `atn2_acs_lemma`. -/
theorem atn2_acs {A b : ℝ} (hA : 0 < A) (hb : b * b ≤ A) :
    π / 2 + Flyspeck.atn2 (√(A - b * b), -b) = arccos (b / √A) := by
  rcases eq_or_lt_of_le hb with he | hlt
  · have h0 : A - b * b = 0 := by linarith
    have hbne : b ≠ 0 := by
      rintro rfl
      linarith
    rw [h0, sqrt_zero, ← he, sqrt_mul_self_eq_abs]
    rcases lt_or_gt_of_ne hbne with hn | hp
    · rw [atn2_zero_pos (neg_pos.2 hn), abs_of_neg hn, div_neg, div_self hbne, arccos_neg_one]
      ring
    · rw [atn2_zero_neg (neg_lt_zero.2 hp), abs_of_pos hp, div_self hbne, arccos_one]
      ring
  · have hP : 0 < A - b * b := by linarith
    have e := arccos_arctan_aux (n := b) hP
    have e2 : b ^ 2 + (A - b * b) = A := by ring
    rw [e2] at e
    rw [e, Flyspeck.Derive.atn2_eq_arctan (sqrt_pos.2 hP)]

theorem delta_x_ups (x1 x2 x3 x4 x5 x6 : ℝ) :
    4 * x1 * Flyspeck.delta_x x1 x2 x3 x4 x5 x6 =
      Flyspeck.ups_x x1 x2 x6 * Flyspeck.ups_x x1 x3 x5 -
        Flyspeck.delta_x4 x1 x2 x3 x4 x5 x6 * Flyspeck.delta_x4 x1 x2 x3 x4 x5 x6 := by
  unfold Flyspeck.delta_x Flyspeck.ups_x Flyspeck.delta_x4
  ring

/-- `dih_x_eq`. -/
theorem dih_x_acs {x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 0 ≤ x1) (hv1 : 0 < Flyspeck.ups_x x1 x2 x6)
    (hv2 : 0 < Flyspeck.ups_x x1 x3 x5) (hd : 0 ≤ Flyspeck.delta_x x1 x2 x3 x4 x5 x6) :
    Flyspeck.dih_x x1 x2 x3 x4 x5 x6 = arccos (Flyspeck.delta_x4 x1 x2 x3 x4 x5 x6 /
      √(Flyspeck.ups_x x1 x2 x6 * Flyspeck.ups_x x1 x3 x5)) := by
  have hn : 0 ≤ 4 * x1 * Flyspeck.delta_x x1 x2 x3 x4 x5 x6 := by positivity
  have key := delta_x_ups x1 x2 x3 x4 x5 x6
  unfold Flyspeck.dih_x
  rw [Flyspeck.Derive.hsqrt_of_nonneg hn, key]
  exact atn2_acs (mul_pos hv1 hv2) (by linarith)

/-- `dih_x_mono_le4`. -/
theorem dih_x_mono_le4 {x1 x2 x3 x5 x6 a b : ℝ} (hab : a ≤ b) (h1 : 0 ≤ x1)
    (hv1 : 0 < Flyspeck.ups_x x1 x2 x6) (hv2 : 0 < Flyspeck.ups_x x1 x3 x5)
    (ha : 0 ≤ Flyspeck.delta_x x1 x2 x3 a x5 x6) (hb : 0 ≤ Flyspeck.delta_x x1 x2 x3 b x5 x6) :
    Flyspeck.dih_x x1 x2 x3 a x5 x6 ≤ Flyspeck.dih_x x1 x2 x3 b x5 x6 := by
  rw [dih_x_acs h1 hv1 hv2 ha, dih_x_acs h1 hv1 hv2 hb]
  apply arccos_le_arccos
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  unfold Flyspeck.delta_x4
  nlinarith [mul_nonneg h1 (sub_nonneg.2 hab)]

/-- `dih_y_mono_le4`. -/
theorem dih_y_mono_le4 {y1 y2 y3 y5 y6 a b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b)
    (hv1 : 0 < Flyspeck.ups_x (y1 * y1) (y2 * y2) (y6 * y6))
    (hv2 : 0 < Flyspeck.ups_x (y1 * y1) (y3 * y3) (y5 * y5))
    (ha : 0 ≤ Flyspeck.delta_y y1 y2 y3 a y5 y6) (hb : 0 ≤ Flyspeck.delta_y y1 y2 y3 b y5 y6) :
    Flyspeck.dih_y y1 y2 y3 a y5 y6 ≤ Flyspeck.dih_y y1 y2 y3 b y5 y6 :=
  dih_x_mono_le4 (mul_self_le_mul_self h0 hab) (mul_self_nonneg y1) hv1 hv2 ha hb

/-! ### Points that are not collinear with the origin -/

theorem collinear_zero_smul (a : Space) (r : ℝ) : Collinear ℝ {0, a, r • a} := by
  refine (collinear_iff_of_mem (p₀ := (0 : Space)) (by simp)).2 ⟨a, ?_⟩
  intro p hp
  rcases hp with rfl | rfl | hp
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · rw [mem_singleton_iff] at hp
    exact ⟨r, by simp [hp]⟩

theorem ups_x_pos_of_nc {a b : Space} (h : ¬ Collinear ℝ {0, a, b}) :
    0 < Flyspeck.ups_x (‖a‖ * ‖a‖) (‖b‖ * ‖b‖) (dist a b * dist a b) := by
  have ha : a ≠ 0 := by
    rintro rfl
    exact h (by rw [insert_eq_of_mem (by simp)]; exact collinear_pair ℝ _ _)
  have hb : b ≠ 0 := by
    rintro rfl
    have := collinear_zero_smul a 0
    rw [zero_smul] at this
    exact h this
  have hd : dist a b * dist a b = ‖a‖ * ‖a‖ + ‖b‖ * ‖b‖ - 2 * inner ℝ a b := by
    rw [dist_eq_norm, ← pow_two, norm_sub_sq_real]
    ring
  have e : Flyspeck.ups_x (‖a‖ * ‖a‖) (‖b‖ * ‖b‖) (dist a b * dist a b) =
      4 * ((‖a‖ * ‖b‖) ^ 2 - inner ℝ a b ^ 2) := by
    unfold Flyspeck.ups_x
    rw [hd]
    ring
  rw [e]
  by_contra hle
  have hcs := abs_real_inner_le_norm a b
  have h1 : (‖a‖ * ‖b‖) ^ 2 ≤ |inner ℝ a b| ^ 2 := by
    rw [sq_abs]
    linarith
  have h2 : ‖a‖ * ‖b‖ ≤ |inner ℝ a b| := (sq_le_sq₀ (by positivity) (abs_nonneg _)).1 h1
  have hp : 0 < ‖a‖ * ‖b‖ := mul_pos (norm_pos_iff.2 ha) (norm_pos_iff.2 hb)
  have h3 : |inner ℝ a b / (‖a‖ * ‖b‖)| = 1 := by
    rw [abs_div, abs_of_pos hp, le_antisymm hcs h2, div_self hp.ne']
  obtain ⟨-, r, -, hr⟩ := (abs_real_inner_div_norm_mul_norm_eq_one_iff a b).1 h3
  rw [hr] at h
  exact h (collinear_zero_smul a r)

theorem dihV_le_pi (w0 w1 w2 w3 : Space) : dihV w0 w1 w2 w3 ≤ π := by
  unfold dihV
  exact InnerProductGeometry.angle_le_pi _ _

/-! ### A fan -/

variable {V : Set Space} {E : Set (Set Space)}

theorem fan_dart1_nc (hfan : FAN 0 V E) {v w : Space} (hd : (v, w) ∈ dart1OfFan E) :
    ¬ Collinear ℝ {0, v, w} := by
  have := hfan.2.2.2.2.1 {v, w} hd
  rwa [singleton_union] at this

/-- `azim_dart_eq_azim`. -/
theorem azim_dart_eq_azim (hfan : FAN 0 V E) {v w : Space} (hd : (v, w) ∈ dart1OfFan E)
    (hc : 1 < (setOfEdge v V E).ncard) :
    azimDart V E (v, w) = azim 0 v w (sigmaFan 0 V E v w) := by
  have hne : v ≠ w := graph_pair_ne hfan.2.1 hd
  unfold azimDart azimFan
  simp only [hne, hc, ↓reduceIte]

/-- `INVERSE_F_FAN_PAIR_EXT_EXPLICIT`, for a fan that need not be fully surrounded. -/
theorem fInvFan_dart1 (hfan : FAN 0 V E) {v w : Space} (hd : (v, w) ∈ dart1OfFan E) :
    fInvFan V E (v, w) = (sigmaFan 0 V E v w, v) ∧ (v, sigmaFan 0 V E v w) ∈ dart1OfFan E := by
  have hw : w ∈ EE v E := hd
  have hdd : (v, w) ∈ dartsOfHyp E V := Or.inl hd
  obtain ⟨-, hedge, hnode, -⟩ := fan_elms hfan
  have hm : azimCycle (EE v E) 0 v w ∈ EE v E :=
    (azimCycle_bijOn (fan_cyclicAt hfan v)).mapsTo hw
  have hd2 : (v, azimCycle (EE v E) 0 v w) ∈ dartsOfHyp E V := Or.inl hm
  have hn : (hypermapOfFan V E).nodeMap (v, w) = (v, azimCycle (EE v E) 0 v w) := by
    rw [hnode]
    unfold nnOfHyp
    simp only [hdd, ↓reduceIte]
  rw [sigmaFan_eq hfan hw]
  refine ⟨?_, hm⟩
  unfold fInvFan fFan
  rw [Hypermap.inv_face, hn, hedge, ee_dart hd2]

/-- `ys_fan_eq`. -/
theorem ys_fan_eq (hfan : FAN 0 V E) {v w : Space} (hd : (v, w) ∈ dart1OfFan E) :
    y1Fan (v, w) = ‖v‖ ∧ y2Fan (v, w) = ‖w‖ ∧ y3Fan V E (v, w) = ‖sigmaFan 0 V E v w‖ ∧
      y4'Fan V E (v, w) = dist w (sigmaFan 0 V E v w) ∧
      y5Fan V E (v, w) = dist v (sigmaFan 0 V E v w) ∧ y6Fan (v, w) = dist v w := by
  have e := (fInvFan_dart1 hfan hd).1
  refine ⟨rfl, rfl, ?_, ?_, ?_, rfl⟩
  · show ‖(fInvFan V E (v, w)).1‖ = _
    rw [e]
  · show dist w (fInvFan V E (v, w)).1 = _
    rw [e]
  · show dist (fInvFan V E (v, w)).1 (fInvFan V E (v, w)).2 = _
    rw [e]
    exact dist_comm _ _

/-- `fan_delta_y_pos`. -/
theorem fan_delta_y_pos (hfan : FAN 0 V E) {d : Space × Space} (hd : d ∈ dart1OfFan E) :
    0 ≤ Flyspeck.delta_y (y1Fan d) (y2Fan d) (y3Fan V E d) (y4'Fan V E d) (y5Fan V E d)
      (y6Fan d) := by
  obtain ⟨v, w⟩ := d
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ys_fan_eq hfan hd
  rw [e1, e2, e3, e4, e5, e6]
  have ht := delta_x_triple v w (sigmaFan 0 V E v w)
  simp only [pow_two] at ht
  unfold Flyspeck.delta_y
  rw [Flyspeck.Derive.delta_x_eq, ht]
  nlinarith [mul_self_nonneg (triple v w (sigmaFan 0 V E v w))]

/-- `fan_ups_x_pos`. -/
theorem fan_ups_x_pos (hfan : FAN 0 V E) {d : Space × Space} (hd : d ∈ dart1OfFan E) :
    0 < Flyspeck.ups_x (y1Fan d * y1Fan d) (y2Fan d * y2Fan d) (y6Fan d * y6Fan d) ∧
      0 < Flyspeck.ups_x (y1Fan d * y1Fan d) (y3Fan V E d * y3Fan V E d)
        (y5Fan V E d * y5Fan V E d) := by
  obtain ⟨v, w⟩ := d
  obtain ⟨e1, e2, e3, -, e5, e6⟩ := ys_fan_eq hfan hd
  rw [e1, e2, e3, e5, e6]
  exact ⟨ups_x_pos_of_nc (fan_dart1_nc hfan hd),
    ups_x_pos_of_nc (fan_dart1_nc hfan (fInvFan_dart1 hfan hd).2)⟩

/-- `dih_y_le_azim_dart`. -/
theorem dih_y_le_azim_dart (hfan : FAN 0 V E) {d : Space × Space} (hd : d ∈ dart1OfFan E) :
    Flyspeck.dih_y (y1Fan d) (y2Fan d) (y3Fan V E d) (y4'Fan V E d) (y5Fan V E d) (y6Fan d) ≤
      azimDart V E d := by
  obtain ⟨v, w⟩ := d
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ys_fan_eq hfan hd
  have nc1 := fan_dart1_nc hfan hd
  have nc2 := fan_dart1_nc hfan (fInvFan_dart1 hfan hd).2
  rw [e1, e2, e3, e4, e5, e6, ← dihV_eq_dih_y_nc nc1 nc2]
  have hne : v ≠ w := graph_pair_ne hfan.2.1 hd
  have hpi := dihV_le_pi 0 v w (sigmaFan 0 V E v w)
  unfold azimDart azimFan
  simp only [hne, ↓reduceIte]
  split_ifs with hc
  · by_cases hπ : azim 0 v w (sigmaFan 0 V E v w) ≤ π
    · exact (azim_eq_dihV nc1 nc2 hπ).ge
    · exact hpi.trans (not_le.1 hπ).le
  · linarith [pi_pos]

end Kepler.Sample
