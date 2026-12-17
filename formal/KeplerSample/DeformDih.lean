/-
Sample port: the lemmas of `LEMMA_PWE4` of `local/JOTSWIX.hl` and `quad_diag_362` of
`local/BKOSSGE.hl`, for a straight node between a short edge and a long edge.

* `lindih_11` (`LINDIH_11`): a bound `1.1` of `dih_y`, from the inequalities `9368433105` and
  `8405387449`;
* `dihV_straight_sum`: the two angles at a straight node have the sum `π`;
* `no_straight_355`: a straight node of norm `2`, with the opposite short edge `2`, has its
  diagonal longer than `3.55` (inequalities `5550839403`);
* `obtuse_355`: the angle at a node is obtuse, when the diagonal from its neighbour is at least
  `3.55` (inequality `2073661826`);
* `quad_362`: a quadrilateral with the edges `3.01`, `2`, `3.01`, `2` has a diagonal at most
  `3.62` (inequality `2171548893`).
-/
import KeplerSample.DeformAngle

namespace Kepler.Sample
open Set Function Real Filter Topology InnerProductGeometry

/-- `atn_sqrt_386`. -/
theorem atn_386 : (193 / 50 : ℝ) ≤ (6627 / 3373) ^ 2 ∧ (0 : ℝ) < 6627 / 3373 ∧
    arctan (6627 / 3373) ≤ 11 / 10 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have := arctan_shift_le (y := 1627 / 5000) (K := 11 / 10) (by norm_num) (by norm_num)
    (by norm_num)
  rwa [show ((1 : ℝ) + 1627 / 5000) / (1 - 1627 / 5000) = 6627 / 3373 by norm_num] at this

theorem delta_y_triple (a b c : Space) :
    Flyspeck.delta_y ‖a‖ ‖b‖ ‖c‖ (dist b c) (dist a c) (dist a b) = 4 * triple a b c ^ 2 := by
  have e := delta_x_triple a b c
  simp only [sq] at e
  simp only [Flyspeck.delta_y, Flyspeck.Derive.delta_x_eq]
  rw [e]
  ring

/-- `LINDIH_11`. -/
theorem lindih_11 (tm : Flyspeck.P_main_nonlinear_terminal_v11) {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : y1 = 2) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : y4 = 2)
    (h5 : 301 / 100 ≤ y5 ∧ y5 ≤ 71 / 20) (h6 : 63 / 25 ≤ y6 ∧ y6 ≤ 301 / 100)
    (hδ : 0 ≤ Flyspeck.delta_y y1 y2 y3 y4 y5 y6) :
    Flyspeck.dih_y y1 y2 y3 y4 y5 y6 < 11 / 10 := by
  have k1 := tm.i9368433105 y1 y2 y3 y4 y5 y6
  have k2 := tm.i8405387449 y1 y2 y3 y4 y5 y6
  simp only [Flyspeck.ineq] at k1 k2
  rw [two_h0_eq] at k1 k2
  have p := k1 ⟨h1.ge, h1.le⟩ h2 h3 ⟨h4.ge, h4.le⟩ h5 h6
  rcases k2 ⟨h1.ge, h1.le⟩ h2 h3 ⟨h4.ge, h4.le⟩ h5 h6 with q | q
  · exact dih_lt_y (by rw [h1]; norm_num) hδ p atn_386.1 atn_386.2.1 atn_386.2.2 q
  · linarith

/-- The two angles at a straight node. -/
theorem dihV_straight_sum {a b c d : Space} {l m : ℝ} (hl : 0 < l) (hm : 0 < m)
    (ha : a = l • d + m • b) : dihV 0 a d c + dihV 0 a b c = π := by
  have e0 : projA a a = l • projA a d + m • projA a b := by
    have := projA_lin a d b l m
    rwa [← ha] at this
  rw [projA_self] at e0
  have e : projA a b = (-(l / m)) • projA a d := by
    have : m • projA a b = -(l • projA a d) := by
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact e0.symm
    calc projA a b = m⁻¹ • (m • projA a b) := by rw [smul_smul, inv_mul_cancel₀ hm.ne', one_smul]
      _ = (-(l / m)) • projA a d := by rw [this, smul_neg, smul_smul, neg_smul]; congr 2; ring
  have s1 : dihV 0 a d c = angle (projA a d) (projA a c) := dihV_proj a d c
  have s2 : dihV 0 a b c = angle (projA a b) (projA a c) := dihV_proj a b c
  rw [s1, s2, e, angle_smul_left_of_neg _ _ (by rw [neg_lt_zero]; exact div_pos hl hm),
    angle_neg_left]
  ring

/-- `LEMMA_PWE4`, the case of a diagonal at most `3.55`. -/
theorem no_straight_355 (tm : Flyspeck.P_main_nonlinear_terminal_v11) {a b c d : Space}
    {l m : ℝ} (hl : 0 < l) (hm : 0 < m) (ha : a = l • d + m • b) (na : ‖a‖ = 2)
    (nb : 2 ≤ ‖b‖ ∧ ‖b‖ ≤ 63 / 25) (nc : 2 ≤ ‖c‖ ∧ ‖c‖ ≤ 63 / 25)
    (nd : 2 ≤ ‖d‖ ∧ ‖d‖ ≤ 63 / 25) (ebc : dist b c = 2)
    (eab : 63 / 25 ≤ dist a b ∧ dist a b ≤ 301 / 100) (edc : dist d c ≤ 301 / 100)
    (ead : 2 ≤ dist a d ∧ dist a d ≤ 63 / 25)
    (eac : 301 / 100 ≤ dist a c ∧ dist a c ≤ 71 / 20) (T1 : triple a b c ≠ 0)
    (T3 : triple a d c ≠ 0) : False := by
  have hs := dihV_straight_sum (c := c) hl hm ha
  rw [dihV_eq_dih_y T1, dihV_eq_dih_y T3] at hs
  have b1 := lindih_11 tm na nb nc ebc eac eab (by rw [delta_y_triple]; positivity)
  have k := tm.i5550839403 ‖a‖ ‖d‖ ‖c‖ (301 / 100) (dist a c) (dist a d)
  have kd := tm.i5550839403_delta ‖a‖ ‖d‖ ‖c‖ (301 / 100) (dist a c) (dist a d)
  simp only [Flyspeck.ineq] at k kd
  rw [two_h0_eq] at k kd
  have b2 := k ⟨na.ge, na.le⟩ nd nc ⟨le_rfl, le_rfl⟩ eac ead
  have b3 := kd ⟨na.ge, na.le⟩ nd nc ⟨le_rfl, le_rfl⟩ eac ead
  have b4 := dih_y_mono (y1 := ‖a‖) (y2 := ‖d‖) (y3 := ‖c‖) (y4 := dist d c)
    (y4' := 301 / 100) (y5 := dist a c) (y6 := dist a d) (by rw [na]; norm_num) dist_nonneg edc
    (by rw [delta_y_triple]; positivity) b3.le
  linarith [Real.pi_gt_d2]

/-- `LEMMA_PWE4`, the case of a diagonal at least `3.55`. -/
theorem obtuse_355 (tm : Flyspeck.P_main_nonlinear_terminal_v11) {u x w : Space}
    (hu : 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 63 / 25) (hx : 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 63 / 25)
    (hw : 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 63 / 25) (huw : 63 / 25 ≤ dist u w ∧ dist u w ≤ 301 / 100)
    (hux : 2 ≤ dist u x ∧ dist u x ≤ 63 / 25) (hxw : 71 / 20 ≤ dist x w) :
    inner ℝ (cross u w) (cross u x) < 0 := by
  have key := tm.i2073661826 ‖u‖ ‖w‖ ‖x‖ (dist x w) (dist u x) (dist u w)
  simp only [Flyspeck.ineq, Flyspeck.delta4_y, Flyspeck.y_of_x,
    Flyspeck.Derive.delta_x4_eq] at key
  have hxw2 : dist x w ≤ 4 * Flyspeck.h0 := by
    have := dist_le_norm_add_norm x w
    have := two_h0_eq
    linarith [hx.2, hw.2]
  have k := key hu hw hx ⟨hxw, hxw2⟩ hux huw
  have e1 : ‖u‖ * ‖u‖ = inner ℝ u u := by rw [real_inner_self_eq_norm_sq]; ring
  have e2 : ‖w‖ * ‖w‖ = inner ℝ w w := by rw [real_inner_self_eq_norm_sq]; ring
  have e3 : ‖x‖ * ‖x‖ = inner ℝ x x := by rw [real_inner_self_eq_norm_sq]; ring
  have e4 : dist x w * dist x w = inner ℝ x x + inner ℝ w w - 2 * inner ℝ x w := by
    rw [← dist_sq_inner]; ring
  have e5 : dist u x * dist u x = inner ℝ u u + inner ℝ x x - 2 * inner ℝ u x := by
    rw [← dist_sq_inner]; ring
  have e6 : dist u w * dist u w = inner ℝ u u + inner ℝ w w - 2 * inner ℝ u w := by
    rw [← dist_sq_inner]; ring
  rw [e1, e2, e3, e4, e5, e6] at k
  rw [inner_cross_cross, real_inner_comm u w, real_inner_comm x w]
  unfold FS.delta_x4 at k
  nlinarith [k]

/-- `quad_diag_362`. -/
theorem quad_362 (tm : Flyspeck.P_main_nonlinear_terminal_v11) {a b c d : Space}
    (hab : dist a b = 301 / 100) (hbc : dist b c = 2) (hcd : dist c d = 301 / 100)
    (hda : dist d a = 2) (hac : dist a c ≤ 6) (hbd : dist b d ≤ 6) :
    dist a c ≤ 181 / 50 ∨ dist b d ≤ 181 / 50 := by
  by_contra hcon
  rw [not_or, not_le, not_le] at hcon
  have key := tm.i2171548893 (dist a d) (dist c d) (dist b d) (dist c b) (dist a b) (dist a c)
  simp only [Flyspeck.ineq, Flyspeck.delta_y, Flyspeck.Derive.delta_x_eq] at key
  have cad : dist a d = dist d a := dist_comm _ _
  have ccb : dist c b = dist b c := dist_comm _ _
  have k := key ⟨by rw [cad, hda], by rw [cad, hda]⟩ ⟨hcd.ge, hcd.le⟩ ⟨hcon.2.le, hbd⟩
    ⟨by rw [ccb, hbc], by rw [ccb, hbc]⟩ ⟨hab.ge, hab.le⟩ ⟨hcon.1.le, hac⟩
  have e := delta_x_triple (a - d) (c - d) (b - d)
  rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, dist_sub_right, dist_sub_right,
    dist_sub_right] at e
  simp only [sq] at e
  rw [e] at k
  nlinarith [mul_self_nonneg (triple (a - d) (c - d) (b - d))]

end Kepler.Sample
