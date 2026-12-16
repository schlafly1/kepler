/-
Sample port: the inequality of the terminal pentagon with the hypothesis on the angles
(`LEMMA_7175074394`, `angle_sum_5T1`, `terminal_pent_taum2` of `local/OCBICBY.hl`).

* `arctan_110186`: `arctan (√0.110186) < 0.3205` (`c110186`), with a rational bound of the root.
* `dih_small`: an ear with `0 ≤ delta ≤ 20` has dihedral angle less than `0.3205` at an end of its
  long edge (the inequalities `2485876245a` and `7175074394`).
* `terminal_pent_taum2`: if the angle at the first node of the pentagon, which is at least the
  angle `> 1.75` of a triangle with opposite edge `3.01` (`4887115291`), is the sum of the angles
  of the triangle (`< 1.109`, `6789182745`) and of the two ears, then one ear has `delta ≥ 20`,
  and `terminal_pent_taum` gives the inequality.
-/
import KeplerSample.PentTaum
import KeplerSample.QuadRev

namespace Kepler.Sample
open Set Function Real

theorem arctan_110186 : arctan (331943 / 1000000) < 641 / 2000 := by
  have h := arctan_hi9 (x := 331943 / 1000000) (by norm_num)
  have h2 : (331943 / 1000000 : ℝ) - (331943 / 1000000) ^ 3 / 3 + (331943 / 1000000) ^ 5 / 5 -
      (331943 / 1000000) ^ 7 / 7 + (331943 / 1000000) ^ 9 / 9 < 641 / 2000 := by norm_num
  linarith

/-- `LEMMA_7175074394`. -/
theorem dih_small (tm : Flyspeck.P_main_nonlinear_terminal_v11) {y1 y2 y3 y5 : ℝ}
    (b1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (b2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (b3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (b5 : 301 / 100 ≤ y5 ∧ y5 ≤ 3237 / 1000)
    (h0 : 0 ≤ Flyspeck.delta_y y1 y2 y3 2 y5 2) (h20 : Flyspeck.delta_y y1 y2 y3 2 y5 2 ≤ 20) :
    Flyspeck.dih_y y1 y2 y3 2 y5 2 < 641 / 2000 := by
  have t2 : (2 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 2 := ⟨le_rfl, le_rfl⟩
  have t2' : (2 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 63 / 25 := ⟨le_rfl, by norm_num⟩
  have k1 := tm.i2485876245a y1 y2 y3 2 y5 2
  simp only [Flyspeck.ineq, Flyspeck.delta4_y, Flyspeck.y_of_x, Flyspeck.Derive.delta_x4_eq] at k1
  have k1 := k1 b1 b2 b3 t2' ⟨by linarith [b5.1], by linarith [b5.2]⟩ t2'
  have k2 := tm.i7175074394 y1 y2 y3 2 y5 2
  simp only [Flyspeck.ineq, Flyspeck.x1_delta_y, Flyspeck.delta4_squared_y, Flyspeck.y_of_x,
    Flyspeck.x1_delta_x, Flyspeck.delta4_squared_x, Flyspeck.delta_y, Flyspeck.Derive.delta_x_eq,
    Flyspeck.Derive.delta_x4_eq] at k2
  have k2 := k2 b1 b2 b3 t2 b5 t2
  simp only [Flyspeck.delta_y, Flyspeck.Derive.delta_x_eq] at h0 h20
  rcases eq_or_lt_of_le h0 with hz | hpos
  · rw [dih_y_flat_pos hz.symm k1]; norm_num
  rw [Flyspeck.Derive.dih_y_eq (by linarith [b1.1]) hpos]
  unfold FS.dih_x
  generalize FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (2 * 2) (y5 * y5) (2 * 2) = D at *
  generalize FS.delta_x4 (y1 * y1) (y2 * y2) (y3 * y3) (2 * 2) (y5 * y5) (2 * 2) = d at *
  have hk : 4 * (y1 * y1 * D) < 55093 / 500000 * d ^ 2 := by
    rcases k2 with k | k
    · linarith
    · exact k
  have hy : 0 < y1 * y1 := by nlinarith [b1.1]
  have hp : 0 < 4 * (y1 * y1) * D := by positivity
  have hs : 0 < √(4 * (y1 * y1) * D) := sqrt_pos.2 hp
  have hlt : √(4 * (y1 * y1) * D) < 331943 / 1000000 * d := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith [sq_nonneg d]
  have e3 : -d / √(4 * (y1 * y1) * D) = -(√(4 * (y1 * y1) * D) / d)⁻¹ := by
    field_simp
  rw [e3, arctan_neg, arctan_inv_of_pos (div_pos hs k1)]
  have hq : √(4 * (y1 * y1) * D) / d < 331943 / 1000000 := by
    rw [div_lt_iff₀ k1]; exact hlt
  have := arctan_strictMono hq
  linarith [arctan_110186]

/-- `terminal_pent_taum2` (with `angle_sum_5T1`). -/
theorem terminal_pent_taum2 (tm : Flyspeck.P_main_nonlinear_terminal_v11)
    {y1 y2 y3 y5 y6 u v : ℝ}
    (b1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (b2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (b3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (b5 : 301 / 100 ≤ y5 ∧ y5 ≤ 3237 / 1000) (b6 : 301 / 100 ≤ y6 ∧ y6 ≤ 3237 / 1000)
    (bu : 2 ≤ u ∧ u ≤ 63 / 25) (bv : 2 ≤ v ∧ v ≤ 63 / 25)
    (hu : 0 ≤ Flyspeck.delta_y u y1 y2 y6 2 2) (hv : 0 ≤ Flyspeck.delta_y v y1 y3 y5 2 2)
    (hang : Flyspeck.dih_y y1 u v (301 / 100) 2 2 ≤ Flyspeck.dih_y y1 y2 y3 2 y5 y6 +
      Flyspeck.dih_y y1 y2 u 2 2 y6 + Flyspeck.dih_y y1 y3 v 2 2 y5) :
    77 / 125 < Flyspeck.taum u y1 y2 y6 2 2 + Flyspeck.taum y1 y2 y3 2 y5 y6 +
      Flyspeck.taum v y1 y3 y5 2 2 := by
  have t2 : (2 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 2 := ⟨le_rfl, le_rfl⟩
  by_cases hu20 : 20 ≤ Flyspeck.delta_y u y1 y2 y6 2 2
  · exact terminal_pent_taum tm b1 b2 b3 b5 b6 bu bv hu20 hv
  by_cases hv20 : 20 ≤ Flyspeck.delta_y v y1 y3 y5 2 2
  · have := terminal_pent_taum tm b1 b3 b2 b6 b5 bv bu hv20 hu
    rw [taum_sym y1 y2 y3 2 y5 y6] at this
    linarith
  exfalso
  rw [not_le] at hu20 hv20
  have k1 := tm.i6789182745 y1 y2 y3 2 y5 y6
  simp only [Flyspeck.ineq] at k1
  have k1 := k1 b1 b2 b3 t2 b5 b6
  have k2 := tm.i4887115291 y1 u v (301 / 100) 2 2
  simp only [Flyspeck.ineq] at k2
  have k2 := k2 b1 bu bv ⟨le_rfl, le_rfl⟩ t2 t2
  have eu : Flyspeck.delta_y y1 u y2 2 y6 2 = Flyspeck.delta_y u y1 y2 y6 2 2 := by
    unfold Flyspeck.delta_y Flyspeck.delta_x; ring
  have ev : Flyspeck.delta_y y1 v y3 2 y5 2 = Flyspeck.delta_y v y1 y3 y5 2 2 := by
    unfold Flyspeck.delta_y Flyspeck.delta_x; ring
  have d1 := dih_small tm b1 bu b2 b6 (by rw [eu]; exact hu) (by rw [eu]; exact hu20.le)
  have d2 := dih_small tm b1 bv b3 b5 (by rw [ev]; exact hv) (by rw [ev]; exact hv20.le)
  rw [dih_y_sym y1 u y2 2 y6 2, dih_y_sym y1 v y3 2 y5 2] at hang
  linarith

end Kepler.Sample
