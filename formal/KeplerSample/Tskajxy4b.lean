/-
The first half of the main statement, stage 22: `TSKAJXY` for the 4-cells
(`packing/TSKAJXY2.hl`, the case of the 4-cells in `TSKAJXY_034`).

* `tri_dual`, `rho_cross`, `circum_rad2`: the square of the circumradius of four points that
  are not in a plane is `rad2_x` of the squares of the six distances (`GDRQXLG`);
* `gammaX_four_nonneg`: a 4-cell that is not null and has no critical edge has `gammaX ≥ 0`;
* `TSKAJXY_23`: the statement for the 2-cells and the 3-cells, proved in a later file;
  `TSKAJXY_of_23`: `TSKAJXY_concl` from it.
-/
import KeplerSample.Gamma4B

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

local macro "tr" : tactic =>
  `(tactic| (simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, PiLp.neg_apply, smul_eq_mul]; ring))

/-- Cramer's rule, with the inner products. -/
theorem tri_dual (a b c y : Space) : triple a b c • y =
    inner ℝ y a • cross b c + inner ℝ y b • cross c a + inner ℝ y c • cross a b := by
  refine ext_inner_right ℝ fun z => ?_
  simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

set_option maxHeartbeats 1600000 in
theorem rho_cross (a b c : Space) :
    4 * ‖inner ℝ a a • cross b c + inner ℝ b b • cross c a + inner ℝ c c • cross a b‖ ^ 2 =
      FS.rho_x (‖a‖ ^ 2) (‖b‖ ^ 2) (‖c‖ ^ 2) (dist b c ^ 2) (dist a c ^ 2) (dist a b ^ 2) := by
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real,
    norm_sub_sq_real]
  simp only [← real_inner_self_eq_norm_sq]
  unfold FS.rho_x
  simp only [inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  ring

/-- `GDRQXLG`: the circumradius of four points. -/
theorem circum_rad2 {u0 u1 u2 u3 c : Space} {R : ℝ} (h0 : dist c u0 = R) (h1 : dist c u1 = R)
    (h2 : dist c u2 = R) (h3 : dist c u3 = R)
    (hD : triple (u1 - u0) (u2 - u0) (u3 - u0) ≠ 0) :
    Flyspeck.rad2_x (dist u0 u1 * dist u0 u1) (dist u0 u2 * dist u0 u2)
      (dist u0 u3 * dist u0 u3) (dist u2 u3 * dist u2 u3) (dist u1 u3 * dist u1 u3)
      (dist u1 u2 * dist u1 u2) = R ^ 2 := by
  have e1 : dist u0 u1 * dist u0 u1 = ‖u1 - u0‖ ^ 2 := by rw [← dist_eq_norm, dist_comm]; ring
  have e2 : dist u0 u2 * dist u0 u2 = ‖u2 - u0‖ ^ 2 := by rw [← dist_eq_norm, dist_comm]; ring
  have e3 : dist u0 u3 * dist u0 u3 = ‖u3 - u0‖ ^ 2 := by rw [← dist_eq_norm, dist_comm]; ring
  have e4 : dist u2 u3 * dist u2 u3 = dist (u2 - u0) (u3 - u0) ^ 2 := by
    rw [dist_sub_right]; ring
  have e5 : dist u1 u3 * dist u1 u3 = dist (u1 - u0) (u3 - u0) ^ 2 := by
    rw [dist_sub_right]; ring
  have e6 : dist u1 u2 * dist u1 u2 = dist (u1 - u0) (u2 - u0) ^ 2 := by
    rw [dist_sub_right]; ring
  rw [e1, e2, e3, e4, e5, e6]
  have n0 : ‖c - u0‖ = R := by rw [← dist_eq_norm]; exact h0
  have n1 : ‖c - u0 - (u1 - u0)‖ = R := by
    rw [show c - u0 - (u1 - u0) = c - u1 by abel, ← dist_eq_norm]; exact h1
  have n2 : ‖c - u0 - (u2 - u0)‖ = R := by
    rw [show c - u0 - (u2 - u0) = c - u2 by abel, ← dist_eq_norm]; exact h2
  have n3 : ‖c - u0 - (u3 - u0)‖ = R := by
    rw [show c - u0 - (u3 - u0) = c - u3 by abel, ← dist_eq_norm]; exact h3
  obtain ⟨a, ha⟩ : ∃ a, a = u1 - u0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ a, a = u2 - u0 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ a, a = u3 - u0 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ a, a = c - u0 := ⟨_, rfl⟩
  rw [← ha, ← hb, ← hd] at hD ⊢
  rw [← hw] at n0
  rw [← ha, ← hw] at n1
  rw [← hb, ← hw] at n2
  rw [← hd, ← hw] at n3
  have i1 : inner ℝ w a = ‖a‖ ^ 2 / 2 := by
    have := norm_sub_sq_real w a
    rw [n1, n0] at this
    linarith
  have i2 : inner ℝ w b = ‖b‖ ^ 2 / 2 := by
    have := norm_sub_sq_real w b
    rw [n2, n0] at this
    linarith
  have i3 : inner ℝ w d = ‖d‖ ^ 2 / 2 := by
    have := norm_sub_sq_real w d
    rw [n3, n0] at this
    linarith
  have key := tri_dual a b d w
  rw [i1, i2, i3] at key
  have e : triple a b d • w = (1 / 2 : ℝ) •
      (inner ℝ a a • cross b d + inner ℝ b b • cross d a + inner ℝ d d • cross a b) := by
    rw [key]
    simp only [real_inner_self_eq_norm_sq]
    module
  have hn : ‖triple a b d • w‖ ^ 2 = ‖(1 / 2 : ℝ) •
      (inner ℝ a a • cross b d + inner ℝ b b • cross d a + inner ℝ d d • cross a b)‖ ^ 2 := by
    rw [e]
  rw [norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs, n0] at hn
  have hρ := rho_cross a b d
  have hδ := delta_x_triple a b d
  have hT : 0 < triple a b d ^ 2 := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hD).symm
  rw [Flyspeck.Derive.rad2_x_eq]
  unfold FS.rad2_x
  rw [← hρ, hδ, div_eq_iff (by positivity)]
  linarith

theorem lmfun_fly : lmfun = Flyspeck.lmfun := by
  funext h
  unfold lmfun Flyspeck.lmfun h0 Flyspeck.h0
  norm_num

set_option maxHeartbeats 1600000 in
/-- `TSKAJXY` for the 4-cells. -/
theorem gammaX_four_nonneg (H : Flyspeck.P_pack_nonlinear_non_ox3q1h) {V : Set Space}
    (hP : Packing V) {ul : List Space} (hb : BarV V 3 ul) (hn : ¬ NullSet (mcell 4 V ul))
    (hcrit : criticalEdgeX V (mcell 4 V ul) = ∅) : 0 ≤ gammaX V (mcell 4 V ul) lmfun := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := Marchal1.BARV_3_EXPLICIT V ul hb
  obtain ⟨hg, hc⟩ := gammaX_four_cell hP hb hn
  have hne : (mcell 4 V [u0, u1, u2, u3]).Nonempty := by
    by_contra h
    exact hn (by rw [NullSet, not_nonempty_iff_eq_empty.1 h]; exact measure_empty)
  have hm4 : mcell 4 V [u0, u1, u2, u3] = mcell4 V [u0, u1, u2, u3] := by simp [mcell]
  have hXe : mcell 4 V [u0, u1, u2, u3] = convexHull ℝ ({u0, u1, u2, u3} : Set Space) := by
    rw [hm4]
    unfold mcell4
    rw [if_pos hc]
    congr 1
    ext v
    simp
  have hXm : mcell 4 V [u0, u1, u2, u3] ∈ mcellSet V := ⟨4, _, rfl, hb⟩
  have hVi : ∀ w ∈ [u0, u1, u2, u3], w ∈ V ∧ w ∈ VX V (mcell 4 V [u0, u1, u2, u3]) :=
    fun w hw => by
      have h1 : w ∈ V := hb.subset hw
      have h2 : w ∈ mcell 4 V [u0, u1, u2, u3] :=
        take_mem_mcell hP hb (by norm_num) le_rfl hne (by simpa using hw)
      rw [VX_eq hP hXm hn]
      exact ⟨h1, h1, h2⟩
  have hD : triple (u1 - u0) (u2 - u0) (u3 - u0) ≠ 0 :=
    triple_ne_of_not_null (by rw [← hXe]; exact hn)
  have h01 : u0 ≠ u1 := by intro h; apply hD; rw [h]; tr
  have h02 : u0 ≠ u2 := by intro h; apply hD; rw [h]; tr
  have h03 : u0 ≠ u3 := by intro h; apply hD; rw [h]; tr
  have h23 : u2 ≠ u3 := by intro h; apply hD; rw [h]; tr
  have h13 : u1 ≠ u3 := by intro h; apply hD; rw [h]; tr
  have h12 : u1 ≠ u2 := by intro h; apply hD; rw [h]; tr
  -- the circumradius
  obtain ⟨c, R, hcc⟩ := isCC_take hb (j := 3) le_rfl
  rw [List.take_of_length_le (by simp)] at hcc
  have hm : ∀ w ∈ [u0, u1, u2, u3], dist c w = R := fun w hw => hcc.2 w hw
  have hR : hl [u0, u1, u2, u3] = R := hcc.radV_eq ⟨u0, by simp⟩
  have hR0 : 0 ≤ R := hcc.nonneg ⟨u0, by simp⟩
  rw [hR] at hc
  have hs2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have hR2 : R ^ 2 < 2 := by nlinarith [mul_self_lt_mul_self hR0 hc]
  have h8 : Flyspeck.sqrt8 = 2 * √2 := by
    rw [Flyspeck.Derive.sqrt8_eq, Flyspeck.Derive.sqrt8_two]
  have bd : ∀ u ∈ [u0, u1, u2, u3], ∀ v ∈ [u0, u1, u2, u3], u ≠ v →
      (2 ≤ dist u v ∧ dist u v ≤ Flyspeck.sqrt8) ∧
        ¬ (2 * Flyspeck.hminus ≤ dist u v ∧ dist u v ≤ 2 * Flyspeck.hplus) := by
    intro u hu v hv huv
    refine ⟨⟨hP u (hVi u hu).1 v (hVi v hv).1 huv, ?_⟩, ?_⟩
    · have := dist_triangle u c v
      rw [dist_comm u c, hm u hu, hm v hv] at this
      rw [h8]
      linarith
    · rintro ⟨k1, k2⟩
      have hmem : ({u, v} : Set Space) ∈ criticalEdgeX V (mcell 4 V [u0, u1, u2, u3]) :=
        ⟨u, v, rfl, mem_edgeX_iff.2 ⟨(hVi u hu).2, (hVi v hv).2, huv⟩,
          by rw [hl_pair]; linarith, by rw [hl_pair]; linarith⟩
      rw [hcrit] at hmem
      exact hmem
  have hd : 0 < Flyspeck.delta_y (dist u0 u1) (dist u0 u2) (dist u0 u3) (dist u2 u3)
      (dist u1 u3) (dist u1 u2) := by
    have e := delta_y_triple (u1 - u0) (u2 - u0) (u3 - u0)
    rw [dist_sub_right, dist_sub_right, dist_sub_right, ← dist_eq_norm, ← dist_eq_norm,
      ← dist_eq_norm, dist_comm u1 u0, dist_comm u2 u0, dist_comm u3 u0] at e
    rw [e]
    have := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hD).symm
    linarith
  have hr : Flyspeck.rad2_x (dist u0 u1 * dist u0 u1) (dist u0 u2 * dist u0 u2)
      (dist u0 u3 * dist u0 u3) (dist u2 u3 * dist u2 u3) (dist u1 u3 * dist u1 u3)
      (dist u1 u2 * dist u1 u2) < 2 := by
    rw [circum_rad2 (hm u0 (by simp)) (hm u1 (by simp)) (hm u2 (by simp)) (hm u3 (by simp)) hD]
    exact hR2
  have B1 := bd u0 (by simp) u1 (by simp) h01
  have B2 := bd u0 (by simp) u2 (by simp) h02
  have B3 := bd u0 (by simp) u3 (by simp) h03
  have B4 := bd u2 (by simp) u3 (by simp) h23
  have B5 := bd u1 (by simp) u3 (by simp) h13
  have B6 := bd u1 (by simp) u2 (by simp) h12
  rw [hg, lmfun_fly]
  exact gamma4_nonneg H B1.1 B2.1 B3.1 B4.1 B5.1 B6.1 B1.2 B2.2 B3.2 B4.2 B5.2 B6.2 hd hr

/-- `TSKAJXY` for the cells `mcell k V ul`, `k = 2, 3`, that are not null.  Proved in a later file. -/
def TSKAJXY_23 : Prop :=
  ∀ (V : Set Space) (ul : List Space) (k : ℕ), Saturated V → Packing V → BarV V 3 ul →
    2 ≤ k → k ≤ 3 → ¬ NullSet (mcell k V ul) → criticalEdgeX V (mcell k V ul) = ∅ →
    0 ≤ gammaX V (mcell k V ul) lmfun

/-- `TSKAJXY_concl`, from the 2-cells and the 3-cells. -/
theorem TSKAJXY_of_23 (h : Flyspeck.P_pack_nonlinear_non_ox3q1h → TSKAJXY_23) :
    TSKAJXY_concl := by
  intro H
  refine TSKAJXY_of_234 ?_
  intro V ul k hS hP hb h2 h4 hn hcrit
  rcases Nat.lt_or_ge k 4 with h3 | h3
  · exact h H V ul k hS hP hb h2 (by omega) hn hcrit
  · obtain rfl : k = 4 := by omega
    exact gammaX_four_nonneg H hP hb hn hcrit

end Kepler.Sample
