/-
The first half of the main statement, stage 22: the inequality of the 4-cells, as an inequality
of six real variables (`nonlinear/merge_ineq.hl`, `TSKAJXY_DERIVED4`).

* `gamma4_sym1` ... `gamma4_sym4`: the symmetries of `gamma4fgcy`;
* `wlog6`: `REAL_WLOG_SIMPLEX`;
* `gamma4_ordered`: the cases of Flyspeck, with the inequalities `TSKAJXY-RIBCYXU`,
  `TSKAJXY-IYOUOBF`, `TSKAJXY-WKGUESB`, `TSKAJXY-XLLIPLS`, `TSKAJXY-TADIAMB` and
  `gamma4_two_long`;
* `gamma4_nonneg`: `gamma4fgcy y1 ... y6 lmfun ≥ 0` for edges in `[2, √8]`, none of them
  critical, with `Δ > 0` and the circumradius less than `√2`.
-/
import KeplerSample.Gamma4A

namespace Kepler.Sample
open Real

/-- The hypotheses and the conclusion of `TSKAJXY_DERIVED4`. -/
def G4 (y1 y2 y3 y4 y5 y6 : ℝ) : Prop :=
  (2 ≤ y1 ∧ y1 ≤ Flyspeck.sqrt8) → (2 ≤ y2 ∧ y2 ≤ Flyspeck.sqrt8) →
  (2 ≤ y3 ∧ y3 ≤ Flyspeck.sqrt8) → (2 ≤ y4 ∧ y4 ≤ Flyspeck.sqrt8) →
  (2 ≤ y5 ∧ y5 ≤ Flyspeck.sqrt8) → (2 ≤ y6 ∧ y6 ≤ Flyspeck.sqrt8) →
  ¬ (2 * Flyspeck.hminus ≤ y1 ∧ y1 ≤ 2 * Flyspeck.hplus) →
  ¬ (2 * Flyspeck.hminus ≤ y2 ∧ y2 ≤ 2 * Flyspeck.hplus) →
  ¬ (2 * Flyspeck.hminus ≤ y3 ∧ y3 ≤ 2 * Flyspeck.hplus) →
  ¬ (2 * Flyspeck.hminus ≤ y4 ∧ y4 ≤ 2 * Flyspeck.hplus) →
  ¬ (2 * Flyspeck.hminus ≤ y5 ∧ y5 ≤ 2 * Flyspeck.hplus) →
  ¬ (2 * Flyspeck.hminus ≤ y6 ∧ y6 ≤ 2 * Flyspeck.hplus) →
  0 < Flyspeck.delta_y y1 y2 y3 y4 y5 y6 →
  Flyspeck.rad2_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < 2 →
  0 ≤ Flyspeck.gamma4fgcy y1 y2 y3 y4 y5 y6 Flyspeck.lmfun

set_option maxHeartbeats 1600000 in
theorem gamma4_sym1 (f : ℝ → ℝ) {y1 y2 y3 y4 y5 y6 : ℝ} (p1 : 0 < y1) (p2 : 0 < y2)
    (p3 : 0 < y3) (p4 : 0 < y4) (p5 : 0 < y5) (p6 : 0 < y6)
    (hd : 0 < FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) :
    Flyspeck.gamma4fgcy y2 y1 y3 y5 y4 y6 f = Flyspeck.gamma4fgcy y1 y2 y3 y4 y5 y6 f := by
  have dz : FS.delta_x (y2 * y2) (y1 * y1) (y3 * y3) (y5 * y5) (y4 * y4) (y6 * y6) =
      FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
    unfold FS.delta_x
    ring
  have hv : FS.vol_x (y2 * y2) (y1 * y1) (y3 * y3) (y5 * y5) (y4 * y4) (y6 * y6) =
      FS.vol_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
    unfold FS.vol_x
    rw [dz]
  have c3 : FS.dih_x (y3 * y3) (y2 * y2) (y1 * y1) (y6 * y6) (y5 * y5) (y4 * y4) = FS.dih_x (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5) :=
    Flyspeck.Derive.dih_x_congr (by unfold FS.delta_x4; ring) (by unfold FS.delta_x; ring)
  have c6 : FS.dih_x (y6 * y6) (y2 * y2) (y4 * y4) (y3 * y3) (y5 * y5) (y1 * y1) = FS.dih_x (y6 * y6) (y1 * y1) (y5 * y5) (y3 * y3) (y4 * y4) (y2 * y2) :=
    Flyspeck.Derive.dih_x_congr (by unfold FS.delta_x4; ring) (by unfold FS.delta_x; ring)
  rw [Flyspeck.Derive.gamma4fgcy_eq f p2 p1 p3 p5 p4 p6 (by rw [dz]; exact hd),
    Flyspeck.Derive.gamma4fgcy_eq f p1 p2 p3 p4 p5 p6 hd, hv, c3, c6]
  ring

theorem G4_sym1 (y1 y2 y3 y4 y5 y6 : ℝ) (h : G4 y2 y1 y3 y5 y4 y6) : G4 y1 y2 y3 y4 y5 y6 := by
  intro b1 b2 b3 b4 b5 b6 c1 c2 c3 c4 c5 c6 hd hr
  have p1 : 0 < y1 := by linarith [b1.1]
  have p2 : 0 < y2 := by linarith [b2.1]
  have p3 : 0 < y3 := by linarith [b3.1]
  have p4 : 0 < y4 := by linarith [b4.1]
  have p5 : 0 < y5 := by linarith [b5.1]
  have p6 : 0 < y6 := by linarith [b6.1]
  have hdF : 0 < FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
    unfold Flyspeck.delta_y at hd
    rwa [Flyspeck.Derive.delta_x_eq] at hd
  have e1 : Flyspeck.delta_y y2 y1 y3 y5 y4 y6 = Flyspeck.delta_y y1 y2 y3 y4 y5 y6 := by
    unfold Flyspeck.delta_y Flyspeck.delta_x
    ring
  have e2 : Flyspeck.rad2_x (y2 * y2) (y1 * y1) (y3 * y3) (y5 * y5) (y4 * y4) (y6 * y6) =
      Flyspeck.rad2_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
    have r1 : Flyspeck.rho_x (y2 * y2) (y1 * y1) (y3 * y3) (y5 * y5) (y4 * y4) (y6 * y6) =
        Flyspeck.rho_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
      unfold Flyspeck.rho_x
      ring
    have r2 : Flyspeck.delta_x (y2 * y2) (y1 * y1) (y3 * y3) (y5 * y5) (y4 * y4) (y6 * y6) =
        Flyspeck.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
      unfold Flyspeck.delta_x
      ring
    unfold Flyspeck.rad2_x
    rw [r1, r2]
  rw [← gamma4_sym1 Flyspeck.lmfun p1 p2 p3 p4 p5 p6 hdF]
  exact h b2 b1 b3 b5 b4 b6 c2 c1 c3 c5 c4 c6 (by rw [e1]; exact hd)
    (by rw [e2]; exact hr)

set_option maxHeartbeats 1600000 in
theorem gamma4_sym2 (f : ℝ → ℝ) {y1 y2 y3 y4 y5 y6 : ℝ} (p1 : 0 < y1) (p2 : 0 < y2)
    (p3 : 0 < y3) (p4 : 0 < y4) (p5 : 0 < y5) (p6 : 0 < y6)
    (hd : 0 < FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) :
    Flyspeck.gamma4fgcy y1 y3 y2 y4 y6 y5 f = Flyspeck.gamma4fgcy y1 y2 y3 y4 y5 y6 f := by
  have dz : FS.delta_x (y1 * y1) (y3 * y3) (y2 * y2) (y4 * y4) (y6 * y6) (y5 * y5) =
      FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
    unfold FS.delta_x
    ring
  have hv : FS.vol_x (y1 * y1) (y3 * y3) (y2 * y2) (y4 * y4) (y6 * y6) (y5 * y5) =
      FS.vol_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
    unfold FS.vol_x
    rw [dz]
  have c1 : FS.dih_x (y1 * y1) (y3 * y3) (y2 * y2) (y4 * y4) (y6 * y6) (y5 * y5) = FS.dih_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) :=
    Flyspeck.Derive.dih_x_congr (by unfold FS.delta_x4; ring) (by unfold FS.delta_x; ring)
  have c4 : FS.dih_x (y4 * y4) (y3 * y3) (y5 * y5) (y1 * y1) (y6 * y6) (y2 * y2) = FS.dih_x (y4 * y4) (y2 * y2) (y6 * y6) (y1 * y1) (y5 * y5) (y3 * y3) :=
    Flyspeck.Derive.dih_x_congr (by unfold FS.delta_x4; ring) (by unfold FS.delta_x; ring)
  rw [Flyspeck.Derive.gamma4fgcy_eq f p1 p3 p2 p4 p6 p5 (by rw [dz]; exact hd),
    Flyspeck.Derive.gamma4fgcy_eq f p1 p2 p3 p4 p5 p6 hd, hv, c1, c4]
  ring

theorem G4_sym2 (y1 y2 y3 y4 y5 y6 : ℝ) (h : G4 y1 y3 y2 y4 y6 y5) : G4 y1 y2 y3 y4 y5 y6 := by
  intro b1 b2 b3 b4 b5 b6 c1 c2 c3 c4 c5 c6 hd hr
  have p1 : 0 < y1 := by linarith [b1.1]
  have p2 : 0 < y2 := by linarith [b2.1]
  have p3 : 0 < y3 := by linarith [b3.1]
  have p4 : 0 < y4 := by linarith [b4.1]
  have p5 : 0 < y5 := by linarith [b5.1]
  have p6 : 0 < y6 := by linarith [b6.1]
  have hdF : 0 < FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
    unfold Flyspeck.delta_y at hd
    rwa [Flyspeck.Derive.delta_x_eq] at hd
  have e1 : Flyspeck.delta_y y1 y3 y2 y4 y6 y5 = Flyspeck.delta_y y1 y2 y3 y4 y5 y6 := by
    unfold Flyspeck.delta_y Flyspeck.delta_x
    ring
  have e2 : Flyspeck.rad2_x (y1 * y1) (y3 * y3) (y2 * y2) (y4 * y4) (y6 * y6) (y5 * y5) =
      Flyspeck.rad2_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
    have r1 : Flyspeck.rho_x (y1 * y1) (y3 * y3) (y2 * y2) (y4 * y4) (y6 * y6) (y5 * y5) =
        Flyspeck.rho_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
      unfold Flyspeck.rho_x
      ring
    have r2 : Flyspeck.delta_x (y1 * y1) (y3 * y3) (y2 * y2) (y4 * y4) (y6 * y6) (y5 * y5) =
        Flyspeck.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
      unfold Flyspeck.delta_x
      ring
    unfold Flyspeck.rad2_x
    rw [r1, r2]
  rw [← gamma4_sym2 Flyspeck.lmfun p1 p2 p3 p4 p5 p6 hdF]
  exact h b1 b3 b2 b4 b6 b5 c1 c3 c2 c4 c6 c5 (by rw [e1]; exact hd)
    (by rw [e2]; exact hr)

set_option maxHeartbeats 1600000 in
theorem gamma4_sym3 (f : ℝ → ℝ) {y1 y2 y3 y4 y5 y6 : ℝ} (p1 : 0 < y1) (p2 : 0 < y2)
    (p3 : 0 < y3) (p4 : 0 < y4) (p5 : 0 < y5) (p6 : 0 < y6)
    (hd : 0 < FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) :
    Flyspeck.gamma4fgcy y5 y4 y3 y2 y1 y6 f = Flyspeck.gamma4fgcy y1 y2 y3 y4 y5 y6 f := by
  have dz : FS.delta_x (y5 * y5) (y4 * y4) (y3 * y3) (y2 * y2) (y1 * y1) (y6 * y6) =
      FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
    unfold FS.delta_x
    ring
  have hv : FS.vol_x (y5 * y5) (y4 * y4) (y3 * y3) (y2 * y2) (y1 * y1) (y6 * y6) =
      FS.vol_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
    unfold FS.vol_x
    rw [dz]
  have c1 : FS.dih_x (y5 * y5) (y4 * y4) (y3 * y3) (y2 * y2) (y1 * y1) (y6 * y6) = FS.dih_x (y5 * y5) (y1 * y1) (y6 * y6) (y2 * y2) (y4 * y4) (y3 * y3) :=
    Flyspeck.Derive.dih_x_congr (by unfold FS.delta_x4; ring) (by unfold FS.delta_x; ring)
  have c2 : FS.dih_x (y4 * y4) (y5 * y5) (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) = FS.dih_x (y4 * y4) (y2 * y2) (y6 * y6) (y1 * y1) (y5 * y5) (y3 * y3) :=
    Flyspeck.Derive.dih_x_congr (by unfold FS.delta_x4; ring) (by unfold FS.delta_x; ring)
  have c3 : FS.dih_x (y3 * y3) (y5 * y5) (y4 * y4) (y6 * y6) (y2 * y2) (y1 * y1) = FS.dih_x (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5) :=
    Flyspeck.Derive.dih_x_congr (by unfold FS.delta_x4; ring) (by unfold FS.delta_x; ring)
  have c4 : FS.dih_x (y2 * y2) (y4 * y4) (y6 * y6) (y5 * y5) (y1 * y1) (y3 * y3) = FS.dih_x (y2 * y2) (y1 * y1) (y3 * y3) (y5 * y5) (y4 * y4) (y6 * y6) :=
    Flyspeck.Derive.dih_x_congr (by unfold FS.delta_x4; ring) (by unfold FS.delta_x; ring)
  have c5 : FS.dih_x (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) (y2 * y2) (y3 * y3) = FS.dih_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) :=
    Flyspeck.Derive.dih_x_congr (by unfold FS.delta_x4; ring) (by unfold FS.delta_x; ring)
  have c6 : FS.dih_x (y6 * y6) (y5 * y5) (y1 * y1) (y3 * y3) (y2 * y2) (y4 * y4) = FS.dih_x (y6 * y6) (y1 * y1) (y5 * y5) (y3 * y3) (y4 * y4) (y2 * y2) :=
    Flyspeck.Derive.dih_x_congr (by unfold FS.delta_x4; ring) (by unfold FS.delta_x; ring)
  rw [Flyspeck.Derive.gamma4fgcy_eq f p5 p4 p3 p2 p1 p6 (by rw [dz]; exact hd),
    Flyspeck.Derive.gamma4fgcy_eq f p1 p2 p3 p4 p5 p6 hd, hv, c1, c2, c3, c4, c5, c6]
  ring

theorem G4_sym3 (y1 y2 y3 y4 y5 y6 : ℝ) (h : G4 y5 y4 y3 y2 y1 y6) : G4 y1 y2 y3 y4 y5 y6 := by
  intro b1 b2 b3 b4 b5 b6 c1 c2 c3 c4 c5 c6 hd hr
  have p1 : 0 < y1 := by linarith [b1.1]
  have p2 : 0 < y2 := by linarith [b2.1]
  have p3 : 0 < y3 := by linarith [b3.1]
  have p4 : 0 < y4 := by linarith [b4.1]
  have p5 : 0 < y5 := by linarith [b5.1]
  have p6 : 0 < y6 := by linarith [b6.1]
  have hdF : 0 < FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
    unfold Flyspeck.delta_y at hd
    rwa [Flyspeck.Derive.delta_x_eq] at hd
  have e1 : Flyspeck.delta_y y5 y4 y3 y2 y1 y6 = Flyspeck.delta_y y1 y2 y3 y4 y5 y6 := by
    unfold Flyspeck.delta_y Flyspeck.delta_x
    ring
  have e2 : Flyspeck.rad2_x (y5 * y5) (y4 * y4) (y3 * y3) (y2 * y2) (y1 * y1) (y6 * y6) =
      Flyspeck.rad2_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
    have r1 : Flyspeck.rho_x (y5 * y5) (y4 * y4) (y3 * y3) (y2 * y2) (y1 * y1) (y6 * y6) =
        Flyspeck.rho_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
      unfold Flyspeck.rho_x
      ring
    have r2 : Flyspeck.delta_x (y5 * y5) (y4 * y4) (y3 * y3) (y2 * y2) (y1 * y1) (y6 * y6) =
        Flyspeck.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
      unfold Flyspeck.delta_x
      ring
    unfold Flyspeck.rad2_x
    rw [r1, r2]
  rw [← gamma4_sym3 Flyspeck.lmfun p1 p2 p3 p4 p5 p6 hdF]
  exact h b5 b4 b3 b2 b1 b6 c5 c4 c3 c2 c1 c6 (by rw [e1]; exact hd)
    (by rw [e2]; exact hr)

set_option maxHeartbeats 1600000 in
theorem gamma4_sym4 (f : ℝ → ℝ) {y1 y2 y3 y4 y5 y6 : ℝ} (p1 : 0 < y1) (p2 : 0 < y2)
    (p3 : 0 < y3) (p4 : 0 < y4) (p5 : 0 < y5) (p6 : 0 < y6)
    (hd : 0 < FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) :
    Flyspeck.gamma4fgcy y1 y6 y5 y4 y3 y2 f = Flyspeck.gamma4fgcy y1 y2 y3 y4 y5 y6 f := by
  have dz : FS.delta_x (y1 * y1) (y6 * y6) (y5 * y5) (y4 * y4) (y3 * y3) (y2 * y2) =
      FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
    unfold FS.delta_x
    ring
  have hv : FS.vol_x (y1 * y1) (y6 * y6) (y5 * y5) (y4 * y4) (y3 * y3) (y2 * y2) =
      FS.vol_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
    unfold FS.vol_x
    rw [dz]
  have c1 : FS.dih_x (y1 * y1) (y6 * y6) (y5 * y5) (y4 * y4) (y3 * y3) (y2 * y2) = FS.dih_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) :=
    Flyspeck.Derive.dih_x_congr (by unfold FS.delta_x4; ring) (by unfold FS.delta_x; ring)
  have c4 : FS.dih_x (y4 * y4) (y6 * y6) (y2 * y2) (y1 * y1) (y3 * y3) (y5 * y5) = FS.dih_x (y4 * y4) (y2 * y2) (y6 * y6) (y1 * y1) (y5 * y5) (y3 * y3) :=
    Flyspeck.Derive.dih_x_congr (by unfold FS.delta_x4; ring) (by unfold FS.delta_x; ring)
  rw [Flyspeck.Derive.gamma4fgcy_eq f p1 p6 p5 p4 p3 p2 (by rw [dz]; exact hd),
    Flyspeck.Derive.gamma4fgcy_eq f p1 p2 p3 p4 p5 p6 hd, hv, c1, c4]
  ring

theorem G4_sym4 (y1 y2 y3 y4 y5 y6 : ℝ) (h : G4 y1 y6 y5 y4 y3 y2) : G4 y1 y2 y3 y4 y5 y6 := by
  intro b1 b2 b3 b4 b5 b6 c1 c2 c3 c4 c5 c6 hd hr
  have p1 : 0 < y1 := by linarith [b1.1]
  have p2 : 0 < y2 := by linarith [b2.1]
  have p3 : 0 < y3 := by linarith [b3.1]
  have p4 : 0 < y4 := by linarith [b4.1]
  have p5 : 0 < y5 := by linarith [b5.1]
  have p6 : 0 < y6 := by linarith [b6.1]
  have hdF : 0 < FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
    unfold Flyspeck.delta_y at hd
    rwa [Flyspeck.Derive.delta_x_eq] at hd
  have e1 : Flyspeck.delta_y y1 y6 y5 y4 y3 y2 = Flyspeck.delta_y y1 y2 y3 y4 y5 y6 := by
    unfold Flyspeck.delta_y Flyspeck.delta_x
    ring
  have e2 : Flyspeck.rad2_x (y1 * y1) (y6 * y6) (y5 * y5) (y4 * y4) (y3 * y3) (y2 * y2) =
      Flyspeck.rad2_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
    have r1 : Flyspeck.rho_x (y1 * y1) (y6 * y6) (y5 * y5) (y4 * y4) (y3 * y3) (y2 * y2) =
        Flyspeck.rho_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
      unfold Flyspeck.rho_x
      ring
    have r2 : Flyspeck.delta_x (y1 * y1) (y6 * y6) (y5 * y5) (y4 * y4) (y3 * y3) (y2 * y2) =
        Flyspeck.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
      unfold Flyspeck.delta_x
      ring
    unfold Flyspeck.rad2_x
    rw [r1, r2]
  rw [← gamma4_sym4 Flyspeck.lmfun p1 p2 p3 p4 p5 p6 hdF]
  exact h b1 b6 b5 b4 b3 b2 c1 c6 c5 c4 c3 c2 (by rw [e1]; exact hd)
    (by rw [e2]; exact hr)

theorem max4 (a b c d : ℝ) : (b ≤ a ∧ c ≤ a ∧ d ≤ a) ∨ (a ≤ b ∧ c ≤ b ∧ d ≤ b) ∨
    (a ≤ c ∧ b ≤ c ∧ d ≤ c) ∨ (a ≤ d ∧ b ≤ d ∧ c ≤ d) := by
  rcases le_total a b with h1 | h1 <;> rcases le_total a c with h2 | h2 <;>
    rcases le_total a d with h3 | h3 <;> rcases le_total b c with h4 | h4 <;>
    rcases le_total b d with h5 | h5 <;> rcases le_total c d with h6 | h6 <;>
    first
      | exact Or.inl ⟨by linarith, by linarith, by linarith⟩
      | exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith, by linarith⟩))

/-- `REAL_WLOG_SIMPLEX`. -/
theorem wlog6 (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop)
    (s1 : ∀ y1 y2 y3 y4 y5 y6, P y2 y1 y3 y5 y4 y6 → P y1 y2 y3 y4 y5 y6)
    (s2 : ∀ y1 y2 y3 y4 y5 y6, P y1 y3 y2 y4 y6 y5 → P y1 y2 y3 y4 y5 y6)
    (s3 : ∀ y1 y2 y3 y4 y5 y6, P y5 y4 y3 y2 y1 y6 → P y1 y2 y3 y4 y5 y6)
    (s4 : ∀ y1 y2 y3 y4 y5 y6, P y1 y6 y5 y4 y3 y2 → P y1 y2 y3 y4 y5 y6)
    (h : ∀ y1 y2 y3 y4 y5 y6, y6 ≤ y1 → y5 ≤ y1 → y4 ≤ y1 → y3 ≤ y1 → y2 ≤ y1 → y3 ≤ y2 →
      y5 ≤ y2 → y6 ≤ y2 → P y1 y2 y3 y4 y5 y6) :
    ∀ y1 y2 y3 y4 y5 y6, P y1 y2 y3 y4 y5 y6 := by
  have hB : ∀ y1 y2 y3 y4 y5 y6, y6 ≤ y1 → y5 ≤ y1 → y4 ≤ y1 → y3 ≤ y1 → y2 ≤ y1 →
      P y1 y2 y3 y4 y5 y6 := by
    intro y1 y2 y3 y4 y5 y6 o6 o5 o4 o3 o2
    rcases max4 y2 y3 y5 y6 with m | m | m | m
    · exact h y1 y2 y3 y4 y5 y6 o6 o5 o4 o3 o2 m.1 m.2.1 m.2.2
    · exact s2 _ _ _ _ _ _ (h y1 y3 y2 y4 y6 y5 o5 o6 o4 o2 o3 m.1 m.2.2 m.2.1)
    · exact s2 _ _ _ _ _ _ (s4 _ _ _ _ _ _ (h y1 y5 y6 y4 y2 y3 o3 o2 o4 o6 o5 m.2.2 m.1
        m.2.1))
    · exact s4 _ _ _ _ _ _ (h y1 y6 y5 y4 y3 y2 o2 o3 o4 o5 o6 m.2.2 m.2.1 m.1)
  intro y1 y2 y3 y4 y5 y6
  rcases max4 y1 y2 y3 y4 with m | m | m | m
  · rcases max4 y1 y5 y6 y1 with n | n | n | n
    · exact hB y1 y2 y3 y4 y5 y6 n.2.1 n.1 m.2.2 m.2.1 m.1
    · exact s3 _ _ _ _ _ _ (hB y5 y4 y3 y2 y1 y6 n.2.1 n.1 (by linarith [m.1])
        (by linarith [m.2.1]) (by linarith [m.2.2]))
    · exact s2 _ _ _ _ _ _ (s3 _ _ _ _ _ _ (hB y6 y4 y2 y3 y1 y5 n.2.1 n.1
        (by linarith [m.2.1]) (by linarith [m.1]) (by linarith [m.2.2])))
    · exact hB y1 y2 y3 y4 y5 y6 n.2.2 n.2.1 m.2.2 m.2.1 m.1
  · rcases max4 y2 y5 y6 y2 with n | n | n | n
    · exact s1 _ _ _ _ _ _ (hB y2 y1 y3 y5 y4 y6 n.2.1 m.2.2 n.1 m.2.1 m.1)
    · exact s3 _ _ _ _ _ _ (hB y5 y4 y3 y2 y1 y6 n.2.1 (by linarith [m.1]) n.1
        (by linarith [m.2.1]) (by linarith [m.2.2]))
    · exact s2 _ _ _ _ _ _ (s3 _ _ _ _ _ _ (hB y6 y4 y2 y3 y1 y5 n.2.1 (by linarith [m.1])
        (by linarith [m.2.1]) n.1 (by linarith [m.2.2])))
    · exact s1 _ _ _ _ _ _ (hB y2 y1 y3 y5 y4 y6 n.2.2 m.2.2 n.2.1 m.2.1 m.1)
  · rcases max4 y3 y5 y6 y3 with n | n | n | n
    · exact s2 _ _ _ _ _ _ (s1 _ _ _ _ _ _ (hB y3 y1 y2 y6 y4 y5 n.1 m.2.2 n.2.1 m.2.1 m.1))
    · exact s3 _ _ _ _ _ _ (hB y5 y4 y3 y2 y1 y6 n.2.1 (by linarith [m.1])
        (by linarith [m.2.1]) n.1 (by linarith [m.2.2]))
    · exact s2 _ _ _ _ _ _ (s3 _ _ _ _ _ _ (hB y6 y4 y2 y3 y1 y5 n.2.1 (by linarith [m.1])
        n.1 (by linarith [m.2.1]) (by linarith [m.2.2])))
    · exact s2 _ _ _ _ _ _ (s1 _ _ _ _ _ _ (hB y3 y1 y2 y6 y4 y5 n.2.1 m.2.2 n.2.2 m.2.1 m.1))
  · rcases max4 y4 y5 y6 y4 with n | n | n | n
    · exact s3 _ _ _ _ _ _ (s1 _ _ _ _ _ _ (hB y4 y5 y3 y1 y2 y6 n.2.1 m.2.1 m.1 m.2.2 n.1))
    · exact s3 _ _ _ _ _ _ (hB y5 y4 y3 y2 y1 y6 n.2.1 (by linarith [m.1])
        (by linarith [m.2.1]) (by linarith [m.2.2]) n.1)
    · exact s2 _ _ _ _ _ _ (s3 _ _ _ _ _ _ (hB y6 y4 y2 y3 y1 y5 n.2.1 (by linarith [m.1])
        (by linarith [m.2.2]) (by linarith [m.2.1]) n.1))
    · exact s3 _ _ _ _ _ _ (s1 _ _ _ _ _ _ (hB y4 y5 y3 y1 y2 y6 n.2.2 m.2.1 m.1 m.2.2 n.2.1))

section ordered
variable (H : Flyspeck.P_pack_nonlinear_non_ox3q1h)
include H

set_option maxHeartbeats 1600000 in
theorem gamma4_ordered (y1 y2 y3 y4 y5 y6 : ℝ) (o61 : y6 ≤ y1) (o51 : y5 ≤ y1) (o41 : y4 ≤ y1)
    (o31 : y3 ≤ y1) (o21 : y2 ≤ y1) (o32 : y3 ≤ y2) (o52 : y5 ≤ y2) (o62 : y6 ≤ y2) :
    G4 y1 y2 y3 y4 y5 y6 := by
  intro b1 b2 b3 b4 b5 b6 c1 c2 c3 c4 c5 c6 hd hr
  by_cases h1 : y1 ≤ 2 * Flyspeck.hminus
  · by_cases h1' : y1 ≤ 2001 / 1000
    · have R := H.TSKAJXY_RIBCYXU_sharp y1 y2 y3 y4 y5 y6
      simp only [Flyspeck.ineq] at R
      exact R ⟨b1.1, h1'⟩ ⟨b2.1, by linarith⟩ ⟨b3.1, by linarith⟩ ⟨b4.1, by linarith⟩
        ⟨b5.1, by linarith⟩ ⟨b6.1, by linarith⟩
    · rw [not_le] at h1'
      have R := H.TSKAJXY_RIBCYXU_sym y1 y2 y3 y4 y5 y6
      simp only [Flyspeck.ineq] at R
      rcases R ⟨h1'.le, h1⟩ ⟨b2.1, by linarith⟩ ⟨b3.1, by linarith⟩ ⟨b4.1, by linarith⟩
        ⟨b5.1, by linarith⟩ ⟨b6.1, by linarith⟩ with g | g | g | g | g | g | g | g | g <;>
      first
        | exact le_of_lt g
        | (exfalso; linarith)
  · rw [not_le] at h1
    have h1p : 2 * Flyspeck.hplus < y1 := by
      by_contra hc
      exact c1 ⟨h1.le, not_lt.1 hc⟩
    have h2 : y2 ≤ 2 * Flyspeck.hminus := by
      by_contra hc
      rw [not_le] at hc
      have h2p : 2 * Flyspeck.hplus < y2 := by
        by_contra hc'
        exact c2 ⟨hc.le, not_lt.1 hc'⟩
      have T := H.TSKAJXY_TADIAMB y1 y2 y3 y4 y5 y6
      simp only [Flyspeck.ineq, Flyspeck.y_of_x] at T
      have := T ⟨h1p.le, b1.2⟩ ⟨h2p.le, b2.2⟩ b3 b4 b5 b6
      linarith
    by_cases h4 : y4 ≤ 2 * Flyspeck.hminus
    · by_cases h2' : y2 ≤ 2001 / 1000
      · have R := H.TSKAJXY_IYOUOBF_sharp_v2 y1 y2 y3 y4 y5 y6
        simp only [Flyspeck.ineq] at R
        exact R ⟨h1p.le, b1.2⟩ ⟨b2.1, h2'⟩ ⟨b3.1, by linarith⟩ ⟨b4.1, h4⟩ ⟨b5.1, by linarith⟩
          ⟨b6.1, by linarith⟩
      · rw [not_le] at h2'
        have R := H.TSKAJXY_IYOUOBF_sym y1 y2 y3 y4 y5 y6
        simp only [Flyspeck.ineq] at R
        rcases R ⟨h1p.le, b1.2⟩ ⟨h2'.le, h2⟩ ⟨b3.1, by linarith⟩ ⟨b4.1, h4⟩
          ⟨b5.1, by linarith⟩ ⟨b6.1, by linarith⟩ with g | g | g | g <;>
        first
          | exact g
          | (exfalso; linarith)
    · rw [not_le] at h4
      have h4p : 2 * Flyspeck.hplus < y4 := by
        by_contra hc
        exact c4 ⟨h4.le, not_lt.1 hc⟩
      by_cases h2' : 201 / 100 ≤ y2
      · have R := H.TSKAJXY_WKGUESB_sym y1 y2 y3 y4 y5 y6
        simp only [Flyspeck.ineq] at R
        rcases R ⟨h1p.le, b1.2⟩ ⟨h2', h2⟩ ⟨b3.1, by linarith⟩ ⟨h4p.le, b4.2⟩
          ⟨b5.1, by linarith⟩ ⟨b6.1, by linarith⟩ with g | g | g | g | g <;>
        first
          | exact le_of_lt g
          | (exfalso; linarith)
      · rw [not_le] at h2'
        by_cases h48 : y4 ≤ 14 / 5
        · have R := H.TSKAJXY_XLLIPLS y1 y2 y3 y4 y5 y6
          simp only [Flyspeck.ineq] at R
          exact le_of_lt (R ⟨h1p.le, b1.2⟩ ⟨b2.1, h2'.le⟩ ⟨b3.1, by linarith⟩ ⟨h4p.le, h48⟩
            ⟨b5.1, by linarith⟩ ⟨b6.1, by linarith⟩)
        · rw [not_le] at h48
          exact gamma4_two_long H ⟨by linarith, b1.2⟩ ⟨b2.1, h2'.le⟩ ⟨b3.1, by linarith⟩
            ⟨h48.le, b4.2⟩ ⟨b5.1, by linarith⟩ ⟨b6.1, by linarith⟩ hd

/-- `TSKAJXY_DERIVED4`. -/
theorem gamma4_nonneg {y1 y2 y3 y4 y5 y6 : ℝ} (b1 : 2 ≤ y1 ∧ y1 ≤ Flyspeck.sqrt8)
    (b2 : 2 ≤ y2 ∧ y2 ≤ Flyspeck.sqrt8) (b3 : 2 ≤ y3 ∧ y3 ≤ Flyspeck.sqrt8)
    (b4 : 2 ≤ y4 ∧ y4 ≤ Flyspeck.sqrt8) (b5 : 2 ≤ y5 ∧ y5 ≤ Flyspeck.sqrt8)
    (b6 : 2 ≤ y6 ∧ y6 ≤ Flyspeck.sqrt8)
    (c1 : ¬ (2 * Flyspeck.hminus ≤ y1 ∧ y1 ≤ 2 * Flyspeck.hplus))
    (c2 : ¬ (2 * Flyspeck.hminus ≤ y2 ∧ y2 ≤ 2 * Flyspeck.hplus))
    (c3 : ¬ (2 * Flyspeck.hminus ≤ y3 ∧ y3 ≤ 2 * Flyspeck.hplus))
    (c4 : ¬ (2 * Flyspeck.hminus ≤ y4 ∧ y4 ≤ 2 * Flyspeck.hplus))
    (c5 : ¬ (2 * Flyspeck.hminus ≤ y5 ∧ y5 ≤ 2 * Flyspeck.hplus))
    (c6 : ¬ (2 * Flyspeck.hminus ≤ y6 ∧ y6 ≤ 2 * Flyspeck.hplus))
    (hd : 0 < Flyspeck.delta_y y1 y2 y3 y4 y5 y6)
    (hr : Flyspeck.rad2_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < 2) :
    0 ≤ Flyspeck.gamma4fgcy y1 y2 y3 y4 y5 y6 Flyspeck.lmfun :=
  wlog6 G4 G4_sym1 G4_sym2 G4_sym3 G4_sym4 (gamma4_ordered H) y1 y2 y3 y4 y5 y6 b1 b2 b3 b4 b5
    b6 c1 c2 c3 c4 c5 c6 hd hr

end ordered

end Kepler.Sample
