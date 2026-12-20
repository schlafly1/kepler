/-
The first half of the main statement, stage 43: the fourth length of a block without a
4-cell (for `OXLZLEZ`; Flyspeck `EDGE_LE_2RAD`, `RAD2_Y_SQRT8`, `DIH_Y_LT_PI`, `WEDGE3_Y4` in
`packing/OXLZLEZ3.hl`, with other proofs).

* `rad2_sqrt8`: `rad2_x` is at least `2` when the fourth length is `√8`.
* `dih_y_lt_pi`: `dih_y < π` when `Δ > 0`.
* `LeafEnum.block_y4`: for a block without a 4-cell there is a length `y4` in `[2, √8]` with
  `dih_y` of the six lengths at most the angle of the block and `rad2_x` at least `2`; it is
  the distance of the two leaves when the angle is less than `π` and the distance is at most
  `√8`.
-/
import KeplerSample.TetraBar

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

/-- `EDGE_LE_2RAD`, `RAD2_Y_SQRT8`. -/
theorem rad2_sqrt8 {x1 x2 x3 x5 x6 : ℝ} (hd : 0 < FS.delta_x x1 x2 x3 8 x5 x6)
    (h5 : 4 ≤ x5 ∧ x5 ≤ 8) (h6 : 4 ≤ x6 ∧ x6 ≤ 8) :
    2 ≤ Flyspeck.rad2_x x1 x2 x3 8 x5 x6 := by
  rw [Flyspeck.Derive.rad2_x_eq]
  unfold FS.rad2_x
  rw [le_div_iff₀ (by positivity)]
  have hu : 0 < 4 * x5 * x6 - (8 - x5 - x6) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 h5.1) (sub_nonneg.2 h6.1),
      mul_nonneg (sub_nonneg.2 h5.2) (sub_nonneg.2 h6.2), h5.1, h6.1, h5.2, h6.2]
  have key : (4 * x5 * x6 - (8 - x5 - x6) ^ 2) *
      (FS.rho_x x1 x2 x3 8 x5 x6 - 8 * FS.delta_x x1 x2 x3 8 x5 x6) =
      (x1 * 8 * x5 + x1 * x6 * 8 + x2 * x6 * x5 + x2 * 8 * x5 + x5 * x3 * x6 + x3 * 8 * x6 -
        2 * x5 * x6 * 8 - x1 * 8 * 8 - x2 * x5 * x5 - x3 * x6 * x6) ^ 2 +
      FS.delta_x x1 x2 x3 8 x5 x6 * 8 * (8 - x5 - x6) ^ 2 := by
    unfold FS.rho_x FS.delta_x
    ring
  have hnn : 0 ≤ (4 * x5 * x6 - (8 - x5 - x6) ^ 2) *
      (FS.rho_x x1 x2 x3 8 x5 x6 - 8 * FS.delta_x x1 x2 x3 8 x5 x6) := by
    rw [key]
    positivity
  have := nonneg_of_mul_nonneg_right hnn hu
  linarith

/-- `DIH_Y_LT_PI`. -/
theorem dih_y_lt_pi {y1 y2 y3 y4 y5 y6 : ℝ} (h1 : 0 < y1)
    (hd : 0 < FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) :
    Flyspeck.dih_y y1 y2 y3 y4 y5 y6 < π := by
  rw [Flyspeck.Derive.dih_y_eq h1 hd]
  unfold FS.dih_x
  linarith [Real.arctan_lt_pi_div_two
    (-FS.delta_x4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) /
      √(4 * (y1 * y1) * FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)))]

namespace LeafEnum

variable {V : Set Space} {u v : Space} {n : ℕ} {f : ℕ → Space}

set_option maxHeartbeats 1600000 in
/-- `WEDGE3_Y4`. -/
theorem block_y4 (E : LeafEnum V u v n f) (H : Flyspeck.P_pack_nonlinear_non_ox3q1h)
    (hP : Packing V) (hS : Saturated V) (hlo : Flyspeck.hminus ≤ hl [u, v])
    (hhi : hl [u, v] ≤ Flyspeck.hplus) {i : ℕ} (hi : i < n) (h4 : ¬ E.four0 i) :
    ∃ y4 : ℝ, 2 ≤ y4 ∧ y4 ≤ Flyspeck.sqrt8 ∧
      Flyspeck.dih_y (dist u v) (dist u (f i)) (dist u (f (i + 1))) y4 (dist v (f (i + 1)))
        (dist v (f i)) ≤ E.hi i - az u v (f 0) (f i) ∧
      2 ≤ Flyspeck.rad2_x (dist u v * dist u v) (dist u (f i) * dist u (f i))
        (dist u (f (i + 1)) * dist u (f (i + 1))) (y4 * y4)
        (dist v (f (i + 1)) * dist v (f (i + 1))) (dist v (f i) * dist v (f i)) ∧
      (E.hi i - az u v (f 0) (f i) < π → dist (f i) (f (i + 1)) ≤ Flyspeck.sqrt8 →
        y4 = dist (f i) (f (i + 1))) := by
  obtain ⟨-, -, bA1, bA2, -⟩ := E.cellA_explicit H hP hS hi h4
  obtain ⟨-, -, bB1, bB2, -⟩ := E.cellB_explicit H hP hS hi h4
  rw [hl_pair] at hlo hhi
  have hm := Flyspeck.Derive.hminus_lo
  have s8 := Flyspeck.Derive.sqrt8_gt
  have s8s := Flyspeck.Derive.sqrt8_mul_self
  have h1 : 0 < dist u v := by linarith
  have hdel : ∀ y4 : ℝ, 2 ≤ y4 → y4 ≤ Flyspeck.sqrt8 →
      0 < FS.delta_x (dist u v * dist u v) (dist u (f i) * dist u (f i))
        (dist u (f (i + 1)) * dist u (f (i + 1))) (y4 * y4)
        (dist v (f (i + 1)) * dist v (f (i + 1))) (dist v (f i) * dist v (f i)) := by
    intro y4 a b
    have r := H.FWGKMBZ (dist u v) (dist u (f i)) (dist u (f (i + 1))) y4
      (dist v (f (i + 1))) (dist v (f i))
    simp only [Flyspeck.ineq, Flyspeck.y_of_x] at r
    have := r ⟨by linarith, by linarith⟩ bA1 bB1 ⟨a, b⟩ bB2 bA2
    rw [Flyspeck.Derive.delta_x_eq] at this
    exact this
  have h8 : (2 : ℝ) ≤ Flyspeck.sqrt8 := by linarith
  have sq : ∀ {y : ℝ}, 2 ≤ y → y ≤ Flyspeck.sqrt8 → 4 ≤ y * y ∧ y * y ≤ 8 := by
    intro y a b
    constructor
    · nlinarith
    · rw [← s8s]
      exact mul_self_le_mul_self (by linarith) b
  have hrad8 : 2 ≤ Flyspeck.rad2_x (dist u v * dist u v) (dist u (f i) * dist u (f i))
      (dist u (f (i + 1)) * dist u (f (i + 1))) (Flyspeck.sqrt8 * Flyspeck.sqrt8)
      (dist v (f (i + 1)) * dist v (f (i + 1))) (dist v (f i) * dist v (f i)) := by
    have := hdel _ h8 le_rfl
    rw [s8s] at this ⊢
    exact rad2_sqrt8 this (sq bB2.1 bB2.2) (sq bA2.1 bA2.2)
  rcases le_or_gt π (E.hi i - az u v (f 0) (f i)) with hpi | hpi
  · refine ⟨Flyspeck.sqrt8, h8, le_rfl, ?_, hrad8, fun h => absurd h (not_lt.2 hpi)⟩
    exact ((dih_y_lt_pi h1 (hdel _ h8 le_rfl)).trans_le hpi).le
  · obtain ⟨hT, hdih⟩ := E.block_dih hP hS hi hpi
    rcases le_or_gt (dist (f i) (f (i + 1))) Flyspeck.sqrt8 with hd | hd
    · obtain ⟨-, -, hAV, -, -, -⟩ := leaf_basic hP (E.leaf hP i)
      obtain ⟨-, -, hBV, -, -, -⟩ := leaf_basic hP (E.leaf hP (i + 1))
      have h2 : 2 ≤ dist (f i) (f (i + 1)) := hP _ hAV _ hBV (E.f_succ_ne hP hi).symm
      exact ⟨_, h2, hd, hdih.ge, E.block_rad hP hS hi h4 hT, fun _ _ => rfl⟩
    · refine ⟨Flyspeck.sqrt8, h8, le_rfl, ?_, hrad8, fun _ h => absurd h (not_le.2 hd)⟩
      rw [hdih]
      refine dih_y_mono h1 (by linarith) hd.le ?_ ?_
      · unfold Flyspeck.delta_y
        rw [Flyspeck.Derive.delta_x_eq]
        exact hdel _ h8 le_rfl
      · unfold Flyspeck.delta_y
        rw [Flyspeck.Derive.delta_x_eq]
        have e := delta_x_triple (v - u) (f i - u) (f (i + 1) - u)
        rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, dist_sub_right, dist_sub_right,
          dist_sub_right] at e
        have e' : FS.delta_x (dist u v * dist u v) (dist u (f i) * dist u (f i))
            (dist u (f (i + 1)) * dist u (f (i + 1)))
            (dist (f i) (f (i + 1)) * dist (f i) (f (i + 1)))
            (dist v (f (i + 1)) * dist v (f (i + 1))) (dist v (f i) * dist v (f i)) =
            4 * triple (v - u) (f i - u) (f (i + 1) - u) ^ 2 := by
          rw [← e, dist_comm v u, dist_comm (f i) u, dist_comm (f (i + 1)) u]
          ring_nf
        rw [e']
        positivity

end LeafEnum

end Kepler.Sample
