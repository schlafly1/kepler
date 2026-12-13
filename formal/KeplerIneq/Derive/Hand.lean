/-
Derivation of records from the prepared inequalities: records treated one by one.
-/
import KeplerIneq.Derive.Gamma23

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Flyspeck.Derive

open Flyspeck

/-! ### `gamma2_x1_div_a_v2` (records `GRKIBMP A V2`, `GRKIBMP B V2`) -/

theorem gamma2_eq (m : ℝ) {x1 : ℝ} (x2 x3 x4 x5 x6 : ℝ) (h : 0 ≤ x1) :
    Flyspeck.gamma2_x1_div_a_v2 m x1 x2 x3 x4 x5 x6 = FS.gamma2_x1_div_a_v2 m x1 1 1 1 1 1 := by
  have e : Flyspeck.gamma2_x1_div_a_v2 m x1 x2 x3 x4 x5 x6 = Flyspeck.gamma2_x_div_azim_v2 m x1 := rfl
  rw [e]
  unfold Flyspeck.gamma2_x_div_azim_v2 FS.gamma2_x1_div_a_v2
  rw [hsqrt_of_nonneg h, sqrt8_eq, mm1_eq, mm2_eq, lfun_eq]

theorem gamma2_h0cut_high {y1 : ℝ} (h1 : 0 < y1) (h : 63/25 ≤ y1) :
    FS.gamma2_x1_div_a_v2 (h0cut y1) (y1 * y1) 1 1 1 1 1 = FS.gamma2_x1_div_a_v2 0 (y1 * y1) 1 1 1 1 1 := by
  unfold FS.gamma2_x1_div_a_v2
  have hl : h0cut y1 * FS.lfun (Real.sqrt (y1 * y1) / 2) = 0 * FS.lfun (Real.sqrt (y1 * y1) / 2) := by
    rw [Real.sqrt_mul_self h1.le]
    by_cases h' : y1 ≤ 63/25
    · have : y1 = 63/25 := le_antisymm h' h
      rw [this]; unfold FS.lfun; norm_num
    · unfold h0cut h0; rw [if_neg (by intro hc; apply h'; linarith)]
  rw [mul_assoc, mul_assoc, hl]
  ring

/-- Record `GRKIBMP B V2`. -/
theorem d_GRKIBMP_B_V2 (P : PreparedNonlinear) : r_GRKIBMP_B_V2 := by
  intro y1 y2 y3 y4 y5 y6
  simp only [ineq, hplus]
  intro h_y1 h_y2 h_y3 h_y4 h_y5 h_y6
  have hp := P.p_GRKIBMP_B_V2 (y1 * y1) (by bndh h_y1)
  simp only [Flyspeck.y_of_x]
  rw [gamma2_eq 0 _ _ _ _ _ (mul_self_nonneg y1)]
  linarith

/-- Record `GRKIBMP A V2`. -/
theorem d_GRKIBMP_A_V2 (P : PreparedNonlinear) : r_GRKIBMP_A_V2 := by
  intro y1 y2 y3 y4 y5 y6
  simp only [ineq, hplus]
  intro h_y1 h_y2 h_y3 h_y4 h_y5 h_y6
  have hn : 0 < y1 := by linarith [h_y1.1]
  simp only [Flyspeck.y_of_x]
  rw [gamma2_eq _ _ _ _ _ _ (mul_self_nonneg y1)]
  rcases le_total y1 (63/25) with s | s
  · have hp := P.p_GRKIBMP_A_V2_split_0_2 (y1 * y1) (by constructor <;> nlinarith [h_y1.1, h_y1.2])
    rw [h0cut_low s]
    simp only [FS.unit6] at hp
    linarith
  · have hp := P.p_GRKIBMP_A_V2_split_1_2 (y1 * y1) (by constructor <;> nlinarith [h_y1.1, h_y1.2])
    rw [gamma2_h0cut_high hn s]
    simp only [FS.unit6] at hp
    linarith

/-! ### Cayley determinants -/

set_option maxHeartbeats 0 in
/-- Record `4680581274 delta issue-cayleytr0`.  The prepared inequality has the variables
`x1 x2 x3 x4 x7` of the record (it calls the last one `x6`); the others are constants. -/
theorem d_4680581274_delta_issue_cayleytr0 (P : PreparedNonlinear) : r_4680581274_delta_issue_cayleytr0 := by
  intro x1 x2 x3 x4 x5 x6 x7 x8 x9
  simp only [ineq]
  intro h1 h2 h3 h4 h5 h6 h7 h8 h9
  obtain rfl := le_antisymm h5.2 h5.1
  obtain rfl := le_antisymm h6.2 h6.1
  obtain rfl := le_antisymm h8.2 h8.1
  obtain rfl := le_antisymm h9.2 h9.1
  have hp := P.p_4680581274_delta_issue_cayleytr0 x1 (by constructor <;> nlinarith [h1.1, h1.2])
    x2 (by constructor <;> nlinarith [h2.1, h2.2]) x3 (by constructor <;> nlinarith [h3.1, h3.2])
    x4 (by constructor <;> nlinarith [h4.1, h4.2]) x7 (by constructor <;> nlinarith [h7.1, h7.2])
  simp only [Flyspeck.cayleyR, Flyspeck.cayleytr, Flyspeck.ups_x, Flyspeck.delta_x, Flyspeck.delta_x4,
    FS.cayleyR6u, FS.cayleytr6u, FS.deltaL_x, FS.deltaL_x4, FS.ups234_x, FS.ups_x, FS.delta_x, FS.delta_x4,
    FS.unit6] at hp ⊢
  rcases hp with hp | hp | hp <;>
  first
    | close_disj
    | (norm_num at hp ⊢; close_disj)
    | (ring_nf at hp ⊢; close_disj)

set_option maxHeartbeats 0 in
/-- Record `4680581274 delta issue-cayleytr`.  The prepared inequality has the variables
`x1 x2 x3 x4 x7` of the record (it calls the last one `x6`); the others are constants. -/
theorem d_4680581274_delta_issue_cayleytr (P : PreparedNonlinear) : r_4680581274_delta_issue_cayleytr := by
  intro x1 x10 x2 x3 x4 x5 x6 x7 x8 x9
  simp only [ineq]
  intro h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  obtain rfl := le_antisymm h5.2 h5.1
  obtain rfl := le_antisymm h6.2 h6.1
  obtain rfl := le_antisymm h8.2 h8.1
  obtain rfl := le_antisymm h9.2 h9.1
  obtain rfl := le_antisymm h10.2 h10.1
  have hp := P.p_4680581274_delta_issue_cayleytr x1 (by constructor <;> nlinarith [h1.1, h1.2])
    x2 (by constructor <;> nlinarith [h2.1, h2.2]) x3 (by constructor <;> nlinarith [h3.1, h3.2])
    x4 (by constructor <;> nlinarith [h4.1, h4.2]) x7 (by constructor <;> nlinarith [h7.1, h7.2])
  simp only [Flyspeck.cayleyR, Flyspeck.cayleytr, Flyspeck.ups_x, Flyspeck.delta_x, Flyspeck.delta_x4,
    FS.cayleyR6u, FS.cayleytr6u, FS.deltaL_x, FS.deltaL_x4, FS.ups234_x, FS.ups_x, FS.delta_x, FS.delta_x4,
    FS.unit6] at hp ⊢
  rcases hp with hp | hp | hp <;>
  first
    | close_disj
    | (norm_num at hp ⊢; close_disj)
    | (ring_nf at hp ⊢; close_disj)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Record `4680581274 delta issue-cayleyR`.  The prepared inequality has the variables
`x1 x2 x3 x4 x7` of the record (it calls the last one `x6`); the others are constants. -/
theorem d_4680581274_delta_issue_cayleyR (P : PreparedNonlinear) : r_4680581274_delta_issue_cayleyR := by
  intro x1 x10 x2 x3 x4 x5 x6 x7 x8 x9
  simp only [ineq]
  intro h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  obtain rfl := le_antisymm h5.2 h5.1
  obtain rfl := le_antisymm h6.2 h6.1
  obtain rfl := le_antisymm h8.2 h8.1
  obtain rfl := le_antisymm h9.2 h9.1
  obtain rfl := le_antisymm h10.2 h10.1
  have hp := P.p_4680581274_delta_issue_cayleyR x1 (by constructor <;> nlinarith [h1.1, h1.2])
    x2 (by constructor <;> nlinarith [h2.1, h2.2]) x3 (by constructor <;> nlinarith [h3.1, h3.2])
    x4 (by constructor <;> nlinarith [h4.1, h4.2]) x7 (by constructor <;> nlinarith [h7.1, h7.2])
  simp only [Flyspeck.cayleyR, Flyspeck.cayleytr, Flyspeck.ups_x, Flyspeck.delta_x, Flyspeck.delta_x4,
    FS.cayleyR6u, FS.cayleytr6u, FS.deltaL_x, FS.deltaL_x4, FS.ups234_x, FS.ups_x, FS.delta_x, FS.delta_x4,
    FS.unit6] at hp ⊢
  rcases hp with hp | hp | hp <;>
  first
    | close_disj
    | (norm_num at hp ⊢; close_disj)
    | (ring_nf at hp ⊢; close_disj)

end Flyspeck.Derive
