/-
Derivation of records from the prepared inequalities: records treated one by one.
-/
import KeplerIneq.Derive.DivSqrt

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

/-! ### `num1` (records `4828966562`, `6843920790`, `1834976363`)

Three variables have the upper bound `1 + sol0 / pi`.  The prepared inequalities have it rounded
up; `PreparedConstants.c_const1_le` (proved with realfp) says that the rounded bound is larger. -/

theorem const1_le (C : PreparedConstants) : Flyspeck.sol0 / Real.pi ≤ 175479657/1000000000 := by
  have h := C.c_const1_le
  unfold Prep.c_const1_le FS.const1 at h
  rw [sol0_eq]; exact h

/-- Record `4828966562`. -/
theorem d_4828966562 (P : PreparedNonlinear) (C : PreparedConstants) : r_4828966562 := by
  intro a2 b2 c2 e1 e2 e3
  simp only [ineq, h0]
  intro h1 h2 h3 h4 h5 h6
  have hc := const1_le C
  have g4 := h4
  have g5 := h5
  have g6 := h6
  norm_num at g4 g5 g6
  have hp := P.p_4828966562 e1 (by constructor <;> linarith [h1.1, h1.2]) e2 (by constructor <;> linarith [h2.1, h2.2])
    e3 (by constructor <;> linarith [h3.1, h3.2]) a2 (by constructor <;> linarith [g4.1, g4.2])
    b2 (by constructor <;> linarith [g5.1, g5.2]) c2 (by constructor <;> linarith [g6.1, g6.2])
  simp only [Flyspeck.num1, Flyspeck.dnum1, FS.num1, FS.dnum1] at hp ⊢
  first
    | close_disj
    | (norm_num at hp ⊢; close_disj)
    | (ring_nf at hp ⊢; close_disj)

/-- Record `6843920790`. -/
theorem d_6843920790 (P : PreparedNonlinear) (C : PreparedConstants) : r_6843920790 := by
  intro a2 b2 c2 e1 e2 e3
  simp only [ineq, h0]
  intro h1 h2 h3 h4 h5 h6
  have hc := const1_le C
  have g4 := h4
  have g5 := h5
  have g6 := h6
  norm_num at g4 g5 g6
  have hp := P.p_6843920790 e1 (by constructor <;> linarith [h1.1, h1.2]) e2 (by constructor <;> linarith [h2.1, h2.2])
    e3 (by constructor <;> linarith [h3.1, h3.2]) a2 (by constructor <;> linarith [g4.1, g4.2])
    b2 (by constructor <;> linarith [g5.1, g5.2]) c2 (by constructor <;> linarith [g6.1, g6.2])
  simp only [Flyspeck.num1, Flyspeck.dnum1, FS.num1, FS.dnum1] at hp ⊢
  first
    | close_disj
    | (norm_num at hp ⊢; close_disj)
    | (ring_nf at hp ⊢; close_disj)

/-- Record `1834976363`. -/
theorem d_1834976363 (P : PreparedNonlinear) (C : PreparedConstants) : r_1834976363 := by
  intro x1 x2 x3 x4 x5 x6
  simp only [ineq, h0]
  intro h1 h2 h3 h4 h5 h6
  have hc := const1_le C
  have g4 := h4
  have g5 := h5
  have g6 := h6
  norm_num at g4 g5 g6
  have hp := P.p_1834976363 x1 (by constructor <;> linarith [h1.1, h1.2]) x2 (by constructor <;> linarith [h2.1, h2.2])
    x3 (by constructor <;> linarith [h3.1, h3.2]) x4 (by constructor <;> linarith [g4.1, g4.2])
    x5 (by constructor <;> linarith [g5.1, g5.2]) x6 (by constructor <;> linarith [g6.1, g6.2])
  simp only [Flyspeck.num1, Flyspeck.dnum1, FS.num1, FS.dnum1] at hp ⊢
  rcases hp with hp | hp | hp <;>
  first
    | close_disj
    | (norm_num at hp ⊢; close_disj)
    | (ring_nf at hp ⊢; close_disj)

/-! ### `taum` and `taud_x` (record `2314572187`), `taum_x` (record `4680581274 2x`) -/

set_option maxHeartbeats 0 in
/-- Record `2314572187`.  Where `Δ < 80` the record holds by its second clause; elsewhere `Δ > 0`
and the functions are the transcribed ones. -/
theorem d_2314572187 (P : PreparedNonlinear) : r_2314572187 := by
  intro y1 y2 y3 y4 y5 y6
  simp only [ineq]
  intro h1 h2 h3 h4 h5 h6
  obtain rfl := le_antisymm h5.2 h5.1
  obtain rfl := le_antisymm h6.2 h6.1
  have hn1 : 0 < y1 := by linarith [h1.1]
  have hn2 : 0 < y2 := by linarith [h2.1]
  have hn3 : 0 < y3 := by linarith [h3.1]
  have hn4 : 0 < y4 := by linarith [h4.1]
  by_cases q : (80:ℝ) ≤ FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (2 * 2) (2 * 2)
  swap
  · push_neg at q
    right
    simp only [Flyspeck.delta_y, Flyspeck.y_of_x, delta_x_eq]
    exact q
  have hd : 0 < FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (2 * 2) (2 * 2) := by linarith
  have D1 := dih_y_eq (y1 := y1) (y2 := y2) (y3 := y3) (y4 := y4) (y5 := 2) (y6 := 2) hn1 hd
  have D2 := dih_y_eq (y1 := y2) (y2 := y3) (y3 := y1) (y4 := 2) (y5 := 2) (y6 := y4) hn2 (by rw [delta_rot2]; exact hd)
  have D3 := dih_y_eq (y1 := y3) (y2 := y1) (y3 := y2) (y4 := 2) (y5 := y4) (y6 := 2) hn3 (by rw [delta_rot3]; exact hd)
  have hp := P.p_2314572187 (y1 * y1) (by constructor <;> nlinarith [h1.1, h1.2]) (y2 * y2) (by constructor <;> nlinarith [h2.1, h2.2])
    (y3 * y3) (by constructor <;> nlinarith [h3.1, h3.2]) (y4 * y4) (by constructor <;> nlinarith [h4.1, h4.2])
  simp only [Flyspeck.y_of_x, taud_eq (mul_self_nonneg y1) (mul_self_nonneg y2) (mul_self_nonneg y3) hd.le,
    Flyspeck.taum, Flyspeck.sol_y, Flyspeck.lnazim, Flyspeck.rhazim, Flyspeck.rhazim2, Flyspeck.rhazim3, Flyspeck.node2_y, Flyspeck.node3_y, Flyspeck.rho, Flyspeck.ly, Flyspeck.interp, Flyspeck.dih2_y, Flyspeck.dih3_y, const1_eq, D1, D2, D3, sol0_pi]
  simp only [FS.unit6, FS.rhazim_x, FS.rhazim2_x, FS.rhazim3_x, FS.rho, FS.ly, FS.delta_x, FS.sqrt_x1, FS.sqrt_x2, FS.sqrt_x3, Real.sqrt_mul_self hn1.le, Real.sqrt_mul_self hn2.le, Real.sqrt_mul_self hn3.le, Real.sqrt_mul_self hn4.le] at hp ⊢
  norm_num at hp ⊢
  rcases hp with hp | hp
  · left; linarith
  · exfalso; simp only [FS.delta_x] at q; linarith

set_option maxHeartbeats 0 in
/-- Record `4680581274 2x`, which is stated in the squares of the edges. -/
theorem d_4680581274_2x (P : PreparedNonlinear) : r_4680581274_2x := by
  intro x1 x2 x3 x4 x5 x6
  simp only [ineq, h0]
  intro h1 h2 h3 h4 h5 h6
  obtain rfl := le_antisymm h6.2 h6.1
  have e5 : x5 = (301/100 : ℝ) * (301/100) := by
    apply le_antisymm
    · have := h5.2; norm_num at this ⊢; linarith
    · have := h5.1; norm_num at this ⊢; linarith
  subst e5
  have g1 := h1
  have g2 := h2
  have g3 := h3
  have g4 := h4
  norm_num at g1 g2 g3 g4
  obtain ⟨y1, hn1, rfl⟩ : ∃ y, 0 < y ∧ x1 = y * y :=
    ⟨Real.sqrt x1, Real.sqrt_pos.2 (by linarith [g1.1]), (Real.mul_self_sqrt (by linarith [g1.1])).symm⟩
  obtain ⟨y2, hn2, rfl⟩ : ∃ y, 0 < y ∧ x2 = y * y :=
    ⟨Real.sqrt x2, Real.sqrt_pos.2 (by linarith [g2.1]), (Real.mul_self_sqrt (by linarith [g2.1])).symm⟩
  obtain ⟨y3, hn3, rfl⟩ : ∃ y, 0 < y ∧ x3 = y * y :=
    ⟨Real.sqrt x3, Real.sqrt_pos.2 (by linarith [g3.1]), (Real.mul_self_sqrt (by linarith [g3.1])).symm⟩
  obtain ⟨y4, hn4, rfl⟩ : ∃ y, 0 < y ∧ x4 = y * y :=
    ⟨Real.sqrt x4, Real.sqrt_pos.2 (by linarith [g4.1]), (Real.mul_self_sqrt (by linarith [g4.1])).symm⟩
  have s1 : hsqrt (y1 * y1) = y1 := by rw [hsqrt_of_nonneg (mul_self_nonneg y1), Real.sqrt_mul_self hn1.le]
  have s2 : hsqrt (y2 * y2) = y2 := by rw [hsqrt_of_nonneg (mul_self_nonneg y2), Real.sqrt_mul_self hn2.le]
  have s3 : hsqrt (y3 * y3) = y3 := by rw [hsqrt_of_nonneg (mul_self_nonneg y3), Real.sqrt_mul_self hn3.le]
  have s4 : hsqrt (y4 * y4) = y4 := by rw [hsqrt_of_nonneg (mul_self_nonneg y4), Real.sqrt_mul_self hn4.le]
  have s5 : hsqrt ((301/100 : ℝ) * (301/100)) = 301/100 := by
    rw [hsqrt_of_nonneg (by norm_num), Real.sqrt_mul_self (by norm_num)]
  have s6 : hsqrt (4 : ℝ) = 2 := by
    rw [show (4:ℝ) = 2 * 2 by norm_num, hsqrt_of_nonneg (by norm_num), Real.sqrt_mul_self (by norm_num)]
  have hd : 0 < FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) ((301/100 : ℝ) * (301/100)) (2 * 2) :=
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/1000)
      (delta_box (a1 := 4) (b1 := 3969/625) (a2 := 4) (b2 := 3969/625) (a3 := 4) (b3 := 3969/625) (a4 := 90601/10000) (b4 := 2505889/250000) (a5 := 90601/10000) (b5 := 90601/10000) (a6 := 4) (b6 := 4)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by vertices) g1 g2 g3 g4 (by constructor <;> norm_num) (by constructor <;> norm_num))
  have D1 := dih_y_eq (y1 := y1) (y2 := y2) (y3 := y3) (y4 := y4) (y5 := 301/100) (y6 := 2) hn1 hd
  have D2 := dih_y_eq (y1 := y2) (y2 := y3) (y3 := y1) (y4 := 301/100) (y5 := 2) (y6 := y4) hn2 (by rw [delta_rot2]; exact hd)
  have D3 := dih_y_eq (y1 := y3) (y2 := y1) (y3 := y2) (y4 := 2) (y5 := y4) (y6 := 301/100) hn3 (by rw [delta_rot3]; exact hd)
  have hp := P.p_4680581274_2x (y1 * y1) g1 (y2 * y2) g2 (y3 * y3) g3 (y4 * y4) g4
  simp only [Flyspeck.taum_x, Flyspeck.rhazim_x, Flyspeck.rhazim2_x, Flyspeck.rhazim3_x, s1, s2, s3, s4, s5, s6,
    Flyspeck.taum, Flyspeck.sol_y, Flyspeck.lnazim, Flyspeck.rhazim, Flyspeck.rhazim2, Flyspeck.rhazim3, Flyspeck.node2_y, Flyspeck.node3_y, Flyspeck.rho, Flyspeck.ly, Flyspeck.interp, Flyspeck.dih2_y, Flyspeck.dih3_y, const1_eq, D1, D2, D3, sol0_pi]
  simp only [FS.unit6, FS.rhazim_x, FS.rhazim2_x, FS.rhazim3_x, FS.rho, FS.ly, FS.delta_x, FS.sqrt_x1, FS.sqrt_x2, FS.sqrt_x3, Real.sqrt_mul_self hn1.le, Real.sqrt_mul_self hn2.le, Real.sqrt_mul_self hn3.le, Real.sqrt_mul_self hn4.le] at hp ⊢
  norm_num at hp ⊢
  linarith

/-! ### Arc length and arcsine (records `SDCCMGA a`, `SDCCMGA b`, `8055810915`, `1965189142 a`,
`6096597438 b`) -/

/-- Flyspeck's `arclength` is the transcribed one for a triangle that is not degenerate. -/
theorem arclength_eq {a b c : ℝ} (hu : 0 < FS.ups_x (a * a) (b * b) (c * c)) :
    Flyspeck.arclength a b c = FS.arclength a b c := by
  unfold Flyspeck.arclength FS.arclength
  rw [ups_eq, hsqrt_of_nonneg hu.le, atn2_eq_arctan (Real.sqrt_pos.2 hu)]

theorem arc_hhn_eq : Flyspeck.arc_hhn = FS.arc_hhn := by
  unfold Flyspeck.arc_hhn FS.arc_hhn h0
  rw [show (2:ℝ) * (63/50) = 2 * (126/100) by norm_num]
  exact arclength_eq (by unfold FS.ups_x; norm_num)

theorem ups_arc1 {x : ℝ} (hx : 4 ≤ x ∧ x ≤ 3969/625) :
    0 < FS.ups_x x (2 * 2) (2 * (63/50) * (2 * (63/50))) := by
  unfold FS.ups_x
  nlinarith [mul_nonneg (sub_nonneg.2 hx.1) (sub_nonneg.2 hx.2)]

theorem ups_arc2 {x : ℝ} (hx : 4 ≤ x ∧ x ≤ 3969/625) :
    0 < FS.ups_x x (2 * (63/50) * (2 * (63/50))) (2 * (63/50) * (2 * (63/50))) := by
  unfold FS.ups_x
  nlinarith [mul_nonneg (sub_nonneg.2 hx.1) (sub_nonneg.2 hx.2)]

theorem ups_arc3 {x : ℝ} (hx : 4 ≤ x ∧ x ≤ 3969/625) :
    0 < FS.ups_x x (2 * (63/50) * (2 * (63/50))) (2 * 2) := by
  unfold FS.ups_x
  nlinarith [mul_nonneg (sub_nonneg.2 hx.1) (sub_nonneg.2 hx.2)]

/-- Record `SDCCMGA a`. -/
theorem d_SDCCMGA_a (P : PreparedNonlinear) : r_SDCCMGA_a := by
  intro y1 y2 y3 y4 y5 y6
  simp only [ineq, h0]
  intro h1 h2 h3 h4 h5 h6
  have hn : 0 < y1 := by linarith [h1.1]
  have hx : 4 ≤ y1 * y1 ∧ y1 * y1 ≤ 3969/625 := by constructor <;> nlinarith [h1.1, h1.2]
  have hp := P.p_SDCCMGA_a (y1 * y1) hx
  simp only [Flyspeck.arclength_y1]
  rw [arclength_eq (ups_arc1 hx), arclength_eq (ups_arc2 hx), arc_hhn_eq]
  simp only [FS.arclength_x1, FS.unit6, Real.sqrt_mul_self hn.le] at hp
  linarith

/-- Record `SDCCMGA b`. -/
theorem d_SDCCMGA_b (P : PreparedNonlinear) : r_SDCCMGA_b := by
  intro y1 y2 y3 y4 y5 y6
  simp only [ineq, h0]
  intro h1 h2 h3 h4 h5 h6
  have hn : 0 < y1 := by linarith [h1.1]
  have hx : 4 ≤ y1 * y1 ∧ y1 * y1 ≤ 3969/625 := by constructor <;> nlinarith [h1.1, h1.2]
  have hp := P.p_SDCCMGA_b (y1 * y1) hx
  simp only [Flyspeck.arclength_y1]
  rw [arclength_eq (ups_arc1 hx), arclength_eq (ups_arc3 hx), arc_hhn_eq]
  simp only [FS.arclength_x1, FS.unit6, Real.sqrt_mul_self hn.le] at hp
  linarith

/-- Record `8055810915`, stated in the squares of the edges. -/
theorem d_8055810915 (P : PreparedNonlinear) : r_8055810915 := by
  intro x1 x2 x3 x4 x5 x6
  simp only [ineq, h0]
  intro h1 h2 h3 h4 h5 h6
  obtain rfl := le_antisymm h2.2 h2.1
  obtain rfl := le_antisymm h3.2 h3.1
  have g1 := h1
  norm_num at g1
  obtain ⟨y1, hn, rfl⟩ : ∃ y, 0 < y ∧ x1 = y * y :=
    ⟨Real.sqrt x1, Real.sqrt_pos.2 (by linarith [g1.1]), (Real.mul_self_sqrt (by linarith [g1.1])).symm⟩
  have s1 : hsqrt (y1 * y1) = y1 := by rw [hsqrt_of_nonneg (mul_self_nonneg y1), Real.sqrt_mul_self hn.le]
  have s2 : hsqrt (4 : ℝ) = 2 := by
    rw [show (4:ℝ) = 2 * 2 by norm_num, hsqrt_of_nonneg (by norm_num), Real.sqrt_mul_self (by norm_num)]
  have s3 : hsqrt (((2:ℝ) * (63/50)) ^ 2) = 2 * (63/50) := by
    rw [hsqrt_of_nonneg (by positivity), Real.sqrt_sq (by norm_num)]
  have t2 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4:ℝ) = 2 * 2 by norm_num]; exact Real.sqrt_mul_self (by norm_num)
  have t3 : Real.sqrt (3969/625 : ℝ) = 2 * (63/50) := by
    rw [show (3969/625:ℝ) = (2 * (63/50)) * (2 * (63/50)) by norm_num]; exact Real.sqrt_mul_self (by norm_num)
  have hp := P.p_8055810915 (y1 * y1) g1
  simp only [Flyspeck.acs_sqrt_x1_d4, Flyspeck.arclength_x_123, s1, s2, s3]
  rw [arclength_eq (ups_arc1 g1)]
  simp only [FS.acs_sqrt_x1_d4, FS.arclength_x_123, FS.unit6, Real.sqrt_mul_self hn.le, t2, t3] at hp
  linarith

theorem sqrt3_eq : sqrt3 = Real.sqrt 3 := by
  unfold sqrt3; exact hsqrt_of_nonneg (by norm_num)

/-- Record `1965189142 a`. -/
theorem d_1965189142_a (P : PreparedNonlinear) : r_1965189142_a := by
  intro x1 x2 x3 x4 x5 x6
  simp only [ineq]
  intro h1 h2 h3 h4 h5 h6
  have hp := P.p_1965189142_a x1 h1 x2 h2
  have e : Flyspeck.asnFnhk x1 x2 x3 x4 x5 x6 = FS.asnFnhk x1 x2 1 1 1 1 := by
    unfold Flyspeck.asnFnhk FS.asnFnhk
    rw [sqrt3_eq, hsqrt_of_nonneg (by nlinarith [h1.1, h1.2])]
  rw [e]
  simp only [Flyspeck.lfun_y1, lfun_eq]
  simp only [FS.unit6, FS.proj_x2, FS.lfun_y1] at hp
  linarith

/-- Record `6096597438 b`. -/
theorem d_6096597438_b (P : PreparedNonlinear) : r_6096597438_b := by
  intro x1 x2 x3 x4 x5 x6
  simp only [ineq]
  intro h1 h2 h3 h4 h5 h6
  have hp := P.p_6096597438_b x1 h1
  have e : Flyspeck.asn797k x1 x2 x3 x4 x5 x6 = FS.asn797k x1 1 1 1 1 1 := rfl
  rw [e, lfun_eq]
  simp only [FS.unit6, FS.proj_x1, FS.lfun] at hp ⊢
  norm_num at hp ⊢
  linarith

/-! ### Records `5429228381` and `3508342905`

Their second clause is `Δ((2 h0)², x₂, x₃, x₄, 4, 4) < 98`.  Where it fails, `Δ ≥ 98` on the whole
box of `x₁, x₅, x₆`: by concavity it is enough to look at the eight vertices `v`, and at each one
`Δ(v) - c (Δ((2 h0)², x₂, x₃, x₄, 4, 4) - 98) ≥ 98` for a suitable constant `c`, again by concavity in
`x₂, x₃, x₄`. -/

theorem diff_box {v1 v5 v6 c m a2 b2 a3 b3 a4 b4 : ℝ} (hc5 : 4 * c ≤ v5) (hc6 : 4 * c ≤ v6)
    (hc1 : c * (3969/625) ≤ v1)
    (hv : ∀ z2 ∈ ({a2, b2} : Set ℝ), ∀ z3 ∈ ({a3, b3} : Set ℝ), ∀ z4 ∈ ({a4, b4} : Set ℝ),
      m ≤ FS.delta_x v1 z2 z3 z4 v5 v6 - c * FS.delta_x (3969/625) z2 z3 z4 4 4)
    {x2 x3 x4 : ℝ} (h2 : a2 ≤ x2 ∧ x2 ≤ b2) (h3 : a3 ≤ x3 ∧ x3 ≤ b3) (h4 : a4 ≤ x4 ∧ x4 ≤ b4) :
    m ≤ FS.delta_x v1 x2 x3 x4 v5 v6 - c * FS.delta_x (3969/625) x2 x3 x4 4 4 := by
  have s : ∀ (a b : ℝ), a ∈ ({a, b} : Set ℝ) ∧ b ∈ ({a, b} : Set ℝ) := fun a b => by simp
  have e4 : ∀ z2 ∈ ({a2, b2} : Set ℝ), ∀ z3 ∈ ({a3, b3} : Set ℝ),
      m ≤ FS.delta_x v1 z2 z3 x4 v5 v6 - c * FS.delta_x (3969/625) z2 z3 x4 4 4 :=
    fun z2 m2 z3 m3 => concave_min h4 (sub_nonneg.2 hc1) (by unfold FS.delta_x; ring)
      (hv z2 m2 z3 m3 a4 (s a4 b4).1) (hv z2 m2 z3 m3 b4 (s a4 b4).2) (heq := fun e => by
        have : x4 = a4 := le_antisymm (e ▸ h4.2) h4.1
        rw [this])
  have e3 : ∀ z2 ∈ ({a2, b2} : Set ℝ),
      m ≤ FS.delta_x v1 z2 x3 x4 v5 v6 - c * FS.delta_x (3969/625) z2 x3 x4 4 4 :=
    fun z2 m2 => concave_min h3 (sub_nonneg.2 hc6) (by unfold FS.delta_x; ring)
      (e4 z2 m2 a3 (s a3 b3).1) (e4 z2 m2 b3 (s a3 b3).2) (heq := fun e => by
        have : x3 = a3 := le_antisymm (e ▸ h3.2) h3.1
        rw [this])
  exact concave_min h2 (sub_nonneg.2 hc5) (by unfold FS.delta_x; ring)
    (e3 a2 (s a2 b2).1) (e3 b2 (s a2 b2).2) (heq := fun e => by
      have : x2 = a2 := le_antisymm (e ▸ h2.2) h2.1
      rw [this])

syntax "vertices98" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| vertices98) => `(tactic|
      (intro z2 m2 z3 m3 z4 m4
       simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at m2 m3 m4
       rcases m2 with rfl | rfl <;> rcases m3 with rfl | rfl <;> rcases m4 with rfl | rfl <;>
       norm_num [FS.delta_x]))

theorem delta_of_98 {x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 4 ≤ x1 ∧ x1 ≤ 3969/625) (h2 : 4 ≤ x2 ∧ x2 ≤ 3969/625)
    (h3 : 4 ≤ x3 ∧ x3 ≤ 3969/625) (h4 : 90601/10000 ≤ x4 ∧ x4 ≤ 7056/625) (h5 : 4 ≤ x5 ∧ x5 ≤ 3969/625)
    (h6 : 4 ≤ x6 ∧ x6 ≤ 3969/625) (hg : 98 ≤ FS.delta_x (3969/625) x2 x3 x4 4 4) :
    98 ≤ FS.delta_x x1 x2 x3 x4 x5 x6 := by
  have p2 : 0 ≤ x2 := by linarith [h2.1]
  have p3 : 0 ≤ x3 := by linarith [h3.1]
  have p4 : 0 ≤ x4 := by linarith [h4.1]
  exact delta_concave1 h1 p4
      (delta_concave5 h5 p2
      (delta_concave6 h6 p3
      (by
        have := diff_box (v1 := 4) (v5 := 4) (v6 := 4) (c := 27/50) (m := 98 - 98 * (27/50)) (by norm_num) (by norm_num) (by norm_num)
          (a2 := 4) (b2 := 3969/625) (a3 := 4) (b3 := 3969/625) (a4 := 90601/10000) (b4 := 7056/625) (by vertices98) h2 h3 h4
        linarith)
      (by
        have := diff_box (v1 := 4) (v5 := 4) (v6 := (3969/625)) (c := 29/50) (m := 98 - 98 * (29/50)) (by norm_num) (by norm_num) (by norm_num)
          (a2 := 4) (b2 := 3969/625) (a3 := 4) (b3 := 3969/625) (a4 := 90601/10000) (b4 := 7056/625) (by vertices98) h2 h3 h4
        linarith))
      (delta_concave6 h6 p3
      (by
        have := diff_box (v1 := 4) (v5 := (3969/625)) (v6 := 4) (c := 29/50) (m := 98 - 98 * (29/50)) (by norm_num) (by norm_num) (by norm_num)
          (a2 := 4) (b2 := 3969/625) (a3 := 4) (b3 := 3969/625) (a4 := 90601/10000) (b4 := 7056/625) (by vertices98) h2 h3 h4
        linarith)
      (by
        have := diff_box (v1 := 4) (v5 := (3969/625)) (v6 := (3969/625)) (c := 31/50) (m := 98 - 98 * (31/50)) (by norm_num) (by norm_num) (by norm_num)
          (a2 := 4) (b2 := 3969/625) (a3 := 4) (b3 := 3969/625) (a4 := 90601/10000) (b4 := 7056/625) (by vertices98) h2 h3 h4
        linarith)))
      (delta_concave5 h5 p2
      (delta_concave6 h6 p3
      (by
        have := diff_box (v1 := (3969/625)) (v5 := 4) (v6 := 4) (c := 1) (m := 98 - 98 * (1)) (by norm_num) (by norm_num) (by norm_num)
          (a2 := 4) (b2 := 3969/625) (a3 := 4) (b3 := 3969/625) (a4 := 90601/10000) (b4 := 7056/625) (by vertices98) h2 h3 h4
        linarith)
      (by
        have := diff_box (v1 := (3969/625)) (v5 := 4) (v6 := (3969/625)) (c := 1) (m := 98 - 98 * (1)) (by norm_num) (by norm_num) (by norm_num)
          (a2 := 4) (b2 := 3969/625) (a3 := 4) (b3 := 3969/625) (a4 := 90601/10000) (b4 := 7056/625) (by vertices98) h2 h3 h4
        linarith))
      (delta_concave6 h6 p3
      (by
        have := diff_box (v1 := (3969/625)) (v5 := (3969/625)) (v6 := 4) (c := 1) (m := 98 - 98 * (1)) (by norm_num) (by norm_num) (by norm_num)
          (a2 := 4) (b2 := 3969/625) (a3 := 4) (b3 := 3969/625) (a4 := 90601/10000) (b4 := 7056/625) (by vertices98) h2 h3 h4
        linarith)
      (by
        have := diff_box (v1 := (3969/625)) (v5 := (3969/625)) (v6 := (3969/625)) (c := 1) (m := 98 - 98 * (1)) (by norm_num) (by norm_num) (by norm_num)
          (a2 := 4) (b2 := 3969/625) (a3 := 4) (b3 := 3969/625) (a4 := 90601/10000) (b4 := 7056/625) (by vertices98) h2 h3 h4
        linarith)))

set_option maxHeartbeats 0 in
/-- Record `5429228381`. -/
theorem d_5429228381 (P : PreparedNonlinear) : r_5429228381 := by
  intro y1 y2 y3 y4 y5 y6
  simp only [ineq, h0]
  intro h1 h2 h3 h4 h5 h6
  have hn1 : 0 < y1 := by linarith [h1.1]
  have hn2 : 0 < y2 := by linarith [h2.1]
  have hn3 : 0 < y3 := by linarith [h3.1]
  have b1 : 4 ≤ y1 * y1 ∧ y1 * y1 ≤ 3969/625 := by constructor <;> nlinarith [h1.1, h1.2]
  have b2 : 4 ≤ y2 * y2 ∧ y2 * y2 ≤ 3969/625 := by constructor <;> nlinarith [h2.1, h2.2]
  have b3 : 4 ≤ y3 * y3 ∧ y3 * y3 ≤ 3969/625 := by constructor <;> nlinarith [h3.1, h3.2]
  have b4 : 90601/10000 ≤ y4 * y4 ∧ y4 * y4 ≤ 7056/625 := by constructor <;> nlinarith [h4.1, h4.2]
  have b5 : 4 ≤ y5 * y5 ∧ y5 * y5 ≤ 3969/625 := by constructor <;> nlinarith [h5.1, h5.2]
  have b6 : 4 ≤ y6 * y6 ∧ y6 * y6 ≤ 3969/625 := by constructor <;> nlinarith [h6.1, h6.2]
  have e98 : ((2:ℝ) * (63/50)) ^ 2 = 3969/625 := by norm_num
  by_cases q : (98:ℝ) ≤ FS.delta_x (3969/625) (y2 * y2) (y3 * y3) (y4 * y4) 4 4
  swap
  · push_neg at q
    right
    simp only [Flyspeck.y_of_x, delta_234_eq, FS.delta_234_x, e98]
    exact q
  have hd : 0 < FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) :=
    lt_of_lt_of_le (by norm_num) (delta_of_98 b1 b2 b3 b4 b5 b6 q)
  have D1 := dih_y_eq (y1 := y1) (y2 := y2) (y3 := y3) (y4 := y4) (y5 := y5) (y6 := y6) hn1 hd
  have D2 := dih_y_eq (y1 := y2) (y2 := y3) (y3 := y1) (y4 := y5) (y5 := y6) (y6 := y4) hn2 (by rw [delta_rot2]; exact hd)
  have D3 := dih_y_eq (y1 := y3) (y2 := y1) (y3 := y2) (y4 := y6) (y5 := y4) (y6 := y5) hn3 (by rw [delta_rot3]; exact hd)
  have hp := P.p_5429228381 (y1 * y1) b1 (y2 * y2) b2 (y3 * y3) b3 (y4 * y4) b4 (y5 * y5) b5 (y6 * y6) b6
  rcases hp with hp | hp
  swap
  · exfalso
    simp only [FS.delta_234_x, FS.unit6] at hp
    rw [show (((2:ℝ) * (63/50)) * 2) * (63/50) = 3969/625 by norm_num] at hp
    linarith
  left
  simp only [Flyspeck.taum, Flyspeck.sol_y, Flyspeck.lnazim, Flyspeck.rhazim, Flyspeck.rhazim2, Flyspeck.rhazim3, Flyspeck.node2_y, Flyspeck.node3_y, Flyspeck.rho, Flyspeck.ly, Flyspeck.interp, Flyspeck.dih2_y, Flyspeck.dih3_y, const1_eq, D1, D2, D3, sol0_pi]
  simp only [FS.unit6, FS.rhazim_x, FS.rhazim2_x, FS.rhazim3_x, FS.rho, FS.ly, FS.delta_x, FS.sqrt_x1, FS.sqrt_x2, FS.sqrt_x3, Real.sqrt_mul_self hn1.le, Real.sqrt_mul_self hn2.le, Real.sqrt_mul_self hn3.le] at hp ⊢
  norm_num at hp ⊢
  linarith

set_option maxHeartbeats 0 in
/-- Record `3508342905`. -/
theorem d_3508342905 (P : PreparedNonlinear) : r_3508342905 := by
  intro y1 y2 y3 y4 y5 y6
  simp only [ineq, h0]
  intro h1 h2 h3 h4 h5 h6
  have hn1 : 0 < y1 := by linarith [h1.1]
  have hn2 : 0 < y2 := by linarith [h2.1]
  have hn3 : 0 < y3 := by linarith [h3.1]
  have b1 : 4 ≤ y1 * y1 ∧ y1 * y1 ≤ 3969/625 := by constructor <;> nlinarith [h1.1, h1.2]
  have b2 : 4 ≤ y2 * y2 ∧ y2 * y2 ≤ 3969/625 := by constructor <;> nlinarith [h2.1, h2.2]
  have b3 : 4 ≤ y3 * y3 ∧ y3 * y3 ≤ 3969/625 := by constructor <;> nlinarith [h3.1, h3.2]
  have b4 : 90601/10000 ≤ y4 * y4 ∧ y4 * y4 ≤ 7056/625 := by constructor <;> nlinarith [h4.1, h4.2]
  have b5 : 4 ≤ y5 * y5 ∧ y5 * y5 ≤ 3969/625 := by constructor <;> nlinarith [h5.1, h5.2]
  have b6 : 4 ≤ y6 * y6 ∧ y6 * y6 ≤ 3969/625 := by constructor <;> nlinarith [h6.1, h6.2]
  have e98 : ((2:ℝ) * (63/50)) ^ 2 = 3969/625 := by norm_num
  by_cases q : (98:ℝ) ≤ FS.delta_x (3969/625) (y2 * y2) (y3 * y3) (y4 * y4) 4 4
  swap
  · push_neg at q
    right
    simp only [Flyspeck.y_of_x, delta_234_eq, FS.delta_234_x, e98]
    exact q
  have hd : 0 < FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) :=
    lt_of_lt_of_le (by norm_num) (delta_of_98 b1 b2 b3 b4 b5 b6 q)
  have D1 := dih_y_eq (y1 := y1) (y2 := y2) (y3 := y3) (y4 := y4) (y5 := y5) (y6 := y6) hn1 hd
  have D2 := dih_y_eq (y1 := y2) (y2 := y3) (y3 := y1) (y4 := y5) (y5 := y6) (y6 := y4) hn2 (by rw [delta_rot2]; exact hd)
  have D3 := dih_y_eq (y1 := y3) (y2 := y1) (y3 := y2) (y4 := y6) (y5 := y4) (y6 := y5) hn3 (by rw [delta_rot3]; exact hd)
  have hp := P.p_3508342905 (y1 * y1) b1 (y2 * y2) b2 (y3 * y3) b3 (y4 * y4) b4 (y5 * y5) b5 (y6 * y6) b6
  rcases hp with hp | hp
  swap
  · exfalso
    simp only [FS.delta_234_x, FS.unit6] at hp
    rw [show (((2:ℝ) * (63/50)) * 2) * (63/50) = 3969/625 by norm_num] at hp
    linarith
  left
  simp only [Flyspeck.taum, Flyspeck.sol_y, Flyspeck.lnazim, Flyspeck.rhazim, Flyspeck.rhazim2, Flyspeck.rhazim3, Flyspeck.node2_y, Flyspeck.node3_y, Flyspeck.rho, Flyspeck.ly, Flyspeck.interp, Flyspeck.dih2_y, Flyspeck.dih3_y, const1_eq, D1, D2, D3, sol0_pi]
  simp only [FS.unit6, FS.rhazim_x, FS.rhazim2_x, FS.rhazim3_x, FS.rho, FS.ly, FS.delta_x, FS.sqrt_x1, FS.sqrt_x2, FS.sqrt_x3, Real.sqrt_mul_self hn1.le, Real.sqrt_mul_self hn2.le, Real.sqrt_mul_self hn3.le] at hp ⊢
  norm_num at hp ⊢
  linarith

/-! ### Record `RQWUDDU` -/

set_option maxHeartbeats 0 in
/-- Record `RQWUDDU`.  The simplex is not degenerate on the whole box. -/
theorem d_RQWUDDU (P : PreparedNonlinear) : r_RQWUDDU := by
  intro y1 y2 y3 y4 y5 y6
  simp only [ineq, hplus]
  intro h_y1 h_y2 h_y3 h_y4 h_y5 h_y6
  have hn_y1 : 0 < y1 := by linarith [h_y1.1, hminus_lo]
  have B1 : 242755033/40000000 ≤ y1 * y1 ∧ y1 * y1 ≤ 43917129/6250000 := by
    constructor <;> nlinarith [h_y1.1, h_y1.2, hminus_lo, hminus_hi]
  have B2 : 4 ≤ y2 * y2 ∧ y2 * y2 ≤ 8 := by
    constructor <;> nlinarith [h_y2.1, h_y2.2, sqrt8_mul_self, sqrt8_nonneg, sqrt8_gt, sqrt8_lt]
  have B3 : 4 ≤ y3 * y3 ∧ y3 * y3 ≤ 8 := by
    constructor <;> nlinarith [h_y3.1, h_y3.2, sqrt8_mul_self, sqrt8_nonneg, sqrt8_gt, sqrt8_lt]
  have B4 : 4 ≤ y4 * y4 ∧ y4 * y4 ≤ 8 := by
    constructor <;> nlinarith [h_y4.1, h_y4.2, sqrt8_mul_self, sqrt8_nonneg, sqrt8_gt, sqrt8_lt]
  have B5 : 4 ≤ y5 * y5 ∧ y5 * y5 ≤ 8 := by
    constructor <;> nlinarith [h_y5.1, h_y5.2, sqrt8_mul_self, sqrt8_nonneg, sqrt8_gt, sqrt8_lt]
  have B6 : 4 ≤ y6 * y6 ∧ y6 * y6 ≤ 8 := by
    constructor <;> nlinarith [h_y6.1, h_y6.2, sqrt8_mul_self, sqrt8_nonneg, sqrt8_gt, sqrt8_lt]
  have hd : 0 < FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) :=
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/1000)
      (delta_box (a1 := 242755033/40000000) (b1 := 43917129/6250000) (a2 := 4) (b2 := 8) (a3 := 4) (b3 := 8) (a4 := 4) (b4 := 8) (a5 := 4) (b5 := 8) (a6 := 4) (b6 := 8)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by vertices) B1 B2 B3 B4 B5 B6)
  have D1 := dih_y_eq (y1 := y1) (y2 := y2) (y3 := y3) (y4 := y4) (y5 := y5) (y6 := y6) hn_y1 hd
  have U_126 : 0 ≤ FS.ups_x (y1 * y1) (y2 * y2) (y6 * y6) :=
    ups_box (m := 0) (a1 := 242755033/40000000) (b1 := 43917129/6250000) (a2 := 4) (b2 := 8) (a3 := 4) (b3 := 8) (by vertices3) B1 B2 B6
  have U_135 : 0 ≤ FS.ups_x (y1 * y1) (y3 * y3) (y5 * y5) :=
    ups_box (m := 0) (a1 := 242755033/40000000) (b1 := 43917129/6250000) (a2 := 4) (b2 := 8) (a3 := 4) (b3 := 8) (by vertices3) B1 B3 B5
  simp only [D1, eta_y_sq U_126, eta_y_sq U_135]
  rcases le_total y1 (63/25) with s | s
  · have hp := P.p_RQWUDDU_split_0_2 (y1 * y1) (by constructor <;> nlinarith [B1.1, s, hn_y1]) (y2 * y2) B2 (y3 * y3) B3
      (y4 * y4) B4 (y5 * y5) B5 (y6 * y6) B6
    simp only [FS.unit6, FS.eta2_126, FS.eta2_135] at hp
    rcases hp with hp | hp | hp <;>
    first
      | close_disj
      | (norm_num at hp; close_disj)
      | (norm_num at hp ⊢; close_disj)
      | (ring_nf at hp ⊢; close_disj)
  · have hp := P.p_RQWUDDU_split_1_2 (y1 * y1) (by constructor <;> nlinarith [B1.2, s, hn_y1]) (y2 * y2) B2 (y3 * y3) B3
      (y4 * y4) B4 (y5 * y5) B5 (y6 * y6) B6
    simp only [FS.unit6, FS.eta2_126, FS.eta2_135] at hp
    rcases hp with hp | hp | hp <;>
    first
      | close_disj
      | (norm_num at hp; close_disj)
      | (norm_num at hp ⊢; close_disj)
      | (ring_nf at hp ⊢; close_disj)

/-! ### Record `IXPOTPA` -/

set_option maxHeartbeats 0 in
/-- Record `IXPOTPA`.  Where `Δ ≤ 0` the clause `4 x₁ Δ < 3.07 Δ₄²` holds, because the two triangles
at the first edge are not degenerate; elsewhere the functions are the transcribed ones. -/
theorem d_IXPOTPA (P : PreparedNonlinear) : r_IXPOTPA := by
  intro y1 y2 y3 y4 y5 y6
  simp only [ineq, hplus]
  intro h_y1 h_y2 h_y3 h_y4 h_y5 h_y6
  have hn_y1 : 0 < y1 := by linarith [h_y1.1, hminus_lo]
  have hn_y2 : 0 < y2 := by linarith [h_y2.1]
  have hn_y3 : 0 < y3 := by linarith [h_y3.1]
  have hn_y5 : 0 < y5 := by linarith [h_y5.1]
  have hn_y6 : 0 < y6 := by linarith [h_y6.1]
  have B1 : 242755033/40000000 ≤ y1 * y1 ∧ y1 * y1 ≤ 43917129/6250000 := by
    constructor <;> nlinarith [h_y1.1, h_y1.2, hminus_lo, hminus_hi]
  have B2 : 4 ≤ y2 * y2 ∧ y2 * y2 ≤ 3034437913/500000000 := by
    constructor <;> nlinarith [h_y2.1, h_y2.2, hminus_lo, hminus_hi]
  have B3 : 4 ≤ y3 * y3 ∧ y3 * y3 ≤ 3034437913/500000000 := by
    constructor <;> nlinarith [h_y3.1, h_y3.2, hminus_lo, hminus_hi]
  have B4 : 8 ≤ y4 * y4 ∧ y4 * y4 ≤ 12137751651/500000000 := by
    constructor <;> nlinarith [h_y4.1, h_y4.2, hminus_lo, hminus_hi, sqrt8_mul_self, sqrt8_nonneg, sqrt8_gt]
  have B5 : 4 ≤ y5 * y5 ∧ y5 * y5 ≤ 3034437913/500000000 := by
    constructor <;> nlinarith [h_y5.1, h_y5.2, hminus_lo, hminus_hi]
  have B6 : 4 ≤ y6 * y6 ∧ y6 * y6 ≤ 3034437913/500000000 := by
    constructor <;> nlinarith [h_y6.1, h_y6.2, hminus_lo, hminus_hi]
  have V_126 : 0 < FS.ups_x (y1 * y1) (y2 * y2) (y6 * y6) :=
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/1000) (ups_box (m := 1/1000) (a1 := 242755033/40000000) (b1 := 43917129/6250000)
      (a2 := 4) (b2 := 3034437913/500000000) (a3 := 4) (b3 := 3034437913/500000000) (by vertices3) B1 B2 B6)
  have V_135 : 0 < FS.ups_x (y1 * y1) (y3 * y3) (y5 * y5) :=
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/1000) (ups_box (m := 1/1000) (a1 := 242755033/40000000) (b1 := 43917129/6250000)
      (a2 := 4) (b2 := 3034437913/500000000) (a3 := 4) (b3 := 3034437913/500000000) (by vertices3) B1 B3 B5)
  by_cases hd : 0 < FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
  swap
  · push_neg at hd
    have esc := x1delta_escape (K := 307/100) (mul_pos hn_y1 hn_y1) (by norm_num) hd V_126 V_135
    simp only [Flyspeck.x1_delta_y, Flyspeck.delta4_squared_y, Flyspeck.y_of_x, Flyspeck.x1_delta_x, Flyspeck.delta4_squared_x, delta_x_eq, delta_x4_eq]
    close_disj
  simp only [eta_y_sq V_126.le, eta_y_sq V_135.le]
  by_cases he126 : y1 * y1 * (y2 * y2) * (y6 * y6) / FS.ups_x (y1 * y1) (y2 * y2) (y6 * y6) ≤ (67/50 : ℝ) ^ 2
  swap
  · push_neg at he126
    close_disj
  have hd126 : 0 < FS.delta_x (y1 * y1) (y2 * y2) 2 2 2 (y6 * y6) := by
    rw [delta_222]
    have h3 := (div_le_iff₀ V_126).1 he126
    nlinarith [V_126]
  by_cases he135 : y1 * y1 * (y3 * y3) * (y5 * y5) / FS.ups_x (y1 * y1) (y3 * y3) (y5 * y5) ≤ (67/50 : ℝ) ^ 2
  swap
  · push_neg at he135
    close_disj
  have hd135 : 0 < FS.delta_x (y1 * y1) (y3 * y3) 2 2 2 (y5 * y5) := by
    rw [delta_222]
    have h3 := (div_le_iff₀ V_135).1 he135
    nlinarith [V_135]
  simp only [Flyspeck.y_of_x]
  rw [gamma23_full8_eq (h0cut y1) (mul_pos hn_y1 hn_y1) (mul_pos hn_y2 hn_y2) (mul_pos hn_y3 hn_y3) (mul_pos hn_y5 hn_y5)
    (mul_pos hn_y6 hn_y6) hd hd126 hd135]
  rcases le_total y1 (63/25) with s | s
  · rw [h0cut_low s]
    have hp := P.p_IXPOTPA_split_0_2 (y1 * y1) (by constructor <;> nlinarith [B1.1, B1.2, s, hn_y1]) (y2 * y2) B2 (y3 * y3) B3
      (y4 * y4) B4 (y5 * y5) B5 (y6 * y6) B6
    simp only [Flyspeck.delta_y, Flyspeck.delta4_y, Flyspeck.x1_delta_y, Flyspeck.delta4_squared_y, Flyspeck.y_of_x,
      Flyspeck.x1_delta_x, Flyspeck.delta4_squared_x, delta_x_eq, delta_x4_eq]
    simp only [FS.unit6, FS.eta2_126, FS.eta2_135, FS.x1_delta_x, FS.delta4_squared_x] at hp
    rcases hp with hp | hp | hp | hp | hp | hp | hp <;>
    first
      | close_disj
      | (norm_num at hp; close_disj)
      | (norm_num at hp ⊢; close_disj)
      | (ring_nf at hp ⊢; close_disj)
  · rw [gamma23_full8_h0cut_high _ _ _ _ _ hn_y1 s]
    have hp := P.p_IXPOTPA_split_1_2 (y1 * y1) (by constructor <;> nlinarith [B1.1, B1.2, s, hn_y1]) (y2 * y2) B2 (y3 * y3) B3
      (y4 * y4) B4 (y5 * y5) B5 (y6 * y6) B6
    simp only [Flyspeck.delta_y, Flyspeck.delta4_y, Flyspeck.x1_delta_y, Flyspeck.delta4_squared_y, Flyspeck.y_of_x,
      Flyspeck.x1_delta_x, Flyspeck.delta4_squared_x, delta_x_eq, delta_x4_eq]
    simp only [FS.unit6, FS.eta2_126, FS.eta2_135, FS.x1_delta_x, FS.delta4_squared_x] at hp
    rcases hp with hp | hp | hp | hp | hp | hp | hp <;>
    first
      | close_disj
      | (norm_num at hp; close_disj)
      | (norm_num at hp ⊢; close_disj)
      | (ring_nf at hp ⊢; close_disj)

/-! ### `gamma3f_x_div_sqrtdelta` (the records `QZECFIC`) -/

set_option maxHeartbeats 0 in
/-- Record `QZECFIC wt0`. -/
theorem d_QZECFIC_wt0 (P : PreparedNonlinear) : r_QZECFIC_wt0 := by
  intro y1 y2 y3 y4 y5 y6
  simp only [ineq, hplus]
  intro h1 h2 h3 h4 h5 h6
  have B4 : 40401/10000 ≤ y4 * y4 ∧ y4 * y4 ≤ 3034437913/500000000 := by
    constructor <;> nlinarith [h4.1, h4.2, hminus_lo, hminus_hi]
  have B5 : 4 ≤ y5 * y5 ∧ y5 * y5 ≤ 3034437913/500000000 := by
    constructor <;> nlinarith [h5.1, h5.2, hminus_lo, hminus_hi]
  have B6 : 4 ≤ y6 * y6 ∧ y6 * y6 ≤ 3034437913/500000000 := by
    constructor <;> nlinarith [h6.1, h6.2, hminus_lo, hminus_hi]
  have W4 : 4 ≤ y4 * y4 ∧ y4 * y4 ≤ 8 := ⟨by linarith [B4.1], by linarith [B4.2]⟩
  have W5 : 4 ≤ y5 * y5 ∧ y5 * y5 ≤ 8 := ⟨by linarith [B5.1], by linarith [B5.2]⟩
  have W6 : 4 ≤ y6 * y6 ∧ y6 * y6 ≤ 8 := ⟨by linarith [B6.1], by linarith [B6.2]⟩
  have hp := P.p_QZECFIC_wt0 (y4 * y4) B4 (y5 * y5) B5 (y6 * y6) B6
  simp only [Flyspeck.y_of_x]
  rw [gamma3f_div_eq 1 1 1 _ _ _ 1 1 1 W4 W5 W6]
  linarith

set_option maxHeartbeats 0 in
/-- Record `QZECFIC wt0 corner`. -/
theorem d_QZECFIC_wt0_corner (P : PreparedNonlinear) : r_QZECFIC_wt0_corner := by
  intro y1 y2 y3 y4 y5 y6
  simp only [ineq, hplus]
  intro h1 h2 h3 h4 h5 h6
  have B4 : 4 ≤ y4 * y4 ∧ y4 * y4 ≤ 40401/10000 := by
    constructor <;> nlinarith [h4.1, h4.2, hminus_lo, hminus_hi]
  have B5 : 4 ≤ y5 * y5 ∧ y5 * y5 ≤ 40401/10000 := by
    constructor <;> nlinarith [h5.1, h5.2, hminus_lo, hminus_hi]
  have B6 : 4 ≤ y6 * y6 ∧ y6 * y6 ≤ 40401/10000 := by
    constructor <;> nlinarith [h6.1, h6.2, hminus_lo, hminus_hi]
  have W4 : 4 ≤ y4 * y4 ∧ y4 * y4 ≤ 8 := ⟨by linarith [B4.1], by linarith [B4.2]⟩
  have W5 : 4 ≤ y5 * y5 ∧ y5 * y5 ≤ 8 := ⟨by linarith [B5.1], by linarith [B5.2]⟩
  have W6 : 4 ≤ y6 * y6 ∧ y6 * y6 ≤ 8 := ⟨by linarith [B6.1], by linarith [B6.2]⟩
  have hp := P.p_QZECFIC_wt0_corner (y4 * y4) B4 (y5 * y5) B5 (y6 * y6) B6
  simp only [Flyspeck.y_of_x]
  rw [gamma3f_div_eq 1 1 1 _ _ _ 1 1 1 W4 W5 W6]
  linarith

set_option maxHeartbeats 0 in
/-- Record `QZECFIC wt0 sqrt8`. -/
theorem d_QZECFIC_wt0_sqrt8 (P : PreparedNonlinear) : r_QZECFIC_wt0_sqrt8 := by
  intro y1 y2 y3 y4 y5 y6
  simp only [ineq, hplus]
  intro h1 h2 h3 h4 h5 h6
  have B4 : 43917129/6250000 ≤ y4 * y4 ∧ y4 * y4 ≤ 8 := by
    constructor <;> nlinarith [h4.1, h4.2, hminus_lo, hminus_hi, sqrt8_mul_self, sqrt8_nonneg, sqrt8_gt, sqrt8_lt]
  have B5 : 4 ≤ y5 * y5 ∧ y5 * y5 ≤ 3034437913/500000000 := by
    constructor <;> nlinarith [h5.1, h5.2, hminus_lo, hminus_hi]
  have B6 : 4 ≤ y6 * y6 ∧ y6 * y6 ≤ 3034437913/500000000 := by
    constructor <;> nlinarith [h6.1, h6.2, hminus_lo, hminus_hi]
  have W4 : 4 ≤ y4 * y4 ∧ y4 * y4 ≤ 8 := ⟨by linarith [B4.1], by linarith [B4.2]⟩
  have W5 : 4 ≤ y5 * y5 ∧ y5 * y5 ≤ 8 := ⟨by linarith [B5.1], by linarith [B5.2]⟩
  have W6 : 4 ≤ y6 * y6 ∧ y6 * y6 ≤ 8 := ⟨by linarith [B6.1], by linarith [B6.2]⟩
  have hp := P.p_QZECFIC_wt0_sqrt8 (y4 * y4) B4 (y5 * y5) B5 (y6 * y6) B6
  simp only [Flyspeck.y_of_x, eta_y_sq (ups_48 W4 W5 W6)]
  rw [gamma3f_div_eq 0 1 1 _ _ _ 1 1 1 W4 W5 W6]
  simp only [FS.unit6, FS.eta2_456] at hp
  rcases hp with hp | hp <;>
  first
    | close_disj
    | (norm_num at hp; close_disj)
    | (norm_num at hp ⊢; close_disj)
    | (ring_nf at hp ⊢; close_disj)

set_option maxHeartbeats 0 in
/-- Record `QZECFIC wt1`. -/
theorem d_QZECFIC_wt1 (P : PreparedNonlinear) : r_QZECFIC_wt1 := by
  intro y1 y2 y3 y4 y5 y6
  simp only [ineq, hplus]
  intro h1 h2 h3 h4 h5 h6
  obtain rfl := le_antisymm h1.2 h1.1
  obtain rfl := le_antisymm h2.2 h2.1
  obtain rfl := le_antisymm h3.2 h3.1
  have q : sqrt2 * sqrt2 = 2 := by rw [sqrt2_eq]; exact s2_sq
  have hn4 : 0 < y4 := by linarith [h4.1, hminus_lo]
  have B4 : 242755033/40000000 ≤ y4 * y4 ∧ y4 * y4 ≤ 43917129/6250000 := by
    constructor <;> nlinarith [h4.1, h4.2, hminus_lo, hminus_hi]
  have B5 : 4 ≤ y5 * y5 ∧ y5 * y5 ≤ 3034437913/500000000 := by
    constructor <;> nlinarith [h5.1, h5.2, hminus_lo, hminus_hi]
  have B6 : 4 ≤ y6 * y6 ∧ y6 * y6 ≤ 3034437913/500000000 := by
    constructor <;> nlinarith [h6.1, h6.2, hminus_lo, hminus_hi]
  have W4 : 4 ≤ y4 * y4 ∧ y4 * y4 ≤ 8 := ⟨by linarith [B4.1], by linarith [B4.2]⟩
  have W5 : 4 ≤ y5 * y5 ∧ y5 * y5 ≤ 8 := ⟨by linarith [B5.1], by linarith [B5.2]⟩
  have W6 : 4 ≤ y6 * y6 ∧ y6 * y6 ≤ 8 := ⟨by linarith [B6.1], by linarith [B6.2]⟩
  simp only [Flyspeck.y_of_x, Flyspeck.dih4_x_div_sqrtdelta_posbranch, rotate4, q, eta_y_sq (ups_48 W4 W5 W6)]
  rw [gamma3f_div_eq (h0cut y4) 1 1 _ _ _ 2 2 2 W4 W5 W6, dih_div_222 W4 W6 W5]
  rcases le_total y4 (63/25) with s | s
  · have hp := P.p_QZECFIC_wt1_split_0_2 (y4 * y4) (by constructor <;> nlinarith [B4.1, B4.2, s, hn4]) (y5 * y5) B5 (y6 * y6) B6
    rw [h0cut_low s]
    simp only [FS.unit6, FS.eta2_456, FS.dih4_x_div_sqrtdelta_posbranch] at hp
    rcases hp with hp | hp <;>
    first
      | close_disj
      | (norm_num at hp; close_disj)
      | (norm_num at hp ⊢; close_disj)
      | (ring_nf at hp ⊢; close_disj)
  · have hp := P.p_QZECFIC_wt1_split_1_2 (y4 * y4) (by constructor <;> nlinarith [B4.1, B4.2, s, hn4]) (y5 * y5) B5 (y6 * y6) B6
    rw [gamma3f_div_h0cut4_high _ _ _ _ _ _ _ hn4 s]
    simp only [FS.unit6, FS.eta2_456, FS.dih4_x_div_sqrtdelta_posbranch] at hp
    rcases hp with hp | hp <;>
    first
      | close_disj
      | (norm_num at hp; close_disj)
      | (norm_num at hp ⊢; close_disj)
      | (ring_nf at hp ⊢; close_disj)

set_option maxHeartbeats 0 in
/-- Record `QZECFIC wt2 A`. -/
theorem d_QZECFIC_wt2_A (P : PreparedNonlinear) : r_QZECFIC_wt2_A := by
  intro y1 y2 y3 y4 y5 y6
  simp only [ineq, hplus]
  intro h1 h2 h3 h4 h5 h6
  obtain rfl := le_antisymm h1.2 h1.1
  obtain rfl := le_antisymm h2.2 h2.1
  obtain rfl := le_antisymm h3.2 h3.1
  have q : sqrt2 * sqrt2 = 2 := by rw [sqrt2_eq]; exact s2_sq
  have hn4 : 0 < y4 := by linarith [h4.1, hminus_lo]
  have hn5 : 0 < y5 := by linarith [h5.1, hminus_lo]
  have B4 : 242755033/40000000 ≤ y4 * y4 ∧ y4 * y4 ≤ 8 := by
    constructor <;> nlinarith [h4.1, h4.2, hminus_lo, hminus_hi, sqrt8_mul_self, sqrt8_nonneg, sqrt8_gt, sqrt8_lt]
  have B5 : 242755033/40000000 ≤ y5 * y5 ∧ y5 * y5 ≤ 8 := by
    constructor <;> nlinarith [h5.1, h5.2, hminus_lo, hminus_hi, sqrt8_mul_self, sqrt8_nonneg, sqrt8_gt, sqrt8_lt]
  have B6 : 4 ≤ y6 * y6 ∧ y6 * y6 ≤ 3034437913/500000000 := by
    constructor <;> nlinarith [h6.1, h6.2, hminus_lo, hminus_hi]
  have W4 : 4 ≤ y4 * y4 ∧ y4 * y4 ≤ 8 := ⟨by linarith [B4.1], by linarith [B4.2]⟩
  have W5 : 4 ≤ y5 * y5 ∧ y5 * y5 ≤ 8 := ⟨by linarith [B5.1], by linarith [B5.2]⟩
  have W6 : 4 ≤ y6 * y6 ∧ y6 * y6 ≤ 8 := ⟨by linarith [B6.1], by linarith [B6.2]⟩
  simp only [Flyspeck.y_of_x, Flyspeck.dih4_x_div_sqrtdelta_posbranch, rotate4, q, eta_y_sq (ups_48 W4 W5 W6)]
  rw [gamma3f_div_eq (h0cut y4) (h0cut y5) 1 _ _ _ 2 2 2 W4 W5 W6, dih_div_222 W4 W6 W5]
  rcases le_total y4 (63/25) with s4 | s4 <;> rcases le_total y5 (63/25) with s5 | s5
  · have hp := P.p_QZECFIC_wt2_A_split_0_4 (y4 * y4) (by constructor <;> nlinarith [B4.1, B4.2, s4, hn4])
      (y5 * y5) (by constructor <;> nlinarith [B5.1, B5.2, s5, hn5]) (y6 * y6) B6
    rw [h0cut_low s4]
    rw [h0cut_low s5]
    simp only [FS.unit6, FS.eta2_456, FS.dih4_x_div_sqrtdelta_posbranch] at hp
    rcases hp with hp | hp <;>
    first
      | close_disj
      | (norm_num at hp; close_disj)
      | (norm_num at hp ⊢; close_disj)
      | (ring_nf at hp ⊢; close_disj)
  · have hp := P.p_QZECFIC_wt2_A_split_1_4 (y4 * y4) (by constructor <;> nlinarith [B4.1, B4.2, s4, hn4])
      (y5 * y5) (by constructor <;> nlinarith [B5.1, B5.2, s5, hn5]) (y6 * y6) B6
    rw [h0cut_low s4]
    rw [gamma3f_div_h0cut5_high _ _ _ _ _ _ _ hn5 s5]
    simp only [FS.unit6, FS.eta2_456, FS.dih4_x_div_sqrtdelta_posbranch] at hp
    rcases hp with hp | hp <;>
    first
      | close_disj
      | (norm_num at hp; close_disj)
      | (norm_num at hp ⊢; close_disj)
      | (ring_nf at hp ⊢; close_disj)
  · have hp := P.p_QZECFIC_wt2_A_split_2_4 (y4 * y4) (by constructor <;> nlinarith [B4.1, B4.2, s4, hn4])
      (y5 * y5) (by constructor <;> nlinarith [B5.1, B5.2, s5, hn5]) (y6 * y6) B6
    rw [gamma3f_div_h0cut4_high _ _ _ _ _ _ _ hn4 s4]
    rw [h0cut_low s5]
    simp only [FS.unit6, FS.eta2_456, FS.dih4_x_div_sqrtdelta_posbranch] at hp
    rcases hp with hp | hp <;>
    first
      | close_disj
      | (norm_num at hp; close_disj)
      | (norm_num at hp ⊢; close_disj)
      | (ring_nf at hp ⊢; close_disj)
  · have hp := P.p_QZECFIC_wt2_A_split_3_4 (y4 * y4) (by constructor <;> nlinarith [B4.1, B4.2, s4, hn4])
      (y5 * y5) (by constructor <;> nlinarith [B5.1, B5.2, s5, hn5]) (y6 * y6) B6
    rw [gamma3f_div_h0cut4_high _ _ _ _ _ _ _ hn4 s4]
    rw [gamma3f_div_h0cut5_high _ _ _ _ _ _ _ hn5 s5]
    simp only [FS.unit6, FS.eta2_456, FS.dih4_x_div_sqrtdelta_posbranch] at hp
    rcases hp with hp | hp <;>
    first
      | close_disj
      | (norm_num at hp; close_disj)
      | (norm_num at hp ⊢; close_disj)
      | (ring_nf at hp ⊢; close_disj)

/-! ### Record `TSKAJXY-GXSABWC DIV` -/

theorem sqrt8_two : Real.sqrt 8 = 2 * Real.sqrt 2 := by
  rw [show (8:ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- The two terms with which the prepared inequality writes `-(8 mm2 / π) L`. -/
theorem mm2_shape (L : ℝ) :
    (((((((((L * 8) * 6) * Real.pi) * FS.const1) * (1/2)) * (Real.sqrt 8)) * 1) / (((6 * 4) * Real.pi) + (((6 * 20) * Real.pi) * (-FS.const1)))) * (-(1 / Real.pi))) +
      ((((((((L * 8) * Real.pi) * (1/2)) * (Real.sqrt 8)) * 1) / (((6 * 4) * Real.pi) + (((6 * 20) * Real.pi) * (-FS.const1)))) * 1) / Real.pi) =
      -((8 * FS.mm2 / Real.pi) * L) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have c1 : Real.pi * Real.pi⁻¹ = 1 := mul_inv_cancel₀ hpi
  have e1 : ((6 * 4) * Real.pi) + (((6 * 20) * Real.pi) * (-FS.const1)) = 6 * (4 * Real.pi - 20 * FS.sol0) := by
    unfold FS.const1; field_simp; ring
  rw [e1, sqrt8_two]
  unfold FS.mm2 FS.tau0 FS.const1
  linear_combination (-48 * L * FS.sol0 * Real.sqrt 2 * (6 * (4 * Real.pi - 20 * FS.sol0))⁻¹ * Real.pi⁻¹) * c1

theorem mm1_shape3 (S : ℝ) :
    ((((((((S * 2) * Real.pi) * FS.const1) * (Real.sqrt 8)) * 1) / ((4 * Real.pi) + ((20 * Real.pi) * (-FS.const1)))) * 1) / Real.pi) =
      (2 * FS.mm1 / Real.pi) * S := by
  rw [mm1_shape]; ring

theorem ups_SSL {a b c : ℝ} (ha : 4 ≤ a ∧ a ≤ 40401/10000) (hb : 4 ≤ b ∧ b ≤ 40401/10000) (hc : 196/25 ≤ c ∧ c ≤ 8) :
    0 ≤ FS.ups_x a b c :=
  ups_box (m := 0) (a1 := 4) (b1 := 40401/10000) (a2 := 4) (b2 := 40401/10000) (a3 := 196/25) (b3 := 8) (by vertices3) ha hb hc

theorem ups_SLS {a b c : ℝ} (ha : 4 ≤ a ∧ a ≤ 40401/10000) (hb : 196/25 ≤ b ∧ b ≤ 8) (hc : 4 ≤ c ∧ c ≤ 40401/10000) :
    0 ≤ FS.ups_x a b c :=
  ups_box (m := 0) (a1 := 4) (b1 := 40401/10000) (a2 := 196/25) (b2 := 8) (a3 := 4) (b3 := 40401/10000) (by vertices3) ha hb hc

theorem ldih_div_eq {x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 0 ≤ x1)
    (hu : 0 ≤ FS.ups_x x1 x2 x6 * FS.ups_x x1 x3 x5) :
    Flyspeck.ldih_x_div_sqrtdelta_posbranch x1 x2 x3 x4 x5 x6 =
      FS.ldih_x_div_sqrtdelta_posbranch x1 x2 x3 x4 x5 x6 := by
  unfold Flyspeck.ldih_x_div_sqrtdelta_posbranch FS.ldih_x_div_sqrtdelta_posbranch
  rw [dih_div_eq' h1 hu, hsqrt_of_nonneg h1, lfun_eq]

set_option maxHeartbeats 0 in
/-- Record `TSKAJXY-GXSABWC DIV`.  The functions are continued to `Δ ≤ 0`, so the clause `Δ < 0` is
not needed for the comparison of the definitions. -/
theorem d_TSKAJXY_GXSABWC_DIV (P : PreparedNonlinear) : r_TSKAJXY_GXSABWC_DIV := by
  intro x1 x2 x3 x4 x5 x6
  simp only [ineq]
  intro h1 h2 h3 h4 h5 h6
  have b1 : (196/25 : ℝ) ≤ x1 ∧ x1 ≤ 8 := by constructor <;> [(have := h1.1; norm_num at this; linarith); exact h1.2]
  have b4 : (196/25 : ℝ) ≤ x4 ∧ x4 ≤ 8 := by constructor <;> [(have := h4.1; norm_num at this; linarith); exact h4.2]
  have b2 : (4 : ℝ) ≤ x2 ∧ x2 ≤ 40401/10000 := by constructor <;> [exact h2.1; (have := h2.2; norm_num at this; linarith)]
  have b3 : (4 : ℝ) ≤ x3 ∧ x3 ≤ 40401/10000 := by constructor <;> [exact h3.1; (have := h3.2; norm_num at this; linarith)]
  have b5 : (4 : ℝ) ≤ x5 ∧ x5 ≤ 40401/10000 := by constructor <;> [exact h5.1; (have := h5.2; norm_num at this; linarith)]
  have b6 : (4 : ℝ) ≤ x6 ∧ x6 ≤ 40401/10000 := by constructor <;> [exact h6.1; (have := h6.2; norm_num at this; linarith)]
  have E0 : Flyspeck.sol_euler_x_div_sqrtdelta x1 x2 x3 x4 x5 x6 = FS.sol_euler_x_div_sqrtdelta x1 x2 x3 x4 x5 x6 :=
    sol_euler_eq_x (by linarith [b1.1]) (by linarith [b2.1]) (by linarith [b3.1]) (by linarith [b1.1, b2.1, b6.2])
      (by linarith [b1.1, b3.1, b5.2]) (by linarith [b2.1, b3.1, b4.2])
  have E345 : Flyspeck.sol_euler345_x_div_sqrtdelta x1 x2 x3 x4 x5 x6 = FS.sol_euler345_x_div_sqrtdelta x1 x2 x3 x4 x5 x6 :=
    sol_euler_eq_x (x1 := x5) (x2 := x3) (x3 := x4) (x4 := x2) (x5 := x6) (x6 := x1) (by linarith [b5.1]) (by linarith [b3.1]) (by linarith [b4.1])
      (by linarith [b5.1, b3.1, b1.2]) (by linarith [b5.1, b4.1, b6.2]) (by linarith [b3.1, b4.1, b2.2])
  have E156 : Flyspeck.sol_euler156_x_div_sqrtdelta x1 x2 x3 x4 x5 x6 = FS.sol_euler156_x_div_sqrtdelta x1 x2 x3 x4 x5 x6 :=
    sol_euler_eq_x (x1 := x6) (x2 := x1) (x3 := x5) (x4 := x3) (x5 := x4) (x6 := x2) (by linarith [b6.1]) (by linarith [b1.1]) (by linarith [b5.1])
      (by linarith [b6.1, b1.1, b2.2]) (by linarith [b6.1, b5.1, b4.2]) (by linarith [b1.1, b5.1, b3.2])
  have E246 : Flyspeck.sol_euler246_x_div_sqrtdelta x1 x2 x3 x4 x5 x6 = FS.sol_euler246_x_div_sqrtdelta x1 x2 x3 x4 x5 x6 :=
    sol_euler_eq_x (x1 := x4) (x2 := x2) (x3 := x6) (x4 := x1) (x5 := x5) (x6 := x3) (by linarith [b4.1]) (by linarith [b2.1]) (by linarith [b6.1])
      (by linarith [b4.1, b2.1, b3.2]) (by linarith [b4.1, b6.1, b5.2]) (by linarith [b2.1, b6.1, b1.2])
  have G2 : Flyspeck.ldih2_x_div_sqrtdelta_posbranch x1 x2 x3 x4 x5 x6 = FS.ldih2_x_div_sqrtdelta_posbranch x1 x2 x3 x4 x5 x6 :=
    ldih_div_eq (x1 := x2) (x2 := x3) (x3 := x1) (x4 := x5) (x5 := x6) (x6 := x4) (by linarith [b2.1])
      (mul_nonneg (ups_SSL b2 b3 b4) (ups_SLS b2 b1 b6))
  have G3 : Flyspeck.ldih3_x_div_sqrtdelta_posbranch x1 x2 x3 x4 x5 x6 = FS.ldih3_x_div_sqrtdelta_posbranch x1 x2 x3 x4 x5 x6 :=
    ldih_div_eq (x1 := x3) (x2 := x1) (x3 := x2) (x4 := x6) (x5 := x4) (x6 := x5) (by linarith [b3.1])
      (mul_nonneg (ups_SLS b3 b1 b5) (ups_SSL b3 b2 b4))
  have G5 : Flyspeck.ldih5_x_div_sqrtdelta_posbranch x1 x2 x3 x4 x5 x6 = FS.ldih5_x_div_sqrtdelta_posbranch x1 x2 x3 x4 x5 x6 :=
    ldih_div_eq (x1 := x5) (x2 := x3) (x3 := x4) (x4 := x2) (x5 := x6) (x6 := x1) (by linarith [b5.1])
      (mul_nonneg (ups_SSL b5 b3 b1) (ups_SLS b5 b4 b6))
  have G6 : Flyspeck.ldih6_x_div_sqrtdelta_posbranch x1 x2 x3 x4 x5 x6 = FS.ldih6_x_div_sqrtdelta_posbranch x1 x2 x3 x4 x5 x6 :=
    ldih_div_eq (x1 := x6) (x2 := x1) (x3 := x5) (x4 := x3) (x5 := x4) (x6 := x2) (by linarith [b6.1])
      (mul_nonneg (ups_SLS b6 b1 b2) (ups_SSL b6 b5 b4))
  rw [E0, E345, E156, E246, G2, G3, G5, G6, mm1_eq, mm2_eq, delta_x_eq]
  have hp := P.p_TSKAJXY_GXSABWC_DIV x1 b1 x2 b2 x3 b3 x4 b4 x5 b5 x6 b6
  rcases hp with hp | hp
  swap
  · right; exact hp
  left
  have k1 := mm1_shape3 (FS.sol_euler_x_div_sqrtdelta x1 x2 x3 x4 x5 x6)
  have k2 := mm1_shape3 (FS.sol_euler345_x_div_sqrtdelta x1 x2 x3 x4 x5 x6)
  have k3 := mm1_shape3 (FS.sol_euler156_x_div_sqrtdelta x1 x2 x3 x4 x5 x6)
  have k4 := mm1_shape3 (FS.sol_euler246_x_div_sqrtdelta x1 x2 x3 x4 x5 x6)
  have l2 := mm2_shape (FS.ldih2_x_div_sqrtdelta_posbranch x1 x2 x3 x4 x5 x6)
  have l3 := mm2_shape (FS.ldih3_x_div_sqrtdelta_posbranch x1 x2 x3 x4 x5 x6)
  have l5 := mm2_shape (FS.ldih5_x_div_sqrtdelta_posbranch x1 x2 x3 x4 x5 x6)
  have l6 := mm2_shape (FS.ldih6_x_div_sqrtdelta_posbranch x1 x2 x3 x4 x5 x6)
  simp only [FS.unit6] at hp
  linarith

end Flyspeck.Derive
