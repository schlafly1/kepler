/-
Sample port: the terminal quadrilateral `scs_4T3` of `OCBICBY` (`local/terminal.hl`,
`delta_4680581274`, `quad_4680581274_delta_issue`, `quad_4680581274_a`,
`quad_4680581274_derived`, `empty_4T3`), from the nonlinear inequalities
`main_nonlinear_terminal_v11`.

The quadrilateral has one side `3.01`, three sides `2` and the diagonals at least `3.01`.

* `diag_delta_neg`: a diagonal is less than `4` (`delta_4680581274`).
* `taum_x_eq`: `taum_x` of the squares is `taum`.
* `delta_gt_ten`: the triangle with two sides `2` has `delta > 10`: else the other diagonal
  is less than `3.01`, by `cayleyR_root_lt`, with no use of the function `enclosed` of
  Flyspeck (`quad_4680581274_delta_issue`).
* `quad_derived`: the inequality of the two triangles on the shorter diagonal
  (`quad_4680581274_derived`), with `cayleyR_five` for the four points.  Then the inequalities `4680581274 1x` with `OWZLKVY4`,
  and `4680581274 2x`.
* `empty_4T3`: the quadrilateral is cut by the shorter diagonal.
* `scsTerminals_of_two`: `ScsTerminals` from the two systems that are left.
-/
import KeplerSample.Owzlkvy

set_option linter.constructorNameAsVariable false

namespace Kepler.Sample
open Set Function Real

attribute [local irreducible] Flyspeck.cayleyR Flyspeck.cayleytr

/-- `delta_4680581274`. -/
theorem diag_delta_neg {a b : ℝ} (ha : 301 / 100 ≤ a) (hb : 4 ≤ b) :
    FS.delta_x (a * a) (2 * 2) (2 * 2) (b * b) (2 * 2) (301 / 100 * (301 / 100)) < 0 := by
  have e : FS.delta_x (a * a) (2 * 2) (2 * 2) (b * b) (2 * 2) (301 / 100 * (301 / 100)) =
      -((a * a) * (b * b) * (a * a + b * b - 12 - 301 / 100 * (301 / 100))) -
        2560461201 / 25000000 := by
    unfold FS.delta_x
    ring
  rw [e]
  have pa : 9 ≤ a * a := by nlinarith
  have pb : 16 ≤ b * b := by nlinarith
  have p : 9 * 16 ≤ (a * a) * (b * b) := mul_le_mul pa pb (by norm_num) (by positivity)
  have q : 4 ≤ a * a + b * b - 12 - 301 / 100 * (301 / 100) := by nlinarith
  have r := mul_le_mul p q (by norm_num) (by positivity)
  nlinarith

theorem ups_pos {x2 x3 x4 : ℝ} (b2 : 4 ≤ x2 ∧ x2 ≤ 64 / 10) (b3 : 4 ≤ x3 ∧ x3 ≤ 64 / 10)
    (b4 : 9 ≤ x4 ∧ x4 ≤ 101 / 10) : 0 < Flyspeck.ups_x x3 x2 x4 := by
  have e : Flyspeck.ups_x x3 x2 x4 = 4 * (x2 * x3) - (x4 - x2 - x3) ^ 2 := by
    unfold Flyspeck.ups_x
    ring
  rw [e]
  have p : 4 * 4 ≤ x2 * x3 := mul_le_mul b2.1 b3.1 (by norm_num) (by linarith [b2.1])
  have q : 0 ≤ (x4 - x2 - x3 + 4) * (4 - (x4 - x2 - x3)) :=
    mul_nonneg (by linarith [b2.2, b3.2, b4.1]) (by linarith [b2.1, b3.1, b4.2])
  nlinarith

/-- `taum_taum_x`. -/
theorem taum_x_eq {y1 y2 y3 y4 y5 y6 : ℝ} (h1 : 0 ≤ y1) (h2 : 0 ≤ y2) (h3 : 0 ≤ y3)
    (h4 : 0 ≤ y4) (h5 : 0 ≤ y5) (h6 : 0 ≤ y6) :
    Flyspeck.taum_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) =
      Flyspeck.taum y1 y2 y3 y4 y5 y6 := by
  simp only [Flyspeck.taum_x, Flyspeck.rhazim_x, Flyspeck.rhazim2_x, Flyspeck.rhazim3_x,
    Flyspeck.rhazim2, Flyspeck.rhazim3, Flyspeck.node2_y, Flyspeck.node3_y, Flyspeck.rhazim,
    Flyspeck.Derive.hsqrt_of_nonneg (mul_self_nonneg y1),
    Flyspeck.Derive.hsqrt_of_nonneg (mul_self_nonneg y2),
    Flyspeck.Derive.hsqrt_of_nonneg (mul_self_nonneg y3),
    Flyspeck.Derive.hsqrt_of_nonneg (mul_self_nonneg y4),
    Flyspeck.Derive.hsqrt_of_nonneg (mul_self_nonneg y5),
    Flyspeck.Derive.hsqrt_of_nonneg (mul_self_nonneg y6),
    sqrt_mul_self h1, sqrt_mul_self h2, sqrt_mul_self h3, sqrt_mul_self h4, sqrt_mul_self h5,
    sqrt_mul_self h6]
  rw [taum_eq_rho]

section terminals
variable (tm : Flyspeck.P_main_nonlinear_terminal_v11)
include tm

/-- `quad_4680581274_delta_issue`: the triangle with two sides `2` has `delta > 10`, as the
other diagonal `y0` is not less than `3.01`. -/
theorem delta_gt_ten {y0 y1 y2 y3 y4 y7 : ℝ} (n1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25)
    (n2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (n3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (n4 : 2 ≤ y7 ∧ y7 ≤ 63 / 25)
    (h4 : 301 / 100 ≤ y4) (h4u : y4 ≤ 1583 / 500) (hle : y4 ≤ y0)
    (F2 : Flyspeck.cayleyR (y3 * y3) (y2 * y2) (y1 * y1) (y7 * y7) (y4 * y4) (2 * 2) (2 * 2)
      (2 * 2) (301 / 100 * (301 / 100)) (y0 * y0) = 0)
    (S5 : FS.delta_x4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (2 * 2) (2 * 2) < 0) :
    10 < FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (2 * 2) (2 * 2) := by
  -- the squares
  have q1 : 4 ≤ y1 * y1 ∧ y1 * y1 ≤ 3969 / 625 :=
    ⟨by nlinarith [n1.1], by nlinarith [n1.1, n1.2]⟩
  have q2 : 4 ≤ y2 * y2 ∧ y2 * y2 ≤ 3969 / 625 :=
    ⟨by nlinarith [n2.1], by nlinarith [n2.1, n2.2]⟩
  have q3 : 4 ≤ y3 * y3 ∧ y3 * y3 ≤ 3969 / 625 :=
    ⟨by nlinarith [n3.1], by nlinarith [n3.1, n3.2]⟩
  have q7 : 4 ≤ y7 * y7 ∧ y7 * y7 ≤ 3969 / 625 :=
    ⟨by nlinarith [n4.1], by nlinarith [n4.1, n4.2]⟩
  have q4 : 301 / 100 * (301 / 100) ≤ y4 * y4 ∧ y4 * y4 ≤ 1583 / 500 * (1583 / 500) :=
    ⟨by nlinarith, by nlinarith⟩
  have q5 : (4 : ℝ) ≤ 2 * 2 ∧ (2 : ℝ) * 2 ≤ 4 := by constructor <;> norm_num
  have q9 : (301 / 100 : ℝ) * (301 / 100) ≤ 301 / 100 * (301 / 100) ∧
      (301 / 100 : ℝ) * (301 / 100) ≤ 301 / 100 * (301 / 100) := ⟨le_rfl, le_rfl⟩
  by_contra hc
  rw [not_lt] at hc
  have eu : Flyspeck.ups_x (y2 * y2) (y3 * y3) (y4 * y4) =
      Flyspeck.ups_x (y3 * y3) (y2 * y2) (y4 * y4) := by
    unfold Flyspeck.ups_x; ring
  have kT := tm.i4680581274_delta_issue_cayleytr (y1 * y1) (301 / 100 * (301 / 100))
    (y2 * y2) (y3 * y3) (y4 * y4) (2 * 2) (2 * 2) (y7 * y7) (2 * 2) (301 / 100 * (301 / 100))
  simp only [Flyspeck.r_4680581274_delta_issue_cayleytr, Flyspeck.ineq,
    Flyspeck.Derive.delta_x_eq, Flyspeck.Derive.delta_x4_eq] at kT
  have kR := tm.i4680581274_delta_issue_cayleyR (y1 * y1) (301 / 100 * (301 / 100))
    (y2 * y2) (y3 * y3) (y4 * y4) (2 * 2) (2 * 2) (y7 * y7) (2 * 2) (301 / 100 * (301 / 100))
  simp only [Flyspeck.r_4680581274_delta_issue_cayleyR, Flyspeck.ineq,
    Flyspeck.Derive.delta_x_eq, Flyspeck.Derive.delta_x4_eq] at kR
  have c1 : (4 : ℝ) ≤ y1 * y1 ∧ y1 * y1 ≤ 2 * (63 / 50) * 2 * (63 / 50) :=
    ⟨q1.1, by linarith [q1.2]⟩
  have c2 : (4 : ℝ) ≤ y2 * y2 ∧ y2 * y2 ≤ 2 * (63 / 50) * 2 * (63 / 50) :=
    ⟨q2.1, by linarith [q2.2]⟩
  have c3 : (4 : ℝ) ≤ y3 * y3 ∧ y3 * y3 ≤ 2 * (63 / 50) * 2 * (63 / 50) :=
    ⟨q3.1, by linarith [q3.2]⟩
  have c7 : (4 : ℝ) ≤ y7 * y7 ∧ y7 * y7 ≤ 2 * (63 / 50) * 2 * (63 / 50) :=
    ⟨q7.1, by linarith [q7.2]⟩
  have hd : 0 < 2 * Flyspeck.ups_x (y3 * y3) (y2 * y2) (y4 * y4) *
      (301 / 100 * (301 / 100)) + Flyspeck.cayleytr (y3 * y3) (y2 * y2) (y1 * y1) (y7 * y7)
        (y4 * y4) (2 * 2) (2 * 2) (2 * 2) (301 / 100 * (301 / 100)) 0 := by
    rcases kT c1 c2 c3 q4 q5 q5 c7 q5 q9 q9 with h | h | h
    · rw [eu] at h
      exact h
    · linarith
    · linarith
  have he : 0 < Flyspeck.cayleyR (y3 * y3) (y2 * y2) (y1 * y1) (y7 * y7)
      (y4 * y4) (2 * 2) (2 * 2) (2 * 2) (301 / 100 * (301 / 100))
      (301 / 100 * (301 / 100)) := by
    rcases kR c1 c2 c3 q4 q5 q5 c7 q5 q9 q9 with h | h | h
    · exact h
    · linarith
    · linarith
  have ha : 0 < Flyspeck.ups_x (y3 * y3) (y2 * y2) (y4 * y4) :=
    ups_pos ⟨q2.1, by linarith [q2.2]⟩ ⟨q3.1, by linarith [q3.2]⟩
      ⟨by linarith [q4.1], by linarith [q4.2]⟩
  have hroot := cayleyR_root_lt F2 ha hd he
  have h3 : 301 / 100 ≤ y0 := h4.trans hle
  have hsq : 301 / 100 * (301 / 100) ≤ y0 * y0 :=
    mul_le_mul h3 h3 (by norm_num) (by linarith)
  exact absurd hroot (not_lt.2 hsq)

/-- `quad_4680581274_derived`.  The points `v2 v3` are the ends of the shorter diagonal; the
sides at `v1` are `2`, and the sides at `v4` are `2` and `3.01`. -/
theorem quad_derived {v1 v2 v3 v4 : Space} (n1 : 2 ≤ ‖v1‖ ∧ ‖v1‖ ≤ 63 / 25)
    (n2 : 2 ≤ ‖v2‖ ∧ ‖v2‖ ≤ 63 / 25) (n3 : 2 ≤ ‖v3‖ ∧ ‖v3‖ ≤ 63 / 25)
    (n4 : 2 ≤ ‖v4‖ ∧ ‖v4‖ ≤ 63 / 25) (e12 : dist v1 v2 = 2) (e13 : dist v1 v3 = 2)
    (e34 : dist v3 v4 = 2) (e24 : dist v2 v4 = 301 / 100) (h4 : 301 / 100 ≤ dist v2 v3)
    (hle : dist v2 v3 ≤ dist v1 v4) (hlt : dist v1 v4 < 4) :
    513 / 1000 < Flyspeck.taum ‖v1‖ ‖v2‖ ‖v3‖ (dist v2 v3) 2 2 +
      Flyspeck.taum ‖v4‖ ‖v2‖ ‖v3‖ (dist v2 v3) 2 (301 / 100) := by
  have F1 := delta_four v4 v1 v2 v3
  rw [dist_comm v4 v1, dist_comm v4 v2, dist_comm v4 v3, e24, e34, e13, e12] at F1
  have F2 := cayleyR_five v3 v2 v1 v4
  rw [dist_comm v3 v2, dist_comm v3 v1, dist_comm v2 v1, e13, e34, e12, e24] at F2
  simp only [pow_two] at F1 F2
  generalize ‖v1‖ = y1 at n1 F2 ⊢
  generalize ‖v2‖ = y2 at n2 F2 ⊢
  generalize ‖v3‖ = y3 at n3 F2 ⊢
  generalize ‖v4‖ = y7 at n4 F2 ⊢
  generalize dist v2 v3 = y4 at F1 F2 h4 hle ⊢
  generalize dist v1 v4 = y0 at F1 F2 hle hlt
  have t2 : (2 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 2 := ⟨le_rfl, le_rfl⟩
  -- the diagonal is at most `3.166`
  have h4u : y4 ≤ 1583 / 500 := by
    by_contra hc
    rw [not_le] at hc
    have key := tm.i4680581274_delta_top_issue y0 (301 / 100) 2 y4 2 2
    simp only [Flyspeck.r_4680581274_delta_top_issue, Flyspeck.ineq, Flyspeck.delta_y,
      Flyspeck.Derive.delta_x_eq] at key
    have := key ⟨by linarith, hlt.le⟩ ⟨le_rfl, le_rfl⟩ t2 ⟨hc.le, by linarith⟩ t2 t2
    linarith
  -- the sign of `delta_x4`
  have S5 : FS.delta_x4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (2 * 2) (2 * 2) < 0 := by
    have key := tm.i4559601669 y1 2 2 y4 y2 y3
    simp only [Flyspeck.r_4559601669, Flyspeck.ineq, Flyspeck.delta4_y, Flyspeck.y_of_x,
      Flyspeck.Derive.delta_x4_eq] at key
    have h := key n1 t2 t2 ⟨h4, by linarith⟩ n2 n3
    have e : FS.delta_x4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (2 * 2) (2 * 2) =
        FS.delta_x4 (y1 * y1) (2 * 2) (2 * 2) (y4 * y4) (y2 * y2) (y3 * y3) := by
      unfold FS.delta_x4; ring
    rw [e]
    exact h
  -- the squares
  have q1 : 4 ≤ y1 * y1 ∧ y1 * y1 ≤ 3969 / 625 :=
    ⟨by nlinarith [n1.1], by nlinarith [n1.1, n1.2]⟩
  have q2 : 4 ≤ y2 * y2 ∧ y2 * y2 ≤ 3969 / 625 :=
    ⟨by nlinarith [n2.1], by nlinarith [n2.1, n2.2]⟩
  have q3 : 4 ≤ y3 * y3 ∧ y3 * y3 ≤ 3969 / 625 :=
    ⟨by nlinarith [n3.1], by nlinarith [n3.1, n3.2]⟩
  have q7 : 4 ≤ y7 * y7 ∧ y7 * y7 ≤ 3969 / 625 :=
    ⟨by nlinarith [n4.1], by nlinarith [n4.1, n4.2]⟩
  have q4 : 301 / 100 * (301 / 100) ≤ y4 * y4 ∧ y4 * y4 ≤ 1583 / 500 * (1583 / 500) :=
    ⟨by nlinarith, by nlinarith⟩
  have q5 : (4 : ℝ) ≤ 2 * 2 ∧ (2 : ℝ) * 2 ≤ 4 := by constructor <;> norm_num
  have q9 : (301 / 100 : ℝ) * (301 / 100) ≤ 301 / 100 * (301 / 100) ∧
      (301 / 100 : ℝ) * (301 / 100) ≤ 301 / 100 * (301 / 100) := ⟨le_rfl, le_rfl⟩
  have h10 := delta_gt_ten tm n1 n2 n3 n4 h4 h4u hle F2 S5
  -- the triangle with the side `3.01`
  have kB := tm.i4680581274_2x (y7 * y7) (y3 * y3) (y2 * y2) (y4 * y4)
    (301 / 100 * (301 / 100)) (2 * 2)
  simp only [Flyspeck.r_4680581274_2x, Flyspeck.ineq, two_h0_eq] at kB
  have hB := kB ⟨q7.1, by linarith [q7.2]⟩ ⟨q3.1, by linarith [q3.2]⟩ ⟨q2.1, by linarith [q2.2]⟩
    ⟨by linarith [q4.1], by linarith [q4.2]⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  rw [taum_x_eq (by linarith [n4.1]) (by linarith [n3.1]) (by linarith [n2.1]) (by linarith)
    (by norm_num) (by norm_num), taum_sym y7 y2 y3 y4 2 (301 / 100)] at hB
  -- the triangle with two sides `2`
  have kA := tm.i4680581274_1x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (2 * 2) (2 * 2)
  simp only [Flyspeck.r_4680581274_1x, Flyspeck.ineq, two_h0_eq,
    Flyspeck.Derive.delta_x_eq] at kA
  have hA : Flyspeck.taud_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (2 * 2) (2 * 2) >
      -(7 / 250) := by
    rcases kA ⟨q1.1, by linarith [q1.2]⟩ ⟨q2.1, by linarith [q2.2]⟩ ⟨q3.1, by linarith [q3.2]⟩
      ⟨by linarith [q4.1], by linarith [q4.2]⟩ ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ with h | h
    · exact h
    · linarith
  have hO := OWZLKVY4 tm n1 n2 n3 ⟨h4, by linarith⟩ (by linarith)
  have hAO : -(7 / 250) < Flyspeck.taum y1 y2 y3 y4 2 2 := lt_of_lt_of_le hA hO
  clear F1 F2 kA kB hA hO
  generalize Flyspeck.taum y1 y2 y3 y4 2 2 = A at hAO ⊢
  generalize Flyspeck.taum y7 y2 y3 y4 2 (301 / 100) = B at hB ⊢
  linarith

/-- `empty_4T3`, from the inequalities `4559601669`, `2314572187`, `7796879304`, `8346775862`,
`8631418063` and `4680581274`. -/
theorem empty_4T3 : scsArrow {scs_4T3} ∅ := by
  have c1 := cstab_eq
  unfold scs_4T3
  apply quad_arrow
  · intro i j h
    rw [funlist_mod]
    have hr : i % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have hs : j % 4 < 4 := Nat.mod_lt _ (by norm_num)
    generalize i % 4 = r at h hr ⊢
    generalize j % 4 = s at h hs ⊢
    interval_cases r <;> interval_cases s <;>
      first
      | exact absurd rfl h
      | (simp [funlist, psort, assocD]; done)
      | (simp [funlist, psort, assocD]; linarith)
  intro vv hV hper hb hinj hc
  have nb : ∀ i, 2 ≤ ‖vv i‖ ∧ ‖vv i‖ ≤ 63 / 25 := fun i => by
    have := annulus_norm (hV ⟨i, rfl⟩)
    exact ⟨this.1, by linarith [this.2]⟩
  have h01 := hb 0 1
  have h12 := hb 1 2
  have h23 := hb 2 3
  have h03 := hb 0 3
  have h02 := hb 0 2
  have h13 := hb 1 3
  simp [funlist, psort, assocD] at h01 h12 h23 h03 h02 h13
  have e01 : dist (vv 0) (vv 1) = 301 / 100 :=
    le_antisymm (by linarith [h01.2]) (by linarith [h01.1])
  have e12 : dist (vv 1) (vv 2) = 2 := le_antisymm (by linarith [h12.2]) (by linarith [h12.1])
  have e23 : dist (vv 2) (vv 3) = 2 := le_antisymm (by linarith [h23.2]) (by linarith [h23.1])
  have e03 : dist (vv 0) (vv 3) = 2 := le_antisymm (by linarith [h03.2]) (by linarith [h03.1])
  have e10 : dist (vv 1) (vv 0) = 301 / 100 := by rw [dist_comm]; exact e01
  have e21 : dist (vv 2) (vv 1) = 2 := by rw [dist_comm]; exact e12
  have e32 : dist (vv 3) (vv 2) = 2 := by rw [dist_comm]; exact e23
  have e30 : dist (vv 3) (vv 0) = 2 := by rw [dist_comm]; exact e03
  have l02 : 301 / 100 ≤ dist (vv 0) (vv 2) := by linarith [h02.1]
  have l13 : 301 / 100 ≤ dist (vv 1) (vv 3) := by linarith [h13.1]
  -- the diagonals are less than `4`
  have u02 : dist (vv 0) (vv 2) < 4 := by
    by_contra hc4
    rw [not_lt] at hc4
    have h := delta_four (vv 3) (vv 1) (vv 0) (vv 2)
    rw [dist_comm (vv 3) (vv 1), e30, e32, e12, e10] at h
    simp only [pow_two] at h
    linarith [diag_delta_neg l13 hc4]
  have u13 : dist (vv 1) (vv 3) < 4 := by
    by_contra hc4
    rw [not_lt] at hc4
    have h := delta_four (vv 2) (vv 0) (vv 1) (vv 3)
    rw [dist_comm (vv 2) (vv 0), e21, e23, e03, e01] at h
    simp only [pow_two] at h
    linarith [diag_delta_neg l02 hc4]
  have nc01 := annulus_nc (nb 0) (nb 1) (by linarith) (by linarith)
  have nc12 := annulus_nc (nb 1) (nb 2) (by linarith) (by linarith)
  have nc23 := annulus_nc (nb 2) (nb 3) (by linarith) (by linarith)
  have nc30 := annulus_nc (nb 3) (nb 0) (by linarith) (by linarith)
  rcases le_total (dist (vv 0) (vv 2)) (dist (vv 1) (vv 3)) with hd | hd
  · -- the diagonal from node 0 to node 2
    have nc02 := annulus_nc (nb 0) (nb 2) (by linarith) u02
    have nc20 := annulus_nc (nb 2) (nb 0) (by rw [dist_comm]; linarith) (by rw [dist_comm]; exact u02)
    have T1 : tau3 (vv 0) (vv 1) (vv 2) = Flyspeck.taum ‖vv 1‖ ‖vv 0‖ ‖vv 2‖
        (dist (vv 0) (vv 2)) 2 (301 / 100) := by
      rw [tau3_eq_taum_nc nc01 nc02 nc12, e12, e01]
      exact (taum_12 _ _ _ _ _ _).symm
    have T2 : tau3 (vv 2) (vv 3) (vv 0) = Flyspeck.taum ‖vv 3‖ ‖vv 0‖ ‖vv 2‖
        (dist (vv 0) (vv 2)) 2 2 := by
      rw [tau3_eq_taum_nc nc23 nc20 nc30, e30, e23, dist_comm (vv 2) (vv 0)]
      exact (taum_rot _ _ _ _ _ _).symm
    rw [quad_split_02 hper hinj hc nc02, T1, T2]
    have := quad_derived tm (nb 3) (nb 0) (nb 2) (nb 1) e30 e32 e21 e01 l02
      (by rw [dist_comm (vv 3) (vv 1)]; exact hd) (by rw [dist_comm (vv 3) (vv 1)]; exact u13)
    linarith
  · -- the diagonal from node 1 to node 3
    have nc13 := annulus_nc (nb 1) (nb 3) (by linarith) u13
    have nc31 := annulus_nc (nb 3) (nb 1) (by rw [dist_comm]; linarith) (by rw [dist_comm]; exact u13)
    have T1 : tau3 (vv 1) (vv 2) (vv 3) = Flyspeck.taum ‖vv 2‖ ‖vv 1‖ ‖vv 3‖
        (dist (vv 1) (vv 3)) 2 2 := by
      rw [tau3_eq_taum_nc nc12 nc13 nc23, e23, e12]
      exact (taum_12 _ _ _ _ _ _).symm
    have T2 : tau3 (vv 3) (vv 0) (vv 1) = Flyspeck.taum ‖vv 0‖ ‖vv 1‖ ‖vv 3‖
        (dist (vv 1) (vv 3)) 2 (301 / 100) := by
      rw [tau3_eq_taum_nc nc30 nc31 nc01, e01, e30, dist_comm (vv 3) (vv 1)]
      exact (taum_rot _ _ _ _ _ _).symm
    rw [quad_split_13 hper hinj hc nc13, T1, T2]
    have := quad_derived tm (nb 2) (nb 1) (nb 3) (nb 0) e21 e23 e30 e10 l13
      (by rw [dist_comm (vv 2) (vv 0)]; exact hd) (by rw [dist_comm (vv 2) (vv 0)]; exact u02)
    linarith

/-- The terminal systems, from the nonlinear inequalities and the two systems `scs_6T1` and
`scs_5T1`. -/
theorem scsTerminals_of_two (t6T1 : scsArrow {scs_6T1} ∅) (t5T1 : scsArrow {scs_5T1} ∅) :
    ScsTerminals :=
  scsTerminals_of_three tm t6T1 t5T1 (empty_4T3 tm)

end terminals

end Kepler.Sample
