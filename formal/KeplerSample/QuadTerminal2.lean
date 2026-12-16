/-
Sample port: the terminal quadrilaterals `scs_4T4` and `scs_4T5` of `OCBICBY`
(`local/terminal.hl`, `empty_4T4`, `empty_4T5`), from the nonlinear inequalities
`main_nonlinear_terminal_v11`.

Each quadrilateral is cut by the diagonal from node 1 to node 3 (`quad_split_13`), and each of
the two triangles has one inequality:

* `empty_4T4`: `5405130650` and `3603097872`;
* `empty_4T5`: `9096461391` and `2445657182`.
-/
import KeplerSample.QuadSplit

namespace Kepler.Sample
open Set Function Real

/-- `taum_sym2`, the first and second nodes exchanged. -/
theorem taum_12 (y1 y2 y3 y4 y5 y6 : ℝ) :
    Flyspeck.taum y2 y1 y3 y5 y4 y6 = Flyspeck.taum y1 y2 y3 y4 y5 y6 := by
  rw [taum_sym y2 y3 y1 y5 y6 y4, taum_rot y1 y2 y3 y4 y5 y6]

/-- `DELTA_Y_POS_4POINTS`, with the origin. -/
theorem delta_y_nonneg (a b c : Space) :
    0 ≤ Flyspeck.delta_y ‖a‖ ‖b‖ ‖c‖ (dist b c) (dist a c) (dist a b) := by
  unfold Flyspeck.delta_y
  rw [Flyspeck.Derive.delta_x_eq]
  have e := delta_x_triple a b c
  simp only [pow_two] at e
  rw [e]
  nlinarith [mul_self_nonneg (triple a b c)]

section terminals
variable (tm : Flyspeck.P_main_nonlinear_terminal_v11)
include tm

/-- `empty_4T4`, from the inequalities `5405130650` and `3603097872`. -/
theorem empty_4T4 : scsArrow {scs_4T4} ∅ := by
  have c1 := cstab_eq
  have c2 := two_h0_eq'
  have s1 := sqrt8_lo
  have s2 := sqrt8_bounds.2
  unfold scs_4T4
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
  have h13 := hb 1 3
  have h12 := hb 1 2
  have h23 := hb 2 3
  have h31 := hb 3 1
  have h01 := hb 0 1
  have h30 := hb 3 0
  simp [funlist, psort, assocD] at h13 h12 h23 h31 h01 h30
  have nc13 := annulus_nc (nb 1) (nb 3) (by linarith [h13.1]) (by linarith [h13.2])
  have nc12 := annulus_nc (nb 1) (nb 2) (by linarith [h12.1]) (by linarith [h12.2])
  have nc23 := annulus_nc (nb 2) (nb 3) (by linarith [h23.1]) (by linarith [h23.2])
  have nc31 := annulus_nc (nb 3) (nb 1) (by linarith [h31.1]) (by linarith [h31.2])
  have nc01 := annulus_nc (nb 0) (nb 1) (by linarith [h01.1]) (by linarith [h01.2])
  have nc30 := annulus_nc (nb 3) (nb 0) (by linarith [h30.1]) (by linarith [h30.2])
  rw [quad_split_13 hper hinj hc nc13, tau3_eq_taum_nc nc12 nc13 nc23,
    tau3_eq_taum_nc nc30 nc31 nc01]
  -- the triangle 3 0 1
  have keyA := tm.i5405130650 ‖vv 0‖ ‖vv 3‖ ‖vv 1‖ (dist (vv 3) (vv 1)) (dist (vv 0) (vv 1))
    (dist (vv 3) (vv 0))
  simp only [Flyspeck.r_5405130650, Flyspeck.ineq] at keyA
  rw [taum_12 ‖vv 3‖ ‖vv 0‖ ‖vv 1‖ (dist (vv 0) (vv 1)) (dist (vv 3) (vv 1))
    (dist (vv 3) (vv 0))] at keyA
  have edA : Flyspeck.delta_y ‖vv 0‖ ‖vv 3‖ ‖vv 1‖ (dist (vv 3) (vv 1)) (dist (vv 0) (vv 1))
      (dist (vv 3) (vv 0)) = Flyspeck.delta_y ‖vv 3‖ ‖vv 0‖ ‖vv 1‖ (dist (vv 0) (vv 1))
      (dist (vv 3) (vv 1)) (dist (vv 3) (vv 0)) := by
    unfold Flyspeck.delta_y Flyspeck.delta_x; ring
  rw [edA] at keyA
  have dA := delta_y_nonneg (vv 3) (vv 0) (vv 1)
  -- the triangle 1 2 3
  have keyB := tm.i3603097872 ‖vv 2‖ ‖vv 3‖ ‖vv 1‖ (dist (vv 1) (vv 3)) (dist (vv 1) (vv 2))
    (dist (vv 2) (vv 3))
  simp only [Flyspeck.r_3603097872, Flyspeck.ineq] at keyB
  rw [taum_rot ‖vv 1‖ ‖vv 2‖ ‖vv 3‖ (dist (vv 2) (vv 3)) (dist (vv 1) (vv 3))
    (dist (vv 1) (vv 2))] at keyB
  have edB : Flyspeck.delta_y ‖vv 2‖ ‖vv 3‖ ‖vv 1‖ (dist (vv 1) (vv 3)) (dist (vv 1) (vv 2))
      (dist (vv 2) (vv 3)) = Flyspeck.delta_y ‖vv 1‖ ‖vv 2‖ ‖vv 3‖ (dist (vv 2) (vv 3))
      (dist (vv 1) (vv 3)) (dist (vv 1) (vv 2)) := by
    unfold Flyspeck.delta_y Flyspeck.delta_x; ring
  rw [edB] at keyB
  have dB := delta_y_nonneg (vv 1) (vv 2) (vv 3)
  have e31 : dist (vv 3) (vv 1) = dist (vv 1) (vv 3) := dist_comm _ _
  rcases keyA (nb 0) (nb 3) (nb 1) ⟨by linarith [h31.1], by linarith [h31.2]⟩
    ⟨by linarith [h01.1], by linarith [h01.2]⟩ ⟨by linarith [h30.1], by linarith [h30.2]⟩
    with hA | hA
  swap
  · linarith
  rcases keyB (nb 2) (nb 3) (nb 1) ⟨by linarith [h13.1], by linarith [h13.2]⟩
    ⟨by linarith [h12.1], by linarith [h12.2]⟩ ⟨by linarith [h23.1], by linarith [h23.2]⟩
    with hB | hB
  swap
  · linarith
  linarith

/-- `empty_4T5`, from the inequalities `9096461391` and `2445657182`. -/
theorem empty_4T5 : scsArrow {scs_4T5} ∅ := by
  have c1 := cstab_eq
  have c2 := two_h0_eq'
  unfold scs_4T5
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
  have h13 := hb 1 3
  have h12 := hb 1 2
  have h23 := hb 2 3
  have h31 := hb 3 1
  have h01 := hb 0 1
  have h30 := hb 3 0
  simp [funlist, psort, assocD] at h13 h12 h23 h31 h01 h30
  have nc13 := annulus_nc (nb 1) (nb 3) (by linarith [h13.1]) (by linarith [h13.2])
  have nc12 := annulus_nc (nb 1) (nb 2) (by linarith [h12.1]) (by linarith [h12.2])
  have nc23 := annulus_nc (nb 2) (nb 3) (by linarith [h23.1]) (by linarith [h23.2])
  have nc31 := annulus_nc (nb 3) (nb 1) (by linarith [h31.1]) (by linarith [h31.2])
  have nc01 := annulus_nc (nb 0) (nb 1) (by linarith [h01.1]) (by linarith [h01.2])
  have nc30 := annulus_nc (nb 3) (nb 0) (by linarith [h30.1]) (by linarith [h30.2])
  rw [quad_split_13 hper hinj hc nc13, tau3_eq_taum_nc nc12 nc13 nc23,
    tau3_eq_taum_nc nc30 nc31 nc01]
  -- the triangle 3 0 1
  have keyA := tm.i9096461391 ‖vv 1‖ ‖vv 3‖ ‖vv 0‖ (dist (vv 3) (vv 0)) (dist (vv 0) (vv 1))
    (dist (vv 3) (vv 1))
  simp only [Flyspeck.r_9096461391, Flyspeck.ineq] at keyA
  rw [← taum_rot ‖vv 1‖ ‖vv 3‖ ‖vv 0‖ (dist (vv 3) (vv 0)) (dist (vv 0) (vv 1))
    (dist (vv 3) (vv 1))] at keyA
  -- the triangle 1 2 3
  have keyB := tm.i2445657182 ‖vv 1‖ ‖vv 3‖ ‖vv 2‖ (dist (vv 2) (vv 3)) (dist (vv 1) (vv 2))
    (dist (vv 1) (vv 3))
  simp only [Flyspeck.r_2445657182, Flyspeck.ineq] at keyB
  rw [taum_sym ‖vv 1‖ ‖vv 2‖ ‖vv 3‖ (dist (vv 2) (vv 3)) (dist (vv 1) (vv 3))
    (dist (vv 1) (vv 2))] at keyB
  have hA := keyA (nb 1) (nb 3) (nb 0) ⟨by linarith [h30.1], by linarith [h30.2]⟩
    ⟨by linarith [h01.1], by linarith [h01.2]⟩ ⟨by linarith [h31.1], by linarith [h31.2]⟩
  have hB := keyB (nb 1) (nb 3) (nb 2) ⟨by linarith [h23.1], by linarith [h23.2]⟩
    ⟨by linarith [h12.1], by linarith [h12.2]⟩ ⟨by linarith [h13.1], by linarith [h13.2]⟩
  linarith

end terminals

end Kepler.Sample
