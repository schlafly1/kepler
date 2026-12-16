/-
Sample port: the seven terminal triangles of `OCBICBY` (`local/terminal.hl`, `empty_3T1` to
`empty_3T7`), from the nonlinear inequalities `main_nonlinear_terminal_v11`.

* `dihV_eq_dih_y_nc`: `dihV` at the origin is Flyspeck's `dih_y` of the six lengths where the
  first point is not on a line through the origin with either of the others.  `dihV_eq_dih_y`
  of `DihY.lean` is the case that the three points and the origin are not in a plane; in a
  plane both sides are `0` or `π` (`dih_scalar_flat`).
* `annulus_nc`: two points of the annulus at distance from `2` to `4` are not on a line through
  the origin (`NONPARALLEL_BALL_ANNULUS40`).
* `tau3_eq_taum_nc`: `tau3_taum_40`.
* `tri_arrow`: an unadorned system of triangles has no minimizer if `taum` is at least its
  constant on its lengths (`taustar_taum`).
* `empty_3T1`, ..., `empty_3T7`, each from one inequality, and `scsTerminals_of_quads`: the
  terminal systems from those that are not triangles.
-/
import KeplerSample.Lflacku

namespace Kepler.Sample
open Set Function Real

local macro "tr" : tactic =>
  `(tactic| (simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]; ring))

/-! ### The dihedral angle of a flat simplex -/

/-- The computation with the Gram matrix, with determinant zero. -/
theorem dih_scalar_flat {A B C p q s : ℝ} (hA : 0 < A) (hU : 0 < A * B - p ^ 2)
    (hW : 0 < A * C - q ^ 2)
    (hG : (0 : ℝ) = A * B * C + 2 * p * q * s - A * s ^ 2 - B * q ^ 2 - C * p ^ 2) :
    arccos (A * (A * s - p * q) / (√(A * (A * B - p ^ 2)) * √(A * (A * C - q ^ 2)))) =
      Flyspeck.dih_x A B C (B + C - 2 * s) (A + C - 2 * q) (A + B - 2 * p) := by
  have d4 : FS.delta_x4 A B C (B + C - 2 * s) (A + C - 2 * q) (A + B - 2 * p) =
      4 * (A * s - p * q) := by
    unfold FS.delta_x4; ring
  have dd : FS.delta_x A B C (B + C - 2 * s) (A + C - 2 * q) (A + B - 2 * p) = 0 := by
    unfold FS.delta_x; linear_combination (-4 : ℝ) * hG
  obtain ⟨n, hn⟩ : ∃ n, n = A * s - p * q := ⟨_, rfl⟩
  rw [← hn] at d4 ⊢
  have hUW : (A * B - p ^ 2) * (A * C - q ^ 2) = n ^ 2 := by
    rw [hn]; linear_combination (-A) * hG
  have hn0 : n ≠ 0 := by
    rintro rfl
    have := mul_pos hU hW
    rw [hUW] at this
    norm_num at this
  have e0 : √(A * (A * B - p ^ 2)) * √(A * (A * C - q ^ 2)) = A * |n| := by
    rw [← Real.sqrt_mul (mul_pos hA hU).le,
      show A * (A * B - p ^ 2) * (A * (A * C - q ^ 2)) =
        A ^ 2 * ((A * B - p ^ 2) * (A * C - q ^ 2)) by ring, hUW,
      show A ^ 2 * n ^ 2 = (A * n) ^ 2 by ring, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos hA]
  have hz : Flyspeck.hsqrt (4 * A * 0) = 0 := by simp [Flyspeck.hsqrt]
  rw [e0, mul_div_mul_left _ _ hA.ne']
  unfold Flyspeck.dih_x
  rw [Flyspeck.Derive.delta_x_eq, Flyspeck.Derive.delta_x4_eq, dd, d4, hz]
  unfold Flyspeck.atn2
  simp only
  rw [if_neg (not_lt.2 (abs_nonneg _))]
  rcases lt_or_gt_of_ne hn0 with h | h
  · rw [abs_of_neg h, div_neg, div_self hn0, arccos_neg_one, if_pos (by linarith), zero_div,
      arctan_zero]
    ring
  · rw [abs_of_pos h, div_self hn0, arccos_one, if_neg (by linarith), if_pos (by linarith),
      zero_div, arctan_zero]
    ring

/-- `DIHV_EQ_DIH_Y`: `dihV` at the origin as Flyspeck's `dih_y` of the six lengths. -/
theorem dihV_eq_dih_y_nc {a b c : Space} (hb : ¬ Collinear ℝ {0, a, b})
    (hc : ¬ Collinear ℝ {0, a, c}) :
    dihV 0 a b c = Flyspeck.dih_y ‖a‖ ‖b‖ ‖c‖ (dist b c) (dist a c) (dist a b) := by
  by_cases hT : triple a b c = 0
  swap
  · exact dihV_eq_dih_y hT
  have e4 : dist b c ^ 2 = inner ℝ b b + inner ℝ c c - 2 * inner ℝ b c := by
    rw [dist_eq_norm, norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have e5 : dist a c ^ 2 = inner ℝ a a + inner ℝ c c - 2 * inner ℝ a c := by
    rw [dist_eq_norm, norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have e6 : dist a b ^ 2 = inner ℝ a a + inner ℝ b b - 2 * inner ℝ a b := by
    rw [dist_eq_norm, norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  unfold Flyspeck.dih_y
  simp only [← pow_two]
  rw [e4, e5, e6, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  have ha : a ≠ 0 := (ne_of_not_collinear hb)
  have hA : 0 < inner ℝ a a := by
    rw [real_inner_self_eq_norm_sq]; exact pow_pos (norm_pos_iff.2 ha) 2
  have hG' : triple a b c ^ 2 = inner ℝ a a * inner ℝ b b * inner ℝ c c +
      2 * inner ℝ a b * inner ℝ a c * inner ℝ b c - inner ℝ a a * inner ℝ b c ^ 2 -
      inner ℝ b b * inner ℝ a c ^ 2 - inner ℝ c c * inner ℝ a b ^ 2 := by tr
  have hG : (0 : ℝ) = inner ℝ a a * inner ℝ b b * inner ℝ c c +
      2 * inner ℝ a b * inner ℝ a c * inner ℝ b c - inner ℝ a a * inner ℝ b c ^ 2 -
      inner ℝ b b * inner ℝ a c ^ 2 - inner ℝ c c * inner ℝ a b ^ 2 := by
    rw [← hG', hT]; norm_num
  have hPP : inner ℝ (projA a b) (projA a c) =
      inner ℝ a a * (inner ℝ a a * inner ℝ b c - inner ℝ a b * inner ℝ a c) := by
    unfold projA; tr
  have hPb : inner ℝ (projA a b) (projA a b) =
      inner ℝ a a * (inner ℝ a a * inner ℝ b b - inner ℝ a b ^ 2) := by
    unfold projA; tr
  have hPc : inner ℝ (projA a c) (projA a c) =
      inner ℝ a a * (inner ℝ a a * inner ℝ c c - inner ℝ a c ^ 2) := by
    unfold projA; tr
  have hU : 0 < inner ℝ a a * inner ℝ b b - inner ℝ a b ^ 2 := by
    have := real_inner_self_pos.2 (projA_ne hb)
    rw [hPb] at this
    exact (mul_pos_iff_of_pos_left hA).1 this
  have hW : 0 < inner ℝ a a * inner ℝ c c - inner ℝ a c ^ 2 := by
    have := real_inner_self_pos.2 (projA_ne hc)
    rw [hPc] at this
    exact (mul_pos_iff_of_pos_left hA).1 this
  rw [dihV_proj, hPP, norm_eq_sqrt_real_inner (projA a b), norm_eq_sqrt_real_inner (projA a c),
    hPb, hPc, dih_scalar_flat hA hU hW hG]

/-- `NONPARALLEL_BALL_ANNULUS40`. -/
theorem annulus_nc {v w : Space} (hv : 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 63 / 25) (hw : 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 63 / 25)
    (h2 : 2 ≤ dist v w) (h4 : dist v w < 4) : ¬ Collinear ℝ {0, v, w} := by
  intro hcol
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hv
    linarith [hv.1]
  obtain ⟨c, hc⟩ := collinear_zero hcol hv0
  have e2 : ‖w‖ = |c| * ‖v‖ := by rw [hc, norm_smul, Real.norm_eq_abs]
  have e1 : dist v w = |1 - c| * ‖v‖ := by
    rw [dist_eq_norm, hc, show v - c • v = (1 - c) • v by rw [sub_smul, one_smul], norm_smul,
      Real.norm_eq_abs]
  rcases le_or_gt 0 c with h | h
  · rw [abs_of_nonneg h] at e2
    rcases le_total c 1 with h1 | h1
    · rw [abs_of_nonneg (by linarith)] at e1
      linarith [hv.1, hv.2, hw.1, hw.2]
    · rw [abs_of_nonpos (by linarith)] at e1
      linarith [hv.1, hv.2, hw.1, hw.2]
  · rw [abs_of_neg h] at e2
    rw [abs_of_nonneg (by linarith)] at e1
    linarith [hv.1, hv.2, hw.1, hw.2]

/-- `tau3_taum_40`. -/
theorem tau3_eq_taum_nc {a b c : Space} (hab : ¬ Collinear ℝ {0, a, b})
    (hac : ¬ Collinear ℝ {0, a, c}) (hbc : ¬ Collinear ℝ {0, b, c}) :
    tau3 a b c = Flyspeck.taum ‖a‖ ‖b‖ ‖c‖ (dist b c) (dist a c) (dist a b) := by
  have hba : ¬ Collinear ℝ {0, b, a} := by rw [pair_comm]; exact hab
  have hca : ¬ Collinear ℝ {0, c, a} := by rw [pair_comm]; exact hac
  have hcb : ¬ Collinear ℝ {0, c, b} := by rw [pair_comm]; exact hbc
  have hs : π + sol0 = π * (1 + Flyspeck.const1) := by
    rw [Flyspeck.Derive.const1_eq]
    unfold FS.const1 FS.sol0 sol0
    field_simp
  unfold tau3 Flyspeck.taum Flyspeck.sol_y Flyspeck.lnazim Flyspeck.rho
  rw [dihV_eq_dih_y_nc hab hac, dihV_eq_dih_y_nc hbc hba, dihV_eq_dih_y_nc hca hcb,
    dist_comm c a, dist_comm b a, dist_comm c b]
  linear_combination (-1 : ℝ) * hs

/-! ### Systems of triangles -/

/-- `taustar_taum`: an unadorned system of triangles has no minimizer if `taum` is at least its
constant. -/
theorem tri_arrow {d : ℝ} {a b : ℕ → ℕ → ℝ} {a01 a12 a02 b01 b12 b02 : ℝ}
    (ea : a 0 1 = a01 ∧ a 1 2 = a12 ∧ a 0 2 = a02)
    (eb : b 0 1 = b01 ∧ b 1 2 = b12 ∧ b 0 2 = b02)
    (h2 : 2 ≤ a01 ∧ 2 ≤ a12 ∧ 2 ≤ a02) (h4 : b01 < 4 ∧ b12 < 4 ∧ b02 < 4)
    (H : ∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 ≤ y1 ∧ y1 ≤ 63 / 25) → (2 ≤ y2 ∧ y2 ≤ 63 / 25) →
      (2 ≤ y3 ∧ y3 ≤ 63 / 25) → (a01 ≤ y6 ∧ y6 ≤ b01) → (a12 ≤ y4 ∧ y4 ≤ b12) →
      (a02 ≤ y5 ∧ y5 ≤ b02) → 0 ≤ Flyspeck.delta_y y1 y2 y3 y4 y5 y6 →
      d ≤ Flyspeck.taum y1 y2 y3 y4 y5 y6) :
    scsArrow {mkUnadorned 3 d a b} ∅ := by
  refine ⟨fun s hs => absurd hs (by simp), Or.inl ?_⟩
  intro s hs
  rw [mem_singleton_iff] at hs
  subst hs
  apply subset_empty_iff.1
  rintro vv ⟨⟨⟨hB, -, hneg⟩, -⟩, -⟩
  exfalso
  obtain ⟨hV, -, hbnd, -⟩ := hB
  have hbnd' : ∀ i j, a i j ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ b i j := hbnd
  have ht : (mkUnadorned 3 d a b).taustar vv = tau3 (vv 0) (vv 1) (vv 2) - d := by
    unfold Scs.taustar
    rw [dsv_unadorned]
    exact if_pos le_rfl
  rw [ht] at hneg
  have nb : ∀ i, 2 ≤ ‖vv i‖ ∧ ‖vv i‖ ≤ 63 / 25 := fun i => by
    have := annulus_norm (hV ⟨i, rfl⟩)
    exact ⟨this.1, by linarith [this.2]⟩
  have h01 := hbnd' 0 1
  have h12 := hbnd' 1 2
  have h02 := hbnd' 0 2
  rw [ea.1, eb.1] at h01
  rw [ea.2.1, eb.2.1] at h12
  rw [ea.2.2, eb.2.2] at h02
  have nc01 : ¬ Collinear ℝ {0, vv 0, vv 1} :=
    annulus_nc (nb 0) (nb 1) (by linarith [h2.1, h01.1]) (by linarith [h4.1, h01.2])
  have nc12 : ¬ Collinear ℝ {0, vv 1, vv 2} :=
    annulus_nc (nb 1) (nb 2) (by linarith [h2.2.1, h12.1]) (by linarith [h4.2.1, h12.2])
  have nc02 : ¬ Collinear ℝ {0, vv 0, vv 2} :=
    annulus_nc (nb 0) (nb 2) (by linarith [h2.2.2, h02.1]) (by linarith [h4.2.2, h02.2])
  rw [tau3_eq_taum_nc nc01 nc02 nc12] at hneg
  have hd : 0 ≤ Flyspeck.delta_y ‖vv 0‖ ‖vv 1‖ ‖vv 2‖ (dist (vv 1) (vv 2)) (dist (vv 0) (vv 2))
      (dist (vv 0) (vv 1)) := by
    unfold Flyspeck.delta_y
    rw [Flyspeck.Derive.delta_x_eq]
    have e := delta_x_triple (vv 0) (vv 1) (vv 2)
    simp only [pow_two] at e
    rw [e]
    nlinarith [mul_self_nonneg (triple (vv 0) (vv 1) (vv 2))]
  have := H _ _ _ _ _ _ (nb 0) (nb 1) (nb 2) h01 h12 h02 hd
  linarith

/-- `taum_sym2`, the first and third nodes exchanged. -/
theorem taum_13 (y1 y2 y3 y4 y5 y6 : ℝ) :
    Flyspeck.taum y3 y2 y1 y6 y5 y4 = Flyspeck.taum y1 y2 y3 y4 y5 y6 := by
  rw [taum_sym y3 y1 y2 y6 y4 y5, taum_rot2 y1 y2 y3 y4 y5 y6]

theorem cstab_eq : cstab = 301 / 100 := by
  unfold cstab
  norm_num

theorem two_h0_eq' : (2 : ℝ) * h0 = 63 / 25 := by
  unfold h0
  norm_num

theorem sqrt8_lo : (63 / 25 : ℝ) ≤ Flyspeck.sqrt8 := by
  unfold Flyspeck.sqrt8 Flyspeck.hsqrt
  rw [if_pos (by norm_num)]
  exact (Real.le_sqrt' (by norm_num)).2 (by norm_num)

/-! ### The seven terminal triangles -/

section terminals
variable (tm : Flyspeck.P_main_nonlinear_terminal_v11)
include tm

/-- `empty_3T1`, from the inequality `3603097872`. -/
theorem empty_3T1 : scsArrow {scs_3T1} ∅ := by
  have c1 := cstab_eq
  have c2 := two_h0_eq'
  have s1 := sqrt8_lo
  have s2 := sqrt8_bounds.2
  unfold scs_3T1
  refine tri_arrow (a01 := Flyspeck.sqrt8) (a12 := 2) (a02 := 2) (b01 := cstab) (b12 := 2 * h0)
    (b02 := 2 * h0) (by simp [funlist, psort, assocD]) (by simp [funlist, psort, assocD])
    ⟨by linarith, le_rfl, le_rfl⟩ ⟨by linarith, by linarith, by linarith⟩ ?_
  rintro y1 y2 y3 y4 y5 y6 ⟨l1, u1⟩ ⟨l2, u2⟩ ⟨l3, u3⟩ ⟨l6, u6⟩ ⟨l4, u4⟩ ⟨l5, u5⟩ hd
  have key := tm.i3603097872 y3 y2 y1 y6 y5 y4
  simp only [Flyspeck.r_3603097872, Flyspeck.ineq] at key
  rw [taum_13 y1 y2 y3 y4 y5 y6] at key
  have ed : Flyspeck.delta_y y3 y2 y1 y6 y5 y4 = Flyspeck.delta_y y1 y2 y3 y4 y5 y6 := by
    unfold Flyspeck.delta_y Flyspeck.delta_x; ring
  rw [ed] at key
  rcases key ⟨l3, u3⟩ ⟨l2, u2⟩ ⟨l1, u1⟩ ⟨l6, by linarith⟩ ⟨l5, by linarith⟩
    ⟨l4, by linarith⟩ with h | h
  · linarith
  · linarith

/-- `empty_3T2`, from the inequality `OMKYNLT 3336871894`. -/
theorem empty_3T2 : scsArrow {scs_3T2} ∅ := by
  unfold scs_3T2
  refine tri_arrow (a01 := 2) (a12 := 2) (a02 := 2) (b01 := 2) (b12 := 2) (b02 := 2)
    (by simp [funlist, psort, assocD]) (by simp [funlist, psort, assocD])
    ⟨le_rfl, le_rfl, le_rfl⟩ ⟨by norm_num, by norm_num, by norm_num⟩ ?_
  rintro y1 y2 y3 y4 y5 y6 b1 b2 b3 b6 b4 b5 -
  have key := tm.OMKYNLT_3336871894 y1 y2 y3 y4 y5 y6
  simp only [Flyspeck.r_OMKYNLT_3336871894, Flyspeck.ineq] at key
  exact key b1 b2 b3 b4 b5 b6

/-- `empty_3T3`, from the inequality `4010906068`. -/
theorem empty_3T3 : scsArrow {scs_3T3} ∅ := by
  have c1 := cstab_eq
  have c2 := two_h0_eq'
  unfold scs_3T3
  refine tri_arrow (a01 := 2 * h0) (a12 := 2 * h0) (a02 := 2 * h0) (b01 := cstab) (b12 := cstab)
    (b02 := cstab) (by simp [funlist, psort, assocD]) (by simp [funlist, psort, assocD])
    ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩ ?_
  rintro y1 y2 y3 y4 y5 y6 b1 b2 b3 ⟨l6, u6⟩ ⟨l4, u4⟩ ⟨l5, u5⟩ -
  have key := tm.i4010906068 y1 y2 y3 y4 y5 y6
  simp only [Flyspeck.r_4010906068, Flyspeck.ineq] at key
  have := key b1 b2 b3 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩
  linarith

/-- `empty_3T4`, from the inequality `6833979866`. -/
theorem empty_3T4 : scsArrow {scs_3T4} ∅ := by
  have c1 := cstab_eq
  have c2 := two_h0_eq'
  unfold scs_3T4
  refine tri_arrow (a01 := 2) (a12 := 2 * h0) (a02 := 2 * h0) (b01 := 2 * h0) (b12 := cstab)
    (b02 := cstab) (by simp [funlist, psort, assocD]) (by simp [funlist, psort, assocD])
    ⟨le_rfl, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩ ?_
  rintro y1 y2 y3 y4 y5 y6 b1 b2 b3 ⟨l6, u6⟩ ⟨l4, u4⟩ ⟨l5, u5⟩ -
  have key := tm.i6833979866 y3 y1 y2 y6 y4 y5
  simp only [Flyspeck.r_6833979866, Flyspeck.ineq] at key
  rw [taum_rot2 y1 y2 y3 y4 y5 y6] at key
  have := key b3 b1 b2 ⟨l6, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  linarith

/-- `empty_3T5`, from the inequality `5541487347`. -/
theorem empty_3T5 : scsArrow {scs_3T5} ∅ := by
  have c2 := two_h0_eq'
  have s1 := sqrt8_lo
  have s2 := sqrt8_bounds.2
  unfold scs_3T5
  refine tri_arrow (a01 := 2 * h0) (a12 := 2) (a02 := 2) (b01 := Flyspeck.sqrt8) (b12 := 2 * h0)
    (b02 := 2 * h0) (by simp [funlist, psort, assocD]) (by simp [funlist, psort, assocD])
    ⟨by linarith, le_rfl, le_rfl⟩ ⟨by linarith, by linarith, by linarith⟩ ?_
  rintro y1 y2 y3 y4 y5 y6 b1 b2 b3 ⟨l6, u6⟩ ⟨l4, u4⟩ ⟨l5, u5⟩ -
  have key := tm.i5541487347 y1 y2 y3 y4 y5 y6
  simp only [Flyspeck.r_5541487347, Flyspeck.ineq] at key
  have := key b1 b2 b3 ⟨l4, by linarith⟩ ⟨l5, by linarith⟩ ⟨by linarith, u6⟩
  linarith

/-- `empty_3T6`, from the inequality `5026777310a`. -/
theorem empty_3T6 : scsArrow {scs_3T6} ∅ := by
  have c1 := cstab_eq
  have c2 := two_h0_eq'
  have s1 := sqrt8_lo
  have s2 := sqrt8_bounds.2
  unfold scs_3T6
  refine tri_arrow (a01 := Flyspeck.sqrt8) (a12 := Flyspeck.sqrt8) (a02 := 2) (b01 := cstab)
    (b12 := cstab) (b02 := 2 * h0) (by simp [funlist, psort, assocD])
    (by simp [funlist, psort, assocD])
    ⟨by linarith, by linarith, le_rfl⟩ ⟨by linarith, by linarith, by linarith⟩ ?_
  rintro y1 y2 y3 y4 y5 y6 b1 b2 b3 ⟨l6, u6⟩ ⟨l4, u4⟩ ⟨l5, u5⟩ hd
  have key := tm.i5026777310a y3 y1 y2 y6 y4 y5
  simp only [Flyspeck.r_5026777310a, Flyspeck.ineq] at key
  rw [taum_rot2 y1 y2 y3 y4 y5 y6] at key
  have ed : Flyspeck.delta_y y3 y1 y2 y6 y4 y5 = Flyspeck.delta_y y1 y2 y3 y4 y5 y6 := by
    unfold Flyspeck.delta_y Flyspeck.delta_x; ring
  rw [ed] at key
  have et : Flyspeck.tame_table_d 4 1 - 2 * (11 / 100) = (0.4348 : ℝ) := by
    unfold Flyspeck.tame_table_d
    norm_num
  rcases key b3 b1 b2 ⟨l6, by linarith⟩ ⟨l4, by linarith⟩ ⟨l5, by linarith⟩ with h | h
  · rw [et] at h
    linarith
  · linarith

/-- `empty_3T7`, from the inequality `2468307358`. -/
theorem empty_3T7 : scsArrow {scs_3T7} ∅ := by
  have c1 := cstab_eq
  unfold scs_3T7
  refine tri_arrow (a01 := cstab) (a12 := 2) (a02 := cstab) (b01 := 3.62) (b12 := 2)
    (b02 := cstab) (by simp [funlist, psort, assocD]) (by simp [funlist, psort, assocD])
    ⟨by linarith, le_rfl, by linarith⟩ ⟨by norm_num, by norm_num, by linarith⟩ ?_
  rintro y1 y2 y3 y4 y5 y6 b1 b2 b3 ⟨l6, u6⟩ ⟨l4, u4⟩ ⟨l5, u5⟩ -
  have key := tm.i2468307358 y3 y2 y1 y6 y5 y4
  simp only [Flyspeck.r_2468307358, Flyspeck.ineq] at key
  rw [taum_13 y1 y2 y3 y4 y5 y6] at key
  have := key b3 b2 b1 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨l4, u4⟩
  linarith

/-- The terminal systems, from those that are not triangles. -/
theorem scsTerminals_of_quads (t6T1 : scsArrow {scs_6T1} ∅) (t5T1 : scsArrow {scs_5T1} ∅)
    (t4T1 : scsArrow {scs_4T1} ∅) (t4T2 : scsArrow {scs_4T2} ∅) (t4T3 : scsArrow {scs_4T3} ∅)
    (t4T4 : scsArrow {scs_4T4} ∅) (t4T5 : scsArrow {scs_4T5} ∅) : ScsTerminals :=
  ⟨t6T1, t5T1, t4T1, t4T2, t4T3, t4T4, t4T5, empty_3T1 tm, empty_3T2 tm, empty_3T3 tm,
    empty_3T4 tm, empty_3T5 tm, empty_3T6 tm, empty_3T7 tm⟩

end terminals

end Kepler.Sample
