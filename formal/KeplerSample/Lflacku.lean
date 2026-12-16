/-
Sample port: `LFLACKU` (`local/JOTSWIX.hl`), the initial triangle has no minimizer, from the
nonlinear inequalities `main_nonlinear_terminal_v11`.

* `taum_extremal`: for lengths in `[2, 2.52]`, `taum` as a function of the fourth length is
  least at `2` or at `2.52` (`TAUM_EXTREMAL`).  Flyspeck uses a second derivative test
  (`SECOND_DERIVATIVE_TEST_TAUM` of `local/OCBICBY.hl`); here only the first derivative is used.
  With `x = xrr y2 y3 y4`, the derivative is a positive multiple of `num1 e1 e2 e3 x x5 x6`
  (`gsum_deriv`), which is quadratic in `x` with leading coefficient `-4 e1 < 0`; by the
  inequality `1834976363` it has negative derivative `4 dnum1` at each zero.  So it is negative
  after a zero, and a minimum in the interior would be more than the value at `2.52`
  (`min_at_endpoints`).
* `taum_std_pos`: `0 ≤ taum` for lengths in `[2, 2.52]` (`TAUM_STD_POS`), from the inequalities
  `5541487347` and `OMKYNLT 3336871894` at the ends.
* `tau3_nonneg`, and `LFLACKU : LFLACKU_concl`.  The triangle is not flat by the inequality
  `4717061266`.
* `lpMainEstimate_of_terminal`: the main estimate from the reductions and terminal systems.
-/
import KeplerSample.PolyConvex
import KeplerSample.PIneq
import KeplerSample.QuadA

namespace Kepler.Sample
open Set Function Real

/-! ### Calculus -/

theorem hasDerivAt_quad {f : ℝ → ℝ} (a b c q : ℝ) (h : ∀ x, f x = a * x ^ 2 + b * x + c) :
    HasDerivAt f (2 * a * q + b) q := by
  have e : f = fun x => a * x ^ 2 + b * x + c := funext h
  rw [e]
  have := (((hasDerivAt_pow 2 q).const_mul a).add ((hasDerivAt_id' q).const_mul b)).add_const c
  convert this using 1
  norm_num
  ring

/-- A function on an interval whose derivative is negative after each of its zeros is least at
an end. -/
theorem min_at_endpoints {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ y ∈ Icc a b, HasDerivAt g (g' y) y)
    (hneg : ∀ c ∈ Ioo a b, g' c = 0 → ∀ ξ ∈ Ioo c b, g' ξ < 0) :
    ∀ y ∈ Icc a b, g a ≤ g y ∨ g b ≤ g y := by
  intro y hy
  have hcont : ContinuousOn g (Icc a b) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨y, hy⟩ hcont
  have hcy : g c ≤ g y := isMinOn_iff.1 hmin y hy
  have hcb' : g c ≤ g b := isMinOn_iff.1 hmin b ⟨hab, le_rfl⟩
  rcases eq_or_lt_of_le hc.1 with hac | hac
  · rw [← hac] at hcy
    exact Or.inl hcy
  rcases eq_or_lt_of_le hc.2 with hcb | hcb
  · rw [hcb] at hcy
    exact Or.inr hcy
  exfalso
  have hloc : IsLocalMin g c := hmin.isLocalMin (Icc_mem_nhds hac hcb)
  have hz : g' c = 0 := hloc.hasDerivAt_eq_zero (hd c hc)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' hcb
    (hcont.mono (Icc_subset_Icc hc.1 le_rfl)) (fun x hx => hd x ⟨hc.1.trans hx.1.le, hx.2.le⟩)
  have h1 := hneg c ⟨hac, hcb⟩ hz ξ hξ
  rw [hslope] at h1
  have h2 : 0 ≤ (g b - g c) / (b - c) := div_nonneg (by linarith) (by linarith)
  linarith

/-- The derivative of the form of the dihedral angle. -/
theorem hasDerivAt_dih {u D : ℝ → ℝ} {u' D' q : ℝ} (hu : HasDerivAt u u' q)
    (hD : HasDerivAt D D' q) (hpos : 0 < D q) :
    HasDerivAt (fun x => π / 2 + arctan (-u x / √(4 * 4 * D x)))
      (-(4 * u' * D q - 2 * u q * D') / (√(D q) * (16 * D q + u q ^ 2))) q := by
  obtain ⟨r, hr, hr2⟩ : ∃ r : ℝ, 0 < r ∧ D q = r ^ 2 :=
    ⟨√(D q), Real.sqrt_pos.2 hpos, (Real.sq_sqrt hpos.le).symm⟩
  have hs : √(4 * 4 * D q) = 4 * r := by
    rw [hr2, show (4 * 4 * r ^ 2 : ℝ) = (4 * r) ^ 2 by ring,
      Real.sqrt_sq (mul_pos (by norm_num) hr).le]
  have hs' : √(D q) = r := by rw [hr2, Real.sqrt_sq hr.le]
  have h1 : HasDerivAt (fun x => √(4 * 4 * D x)) (4 * 4 * D' / (2 * √(4 * 4 * D q))) q :=
    (hD.const_mul (4 * 4 : ℝ)).sqrt (mul_pos (by norm_num) hpos).ne'
  have hne : √(4 * 4 * D q) ≠ 0 := by rw [hs]; exact (mul_pos (by norm_num) hr).ne'
  have h2 := ((hu.neg.div h1 hne).arctan).const_add (π / 2)
  simp only [Pi.div_apply, Pi.neg_apply] at h2
  convert h2 using 1
  rw [hs, hs', hr2]
  have hr0 : r ≠ 0 := hr.ne'
  have hp : 16 * r ^ 2 + u q ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- The sum of the three dihedral angles of a simplex with three edges of length 2 at a node,
with weights, as a function of the square `x` of the edge opposite to the first. -/
noncomputable def gsum (e1 e2 e3 x5 x6 x : ℝ) : ℝ :=
  e1 * FS.dih_x 4 4 4 x x5 x6 + e2 * FS.dih_x 4 4 4 x5 x6 x + e3 * FS.dih_x 4 4 4 x6 x x5

/-- `derived_form_sum_dih444`. -/
theorem gsum_deriv (e1 e2 e3 : ℝ) {q x5 x6 : ℝ} (hq : 0 < q) (hq' : q < 16) (h5 : 0 < x5)
    (h5' : x5 < 16) (h6 : 0 < x6) (h6' : x6 < 16) (hpos : 0 < FS.delta_x 4 4 4 q x5 x6) :
    HasDerivAt (gsum e1 e2 e3 x5 x6)
      (Flyspeck.num1 e1 e2 e3 q x5 x6 / (2 * q * (16 - q) * √(FS.delta_x 4 4 4 q x5 x6))) q := by
  have dD : HasDerivAt (fun x => FS.delta_x 4 4 4 x x5 x6)
      (2 * (-4) * q + (8 * x5 + 8 * x6 - x5 * x6)) q :=
    hasDerivAt_quad (-4) (8 * x5 + 8 * x6 - x5 * x6) (-4 * x5 ^ 2 - 4 * x6 ^ 2 + 8 * x5 * x6) q
      (fun x => by unfold FS.delta_x; ring)
  have dD2 : HasDerivAt (fun x => FS.delta_x 4 4 4 x5 x6 x)
      (2 * (-4) * q + (8 * x5 + 8 * x6 - x5 * x6)) q :=
    hasDerivAt_quad (-4) (8 * x5 + 8 * x6 - x5 * x6) (-4 * x5 ^ 2 - 4 * x6 ^ 2 + 8 * x5 * x6) q
      (fun x => by unfold FS.delta_x; ring)
  have dD3 : HasDerivAt (fun x => FS.delta_x 4 4 4 x6 x x5)
      (2 * (-4) * q + (8 * x5 + 8 * x6 - x5 * x6)) q :=
    hasDerivAt_quad (-4) (8 * x5 + 8 * x6 - x5 * x6) (-4 * x5 ^ 2 - 4 * x6 ^ 2 + 8 * x5 * x6) q
      (fun x => by unfold FS.delta_x; ring)
  have du1 : HasDerivAt (fun x => FS.delta_x4 4 4 4 x x5 x6) (2 * 0 * q + (-8)) q :=
    hasDerivAt_quad 0 (-8) (8 * x5 + 8 * x6 - x5 * x6) q (fun x => by unfold FS.delta_x4; ring)
  have du2 : HasDerivAt (fun x => FS.delta_x4 4 4 4 x5 x6 x) (2 * 0 * q + (8 - x6)) q :=
    hasDerivAt_quad 0 (8 - x6) (-8 * x5 + 8 * x6) q (fun x => by unfold FS.delta_x4; ring)
  have du3 : HasDerivAt (fun x => FS.delta_x4 4 4 4 x6 x x5) (2 * 0 * q + (8 - x5)) q :=
    hasDerivAt_quad 0 (8 - x5) (8 * x5 - 8 * x6) q (fun x => by unfold FS.delta_x4; ring)
  have e2D : FS.delta_x 4 4 4 x5 x6 q = FS.delta_x 4 4 4 q x5 x6 := by unfold FS.delta_x; ring
  have e3D : FS.delta_x 4 4 4 x6 q x5 = FS.delta_x 4 4 4 q x5 x6 := by unfold FS.delta_x; ring
  have t1 := (hasDerivAt_dih du1 dD hpos).const_mul e1
  have t2 := (hasDerivAt_dih du2 dD2 (by rw [e2D]; exact hpos)).const_mul e2
  have t3 := (hasDerivAt_dih du3 dD3 (by rw [e3D]; exact hpos)).const_mul e3
  have t : HasDerivAt (gsum e1 e2 e3 x5 x6) _ q := (t1.add t2).add t3
  refine t.congr_deriv ?_
  have p1 : 16 * FS.delta_x 4 4 4 q x5 x6 + FS.delta_x4 4 4 4 q x5 x6 ^ 2 =
      x5 * (16 - x5) * (x6 * (16 - x6)) := by unfold FS.delta_x FS.delta_x4; ring
  have p2 : 16 * FS.delta_x 4 4 4 q x5 x6 + FS.delta_x4 4 4 4 x5 x6 q ^ 2 =
      x6 * (16 - x6) * (q * (16 - q)) := by unfold FS.delta_x FS.delta_x4; ring
  have p3 : 16 * FS.delta_x 4 4 4 q x5 x6 + FS.delta_x4 4 4 4 x6 q x5 ^ 2 =
      x5 * (16 - x5) * (q * (16 - q)) := by unfold FS.delta_x FS.delta_x4; ring
  rw [e2D, e3D, p1, p2, p3]
  have hr : 0 < √(FS.delta_x 4 4 4 q x5 x6) := Real.sqrt_pos.2 hpos
  generalize √(FS.delta_x 4 4 4 q x5 x6) = r at hr ⊢
  have n1 : r ≠ 0 := hr.ne'
  have n2 : q ≠ 0 := hq.ne'
  have n3 : 16 - q ≠ 0 := by linarith
  have n4 : x5 ≠ 0 := h5.ne'
  have n5 : 16 - x5 ≠ 0 := by linarith
  have n6 : x6 ≠ 0 := h6.ne'
  have n7 : 16 - x6 ≠ 0 := by linarith
  unfold FS.delta_x FS.delta_x4 Flyspeck.num1
  field_simp
  ring

theorem num1_expand (e1 e2 e3 c x x5 x6 : ℝ) :
    Flyspeck.num1 e1 e2 e3 x x5 x6 = Flyspeck.num1 e1 e2 e3 c x5 x6 +
      (x - c) * (4 * Flyspeck.dnum1 e1 e2 e3 c x5 x6 - 4 * e1 * (x - c)) := by
  unfold Flyspeck.num1 Flyspeck.dnum1
  ring

/-! ### The variables `xrr` -/

/-- `xrr y1 y2 y6`. -/
noncomputable def xrr (y1 y2 y6 : ℝ) : ℝ :=
  8 * (1 - (y1 * y1 + y2 * y2 - y6 * y6) / (2 * y1 * y2))

theorem xrr_sym (y1 y2 y6 : ℝ) : xrr y1 y2 y6 = xrr y2 y1 y6 := by
  unfold xrr
  ring

/-- `xrr_simple_lower_bound`, `xrr_simple_upper_bound`. -/
theorem xrr_bounds {a b c : ℝ} (ba : 2 ≤ a ∧ a ≤ 63 / 25) (bb : 2 ≤ b ∧ b ≤ 63 / 25)
    (bc : 2 ≤ c ∧ c ≤ 63 / 25) :
    (2 / Flyspeck.h0) ^ 2 ≤ xrr a b c ∧ xrr a b c ≤ 1553 / 100 := by
  have pa : 0 < a := by linarith [ba.1]
  have pb : 0 < b := by linarith [bb.1]
  have e : xrr a b c = 4 * (c * c - (a - b) ^ 2) / (a * b) := by
    unfold xrr
    field_simp
    ring
  have hl : (2 / Flyspeck.h0 : ℝ) ^ 2 = 10000 / 3969 := by unfold Flyspeck.h0; norm_num
  rw [e, hl]
  constructor
  · rw [le_div_iff₀ (mul_pos pa pb)]
    nlinarith [mul_nonneg (sub_nonneg.2 ba.2) (sub_nonneg.2 bb.2),
      mul_nonneg (sub_nonneg.2 ba.1) (sub_nonneg.2 ba.2),
      mul_nonneg (sub_nonneg.2 bb.1) (sub_nonneg.2 bb.2),
      mul_nonneg (sub_nonneg.2 bc.1) (show (0 : ℝ) ≤ c + 2 by linarith [bc.1])]
  · rw [div_le_iff₀ (mul_pos pa pb)]
    nlinarith [mul_nonneg (sub_nonneg.2 ba.1) (sub_nonneg.2 bb.1), sq_nonneg (a - b),
      mul_nonneg (sub_nonneg.2 bc.2) (show (0 : ℝ) ≤ c + 63 / 25 by linarith [bc.1])]

theorem delta_xrr {y1 y2 y3 : ℝ} (y4 y5 y6 : ℝ) (h1 : 0 < y1) (h2 : 0 < y2) (h3 : 0 < y3) :
    FS.delta_x 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) =
      64 * FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) /
        (y1 * y2 * y3) ^ 2 := by
  have n1 := h1.ne'
  have n2 := h2.ne'
  have n3 := h3.ne'
  unfold FS.delta_x xrr
  field_simp
  ring

theorem delta4_xrr {y1 y2 y3 : ℝ} (y4 y5 y6 : ℝ) (h1 : 0 < y1) (h2 : 0 < y2) (h3 : 0 < y3) :
    FS.delta_x4 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) =
      16 * FS.delta_x4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) /
        (y1 * y1 * y2 * y3) := by
  have n1 := h1.ne'
  have n2 := h2.ne'
  have n3 := h3.ne'
  unfold FS.delta_x4 xrr
  field_simp
  ring

/-- The dihedral angle of a simplex is that of the simplex with the three edges at the node
scaled to length 2. -/
theorem dih_xrr {y1 y2 y3 y4 y5 y6 : ℝ} (h1 : 0 < y1) (h2 : 0 < y2) (h3 : 0 < y3)
    (hd : 0 < FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) :
    FS.dih_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) =
      FS.dih_x 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) := by
  unfold FS.dih_x
  rw [delta_xrr y4 y5 y6 h1 h2 h3, delta4_xrr y4 y5 y6 h1 h2 h3]
  obtain ⟨r, hr, hr2⟩ : ∃ r : ℝ, 0 < r ∧
      FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) = r ^ 2 :=
    ⟨√_, Real.sqrt_pos.2 hd, (Real.sq_sqrt hd.le).symm⟩
  have n1 := h1.ne'
  have n2 := h2.ne'
  have n3 := h3.ne'
  have nr := hr.ne'
  rw [hr2, show 4 * (y1 * y1) * r ^ 2 = (2 * y1 * r) ^ 2 by ring,
    Real.sqrt_sq (mul_pos (mul_pos two_pos h1) hr).le,
    show 4 * 4 * (64 * r ^ 2 / (y1 * y2 * y3) ^ 2) = (32 * r / (y1 * y2 * y3)) ^ 2 by
      field_simp; ring,
    Real.sqrt_sq (div_pos (mul_pos (by norm_num) hr) (mul_pos (mul_pos h1 h2) h3)).le]
  congr 2
  field_simp
  ring

/-! ### `taum` -/

theorem taum_eq_rho (y1 y2 y3 y4 y5 y6 : ℝ) :
    Flyspeck.taum y1 y2 y3 y4 y5 y6 =
      Flyspeck.rho y1 * Flyspeck.dih_y y1 y2 y3 y4 y5 y6 +
        Flyspeck.rho y2 * Flyspeck.dih_y y2 y3 y1 y5 y6 y4 +
        Flyspeck.rho y3 * Flyspeck.dih_y y3 y1 y2 y6 y4 y5 - (1 + Flyspeck.const1) * π := by
  unfold Flyspeck.taum Flyspeck.sol_y Flyspeck.lnazim Flyspeck.rho
  ring

/-- `taum_sym2`, the rotation. -/
theorem taum_rot (y1 y2 y3 y4 y5 y6 : ℝ) :
    Flyspeck.taum y2 y3 y1 y5 y6 y4 = Flyspeck.taum y1 y2 y3 y4 y5 y6 := by
  unfold Flyspeck.taum Flyspeck.sol_y Flyspeck.lnazim
  ring

theorem taum_rot2 (y1 y2 y3 y4 y5 y6 : ℝ) :
    Flyspeck.taum y3 y1 y2 y6 y4 y5 = Flyspeck.taum y1 y2 y3 y4 y5 y6 := by
  rw [taum_rot y2 y3 y1 y5 y6 y4, taum_rot y1 y2 y3 y4 y5 y6]

theorem two_h0_eq : (2 : ℝ) * Flyspeck.h0 = 63 / 25 := by
  unfold Flyspeck.h0
  norm_num

/-- `rho_bounds`. -/
theorem rho_std {y : ℝ} (b : 2 ≤ y ∧ y ≤ 63 / 25) :
    1 ≤ Flyspeck.rho y ∧ Flyspeck.rho y ≤ 1 + Flyspeck.sol0 / π := by
  have hc : Flyspeck.const1 = Flyspeck.sol0 / π := by
    rw [Flyspeck.Derive.const1_eq]
    unfold FS.const1 FS.sol0 Flyspeck.sol0
    ring
  have hs : 0 < Flyspeck.sol0 := by
    have := sol0_pos
    unfold sol0 at this
    unfold Flyspeck.sol0
    linarith
  have hc0 : 0 ≤ Flyspeck.sol0 / π := (div_pos hs pi_pos).le
  have e : Flyspeck.rho y = 1 + Flyspeck.sol0 / π * (y - 2) * (25 / 13) := by
    unfold Flyspeck.rho Flyspeck.ly Flyspeck.interp
    rw [hc]
    ring
  rw [e]
  constructor
  · nlinarith [mul_nonneg hc0 (sub_nonneg.2 b.1)]
  · nlinarith [mul_nonneg hc0 (sub_nonneg.2 b.2)]

/-- `taum_compose_xrr`. -/
theorem taum_xrr (tm : Flyspeck.P_main_nonlinear_terminal_v11) {y1 y2 y3 y4 y5 y6 : ℝ}
    (b1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (b2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (b3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (b4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25) (b5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (b6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    0 < FS.delta_x 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) ∧
      Flyspeck.taum y1 y2 y3 y4 y5 y6 =
        gsum (Flyspeck.rho y1) (Flyspeck.rho y2) (Flyspeck.rho y3) (xrr y1 y3 y5) (xrr y1 y2 y6)
          (xrr y2 y3 y4) - (1 + Flyspeck.const1) * π := by
  have p1 : 0 < y1 := by linarith [b1.1]
  have p2 : 0 < y2 := by linarith [b2.1]
  have p3 : 0 < y3 := by linarith [b3.1]
  have hd : 0 < FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
    have key := tm.i4717061266 y1 y2 y3 y4 y5 y6
    simp only [Flyspeck.r_4717061266, Flyspeck.ineq] at key
    rw [two_h0_eq] at key
    have := key b1 b2 b3 b4 b5 b6
    unfold Flyspeck.delta_y at this
    rw [Flyspeck.Derive.delta_x_eq] at this
    exact this
  have hd2 : 0 < FS.delta_x (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) := by
    have : FS.delta_x (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) =
        FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
      unfold FS.delta_x; ring
    rw [this]
    exact hd
  have hd3 : 0 < FS.delta_x (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5) := by
    have : FS.delta_x (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5) =
        FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
      unfold FS.delta_x; ring
    rw [this]
    exact hd
  constructor
  · rw [delta_xrr y4 y5 y6 p1 p2 p3]
    exact div_pos (mul_pos (by norm_num) hd) (pow_pos (mul_pos (mul_pos p1 p2) p3) 2)
  · unfold gsum
    rw [taum_eq_rho, Flyspeck.Derive.dih_y_eq p1 hd, Flyspeck.Derive.dih_y_eq p2 hd2,
      Flyspeck.Derive.dih_y_eq p3 hd3, dih_xrr p1 p2 p3 hd, dih_xrr p2 p3 p1 hd2,
      dih_xrr p3 p1 p2 hd3, xrr_sym y3 y1 y5, xrr_sym y2 y1 y6, xrr_sym y3 y2 y4]

/-- The derivative of `taum` in the fourth length, up to a constant. -/
noncomputable def gder (e1 e2 e3 x5 x6 y2 y3 y : ℝ) : ℝ :=
  Flyspeck.num1 e1 e2 e3 (xrr y2 y3 y) x5 x6 /
      (2 * xrr y2 y3 y * (16 - xrr y2 y3 y) * √(FS.delta_x 4 4 4 (xrr y2 y3 y) x5 x6)) *
    (2 * (4 / (y2 * y3)) * y + 0)

/-- `TAUM_EXTREMAL`. -/
theorem taum_extremal (tm : Flyspeck.P_main_nonlinear_terminal_v11) {y1 y2 y3 y4 y5 y6 : ℝ}
    (b1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (b2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (b3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (b4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25) (b5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (b6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    Flyspeck.taum y1 y2 y3 2 y5 y6 ≤ Flyspeck.taum y1 y2 y3 y4 y5 y6 ∨
      Flyspeck.taum y1 y2 y3 (63 / 25) y5 y6 ≤ Flyspeck.taum y1 y2 y3 y4 y5 y6 := by
  have p2 : 0 < y2 := by linarith [b2.1]
  have p3 : 0 < y3 := by linarith [b3.1]
  have n2 := p2.ne'
  have n3 := p3.ne'
  obtain ⟨r1l, r1u⟩ := rho_std b1
  obtain ⟨x5l, x5u⟩ := xrr_bounds b1 b3 b5
  obtain ⟨x6l, x6u⟩ := xrr_bounds b1 b2 b6
  have hlow : (0 : ℝ) < (2 / Flyspeck.h0) ^ 2 := by unfold Flyspeck.h0; norm_num
  have fact : ∀ y : ℝ, 2 ≤ y ∧ y ≤ 63 / 25 → 0 < xrr y2 y3 y ∧ xrr y2 y3 y < 16 ∧
      ((2 / Flyspeck.h0) ^ 2 ≤ xrr y2 y3 y ∧ xrr y2 y3 y ≤ 1553 / 100) ∧
      0 < FS.delta_x 4 4 4 (xrr y2 y3 y) (xrr y1 y3 y5) (xrr y1 y2 y6) ∧
      Flyspeck.taum y1 y2 y3 y y5 y6 =
        gsum (Flyspeck.rho y1) (Flyspeck.rho y2) (Flyspeck.rho y3) (xrr y1 y3 y5) (xrr y1 y2 y6)
          (xrr y2 y3 y) - (1 + Flyspeck.const1) * π := by
    intro y hy
    obtain ⟨xl, xu⟩ := xrr_bounds b2 b3 hy
    obtain ⟨dpos, teq⟩ := taum_xrr tm b1 b2 b3 hy b5 b6
    exact ⟨by linarith, by linarith, ⟨xl, xu⟩, dpos, teq⟩
  have hD : ∀ x : ℝ, 0 < x → x < 16 → 0 < FS.delta_x 4 4 4 x (xrr y1 y3 y5) (xrr y1 y2 y6) →
      0 < 2 * x * (16 - x) * √(FS.delta_x 4 4 4 x (xrr y1 y3 y5) (xrr y1 y2 y6)) :=
    fun x a b d => mul_pos (mul_pos (mul_pos two_pos a) (by linarith)) (Real.sqrt_pos.2 d)
  have K : ∀ y : ℝ, 0 < y → 0 < 2 * (4 / (y2 * y3)) * y + 0 := by
    intro y hy
    have : 0 < 4 / (y2 * y3) := div_pos (by norm_num) (mul_pos p2 p3)
    nlinarith [mul_pos this hy]
  have hd : ∀ y ∈ Icc (2 : ℝ) (63 / 25),
      HasDerivAt (fun y => gsum (Flyspeck.rho y1) (Flyspeck.rho y2) (Flyspeck.rho y3)
        (xrr y1 y3 y5) (xrr y1 y2 y6) (xrr y2 y3 y))
        (gder (Flyspeck.rho y1) (Flyspeck.rho y2) (Flyspeck.rho y3) (xrr y1 y3 y5)
          (xrr y1 y2 y6) y2 y3 y) y := by
    intro y hy
    obtain ⟨f1, f2, -, f4, -⟩ := fact y hy
    have dX : HasDerivAt (fun y => xrr y2 y3 y) (2 * (4 / (y2 * y3)) * y + 0) y :=
      hasDerivAt_quad (4 / (y2 * y3)) 0 (8 - 4 * (y2 * y2 + y3 * y3) / (y2 * y3)) y
        (fun x => by unfold xrr; field_simp; ring)
    exact HasDerivAt.comp y (gsum_deriv _ _ _ f1 f2 (by linarith) (by linarith) (by linarith)
      (by linarith) f4) dX
  have hneg : ∀ c ∈ Ioo (2 : ℝ) (63 / 25),
      gder (Flyspeck.rho y1) (Flyspeck.rho y2) (Flyspeck.rho y3) (xrr y1 y3 y5)
        (xrr y1 y2 y6) y2 y3 c = 0 → ∀ ξ ∈ Ioo c (63 / 25),
      gder (Flyspeck.rho y1) (Flyspeck.rho y2) (Flyspeck.rho y3) (xrr y1 y3 y5)
        (xrr y1 y2 y6) y2 y3 ξ < 0 := by
    intro c hc hz ξ hξ
    obtain ⟨c1, c2, c3, c4, -⟩ := fact c ⟨hc.1.le, hc.2.le⟩
    obtain ⟨ξ1, ξ2, -, ξ4, -⟩ := fact ξ ⟨by linarith [hc.1, hξ.1], hξ.2.le⟩
    unfold gder at hz ⊢
    have hN : Flyspeck.num1 (Flyspeck.rho y1) (Flyspeck.rho y2) (Flyspeck.rho y3) (xrr y2 y3 c)
        (xrr y1 y3 y5) (xrr y1 y2 y6) = 0 := by
      rcases mul_eq_zero.1 hz with h | h
      · rcases div_eq_zero_iff.1 h with h | h
        · exact h
        · exact absurd h (hD _ c1 c2 c4).ne'
      · exact absurd h (K c (by linarith [hc.1])).ne'
    have hdn : Flyspeck.dnum1 (Flyspeck.rho y1) (Flyspeck.rho y2) (Flyspeck.rho y3)
        (xrr y2 y3 c) (xrr y1 y3 y5) (xrr y1 y2 y6) < 0 := by
      have key := tm.i1834976363 (Flyspeck.rho y1) (Flyspeck.rho y2) (Flyspeck.rho y3)
        (xrr y2 y3 c) (xrr y1 y3 y5) (xrr y1 y2 y6)
      simp only [Flyspeck.r_1834976363, Flyspeck.ineq] at key
      rcases key (rho_std b1) (rho_std b2) (rho_std b3) c3
        ⟨x5l, by norm_num; linarith⟩ ⟨x6l, by norm_num; linarith⟩ with h | h | h
      · rw [hN] at h; exact absurd h (lt_irrefl 0)
      · rw [hN] at h; exact absurd h (lt_irrefl 0)
      · exact h
    have hX : xrr y2 y3 c < xrr y2 y3 ξ := by
      have e : xrr y2 y3 ξ - xrr y2 y3 c = 4 * (ξ * ξ - c * c) / (y2 * y3) := by
        unfold xrr
        field_simp
        ring
      have : 0 < 4 * (ξ * ξ - c * c) / (y2 * y3) :=
        div_pos (by nlinarith [hξ.1, hc.1]) (mul_pos p2 p3)
      linarith
    have hNξ : Flyspeck.num1 (Flyspeck.rho y1) (Flyspeck.rho y2) (Flyspeck.rho y3)
        (xrr y2 y3 ξ) (xrr y1 y3 y5) (xrr y1 y2 y6) < 0 := by
      rw [num1_expand _ _ _ (xrr y2 y3 c) (xrr y2 y3 ξ), hN, zero_add]
      refine mul_neg_of_pos_of_neg (sub_pos.2 hX) ?_
      have := mul_pos (show 0 < Flyspeck.rho y1 by linarith) (sub_pos.2 hX)
      linarith
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hNξ (hD _ ξ1 ξ2 ξ4))
      (K ξ (by linarith [hc.1, hξ.1]))
  have h2 := (fact 2 ⟨le_rfl, by norm_num⟩).2.2.2.2
  have hb := (fact (63 / 25) ⟨by norm_num, le_rfl⟩).2.2.2.2
  have h4 := (fact y4 b4).2.2.2.2
  rcases min_at_endpoints (by norm_num) hd hneg y4 ⟨b4.1, b4.2⟩ with h | h
  · left
    rw [h2, h4]
    linarith
  · right
    rw [hb, h4]
    linarith

/-- `TAUM_STD_POS`. -/
theorem taum_std_pos (tm : Flyspeck.P_main_nonlinear_terminal_v11) {y1 y2 y3 y4 y5 y6 : ℝ}
    (b1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (b2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (b3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (b4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25) (b5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (b6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    0 ≤ Flyspeck.taum y1 y2 y3 y4 y5 y6 := by
  have s8 : (63 / 25 : ℝ) ≤ Flyspeck.sqrt8 := by
    unfold Flyspeck.sqrt8 Flyspeck.hsqrt
    rw [if_pos (by norm_num)]
    exact (Real.le_sqrt' (by norm_num)).2 (by norm_num)
  have big : ∀ a b c d e : ℝ, (2 ≤ a ∧ a ≤ 63 / 25) → (2 ≤ b ∧ b ≤ 63 / 25) →
      (2 ≤ c ∧ c ≤ 63 / 25) → (2 ≤ d ∧ d ≤ 63 / 25) → (2 ≤ e ∧ e ≤ 63 / 25) →
      103 / 1000 < Flyspeck.taum a b c d e (63 / 25) := by
    intro a b c d e ba bb bc bd be
    have key := tm.i5541487347 a b c d e (63 / 25)
    simp only [Flyspeck.r_5541487347, Flyspeck.ineq] at key
    exact key ba bb bc bd be ⟨le_rfl, s8⟩
  have z : 0 ≤ Flyspeck.taum y1 y2 y3 2 2 2 := by
    have key := tm.OMKYNLT_3336871894 y1 y2 y3 2 2 2
    simp only [Flyspeck.r_OMKYNLT_3336871894, Flyspeck.ineq] at key
    exact key b1 b2 b3 ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  have two : (2 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 63 / 25 := ⟨le_rfl, by norm_num⟩
  rcases taum_extremal tm b1 b2 b3 b4 b5 b6 with h | h
  swap
  · have := big y2 y3 y1 y5 y6 b2 b3 b1 b5 b6
    rw [taum_rot y1 y2 y3 (63 / 25) y5 y6] at this
    linarith
  rcases taum_extremal tm b2 b3 b1 b5 b6 two with h5 | h5
  swap
  · rw [taum_rot y1 y2 y3 2 (63 / 25) y6, taum_rot y1 y2 y3 2 y5 y6] at h5
    have := big y3 y1 y2 y6 2 b3 b1 b2 b6 two
    rw [taum_rot2 y1 y2 y3 2 (63 / 25) y6] at this
    linarith
  rw [taum_rot y1 y2 y3 2 2 y6, taum_rot y1 y2 y3 2 y5 y6] at h5
  rcases taum_extremal tm b3 b1 b2 b6 two two with h6 | h6
  · rw [taum_rot2 y1 y2 y3 2 2 2, taum_rot2 y1 y2 y3 2 2 y6] at h6
    linarith
  · rw [taum_rot2 y1 y2 y3 2 2 (63 / 25), taum_rot2 y1 y2 y3 2 2 y6] at h6
    have := big y1 y2 y3 2 2 b1 b2 b3 two two
    linarith

/-! ### The triangle -/

/-- `tau3` is not negative on the triangles of `scs_3I1`. -/
theorem tau3_nonneg (tm : Flyspeck.P_main_nonlinear_terminal_v11) {a b c : Space}
    (hp : (a, b, c) ∈ triK) : 0 ≤ tau3 a b c := by
  obtain ⟨na, nb, nc, dab, dac, dbc⟩ := hp
  have e : (2 : ℝ) * h0 = 63 / 25 := by unfold h0; norm_num
  have cv : ∀ {t : ℝ}, 2 ≤ t ∧ t ≤ 2 * h0 → 2 ≤ t ∧ t ≤ 63 / 25 := fun h => by
    rw [← e]; exact h
  have na' : 2 ≤ ‖a‖ ∧ ‖a‖ ≤ 63 / 25 := cv na
  have nb' : 2 ≤ ‖b‖ ∧ ‖b‖ ≤ 63 / 25 := cv nb
  have nc' : 2 ≤ ‖c‖ ∧ ‖c‖ ≤ 63 / 25 := cv nc
  have dab' : 2 ≤ dist a b ∧ dist a b ≤ 63 / 25 := cv dab
  have dac' : 2 ≤ dist a c ∧ dist a c ≤ 63 / 25 := cv dac
  have dbc' : 2 ≤ dist b c ∧ dist b c ≤ 63 / 25 := cv dbc
  have hT : triple a b c ≠ 0 := by
    intro hT
    have key := tm.i4717061266 ‖a‖ ‖b‖ ‖c‖ (dist b c) (dist a c) (dist a b)
    simp only [Flyspeck.r_4717061266, Flyspeck.ineq] at key
    rw [two_h0_eq] at key
    have := key na' nb' nc' dbc' dac' dab'
    unfold Flyspeck.delta_y at this
    rw [Flyspeck.Derive.delta_x_eq] at this
    have d := delta_x_triple a b c
    simp only [pow_two] at d
    rw [d, hT] at this
    norm_num at this
  rw [tau3_eq_taum hT]
  exact taum_std_pos tm na' nb' nc' dbc' dac' dab'

/-- `LFLACKU`: the initial triangle has no minimizer. -/
theorem LFLACKU (tm : Flyspeck.P_main_nonlinear_terminal_v11) : LFLACKU_concl := by
  refine ⟨fun s hs => absurd hs (by simp), Or.inl ?_⟩
  intro s hs
  rw [mem_singleton_iff] at hs
  subst hs
  apply subset_empty_iff.1
  rintro vv ⟨⟨⟨hB, -, hneg⟩, -⟩, -⟩
  exfalso
  rw [taustar_3] at hneg
  have := tau3_nonneg tm (mem_triK hB)
  linarith

/-- The main estimate, from the reductions and the terminal systems. -/
theorem lpMainEstimate_of_terminal (tm : Flyspeck.P_main_nonlinear_terminal_v11)
    (A : ScsArrows) (T : ScsTerminals) : lpMainEstimate :=
  lpMainEstimate_of_arrows A T (LFLACKU tm)

end Kepler.Sample
