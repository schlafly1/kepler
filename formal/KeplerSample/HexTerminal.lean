/-
Sample port: the terminal hexagon `scs_6T1` of `OCBICBY` (`local/OCBICBY.hl`, `empty_6T1`,
`DIH_IMP_EULER_A_POS`, `EAR_SOL_NN`), from the nonlinear inequalities
`main_nonlinear_terminal_v11`.  With it all the terminal systems are done (`scsTerminals`).

The hexagon has six sides `2` and the diagonals at least `3.01`.  It is cut into the triangle of
the nodes `0, 2, 4` and three ears, and `terminal_hex_taum` is the inequality of the four
triangles.  Flyspeck has the cut from `JKQEWGV` (the solid angle is less than `π`, so the fan is
generic) and `vv_split_azim_generic`; here it is direct.

* `hex_triple_nonneg`: the triangle `0, 2, 4` has the orientation of the hexagon.  If not, node
  `4` is in the cone over the ear `0, 1, 2` (Cramer's rule, `tri_expand`), and the inner products
  with the nodes `1` and `4` are not possible with the lengths.
* `ear_end_lt`: the angle of an ear at an end is less than `π`, so the angles at the nodes
  `0, 2, 4` are sums of three angles (`split3`).
* `dihV_sum_ge`, `ear_sum_ge`: the angles of a triangle have sum at least `π` (`girard`).
* `central_euler`: if the angles of the triangle `0, 2, 4` have sum less than `2 π` then
  `eulerA_x` is not negative.  The sine of the sum is a positive multiple of `-eulerA_x`
  (`sin_three` and a polynomial identity); for a flat triangle it is the inequality `7439076204`.
* `hex_core`: if `tauFun < 0.712` then the six angles have sum less than `5 π`, because
  `rho ≥ 1`; the ears take `3 π`, so `central_euler` gives the domain of `terminal_hex_taum`.
  The diagonals are less than `3.915` by the inequality `6459846571`.
-/
import KeplerSample.Girard
import KeplerSample.HexTaum
import KeplerSample.PentTerminal

namespace Kepler.Sample
open Set Function Real

/-! ### Angles of a triangle -/

theorem dihV_nonneg (w0 w1 w2 w3 : Space) : 0 ≤ dihV w0 w1 w2 w3 := by
  unfold dihV
  exact InnerProductGeometry.angle_nonneg _ _

theorem azim_dihV_pos {a b c : Space} (h : 0 < triple a b c) : azim 0 a b c = dihV 0 a b c := by
  have hb : ¬ Collinear ℝ {0, a, b} := not_collinear_of_triple h.ne'
  have hc : ¬ Collinear ℝ {0, a, c} :=
    not_collinear_of_triple (b := c) (c := b) (by rw [triple_swap]; exact neg_ne_zero.2 h.ne')
  exact azim_eq_dihV hb hc (azim_le_pi_of_triple hb hc h.le)

/-- The angles of a triangle have sum at least `π`. -/
theorem dihV_sum_ge {a b c : Space} (h : 0 < triple a b c) :
    π ≤ dihV 0 a b c + dihV 0 b c a + dihV 0 c a b := by
  have hb : 0 < triple b c a := by rw [← triple_rot]; exact h
  have hc : 0 < triple c a b := by rw [← triple_rot]; exact hb
  have g := girard h
  rw [azim_dihV_pos h, azim_dihV_pos hb, azim_dihV_pos hc] at g
  linarith [mu_nonneg (tri a b c)]

/-- An angle that is cut by two directions in order. -/
theorem split3 {p a b c e : Space} (hs : dihV 0 p a e = dihV 0 p a c + dihV 0 p c e)
    (nca : ¬ Collinear ℝ {0, p, a}) (ncb : ¬ Collinear ℝ {0, p, b})
    (ncc : ¬ Collinear ℝ {0, p, c}) (Tab : 0 ≤ triple p a b) (Tbc : 0 ≤ triple p b c)
    (Tac : 0 ≤ triple p a c) (hlt : dihV 0 p a b < π) :
    dihV 0 p a e = dihV 0 p a b + dihV 0 p b c + dihV 0 p c e := by
  have A := azim_le_pi_of_triple nca ncb Tab
  have B := azim_le_pi_of_triple ncb ncc Tbc
  have C := azim_le_pi_of_triple nca ncc Tac
  have eA := azim_eq_dihV nca ncb A
  have eB := azim_eq_dihV ncb ncc B
  have eC := azim_eq_dihV nca ncc C
  rw [eB] at B
  rcases azim_add nca ncb ncc with h | h
  · rw [eA, eB, eC] at h
    linarith
  · exfalso
    rw [eA, eB, eC] at h
    linarith [dihV_nonneg 0 p a c]

/-! ### The orientation of the triangle of the nodes `0, 2, 4` -/

theorem ysq {x : ℝ} (h : 2 ≤ x ∧ x ≤ 63 / 25) : 4 ≤ x * x ∧ x * x ≤ 3969 / 625 :=
  ⟨by nlinarith [h.1], by nlinarith [h.1, h.2]⟩

theorem dsq {x : ℝ} (h : 301 / 100 ≤ x) : 90601 / 10000 ≤ x * x := by nlinarith

theorem inner_of_dist (a b : Space) :
    inner ℝ a b = (‖a‖ * ‖a‖ + ‖b‖ * ‖b‖ - dist a b * dist a b) / 2 := by
  have h := norm_sub_sq_real a b
  simp only [pow_two] at h
  rw [dist_eq_norm]
  linarith

/-- A node at distance at least `3.01` from the three nodes of an ear is not in the cone over the
ear. -/
theorem hex_triple_nonneg {a b c z : Space} (na : 2 ≤ ‖a‖ ∧ ‖a‖ ≤ 63 / 25)
    (nb : 2 ≤ ‖b‖ ∧ ‖b‖ ≤ 63 / 25) (nc : 2 ≤ ‖c‖ ∧ ‖c‖ ≤ 63 / 25)
    (nz : 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 63 / 25) (hab : dist a b = 2) (hbc : dist b c = 2)
    (hza : 301 / 100 ≤ dist a z) (hzb : 301 / 100 ≤ dist b z) (hzc : 301 / 100 ≤ dist c z)
    (T : 0 ≤ triple a b c) (k0 : 0 ≤ triple b c z) (k2 : 0 ≤ triple a b z) :
    0 ≤ triple a c z := by
  by_contra hneg
  rw [not_le] at hneg
  have k1 : 0 < triple c a z := by
    rw [triple_rot c a z, triple_swap a c z]
    linarith
  have E := tri_expand a b c z
  have Eb := congrArg (fun w => inner ℝ w b) E
  have Ez := congrArg (fun w => inner ℝ w z) E
  simp only [inner_add_left, real_inner_smul_left] at Eb Ez
  have sa := ysq na
  have sb := ysq nb
  have sc := ysq nc
  have sz := ysq nz
  have iab := inner_of_dist a b
  have icb := inner_of_dist c b
  have izb := inner_of_dist z b
  have iaz := inner_of_dist a z
  have ibz := inner_of_dist b z
  have icz := inner_of_dist c z
  have ibb : inner ℝ b b = ‖b‖ * ‖b‖ := real_inner_self_eq_norm_mul_norm b
  have izz : inner ℝ z z = ‖z‖ * ‖z‖ := real_inner_self_eq_norm_mul_norm z
  rw [hab] at iab
  rw [dist_comm c b, hbc] at icb
  rw [dist_comm z b] at izb
  have da := dsq hza
  have db := dsq hzb
  have dc := dsq hzc
  have h1 : (2 : ℝ) ≤ inner ℝ a b := by linarith [sa.1, sb.1]
  have h2 : (4 : ℝ) ≤ inner ℝ b b := by linarith [sb.1]
  have h3 : (2 : ℝ) ≤ inner ℝ c b := by linarith [sc.1, sb.1]
  have h4 : inner ℝ z b ≤ 36407 / 20000 := by linarith [sz.2, sb.2]
  have h5 : inner ℝ a z ≤ 36407 / 20000 := by linarith [sz.2, sa.2]
  have h6 : inner ℝ b z ≤ 36407 / 20000 := by linarith [sz.2, sb.2]
  have h7 : inner ℝ c z ≤ 36407 / 20000 := by linarith [sz.2, sc.2]
  have h8 : (4 : ℝ) ≤ inner ℝ z z := by linarith [sz.1]
  have q1 := mul_le_mul_of_nonneg_left h8 T
  have q2 := mul_le_mul_of_nonneg_left h5 k0
  have q3 := mul_le_mul_of_nonneg_left h6 k1.le
  have q4 := mul_le_mul_of_nonneg_left h7 k2
  have q5 := mul_le_mul_of_nonneg_left h4 T
  have q6 := mul_le_mul_of_nonneg_left h1 k0
  have q7 := mul_le_mul_of_nonneg_left h2 k1.le
  have q8 := mul_le_mul_of_nonneg_left h3 k2
  linarith

/-! ### The angles of an ear -/

theorem half_add_arctan_lt (t : ℝ) : π / 2 + arctan t < π := by
  linarith [arctan_lt_pi_div_two t]

/-- The angle of an ear at an end is less than `π`. -/
theorem ear_end_lt {y1 y2 y3 D : ℝ} (b1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (b2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (b3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (bD : 301 / 100 ≤ D)
    (hΔ : 0 ≤ Flyspeck.delta_y y1 y2 y3 2 D 2) : Flyspeck.dih_y y1 y2 y3 2 D 2 < π := by
  simp only [Flyspeck.delta_y, Flyspeck.Derive.delta_x_eq] at hΔ
  have s1 := ysq b1
  have s2 := ysq b2
  have s3 := ysq b3
  have sD := dsq bD
  rcases eq_or_lt_of_le hΔ with h0 | hpos
  · have e : FS.delta_x4 (y1 * y1) (y2 * y2) (y3 * y3) (2 * 2) (D * D) (2 * 2) =
        (y2 * y2 - 4) * (D * D - y3 * y3) +
          y1 * y1 * (y2 * y2 + y3 * y3 + D * D - y1 * y1 - 4) := by
      unfold FS.delta_x4
      ring
    have hd : 0 < FS.delta_x4 (y1 * y1) (y2 * y2) (y3 * y3) (2 * 2) (D * D) (2 * 2) := by
      rw [e]
      have h1 : 0 ≤ (y2 * y2 - 4) * (D * D - y3 * y3) :=
        mul_nonneg (by linarith [s2.1]) (by linarith [s3.2])
      have h2 : 0 < y1 * y1 * (y2 * y2 + y3 * y3 + D * D - y1 * y1 - 4) :=
        mul_pos (by linarith [s1.1]) (by linarith [s1.2, s2.1, s3.1])
      linarith
    rw [dih_y_flat_pos h0.symm hd]
    exact pi_pos
  · rw [Flyspeck.Derive.dih_y_eq (by linarith [b1.1]) hpos]
    unfold FS.dih_x
    exact half_add_arctan_lt _

/-- The angle of a flat ear at the middle is `π`. -/
theorem ear_mid_pi {ym ya yb D : ℝ} (bm : 2 ≤ ym ∧ ym ≤ 63 / 25) (ba : 2 ≤ ya ∧ ya ≤ 63 / 25)
    (bb : 2 ≤ yb ∧ yb ≤ 63 / 25) (bD : 301 / 100 ≤ D)
    (h0 : FS.delta_x (ym * ym) (ya * ya) (yb * yb) (D * D) (2 * 2) (2 * 2) = 0) :
    Flyspeck.dih_y ym ya yb D 2 2 = π := by
  have sm := ysq bm
  have sa := ysq ba
  have sb := ysq bb
  have sD := dsq bD
  have e : FS.delta_x4 (ym * ym) (ya * ya) (yb * yb) (D * D) (2 * 2) (2 * 2) =
      -((ya * ya - 4) * (yb * yb - 4)) +
        ym * ym * (ya * ya + yb * yb + 8 - ym * ym - 2 * (D * D)) := by
    unfold FS.delta_x4
    ring
  apply dih_y_flat_neg h0
  rw [e]
  have h1 : 0 ≤ (ya * ya - 4) * (yb * yb - 4) :=
    mul_nonneg (by linarith [sa.1]) (by linarith [sb.1])
  have h2 : ym * ym * (ya * ya + yb * yb + 8 - ym * ym - 2 * (D * D)) < 0 :=
    mul_neg_of_pos_of_neg (by linarith [sm.1]) (by linarith [sa.2, sb.2, sm.1])
  linarith

theorem ear_dihV_lt {a b c : Space} (na : 2 ≤ ‖a‖ ∧ ‖a‖ ≤ 63 / 25)
    (nb : 2 ≤ ‖b‖ ∧ ‖b‖ ≤ 63 / 25) (nc : 2 ≤ ‖c‖ ∧ ‖c‖ ≤ 63 / 25) (hab : dist a b = 2)
    (hbc : dist b c = 2) (hD : 301 / 100 ≤ dist a c) (ncab : ¬ Collinear ℝ {0, a, b})
    (ncac : ¬ Collinear ℝ {0, a, c}) : dihV 0 a b c < π := by
  have G := delta_y_nonneg a b c
  rw [dihV_eq_dih_y_nc ncab ncac, hbc, hab]
  rw [hbc, hab] at G
  exact ear_end_lt na nb nc hD G

/-- `EAR_SOL_NN`: the angles of an ear have sum at least `π`. -/
theorem ear_sum_ge {a b c : Space} (na : 2 ≤ ‖a‖ ∧ ‖a‖ ≤ 63 / 25)
    (nb : 2 ≤ ‖b‖ ∧ ‖b‖ ≤ 63 / 25) (nc : 2 ≤ ‖c‖ ∧ ‖c‖ ≤ 63 / 25) (hab : dist a b = 2)
    (hbc : dist b c = 2) (hD : 301 / 100 ≤ dist a c) (ncbc : ¬ Collinear ℝ {0, b, c})
    (ncba : ¬ Collinear ℝ {0, b, a}) (T : 0 ≤ triple a b c) :
    π ≤ dihV 0 a b c + dihV 0 b c a + dihV 0 c a b := by
  rcases eq_or_lt_of_le T with h0 | hpos
  · have e := delta_x_triple b c a
    rw [← triple_rot a b c, ← h0] at e
    simp only [pow_two, mul_zero, dist_comm b a, dist_comm c a, hab, hbc] at e
    have hm : dihV 0 b c a = π := by
      rw [dihV_eq_dih_y_nc ncbc ncba, dist_comm c a, dist_comm b a, hab, hbc]
      exact ear_mid_pi nb nc na hD e
    linarith [dihV_nonneg 0 a b c, dihV_nonneg 0 c a b]
  · exact dihV_sum_ge hpos

/-! ### The sum of the angles and `eulerA_x` -/

theorem sin_arctan_mul (t : ℝ) : sin (arctan t) = t * cos (arctan t) := by
  have h := tan_mul_cos (cos_arctan_pos t).ne'
  rw [tan_arctan] at h
  exact h.symm

theorem sin_three (t1 t2 t3 : ℝ) :
    sin (π / 2 + arctan t1 + (π / 2 + arctan t2) + (π / 2 + arctan t3)) =
      cos (arctan t1) * cos (arctan t2) * cos (arctan t3) *
        (t1 * t2 + t1 * t3 + t2 * t3 - 1) := by
  rw [show π / 2 + arctan t1 + (π / 2 + arctan t2) + (π / 2 + arctan t3) =
    arctan t1 + arctan t2 + arctan t3 + π / 2 + π by ring, Real.sin_add_pi,
    Real.sin_add_pi_div_two]
  simp only [Real.cos_add, Real.sin_add, sin_arctan_mul]
  ring

theorem sqrt_four_mul {y : ℝ} (D : ℝ) (hy : 0 < y) :
    √(4 * (y * y) * D) = 2 * y * √D := by
  rw [show 4 * (y * y) * D = (2 * y) ^ 2 * D by ring, sqrt_mul (sq_nonneg _),
    sqrt_sq (by linarith)]

theorem diff_sq_lt {a b c : ℝ} (ha : 2 ≤ a ∧ a ≤ 63 / 25) (hb : 2 ≤ b ∧ b ≤ 63 / 25)
    (hc : 301 / 100 ≤ c) : 0 < c * c - (a - b) ^ 2 := by
  have h : (a - b) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - (a - b) by linarith [ha.2, hb.1])
      (show (0 : ℝ) ≤ 1 + (a - b) by linarith [ha.1, hb.2])]
  linarith [dsq hc]

section terminals
variable (tm : Flyspeck.P_main_nonlinear_terminal_v11)
include tm

/-- `DIH_IMP_EULER_A_POS`: a triangle with angles of sum less than `2 π`. -/
theorem central_euler {y1 y2 y3 y4 y5 y6 : ℝ} (b1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25)
    (b2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (b3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (b4 : 301 / 100 ≤ y4 ∧ y4 ≤ 783 / 200) (b5 : 301 / 100 ≤ y5 ∧ y5 ≤ 783 / 200)
    (b6 : 301 / 100 ≤ y6 ∧ y6 ≤ 783 / 200)
    (hΔ : 0 ≤ FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
    (hS1 : 0 < FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) →
      π ≤ Flyspeck.dih_y y1 y2 y3 y4 y5 y6 + Flyspeck.dih_y y2 y3 y1 y5 y6 y4 +
        Flyspeck.dih_y y3 y1 y2 y6 y4 y5)
    (hS2 : Flyspeck.dih_y y1 y2 y3 y4 y5 y6 + Flyspeck.dih_y y2 y3 y1 y5 y6 y4 +
      Flyspeck.dih_y y3 y1 y2 y6 y4 y5 < 2 * π) :
    0 ≤ Flyspeck.eulerA_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
  by_contra hneg
  rw [not_le] at hneg
  have p1 : 0 < y1 := by linarith [b1.1]
  have p2 : 0 < y2 := by linarith [b2.1]
  have p3 : 0 < y3 := by linarith [b3.1]
  have e2 : FS.delta_x (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) =
      FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
    unfold FS.delta_x
    ring
  have e3 : FS.delta_x (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5) =
      FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
    unfold FS.delta_x
    ring
  rcases eq_or_lt_of_le hΔ with h0 | hpos
  · -- a flat triangle: the three angles are `π`
    have r2 : FS.delta_x (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) = 0 := by
      rw [e2]
      exact h0.symm
    have r3 : FS.delta_x (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5) = 0 := by
      rw [e3]
      exact h0.symm
    have ea2 : Flyspeck.eulerA_x (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) =
        Flyspeck.eulerA_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
      unfold Flyspeck.eulerA_x
      ring
    have ea3 : Flyspeck.eulerA_x (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5) =
        Flyspeck.eulerA_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
      unfold Flyspeck.eulerA_x
      ring
    have k1 := tm.i7439076204 y1 y2 y3 y4 y5 y6
    have k2 := tm.i7439076204 y2 y3 y1 y5 y6 y4
    have k3 := tm.i7439076204 y3 y1 y2 y6 y4 y5
    simp only [Flyspeck.ineq, Flyspeck.y_of_x] at k1 k2 k3
    have k1 := k1 b1 b2 b3 b4 b5 b6
    have k2 := k2 b2 b3 b1 b5 b6 b4
    have k3 := k3 b3 b1 b2 b6 b4 b5
    rw [ea2] at k2
    rw [ea3] at k3
    rw [Flyspeck.Derive.delta_x4_eq] at k1 k2 k3
    have d1 := dih_y_flat_neg h0.symm (k1.resolve_right (not_lt.2 hneg.le))
    have d2 := dih_y_flat_neg r2 (k2.resolve_right (not_lt.2 hneg.le))
    have d3 := dih_y_flat_neg r3 (k3.resolve_right (not_lt.2 hneg.le))
    rw [d1, d2, d3] at hS2
    linarith [pi_pos]
  · -- the sine of the sum of the angles
    have r2 : 0 < FS.delta_x (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) := by
      rw [e2]
      exact hpos
    have r3 : 0 < FS.delta_x (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5) := by
      rw [e3]
      exact hpos
    have S1 := hS1 hpos
    clear hS1
    rw [Flyspeck.Derive.eulerA_eq _ _ _ (mul_self_nonneg y1) (mul_self_nonneg y2)
      (mul_self_nonneg y3)] at hneg
    unfold FS.eulerA_x at hneg
    rw [sqrt_mul_self p1.le, sqrt_mul_self p2.le, sqrt_mul_self p3.le] at hneg
    rw [Flyspeck.Derive.dih_y_eq p1 hpos, Flyspeck.Derive.dih_y_eq p2 r2,
      Flyspeck.Derive.dih_y_eq p3 r3] at S1 hS2
    unfold FS.dih_x at S1 hS2
    rw [e2, e3, sqrt_four_mul _ p1, sqrt_four_mul _ p2, sqrt_four_mul _ p3] at S1 hS2
    obtain ⟨d1, hd1⟩ : ∃ d, d =
      FS.delta_x4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := ⟨_, rfl⟩
    obtain ⟨d2, hd2⟩ : ∃ d, d =
      FS.delta_x4 (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) := ⟨_, rfl⟩
    obtain ⟨d3, hd3⟩ : ∃ d, d =
      FS.delta_x4 (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5) := ⟨_, rfl⟩
    obtain ⟨Δ, hΔ'⟩ : ∃ d, d =
      FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := ⟨_, rfl⟩
    have I2 : y3 * d1 * d2 + y2 * d1 * d3 + y1 * d2 * d3 - 4 * y1 * y2 * y3 * Δ =
        2 * -(y1 * y2 * y3 + y1 * (y2 * y2 + y3 * y3 - y4 * y4) / 2 +
            y2 * (y1 * y1 + y3 * y3 - y5 * y5) / 2 + y3 * (y1 * y1 + y2 * y2 - y6 * y6) / 2) *
          (y4 * y4 - (y2 - y3) ^ 2) * (y5 * y5 - (y1 - y3) ^ 2) * (y6 * y6 - (y1 - y2) ^ 2) := by
      rw [hd1, hd2, hd3, hΔ']
      unfold FS.delta_x4 FS.delta_x
      ring
    rw [← hd1, ← hd2, ← hd3, ← hΔ'] at S1 hS2
    rw [← hΔ'] at hpos
    have hq : 0 < √Δ := sqrt_pos.2 hpos
    have hqq : √Δ * √Δ = Δ := mul_self_sqrt hpos.le
    obtain ⟨q, hqd⟩ : ∃ q, q = √Δ := ⟨_, rfl⟩
    rw [← hqd] at S1 hS2 hq hqq
    have ST := sin_three (-d1 / (2 * y1 * q)) (-d2 / (2 * y2 * q)) (-d3 / (2 * y3 * q))
    have hsin : 0 ≤ sin (π / 2 + arctan (-d1 / (2 * y1 * q)) +
        (π / 2 + arctan (-d2 / (2 * y2 * q))) + (π / 2 + arctan (-d3 / (2 * y3 * q))) - π) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [Real.sin_sub_pi, ST] at hsin
    have c1 := cos_arctan_pos (-d1 / (2 * y1 * q))
    have c2 := cos_arctan_pos (-d2 / (2 * y2 * q))
    have c3 := cos_arctan_pos (-d3 / (2 * y3 * q))
    have hSig : -d1 / (2 * y1 * q) * (-d2 / (2 * y2 * q)) +
        -d1 / (2 * y1 * q) * (-d3 / (2 * y3 * q)) +
        -d2 / (2 * y2 * q) * (-d3 / (2 * y3 * q)) - 1 ≤ 0 := by
      by_contra h
      rw [not_le] at h
      have := mul_pos (mul_pos (mul_pos c1 c2) c3) h
      linarith
    have hy1 := p1.ne'
    have hy2 := p2.ne'
    have hy3 := p3.ne'
    have hq0 := hq.ne'
    have key : (-d1 / (2 * y1 * q) * (-d2 / (2 * y2 * q)) +
        -d1 / (2 * y1 * q) * (-d3 / (2 * y3 * q)) +
        -d2 / (2 * y2 * q) * (-d3 / (2 * y3 * q)) - 1) * (4 * y1 * y2 * y3 * (q * q)) =
        y3 * d1 * d2 + y2 * d1 * d3 + y1 * d2 * d3 - 4 * y1 * y2 * y3 * (q * q) := by
      field_simp
      ring
    rw [hqq, I2] at key
    have hden : 0 < 4 * y1 * y2 * y3 * Δ :=
      mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) p1) p2) p3) hpos
    have hR := mul_pos (mul_pos (mul_pos (mul_pos (two_pos (α := ℝ)) (neg_pos.2 hneg))
      (diff_sq_lt b2 b3 b4.1)) (diff_sq_lt b1 b3 b5.1)) (diff_sq_lt b1 b2 b6.1)
    have := mul_nonneg (neg_nonneg.2 hSig) hden.le
    linarith

/-- The diagonal of an ear is less than `3.915` (the inequality `6459846571`). -/
theorem ear_diag_lt {a b c : Space} (na : 2 ≤ ‖a‖ ∧ ‖a‖ ≤ 63 / 25)
    (nb : 2 ≤ ‖b‖ ∧ ‖b‖ ≤ 63 / 25) (nc : 2 ≤ ‖c‖ ∧ ‖c‖ ≤ 63 / 25) (hab : dist a b = 2)
    (hbc : dist b c = 2) (hD : 301 / 100 ≤ dist a c) : dist a c < 783 / 200 := by
  have G := delta_y_nonneg b a c
  have k := tm.i6459846571 ‖b‖ ‖a‖ ‖c‖ (dist a c) (dist b c) (dist b a)
  simp only [Flyspeck.ineq] at k
  rw [dist_comm b a, hab, hbc] at G k
  have h4 : dist a c ≤ 4 := by linarith [dist_triangle a b c]
  rcases k nb na nc ⟨by linarith, by linarith⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ with h | h
  · exact h
  · linarith

end terminals

/-! ### The terminal hexagon -/

theorem rho_ge_one {y : ℝ} (h : 2 ≤ y) : 1 ≤ Flyspeck.rho y := by
  rw [Flyspeck.Derive.rho_eq]
  unfold FS.rho FS.ly
  have hc : 0 < FS.const1 := by
    unfold FS.const1
    exact div_pos fs_sol0_pos pi_pos
  have e : 1 + FS.const1 - FS.const1 * (1 + (y - 2) * (0 - 1) / (252 / 100 - 2)) =
      1 + 25 / 13 * (FS.const1 * (y - 2)) := by ring
  rw [e]
  linarith [mul_nonneg hc.le (sub_nonneg.2 h)]

theorem sol0_lt : sol0 < 55155 / 100000 := by
  have h := fs_sol0_lt
  unfold FS.sol0 at h
  unfold sol0
  exact h

section seq
variable {vv : ℕ → Space}

theorem tauFun_hex (hper : periodic vv 6) (hinj : ∀ i j, vv i = vv j → i % 6 = j % 6)
    (hc : convexLocalFan (Scs.nodes vv) (Scs.edges vv) (Scs.darts vv)) :
    tauFun (Scs.nodes vv) (Scs.edges vv) (Scs.darts vv) =
      Flyspeck.rho ‖vv 0‖ * dihV 0 (vv 0) (vv 1) (vv 5) +
        Flyspeck.rho ‖vv 1‖ * dihV 0 (vv 1) (vv 2) (vv 0) +
        Flyspeck.rho ‖vv 2‖ * dihV 0 (vv 2) (vv 3) (vv 1) +
        Flyspeck.rho ‖vv 3‖ * dihV 0 (vv 3) (vv 4) (vv 2) +
        Flyspeck.rho ‖vv 4‖ * dihV 0 (vv 4) (vv 5) (vv 3) +
        Flyspeck.rho ‖vv 5‖ * dihV 0 (vv 5) (vv 0) (vv 4) - (π + sol0) * 4 := by
  have p6 : vv 6 = vv 0 := hper 0
  have p7 : vv 7 = vv 1 := hper 1
  have p8 : vv 8 = vv 2 := hper 2
  have p9 : vv 9 = vv 3 := hper 3
  have p10 : vv 10 = vv 4 := hper 4
  rw [tauFun_eq (k := 6) (by norm_num) hper hinj hc]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, rhoFun_eq]
  norm_num
  rw [p6, p7, p8, p9, p10]

/-- The angles at the nodes `0, 2, 4` of a hexagon are sums of three angles. -/
theorem hex_cut (hper : periodic vv 6) (hinj : ∀ i j, vv i = vv j → i % 6 = j % 6)
    (hc : convexLocalFan (Scs.nodes vv) (Scs.edges vv) (Scs.darts vv))
    (nb : ∀ i, 2 ≤ ‖vv i‖ ∧ ‖vv i‖ ≤ 63 / 25) (he : ∀ n, dist (vv n) (vv (n + 1)) = 2)
    (hd : ∀ n, 301 / 100 ≤ dist (vv n) (vv (n + 2)))
    (hd3 : ∀ n, 301 / 100 ≤ dist (vv n) (vv (n + 3)))
    (u02 : dist (vv 0) (vv 2) < 783 / 200) (u24 : dist (vv 2) (vv 4) < 783 / 200)
    (u40 : dist (vv 4) (vv 0) < 783 / 200) :
    0 ≤ triple (vv 0) (vv 2) (vv 4) ∧
      dihV 0 (vv 0) (vv 1) (vv 5) =
        dihV 0 (vv 0) (vv 1) (vv 2) + dihV 0 (vv 0) (vv 2) (vv 4) + dihV 0 (vv 0) (vv 4) (vv 5) ∧
      dihV 0 (vv 2) (vv 3) (vv 1) =
        dihV 0 (vv 2) (vv 3) (vv 4) + dihV 0 (vv 2) (vv 4) (vv 0) + dihV 0 (vv 2) (vv 0) (vv 1) ∧
      dihV 0 (vv 4) (vv 5) (vv 3) =
        dihV 0 (vv 4) (vv 5) (vv 0) + dihV 0 (vv 4) (vv 0) (vv 2) +
          dihV 0 (vv 4) (vv 2) (vv 3) := by
  have p6 : vv 6 = vv 0 := hper 0
  have p7 : vv 7 = vv 1 := hper 1
  have p9 : vv 9 = vv 3 := hper 3
  -- the lengths
  have e01 : dist (vv 0) (vv 1) = 2 := he 0
  have e12 : dist (vv 1) (vv 2) = 2 := he 1
  have e23 : dist (vv 2) (vv 3) = 2 := he 2
  have e34 : dist (vv 3) (vv 4) = 2 := he 3
  have e45 : dist (vv 4) (vv 5) = 2 := he 4
  have e50 : dist (vv 5) (vv 0) = 2 := by
    have h : dist (vv 5) (vv 6) = 2 := he 5
    rwa [p6] at h
  have l02 : 301 / 100 ≤ dist (vv 0) (vv 2) := hd 0
  have l24 : 301 / 100 ≤ dist (vv 2) (vv 4) := hd 2
  have l40 : 301 / 100 ≤ dist (vv 4) (vv 0) := by
    have h : 301 / 100 ≤ dist (vv 4) (vv 6) := hd 4
    rwa [p6] at h
  have l04 : 301 / 100 ≤ dist (vv 0) (vv 4) := by rw [dist_comm]; exact l40
  have l14 : 301 / 100 ≤ dist (vv 1) (vv 4) := hd3 1
  -- no two of these nodes are on a line through the origin
  have nc01 := annulus_nc (nb 0) (nb 1) (by linarith only [e01]) (by linarith only [e01])
  have nc23 := annulus_nc (nb 2) (nb 3) (by linarith only [e23]) (by linarith only [e23])
  have nc45 := annulus_nc (nb 4) (nb 5) (by linarith only [e45]) (by linarith only [e45])
  have nc02 := annulus_nc (nb 0) (nb 2) (by linarith only [l02]) (by linarith only [u02])
  have nc24 := annulus_nc (nb 2) (nb 4) (by linarith only [l24]) (by linarith only [u24])
  have nc40 := annulus_nc (nb 4) (nb 0) (by linarith only [l40]) (by linarith only [u40])
  have nc20 : ¬ Collinear ℝ {0, vv 2, vv 0} := by rw [pair_comm]; exact nc02
  have nc42 : ¬ Collinear ℝ {0, vv 4, vv 2} := by rw [pair_comm]; exact nc24
  have nc04 : ¬ Collinear ℝ {0, vv 0, vv 4} := by rw [pair_comm]; exact nc40
  -- the orientations
  have T012 : 0 ≤ triple (vv 0) (vv 1) (vv 2) :=
    triple_nonneg_seq (k := 6) (by norm_num) hper hinj hc 0 2
  have T014 : 0 ≤ triple (vv 0) (vv 1) (vv 4) :=
    triple_nonneg_seq (k := 6) (by norm_num) hper hinj hc 0 4
  have T124 : 0 ≤ triple (vv 1) (vv 2) (vv 4) :=
    triple_nonneg_seq (k := 6) (by norm_num) hper hinj hc 1 4
  have T234 : 0 ≤ triple (vv 2) (vv 3) (vv 4) :=
    triple_nonneg_seq (k := 6) (by norm_num) hper hinj hc 2 4
  have T230 : 0 ≤ triple (vv 2) (vv 3) (vv 0) :=
    triple_nonneg_seq (k := 6) (by norm_num) hper hinj hc 2 0
  have T450 : 0 ≤ triple (vv 4) (vv 5) (vv 0) :=
    triple_nonneg_seq (k := 6) (by norm_num) hper hinj hc 4 0
  have T452 : 0 ≤ triple (vv 4) (vv 5) (vv 2) :=
    triple_nonneg_seq (k := 6) (by norm_num) hper hinj hc 4 2
  have Tc : 0 ≤ triple (vv 0) (vv 2) (vv 4) :=
    hex_triple_nonneg (nb 0) (nb 1) (nb 2) (nb 4) e01 e12 l04 l14 l24 T012 T124 T014
  have Tc2 : 0 ≤ triple (vv 2) (vv 4) (vv 0) := by rw [← triple_rot]; exact Tc
  have Tc4 : 0 ≤ triple (vv 4) (vv 0) (vv 2) := by rw [← triple_rot]; exact Tc2
  -- the angles at the nodes `0, 2, 4`
  have N0 : dihV 0 (vv 0) (vv 1) (vv 5) =
      dihV 0 (vv 0) (vv 1) (vv 4) + dihV 0 (vv 0) (vv 4) (vv 5) :=
    node_split (k := 6) (by norm_num) hper hinj hc 0 4 nc04
  have N2 : dihV 0 (vv 2) (vv 3) (vv 7) =
      dihV 0 (vv 2) (vv 3) (vv 0) + dihV 0 (vv 2) (vv 0) (vv 7) :=
    node_split (k := 6) (by norm_num) hper hinj hc 2 0 nc20
  have N4 : dihV 0 (vv 4) (vv 5) (vv 9) =
      dihV 0 (vv 4) (vv 5) (vv 2) + dihV 0 (vv 4) (vv 2) (vv 9) :=
    node_split (k := 6) (by norm_num) hper hinj hc 4 2 nc42
  rw [p7] at N2
  rw [p9] at N4
  have S0 := split3 N0 nc01 nc02 nc04 T012 Tc T014
    (ear_dihV_lt (nb 0) (nb 1) (nb 2) e01 e12 l02 nc01 nc02)
  have S2 := split3 N2 nc23 nc24 nc20 T234 Tc2 T230
    (ear_dihV_lt (nb 2) (nb 3) (nb 4) e23 e34 l24 nc23 nc24)
  have S4 := split3 N4 nc45 nc40 nc42 T450 Tc4 T452
    (ear_dihV_lt (nb 4) (nb 5) (nb 0) e45 e50 l40 nc45 nc40)
  exact ⟨Tc, S0, S2, S4⟩

end seq

section terminals
variable (tm : Flyspeck.P_main_nonlinear_terminal_v11)
include tm

theorem hex_core {vv : ℕ → Space} (hper : periodic vv 6)
    (hinj : ∀ i j, vv i = vv j → i % 6 = j % 6)
    (hc : convexLocalFan (Scs.nodes vv) (Scs.edges vv) (Scs.darts vv))
    (nb : ∀ i, 2 ≤ ‖vv i‖ ∧ ‖vv i‖ ≤ 63 / 25) (he : ∀ n, dist (vv n) (vv (n + 1)) = 2)
    (hd : ∀ n, 301 / 100 ≤ dist (vv n) (vv (n + 2)))
    (hd3 : ∀ n, 301 / 100 ≤ dist (vv n) (vv (n + 3))) :
    89 / 125 ≤ tauFun (Scs.nodes vv) (Scs.edges vv) (Scs.darts vv) := by
  have p6 : vv 6 = vv 0 := hper 0
  -- the lengths
  have e01 : dist (vv 0) (vv 1) = 2 := he 0
  have e12 : dist (vv 1) (vv 2) = 2 := he 1
  have e23 : dist (vv 2) (vv 3) = 2 := he 2
  have e34 : dist (vv 3) (vv 4) = 2 := he 3
  have e45 : dist (vv 4) (vv 5) = 2 := he 4
  have e50 : dist (vv 5) (vv 0) = 2 := by
    have h : dist (vv 5) (vv 6) = 2 := he 5
    rwa [p6] at h
  have e10 : dist (vv 1) (vv 0) = 2 := by rw [dist_comm]; exact e01
  have e32 : dist (vv 3) (vv 2) = 2 := by rw [dist_comm]; exact e23
  have e54 : dist (vv 5) (vv 4) = 2 := by rw [dist_comm]; exact e45
  have l02 : 301 / 100 ≤ dist (vv 0) (vv 2) := hd 0
  have l24 : 301 / 100 ≤ dist (vv 2) (vv 4) := hd 2
  have l40 : 301 / 100 ≤ dist (vv 4) (vv 0) := by
    have h : 301 / 100 ≤ dist (vv 4) (vv 6) := hd 4
    rwa [p6] at h
  have l04 : 301 / 100 ≤ dist (vv 0) (vv 4) := by rw [dist_comm]; exact l40
  have u02 := ear_diag_lt tm (nb 0) (nb 1) (nb 2) e01 e12 l02
  have u24 := ear_diag_lt tm (nb 2) (nb 3) (nb 4) e23 e34 l24
  have u40 := ear_diag_lt tm (nb 4) (nb 5) (nb 0) e45 e50 l40
  have u04 : dist (vv 0) (vv 4) < 783 / 200 := by rw [dist_comm]; exact u40
  -- no two of these nodes are on a line through the origin
  have nc01 := annulus_nc (nb 0) (nb 1) (by linarith only [e01]) (by linarith only [e01])
  have nc12 := annulus_nc (nb 1) (nb 2) (by linarith only [e12]) (by linarith only [e12])
  have nc23 := annulus_nc (nb 2) (nb 3) (by linarith only [e23]) (by linarith only [e23])
  have nc34 := annulus_nc (nb 3) (nb 4) (by linarith only [e34]) (by linarith only [e34])
  have nc45 := annulus_nc (nb 4) (nb 5) (by linarith only [e45]) (by linarith only [e45])
  have nc50 := annulus_nc (nb 5) (nb 0) (by linarith only [e50]) (by linarith only [e50])
  have nc02 := annulus_nc (nb 0) (nb 2) (by linarith only [l02]) (by linarith only [u02])
  have nc24 := annulus_nc (nb 2) (nb 4) (by linarith only [l24]) (by linarith only [u24])
  have nc40 := annulus_nc (nb 4) (nb 0) (by linarith only [l40]) (by linarith only [u40])
  have nc10 : ¬ Collinear ℝ {0, vv 1, vv 0} := by rw [pair_comm]; exact nc01
  have nc32 : ¬ Collinear ℝ {0, vv 3, vv 2} := by rw [pair_comm]; exact nc23
  have nc54 : ¬ Collinear ℝ {0, vv 5, vv 4} := by rw [pair_comm]; exact nc45
  have nc20 : ¬ Collinear ℝ {0, vv 2, vv 0} := by rw [pair_comm]; exact nc02
  have nc42 : ¬ Collinear ℝ {0, vv 4, vv 2} := by rw [pair_comm]; exact nc24
  have nc04 : ¬ Collinear ℝ {0, vv 0, vv 4} := by rw [pair_comm]; exact nc40
  have T012 : 0 ≤ triple (vv 0) (vv 1) (vv 2) :=
    triple_nonneg_seq (k := 6) (by norm_num) hper hinj hc 0 2
  have T234 : 0 ≤ triple (vv 2) (vv 3) (vv 4) :=
    triple_nonneg_seq (k := 6) (by norm_num) hper hinj hc 2 4
  have T450 : 0 ≤ triple (vv 4) (vv 5) (vv 0) :=
    triple_nonneg_seq (k := 6) (by norm_num) hper hinj hc 4 0
  obtain ⟨Tc, S0, S2, S4⟩ := hex_cut hper hinj hc nb he hd hd3 u02 u24 u40
  have hF := tauFun_hex hper hinj hc
  have hT : tauFun (Scs.nodes vv) (Scs.edges vv) (Scs.darts vv) =
      tau3 (vv 0) (vv 1) (vv 2) + tau3 (vv 0) (vv 2) (vv 4) + tau3 (vv 2) (vv 3) (vv 4) +
        tau3 (vv 4) (vv 5) (vv 0) := by
    rw [hF, S0, S2, S4]
    unfold tau3
    ring
  by_contra hlt
  rw [not_le] at hlt
  -- the six angles have sum less than `5 π`
  have m0 := le_mul_of_one_le_left (dihV_nonneg 0 (vv 0) (vv 1) (vv 5)) (rho_ge_one (nb 0).1)
  have m1 := le_mul_of_one_le_left (dihV_nonneg 0 (vv 1) (vv 2) (vv 0)) (rho_ge_one (nb 1).1)
  have m2 := le_mul_of_one_le_left (dihV_nonneg 0 (vv 2) (vv 3) (vv 1)) (rho_ge_one (nb 2).1)
  have m3 := le_mul_of_one_le_left (dihV_nonneg 0 (vv 3) (vv 4) (vv 2)) (rho_ge_one (nb 3).1)
  have m4 := le_mul_of_one_le_left (dihV_nonneg 0 (vv 4) (vv 5) (vv 3)) (rho_ge_one (nb 4).1)
  have m5 := le_mul_of_one_le_left (dihV_nonneg 0 (vv 5) (vv 0) (vv 4)) (rho_ge_one (nb 5).1)
  have hsum : dihV 0 (vv 0) (vv 1) (vv 5) + dihV 0 (vv 1) (vv 2) (vv 0) +
      dihV 0 (vv 2) (vv 3) (vv 1) + dihV 0 (vv 3) (vv 4) (vv 2) + dihV 0 (vv 4) (vv 5) (vv 3) +
      dihV 0 (vv 5) (vv 0) (vv 4) < 5 * π := by
    linarith only [hF, hlt, m0, m1, m2, m3, m4, m5, pi_gt_three, sol0_lt]
  -- the ears take `3 π`
  have G1 := ear_sum_ge (nb 0) (nb 1) (nb 2) e01 e12 l02 nc12 nc10 T012
  have G2 := ear_sum_ge (nb 2) (nb 3) (nb 4) e23 e34 l24 nc34 nc32 T234
  have G3 := ear_sum_ge (nb 4) (nb 5) (nb 0) e45 e50 l40 nc50 nc54 T450
  have hSc : dihV 0 (vv 0) (vv 2) (vv 4) + dihV 0 (vv 2) (vv 4) (vv 0) +
      dihV 0 (vv 4) (vv 0) (vv 2) < 2 * π := by
    linarith only [hsum, S0, S2, S4, G1, G2, G3]
  -- the triangle of the nodes `0, 2, 4`
  have D0 := dihV_eq_dih_y_nc nc02 nc04
  have D2 := dihV_eq_dih_y_nc nc24 nc20
  have D4 := dihV_eq_dih_y_nc nc40 nc42
  simp only [dist_comm (vv 4) (vv 0), dist_comm (vv 2) (vv 0), dist_comm (vv 4) (vv 2)] at D2 D4
  have eΔ := delta_x_triple (vv 0) (vv 2) (vv 4)
  simp only [pow_two] at eΔ
  have hE := central_euler tm (nb 0) (nb 2) (nb 4) ⟨l24, u24.le⟩ ⟨l04, u04.le⟩ ⟨l02, u02.le⟩
    (by rw [eΔ]; nlinarith [mul_self_nonneg (triple (vv 0) (vv 2) (vv 4))])
    (fun h => by
      rw [eΔ] at h
      have hne : triple (vv 0) (vv 2) (vv 4) ≠ 0 := by
        intro e0
        rw [e0] at h
        norm_num at h
      have := dihV_sum_ge (lt_of_le_of_ne Tc (Ne.symm hne))
      rwa [D0, D2, D4] at this)
    (by rw [D0, D2, D4] at hSc; exact hSc)
  have dom : HexDom ‖vv 0‖ ‖vv 2‖ ‖vv 4‖ (dist (vv 2) (vv 4)) (dist (vv 0) (vv 4))
      (dist (vv 0) (vv 2)) := by
    unfold HexDom
    exact ⟨nb 0, nb 2, nb 4, ⟨l24, u24.le⟩, ⟨l04, u04.le⟩, ⟨l02, u02.le⟩, hE⟩
  -- the functions of the lengths
  have TE1 := tau3_eq_taum_nc nc01 nc02 nc12
  have TC := tau3_eq_taum_nc nc02 nc04 nc24
  have TE2 := tau3_eq_taum_nc nc23 nc24 nc34
  have TE3 := tau3_eq_taum_nc nc45 nc40 nc50
  have d1 := delta_y_nonneg (vv 3) (vv 2) (vv 4)
  have d2 := delta_y_nonneg (vv 1) (vv 0) (vv 2)
  have d3 := delta_y_nonneg (vv 5) (vv 0) (vv 4)
  rw [e34, e32] at d1
  rw [e12, e10] at d2
  rw [e54, e50] at d3
  rw [e12, e01] at TE1
  rw [e34, e23] at TE2
  rw [e50, e45, dist_comm (vv 4) (vv 0)] at TE3
  have key := terminal_hex_taum tm dom (nb 3) (nb 1) (nb 5) d1 d2 d3
  rw [hT, TE1, TC, TE2, TE3,
    taum_12 ‖vv 1‖ ‖vv 0‖ ‖vv 2‖ (dist (vv 0) (vv 2)) 2 2,
    taum_12 ‖vv 3‖ ‖vv 2‖ ‖vv 4‖ (dist (vv 2) (vv 4)) 2 2,
    taum_rot2 ‖vv 5‖ ‖vv 0‖ ‖vv 4‖ (dist (vv 0) (vv 4)) 2 2] at hlt
  linarith only [hlt, key]

/-- `empty_6T1`, from `terminal_hex_taum` and the inequalities `6459846571`, `7439076204`. -/
theorem empty_6T1 : scsArrow {scs_6T1} ∅ := by
  have c1 := cstab_eq
  unfold scs_6T1
  apply unadorned_arrow (k := 6) (by norm_num)
  · intro i j h
    unfold csAdj
    simp only [h, ↓reduceIte]
    split_ifs
    · norm_num
    · rw [c1]; norm_num
  intro vv hV hper hb hinj hc
  have nb : ∀ i, 2 ≤ ‖vv i‖ ∧ ‖vv i‖ ≤ 63 / 25 := fun i => by
    have := annulus_norm (hV ⟨i, rfl⟩)
    exact ⟨this.1, by linarith [this.2]⟩
  have he : ∀ n, dist (vv n) (vv (n + 1)) = 2 := fun n => by
    have h := hb n (n + 1)
    simp only [csAdj, show ¬ n % 6 = (n + 1) % 6 by omega, ↓reduceIte, true_or] at h
    exact le_antisymm h.2 h.1
  have hd : ∀ n, 301 / 100 ≤ dist (vv n) (vv (n + 2)) := fun n => by
    have h := (hb n (n + 2)).1
    simp only [csAdj, show ¬ n % 6 = (n + 2) % 6 by omega,
      show ¬ ((n + 2) % 6 = (n + 1) % 6 ∨ (n + 2 + 1) % 6 = n % 6) by omega, ↓reduceIte] at h
    rwa [c1] at h
  have hd3 : ∀ n, 301 / 100 ≤ dist (vv n) (vv (n + 3)) := fun n => by
    have h := (hb n (n + 3)).1
    simp only [csAdj, show ¬ n % 6 = (n + 3) % 6 by omega,
      show ¬ ((n + 3) % 6 = (n + 1) % 6 ∨ (n + 3 + 1) % 6 = n % 6) by omega, ↓reduceIte] at h
    rwa [c1] at h
  have key := hex_core tm hper hinj hc nb he hd hd3
  have e : dTame 6 = 89 / 125 := by
    unfold dTame
    norm_num
  rw [e]
  exact key

/-- The terminal systems, from the nonlinear inequalities. -/
theorem scsTerminals : ScsTerminals :=
  scsTerminals_of_one tm (empty_6T1 tm)

end terminals

end Kepler.Sample
