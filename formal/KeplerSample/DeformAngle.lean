/-
Sample port: angles at the origin, for a quadrilateral with two long edges at a node
(`JOTSWIX` of `local/JOTSWIX.hl`, the last case of `VASYYAU` of `local/VASYYAU.hl`), not as in
Flyspeck.

* `ang_short`, `ang_long`: the angle at the origin of two points of the annulus at distance at
  most `2.52`, `3.01`.  With the triangle inequality of angles of Mathlib: `no_opp2`,
  `xrr_diag_le` (the bound `15.53` of `xrr` of a diagonal) and `arc_contra`: a straight node of
  norm `2` does not have its edges longer than `2` when the opposite node has its edges `2`.
* `cone3`, `diag_indep2`, `QB.straight2`: as `straight_cone`, `diag_indep`, `QB.straight`, for
  a node whose two edges may be `3.01`.
* `taum_edge_decr2`, `move_b2`: by the inequality `6843920790`, an edge of a minimizer has its
  least length when the other edge at the node and the diagonal are at least `3`.
-/
import KeplerSample.Nwdgkxh
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

namespace Kepler.Sample
open Set Function Real Filter Topology InnerProductGeometry

local macro "cr" : tactic =>
  `(tactic| (simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, PiLp.neg_apply, smul_eq_mul]; ring))

/-! ### Angles at the origin -/

theorem cos_short {x y : Space} (hx : 2 ≤ ‖x‖) (hy : 2 ≤ ‖y‖) (hd : dist x y ≤ 63 / 25) :
    1 / 5 ≤ inner ℝ x y / (‖x‖ * ‖y‖) := by
  have d := dist_sq_inner x y
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at d
  have s : dist x y ^ 2 ≤ (63 / 25) ^ 2 := pow_le_pow_left₀ dist_nonneg hd 2
  have k1 := mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hy)
  have k2 := sq_nonneg (‖x‖ - ‖y‖)
  rw [le_div_iff₀ (mul_pos (by linarith) (by linarith))]
  nlinarith

theorem cos_long {x y : Space} (hx : 2 ≤ ‖x‖) (hy : 2 ≤ ‖y‖) (hd : dist x y ≤ 301 / 100) :
    -(7 / 50) ≤ inner ℝ x y / (‖x‖ * ‖y‖) := by
  have d := dist_sq_inner x y
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at d
  have s : dist x y ^ 2 ≤ (301 / 100) ^ 2 := pow_le_pow_left₀ dist_nonneg hd 2
  have k1 := mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hy)
  have k2 := sq_nonneg (‖x‖ - ‖y‖)
  rw [le_div_iff₀ (mul_pos (by linarith) (by linarith))]
  nlinarith

theorem ang_short {x y : Space} (hx : 2 ≤ ‖x‖) (hy : 2 ≤ ‖y‖) (hd : dist x y ≤ 63 / 25) :
    angle x y ≤ arccos (1 / 5) := by
  unfold angle
  exact Real.antitone_arccos (cos_short hx hy hd)

theorem ang_long {x y : Space} (hx : 2 ≤ ‖x‖) (hy : 2 ≤ ‖y‖) (hd : dist x y ≤ 301 / 100) :
    angle x y ≤ π - arccos (7 / 50) := by
  rw [← Real.arccos_neg]
  unfold angle
  exact Real.antitone_arccos (cos_long hx hy hd)

theorem arc_lt : arccos (1 / 5) < arccos (7 / 50) :=
  Real.strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)

/-- The angles to a point of the cone on two points add to the angle of the two points. -/
theorem cone_angle {x w v : Space} {a g : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ g) (hv : v = a • x + g • w)
    (hx : x ≠ 0) (hw : w ≠ 0) (hv0 : v ≠ 0) : angle x w = angle x v + angle w v := by
  rcases eq_or_lt_of_le ha with h0 | ha' <;> rcases eq_or_lt_of_le hg with g0 | hg'
  · rw [← h0, ← g0, zero_smul, zero_smul, add_zero] at hv
    exact absurd hv hv0
  · rw [← h0, zero_smul, zero_add] at hv
    rw [hv, angle_smul_right_of_pos _ _ hg', angle_smul_right_of_pos _ _ hg', angle_self hw,
      add_zero]
  · rw [← g0, zero_smul, add_zero] at hv
    rw [hv, angle_smul_right_of_pos _ _ ha', angle_smul_right_of_pos _ _ ha', angle_self hx,
      zero_add, angle_comm]
  · have := angle_eq_angle_add_add_angle_add (a • x) (y := g • w) (smul_ne_zero hg'.ne' hw)
    rw [angle_smul_left_of_pos _ _ ha', angle_smul_right_of_pos _ _ hg',
      angle_smul_left_of_pos _ _ ha', angle_smul_left_of_pos _ _ hg'] at this
    rw [hv]
    exact this

/-- A node is not opposite to the cone on two nodes that have a common neighbour. -/
theorem no_opp2 {x w u z : Space} {a g : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ g)
    (hu : u = -(a • x + g • w)) (nx : 2 ≤ ‖x‖) (nw : 2 ≤ ‖w‖) (nu : 2 ≤ ‖u‖) (nz : 2 ≤ ‖z‖)
    (hux : dist u x ≤ 301 / 100) (huw : dist u w ≤ 301 / 100) (hzx : dist z x ≤ 63 / 25)
    (hzw : dist z w ≤ 63 / 25) : False := by
  have hv : -u = a • x + g • w := by rw [hu, neg_neg]
  have e := cone_angle ha hg hv (ne_zero_of_norm nx) (ne_zero_of_norm nw)
    (neg_ne_zero.2 (ne_zero_of_norm nu))
  rw [angle_neg_right, angle_neg_right] at e
  have t := angle_le_angle_add_angle x z w
  have s1 := ang_short nx nz (by rw [dist_comm]; exact hzx)
  have s2 := ang_short nz nw hzw
  have l1 := ang_long nx nu (by rw [dist_comm]; exact hux)
  have l2 := ang_long nw nu (by rw [dist_comm]; exact huw)
  have := arc_lt
  linarith

theorem xrr_inner (x y : Space) :
    xrr ‖x‖ ‖y‖ (dist x y) = 8 * (1 - inner ℝ x y / (‖x‖ * ‖y‖)) := by
  have d := dist_sq_inner x y
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at d
  have e : ‖x‖ * ‖x‖ + ‖y‖ * ‖y‖ - dist x y * dist x y = 2 * inner ℝ x y := by
    linear_combination -d
  unfold xrr
  rw [e, mul_assoc, mul_div_mul_left _ _ two_ne_zero]

/-- `xrr` of a diagonal, from the other node. -/
theorem xrr_diag_le {x w z : Space} (nx : 2 ≤ ‖x‖) (nw : 2 ≤ ‖w‖) (nz : 2 ≤ ‖z‖)
    (hzx : dist z x ≤ 63 / 25) (hzw : dist z w ≤ 63 / 25) :
    xrr ‖x‖ ‖w‖ (dist x w) ≤ 1553 / 100 := by
  rw [xrr_inner, ← cos_angle]
  have t := angle_le_angle_add_angle x z w
  have s1 := ang_short nx nz (by rw [dist_comm]; exact hzx)
  have s2 := ang_short nz nw hzw
  have hs : arccos (1 / 5) ≤ π / 2 := Real.arccos_le_pi_div_two.2 (by norm_num)
  have key : cos (2 * arccos (1 / 5)) ≤ cos (angle x w) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (angle_nonneg _ _) (by linarith) (by linarith)
  rw [Real.cos_two_mul, Real.cos_arccos (by norm_num) (by norm_num)] at key
  norm_num at key
  linarith

theorem cos_lt_quarter {a b : Space} (nb : ‖b‖ = 2) (na : 2 ≤ ‖a‖) (h : 2 < dist a b) :
    inner ℝ a b / (‖a‖ * ‖b‖) < ‖a‖ / 4 := by
  have d := dist_sq_inner a b
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, nb] at d
  have s : (2 : ℝ) ^ 2 < dist a b ^ 2 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
  rw [nb, div_lt_iff₀ (mul_pos (by linarith) (by norm_num))]
  nlinarith

theorem cos_ge_quarter {a d : Space} (na : 2 ≤ ‖a‖ ∧ ‖a‖ ≤ 63 / 25) (nd : 2 ≤ ‖d‖)
    (h : dist a d = 2) : ‖a‖ / 4 ≤ inner ℝ a d / (‖a‖ * ‖d‖) := by
  have e := dist_sq_inner a d
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h] at e
  have k0 : ‖a‖ ^ 2 ≤ (63 / 25) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) na.2 2
  have k1 := mul_nonneg (sub_nonneg.2 nd) (show (0 : ℝ) ≤ 2 * ‖d‖ + 4 - ‖a‖ ^ 2 by linarith)
  rw [le_div_iff₀ (mul_pos (by linarith [na.1]) (by linarith))]
  nlinarith

/-- A straight node of norm `2` with edges longer than `2`, when the opposite node has its edges
`2`: the last case of `VASYYAU`. -/
theorem arc_contra {a b c d : Space} {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hb : b = α • a + γ • c) (nb : ‖b‖ = 2) (na : 2 ≤ ‖a‖ ∧ ‖a‖ ≤ 63 / 25)
    (nc : 2 ≤ ‖c‖ ∧ ‖c‖ ≤ 63 / 25) (nd : 2 ≤ ‖d‖) (hab : 2 < dist a b) (hbc : 2 < dist b c)
    (hda : dist d a = 2) (hcd : dist c d = 2) : False := by
  have e := cone_angle hα.le hγ.le hb (ne_zero_of_norm na.1) (ne_zero_of_norm nc.1)
    (ne_zero_of_norm nb.ge)
  have t := angle_le_angle_add_angle a d c
  have i1 : angle a d < angle a b := by
    by_contra hle
    have k := Real.cos_le_cos_of_nonneg_of_le_pi (angle_nonneg a b) (angle_le_pi a d)
      (not_lt.1 hle)
    rw [cos_angle, cos_angle] at k
    have := lt_of_lt_of_le (cos_lt_quarter nb na.1 hab)
      (cos_ge_quarter na nd (by rw [dist_comm]; exact hda))
    linarith
  have i2 : angle c d < angle c b := by
    by_contra hle
    have k := Real.cos_le_cos_of_nonneg_of_le_pi (angle_nonneg c b) (angle_le_pi c d)
      (not_lt.1 hle)
    rw [cos_angle, cos_angle] at k
    have := lt_of_lt_of_le (cos_lt_quarter nb nc.1 (by rw [dist_comm]; exact hbc))
      (cos_ge_quarter nc nd hcd)
    linarith
  rw [angle_comm d c] at t
  linarith

/-! ### A straight node with two long edges -/

theorem ineq_anti2 {a b Z zx zw : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b ∧ b ≤ 63 / 25) (hZ : 4 ≤ Z)
    (H1 : b * (Z + a ^ 2 - 2 * zx) ≤ b * (301 / 100) ^ 2)
    (H2 : a * (Z + b ^ 2 - 2 * zw) ≤ a * (63 / 25) ^ 2) (h0 : b * zx + a * zw = 0) : False := by
  have a0 : (0 : ℝ) ≤ a := by linarith
  have b0 : (0 : ℝ) ≤ b := by linarith [hb.1]
  have k1 := mul_nonneg a0 (sub_nonneg.2 hZ)
  have k2 := mul_nonneg b0 (sub_nonneg.2 hZ)
  have k3 := mul_nonneg b0 (mul_nonneg (sub_nonneg.2 ha) (show (0 : ℝ) ≤ a + 2 by linarith))
  have k4 := mul_nonneg a0 (mul_nonneg (sub_nonneg.2 hb.1) (show (0 : ℝ) ≤ b + 2 by linarith))
  nlinarith [hb.2]

/-- As `diag_indep`, when an edge of the common neighbour may be `3.01`. -/
theorem diag_indep2 {x w z : Space} (hx : 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 63 / 25)
    (hw : 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 63 / 25) (hz : 2 ≤ ‖z‖) (hzx : dist z x ≤ 301 / 100)
    (hzw : dist z w ≤ 63 / 25) (hxw : 2 ≤ dist x w) : 0 < triple x w (cross x w) := by
  have exx : inner ℝ x x = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
  have eww : inner ℝ w w = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
  have ezz : inner ℝ z z = ‖z‖ ^ 2 := real_inner_self_eq_norm_sq z
  have d1 := dist_sq_inner x w
  have d2 := dist_sq_inner z x
  have d3 := dist_sq_inner z w
  rw [exx, eww] at d1
  rw [ezz, exx] at d2
  rw [ezz, eww] at d3
  rw [cross_self_triple, inner_cross_cross, real_inner_comm x w, exx, eww]
  have D4 : 4 ≤ dist x w ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hxw 2
    linarith
  have hup := ineq_up hx hw D4 d1
  have hab : 0 ≤ ‖x‖ * ‖w‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  by_contra hc
  have hlow := ineq_cs hup hc
  have hv : inner ℝ (‖w‖ • x + ‖x‖ • w) (‖w‖ • x + ‖x‖ • w) =
      2 * (‖x‖ * ‖w‖) * (‖x‖ * ‖w‖ + inner ℝ x w) := by
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, exx, eww,
      real_inner_comm x w]
    ring
  have hv0 : ‖w‖ • x + ‖x‖ • w = 0 := by
    refine real_inner_self_nonpos.1 ?_
    rw [hv]
    have := mul_nonneg hab (show (0 : ℝ) ≤ -(‖x‖ * ‖w‖ + inner ℝ x w) by linarith)
    linarith
  have hzv : ‖w‖ * inner ℝ z x + ‖x‖ * inner ℝ z w = 0 := by
    have := congrArg (fun y : Space => inner ℝ z y) hv0
    simpa [inner_add_right, real_inner_smul_right] using this
  have Z4 : 4 ≤ ‖z‖ ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hz 2
    linarith
  have s1 : dist z x ^ 2 ≤ (301 / 100) ^ 2 := pow_le_pow_left₀ dist_nonneg hzx 2
  have s2 : dist z w ^ 2 ≤ (63 / 25) ^ 2 := pow_le_pow_left₀ dist_nonneg hzw 2
  rw [d2] at s1
  rw [d3] at s2
  exact ineq_anti2 hx.1 hw Z4 (mul_le_mul_of_nonneg_left s1 (norm_nonneg _))
    (mul_le_mul_of_nonneg_left s2 (norm_nonneg _)) hzv

/-- As `straight_cone`: an edge of the node is at most `2.52`, or the two neighbours have another
common neighbour `z`. -/
theorem cone3 {x u w z : Space} (nx : 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 63 / 25)
    (nu : 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 63 / 25) (nw : 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 63 / 25) (nz : 2 ≤ ‖z‖)
    (hI : 0 < triple x w (cross x w)) (hT : triple x u w = 0)
    (hux : 2 ≤ dist u x ∧ dist u x ≤ 301 / 100) (huw : 2 ≤ dist u w ∧ dist u w ≤ 301 / 100)
    (hs : dist u x ≤ 63 / 25 ∨ dist u w ≤ 63 / 25 ∨
      (dist z x ≤ 63 / 25 ∧ dist z w ≤ 63 / 25)) (hxw : 2 ≤ dist x w) :
    ∃ α γ : ℝ, 0 < α ∧ 0 < γ ∧ u = α • x + γ • w := by
  rcases hs with h1 | h2 | ⟨h3, h4⟩
  · exact straight_cone nx nu nw hI hT hux huw (Or.inl h1) hxw
  · exact straight_cone nx nu nw hI hT hux huw (Or.inr h2) hxw
  have E0 := tri_expand' hI.ne' u
  have z0 : triple x w u = 0 := by rw [triple_swap, hT, neg_zero]
  rw [z0, zero_div, zero_smul, add_zero] at E0
  obtain ⟨α, γ, E⟩ : ∃ α γ : ℝ, u = α • x + γ • w := ⟨_, _, E0⟩
  have cxu : dist x u = dist u x := dist_comm _ _
  have cwu : dist w u = dist u w := dist_comm _ _
  have cwx : dist w x = dist x w := dist_comm _ _
  rcases le_or_gt α 0 with ha | ha <;> rcases le_or_gt γ 0 with hg | hg
  · exact (no_opp2 (a := -α) (g := -γ) (by linarith) (by linarith) (by rw [E]; module) nx.1 nw.1
      nu.1 nz hux.2 huw.2 h3 h4).elim
  · rcases eq_or_lt_of_le ha with h0 | hneg
    · have e := ray_eq (ann nu) (ann nw) (fun _ => huw.1) one_pos hg
        (by rw [E, h0, zero_smul, zero_add, one_smul])
      have := huw.1
      rw [e, dist_self] at this
      linarith
    · have hγ0 : γ ≠ 0 := hg.ne'
      exact absurd (show w = (1 / γ) • u + (-α / γ) • x by
          rw [E]; match_scalars <;> field_simp; ring)
        (four_point (ann nu) (ann nx) (ann nw) (by rw [cwu]; exact huw.1)
          (by rw [cwx]; exact hxw) (by norm_num; linarith [hux.2]) (div_pos one_pos hg)
          (div_pos (by linarith) hg))
  · rcases eq_or_lt_of_le hg with h0 | hneg
    · have e := ray_eq (ann nu) (ann nx) (fun _ => hux.1) one_pos ha
        (by rw [E, h0, zero_smul, add_zero, one_smul])
      have := hux.1
      rw [e, dist_self] at this
      linarith
    · have hα0 : α ≠ 0 := ha.ne'
      exact absurd (show x = (1 / α) • u + (-γ / α) • w by
          rw [E]; match_scalars <;> field_simp; ring)
        (four_point (ann nu) (ann nw) (ann nx) (by rw [cxu]; exact hux.1) hxw
          (by norm_num; linarith [huw.2]) (div_pos one_pos ha) (div_pos (by linarith) ha))
  · exact ⟨α, γ, ha, hg, E⟩

/-- As `QB.straight`, for a node whose two edges may be `3.01`. -/
theorem QB.straight2 {l1 h1 l2 h2 l3 h3 l4 h4 : ℝ} {a b c d : Space}
    (h : QB l1 h1 l2 h2 l3 h3 l4 h4 a b c d) (hI : 0 < triple a c (cross a c))
    (hT : triple a b c = 0)
    (sb : dist a b ≤ 63 / 25 ∨ dist b c ≤ 63 / 25 ∨ (dist d a ≤ 63 / 25 ∧ dist c d ≤ 63 / 25))
    (sd : dist c d ≤ 63 / 25 ∨ dist d a ≤ 63 / 25 ∨ (dist a b ≤ 63 / 25 ∧ dist b c ≤ 63 / 25)) :
    ∃ α γ : ℝ, 0 < α ∧ 0 < γ ∧ b = α • a + γ • c ∧ 0 < triple b c d ∧ 0 < triple c d a ∧
      0 < triple d a b := by
  have eab : 2 ≤ dist a b ∧ dist a b ≤ 301 / 100 :=
    ⟨by linarith [h.eab.1, h.lo.1], by linarith [h.eab.2, h.hi.1]⟩
  have ebc : 2 ≤ dist b c ∧ dist b c ≤ 301 / 100 :=
    ⟨by linarith [h.ebc.1, h.lo.2.1], by linarith [h.ebc.2, h.hi.2.1]⟩
  have ecd : 2 ≤ dist c d ∧ dist c d ≤ 301 / 100 :=
    ⟨by linarith [h.ecd.1, h.lo.2.2.1], by linarith [h.ecd.2, h.hi.2.2.1]⟩
  have eda : 2 ≤ dist d a ∧ dist d a ≤ 301 / 100 :=
    ⟨by linarith [h.eda.1, h.lo.2.2.2], by linarith [h.eda.2, h.hi.2.2.2]⟩
  have cba : dist b a = dist a b := dist_comm _ _
  have cdc : dist d c = dist c d := dist_comm _ _
  have cbc : dist c b = dist b c := dist_comm _ _
  have cca : dist c a = dist a c := dist_comm _ _
  obtain ⟨α, γ, hα, hγ, hb⟩ := cone3 (z := d) h.na h.nb h.nc h.nd.1 hI hT
    (by rw [cba]; exact eab) ebc (by rw [cba, cdc]; exact sb) (by linarith [h.dac])
  have n3 : triple c d a ≠ 0 := by
    intro h0
    have hI' : 0 < triple c a (cross c a) := by rw [triple_cc a c]; exact hI
    obtain ⟨q, p, hq, hp, hd⟩ := cone3 (z := b) h.nc h.nd h.na h.nb.1 hI' h0
      (by rw [cdc]; exact ecd) eda (by rw [cdc, cba]; tauto) (by rw [cca]; linarith [h.dac])
    exact two_cone h.na h.nb h.nc h.nd hα hγ hp hq hb (by rw [hd]; exact add_comm _ _) eab.2
      ebc.2 eda.1 (by rw [cdc]; exact ecd.1) (by rw [dist_comm]; linarith [h.dbd])
  have T3 : 0 < triple c d a := lt_of_le_of_ne h.t3 (Ne.symm n3)
  obtain ⟨c2, c4⟩ := cone_triples d hb
  exact ⟨α, γ, hα, hγ, hb, by rw [c2]; exact mul_pos hα T3, T3, by rw [c4]; exact mul_pos hγ T3⟩

/-! ### The inequality `6843920790` -/

/-- `LEMMA_6843920790`, at a point: `taum` is smaller for a smaller fourth length, when the
other two lengths are at least `3`. -/
theorem taum_edge_decr2 (tm : Flyspeck.P_main_nonlinear_terminal_v11) {y1 y2 y3 y4 y5 y6 : ℝ}
    (b1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (b2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (b3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (b4 : 2 ≤ y4 ∧ y4 ≤ 301 / 100) (b5 : 3 ≤ y5 ∧ y5 ≤ 301 / 100) (b6 : 3 ≤ y6)
    (h6 : xrr y1 y2 y6 ≤ 1553 / 100)
    (hd : 0 < FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) :
    ∃ ε > 0, ∀ y, y4 - ε < y → y < y4 →
      Flyspeck.taum y1 y2 y3 y y5 y6 < Flyspeck.taum y1 y2 y3 y4 y5 y6 := by
  have p1 : 0 < y1 := by linarith [b1.1]
  have p2 : 0 < y2 := by linarith [b2.1]
  have p3 : 0 < y3 := by linarith [b3.1]
  have p4 : 0 < y4 := by linarith [b4.1]
  obtain ⟨x4l, x4u⟩ := xrr_bounds2 b2 b3 b4.1
  obtain ⟨x5l, x5u⟩ := xrr_bounds2 b1 b3 (show (2 : ℝ) ≤ y5 by linarith [b5.1])
  have x5d := xrr_diag_lo b1 b3 b5.1
  have x6l := xrr_diag_lo b1 b2 b6
  have hlow : (2 / Flyspeck.h0 : ℝ) ^ 2 = 10000 / 3969 := by unfold Flyspeck.h0; norm_num
  rw [hlow] at x4l x5l
  have x4u' : xrr y2 y3 y4 ≤ (301 / 100) ^ 2 := le_trans x4u (by nlinarith [b4.1, b4.2])
  have x5u' : xrr y1 y3 y5 ≤ (301 / 100) ^ 2 := le_trans x5u (by nlinarith [b5.1, b5.2])
  have hδ : 0 < FS.delta_x 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) := by
    rw [delta_xrr y4 y5 y6 p1 p2 p3]
    exact div_pos (mul_pos (by norm_num) hd) (pow_pos (mul_pos (mul_pos p1 p2) p3) 2)
  have x6u : xrr y1 y2 y6 < 16 := by linarith
  have hnum : 0 < Flyspeck.num1 (Flyspeck.rho y1) (Flyspeck.rho y2) (Flyspeck.rho y3)
      (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) := by
    have key := tm.i6843920790 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) (Flyspeck.rho y1)
      (Flyspeck.rho y2) (Flyspeck.rho y3)
    simp only [Flyspeck.ineq] at key
    rw [hlow] at key
    exact key (rho_std b1) (rho_std b2) (rho_std b3) ⟨x4l, x4u'⟩ ⟨x5d, le_trans x5u' (by norm_num)⟩ ⟨x6l, h6⟩
  have dX : HasDerivAt (fun y => xrr y2 y3 y) (2 * (4 / (y2 * y3)) * y4 + 0) y4 :=
    hasDerivAt_quad (4 / (y2 * y3)) 0 (8 - 4 * (y2 * y2 + y3 * y3) / (y2 * y3)) y4
      (fun x => by unfold xrr; field_simp; ring)
  have x4lt : xrr y2 y3 y4 < 16 := by norm_num at x4u'; linarith
  have x5lt : xrr y1 y3 y5 < 16 := by norm_num at x5u'; linarith
  have hG := HasDerivAt.comp y4 (gsum_deriv (Flyspeck.rho y1) (Flyspeck.rho y2) (Flyspeck.rho y3)
    (show 0 < xrr y2 y3 y4 by linarith) x4lt (show 0 < xrr y1 y3 y5 by linarith) x5lt
    (show 0 < xrr y1 y2 y6 by norm_num at x6l; linarith) x6u hδ) dX
  have hcont : Continuous fun y : ℝ =>
      FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y * y) (y5 * y5) (y6 * y6) := by
    unfold FS.delta_x
    fun_prop
  have hev : (fun y => Flyspeck.taum y1 y2 y3 y y5 y6) =ᶠ[𝓝 y4]
      fun y => (gsum (Flyspeck.rho y1) (Flyspeck.rho y2) (Flyspeck.rho y3) (xrr y1 y3 y5)
        (xrr y1 y2 y6) ∘ fun y => xrr y2 y3 y) y - (1 + Flyspeck.const1) * π := by
    filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hd)] with y hy
    exact taum_gsum p1 p2 p3 hy
  have hF := (hG.sub_const ((1 + Flyspeck.const1) * π)).congr_of_eventuallyEq hev
  refine lt_of_hasDerivAt_pos hF ?_
  have hden : 0 < 2 * xrr y2 y3 y4 * (16 - xrr y2 y3 y4) *
      √(FS.delta_x 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6)) :=
    mul_pos (mul_pos (mul_pos two_pos (by linarith)) (by linarith)) (Real.sqrt_pos.2 hδ)
  have hK : 0 < 2 * (4 / (y2 * y3)) * y4 + 0 := by
    have : 0 < 4 / (y2 * y3) := div_pos (by norm_num) (mul_pos p2 p3)
    nlinarith [mul_pos this p4]
  exact mul_pos (div_pos hnum hden) hK

section
variable {l1 h1 l2 h2 l3 h3 l4 h4 : ℝ} {a b c d : Space}

/-- `JOTSWIX`: the node `b` turns about `a` towards `c`, when the edge `(a, b)` and the diagonal
`(a, c)` are at least `3`. -/
theorem move_b2 (tm : Flyspeck.P_main_nonlinear_terminal_v11)
    (h : QB l1 h1 l2 h2 l3 h3 l4 h4 a b c d) (hmin : QLe l1 h1 l2 h2 l3 h3 l4 h4 a b c d)
    (hbd : 301 / 100 < dist b d) (hab : 3 ≤ dist a b)
    (hx : xrr ‖a‖ ‖c‖ (dist a c) ≤ 1553 / 100) (hI : 0 < triple a c (cross a c))
    (T1 : 0 < triple a b c)
    (k2 : 0 < triple b c d ∨ (triple b c d = 0 ∧ 0 < triple a b (cross c d)))
    (k4 : 0 < triple d a b ∨ (triple d a b = 0 ∧ 0 < triple a b (cross d a))) :
    dist b c = l2 := by
  by_contra hne
  have hbc : l2 < dist b c := lt_of_le_of_ne h.ebc.1 (Ne.symm hne)
  have ha : a ≠ 0 := ne_zero_of_norm h.na.1
  have tr1 : ∀ r : Space, triple a r c = inner ℝ r (cross c a) := fun r => by cr
  have tr2 : ∀ r : Space, triple r c d = inner ℝ r (cross c d) := fun r => by cr
  have tr4 : ∀ r : Space, triple d a r = inner ℝ r (cross d a) := fun r => by cr
  have hT' : triple a c b ≠ 0 := by rw [triple_swap]; exact neg_ne_zero.2 T1.ne'
  have hd : 0 < FS.delta_x (‖a‖ * ‖a‖) (‖c‖ * ‖c‖) (‖b‖ * ‖b‖) (dist c b * dist c b)
      (dist a b * dist a b) (dist a c * dist a c) := by
    have e := delta_x_triple a c b
    simp only [sq] at e
    rw [e]
    have := mul_self_pos.2 hT'
    linarith
  have cb : dist c b = dist b c := dist_comm _ _
  obtain ⟨ε, hε, Hε⟩ := taum_edge_decr2 tm h.na h.nc h.nb
    ⟨by rw [cb]; linarith [h.ebc.1, h.lo.2.1], by rw [cb]; linarith [h.ebc.2, h.hi.2.1]⟩
    ⟨hab, by linarith [h.eab.2, h.hi.1]⟩ (by linarith [h.dac]) hx hd
  have E1 := rotA_gt ha (w := c) T1
  have E2 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), l2 < dist (rotA a b θ) c :=
    ((rotA_dist_tendsto a b c).eventually (lt_mem_nhds hbc)).filter_mono nhdsWithin_le_nhds
  have E3 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 301 / 100 < dist (rotA a b θ) d :=
    ((rotA_dist_tendsto a b d).eventually (lt_mem_nhds hbd)).filter_mono nhdsWithin_le_nhds
  have E4 := rotA_keep ha (u := b) (w := cross c a) (Or.inl (by rw [← tr1]; exact T1))
  have E5 := rotA_keep ha (u := b) (w := cross c d) (by rw [← tr2]; exact k2)
  have E6 := rotA_keep ha (u := b) (w := cross d a) (by rw [← tr4]; exact k4)
  have E7 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), dist c b - ε < dist (rotA a b θ) c :=
    ((rotA_dist_tendsto a b c).eventually
      (lt_mem_nhds (by rw [cb]; linarith))).filter_mono nhdsWithin_le_nhds
  obtain ⟨θ, e1, e2, e3, e4, e5, e6, e7⟩ :=
    (E1.and (E2.and (E3.and (E4.and (E5.and (E6.and E7)))))).exists
  have f1 : dist (rotA a b θ) c < dist b c := rotA_dist_lt ha e1
  have nb' : ‖rotA a b θ‖ = ‖b‖ := rotA_norm ha b θ
  have ga : dist a (rotA a b θ) = dist a b := by rw [dist_comm, rotA_dist ha, dist_comm]
  have h' : QB l1 h1 l2 h2 l3 h3 l4 h4 a (rotA a b θ) c d :=
    ⟨h.na, by rw [nb']; exact h.nb, h.nc, h.nd, by rw [ga]; exact h.eab,
      ⟨e2.le, by linarith [h.ebc.2]⟩, h.ecd, h.eda, h.dac, e3.le, by rw [tr1]; exact e4.le,
      by rw [tr2]; exact e5.le, h.t3, by rw [tr4]; exact e6.le, h.lo, h.hi⟩
  have hm := hmin _ _ _ _ h'
  have hT'' : triple a c (rotA a b θ) ≠ 0 := by
    rw [triple_swap, tr1]
    exact neg_ne_zero.2 e4.ne'
  have x1 : tau3 a b c = Flyspeck.taum ‖a‖ ‖c‖ ‖b‖ (dist c b) (dist a b) (dist a c) := by
    rw [tau3_swap, tau3_eq_taum hT']
  have x2 : tau3 a (rotA a b θ) c =
      Flyspeck.taum ‖a‖ ‖c‖ ‖b‖ (dist c (rotA a b θ)) (dist a b) (dist a c) := by
    rw [tau3_swap, tau3_eq_taum hT'', nb', ga]
  rw [h.slice hI, h'.slice hI, x1, x2] at hm
  have hlt := Hε (dist c (rotA a b θ)) (by rw [dist_comm c (rotA a b θ)]; exact e7)
    (by rw [dist_comm c (rotA a b θ), cb]; exact f1)
  linarith

end

end Kepler.Sample
