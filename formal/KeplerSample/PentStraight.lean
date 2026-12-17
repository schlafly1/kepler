/-
Sample port: the radial motion of a node and the straight nodes of a minimizing pentagon
(`ODXLSTC`, `IMJXPHR`, `NUXCOEA` of `local/`), not as in Flyspeck.

* `dihV_pos`, `dihV_apex_smul`, `cone_dihV`: the angle at a node is positive when the node is not
  straight, does not change when the node is scaled, and is `π` at a node of the open cone on
  its neighbours.
* `pradial`: a node of a minimizer has norm `2`, or one of its edges has its least length
  (`ODXLSTC`): otherwise the node moves towards the origin, and only `rho` of its norm changes.
* `pstraight_norm`, `pstraight_idx`: as `straight_norm`, `straight_idx` of the quadrilaterals.
* `obtuse_norms`: by the inequality `4559601669`, the angle at a node is obtuse when its two
  neighbours have norm `2`.
-/
import KeplerSample.PentMove

namespace Kepler.Sample
open Set Function Real Filter Topology InnerProductGeometry

local macro "cr" : tactic =>
  `(tactic| (simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, PiLp.neg_apply, smul_eq_mul]; ring))

/-! ### Angles -/

theorem projA_smul (a x : Space) (t : ℝ) : projA a (t • x) = t • projA a x := by
  unfold projA
  rw [real_inner_smul_left]
  module

/-- The angle at a node that is not straight is positive. -/
theorem dihV_pos {b c a : Space} (hT : triple b c a ≠ 0) : 0 < dihV 0 b c a := by
  have s : dihV 0 b c a = angle (projA b c) (projA b a) := dihV_proj b c a
  rw [s]
  refine lt_of_le_of_ne (angle_nonneg _ _) (fun h0 => hT ?_)
  obtain ⟨-, r, -, hr⟩ := angle_eq_zero_iff.1 h0.symm
  have key : triple b (projA b c) (projA b a) = inner ℝ b b ^ 2 * triple b c a := by
    unfold projA
    cr
  have z : triple b (projA b c) (r • projA b c) = 0 := by cr
  rw [hr, z] at key
  rcases mul_eq_zero.1 key.symm with h1 | h1
  · have b0 : b = 0 := inner_self_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h1)
    rw [b0]
    cr
  · exact h1

/-- The angle at a node does not change when the node is scaled. -/
theorem dihV_apex_smul (b c a : Space) {t : ℝ} (ht : 0 < t) :
    dihV 0 (t • b) c a = dihV 0 b c a := by
  have p : ∀ x : Space, projA (t • b) x = (t ^ 2) • projA b x := by
    intro x
    unfold projA
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
    module
  have s1 : dihV 0 (t • b) c a = angle (projA (t • b) c) (projA (t • b) a) := dihV_proj _ _ _
  have s2 : dihV 0 b c a = angle (projA b c) (projA b a) := dihV_proj _ _ _
  rw [s1, s2, p, p, angle_smul_left_of_pos _ _ (pow_pos ht 2),
    angle_smul_right_of_pos _ _ (pow_pos ht 2)]

/-- The angle at a node of the open cone on its neighbours is `π`. -/
theorem cone_dihV {a b c : Space} {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hb : b = α • a + γ • c) (hI : 0 < triple a c (cross a c)) : dihV 0 b c a = π := by
  have b0 : b ≠ 0 := by
    intro h0
    rw [h0] at hb
    exact hα.ne' (indep_of_triple hI.ne' hb.symm).1
  have hP : projA b a ≠ 0 := by
    intro h
    unfold projA at h
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = inner ℝ b b := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = inner ℝ a b := ⟨_, rfl⟩
    rw [← hs, ← ht, hb] at h
    have key : (s - t * α) • a + (-(t * γ)) • c = 0 := by
      rw [← h]
      module
    obtain ⟨k1, k2⟩ := indep_of_triple hI.ne' key
    have t0 : t = 0 := by
      rcases mul_eq_zero.1 (neg_eq_zero.1 k2) with h | h
      · exact h
      · exact absurd h hγ.ne'
    rw [t0, zero_mul, sub_zero] at k1
    rw [k1] at hs
    exact b0 (inner_self_eq_zero.1 hs.symm)
  refine dihV_pi (κ := α / γ) (div_pos hα hγ) ?_ hP
  have h0 : α • projA b a + γ • projA b c = 0 := by
    rw [← projA_lin]
    have := projA_self b
    nth_rewrite 2 [hb] at this
    exact this
  have h1 : γ • projA b c = -(α • projA b a) := eq_neg_of_add_eq_zero_right h0
  have h2 : projA b c = γ⁻¹ • (γ • projA b c) := by
    rw [smul_smul, inv_mul_cancel₀ hγ.ne', one_smul]
  rw [h2, h1]
  module

/-- `SYNQIWN`: the angle at `u` is obtuse, when its two neighbours have norm `2`. -/
theorem obtuse_norms (tm : Flyspeck.P_main_nonlinear_terminal_v11) {u x w : Space}
    (hu : 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 63 / 25) (hx : ‖x‖ = 2) (hw : ‖w‖ = 2)
    (huw : 2 ≤ dist u w ∧ dist u w ≤ 63 / 25) (hux : 2 ≤ dist u x ∧ dist u x ≤ 63 / 25)
    (hxw : 301 / 100 ≤ dist x w) : inner ℝ (cross u w) (cross u x) < 0 := by
  have key := tm.i4559601669 ‖u‖ ‖w‖ ‖x‖ (301 / 100) (dist u x) (dist u w)
  simp only [Flyspeck.ineq, Flyspeck.delta4_y, Flyspeck.y_of_x,
    Flyspeck.Derive.delta_x4_eq] at key
  have k := key hu ⟨hw.ge, hw.le⟩ ⟨hx.ge, hx.le⟩ ⟨le_rfl, by norm_num⟩ hux huw
  have e1 : ‖u‖ * ‖u‖ = inner ℝ u u := by rw [real_inner_self_eq_norm_sq]; ring
  have e2 : ‖w‖ * ‖w‖ = inner ℝ w w := by rw [real_inner_self_eq_norm_sq]; ring
  have e3 : ‖x‖ * ‖x‖ = inner ℝ x x := by rw [real_inner_self_eq_norm_sq]; ring
  have e4 : dist x w * dist x w = inner ℝ x x + inner ℝ w w - 2 * inner ℝ x w := by
    rw [← dist_sq_inner]; ring
  have e5 : dist u x * dist u x = inner ℝ u u + inner ℝ x x - 2 * inner ℝ u x := by
    rw [← dist_sq_inner]; ring
  have e6 : dist u w * dist u w = inner ℝ u u + inner ℝ w w - 2 * inner ℝ u w := by
    rw [← dist_sq_inner]; ring
  have D : (301 / 100 : ℝ) * (301 / 100) ≤ dist x w * dist x w :=
    mul_self_le_mul_self (by norm_num) hxw
  rw [e4] at D
  rw [e1, e2, e3, e5, e6] at k
  rw [inner_cross_cross, real_inner_comm u w, real_inner_comm x w]
  unfold FS.delta_x4 at k
  nlinarith [k, mul_nonneg (real_inner_self_nonneg (x := u)) (sub_nonneg.2 D)]

section
variable {l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 : ℝ} {a b c d e : Space}

/-! ### The radial motion -/

/-- `ODXLSTC`: the node `b` moves towards the origin. -/
theorem pradial (h : PB l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b c d e)
    (hmin : PLe l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b c d e)
    (hbd : 301 / 100 < dist b d) (hbe : 301 / 100 < dist b e) (hD : 0 < dihV 0 b c a)
    (hn : 2 < ‖b‖) (hab : l1 < dist a b) (hbc : l2 < dist b c) : False := by
  have c1 : Continuous fun t : ℝ => dist a (t • b) := by fun_prop
  have c2 : Continuous fun t : ℝ => dist (t • b) c := by fun_prop
  have c3 : Continuous fun t : ℝ => dist (t • b) d := by fun_prop
  have c3' : Continuous fun t : ℝ => dist (t • b) e := by fun_prop
  have c4 : Continuous fun t : ℝ => t * ‖b‖ := by fun_prop
  have E1 : ∀ᶠ t in 𝓝 (1 : ℝ), l1 < dist a (t • b) :=
    c1.continuousAt.eventually (lt_mem_nhds (by simpa using hab))
  have E2 : ∀ᶠ t in 𝓝 (1 : ℝ), l2 < dist (t • b) c :=
    c2.continuousAt.eventually (lt_mem_nhds (by simpa using hbc))
  have E3 : ∀ᶠ t in 𝓝 (1 : ℝ), 301 / 100 < dist (t • b) d :=
    c3.continuousAt.eventually (lt_mem_nhds (by simpa using hbd))
  have E3' : ∀ᶠ t in 𝓝 (1 : ℝ), 301 / 100 < dist (t • b) e :=
    c3'.continuousAt.eventually (lt_mem_nhds (by simpa using hbe))
  have E4 : ∀ᶠ t in 𝓝 (1 : ℝ), 2 < t * ‖b‖ :=
    c4.continuousAt.eventually (lt_mem_nhds (by simpa using hn))
  have E5 : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo (3 / 5 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  obtain ⟨t, ⟨e1, e2, e3, e3', e4⟩, ht⟩ :=
    (((E1.and (E2.and (E3.and (E3'.and E4)))).filter_mono nhdsWithin_le_nhds).and E5).exists
  have t0 : 0 < t := by linarith [ht.1]
  have nt : ‖t • b‖ = t * ‖b‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos t0]
  have s1 : dist a (t • b) ≤ dist a b :=
    shrink_dist ht.1.le ht.2.le h.na.2 h.nb.1 (by linarith [h.eab.1, h.lo.1])
  have s2 : dist (t • b) c ≤ dist b c := by
    rw [dist_comm (t • b), dist_comm b]
    exact shrink_dist ht.1.le ht.2.le h.nc.2 h.nb.1
      (by rw [dist_comm]; linarith [h.ebc.1, h.lo.2.1])
  have b0 : 0 < ‖b‖ := by linarith
  have nlt : t * ‖b‖ < ‖b‖ := by nlinarith [ht.2]
  have h' : PB l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a (t • b) c d e :=
    ⟨h.na, ⟨by rw [nt]; exact e4.le, by rw [nt]; linarith [h.nb.2]⟩, h.nc, h.nd, h.ne,
      ⟨e1.le, by linarith [h.eab.2]⟩, ⟨e2.le, by linarith [h.ebc.2]⟩, h.ecd, h.ede, h.eea,
      h.dac, h.dad, e3.le, e3'.le, h.dce,
      by rw [show triple a (t • b) c = t * triple a b c by cr]; exact mul_nonneg t0.le h.tb,
      by rw [show triple (t • b) c d = t * triple b c d by cr]; exact mul_nonneg t0.le h.tc,
      h.td, h.te,
      by rw [show triple e a (t • b) = t * triple e a b by cr]; exact mul_nonneg t0.le h.ta,
      by rw [show triple a (t • b) d = t * triple a b d by cr]; exact mul_nonneg t0.le h.sabd,
      by rw [show triple (t • b) c e = t * triple b c e by cr]; exact mul_nonneg t0.le h.sbce,
      h.scda,
      by rw [show triple d e (t • b) = t * triple d e b by cr]; exact mul_nonneg t0.le h.sdeb,
      h.seac, h.lo, h.hi, h.sh⟩
  have hm := hmin _ _ _ _ _ h'
  have d1 : dihV 0 a (t • b) e = dihV 0 a b e := dihV_scale t0 (projA_smul a b t)
  have d2 : dihV 0 c d (t • b) = dihV 0 c d b := by
    rw [dihV_swap c d (t • b), dihV_swap c d b]
    exact dihV_scale t0 (projA_smul c b t)
  rw [tauP_eq, tauP_eq, d1, d2, dihV_apex_smul b c a t0, nt] at hm
  have := mul_pos (sub_pos.2 (rho_lt nlt)) hD
  nlinarith

/-! ### A straight node -/

/-- The straight node `b` is replaced by another point of the open cone on `a`, `c`. -/
theorem PB.cone_replace (h : PB l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b c d e) {b' : Space}
    {α' γ' : ℝ} (hα' : 0 < α') (hγ' : 0 < γ') (hb' : b' = α' • a + γ' • c)
    (nb' : 2 ≤ ‖b'‖ ∧ ‖b'‖ ≤ 63 / 25) (eab' : l1 ≤ dist a b' ∧ dist a b' ≤ h1)
    (ebc' : l2 ≤ dist b' c ∧ dist b' c ≤ h2) (dbd' : 301 / 100 ≤ dist b' d)
    (dbe' : 301 / 100 ≤ dist b' e) : PB l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b' c d e := by
  have t1 : triple a b' c = 0 := by rw [hb']; cr
  have t2 : triple b' c d = α' * triple c d a := by rw [hb']; cr
  have t3 : triple e a b' = γ' * triple e a c := by rw [hb']; cr
  have t4 : triple a b' d = γ' * triple c d a := by rw [hb']; cr
  have t5 : triple b' c e = α' * triple e a c := by rw [hb']; cr
  have t6 : triple d e b' = α' * triple d e a + γ' * triple c d e := by rw [hb']; cr
  exact ⟨h.na, nb', h.nc, h.nd, h.ne, eab', ebc', h.ecd, h.ede, h.eea, h.dac, h.dad, dbd',
    dbe', h.dce, t1.ge, by rw [t2]; exact mul_nonneg hα'.le h.scda, h.td, h.te,
    by rw [t3]; exact mul_nonneg hγ'.le h.seac, by rw [t4]; exact mul_nonneg hγ'.le h.scda,
    by rw [t5]; exact mul_nonneg hα'.le h.seac, h.scda,
    by rw [t6]; exact add_nonneg (mul_nonneg hα'.le h.te) (mul_nonneg hγ'.le h.td), h.seac,
    h.lo, h.hi, h.sh⟩

/-- `tauS` of a pentagon with a straight node. -/
theorem tauP_cone {a b c : Space} (d e : Space) {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hb : b = α • a + γ • c) (hI : 0 < triple a c (cross a c)) :
    tauP a b c d e = Flyspeck.rho ‖b‖ * π + (Flyspeck.rho ‖a‖ * dihV 0 a c e +
      Flyspeck.rho ‖c‖ * dihV 0 c d a + Flyspeck.rho ‖d‖ * dihV 0 d e c +
      Flyspeck.rho ‖e‖ * dihV 0 e a d - (π + sol0) * 3) := by
  have e1 : dihV 0 a b e = dihV 0 a c e :=
    dihV_scale hγ (by rw [hb, projA_lin, projA_self, smul_zero, zero_add])
  have e2 : dihV 0 c d b = dihV 0 c d a := by
    rw [dihV_swap c d b, dihV_swap c d a]
    exact dihV_scale hα (by rw [hb, add_comm (α • a), projA_lin, projA_self, smul_zero, zero_add])
  rw [tauP_eq, e1, e2, cone_dihV hα hγ hb hI]
  ring

/-- The straight node `b` turns towards `c`. -/
theorem pslide_cfg (h : PB l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b c d e)
    (hbd : 301 / 100 < dist b d) (hbe : 301 / 100 < dist b e)
    {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hb : b = α • a + γ • c)
    (hI : 0 < triple a c (cross a c)) (hc : l2 < dist b c) (ha : dist a b < h1) :
    ∃ b1 : Space, PB l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b1 c d e ∧
      (∃ α' γ' : ℝ, 0 < α' ∧ 0 < γ' ∧ b1 = α' • a + γ' • c) ∧ ‖b1‖ = ‖b‖ ∧
      l2 < dist b1 c ∧ dist b1 c < dist b c ∧ dist a b < dist a b1 ∧
      301 / 100 < dist b1 d ∧ 301 / 100 < dist b1 e := by
  obtain ⟨β, βc, β0, βn, βe⟩ := slide hα hγ hb hI
  have F1 : ∀ᶠ φ in 𝓝 (0 : ℝ), l2 < dist (β φ) c :=
    (βc.dist continuous_const).continuousAt.eventually
      (lt_mem_nhds (by show l2 < dist (β 0) c; rw [β0]; exact hc))
  have F2 : ∀ᶠ φ in 𝓝 (0 : ℝ), dist (β φ) a < h1 :=
    (βc.dist continuous_const).continuousAt.eventually
      (gt_mem_nhds (by show dist (β 0) a < h1; rw [β0, dist_comm]; exact ha))
  have F3 : ∀ᶠ φ in 𝓝 (0 : ℝ), 301 / 100 < dist (β φ) d :=
    (βc.dist continuous_const).continuousAt.eventually
      (lt_mem_nhds (by show 301 / 100 < dist (β 0) d; rw [β0]; exact hbd))
  have F4 : ∀ᶠ φ in 𝓝 (0 : ℝ), 301 / 100 < dist (β φ) e :=
    (βc.dist continuous_const).continuousAt.eventually
      (lt_mem_nhds (by show 301 / 100 < dist (β 0) e; rw [β0]; exact hbe))
  obtain ⟨φ, ⟨⟨α', γ', hα', hγ', hb1⟩, g1, g2⟩, f1, f2, f3, f4⟩ :=
    (βe.and ((F1.and (F2.and (F3.and F4))).filter_mono nhdsWithin_le_nhds)).exists
  have cab : dist b a = dist a b := dist_comm _ _
  have cab' : dist (β φ) a = dist a (β φ) := dist_comm _ _
  exact ⟨β φ, h.cone_replace hα' hγ' hb1 ⟨by rw [βn]; exact h.nb.1, by rw [βn]; exact h.nb.2⟩
    ⟨by linarith [h.eab.1], by linarith⟩ ⟨f1.le, by linarith [h.ebc.2]⟩ f3.le f4.le,
    ⟨α', γ', hα', hγ', hb1⟩, βn φ, f1, g1, by linarith, f3, f4⟩

/-- The straight node `b` turns towards `a`. -/
theorem pslide_cfg' (h : PB l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b c d e)
    (hbd : 301 / 100 < dist b d) (hbe : 301 / 100 < dist b e)
    {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hb : b = α • a + γ • c)
    (hI : 0 < triple a c (cross a c)) (hc : dist b c < h2) (ha : l1 < dist a b) :
    ∃ b1 : Space, PB l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b1 c d e ∧
      (∃ α' γ' : ℝ, 0 < α' ∧ 0 < γ' ∧ b1 = α' • a + γ' • c) ∧ ‖b1‖ = ‖b‖ ∧
      l1 < dist a b1 ∧ dist a b1 < dist a b ∧ dist b c < dist b1 c ∧
      301 / 100 < dist b1 d ∧ 301 / 100 < dist b1 e := by
  have hI' : 0 < triple c a (cross c a) := by rw [triple_cc a c]; exact hI
  obtain ⟨β, βc, β0, βn, βe⟩ :=
    slide hγ hα (show b = γ • c + α • a by rw [hb]; exact add_comm _ _) hI'
  have F1 : ∀ᶠ φ in 𝓝 (0 : ℝ), l1 < dist (β φ) a :=
    (βc.dist continuous_const).continuousAt.eventually
      (lt_mem_nhds (by show l1 < dist (β 0) a; rw [β0, dist_comm]; exact ha))
  have F2 : ∀ᶠ φ in 𝓝 (0 : ℝ), dist (β φ) c < h2 :=
    (βc.dist continuous_const).continuousAt.eventually
      (gt_mem_nhds (by show dist (β 0) c < h2; rw [β0]; exact hc))
  have F3 : ∀ᶠ φ in 𝓝 (0 : ℝ), 301 / 100 < dist (β φ) d :=
    (βc.dist continuous_const).continuousAt.eventually
      (lt_mem_nhds (by show 301 / 100 < dist (β 0) d; rw [β0]; exact hbd))
  have F4 : ∀ᶠ φ in 𝓝 (0 : ℝ), 301 / 100 < dist (β φ) e :=
    (βc.dist continuous_const).continuousAt.eventually
      (lt_mem_nhds (by show 301 / 100 < dist (β 0) e; rw [β0]; exact hbe))
  obtain ⟨φ, ⟨⟨γ', α', hγ', hα', hb1⟩, g1, g2⟩, f1, f2, f3, f4⟩ :=
    (βe.and ((F1.and (F2.and (F3.and F4))).filter_mono nhdsWithin_le_nhds)).exists
  have hb1' : β φ = α' • a + γ' • c := by rw [hb1]; exact add_comm _ _
  have cab : dist b a = dist a b := dist_comm _ _
  have cab' : dist (β φ) a = dist a (β φ) := dist_comm _ _
  exact ⟨β φ, h.cone_replace hα' hγ' hb1' ⟨by rw [βn]; exact h.nb.1, by rw [βn]; exact h.nb.2⟩
    ⟨by linarith, by linarith [h.eab.2]⟩ ⟨by linarith [h.ebc.1], f2.le⟩ f3.le f4.le,
    ⟨α', γ', hα', hγ', hb1'⟩, βn φ, by linarith, by linarith, g2, f3, f4⟩

/-- `ODXLSTC`, `IMJXPHR`: a straight node has norm `2`, or its edges have their least
lengths. -/
theorem pstraight_norm (h : PB l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b c d e)
    (hmin : PLe l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b c d e)
    (hbd : 301 / 100 < dist b d) (hbe : 301 / 100 < dist b e) {α γ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hb : b = α • a + γ • c) (hI : 0 < triple a c (cross a c))
    (L1 : l1 < h1) (L2 : l2 < h2) : ‖b‖ = 2 ∨ (dist a b = l1 ∧ dist b c = l2) := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hn0, hnt⟩ := hcon
  have hn : 2 < ‖b‖ := lt_of_le_of_ne h.nb.1 (Ne.symm hn0)
  have rad : ∀ {b1 : Space} {α' γ' : ℝ}, PB l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b1 c d e →
      0 < α' → 0 < γ' → b1 = α' • a + γ' • c → ‖b1‖ = ‖b‖ → 301 / 100 < dist b1 d →
      301 / 100 < dist b1 e → l1 < dist a b1 → l2 < dist b1 c → False := by
    intro b1 α' γ' q1 hα' hγ' hb1 n1 g4 g5 g1 g2
    have ht : tauP a b1 c d e = tauP a b c d e := by
      rw [tauP_cone d e hα' hγ' hb1 hI, tauP_cone d e hα hγ hb hI, n1]
    have hmin1 : PLe l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b1 c d e := fun a' b' c' d' e' q => by
      rw [ht]
      exact hmin _ _ _ _ _ q
    exact pradial q1 hmin1 g4 g5 (by rw [cone_dihV hα' hγ' hb1 hI]; exact pi_pos)
      (by rw [n1]; exact hn) g1 g2
  rcases eq_or_lt_of_le h.ebc.1 with e2 | e2
  · have e1 : l1 < dist a b := lt_of_le_of_ne h.eab.1 (fun e => hnt ⟨e.symm, e2.symm⟩)
    obtain ⟨b1, q1, ⟨α', γ', hα', hγ', hb1⟩, n1, g1, g2, g3, g4, g5⟩ :=
      pslide_cfg' h hbd hbe hα hγ hb hI (by linarith) e1
    exact rad q1 hα' hγ' hb1 n1 g4 g5 g1 (by linarith)
  · rcases eq_or_lt_of_le h.eab.2 with u1 | u1
    · exact rad h hα hγ hb rfl hbd hbe (by linarith) e2
    · obtain ⟨b1, q1, ⟨α', γ', hα', hγ', hb1⟩, n1, g1, g2, g3, g4, g5⟩ :=
        pslide_cfg h hbd hbe hα hγ hb hI e2 u1
      exact rad q1 hα' hγ' hb1 n1 g4 g5 (by linarith [h.eab.1]) g1

/-- `NUXCOEA`: at a straight node, one edge has its least length when the other has. -/
theorem pstraight_idx (h : PB l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b c d e)
    (hidx : PIdx l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b c d e)
    (hbd : 301 / 100 < dist b d) (hbe : 301 / 100 < dist b e) {α γ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hb : b = α • a + γ • c) (hI : 0 < triple a c (cross a c))
    (L1 : l1 < h1) (L2 : l2 < h2) : dist a b = l1 ↔ dist b c = l2 := by
  constructor
  · intro e1
    by_contra hne
    have e2 : l2 < dist b c := lt_of_le_of_ne h.ebc.1 (Ne.symm hne)
    obtain ⟨b1, q1, ⟨α', γ', hα', hγ', hb1⟩, n1, g1, g2, g3, g4, g5⟩ :=
      pslide_cfg h hbd hbe hα hγ hb hI e2 (by linarith)
    have ht : tauP a b1 c d e = tauP a b c d e := by
      rw [tauP_cone d e hα' hγ' hb1 hI, tauP_cone d e hα hγ hb hI, n1]
    have := hidx _ _ _ _ _ q1 ht
    unfold idxP at this
    rw [ite_one_eq e1, ite_one_ne hne, ite_one_ne (show ¬ dist a b1 = l1 by
      intro e; linarith), ite_one_ne (show ¬ dist b1 c = l2 from g1.ne')] at this
    omega
  · intro e2
    by_contra hne
    have e1 : l1 < dist a b := lt_of_le_of_ne h.eab.1 (Ne.symm hne)
    obtain ⟨b1, q1, ⟨α', γ', hα', hγ', hb1⟩, n1, g1, g2, g3, g4, g5⟩ :=
      pslide_cfg' h hbd hbe hα hγ hb hI (by linarith) e1
    have ht : tauP a b1 c d e = tauP a b c d e := by
      rw [tauP_cone d e hα' hγ' hb1 hI, tauP_cone d e hα hγ hb hI, n1]
    have := hidx _ _ _ _ _ q1 ht
    unfold idxP at this
    rw [ite_one_ne hne, ite_one_eq e2, ite_one_ne (show ¬ dist a b1 = l1 from g1.ne'),
      ite_one_ne (show ¬ dist b1 c = l2 by intro e; linarith)] at this
    omega

end

end Kepler.Sample
