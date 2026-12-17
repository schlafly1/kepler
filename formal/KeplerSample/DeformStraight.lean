/-
Sample port: quadrilaterals with a straight node (`local/VASYYAU.hl`, `local/JOTSWIX.hl`,
`SYNQIWN` of `local/OCBICBY.hl`, `quad_nonexist_849` of `local/BKOSSGE.hl`), not as in Flyspeck.

A node `b` between `a` and `c` is straight when `triple a b c = 0`.

* `diag_indep`: two opposite nodes are not on one line through the origin.
* `straight_cone`: a straight node is in the open cone on its two neighbours.  The other places
  in the plane are excluded by `four_point` and by the lengths (`no_opp`).
* `opp_not_straight`: when a node is straight, the opposite node is not.
* `tauQ_cone`: with a straight node `b`, `tauS` is `rho ‖b‖ * π` and a term without `b`.
* `slide`: a straight node turns in its plane towards a neighbour, keeping its norm.
* `obtuse_inner`: by the inequality `1117202051`, the angle at a node with an edge of length `2`
  and the other neighbour of norm `2` is obtuse (`SYNQIWN`).
* `no_quad_849`: by the inequality `8495326405`, there are no four points with edges
  `2.52, 2, 2, 2` and diagonals at least `3.01`.
-/
import KeplerSample.DeformRot
import KeplerSample.DeformQuad

namespace Kepler.Sample
open Set Function Real Filter Topology

local macro "cr" : tactic =>
  `(tactic| (simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, PiLp.neg_apply, smul_eq_mul]; ring))

theorem cross_self_triple (a c : Space) :
    triple a c (cross a c) = inner ℝ (cross a c) (cross a c) := by cr

theorem ann {v : Space} (h : 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 63 / 25) : v ∈ ballAnnulus :=
  mem_annulus h.1 (by rw [two_h0_eq']; exact h.2)

theorem ineq_up {a b p D : ℝ} (ha : 2 ≤ a ∧ a ≤ 63 / 25) (hb : 2 ≤ b ∧ b ≤ 63 / 25)
    (hD : 4 ≤ D) (e : D = a ^ 2 + b ^ 2 - 2 * p) : p < a * b := by
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ 13 / 25 - (a - b) by linarith [ha.2, hb.1])
    (show (0 : ℝ) ≤ 13 / 25 + (a - b) by linarith [ha.1, hb.2])]

theorem ineq_cs {a b p : ℝ} (hup : p < a * b)
    (hc : ¬ 0 < a ^ 2 * b ^ 2 - p * p) : p ≤ -(a * b) := by
  by_contra h
  have := mul_pos (show 0 < a * b - p by linarith) (show 0 < a * b + p by linarith)
  exact hc (by nlinarith)

theorem ineq_anti {a b Z zx zw : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hZ : 4 ≤ Z)
    (H1 : b * (Z + a ^ 2 - 2 * zx) ≤ b * (63 / 25) ^ 2)
    (H2 : a * (Z + b ^ 2 - 2 * zw) ≤ a * (63 / 25) ^ 2) (h0 : b * zx + a * zw = 0) : False := by
  have a0 : (0 : ℝ) ≤ a := by linarith
  have b0 : (0 : ℝ) ≤ b := by linarith
  have k1 := mul_nonneg a0 (sub_nonneg.2 hZ)
  have k2 := mul_nonneg b0 (sub_nonneg.2 hZ)
  have k3 := mul_nonneg b0 (mul_nonneg (sub_nonneg.2 ha) (show (0 : ℝ) ≤ a + 2 by linarith))
  have k4 := mul_nonneg a0 (mul_nonneg (sub_nonneg.2 hb) (show (0 : ℝ) ≤ b + 2 by linarith))
  nlinarith

/-- Two nodes with a common neighbour at distance at most `2.52` span a plane with the
origin. -/
theorem diag_indep {x w z : Space} (hx : 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 63 / 25)
    (hw : 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 63 / 25) (hz : 2 ≤ ‖z‖) (hzx : dist z x ≤ 63 / 25)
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
  have s1 : dist z x ^ 2 ≤ (63 / 25) ^ 2 := pow_le_pow_left₀ dist_nonneg hzx 2
  have s2 : dist z w ^ 2 ≤ (63 / 25) ^ 2 := pow_le_pow_left₀ dist_nonneg hzw 2
  rw [d2] at s1
  rw [d3] at s2
  exact ineq_anti hx.1 hw.1 Z4 (mul_le_mul_of_nonneg_left s1 (norm_nonneg _))
    (mul_le_mul_of_nonneg_left s2 (norm_nonneg _)) hzv

theorem ineq_opp {a g m X W p q : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ g) (hm : -(X * W) ≤ m)
    (nX : 2 ≤ X) (nW : 2 ≤ W ∧ W ≤ 63 / 25) (hp : p = -(a * X ^ 2 + g * m))
    (hq : q = -(a * m + g * W ^ 2)) (q0 : 1031 / 1250 ≤ q) (p0 : -(10601 / 20000) ≤ p) :
    False := by
  have h1 : a * (-m) ≤ a * (X * W) := mul_le_mul_of_nonneg_left (by linarith) ha
  have h2 : g * (-m) ≤ g * (X * W) := mul_le_mul_of_nonneg_left (by linarith) hg
  have hWD : 1031 / 1250 ≤ W * (a * X - g * W) := by
    rw [hq] at q0
    linarith
  have hXD : X * (a * X - g * W) ≤ 10601 / 20000 := by
    rw [hp] at p0
    linarith
  have hD : 0 < a * X - g * W := by
    by_contra h
    have := mul_nonneg (show (0 : ℝ) ≤ W by linarith [nW.1])
      (show (0 : ℝ) ≤ -(a * X - g * W) by linarith)
    linarith
  have k1 := mul_nonneg hD.le (sub_nonneg.2 nW.2)
  have k2 := mul_nonneg hD.le (sub_nonneg.2 nX)
  linarith

/-- A node is not opposite to the cone on two nodes near it. -/
theorem no_opp {x w u : Space} {a g : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ g) (hu : u = -(a • x + g • w))
    (nx : 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 63 / 25) (nw : 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 63 / 25) (nu : 2 ≤ ‖u‖)
    (hux : dist u x ≤ 301 / 100) (huw : dist u w ≤ 63 / 25) : False := by
  have exx : inner ℝ x x = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
  have eww : inner ℝ w w = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
  have euu : inner ℝ u u = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u
  have d1 := dist_sq_inner u x
  have d2 := dist_sq_inner u w
  rw [euu, exx] at d1
  rw [euu, eww] at d2
  have hm := (abs_le.1 (abs_real_inner_le_norm x w)).1
  have p : inner ℝ u x = -(a * ‖x‖ ^ 2 + g * inner ℝ x w) := by
    rw [hu, inner_neg_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, exx,
      real_inner_comm x w]
  have q : inner ℝ u w = -(a * inner ℝ x w + g * ‖w‖ ^ 2) := by
    rw [hu, inner_neg_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, eww]
  have U4 : 4 ≤ ‖u‖ ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) nu 2
    linarith
  have X4 : 4 ≤ ‖x‖ ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) nx.1 2
    linarith
  have W4 : 4 ≤ ‖w‖ ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) nw.1 2
    linarith
  have s1 : dist u x ^ 2 ≤ (301 / 100) ^ 2 := pow_le_pow_left₀ dist_nonneg hux 2
  have s2 : dist u w ^ 2 ≤ (63 / 25) ^ 2 := pow_le_pow_left₀ dist_nonneg huw 2
  exact ineq_opp ha hg hm nx.1 nw p q (by linarith) (by linarith)

/-- `straight`: a node whose triple product is zero is in the open cone on its neighbours. -/
theorem straight_cone {x u w : Space} (nx : 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 63 / 25)
    (nu : 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 63 / 25) (nw : 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 63 / 25)
    (hI : 0 < triple x w (cross x w)) (hT : triple x u w = 0)
    (hux : 2 ≤ dist u x ∧ dist u x ≤ 301 / 100) (huw : 2 ≤ dist u w ∧ dist u w ≤ 301 / 100)
    (hs : dist u x ≤ 63 / 25 ∨ dist u w ≤ 63 / 25) (hxw : 2 ≤ dist x w) :
    ∃ α γ : ℝ, 0 < α ∧ 0 < γ ∧ u = α • x + γ • w := by
  have E0 := tri_expand' hI.ne' u
  have z : triple x w u = 0 := by rw [triple_swap, hT, neg_zero]
  rw [z, zero_div, zero_smul, add_zero] at E0
  obtain ⟨α, γ, E⟩ : ∃ α γ : ℝ, u = α • x + γ • w := ⟨_, _, E0⟩
  have cxu : dist x u = dist u x := dist_comm _ _
  have cwu : dist w u = dist u w := dist_comm _ _
  have cwx : dist w x = dist x w := dist_comm _ _
  rcases le_or_gt α 0 with ha | ha <;> rcases le_or_gt γ 0 with hg | hg
  · rcases hs with hs | hs
    · exact (no_opp (a := -γ) (g := -α) (by linarith) (by linarith) (by rw [E]; module) nw nx
        nu.1 huw.2 hs).elim
    · exact (no_opp (a := -α) (g := -γ) (by linarith) (by linarith) (by rw [E]; module) nx nw
        nu.1 hux.2 hs).elim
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

theorem cone_triples {a b c : Space} (d : Space) {α γ : ℝ} (hb : b = α • a + γ • c) :
    triple b c d = α * triple c d a ∧ triple d a b = γ * triple c d a := by
  rw [hb]
  constructor <;> cr

/-- Two nodes in the open cone on two other nodes. -/
theorem two_cone {a b c d : Space} (na : 2 ≤ ‖a‖ ∧ ‖a‖ ≤ 63 / 25)
    (nb : 2 ≤ ‖b‖ ∧ ‖b‖ ≤ 63 / 25) (nc : 2 ≤ ‖c‖ ∧ ‖c‖ ≤ 63 / 25)
    (nd : 2 ≤ ‖d‖ ∧ ‖d‖ ≤ 63 / 25) {α γ p q : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hp : 0 < p)
    (hq : 0 < q) (hb : b = α • a + γ • c) (hd : d = p • a + q • c)
    (hab : dist a b ≤ 301 / 100) (hbc : dist b c ≤ 301 / 100) (hda : 2 ≤ dist d a)
    (hdc : 2 ≤ dist d c) (hdb : 2 ≤ dist d b) : False := by
  have hα0 : α ≠ 0 := hα.ne'
  have hγ0 : γ ≠ 0 := hγ.ne'
  rcases lt_trichotomy (α * q) (γ * p) with h | h | h
  · exact four_point (ann na) (ann nb) (ann nd) hda hdb (by norm_num; linarith)
      (div_pos (show 0 < γ * p - α * q by linarith) hγ) (div_pos hq hγ)
      (by rw [hd, hb]; match_scalars <;> field_simp; ring)
  · have e := ray_eq (ann nd) (ann nb) (fun _ => hdb) hα hp
      (by rw [hd, hb]; match_scalars <;> linarith)
    rw [e, dist_self] at hdb
    linarith
  · exact four_point (ann nb) (ann nc) (ann nd) hdb hdc (by norm_num; linarith)
      (div_pos hp hα) (div_pos (show 0 < α * q - γ * p by linarith) hα)
      (by rw [hd, hb]; match_scalars <;> field_simp; ring)

/-- When a node is straight, the opposite node is not. -/
theorem opp_not_straight {a b c d : Space} (na : 2 ≤ ‖a‖ ∧ ‖a‖ ≤ 63 / 25)
    (nb : 2 ≤ ‖b‖ ∧ ‖b‖ ≤ 63 / 25) (nc : 2 ≤ ‖c‖ ∧ ‖c‖ ≤ 63 / 25)
    (nd : 2 ≤ ‖d‖ ∧ ‖d‖ ≤ 63 / 25) {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hb : b = α • a + γ • c) (hI : 0 < triple a c (cross a c))
    (hab : dist a b ≤ 301 / 100) (hbc : dist b c ≤ 301 / 100)
    (hcd : 2 ≤ dist c d ∧ dist c d ≤ 301 / 100) (hda : 2 ≤ dist d a ∧ dist d a ≤ 301 / 100)
    (hs : dist c d ≤ 63 / 25 ∨ dist d a ≤ 63 / 25) (hac : 2 ≤ dist a c) (hbd : 2 ≤ dist b d) :
    triple c d a ≠ 0 := by
  intro h
  have hI' : 0 < triple c a (cross c a) := by
    have : triple c a (cross c a) = triple a c (cross a c) := by cr
    rw [this]
    exact hI
  have cdc : dist d c = dist c d := dist_comm _ _
  obtain ⟨q, p, hq, hp, hd⟩ := straight_cone nc nd na hI' h (by rw [cdc]; exact hcd) hda
    (by rw [cdc]; exact hs) (by rw [dist_comm]; exact hac)
  exact two_cone na nb nc nd hα hγ hp hq hb (by rw [hd]; exact add_comm _ _) hab hbc hda.1
    (by rw [cdc]; exact hcd.1) (by rw [dist_comm]; exact hbd)

/-! ### `tauS` with a straight node -/

theorem projA_lin (b x y : Space) (s t : ℝ) :
    projA b (s • x + t • y) = s • projA b x + t • projA b y := by
  unfold projA
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  module

theorem projA_self (b : Space) : projA b b = 0 := by
  unfold projA
  exact sub_self _

theorem dihV_scale {a b b' c : Space} {t : ℝ} (ht : 0 < t) (h : projA a b' = t • projA a b) :
    dihV 0 a b' c = dihV 0 a b c := by
  rw [dihV_proj, dihV_proj, h, real_inner_smul_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
    mul_assoc, mul_div_mul_left _ _ ht.ne']

theorem dihV_pi {b a c : Space} {κ : ℝ} (hκ : 0 < κ) (h : projA b c = (-κ) • projA b a)
    (hP : projA b a ≠ 0) : dihV 0 b c a = π := by
  have hn : ‖projA b a‖ ≠ 0 := norm_ne_zero_iff.2 hP
  have e : -κ * ‖projA b a‖ ^ 2 / (κ * ‖projA b a‖ * ‖projA b a‖) = -1 := by
    field_simp
  rw [dihV_proj, h, real_inner_smul_left, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hκ,
    real_inner_self_eq_norm_sq, e, Real.arccos_neg_one]

/-- `tauS` of a quadrilateral with a straight node. -/
theorem tauQ_cone {a b c : Space} (d : Space) {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hb : b = α • a + γ • c) (hI : 0 < triple a c (cross a c)) :
    tauQ a b c d = Flyspeck.rho ‖b‖ * π + (Flyspeck.rho ‖a‖ * dihV 0 a c d +
      Flyspeck.rho ‖c‖ * dihV 0 c d a + Flyspeck.rho ‖d‖ * dihV 0 d a c - (π + sol0) * 2) := by
  have e1 : dihV 0 a b d = dihV 0 a c d :=
    dihV_scale hγ (by rw [hb, projA_lin, projA_self, smul_zero, zero_add])
  have e2 : dihV 0 c d b = dihV 0 c d a := by
    rw [dihV_swap c d b, dihV_swap c d a]
    exact dihV_scale hα (by rw [hb, add_comm (α • a), projA_lin, projA_self, smul_zero, zero_add])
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
  have e3 : dihV 0 b c a = π := by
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
  unfold tauQ
  rw [tauS_quad4, e1, e2, e3]
  ring

/-- A straight node turns in its plane towards `c`, keeping its norm. -/
theorem slide {a b c : Space} {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hb : b = α • a + γ • c)
    (hI : 0 < triple a c (cross a c)) :
    ∃ β : ℝ → Space, Continuous β ∧ β 0 = b ∧ (∀ φ, ‖β φ‖ = ‖b‖) ∧
      ∀ᶠ φ in 𝓝[>] (0 : ℝ), (∃ α' γ' : ℝ, 0 < α' ∧ 0 < γ' ∧ β φ = α' • a + γ' • c) ∧
        dist (β φ) c < dist b c ∧ dist b a < dist (β φ) a := by
  have hnn : 0 < inner ℝ (cross a c) (cross a c) := by
    rw [← cross_self_triple]
    exact hI
  have hn : cross a c ≠ 0 := by
    intro h
    rw [h, inner_zero_left] at hnn
    exact lt_irrefl 0 hnn
  refine ⟨rotA (cross a c) b, rotA_continuous _ _, rotA_zero _ _, rotA_norm hn b, ?_⟩
  have t1 : triple (cross a c) b c = α * inner ℝ (cross a c) (cross a c) := by rw [hb]; cr
  have t2 : triple (cross a c) b a = -(γ * inner ℝ (cross a c) (cross a c)) := by rw [hb]; cr
  have E1 := rotA_gt hn (w := c) (u := b) (by rw [t1]; exact mul_pos hα hnn)
  have E2 := rotA_lt hn (w := a) (u := b) (by rw [t2]; linarith [mul_pos hγ hnn])
  have hform : ∀ φ : ℝ, rotA (cross a c) b φ =
      (α * cos φ - sin φ * ‖cross a c‖⁻¹ * inner ℝ b c) • a +
        (γ * cos φ + sin φ * ‖cross a c‖⁻¹ * inner ℝ a b) • c := by
    intro φ
    have z : inner ℝ b (cross a c) = 0 := by rw [hb]; cr
    have cx : cross (cross a c) b = inner ℝ a b • c - inner ℝ b c • a := by
      rw [hb]
      ext i
      fin_cases i <;> simp [cross_0, cross_1, cross_2, inner_coord] <;> ring
    unfold rotA
    rw [z, cx]
    obtain ⟨p, hp⟩ : ∃ p : ℝ, p = inner ℝ a b := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q : ℝ, q = inner ℝ b c := ⟨_, rfl⟩
    rw [← hp, ← hq, hb]
    module
  have C1 : ∀ᶠ φ in 𝓝 (0 : ℝ), 0 < α * cos φ - sin φ * ‖cross a c‖⁻¹ * inner ℝ b c :=
    (by fun_prop : Continuous fun φ : ℝ =>
      α * cos φ - sin φ * ‖cross a c‖⁻¹ * inner ℝ b c).continuousAt.eventually
      (lt_mem_nhds (by simpa using hα))
  have C2 : ∀ᶠ φ in 𝓝 (0 : ℝ), 0 < γ * cos φ + sin φ * ‖cross a c‖⁻¹ * inner ℝ a b :=
    (by fun_prop : Continuous fun φ : ℝ =>
      γ * cos φ + sin φ * ‖cross a c‖⁻¹ * inner ℝ a b).continuousAt.eventually
      (lt_mem_nhds (by simpa using hγ))
  filter_upwards [E1, E2, C1.filter_mono nhdsWithin_le_nhds,
    C2.filter_mono nhdsWithin_le_nhds] with φ e1 e2 c1 c2
  exact ⟨⟨_, _, c1, c2, hform φ⟩, rotA_dist_lt hn e1, rotA_dist_gt hn e2⟩

/-! ### Two inequalities -/

/-- `SYNQIWN`: the angle at `u` is obtuse, when an edge at `u` is `2` and the other neighbour
has norm `2`. -/
theorem obtuse_inner (tm : Flyspeck.P_main_nonlinear_terminal_v11) {u x w : Space}
    (hu : 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 63 / 25) (hx : ‖x‖ = 2) (hw : 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 63 / 25)
    (huw : dist u w = 2) (hux : 2 ≤ dist u x ∧ dist u x ≤ 63 / 25)
    (hxw : 301 / 100 ≤ dist x w) : inner ℝ (cross u w) (cross u x) < 0 := by
  have key := tm.i1117202051 ‖u‖ ‖w‖ ‖x‖ (301 / 100) (dist u x) (dist u w)
  simp only [Flyspeck.ineq, Flyspeck.delta4_y, Flyspeck.y_of_x,
    Flyspeck.Derive.delta_x4_eq] at key
  have k := key hu hw ⟨hx.ge, hx.le⟩ ⟨le_rfl, le_rfl⟩ hux ⟨huw.ge, huw.le⟩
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

/-- `quad_nonexist_849`. -/
theorem no_quad_849 (tm : Flyspeck.P_main_nonlinear_terminal_v11) {a b c d : Space}
    (hab : dist a b = 63 / 25) (hbc : dist b c = 2) (hcd : dist c d = 2) (hda : dist d a = 2)
    (hac : 301 / 100 ≤ dist a c ∧ dist a c ≤ 6) (hbd : 301 / 100 ≤ dist b d ∧ dist b d ≤ 6) :
    False := by
  have key := tm.i8495326405 (dist a d) (dist c d) (dist b d) (dist c b) (dist a b) (dist a c)
  simp only [Flyspeck.ineq, Flyspeck.delta_y, Flyspeck.Derive.delta_x_eq] at key
  rw [two_h0_eq] at key
  have cad : dist a d = dist d a := dist_comm _ _
  have ccb : dist c b = dist b c := dist_comm _ _
  have k := key ⟨by rw [cad, hda], by rw [cad, hda]⟩ ⟨hcd.ge, hcd.le⟩ hbd
    ⟨by rw [ccb, hbc], by rw [ccb, hbc]⟩ ⟨hab.ge, hab.le⟩ hac
  have e := delta_x_triple (a - d) (c - d) (b - d)
  rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, dist_sub_right, dist_sub_right,
    dist_sub_right] at e
  simp only [sq] at e
  rw [e] at k
  nlinarith [mul_self_nonneg (triple (a - d) (c - d) (b - d))]

end Kepler.Sample
