/-
Sample port: hexagons as six points, for the deformations of a minimizing hexagon
(`local/hexagons.hl`), not as in Flyspeck.

* `hex6`, `tauH`: the sequence of period 6 of six points and its `tauS`.
* `HB a b c d e f`: six points of the annulus with edges in `[2, 2.52]`, diagonals at least
  `2.52` and the triple products of an edge with another node not negative; `HB.rot`, and
  `HB.poly : PolyCond 6`.
* `HB.ace`: the triple product of the nodes `a`, `c`, `e` is not negative (the products of it
  with five triple products of `HB` are not negative, by the three term relations; when the five
  are zero, the six points are in a plane, or there is a contradiction).
* `HB.cone`: a node whose triple product is zero is in the open cone on its neighbours.
* `HB.slice`: the hexagon cut along the diagonal `(a, c)`, when `b` is not straight.
* `HLe`, `idxH`, `HIdx`, `HDiag`: a minimizer, its index, and diagonals longer than `3.01`.
-/
import KeplerSample.Hijqaha

namespace Kepler.Sample
open Set Function Real Filter Topology

local macro "cr" : tactic =>
  `(tactic| (simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, PiLp.neg_apply, smul_eq_mul]; ring))

/-- The sequence of period 6 of six points. -/
def hex6 (x y z t u v : Space) (i : ℕ) : Space :=
  if i % 6 = 0 then x else if i % 6 = 1 then y else if i % 6 = 2 then z
  else if i % 6 = 3 then t else if i % 6 = 4 then u else v

theorem hex6_periodic (x y z t u v : Space) : periodic (hex6 x y z t u v) 6 := by
  intro i
  simp [hex6, Nat.add_mod_right]

theorem tauS_six {vv : ℕ → Space} (hper : periodic vv 6) :
    tauS 6 vv = Flyspeck.rho ‖vv 0‖ * dihV 0 (vv 0) (vv 1) (vv 5) +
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
  unfold tauS
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, rhoFun_eq]
  norm_num
  rw [p6, p7, p8, p9, p10]

/-- `tauS` of six points. -/
noncomputable def tauH (a b c d e f : Space) : ℝ := tauS 6 (hex6 a b c d e f)

theorem tauH_eq (a b c d e f : Space) :
    tauH a b c d e f = Flyspeck.rho ‖a‖ * dihV 0 a b f + Flyspeck.rho ‖b‖ * dihV 0 b c a +
      Flyspeck.rho ‖c‖ * dihV 0 c d b + Flyspeck.rho ‖d‖ * dihV 0 d e c +
      Flyspeck.rho ‖e‖ * dihV 0 e f d + Flyspeck.rho ‖f‖ * dihV 0 f a e - (π + sol0) * 4 := by
  unfold tauH
  rw [tauS_six (hex6_periodic a b c d e f)]
  simp [hex6]

theorem tauH_rot (a b c d e f : Space) : tauH a b c d e f = tauH b c d e f a := by
  rw [tauH_eq, tauH_eq]
  ring

/-- A hexagon with edges in `[2, 2.52]` and diagonals at least `2.52`. -/
structure HB (a b c d e f : Space) : Prop where
  na : 2 ≤ ‖a‖ ∧ ‖a‖ ≤ 63 / 25
  nb : 2 ≤ ‖b‖ ∧ ‖b‖ ≤ 63 / 25
  nc : 2 ≤ ‖c‖ ∧ ‖c‖ ≤ 63 / 25
  nd : 2 ≤ ‖d‖ ∧ ‖d‖ ≤ 63 / 25
  ne : 2 ≤ ‖e‖ ∧ ‖e‖ ≤ 63 / 25
  nf : 2 ≤ ‖f‖ ∧ ‖f‖ ≤ 63 / 25
  eab : 2 ≤ dist a b ∧ dist a b ≤ 63 / 25
  ebc : 2 ≤ dist b c ∧ dist b c ≤ 63 / 25
  ecd : 2 ≤ dist c d ∧ dist c d ≤ 63 / 25
  ede : 2 ≤ dist d e ∧ dist d e ≤ 63 / 25
  eef : 2 ≤ dist e f ∧ dist e f ≤ 63 / 25
  efa : 2 ≤ dist f a ∧ dist f a ≤ 63 / 25
  dac : 63 / 25 ≤ dist a c
  dbd : 63 / 25 ≤ dist b d
  dce : 63 / 25 ≤ dist c e
  ddf : 63 / 25 ≤ dist d f
  dea : 63 / 25 ≤ dist e a
  dfb : 63 / 25 ≤ dist f b
  dad : 63 / 25 ≤ dist a d
  dbe : 63 / 25 ≤ dist b e
  dcf : 63 / 25 ≤ dist c f
  tb : 0 ≤ triple a b c
  tc : 0 ≤ triple b c d
  td : 0 ≤ triple c d e
  te : 0 ≤ triple d e f
  tf : 0 ≤ triple e f a
  ta : 0 ≤ triple f a b
  pa : 0 ≤ triple a b d
  pb : 0 ≤ triple b c e
  pc : 0 ≤ triple c d f
  pd : 0 ≤ triple d e a
  pe : 0 ≤ triple e f b
  pf : 0 ≤ triple f a c
  qa : 0 ≤ triple a b e
  qb : 0 ≤ triple b c f
  qc : 0 ≤ triple c d a
  qd : 0 ≤ triple d e b
  qe : 0 ≤ triple e f c
  qf : 0 ≤ triple f a d

section
variable {a b c d e f : Space}

theorem HB.rot (h : HB a b c d e f) : HB b c d e f a where
  na := h.nb
  nb := h.nc
  nc := h.nd
  nd := h.ne
  ne := h.nf
  nf := h.na
  eab := h.ebc
  ebc := h.ecd
  ecd := h.ede
  ede := h.eef
  eef := h.efa
  efa := h.eab
  dac := h.dbd
  dbd := h.dce
  dce := h.ddf
  ddf := h.dea
  dea := h.dfb
  dfb := h.dac
  dad := h.dbe
  dbe := h.dcf
  dcf := by rw [dist_comm]; exact h.dad
  tb := h.tc
  tc := h.td
  td := h.te
  te := h.tf
  tf := h.ta
  ta := h.tb
  pa := h.pb
  pb := h.pc
  pc := h.pd
  pd := h.pe
  pe := h.pf
  pf := h.pa
  qa := h.qb
  qb := h.qc
  qc := h.qd
  qd := h.qe
  qe := h.qf
  qf := h.qa

/-- The six points are a polygon. -/
theorem HB.poly (h : HB a b c d e f) : PolyCond 6 (hex6 a b c d e f) := by
  have c1 : dist b a = dist a b := dist_comm _ _
  have c2 : dist c b = dist b c := dist_comm _ _
  have c3 : dist d c = dist c d := dist_comm _ _
  have c4 : dist e d = dist d e := dist_comm _ _
  have c5 : dist f e = dist e f := dist_comm _ _
  have c6 : dist a f = dist f a := dist_comm _ _
  have c7 : dist c a = dist a c := dist_comm _ _
  have c8 : dist d b = dist b d := dist_comm _ _
  have c9 : dist e c = dist c e := dist_comm _ _
  have c10 : dist f d = dist d f := dist_comm _ _
  have c11 : dist a e = dist e a := dist_comm _ _
  have c12 : dist b f = dist f b := dist_comm _ _
  have c13 : dist d a = dist a d := dist_comm _ _
  have c14 : dist e b = dist b e := dist_comm _ _
  have c15 : dist f c = dist c f := dist_comm _ _
  have r1 : triple a b f = triple f a b := by cr
  have r2 : triple b c a = triple a b c := by cr
  have r3 : triple c d b = triple b c d := by cr
  have r4 : triple d e c = triple c d e := by cr
  have r5 : triple e f d = triple d e f := by cr
  have r6 : triple f a e = triple e f a := by cr
  obtain ⟨g1l, g1u⟩ := h.eab
  obtain ⟨g2l, g2u⟩ := h.ebc
  obtain ⟨g3l, g3u⟩ := h.ecd
  obtain ⟨g4l, g4u⟩ := h.ede
  obtain ⟨g5l, g5u⟩ := h.eef
  obtain ⟨g6l, g6u⟩ := h.efa
  have w1 := h.dac
  have w2 := h.dbd
  have w3 := h.dce
  have w4 := h.ddf
  have w5 := h.dea
  have w6 := h.dfb
  have w7 := h.dad
  have w8 := h.dbe
  have w9 := h.dcf
  have w10 := h.tb
  have w11 := h.tc
  have w12 := h.td
  have w13 := h.te
  have w14 := h.tf
  have w15 := h.ta
  have w16 := h.pa
  have w17 := h.pb
  have w18 := h.pc
  have w19 := h.pd
  have w20 := h.pe
  have w21 := h.pf
  have w22 := h.qa
  have w23 := h.qb
  have w24 := h.qc
  have w25 := h.qd
  have w26 := h.qe
  have w27 := h.qf
  have hm : ∀ i : ℕ, i % 6 = 0 ∨ i % 6 = 1 ∨ i % 6 = 2 ∨ i % 6 = 3 ∨ i % 6 = 4 ∨ i % 6 = 5 :=
    fun i => by omega
  refine ⟨hex6_periodic a b c d e f, ?_, ?_, ?_, ?_⟩
  · intro i
    unfold hex6
    split_ifs
    · exact ann h.na
    · exact ann h.nb
    · exact ann h.nc
    · exact ann h.nd
    · exact ann h.ne
    · exact ann h.nf
  · intro i j hij
    rcases hm i with hi | hi | hi | hi | hi | hi <;>
      rcases hm j with hj | hj | hj | hj | hj | hj <;>
      first
      | (exfalso; omega)
      | (simp only [hex6, hi, hj]; norm_num; linarith)
  · intro i
    rcases hm i with hi | hi | hi | hi | hi | hi
    · have hi' : (i + 1) % 6 = 1 := by omega
      simp only [hex6, hi, hi']; norm_num; linarith
    · have hi' : (i + 1) % 6 = 2 := by omega
      simp only [hex6, hi, hi']; norm_num; linarith
    · have hi' : (i + 1) % 6 = 3 := by omega
      simp only [hex6, hi, hi']; norm_num; linarith
    · have hi' : (i + 1) % 6 = 4 := by omega
      simp only [hex6, hi, hi']; norm_num; linarith
    · have hi' : (i + 1) % 6 = 5 := by omega
      simp only [hex6, hi, hi']; norm_num; linarith
    · have hi' : (i + 1) % 6 = 0 := by omega
      simp only [hex6, hi, hi']; norm_num; linarith
  · intro i j
    rcases hm i with hi | hi | hi | hi | hi | hi
    · have hi' : (i + 1) % 6 = 1 := by omega
      rcases hm j with hj | hj | hj | hj | hj | hj <;>
        simp only [hex6, hi, hi', hj] <;> norm_num [triple_self_13, triple_self_23] <;> linarith
    · have hi' : (i + 1) % 6 = 2 := by omega
      rcases hm j with hj | hj | hj | hj | hj | hj <;>
        simp only [hex6, hi, hi', hj] <;> norm_num [triple_self_13, triple_self_23] <;> linarith
    · have hi' : (i + 1) % 6 = 3 := by omega
      rcases hm j with hj | hj | hj | hj | hj | hj <;>
        simp only [hex6, hi, hi', hj] <;> norm_num [triple_self_13, triple_self_23] <;> linarith
    · have hi' : (i + 1) % 6 = 4 := by omega
      rcases hm j with hj | hj | hj | hj | hj | hj <;>
        simp only [hex6, hi, hi', hj] <;> norm_num [triple_self_13, triple_self_23] <;> linarith
    · have hi' : (i + 1) % 6 = 5 := by omega
      rcases hm j with hj | hj | hj | hj | hj | hj <;>
        simp only [hex6, hi, hi', hj] <;> norm_num [triple_self_13, triple_self_23] <;> linarith
    · have hi' : (i + 1) % 6 = 0 := by omega
      rcases hm j with hj | hj | hj | hj | hj | hj <;>
        simp only [hex6, hi, hi', hj] <;> norm_num [triple_self_13, triple_self_23] <;> linarith

theorem HB.iab (h : HB a b c d e f) : 0 < triple a b (cross a b) :=
  diag_indep2 h.na h.nb h.nb.1 (by rw [dist_comm]; linarith [h.eab.2])
    (by rw [dist_self]; norm_num) (by linarith [h.eab.1])

theorem HB.iac (h : HB a b c d e f) : 0 < triple a c (cross a c) :=
  diag_indep2 h.na h.nc h.nb.1 (by rw [dist_comm]; linarith [h.eab.2])
    (by linarith [h.ebc.2]) (by linarith [h.dac])

/-- A node whose triple product is zero is in the open cone on its neighbours. -/
theorem HB.cone (h : HB a b c d e f) (hT : triple a b c = 0) :
    ∃ α γ : ℝ, 0 < α ∧ 0 < γ ∧ b = α • a + γ • c :=
  straight_cone h.na h.nb h.nc h.iac hT
    ⟨by rw [dist_comm]; exact h.eab.1, by rw [dist_comm]; linarith [h.eab.2]⟩
    ⟨h.ebc.1, by linarith [h.ebc.2]⟩ (Or.inr h.ebc.2) (by linarith [h.dac])

end

/-- Two points of the annulus on a ray from the origin are near. -/
theorem ray_false {x y : Space} {t : ℝ} (hx : 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 63 / 25)
    (hy : 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 63 / 25) (ht : 0 ≤ t) (hxy : y = t • x) (hd : 2 ≤ dist x y) :
    False := by
  have ny : ‖y‖ = t * ‖x‖ := by rw [hxy, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  have e : dist x y = |1 - t| * ‖x‖ := by
    rw [dist_eq_norm, hxy]
    have : x - t • x = (1 - t) • x := by module
    rw [this, norm_smul, Real.norm_eq_abs]
  rw [e] at hd
  rcases abs_cases (1 - t) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] at hd <;> nlinarith

section
variable {a b c d e f : Space}

/-! ### The triple product of the nodes `a`, `c`, `e` -/

theorem HB.ace_aux (h : HB a b c d e f) (hneg : triple a c e < 0) : triple f a b = 0 := by
  by_contra hne
  have ta : 0 < triple f a b := lt_of_le_of_ne h.ta (Ne.symm hne)
  have I1 : triple a c e * triple a b d =
      triple a b c * triple d e a + triple a b e * triple c d a := by cr
  have I2 : triple a c e * triple f a d =
      triple c d a * triple e f a + triple f a c * triple d e a := by cr
  have pa0 : triple a b d = 0 := by
    refine le_antisymm ?_ h.pa
    by_contra hc
    have := mul_neg_of_neg_of_pos hneg (not_le.1 hc)
    have := mul_nonneg h.tb h.pd
    have := mul_nonneg h.qa h.qc
    linarith
  have qf0 : triple f a d = 0 := by
    refine le_antisymm ?_ h.qf
    by_contra hc
    have := mul_neg_of_neg_of_pos hneg (not_le.1 hc)
    have := mul_nonneg h.qc h.tf
    have := mul_nonneg h.pf h.pd
    linarith
  obtain ⟨α, β, hd⟩ := span_of_triple h.iab pa0
  have k1 : triple f a (α • a + β • b) = β * triple f a b := by cr
  rw [hd, k1] at qf0
  have hβ : β = 0 := by
    rcases mul_eq_zero.1 qf0 with h0 | h0
    · exact h0
    · exact absurd h0 ta.ne'
  have k2 : triple c (α • a + (0 : ℝ) • b) e = -(α * triple a c e) := by cr
  have td := h.td
  rw [hd, hβ, k2] at td
  have hα : 0 ≤ α := by
    by_contra hc
    have := mul_pos_of_neg_of_neg (not_le.1 hc) hneg
    linarith
  exact ray_false h.na h.nd hα (by rw [hd, hβ]; module) (by linarith [h.dad])

/-- The triple product of the nodes `a`, `c`, `e` is not negative. -/
theorem HB.ace (h : HB a b c d e f) : 0 ≤ triple a c e := by
  by_contra hcon
  have hneg := not_le.1 hcon
  have ta0 := h.ace_aux hneg
  have tc0 : triple b c d = 0 :=
    h.rot.rot.ace_aux (by rw [show triple c e a = triple a c e by cr]; exact hneg)
  have te0 : triple d e f = 0 :=
    h.rot.rot.rot.rot.ace_aux (by rw [show triple e a c = triple a c e by cr]; exact hneg)
  obtain ⟨l1, m1, hl1, hm1, ha⟩ := h.rot.rot.rot.rot.rot.cone ta0
  obtain ⟨l2, m2, hl2, hm2, hc⟩ := h.rot.cone tc0
  obtain ⟨l3, m3, hl3, hm3, he⟩ := h.rot.rot.rot.cone te0
  have key : triple (l1 • f + m1 • b) (l2 • b + m2 • d) (l3 • d + m3 • f) =
      (l1 * l2 * l3 + m1 * m2 * m3) * triple b d f := by cr
  have hn2 : triple (l1 • f + m1 • b) (l2 • b + m2 • d) (l3 • d + m3 • f) < 0 := by
    rw [← ha, ← hc, ← he]
    exact hneg
  rw [key] at hn2
  have hpos : 0 < l1 * l2 * l3 + m1 * m2 * m3 := by positivity
  have hbdf : triple b d f < 0 := by
    by_contra hx
    have := mul_nonneg hpos.le (not_lt.1 hx)
    linarith
  have tb0 : triple a b c = 0 := h.rot.ace_aux hbdf
  have td0 : triple c d e = 0 :=
    h.rot.rot.rot.ace_aux (by rw [show triple d f b = triple b d f by cr]; exact hbdf)
  obtain ⟨l5, m5, hl5, hm5, hd⟩ := h.rot.rot.cone td0
  have z1 : triple a c b = 0 := by rw [show triple a c b = -triple a b c by cr, tb0, neg_zero]
  have k2 : ∀ x y : Space, triple a (l2 • x + m2 • y) (l2 • x + m2 • y) = 0 := fun x y => by cr
  have k3 : ∀ y : Space, triple a (l2 • b + m2 • y) y = l2 * triple a b y := fun y => by cr
  have k4 : ∀ y : Space, triple a (l2 • b + m2 • y) b = -(m2 * triple a b y) := fun y => by cr
  have z2 : triple a b d = 0 := by
    have e1 := k4 d
    rw [← hc, z1] at e1
    have : m2 * triple a b d = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hm2.ne'
    · exact h0
  have z3 : triple a c d = 0 := by
    have e1 := k3 d
    rw [← hc, z2, mul_zero] at e1
    exact e1
  have k5 : ∀ y : Space, triple a c (l5 • c + m5 • y) = m5 * triple a c y := fun y => by cr
  have e2 := k5 e
  rw [← hd, z3] at e2
  rcases mul_eq_zero.1 e2.symm with h0 | h0
  · exact hm5.ne' h0
  · linarith

/-- The triple product of the nodes `b`, `d`, `f` is not negative. -/
theorem HB.bdf (h : HB a b c d e f) : 0 ≤ triple b d f := h.rot.ace

/-- The triple product of three nodes in cyclic order is not negative. -/
theorem HB.cyc (h : HB a b c d e f) : Cyc 6 (hex6 a b c d e f) := by
  have Fabc : 0 ≤ triple a b c := h.tb
  have Fbca : 0 ≤ triple b c a := by
    rw [show triple b c a = triple a b c by cr]; exact h.tb
  have Fcab : 0 ≤ triple c a b := by
    rw [show triple c a b = triple a b c by cr]; exact h.tb
  have Fabd : 0 ≤ triple a b d := h.pa
  have Fbda : 0 ≤ triple b d a := by
    rw [show triple b d a = triple a b d by cr]; exact h.pa
  have Fdab : 0 ≤ triple d a b := by
    rw [show triple d a b = triple a b d by cr]; exact h.pa
  have Fabe : 0 ≤ triple a b e := h.qa
  have Fbea : 0 ≤ triple b e a := by
    rw [show triple b e a = triple a b e by cr]; exact h.qa
  have Feab : 0 ≤ triple e a b := by
    rw [show triple e a b = triple a b e by cr]; exact h.qa
  have Fabf : 0 ≤ triple a b f := by
    rw [show triple a b f = triple f a b by cr]; exact h.ta
  have Fbfa : 0 ≤ triple b f a := by
    rw [show triple b f a = triple f a b by cr]; exact h.ta
  have Ffab : 0 ≤ triple f a b := h.ta
  have Facd : 0 ≤ triple a c d := by
    rw [show triple a c d = triple c d a by cr]; exact h.qc
  have Fcda : 0 ≤ triple c d a := h.qc
  have Fdac : 0 ≤ triple d a c := by
    rw [show triple d a c = triple c d a by cr]; exact h.qc
  have Face : 0 ≤ triple a c e := h.ace
  have Fcea : 0 ≤ triple c e a := by
    rw [show triple c e a = triple a c e by cr]; exact h.ace
  have Feac : 0 ≤ triple e a c := by
    rw [show triple e a c = triple a c e by cr]; exact h.ace
  have Facf : 0 ≤ triple a c f := by
    rw [show triple a c f = triple f a c by cr]; exact h.pf
  have Fcfa : 0 ≤ triple c f a := by
    rw [show triple c f a = triple f a c by cr]; exact h.pf
  have Ffac : 0 ≤ triple f a c := h.pf
  have Fade : 0 ≤ triple a d e := by
    rw [show triple a d e = triple d e a by cr]; exact h.pd
  have Fdea : 0 ≤ triple d e a := h.pd
  have Fead : 0 ≤ triple e a d := by
    rw [show triple e a d = triple d e a by cr]; exact h.pd
  have Fadf : 0 ≤ triple a d f := by
    rw [show triple a d f = triple f a d by cr]; exact h.qf
  have Fdfa : 0 ≤ triple d f a := by
    rw [show triple d f a = triple f a d by cr]; exact h.qf
  have Ffad : 0 ≤ triple f a d := h.qf
  have Faef : 0 ≤ triple a e f := by
    rw [show triple a e f = triple e f a by cr]; exact h.tf
  have Fefa : 0 ≤ triple e f a := h.tf
  have Ffae : 0 ≤ triple f a e := by
    rw [show triple f a e = triple e f a by cr]; exact h.tf
  have Fbcd : 0 ≤ triple b c d := h.tc
  have Fcdb : 0 ≤ triple c d b := by
    rw [show triple c d b = triple b c d by cr]; exact h.tc
  have Fdbc : 0 ≤ triple d b c := by
    rw [show triple d b c = triple b c d by cr]; exact h.tc
  have Fbce : 0 ≤ triple b c e := h.pb
  have Fceb : 0 ≤ triple c e b := by
    rw [show triple c e b = triple b c e by cr]; exact h.pb
  have Febc : 0 ≤ triple e b c := by
    rw [show triple e b c = triple b c e by cr]; exact h.pb
  have Fbcf : 0 ≤ triple b c f := h.qb
  have Fcfb : 0 ≤ triple c f b := by
    rw [show triple c f b = triple b c f by cr]; exact h.qb
  have Ffbc : 0 ≤ triple f b c := by
    rw [show triple f b c = triple b c f by cr]; exact h.qb
  have Fbde : 0 ≤ triple b d e := by
    rw [show triple b d e = triple d e b by cr]; exact h.qd
  have Fdeb : 0 ≤ triple d e b := h.qd
  have Febd : 0 ≤ triple e b d := by
    rw [show triple e b d = triple d e b by cr]; exact h.qd
  have Fbdf : 0 ≤ triple b d f := h.bdf
  have Fdfb : 0 ≤ triple d f b := by
    rw [show triple d f b = triple b d f by cr]; exact h.bdf
  have Ffbd : 0 ≤ triple f b d := by
    rw [show triple f b d = triple b d f by cr]; exact h.bdf
  have Fbef : 0 ≤ triple b e f := by
    rw [show triple b e f = triple e f b by cr]; exact h.pe
  have Fefb : 0 ≤ triple e f b := h.pe
  have Ffbe : 0 ≤ triple f b e := by
    rw [show triple f b e = triple e f b by cr]; exact h.pe
  have Fcde : 0 ≤ triple c d e := h.td
  have Fdec : 0 ≤ triple d e c := by
    rw [show triple d e c = triple c d e by cr]; exact h.td
  have Fecd : 0 ≤ triple e c d := by
    rw [show triple e c d = triple c d e by cr]; exact h.td
  have Fcdf : 0 ≤ triple c d f := h.pc
  have Fdfc : 0 ≤ triple d f c := by
    rw [show triple d f c = triple c d f by cr]; exact h.pc
  have Ffcd : 0 ≤ triple f c d := by
    rw [show triple f c d = triple c d f by cr]; exact h.pc
  have Fcef : 0 ≤ triple c e f := by
    rw [show triple c e f = triple e f c by cr]; exact h.qe
  have Fefc : 0 ≤ triple e f c := h.qe
  have Ffce : 0 ≤ triple f c e := by
    rw [show triple f c e = triple e f c by cr]; exact h.qe
  have Fdef : 0 ≤ triple d e f := h.te
  have Fefd : 0 ≤ triple e f d := by
    rw [show triple e f d = triple d e f by cr]; exact h.te
  have Ffde : 0 ≤ triple f d e := by
    rw [show triple f d e = triple d e f by cr]; exact h.te
  have hm : ∀ i : ℕ, i % 6 = 0 ∨ i % 6 = 1 ∨ i % 6 = 2 ∨ i % 6 = 3 ∨ i % 6 = 4 ∨ i % 6 = 5 :=
    fun i => by omega
  intro i j k hij hjk hki
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt hij
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hjk
  have hs : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases hm i with hi | hi | hi | hi | hi | hi
  · rcases hs with rfl | rfl | rfl | rfl
    · have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
      rcases ht with rfl | rfl | rfl | rfl
      · have hj : (i + 0 + 1) % 6 = 1 := by omega
        have hk : (i + 0 + 1 + 0 + 1) % 6 = 2 := by omega
        simpa [hex6, hi, hj, hk] using Fabc
      · have hj : (i + 0 + 1) % 6 = 1 := by omega
        have hk : (i + 0 + 1 + 1 + 1) % 6 = 3 := by omega
        simpa [hex6, hi, hj, hk] using Fabd
      · have hj : (i + 0 + 1) % 6 = 1 := by omega
        have hk : (i + 0 + 1 + 2 + 1) % 6 = 4 := by omega
        simpa [hex6, hi, hj, hk] using Fabe
      · have hj : (i + 0 + 1) % 6 = 1 := by omega
        have hk : (i + 0 + 1 + 3 + 1) % 6 = 5 := by omega
        simpa [hex6, hi, hj, hk] using Fabf
    · have ht : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      rcases ht with rfl | rfl | rfl
      · have hj : (i + 1 + 1) % 6 = 2 := by omega
        have hk : (i + 1 + 1 + 0 + 1) % 6 = 3 := by omega
        simpa [hex6, hi, hj, hk] using Facd
      · have hj : (i + 1 + 1) % 6 = 2 := by omega
        have hk : (i + 1 + 1 + 1 + 1) % 6 = 4 := by omega
        simpa [hex6, hi, hj, hk] using Face
      · have hj : (i + 1 + 1) % 6 = 2 := by omega
        have hk : (i + 1 + 1 + 2 + 1) % 6 = 5 := by omega
        simpa [hex6, hi, hj, hk] using Facf
    · have ht : t = 0 ∨ t = 1 := by omega
      rcases ht with rfl | rfl
      · have hj : (i + 2 + 1) % 6 = 3 := by omega
        have hk : (i + 2 + 1 + 0 + 1) % 6 = 4 := by omega
        simpa [hex6, hi, hj, hk] using Fade
      · have hj : (i + 2 + 1) % 6 = 3 := by omega
        have hk : (i + 2 + 1 + 1 + 1) % 6 = 5 := by omega
        simpa [hex6, hi, hj, hk] using Fadf
    · have ht : t = 0 := by omega
      subst ht
      have hj : (i + 3 + 1) % 6 = 4 := by omega
      have hk : (i + 3 + 1 + 0 + 1) % 6 = 5 := by omega
      simpa [hex6, hi, hj, hk] using Faef
  · rcases hs with rfl | rfl | rfl | rfl
    · have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
      rcases ht with rfl | rfl | rfl | rfl
      · have hj : (i + 0 + 1) % 6 = 2 := by omega
        have hk : (i + 0 + 1 + 0 + 1) % 6 = 3 := by omega
        simpa [hex6, hi, hj, hk] using Fbcd
      · have hj : (i + 0 + 1) % 6 = 2 := by omega
        have hk : (i + 0 + 1 + 1 + 1) % 6 = 4 := by omega
        simpa [hex6, hi, hj, hk] using Fbce
      · have hj : (i + 0 + 1) % 6 = 2 := by omega
        have hk : (i + 0 + 1 + 2 + 1) % 6 = 5 := by omega
        simpa [hex6, hi, hj, hk] using Fbcf
      · have hj : (i + 0 + 1) % 6 = 2 := by omega
        have hk : (i + 0 + 1 + 3 + 1) % 6 = 0 := by omega
        simpa [hex6, hi, hj, hk] using Fbca
    · have ht : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      rcases ht with rfl | rfl | rfl
      · have hj : (i + 1 + 1) % 6 = 3 := by omega
        have hk : (i + 1 + 1 + 0 + 1) % 6 = 4 := by omega
        simpa [hex6, hi, hj, hk] using Fbde
      · have hj : (i + 1 + 1) % 6 = 3 := by omega
        have hk : (i + 1 + 1 + 1 + 1) % 6 = 5 := by omega
        simpa [hex6, hi, hj, hk] using Fbdf
      · have hj : (i + 1 + 1) % 6 = 3 := by omega
        have hk : (i + 1 + 1 + 2 + 1) % 6 = 0 := by omega
        simpa [hex6, hi, hj, hk] using Fbda
    · have ht : t = 0 ∨ t = 1 := by omega
      rcases ht with rfl | rfl
      · have hj : (i + 2 + 1) % 6 = 4 := by omega
        have hk : (i + 2 + 1 + 0 + 1) % 6 = 5 := by omega
        simpa [hex6, hi, hj, hk] using Fbef
      · have hj : (i + 2 + 1) % 6 = 4 := by omega
        have hk : (i + 2 + 1 + 1 + 1) % 6 = 0 := by omega
        simpa [hex6, hi, hj, hk] using Fbea
    · have ht : t = 0 := by omega
      subst ht
      have hj : (i + 3 + 1) % 6 = 5 := by omega
      have hk : (i + 3 + 1 + 0 + 1) % 6 = 0 := by omega
      simpa [hex6, hi, hj, hk] using Fbfa
  · rcases hs with rfl | rfl | rfl | rfl
    · have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
      rcases ht with rfl | rfl | rfl | rfl
      · have hj : (i + 0 + 1) % 6 = 3 := by omega
        have hk : (i + 0 + 1 + 0 + 1) % 6 = 4 := by omega
        simpa [hex6, hi, hj, hk] using Fcde
      · have hj : (i + 0 + 1) % 6 = 3 := by omega
        have hk : (i + 0 + 1 + 1 + 1) % 6 = 5 := by omega
        simpa [hex6, hi, hj, hk] using Fcdf
      · have hj : (i + 0 + 1) % 6 = 3 := by omega
        have hk : (i + 0 + 1 + 2 + 1) % 6 = 0 := by omega
        simpa [hex6, hi, hj, hk] using Fcda
      · have hj : (i + 0 + 1) % 6 = 3 := by omega
        have hk : (i + 0 + 1 + 3 + 1) % 6 = 1 := by omega
        simpa [hex6, hi, hj, hk] using Fcdb
    · have ht : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      rcases ht with rfl | rfl | rfl
      · have hj : (i + 1 + 1) % 6 = 4 := by omega
        have hk : (i + 1 + 1 + 0 + 1) % 6 = 5 := by omega
        simpa [hex6, hi, hj, hk] using Fcef
      · have hj : (i + 1 + 1) % 6 = 4 := by omega
        have hk : (i + 1 + 1 + 1 + 1) % 6 = 0 := by omega
        simpa [hex6, hi, hj, hk] using Fcea
      · have hj : (i + 1 + 1) % 6 = 4 := by omega
        have hk : (i + 1 + 1 + 2 + 1) % 6 = 1 := by omega
        simpa [hex6, hi, hj, hk] using Fceb
    · have ht : t = 0 ∨ t = 1 := by omega
      rcases ht with rfl | rfl
      · have hj : (i + 2 + 1) % 6 = 5 := by omega
        have hk : (i + 2 + 1 + 0 + 1) % 6 = 0 := by omega
        simpa [hex6, hi, hj, hk] using Fcfa
      · have hj : (i + 2 + 1) % 6 = 5 := by omega
        have hk : (i + 2 + 1 + 1 + 1) % 6 = 1 := by omega
        simpa [hex6, hi, hj, hk] using Fcfb
    · have ht : t = 0 := by omega
      subst ht
      have hj : (i + 3 + 1) % 6 = 0 := by omega
      have hk : (i + 3 + 1 + 0 + 1) % 6 = 1 := by omega
      simpa [hex6, hi, hj, hk] using Fcab
  · rcases hs with rfl | rfl | rfl | rfl
    · have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
      rcases ht with rfl | rfl | rfl | rfl
      · have hj : (i + 0 + 1) % 6 = 4 := by omega
        have hk : (i + 0 + 1 + 0 + 1) % 6 = 5 := by omega
        simpa [hex6, hi, hj, hk] using Fdef
      · have hj : (i + 0 + 1) % 6 = 4 := by omega
        have hk : (i + 0 + 1 + 1 + 1) % 6 = 0 := by omega
        simpa [hex6, hi, hj, hk] using Fdea
      · have hj : (i + 0 + 1) % 6 = 4 := by omega
        have hk : (i + 0 + 1 + 2 + 1) % 6 = 1 := by omega
        simpa [hex6, hi, hj, hk] using Fdeb
      · have hj : (i + 0 + 1) % 6 = 4 := by omega
        have hk : (i + 0 + 1 + 3 + 1) % 6 = 2 := by omega
        simpa [hex6, hi, hj, hk] using Fdec
    · have ht : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      rcases ht with rfl | rfl | rfl
      · have hj : (i + 1 + 1) % 6 = 5 := by omega
        have hk : (i + 1 + 1 + 0 + 1) % 6 = 0 := by omega
        simpa [hex6, hi, hj, hk] using Fdfa
      · have hj : (i + 1 + 1) % 6 = 5 := by omega
        have hk : (i + 1 + 1 + 1 + 1) % 6 = 1 := by omega
        simpa [hex6, hi, hj, hk] using Fdfb
      · have hj : (i + 1 + 1) % 6 = 5 := by omega
        have hk : (i + 1 + 1 + 2 + 1) % 6 = 2 := by omega
        simpa [hex6, hi, hj, hk] using Fdfc
    · have ht : t = 0 ∨ t = 1 := by omega
      rcases ht with rfl | rfl
      · have hj : (i + 2 + 1) % 6 = 0 := by omega
        have hk : (i + 2 + 1 + 0 + 1) % 6 = 1 := by omega
        simpa [hex6, hi, hj, hk] using Fdab
      · have hj : (i + 2 + 1) % 6 = 0 := by omega
        have hk : (i + 2 + 1 + 1 + 1) % 6 = 2 := by omega
        simpa [hex6, hi, hj, hk] using Fdac
    · have ht : t = 0 := by omega
      subst ht
      have hj : (i + 3 + 1) % 6 = 1 := by omega
      have hk : (i + 3 + 1 + 0 + 1) % 6 = 2 := by omega
      simpa [hex6, hi, hj, hk] using Fdbc
  · rcases hs with rfl | rfl | rfl | rfl
    · have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
      rcases ht with rfl | rfl | rfl | rfl
      · have hj : (i + 0 + 1) % 6 = 5 := by omega
        have hk : (i + 0 + 1 + 0 + 1) % 6 = 0 := by omega
        simpa [hex6, hi, hj, hk] using Fefa
      · have hj : (i + 0 + 1) % 6 = 5 := by omega
        have hk : (i + 0 + 1 + 1 + 1) % 6 = 1 := by omega
        simpa [hex6, hi, hj, hk] using Fefb
      · have hj : (i + 0 + 1) % 6 = 5 := by omega
        have hk : (i + 0 + 1 + 2 + 1) % 6 = 2 := by omega
        simpa [hex6, hi, hj, hk] using Fefc
      · have hj : (i + 0 + 1) % 6 = 5 := by omega
        have hk : (i + 0 + 1 + 3 + 1) % 6 = 3 := by omega
        simpa [hex6, hi, hj, hk] using Fefd
    · have ht : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      rcases ht with rfl | rfl | rfl
      · have hj : (i + 1 + 1) % 6 = 0 := by omega
        have hk : (i + 1 + 1 + 0 + 1) % 6 = 1 := by omega
        simpa [hex6, hi, hj, hk] using Feab
      · have hj : (i + 1 + 1) % 6 = 0 := by omega
        have hk : (i + 1 + 1 + 1 + 1) % 6 = 2 := by omega
        simpa [hex6, hi, hj, hk] using Feac
      · have hj : (i + 1 + 1) % 6 = 0 := by omega
        have hk : (i + 1 + 1 + 2 + 1) % 6 = 3 := by omega
        simpa [hex6, hi, hj, hk] using Fead
    · have ht : t = 0 ∨ t = 1 := by omega
      rcases ht with rfl | rfl
      · have hj : (i + 2 + 1) % 6 = 1 := by omega
        have hk : (i + 2 + 1 + 0 + 1) % 6 = 2 := by omega
        simpa [hex6, hi, hj, hk] using Febc
      · have hj : (i + 2 + 1) % 6 = 1 := by omega
        have hk : (i + 2 + 1 + 1 + 1) % 6 = 3 := by omega
        simpa [hex6, hi, hj, hk] using Febd
    · have ht : t = 0 := by omega
      subst ht
      have hj : (i + 3 + 1) % 6 = 2 := by omega
      have hk : (i + 3 + 1 + 0 + 1) % 6 = 3 := by omega
      simpa [hex6, hi, hj, hk] using Fecd
  · rcases hs with rfl | rfl | rfl | rfl
    · have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
      rcases ht with rfl | rfl | rfl | rfl
      · have hj : (i + 0 + 1) % 6 = 0 := by omega
        have hk : (i + 0 + 1 + 0 + 1) % 6 = 1 := by omega
        simpa [hex6, hi, hj, hk] using Ffab
      · have hj : (i + 0 + 1) % 6 = 0 := by omega
        have hk : (i + 0 + 1 + 1 + 1) % 6 = 2 := by omega
        simpa [hex6, hi, hj, hk] using Ffac
      · have hj : (i + 0 + 1) % 6 = 0 := by omega
        have hk : (i + 0 + 1 + 2 + 1) % 6 = 3 := by omega
        simpa [hex6, hi, hj, hk] using Ffad
      · have hj : (i + 0 + 1) % 6 = 0 := by omega
        have hk : (i + 0 + 1 + 3 + 1) % 6 = 4 := by omega
        simpa [hex6, hi, hj, hk] using Ffae
    · have ht : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      rcases ht with rfl | rfl | rfl
      · have hj : (i + 1 + 1) % 6 = 1 := by omega
        have hk : (i + 1 + 1 + 0 + 1) % 6 = 2 := by omega
        simpa [hex6, hi, hj, hk] using Ffbc
      · have hj : (i + 1 + 1) % 6 = 1 := by omega
        have hk : (i + 1 + 1 + 1 + 1) % 6 = 3 := by omega
        simpa [hex6, hi, hj, hk] using Ffbd
      · have hj : (i + 1 + 1) % 6 = 1 := by omega
        have hk : (i + 1 + 1 + 2 + 1) % 6 = 4 := by omega
        simpa [hex6, hi, hj, hk] using Ffbe
    · have ht : t = 0 ∨ t = 1 := by omega
      rcases ht with rfl | rfl
      · have hj : (i + 2 + 1) % 6 = 2 := by omega
        have hk : (i + 2 + 1 + 0 + 1) % 6 = 3 := by omega
        simpa [hex6, hi, hj, hk] using Ffcd
      · have hj : (i + 2 + 1) % 6 = 2 := by omega
        have hk : (i + 2 + 1 + 1 + 1) % 6 = 4 := by omega
        simpa [hex6, hi, hj, hk] using Ffce
    · have ht : t = 0 := by omega
      subst ht
      have hj : (i + 3 + 1) % 6 = 3 := by omega
      have hk : (i + 3 + 1 + 0 + 1) % 6 = 4 := by omega
      simpa [hex6, hi, hj, hk] using Ffde

/-! ### The cuts of the hexagon -/

/-- The hexagon cut along the diagonal `(a, c)`. -/
theorem HB.slice (h : HB a b c d e f) : tauH a b c d e f = tau3 a b c + tauP a c d e f := by
  have hP := h.poly
  have hper := hP.1
  have hc := polyCond_convex (by norm_num) hP
  have hinj := poly_inj hP
  have hz : ¬ Collinear ℝ {0, a, c} := not_collinear_of_triple h.iac.ne'
  have hz' : ¬ Collinear ℝ {0, c, a} := nc_swap hz
  have N0 := node_split (k := 6) (by norm_num) hper hinj hc 0 2 (by simpa [hex6] using hz)
  have N2 := node_split (k := 6) (by norm_num) hper hinj hc 2 0 (by simpa [hex6] using hz')
  have N0' : dihV 0 a b f = dihV 0 a b c + dihV 0 a c f := by simpa [hex6] using N0
  have N2' : dihV 0 c d b = dihV 0 c d a + dihV 0 c a b := by simpa [hex6] using N2
  rw [tauH_eq, tauP_eq, N0', N2']
  unfold tau3
  ring

/-- The hexagon cut along the diagonal `(a, d)`. -/
theorem HB.slice3 (h : HB a b c d e f) (hz : ¬ Collinear ℝ {0, a, d}) :
    tauH a b c d e f = tauQ a d e f + tauQ d a b c := by
  have hP := h.poly
  have hper := hP.1
  have hc := polyCond_convex (by norm_num) hP
  have hinj := poly_inj hP
  have hz' : ¬ Collinear ℝ {0, d, a} := nc_swap hz
  have N0 := node_split (k := 6) (by norm_num) hper hinj hc 0 3 (by simpa [hex6] using hz)
  have N3 := node_split (k := 6) (by norm_num) hper hinj hc 3 0 (by simpa [hex6] using hz')
  have N0' : dihV 0 a b f = dihV 0 a b d + dihV 0 a d f := by simpa [hex6] using N0
  have N3' : dihV 0 d e c = dihV 0 d e a + dihV 0 d a c := by simpa [hex6] using N3
  unfold tauQ
  rw [tauH_eq, tauS_quad4, tauS_quad4, N0', N3']
  ring

end

/-! ### Minimizers -/

/-- `tauS` is least at the hexagon. -/
def HLe (a b c d e f : Space) : Prop :=
  ∀ a' b' c' d' e' f', HB a' b' c' d' e' f' → tauH a b c d e f ≤ tauH a' b' c' d' e' f'

open Classical in
/-- The number of edges of length `2`. -/
noncomputable def idxH (a b c d e f : Space) : ℕ :=
  (if dist a b = 2 then 1 else 0) + (if dist b c = 2 then 1 else 0) +
    (if dist c d = 2 then 1 else 0) + (if dist d e = 2 then 1 else 0) +
    (if dist e f = 2 then 1 else 0) + (if dist f a = 2 then 1 else 0)

/-- The number of edges of length `2` is least. -/
def HIdx (a b c d e f : Space) : Prop :=
  ∀ a' b' c' d' e' f', HB a' b' c' d' e' f' → tauH a' b' c' d' e' f' = tauH a b c d e f →
    idxH a b c d e f ≤ idxH a' b' c' d' e' f'

/-- The diagonals are longer than `3.01`. -/
def HDiag (a b c d e f : Space) : Prop :=
  301 / 100 < dist a c ∧ 301 / 100 < dist b d ∧ 301 / 100 < dist c e ∧ 301 / 100 < dist d f ∧
    301 / 100 < dist e a ∧ 301 / 100 < dist f b ∧ 301 / 100 < dist a d ∧ 301 / 100 < dist b e ∧
    301 / 100 < dist c f

section
variable {a b c d e f : Space}

theorem HLe.rot (m : HLe a b c d e f) : HLe b c d e f a := by
  intro a' b' c' d' e' f' h'
  have := m _ _ _ _ _ _ h'.rot.rot.rot.rot.rot
  rw [tauH_rot a b c d e f, tauH_rot f' a' b' c' d' e'] at this
  exact this

theorem idxH_rot (a b c d e f : Space) : idxH b c d e f a = idxH a b c d e f := by
  unfold idxH
  ring

theorem HIdx.rot (m : HIdx a b c d e f) : HIdx b c d e f a := by
  intro a' b' c' d' e' f' h' e0
  have := m _ _ _ _ _ _ h'.rot.rot.rot.rot.rot
    (by rw [tauH_rot f' a' b' c' d' e', e0, ← tauH_rot a b c d e f])
  rw [idxH_rot a b c d e f, idxH_rot f' a' b' c' d' e']
  exact this

theorem HDiag.rot (D : HDiag a b c d e f) : HDiag b c d e f a :=
  ⟨D.2.1, D.2.2.1, D.2.2.2.1, D.2.2.2.2.1, D.2.2.2.2.2.1, D.1,
    D.2.2.2.2.2.2.2.1, D.2.2.2.2.2.2.2.2, by rw [dist_comm]; exact D.2.2.2.2.2.2.1⟩

end

end Kepler.Sample
