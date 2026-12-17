/-
Sample port: the radial motion of a node and a straight node of a minimizing hexagon (`ODXLSTC`,
`IMJXPHR`, `NUXCOEA` of `local/hexagons.hl`), not as in Flyspeck.

* `hradial`: a node with both edges longer than `2` has norm `2`.
* `HB.cone_replace`, `tauH_cone`, `hslide_cfg`, `hslide_cfg'`: a straight node slides on the cone
  of its neighbours and `tauS` does not change.
* `hstraight_norm`: a straight node has norm `2`, or its edges are `2`.
* `hstraight_idx`: at a straight node, one edge is `2` when the other is.
-/
import KeplerSample.HexMove

namespace Kepler.Sample
open Set Function Real Filter Topology

local macro "cr" : tactic =>
  `(tactic| (simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, PiLp.neg_apply, smul_eq_mul]; ring))

section
variable {a b c d e f : Space}

/-! ### The radial motion -/

/-- `ODXLSTC`: the node `b` moves towards the origin. -/
theorem hradial (h : HB a b c d e f) (hmin : HLe a b c d e f)
    (hbd : 301 / 100 < dist b d) (hbe : 301 / 100 < dist b e) (hbf : 301 / 100 < dist f b)
    (hD : 0 < dihV 0 b c a) (hn : 2 < ‖b‖) (hab : 2 < dist a b) (hbc : 2 < dist b c) :
    False := by
  have c1 : Continuous fun t : ℝ => dist a (t • b) := by fun_prop
  have c2 : Continuous fun t : ℝ => dist (t • b) c := by fun_prop
  have c3 : Continuous fun t : ℝ => dist (t • b) d := by fun_prop
  have c3' : Continuous fun t : ℝ => dist (t • b) e := by fun_prop
  have c3'' : Continuous fun t : ℝ => dist f (t • b) := by fun_prop
  have c4 : Continuous fun t : ℝ => t * ‖b‖ := by fun_prop
  have E1 : ∀ᶠ t in 𝓝 (1 : ℝ), 2 < dist a (t • b) :=
    c1.continuousAt.eventually (lt_mem_nhds (by simpa using hab))
  have E2 : ∀ᶠ t in 𝓝 (1 : ℝ), 2 < dist (t • b) c :=
    c2.continuousAt.eventually (lt_mem_nhds (by simpa using hbc))
  have E3 : ∀ᶠ t in 𝓝 (1 : ℝ), 301 / 100 < dist (t • b) d :=
    c3.continuousAt.eventually (lt_mem_nhds (by simpa using hbd))
  have E3' : ∀ᶠ t in 𝓝 (1 : ℝ), 301 / 100 < dist (t • b) e :=
    c3'.continuousAt.eventually (lt_mem_nhds (by simpa using hbe))
  have E3'' : ∀ᶠ t in 𝓝 (1 : ℝ), 301 / 100 < dist f (t • b) :=
    c3''.continuousAt.eventually (lt_mem_nhds (by simpa using hbf))
  have E4 : ∀ᶠ t in 𝓝 (1 : ℝ), 2 < t * ‖b‖ :=
    c4.continuousAt.eventually (lt_mem_nhds (by simpa using hn))
  have E5 : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo (3 / 5 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  obtain ⟨t, ⟨e1, e2, e3, e3', e3'', e4⟩, ht⟩ :=
    (((E1.and (E2.and (E3.and (E3'.and (E3''.and E4))))).filter_mono nhdsWithin_le_nhds).and
      E5).exists
  have t0 : 0 < t := by linarith [ht.1]
  have nt : ‖t • b‖ = t * ‖b‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos t0]
  have s1 : dist a (t • b) ≤ dist a b :=
    shrink_dist ht.1.le ht.2.le h.na.2 h.nb.1 h.eab.1
  have s2 : dist (t • b) c ≤ dist b c := by
    rw [dist_comm (t • b), dist_comm b]
    exact shrink_dist ht.1.le ht.2.le h.nc.2 h.nb.1 (by rw [dist_comm]; exact h.ebc.1)
  have b0 : 0 < ‖b‖ := by linarith
  have nlt : t * ‖b‖ < ‖b‖ := by nlinarith [ht.2]
  have h' : HB a (t • b) c d e f :=
    { h with
      nb := ⟨by rw [nt]; exact e4.le, by rw [nt]; linarith [h.nb.2]⟩
      eab := ⟨e1.le, by linarith [h.eab.2]⟩
      ebc := ⟨e2.le, by linarith [h.ebc.2]⟩
      dbd := by linarith
      dfb := by linarith
      dbe := by linarith
      tb := by
        rw [show triple a (t • b) c = t * triple a b c by cr]; exact mul_nonneg t0.le h.tb
      tc := by
        rw [show triple (t • b) c d = t * triple b c d by cr]; exact mul_nonneg t0.le h.tc
      ta := by
        rw [show triple f a (t • b) = t * triple f a b by cr]; exact mul_nonneg t0.le h.ta
      pa := by
        rw [show triple a (t • b) d = t * triple a b d by cr]; exact mul_nonneg t0.le h.pa
      pb := by
        rw [show triple (t • b) c e = t * triple b c e by cr]; exact mul_nonneg t0.le h.pb
      pe := by
        rw [show triple e f (t • b) = t * triple e f b by cr]; exact mul_nonneg t0.le h.pe
      qa := by
        rw [show triple a (t • b) e = t * triple a b e by cr]; exact mul_nonneg t0.le h.qa
      qb := by
        rw [show triple (t • b) c f = t * triple b c f by cr]; exact mul_nonneg t0.le h.qb
      qd := by
        rw [show triple d e (t • b) = t * triple d e b by cr]; exact mul_nonneg t0.le h.qd }
  have hm := hmin _ _ _ _ _ _ h'
  have d1 : dihV 0 a (t • b) f = dihV 0 a b f := dihV_scale t0 (projA_smul a b t)
  have d2 : dihV 0 c d (t • b) = dihV 0 c d b := by
    rw [dihV_swap c d (t • b), dihV_swap c d b]
    exact dihV_scale t0 (projA_smul c b t)
  rw [tauH_eq, tauH_eq, d1, d2, dihV_apex_smul b c a t0, nt] at hm
  have := mul_pos (sub_pos.2 (rho_lt nlt)) hD
  nlinarith

/-! ### A straight node -/

/-- The straight node `b` is replaced by another point of the open cone on `a`, `c`. -/
theorem HB.cone_replace (h : HB a b c d e f) {b' : Space}
    {α' γ' : ℝ} (hα' : 0 < α') (hγ' : 0 < γ') (hb' : b' = α' • a + γ' • c)
    (nb' : 2 ≤ ‖b'‖ ∧ ‖b'‖ ≤ 63 / 25) (eab' : 2 ≤ dist a b' ∧ dist a b' ≤ 63 / 25)
    (ebc' : 2 ≤ dist b' c ∧ dist b' c ≤ 63 / 25) (dbd' : 63 / 25 ≤ dist b' d)
    (dbe' : 63 / 25 ≤ dist b' e) (dfb' : 63 / 25 ≤ dist f b') : HB a b' c d e f := by
  have t1 : triple a b' c = 0 := by rw [hb']; cr
  have t2 : triple b' c d = α' * triple c d a := by rw [hb']; cr
  have t3 : triple f a b' = γ' * triple f a c := by rw [hb']; cr
  have t4 : triple a b' d = γ' * triple c d a := by rw [hb']; cr
  have t5 : triple b' c e = α' * triple a c e := by rw [hb']; cr
  have t6 : triple e f b' = α' * triple e f a + γ' * triple e f c := by rw [hb']; cr
  have t7 : triple a b' e = γ' * triple a c e := by rw [hb']; cr
  have t8 : triple b' c f = α' * triple f a c := by rw [hb']; cr
  have t9 : triple d e b' = α' * triple d e a + γ' * triple c d e := by rw [hb']; cr
  exact
    { h with
      nb := nb'
      eab := eab'
      ebc := ebc'
      dbd := dbd'
      dfb := dfb'
      dbe := dbe'
      tb := t1.ge
      tc := by rw [t2]; exact mul_nonneg hα'.le h.qc
      ta := by rw [t3]; exact mul_nonneg hγ'.le h.pf
      pa := by rw [t4]; exact mul_nonneg hγ'.le h.qc
      pb := by rw [t5]; exact mul_nonneg hα'.le h.ace
      pe := by rw [t6]; exact add_nonneg (mul_nonneg hα'.le h.tf) (mul_nonneg hγ'.le h.qe)
      qa := by rw [t7]; exact mul_nonneg hγ'.le h.ace
      qb := by rw [t8]; exact mul_nonneg hα'.le h.pf
      qd := by rw [t9]; exact add_nonneg (mul_nonneg hα'.le h.pd) (mul_nonneg hγ'.le h.td) }

/-- `tauS` of a hexagon with a straight node. -/
theorem tauH_cone {a b c : Space} (d e f : Space) {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hb : b = α • a + γ • c) (hI : 0 < triple a c (cross a c)) :
    tauH a b c d e f = Flyspeck.rho ‖b‖ * π + (Flyspeck.rho ‖a‖ * dihV 0 a c f +
      Flyspeck.rho ‖c‖ * dihV 0 c d a + Flyspeck.rho ‖d‖ * dihV 0 d e c +
      Flyspeck.rho ‖e‖ * dihV 0 e f d + Flyspeck.rho ‖f‖ * dihV 0 f a e - (π + sol0) * 4) := by
  have e1 : dihV 0 a b f = dihV 0 a c f :=
    dihV_scale hγ (by rw [hb, projA_lin, projA_self, smul_zero, zero_add])
  have e2 : dihV 0 c d b = dihV 0 c d a := by
    rw [dihV_swap c d b, dihV_swap c d a]
    exact dihV_scale hα (by rw [hb, add_comm (α • a), projA_lin, projA_self, smul_zero, zero_add])
  rw [tauH_eq, e1, e2, cone_dihV hα hγ hb hI]
  ring

/-- The straight node `b` turns towards `c`. -/
theorem hslide_cfg (h : HB a b c d e f)
    (hbd : 301 / 100 < dist b d) (hbe : 301 / 100 < dist b e) (hbf : 301 / 100 < dist f b)
    {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hb : b = α • a + γ • c)
    (hI : 0 < triple a c (cross a c)) (hc : 2 < dist b c) (ha : dist a b < 63 / 25) :
    ∃ b1 : Space, HB a b1 c d e f ∧
      (∃ α' γ' : ℝ, 0 < α' ∧ 0 < γ' ∧ b1 = α' • a + γ' • c) ∧ ‖b1‖ = ‖b‖ ∧
      2 < dist b1 c ∧ dist b1 c < dist b c ∧ dist a b < dist a b1 ∧
      301 / 100 < dist b1 d ∧ 301 / 100 < dist b1 e ∧ 301 / 100 < dist f b1 := by
  obtain ⟨β, βc, β0, βn, βe⟩ := slide hα hγ hb hI
  have F1 : ∀ᶠ φ in 𝓝 (0 : ℝ), 2 < dist (β φ) c :=
    (βc.dist continuous_const).continuousAt.eventually
      (lt_mem_nhds (by show 2 < dist (β 0) c; rw [β0]; exact hc))
  have F2 : ∀ᶠ φ in 𝓝 (0 : ℝ), dist (β φ) a < 63 / 25 :=
    (βc.dist continuous_const).continuousAt.eventually
      (gt_mem_nhds (by show dist (β 0) a < 63 / 25; rw [β0, dist_comm]; exact ha))
  have F3 : ∀ᶠ φ in 𝓝 (0 : ℝ), 301 / 100 < dist (β φ) d :=
    (βc.dist continuous_const).continuousAt.eventually
      (lt_mem_nhds (by show 301 / 100 < dist (β 0) d; rw [β0]; exact hbd))
  have F4 : ∀ᶠ φ in 𝓝 (0 : ℝ), 301 / 100 < dist (β φ) e :=
    (βc.dist continuous_const).continuousAt.eventually
      (lt_mem_nhds (by show 301 / 100 < dist (β 0) e; rw [β0]; exact hbe))
  have F5 : ∀ᶠ φ in 𝓝 (0 : ℝ), 301 / 100 < dist (β φ) f :=
    (βc.dist continuous_const).continuousAt.eventually
      (lt_mem_nhds (by show 301 / 100 < dist (β 0) f; rw [β0, dist_comm]; exact hbf))
  obtain ⟨φ, ⟨⟨α', γ', hα', hγ', hb1⟩, g1, g2⟩, f1, f2, f3, f4, f5⟩ :=
    (βe.and ((F1.and (F2.and (F3.and (F4.and F5)))).filter_mono nhdsWithin_le_nhds)).exists
  have cab : dist b a = dist a b := dist_comm _ _
  have cab' : dist (β φ) a = dist a (β φ) := dist_comm _ _
  have cf : dist (β φ) f = dist f (β φ) := dist_comm _ _
  exact ⟨β φ, h.cone_replace hα' hγ' hb1 ⟨by rw [βn]; exact h.nb.1, by rw [βn]; exact h.nb.2⟩
    ⟨by linarith [h.eab.1], by linarith⟩ ⟨f1.le, by linarith [h.ebc.2]⟩ (by linarith)
    (by linarith) (by linarith),
    ⟨α', γ', hα', hγ', hb1⟩, βn φ, f1, g1, by linarith, f3, f4, by linarith⟩

/-- The straight node `b` turns towards `a`. -/
theorem hslide_cfg' (h : HB a b c d e f)
    (hbd : 301 / 100 < dist b d) (hbe : 301 / 100 < dist b e) (hbf : 301 / 100 < dist f b)
    {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hb : b = α • a + γ • c)
    (hI : 0 < triple a c (cross a c)) (hc : dist b c < 63 / 25) (ha : 2 < dist a b) :
    ∃ b1 : Space, HB a b1 c d e f ∧
      (∃ α' γ' : ℝ, 0 < α' ∧ 0 < γ' ∧ b1 = α' • a + γ' • c) ∧ ‖b1‖ = ‖b‖ ∧
      2 < dist a b1 ∧ dist a b1 < dist a b ∧ dist b c < dist b1 c ∧
      301 / 100 < dist b1 d ∧ 301 / 100 < dist b1 e ∧ 301 / 100 < dist f b1 := by
  have hI' : 0 < triple c a (cross c a) := by rw [triple_cc a c]; exact hI
  obtain ⟨β, βc, β0, βn, βe⟩ :=
    slide hγ hα (show b = γ • c + α • a by rw [hb]; exact add_comm _ _) hI'
  have F1 : ∀ᶠ φ in 𝓝 (0 : ℝ), 2 < dist (β φ) a :=
    (βc.dist continuous_const).continuousAt.eventually
      (lt_mem_nhds (by show 2 < dist (β 0) a; rw [β0, dist_comm]; exact ha))
  have F2 : ∀ᶠ φ in 𝓝 (0 : ℝ), dist (β φ) c < 63 / 25 :=
    (βc.dist continuous_const).continuousAt.eventually
      (gt_mem_nhds (by show dist (β 0) c < 63 / 25; rw [β0]; exact hc))
  have F3 : ∀ᶠ φ in 𝓝 (0 : ℝ), 301 / 100 < dist (β φ) d :=
    (βc.dist continuous_const).continuousAt.eventually
      (lt_mem_nhds (by show 301 / 100 < dist (β 0) d; rw [β0]; exact hbd))
  have F4 : ∀ᶠ φ in 𝓝 (0 : ℝ), 301 / 100 < dist (β φ) e :=
    (βc.dist continuous_const).continuousAt.eventually
      (lt_mem_nhds (by show 301 / 100 < dist (β 0) e; rw [β0]; exact hbe))
  have F5 : ∀ᶠ φ in 𝓝 (0 : ℝ), 301 / 100 < dist (β φ) f :=
    (βc.dist continuous_const).continuousAt.eventually
      (lt_mem_nhds (by show 301 / 100 < dist (β 0) f; rw [β0, dist_comm]; exact hbf))
  obtain ⟨φ, ⟨⟨γ', α', hγ', hα', hb1⟩, g1, g2⟩, f1, f2, f3, f4, f5⟩ :=
    (βe.and ((F1.and (F2.and (F3.and (F4.and F5)))).filter_mono nhdsWithin_le_nhds)).exists
  have hb1' : β φ = α' • a + γ' • c := by rw [hb1]; exact add_comm _ _
  have cab : dist b a = dist a b := dist_comm _ _
  have cab' : dist (β φ) a = dist a (β φ) := dist_comm _ _
  have cf : dist (β φ) f = dist f (β φ) := dist_comm _ _
  exact ⟨β φ, h.cone_replace hα' hγ' hb1' ⟨by rw [βn]; exact h.nb.1, by rw [βn]; exact h.nb.2⟩
    ⟨by linarith, by linarith [h.eab.2]⟩ ⟨by linarith [h.ebc.1], f2.le⟩ (by linarith)
    (by linarith) (by linarith),
    ⟨α', γ', hα', hγ', hb1'⟩, βn φ, by linarith, by linarith, g2, f3, f4, by linarith⟩

/-- `ODXLSTC`, `IMJXPHR`: a straight node has norm `2`, or its edges are `2`. -/
theorem hstraight_norm (h : HB a b c d e f) (hmin : HLe a b c d e f)
    (hbd : 301 / 100 < dist b d) (hbe : 301 / 100 < dist b e) (hbf : 301 / 100 < dist f b)
    {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hb : b = α • a + γ • c)
    (hI : 0 < triple a c (cross a c)) : ‖b‖ = 2 ∨ (dist a b = 2 ∧ dist b c = 2) := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hn0, hnt⟩ := hcon
  have hn : 2 < ‖b‖ := lt_of_le_of_ne h.nb.1 (Ne.symm hn0)
  have rad : ∀ {b1 : Space} {α' γ' : ℝ}, HB a b1 c d e f →
      0 < α' → 0 < γ' → b1 = α' • a + γ' • c → ‖b1‖ = ‖b‖ → 301 / 100 < dist b1 d →
      301 / 100 < dist b1 e → 301 / 100 < dist f b1 → 2 < dist a b1 → 2 < dist b1 c →
      False := by
    intro b1 α' γ' q1 hα' hγ' hb1 n1 g4 g5 g6 g1 g2
    have ht : tauH a b1 c d e f = tauH a b c d e f := by
      rw [tauH_cone d e f hα' hγ' hb1 hI, tauH_cone d e f hα hγ hb hI, n1]
    have hmin1 : HLe a b1 c d e f := fun a' b' c' d' e' f' q => by
      rw [ht]
      exact hmin _ _ _ _ _ _ q
    exact hradial q1 hmin1 g4 g5 g6 (by rw [cone_dihV hα' hγ' hb1 hI]; exact pi_pos)
      (by rw [n1]; exact hn) g1 g2
  rcases eq_or_lt_of_le h.ebc.1 with e2 | e2
  · have e1 : 2 < dist a b := lt_of_le_of_ne h.eab.1 (fun e => hnt ⟨e.symm, e2.symm⟩)
    obtain ⟨b1, q1, ⟨α', γ', hα', hγ', hb1⟩, n1, g1, g2, g3, g4, g5, g6⟩ :=
      hslide_cfg' h hbd hbe hbf hα hγ hb hI (by rw [← e2]; norm_num) e1
    exact rad q1 hα' hγ' hb1 n1 g4 g5 g6 g1 (by linarith)
  · rcases eq_or_lt_of_le h.eab.2 with u1 | u1
    · exact rad h hα hγ hb rfl hbd hbe hbf (by rw [u1]; norm_num) e2
    · obtain ⟨b1, q1, ⟨α', γ', hα', hγ', hb1⟩, n1, g1, g2, g3, g4, g5, g6⟩ :=
        hslide_cfg h hbd hbe hbf hα hγ hb hI e2 u1
      exact rad q1 hα' hγ' hb1 n1 g4 g5 g6 (by linarith [h.eab.1]) g1

/-- `NUXCOEA`: at a straight node, one edge is `2` when the other is. -/
theorem hstraight_idx (h : HB a b c d e f) (hidx : HIdx a b c d e f)
    (hbd : 301 / 100 < dist b d) (hbe : 301 / 100 < dist b e) (hbf : 301 / 100 < dist f b)
    {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hb : b = α • a + γ • c)
    (hI : 0 < triple a c (cross a c)) : dist a b = 2 ↔ dist b c = 2 := by
  constructor
  · intro e1
    by_contra hne
    have e2 : 2 < dist b c := lt_of_le_of_ne h.ebc.1 (Ne.symm hne)
    obtain ⟨b1, q1, ⟨α', γ', hα', hγ', hb1⟩, n1, g1, g2, g3, g4, g5, g6⟩ :=
      hslide_cfg h hbd hbe hbf hα hγ hb hI e2 (by rw [e1]; norm_num)
    have ht : tauH a b1 c d e f = tauH a b c d e f := by
      rw [tauH_cone d e f hα' hγ' hb1 hI, tauH_cone d e f hα hγ hb hI, n1]
    have := hidx _ _ _ _ _ _ q1 ht
    unfold idxH at this
    rw [ite_one_eq e1, ite_one_ne hne, ite_one_ne (show ¬ dist a b1 = 2 by
      intro e; linarith), ite_one_ne (show ¬ dist b1 c = 2 from g1.ne')] at this
    omega
  · intro e2
    by_contra hne
    have e1 : 2 < dist a b := lt_of_le_of_ne h.eab.1 (Ne.symm hne)
    obtain ⟨b1, q1, ⟨α', γ', hα', hγ', hb1⟩, n1, g1, g2, g3, g4, g5, g6⟩ :=
      hslide_cfg' h hbd hbe hbf hα hγ hb hI (by rw [e2]; norm_num) e1
    have ht : tauH a b1 c d e f = tauH a b c d e f := by
      rw [tauH_cone d e f hα' hγ' hb1 hI, tauH_cone d e f hα hγ hb hI, n1]
    have := hidx _ _ _ _ _ _ q1 ht
    unfold idxH at this
    rw [ite_one_ne hne, ite_one_eq e2, ite_one_ne (show ¬ dist a b1 = 2 from g1.ne'),
      ite_one_ne (show ¬ dist b1 c = 2 by intro e; linarith)] at this
    omega

end

end Kepler.Sample
