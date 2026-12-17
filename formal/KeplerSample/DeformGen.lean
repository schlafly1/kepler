/-
Sample port: the deformations of a minimizing quadrilateral whose edges have given bounds
(`ODXLSTC`, `IMJXPHR`, `NUXCOEA`, `CUXVZOZ`, `TFITSKC`, `TUAPYYU` of `local/`), not as in
Flyspeck.

* `QB l1 h1 … l4 h4 a b c d`: four points of the annulus with edges between the bounds,
  diagonals at least `3.01` and nonnegative triple products.  `QLe`: `tauS` is least at the
  quadrilateral; `QIdx`: among the quadrilaterals with the same `tauS`, the number of edges at
  their lower bounds is least (`BBindex`).
* `move_b`: the edge `(b, c)`, with upper bound at most `2.52`, of a minimizer has its least
  length, when `b` is not straight.  The node `b` turns about `a`; if `a` or `c` is straight the
  quadrilateral remains convex when a derivative is positive.
* `straight_norm`: a straight node of a minimizer has norm `2`, or its edges have their least
  lengths (`ODXLSTC`, `IMJXPHR`): otherwise the node moves in its plane and towards the origin.
* `straight_idx`: at a straight node, one edge has its least length when the other has
  (`NUXCOEA`): otherwise the node moves in its plane, and the number of such edges is smaller.
* `long_edge`: an edge of a minimizer is not strictly between its bounds, when its two nodes and
  the next node are not straight (`TUAPYYU`): `b` turns about `c` both ways.
-/
import KeplerSample.DeformStraight

namespace Kepler.Sample
open Set Function Real Filter Topology

local macro "cr" : tactic =>
  `(tactic| (simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, PiLp.neg_apply, smul_eq_mul]; ring))

/-- Four points with nonnegative triple products are a polygon. -/
theorem quad_poly {a b c d : Space} (na : 2 ≤ ‖a‖ ∧ ‖a‖ ≤ 63 / 25)
    (nb : 2 ≤ ‖b‖ ∧ ‖b‖ ≤ 63 / 25) (nc : 2 ≤ ‖c‖ ∧ ‖c‖ ≤ 63 / 25)
    (nd : 2 ≤ ‖d‖ ∧ ‖d‖ ≤ 63 / 25) (q1 : 2 ≤ dist a b ∧ dist a b ≤ 301 / 100)
    (q2 : 2 ≤ dist b c ∧ dist b c ≤ 301 / 100) (q3 : 2 ≤ dist c d ∧ dist c d ≤ 301 / 100)
    (q4 : 2 ≤ dist d a ∧ dist d a ≤ 301 / 100) (q5 : 2 ≤ dist a c) (q6 : 2 ≤ dist b d)
    (p1 : 0 ≤ triple a b c) (p2 : 0 ≤ triple b c d) (p3 : 0 ≤ triple c d a)
    (p4 : 0 ≤ triple d a b) : PolyCond 4 (quad4 a b c d) := by
  have c1 : dist b a = dist a b := dist_comm _ _
  have c2 : dist c b = dist b c := dist_comm _ _
  have c3 : dist d c = dist c d := dist_comm _ _
  have c4 : dist a d = dist d a := dist_comm _ _
  have c5 : dist c a = dist a c := dist_comm _ _
  have c6 : dist d b = dist b d := dist_comm _ _
  have r1 : triple a b d = triple d a b := by cr
  have r2 : triple b c a = triple a b c := by cr
  have r3 : triple c d b = triple b c d := by cr
  have r4 : triple d a c = triple c d a := by cr
  obtain ⟨q1l, q1u⟩ := q1
  obtain ⟨q2l, q2u⟩ := q2
  obtain ⟨q3l, q3u⟩ := q3
  obtain ⟨q4l, q4u⟩ := q4
  have hm : ∀ i : ℕ, i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := fun i => by omega
  refine ⟨quad4_periodic a b c d, ?_, ?_, ?_, ?_⟩
  · intro i
    unfold quad4
    split_ifs
    · exact ann na
    · exact ann nb
    · exact ann nc
    · exact ann nd
  · intro i j hij
    rcases hm i with hi | hi | hi | hi <;> rcases hm j with hj | hj | hj | hj <;>
      first
      | (exfalso; omega)
      | (simp only [quad4, hi, hj]; norm_num; linarith)
  · intro i
    rcases hm i with hi | hi | hi | hi
    · have hi' : (i + 1) % 4 = 1 := by omega
      simp only [quad4, hi, hi']; norm_num; linarith
    · have hi' : (i + 1) % 4 = 2 := by omega
      simp only [quad4, hi, hi']; norm_num; linarith
    · have hi' : (i + 1) % 4 = 3 := by omega
      simp only [quad4, hi, hi']; norm_num; linarith
    · have hi' : (i + 1) % 4 = 0 := by omega
      simp only [quad4, hi, hi']; norm_num; linarith
  · intro i j
    rcases hm i with hi | hi | hi | hi
    · have hi' : (i + 1) % 4 = 1 := by omega
      rcases hm j with hj | hj | hj | hj <;>
        simp only [quad4, hi, hi', hj] <;> norm_num [triple_self_13, triple_self_23] <;> linarith
    · have hi' : (i + 1) % 4 = 2 := by omega
      rcases hm j with hj | hj | hj | hj <;>
        simp only [quad4, hi, hi', hj] <;> norm_num [triple_self_13, triple_self_23] <;> linarith
    · have hi' : (i + 1) % 4 = 3 := by omega
      rcases hm j with hj | hj | hj | hj <;>
        simp only [quad4, hi, hi', hj] <;> norm_num [triple_self_13, triple_self_23] <;> linarith
    · have hi' : (i + 1) % 4 = 0 := by omega
      rcases hm j with hj | hj | hj | hj <;>
        simp only [quad4, hi, hi', hj] <;> norm_num [triple_self_13, triple_self_23] <;> linarith

/-- A quadrilateral with edges between given bounds and diagonals at least `3.01`. -/
structure QB (l1 h1 l2 h2 l3 h3 l4 h4 : ℝ) (a b c d : Space) : Prop where
  na : 2 ≤ ‖a‖ ∧ ‖a‖ ≤ 63 / 25
  nb : 2 ≤ ‖b‖ ∧ ‖b‖ ≤ 63 / 25
  nc : 2 ≤ ‖c‖ ∧ ‖c‖ ≤ 63 / 25
  nd : 2 ≤ ‖d‖ ∧ ‖d‖ ≤ 63 / 25
  eab : l1 ≤ dist a b ∧ dist a b ≤ h1
  ebc : l2 ≤ dist b c ∧ dist b c ≤ h2
  ecd : l3 ≤ dist c d ∧ dist c d ≤ h3
  eda : l4 ≤ dist d a ∧ dist d a ≤ h4
  dac : 301 / 100 ≤ dist a c
  dbd : 301 / 100 ≤ dist b d
  t1 : 0 ≤ triple a b c
  t2 : 0 ≤ triple b c d
  t3 : 0 ≤ triple c d a
  t4 : 0 ≤ triple d a b
  lo : 2 ≤ l1 ∧ 2 ≤ l2 ∧ 2 ≤ l3 ∧ 2 ≤ l4
  hi : h1 ≤ 301 / 100 ∧ h2 ≤ 301 / 100 ∧ h3 ≤ 301 / 100 ∧ h4 ≤ 301 / 100

/-- `tauS` is least at the quadrilateral. -/
def QLe (l1 h1 l2 h2 l3 h3 l4 h4 : ℝ) (a b c d : Space) : Prop :=
  ∀ a' b' c' d', QB l1 h1 l2 h2 l3 h3 l4 h4 a' b' c' d' → tauQ a b c d ≤ tauQ a' b' c' d'

open Classical in
/-- The number of edges at their lower bounds. -/
noncomputable def idxQ (l1 l2 l3 l4 : ℝ) (a b c d : Space) : ℕ :=
  (if dist a b = l1 then 1 else 0) + (if dist b c = l2 then 1 else 0) +
    (if dist c d = l3 then 1 else 0) + (if dist d a = l4 then 1 else 0)

/-- The number of edges at their lower bounds is least. -/
def QIdx (l1 h1 l2 h2 l3 h3 l4 h4 : ℝ) (a b c d : Space) : Prop :=
  ∀ a' b' c' d', QB l1 h1 l2 h2 l3 h3 l4 h4 a' b' c' d' → tauQ a' b' c' d' = tauQ a b c d →
    idxQ l1 l2 l3 l4 a b c d ≤ idxQ l1 l2 l3 l4 a' b' c' d'

theorem ite_one_eq {p : Prop} [Decidable p] (h : p) : (if p then 1 else 0 : ℕ) = 1 := by
  simp [h]

theorem ite_one_ne {p : Prop} [Decidable p] (h : ¬ p) : (if p then 1 else 0 : ℕ) = 0 := by
  simp [h]

theorem ne_zero_of_norm {v : Space} (h : 2 ≤ ‖v‖) : v ≠ 0 := by
  rintro rfl
  rw [norm_zero] at h
  linarith

section
variable {l1 h1 l2 h2 l3 h3 l4 h4 : ℝ} {a b c d : Space}

theorem QB.rot (h : QB l1 h1 l2 h2 l3 h3 l4 h4 a b c d) : QB l2 h2 l3 h3 l4 h4 l1 h1 b c d a :=
  ⟨h.nb, h.nc, h.nd, h.na, h.ebc, h.ecd, h.eda, h.eab, h.dbd, by rw [dist_comm]; exact h.dac,
    h.t2, h.t3, h.t4, h.t1, ⟨h.lo.2.1, h.lo.2.2.1, h.lo.2.2.2, h.lo.1⟩,
    ⟨h.hi.2.1, h.hi.2.2.1, h.hi.2.2.2, h.hi.1⟩⟩

theorem QB.refl (h : QB l1 h1 l2 h2 l3 h3 l4 h4 a b c d) :
    QB l1 h1 l4 h4 l3 h3 l2 h2 (-b) (-a) (-d) (-c) where
  na := by rw [norm_neg]; exact h.nb
  nb := by rw [norm_neg]; exact h.na
  nc := by rw [norm_neg]; exact h.nd
  nd := by rw [norm_neg]; exact h.nc
  eab := by rw [dist_neg_neg, dist_comm]; exact h.eab
  ebc := by rw [dist_neg_neg, dist_comm]; exact h.eda
  ecd := by rw [dist_neg_neg, dist_comm]; exact h.ecd
  eda := by rw [dist_neg_neg, dist_comm]; exact h.ebc
  dac := by rw [dist_neg_neg]; exact h.dbd
  dbd := by rw [dist_neg_neg]; exact h.dac
  t1 := by
    have : triple (-b) (-a) (-d) = triple d a b := by cr
    rw [this]; exact h.t4
  t2 := by
    have : triple (-a) (-d) (-c) = triple c d a := by cr
    rw [this]; exact h.t3
  t3 := by
    have : triple (-d) (-c) (-b) = triple b c d := by cr
    rw [this]; exact h.t2
  t4 := by
    have : triple (-c) (-b) (-a) = triple a b c := by cr
    rw [this]; exact h.t1
  lo := ⟨h.lo.1, h.lo.2.2.2, h.lo.2.2.1, h.lo.2.1⟩
  hi := ⟨h.hi.1, h.hi.2.2.2, h.hi.2.2.1, h.hi.2.1⟩

theorem QB.poly (h : QB l1 h1 l2 h2 l3 h3 l4 h4 a b c d) : PolyCond 4 (quad4 a b c d) :=
  quad_poly h.na h.nb h.nc h.nd ⟨by linarith [h.eab.1, h.lo.1], by linarith [h.eab.2, h.hi.1]⟩
    ⟨by linarith [h.ebc.1, h.lo.2.1], by linarith [h.ebc.2, h.hi.2.1]⟩
    ⟨by linarith [h.ecd.1, h.lo.2.2.1], by linarith [h.ecd.2, h.hi.2.2.1]⟩
    ⟨by linarith [h.eda.1, h.lo.2.2.2], by linarith [h.eda.2, h.hi.2.2.2]⟩
    (by linarith [h.dac]) (by linarith [h.dbd]) h.t1 h.t2 h.t3 h.t4

/-- The quadrilateral cut along the diagonal `(a, c)`. -/
theorem QB.slice (h : QB l1 h1 l2 h2 l3 h3 l4 h4 a b c d) (hI : 0 < triple a c (cross a c)) :
    tauQ a b c d = tau3 a b c + tau3 c d a := by
  have hz : ¬ Collinear ℝ {0, a, c} := not_collinear_of_triple hI.ne'
  have := quad_slice_02 h.poly (by simpa [quad4] using hz)
  simpa [quad4, tauQ] using this

theorem QLe.rot (m : QLe l1 h1 l2 h2 l3 h3 l4 h4 a b c d) :
    QLe l2 h2 l3 h3 l4 h4 l1 h1 b c d a := by
  intro a' b' c' d' h'
  have := m _ _ _ _ h'.rot.rot.rot
  rw [tauQ_rot a b c d, tauQ_rot d' a' b' c'] at this
  exact this

theorem QLe.refl (m : QLe l1 h1 l2 h2 l3 h3 l4 h4 a b c d) :
    QLe l1 h1 l4 h4 l3 h3 l2 h2 (-b) (-a) (-d) (-c) := by
  intro a' b' c' d' h'
  have := m _ _ _ _ h'.refl
  rw [tauQ_refl a' b' c' d'] at this
  rw [tauQ_refl a b c d]
  exact this

theorem idxQ_rot (l1 l2 l3 l4 : ℝ) (a b c d : Space) :
    idxQ l2 l3 l4 l1 b c d a = idxQ l1 l2 l3 l4 a b c d := by
  unfold idxQ
  ring

theorem idxQ_refl (l1 l2 l3 l4 : ℝ) (a b c d : Space) :
    idxQ l1 l4 l3 l2 (-b) (-a) (-d) (-c) = idxQ l1 l2 l3 l4 a b c d := by
  unfold idxQ
  rw [dist_neg_neg, dist_neg_neg, dist_neg_neg, dist_neg_neg, dist_comm b a, dist_comm a d,
    dist_comm d c, dist_comm c b]
  ring

theorem QIdx.rot (m : QIdx l1 h1 l2 h2 l3 h3 l4 h4 a b c d) :
    QIdx l2 h2 l3 h3 l4 h4 l1 h1 b c d a := by
  intro a' b' c' d' h' e
  have := m _ _ _ _ h'.rot.rot.rot (by rw [tauQ_rot d' a' b' c', e, ← tauQ_rot a b c d])
  rw [idxQ_rot l1 l2 l3 l4 a b c d, idxQ_rot l1 l2 l3 l4 d' a' b' c']
  exact this

theorem QIdx.refl (m : QIdx l1 h1 l2 h2 l3 h3 l4 h4 a b c d) :
    QIdx l1 h1 l4 h4 l3 h3 l2 h2 (-b) (-a) (-d) (-c) := by
  intro a' b' c' d' h' e
  have := m _ _ _ _ h'.refl (by rw [tauQ_refl a' b' c' d', e, tauQ_refl a b c d])
  rw [idxQ_refl, ← idxQ_refl l1 l4 l3 l2 a' b' c' d']
  exact this

/-- `CUXVZOZ`: the node `b` turns about `a` towards `c`. -/
theorem move_b (tm : Flyspeck.P_main_nonlinear_terminal_v11)
    (h : QB l1 h1 l2 h2 l3 h3 l4 h4 a b c d) (hmin : QLe l1 h1 l2 h2 l3 h3 l4 h4 a b c d)
    (hbd : 301 / 100 < dist b d) (H2 : h2 ≤ 63 / 25) (hI : 0 < triple a c (cross a c))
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
  obtain ⟨ε, hε, Hε⟩ := taum_edge_decr tm h.na h.nc h.nb
    ⟨by rw [cb]; linarith [h.ebc.1, h.lo.2.1], by rw [cb]; linarith [h.ebc.2]⟩
    ⟨by linarith [h.eab.1, h.lo.1], by linarith [h.eab.2, h.hi.1]⟩ (by linarith [h.dac]) hd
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

/-! ### A straight node -/

/-- The straight node `b` is replaced by another point of the open cone on `a`, `c`. -/
theorem QB.cone_replace (h : QB l1 h1 l2 h2 l3 h3 l4 h4 a b c d) {b' : Space} {α' γ' : ℝ}
    (hα' : 0 < α') (hγ' : 0 < γ') (hb' : b' = α' • a + γ' • c)
    (nb' : 2 ≤ ‖b'‖ ∧ ‖b'‖ ≤ 63 / 25) (eab' : l1 ≤ dist a b' ∧ dist a b' ≤ h1)
    (ebc' : l2 ≤ dist b' c ∧ dist b' c ≤ h2) (dbd' : 301 / 100 ≤ dist b' d) :
    QB l1 h1 l2 h2 l3 h3 l4 h4 a b' c d := by
  obtain ⟨c2, c4⟩ := cone_triples d hb'
  have t1' : triple a b' c = 0 := by rw [hb']; cr
  exact ⟨h.na, nb', h.nc, h.nd, eab', ebc', h.ecd, h.eda, h.dac, dbd', t1'.ge,
    by rw [c2]; exact mul_nonneg hα'.le h.t3, h.t3, by rw [c4]; exact mul_nonneg hγ'.le h.t3,
    h.lo, h.hi⟩

theorem rho_lt {x y : ℝ} (h : x < y) : Flyspeck.rho x < Flyspeck.rho y := by
  have hc : Flyspeck.const1 = Flyspeck.sol0 / π := by
    rw [Flyspeck.Derive.const1_eq]
    unfold FS.const1 FS.sol0 Flyspeck.sol0
    ring
  have hs : 0 < Flyspeck.sol0 := by
    have := sol0_pos
    unfold sol0 at this
    unfold Flyspeck.sol0
    linarith
  have hc0 : 0 < Flyspeck.sol0 / π := div_pos hs pi_pos
  have e : ∀ z : ℝ, Flyspeck.rho z = 1 + Flyspeck.sol0 / π * (z - 2) * (25 / 13) := by
    intro z
    unfold Flyspeck.rho Flyspeck.ly Flyspeck.interp
    rw [hc]
    ring
  rw [e, e]
  nlinarith [mul_pos hc0 (sub_pos.2 h)]

theorem ineq_shrink {A B p D t : ℝ} (ht : 3 / 5 ≤ t) (ht1 : t ≤ 1) (hA : A ≤ (63 / 25) ^ 2)
    (hB : 4 ≤ B) (hD : 4 ≤ D) (e : D = A + B - 2 * p) : A + t * (t * B) - 2 * (t * p) ≤ D := by
  have k0 := mul_le_mul_of_nonneg_right ht (show (0 : ℝ) ≤ B by linarith)
  have k1 : 0 ≤ (1 + t) * B - 2 * p := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 ht1) k1]

/-- A point moved towards the origin is nearer to a point of the annulus. -/
theorem shrink_dist {a b : Space} {t : ℝ} (ht : 3 / 5 ≤ t) (ht1 : t ≤ 1) (na : ‖a‖ ≤ 63 / 25)
    (nb : 2 ≤ ‖b‖) (hab : 2 ≤ dist a b) : dist a (t • b) ≤ dist a b := by
  have d1 := dist_sq_inner a b
  have d2 := dist_sq_inner a (t • b)
  simp only [real_inner_smul_left, real_inner_smul_right] at d2
  have hA : inner ℝ a a ≤ (63 / 25) ^ 2 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) na 2
  have hB : 4 ≤ inner ℝ b b := by
    rw [real_inner_self_eq_norm_sq]
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) nb 2
    linarith
  have hD : 4 ≤ dist a b ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hab 2
    linarith
  have key := ineq_shrink ht ht1 hA hB hD d1
  rw [← d2] at key
  by_contra hc
  have := not_le.1 hc
  nlinarith [dist_nonneg (x := a) (y := b), dist_nonneg (x := a) (y := t • b)]

/-- `ODXLSTC`: a straight node of norm more than `2`, with both edges longer than their lower
bounds, moves towards the origin. -/
theorem straight_radial (h : QB l1 h1 l2 h2 l3 h3 l4 h4 a b c d)
    (hmin : QLe l1 h1 l2 h2 l3 h3 l4 h4 a b c d) (hbd : 301 / 100 < dist b d) {α γ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hb : b = α • a + γ • c) (hI : 0 < triple a c (cross a c))
    (hn : 2 < ‖b‖) (hab : l1 < dist a b) (hbc : l2 < dist b c) : False := by
  have c1 : Continuous fun t : ℝ => dist a (t • b) := by fun_prop
  have c2 : Continuous fun t : ℝ => dist (t • b) c := by fun_prop
  have c3 : Continuous fun t : ℝ => dist (t • b) d := by fun_prop
  have c4 : Continuous fun t : ℝ => t * ‖b‖ := by fun_prop
  have E1 : ∀ᶠ t in 𝓝 (1 : ℝ), l1 < dist a (t • b) :=
    c1.continuousAt.eventually (lt_mem_nhds (by simpa using hab))
  have E2 : ∀ᶠ t in 𝓝 (1 : ℝ), l2 < dist (t • b) c :=
    c2.continuousAt.eventually (lt_mem_nhds (by simpa using hbc))
  have E3 : ∀ᶠ t in 𝓝 (1 : ℝ), 301 / 100 < dist (t • b) d :=
    c3.continuousAt.eventually (lt_mem_nhds (by simpa using hbd))
  have E4 : ∀ᶠ t in 𝓝 (1 : ℝ), 2 < t * ‖b‖ :=
    c4.continuousAt.eventually (lt_mem_nhds (by simpa using hn))
  have E5 : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo (3 / 5 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  obtain ⟨t, ⟨e1, e2, e3, e4⟩, ht⟩ :=
    (((E1.and (E2.and (E3.and E4))).filter_mono nhdsWithin_le_nhds).and E5).exists
  have t0 : 0 < t := by linarith [ht.1]
  have nt : ‖t • b‖ = t * ‖b‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos t0]
  have hb' : t • b = (t * α) • a + (t * γ) • c := by rw [hb, smul_add, smul_smul, smul_smul]
  have s1 : dist a (t • b) ≤ dist a b :=
    shrink_dist ht.1.le ht.2.le h.na.2 h.nb.1 (by linarith [h.eab.1, h.lo.1])
  have s2 : dist (t • b) c ≤ dist b c := by
    rw [dist_comm (t • b), dist_comm b]
    exact shrink_dist ht.1.le ht.2.le h.nc.2 h.nb.1 (by rw [dist_comm]; linarith [h.ebc.1, h.lo.2.1])
  have b0 : 0 < ‖b‖ := by linarith
  have nlt : t * ‖b‖ < ‖b‖ := by nlinarith [ht.2]
  have h' := h.cone_replace (mul_pos t0 hα) (mul_pos t0 hγ) hb'
    ⟨by rw [nt]; exact e4.le, by rw [nt]; linarith [h.nb.2]⟩ ⟨e1.le, by linarith [h.eab.2]⟩
    ⟨e2.le, by linarith [h.ebc.2]⟩ e3.le
  have hm := hmin _ _ _ _ h'
  rw [tauQ_cone d (mul_pos t0 hα) (mul_pos t0 hγ) hb' hI, tauQ_cone d hα hγ hb hI, nt] at hm
  have := mul_pos (sub_pos.2 (rho_lt nlt)) pi_pos
  nlinarith

/-- The straight node `b` turns towards `c`. -/
theorem slide_cfg (h : QB l1 h1 l2 h2 l3 h3 l4 h4 a b c d) (hbd : 301 / 100 < dist b d)
    {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hb : b = α • a + γ • c)
    (hI : 0 < triple a c (cross a c)) (hc : l2 < dist b c) (ha : dist a b < h1) :
    ∃ b1 : Space, QB l1 h1 l2 h2 l3 h3 l4 h4 a b1 c d ∧
      (∃ α' γ' : ℝ, 0 < α' ∧ 0 < γ' ∧ b1 = α' • a + γ' • c) ∧ ‖b1‖ = ‖b‖ ∧
      l2 < dist b1 c ∧ dist b1 c < dist b c ∧ dist a b < dist a b1 ∧
      301 / 100 < dist b1 d := by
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
  obtain ⟨φ, ⟨⟨α', γ', hα', hγ', hb1⟩, g1, g2⟩, f1, f2, f3⟩ :=
    (βe.and ((F1.and (F2.and F3)).filter_mono nhdsWithin_le_nhds)).exists
  have cab : dist b a = dist a b := dist_comm _ _
  have cab' : dist (β φ) a = dist a (β φ) := dist_comm _ _
  exact ⟨β φ, h.cone_replace hα' hγ' hb1 ⟨by rw [βn]; exact h.nb.1, by rw [βn]; exact h.nb.2⟩
    ⟨by linarith [h.eab.1], by linarith⟩ ⟨f1.le, by linarith [h.ebc.2]⟩ f3.le,
    ⟨α', γ', hα', hγ', hb1⟩, βn φ, f1, g1, by linarith, f3⟩

/-- The straight node `b` turns towards `a`. -/
theorem slide_cfg' (h : QB l1 h1 l2 h2 l3 h3 l4 h4 a b c d) (hbd : 301 / 100 < dist b d)
    {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hb : b = α • a + γ • c)
    (hI : 0 < triple a c (cross a c)) (hc : dist b c < h2) (ha : l1 < dist a b) :
    ∃ b1 : Space, QB l1 h1 l2 h2 l3 h3 l4 h4 a b1 c d ∧
      (∃ α' γ' : ℝ, 0 < α' ∧ 0 < γ' ∧ b1 = α' • a + γ' • c) ∧ ‖b1‖ = ‖b‖ ∧
      l1 < dist a b1 ∧ dist a b1 < dist a b ∧ dist b c < dist b1 c ∧
      301 / 100 < dist b1 d := by
  have hI' : 0 < triple c a (cross c a) := by
    have : triple c a (cross c a) = triple a c (cross a c) := by cr
    rw [this]
    exact hI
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
  obtain ⟨φ, ⟨⟨γ', α', hγ', hα', hb1⟩, g1, g2⟩, f1, f2, f3⟩ :=
    (βe.and ((F1.and (F2.and F3)).filter_mono nhdsWithin_le_nhds)).exists
  have hb1' : β φ = α' • a + γ' • c := by rw [hb1]; exact add_comm _ _
  have cab : dist b a = dist a b := dist_comm _ _
  have cab' : dist (β φ) a = dist a (β φ) := dist_comm _ _
  exact ⟨β φ, h.cone_replace hα' hγ' hb1' ⟨by rw [βn]; exact h.nb.1, by rw [βn]; exact h.nb.2⟩
    ⟨by linarith, by linarith [h.eab.2]⟩ ⟨by linarith [h.ebc.1], f2.le⟩ f3.le,
    ⟨α', γ', hα', hγ', hb1'⟩, βn φ, by linarith, by linarith, g2, f3⟩

/-- `ODXLSTC`, `IMJXPHR`: a straight node has norm `2`, or its edges have their least
lengths. -/
theorem straight_norm (h : QB l1 h1 l2 h2 l3 h3 l4 h4 a b c d)
    (hmin : QLe l1 h1 l2 h2 l3 h3 l4 h4 a b c d) (hbd : 301 / 100 < dist b d) {α γ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hb : b = α • a + γ • c) (hI : 0 < triple a c (cross a c))
    (L1 : l1 < h1) (L2 : l2 < h2) : ‖b‖ = 2 ∨ (dist a b = l1 ∧ dist b c = l2) := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hn0, hnt⟩ := hcon
  have hn : 2 < ‖b‖ := lt_of_le_of_ne h.nb.1 (Ne.symm hn0)
  rcases eq_or_lt_of_le h.ebc.1 with e2 | e2
  · have e1 : l1 < dist a b := lt_of_le_of_ne h.eab.1 (fun e => hnt ⟨e.symm, e2.symm⟩)
    obtain ⟨b1, q1, ⟨α', γ', hα', hγ', hb1⟩, n1, g1, g2, g3, g4⟩ :=
      slide_cfg' h hbd hα hγ hb hI (by linarith) e1
    have ht : tauQ a b1 c d = tauQ a b c d := by
      rw [tauQ_cone d hα' hγ' hb1 hI, tauQ_cone d hα hγ hb hI, n1]
    have hmin1 : QLe l1 h1 l2 h2 l3 h3 l4 h4 a b1 c d := fun a' b' c' d' q => by
      rw [ht]
      exact hmin _ _ _ _ q
    exact straight_radial q1 hmin1 g4 hα' hγ' hb1 hI (by rw [n1]; exact hn) g1 (by linarith)
  · rcases eq_or_lt_of_le h.eab.2 with u1 | u1
    · exact straight_radial h hmin hbd hα hγ hb hI hn (by linarith) e2
    · obtain ⟨b1, q1, ⟨α', γ', hα', hγ', hb1⟩, n1, g1, g2, g3, g4⟩ :=
        slide_cfg h hbd hα hγ hb hI e2 u1
      have ht : tauQ a b1 c d = tauQ a b c d := by
        rw [tauQ_cone d hα' hγ' hb1 hI, tauQ_cone d hα hγ hb hI, n1]
      have hmin1 : QLe l1 h1 l2 h2 l3 h3 l4 h4 a b1 c d := fun a' b' c' d' q => by
        rw [ht]
        exact hmin _ _ _ _ q
      exact straight_radial q1 hmin1 g4 hα' hγ' hb1 hI (by rw [n1]; exact hn)
        (by linarith [h.eab.1]) g1

/-- `NUXCOEA`: at a straight node, one edge has its least length when the other has. -/
theorem straight_idx (h : QB l1 h1 l2 h2 l3 h3 l4 h4 a b c d)
    (hidx : QIdx l1 h1 l2 h2 l3 h3 l4 h4 a b c d) (hbd : 301 / 100 < dist b d) {α γ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hb : b = α • a + γ • c) (hI : 0 < triple a c (cross a c))
    (L1 : l1 < h1) (L2 : l2 < h2) : dist a b = l1 ↔ dist b c = l2 := by
  constructor
  · intro e1
    by_contra hne
    have e2 : l2 < dist b c := lt_of_le_of_ne h.ebc.1 (Ne.symm hne)
    obtain ⟨b1, q1, ⟨α', γ', hα', hγ', hb1⟩, n1, g1, g2, g3, g4⟩ :=
      slide_cfg h hbd hα hγ hb hI e2 (by linarith)
    have ht : tauQ a b1 c d = tauQ a b c d := by
      rw [tauQ_cone d hα' hγ' hb1 hI, tauQ_cone d hα hγ hb hI, n1]
    have := hidx _ _ _ _ q1 ht
    unfold idxQ at this
    rw [ite_one_eq e1, ite_one_ne hne, ite_one_ne (show ¬ dist a b1 = l1 by
      intro e; linarith), ite_one_ne (show ¬ dist b1 c = l2 from g1.ne')] at this
    omega
  · intro e2
    by_contra hne
    have e1 : l1 < dist a b := lt_of_le_of_ne h.eab.1 (Ne.symm hne)
    obtain ⟨b1, q1, ⟨α', γ', hα', hγ', hb1⟩, n1, g1, g2, g3, g4⟩ :=
      slide_cfg' h hbd hα hγ hb hI (by linarith) e1
    have ht : tauQ a b1 c d = tauQ a b c d := by
      rw [tauQ_cone d hα' hγ' hb1 hI, tauQ_cone d hα hγ hb hI, n1]
    have := hidx _ _ _ _ q1 ht
    unfold idxQ at this
    rw [ite_one_ne hne, ite_one_eq e2, ite_one_ne (show ¬ dist a b1 = l1 from g1.ne'),
      ite_one_ne (show ¬ dist b1 c = l2 by intro e; linarith)] at this
    omega

/-! ### An edge between its bounds -/

/-- `TUAPYYU`: an edge of a minimizer is not strictly between its bounds, when the nodes `a`,
`b`, `c` are not straight.  The node `b` turns about `c`. -/
theorem long_edge (tm : Flyspeck.P_main_nonlinear_terminal_v11)
    (h : QB l1 h1 l2 h2 l3 h3 l4 h4 a b c d) (hmin : QLe l1 h1 l2 h2 l3 h3 l4 h4 a b c d)
    (hbd : 301 / 100 < dist b d) (hI : 0 < triple a c (cross a c)) (T1 : 0 < triple a b c)
    (T2 : 0 < triple b c d) (T4 : 0 < triple d a b) (L : l1 < dist a b) (U : dist a b < h1) :
    False := by
  have hc : c ≠ 0 := ne_zero_of_norm h.nc.1
  have tr1 : ∀ r : Space, triple a r c = inner ℝ r (cross c a) := fun r => by cr
  have tr2 : ∀ r : Space, triple r c d = inner ℝ r (cross c d) := fun r => by cr
  have tr4 : ∀ r : Space, triple d a r = inner ℝ r (cross d a) := fun r => by cr
  have rot3 : ∀ r : Space, triple c a r = triple a r c := fun r => by cr
  have hTc : triple c a b ≠ 0 := by rw [rot3]; exact T1.ne'
  have hd : 0 < FS.delta_x (‖c‖ * ‖c‖) (‖a‖ * ‖a‖) (‖b‖ * ‖b‖) (dist a b * dist a b)
      (dist c b * dist c b) (dist c a * dist c a) := by
    have e := delta_x_triple c a b
    simp only [sq] at e
    rw [e]
    have := mul_self_pos.2 hTc
    linarith
  have cb : dist c b = dist b c := dist_comm _ _
  have ca : dist c a = dist a c := dist_comm _ _
  have cases := taum_edge_cases tm h.nc h.na h.nb
    ⟨by linarith [h.eab.1, h.lo.1], by linarith [h.eab.2, h.hi.1]⟩
    (by rw [cb]; linarith [h.ebc.1, h.lo.2.1]) (by rw [ca]; linarith [h.dac]) hd
  have x1 : tau3 a b c = Flyspeck.taum ‖c‖ ‖a‖ ‖b‖ (dist a b) (dist c b) (dist c a) := by
    rw [tau3_rot a b c, tau3_rot b c a, tau3_eq_taum hTc]
  have O1 : ∀ᶠ θ in 𝓝 (0 : ℝ), l1 < dist (rotA c b θ) a :=
    (rotA_dist_tendsto c b a).eventually (lt_mem_nhds (by rw [dist_comm]; exact L))
  have O2 : ∀ᶠ θ in 𝓝 (0 : ℝ), dist (rotA c b θ) a < h1 :=
    (rotA_dist_tendsto c b a).eventually (gt_mem_nhds (by rw [dist_comm]; exact U))
  have O3 : ∀ᶠ θ in 𝓝 (0 : ℝ), 301 / 100 < dist (rotA c b θ) d :=
    (rotA_dist_tendsto c b d).eventually (lt_mem_nhds hbd)
  have O4 := rotA_pos_nhds (x := c) (u := b) (w := cross c a) (by rw [← tr1]; exact T1)
  have O5 := rotA_pos_nhds (x := c) (u := b) (w := cross c d) (by rw [← tr2]; exact T2)
  have O6 := rotA_pos_nhds (x := c) (u := b) (w := cross d a) (by rw [← tr4]; exact T4)
  have O := O1.and (O2.and (O3.and (O4.and (O5.and O6))))
  have main : ∀ θ : ℝ, (l1 < dist (rotA c b θ) a ∧ dist (rotA c b θ) a < h1 ∧
      301 / 100 < dist (rotA c b θ) d ∧ 0 < inner ℝ (rotA c b θ) (cross c a) ∧
      0 < inner ℝ (rotA c b θ) (cross c d) ∧ 0 < inner ℝ (rotA c b θ) (cross d a)) →
      Flyspeck.taum ‖c‖ ‖a‖ ‖b‖ (dist (rotA c b θ) a) (dist c b) (dist c a) <
        Flyspeck.taum ‖c‖ ‖a‖ ‖b‖ (dist a b) (dist c b) (dist c a) → False := by
    rintro θ ⟨o1, o2, o3, o4, o5, o6⟩ hlt
    have nb' := rotA_norm hc b θ
    have gc : dist c (rotA c b θ) = dist c b := by rw [dist_comm, rotA_dist hc, dist_comm]
    have h' : QB l1 h1 l2 h2 l3 h3 l4 h4 a (rotA c b θ) c d :=
      ⟨h.na, by rw [nb']; exact h.nb, h.nc, h.nd,
        ⟨by rw [dist_comm]; exact o1.le, by rw [dist_comm]; exact o2.le⟩,
        by rw [rotA_dist hc]; exact h.ebc, h.ecd, h.eda, h.dac, o3.le, by rw [tr1]; exact o4.le,
        by rw [tr2]; exact o5.le, h.t3, by rw [tr4]; exact o6.le, h.lo, h.hi⟩
    have hm := hmin _ _ _ _ h'
    have hTc' : triple c a (rotA c b θ) ≠ 0 := by rw [rot3, tr1]; exact o4.ne'
    have x2 : tau3 a (rotA c b θ) c =
        Flyspeck.taum ‖c‖ ‖a‖ ‖b‖ (dist a (rotA c b θ)) (dist c b) (dist c a) := by
      rw [tau3_rot a (rotA c b θ) c, tau3_rot (rotA c b θ) c a, tau3_eq_taum hTc', nb', gc]
    rw [h.slice hI, h'.slice hI, x1, x2, dist_comm a (rotA c b θ)] at hm
    linarith
  have td : Tendsto (fun θ => dist (rotA c b θ) a) (𝓝 0) (𝓝 (dist a b)) := by
    have := rotA_dist_tendsto c b a
    rwa [dist_comm b a] at this
  have neg : triple c b a < 0 := by
    have : triple c b a = -triple a b c := by cr
    rw [this]
    linarith
  rcases cases with hL | hR
  · have G := rotA_gt_left hc neg
    have tl : Tendsto (fun θ => dist (rotA c b θ) a) (𝓝[<] 0) (𝓝[<] (dist a b)) :=
      tendsto_nhdsWithin_iff.2 ⟨td.mono_left nhdsWithin_le_nhds, by
        filter_upwards [G] with θ g
        have := rotA_dist_lt hc g
        rw [dist_comm b a] at this
        exact this⟩
    obtain ⟨θ, o, hlt⟩ := ((O.filter_mono nhdsWithin_le_nhds).and (tl.eventually hL)).exists
    exact main θ o hlt
  · have G := rotA_lt hc neg
    have tl : Tendsto (fun θ => dist (rotA c b θ) a) (𝓝[>] 0) (𝓝[>] (dist a b)) :=
      tendsto_nhdsWithin_iff.2 ⟨td.mono_left nhdsWithin_le_nhds, by
        filter_upwards [G] with θ g
        have := rotA_dist_gt hc g
        rw [dist_comm b a] at this
        exact this⟩
    obtain ⟨θ, o, hlt⟩ := ((O.filter_mono nhdsWithin_le_nhds).and (tl.eventually hR)).exists
    exact main θ o hlt

end

end Kepler.Sample
