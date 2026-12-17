/-
Sample port: the pentagons whose edges have given bounds, for the deformations of a minimizing
pentagon (`local/HIJQAHA.hl`), not as in Flyspeck.

* `pent5 a b c d e`: the sequence of period 5 of five points; `tauP`: its `tauS`.
* `PB l1 h1 … l5 h5 a b c d e`: five points of the annulus with edges between the bounds,
  diagonals at least `3.01` and the ten nonnegative triple products of a convex pentagon; each
  node has an edge with upper bound at most `2.52`.  It is
  a polygon (`PB.poly`), and the class is kept by the rotation and the reflection of the nodes.
* `PLe`: `tauS` is least at the pentagon; `PIdx`: among the pentagons with the same `tauS`, the
  number of edges at their lower bounds is least (`BBindex`).
-/
import KeplerSample.DeformDih

namespace Kepler.Sample
open Set Function Real Filter Topology

local macro "cr" : tactic =>
  `(tactic| (simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, PiLp.neg_apply, smul_eq_mul]; ring))

/-- The sequence of period 5 of five points. -/
def pent5 (x y z t u : Space) (i : ℕ) : Space :=
  if i % 5 = 0 then x else if i % 5 = 1 then y else if i % 5 = 2 then z
  else if i % 5 = 3 then t else u

theorem pent5_periodic (x y z t u : Space) : periodic (pent5 x y z t u) 5 := by
  intro i
  simp [pent5, Nat.add_mod_right]

/-- `tauS` of five points. -/
noncomputable def tauP (a b c d e : Space) : ℝ := tauS 5 (pent5 a b c d e)

theorem tauP_eq (a b c d e : Space) :
    tauP a b c d e = Flyspeck.rho ‖a‖ * dihV 0 a b e + Flyspeck.rho ‖b‖ * dihV 0 b c a +
      Flyspeck.rho ‖c‖ * dihV 0 c d b + Flyspeck.rho ‖d‖ * dihV 0 d e c +
      Flyspeck.rho ‖e‖ * dihV 0 e a d - (π + sol0) * 3 := by
  unfold tauP
  rw [tauS_five (pent5_periodic a b c d e)]
  simp [pent5]

theorem tauP_rot (a b c d e : Space) : tauP a b c d e = tauP b c d e a := by
  rw [tauP_eq, tauP_eq]
  ring

theorem tauP_refl (a b c d e : Space) : tauP (-b) (-a) (-e) (-d) (-c) = tauP a b c d e := by
  rw [tauP_eq, tauP_eq]
  simp only [norm_neg, dihV_neg]
  rw [dihV_swap b a c, dihV_swap a e b, dihV_swap e d a, dihV_swap d c e, dihV_swap c b d]
  ring

/-- A pentagon with edges between given bounds and diagonals at least `3.01`. -/
structure PB (l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 : ℝ) (a b c d e : Space) : Prop where
  na : 2 ≤ ‖a‖ ∧ ‖a‖ ≤ 63 / 25
  nb : 2 ≤ ‖b‖ ∧ ‖b‖ ≤ 63 / 25
  nc : 2 ≤ ‖c‖ ∧ ‖c‖ ≤ 63 / 25
  nd : 2 ≤ ‖d‖ ∧ ‖d‖ ≤ 63 / 25
  ne : 2 ≤ ‖e‖ ∧ ‖e‖ ≤ 63 / 25
  eab : l1 ≤ dist a b ∧ dist a b ≤ h1
  ebc : l2 ≤ dist b c ∧ dist b c ≤ h2
  ecd : l3 ≤ dist c d ∧ dist c d ≤ h3
  ede : l4 ≤ dist d e ∧ dist d e ≤ h4
  eea : l5 ≤ dist e a ∧ dist e a ≤ h5
  dac : 301 / 100 ≤ dist a c
  dad : 301 / 100 ≤ dist a d
  dbd : 301 / 100 ≤ dist b d
  dbe : 301 / 100 ≤ dist b e
  dce : 301 / 100 ≤ dist c e
  tb : 0 ≤ triple a b c
  tc : 0 ≤ triple b c d
  td : 0 ≤ triple c d e
  te : 0 ≤ triple d e a
  ta : 0 ≤ triple e a b
  sabd : 0 ≤ triple a b d
  sbce : 0 ≤ triple b c e
  scda : 0 ≤ triple c d a
  sdeb : 0 ≤ triple d e b
  seac : 0 ≤ triple e a c
  lo : 2 ≤ l1 ∧ 2 ≤ l2 ∧ 2 ≤ l3 ∧ 2 ≤ l4 ∧ 2 ≤ l5
  hi : h1 ≤ 301 / 100 ∧ h2 ≤ 301 / 100 ∧ h3 ≤ 301 / 100 ∧ h4 ≤ 301 / 100 ∧ h5 ≤ 301 / 100
  sh : (h5 ≤ 63 / 25 ∨ h1 ≤ 63 / 25) ∧ (h1 ≤ 63 / 25 ∨ h2 ≤ 63 / 25) ∧
    (h2 ≤ 63 / 25 ∨ h3 ≤ 63 / 25) ∧ (h3 ≤ 63 / 25 ∨ h4 ≤ 63 / 25) ∧ (h4 ≤ 63 / 25 ∨ h5 ≤ 63 / 25)

section
variable {l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 : ℝ} {a b c d e : Space}

theorem PB.rot (h : PB l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b c d e) :
    PB l2 h2 l3 h3 l4 h4 l5 h5 l1 h1 b c d e a :=
  ⟨h.nb, h.nc, h.nd, h.ne, h.na, h.ebc, h.ecd, h.ede, h.eea, h.eab, h.dbd, h.dbe, h.dce,
    by rw [dist_comm]; exact h.dac, by rw [dist_comm]; exact h.dad, h.tc, h.td, h.te, h.ta,
    h.tb, h.sbce, h.scda, h.sdeb, h.seac, h.sabd,
    ⟨h.lo.2.1, h.lo.2.2.1, h.lo.2.2.2.1, h.lo.2.2.2.2, h.lo.1⟩,
    ⟨h.hi.2.1, h.hi.2.2.1, h.hi.2.2.2.1, h.hi.2.2.2.2, h.hi.1⟩,
    ⟨h.sh.2.1, h.sh.2.2.1, h.sh.2.2.2.1, h.sh.2.2.2.2, h.sh.1⟩⟩

theorem PB.refl (h : PB l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b c d e) :
    PB l1 h1 l5 h5 l4 h4 l3 h3 l2 h2 (-b) (-a) (-e) (-d) (-c) where
  na := by rw [norm_neg]; exact h.nb
  nb := by rw [norm_neg]; exact h.na
  nc := by rw [norm_neg]; exact h.ne
  nd := by rw [norm_neg]; exact h.nd
  ne := by rw [norm_neg]; exact h.nc
  eab := by rw [dist_neg_neg, dist_comm]; exact h.eab
  ebc := by rw [dist_neg_neg, dist_comm]; exact h.eea
  ecd := by rw [dist_neg_neg, dist_comm]; exact h.ede
  ede := by rw [dist_neg_neg, dist_comm]; exact h.ecd
  eea := by rw [dist_neg_neg, dist_comm]; exact h.ebc
  dac := by rw [dist_neg_neg]; exact h.dbe
  dad := by rw [dist_neg_neg]; exact h.dbd
  dbd := by rw [dist_neg_neg]; exact h.dad
  dbe := by rw [dist_neg_neg]; exact h.dac
  dce := by rw [dist_neg_neg, dist_comm]; exact h.dce
  tb := by
    have : triple (-b) (-a) (-e) = triple e a b := by cr
    rw [this]; exact h.ta
  tc := by
    have : triple (-a) (-e) (-d) = triple d e a := by cr
    rw [this]; exact h.te
  td := by
    have : triple (-e) (-d) (-c) = triple c d e := by cr
    rw [this]; exact h.td
  te := by
    have : triple (-d) (-c) (-b) = triple b c d := by cr
    rw [this]; exact h.tc
  ta := by
    have : triple (-c) (-b) (-a) = triple a b c := by cr
    rw [this]; exact h.tb
  sabd := by
    have : triple (-b) (-a) (-d) = triple a b d := by cr
    rw [this]; exact h.sabd
  sbce := by
    have : triple (-a) (-e) (-c) = triple e a c := by cr
    rw [this]; exact h.seac
  scda := by
    have : triple (-e) (-d) (-b) = triple d e b := by cr
    rw [this]; exact h.sdeb
  sdeb := by
    have : triple (-d) (-c) (-a) = triple c d a := by cr
    rw [this]; exact h.scda
  seac := by
    have : triple (-c) (-b) (-e) = triple b c e := by cr
    rw [this]; exact h.sbce
  lo := ⟨h.lo.1, h.lo.2.2.2.2, h.lo.2.2.2.1, h.lo.2.2.1, h.lo.2.1⟩
  hi := ⟨h.hi.1, h.hi.2.2.2.2, h.hi.2.2.2.1, h.hi.2.2.1, h.hi.2.1⟩
  sh := ⟨h.sh.2.1.symm, h.sh.1.symm, h.sh.2.2.2.2.symm, h.sh.2.2.2.1.symm, h.sh.2.2.1.symm⟩

/-- The five points are a polygon. -/
theorem PB.poly (h : PB l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b c d e) :
    PolyCond 5 (pent5 a b c d e) := by
  have c1 : dist b a = dist a b := dist_comm _ _
  have c2 : dist c b = dist b c := dist_comm _ _
  have c3 : dist d c = dist c d := dist_comm _ _
  have c4 : dist e d = dist d e := dist_comm _ _
  have c5 : dist a e = dist e a := dist_comm _ _
  have c6 : dist c a = dist a c := dist_comm _ _
  have c7 : dist d a = dist a d := dist_comm _ _
  have c8 : dist d b = dist b d := dist_comm _ _
  have c9 : dist e b = dist b e := dist_comm _ _
  have c10 : dist e c = dist c e := dist_comm _ _
  have r1 : triple a b e = triple e a b := by cr
  have r2 : triple b c a = triple a b c := by cr
  have r3 : triple c d b = triple b c d := by cr
  have r4 : triple d e c = triple c d e := by cr
  have r5 : triple e a d = triple d e a := by cr
  obtain ⟨q1l, q1u⟩ := h.eab
  obtain ⟨q2l, q2u⟩ := h.ebc
  obtain ⟨q3l, q3u⟩ := h.ecd
  obtain ⟨q4l, q4u⟩ := h.ede
  obtain ⟨q5l, q5u⟩ := h.eea
  obtain ⟨lo1, lo2, lo3, lo4, lo5⟩ := h.lo
  obtain ⟨hi1, hi2, hi3, hi4, hi5⟩ := h.hi
  have d1 := h.dac
  have d2 := h.dad
  have d3 := h.dbd
  have d4 := h.dbe
  have d5 := h.dce
  have t1 := h.tb
  have t2 := h.tc
  have t3 := h.td
  have t4 := h.te
  have t5 := h.ta
  have s1 := h.sabd
  have s2 := h.sbce
  have s3 := h.scda
  have s4 := h.sdeb
  have s5 := h.seac
  have hm : ∀ i : ℕ, i % 5 = 0 ∨ i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 3 ∨ i % 5 = 4 :=
    fun i => by omega
  refine ⟨pent5_periodic a b c d e, ?_, ?_, ?_, ?_⟩
  · intro i
    unfold pent5
    split_ifs
    · exact ann h.na
    · exact ann h.nb
    · exact ann h.nc
    · exact ann h.nd
    · exact ann h.ne
  · intro i j hij
    rcases hm i with hi | hi | hi | hi | hi <;> rcases hm j with hj | hj | hj | hj | hj <;>
      first
      | (exfalso; omega)
      | (simp only [pent5, hi, hj]; norm_num; linarith)
  · intro i
    rcases hm i with hi | hi | hi | hi | hi
    · have hi' : (i + 1) % 5 = 1 := by omega
      simp only [pent5, hi, hi']; norm_num; linarith
    · have hi' : (i + 1) % 5 = 2 := by omega
      simp only [pent5, hi, hi']; norm_num; linarith
    · have hi' : (i + 1) % 5 = 3 := by omega
      simp only [pent5, hi, hi']; norm_num; linarith
    · have hi' : (i + 1) % 5 = 4 := by omega
      simp only [pent5, hi, hi']; norm_num; linarith
    · have hi' : (i + 1) % 5 = 0 := by omega
      simp only [pent5, hi, hi']; norm_num; linarith
  · intro i j
    rcases hm i with hi | hi | hi | hi | hi
    · have hi' : (i + 1) % 5 = 1 := by omega
      rcases hm j with hj | hj | hj | hj | hj <;>
        simp only [pent5, hi, hi', hj] <;> norm_num [triple_self_13, triple_self_23] <;> linarith
    · have hi' : (i + 1) % 5 = 2 := by omega
      rcases hm j with hj | hj | hj | hj | hj <;>
        simp only [pent5, hi, hi', hj] <;> norm_num [triple_self_13, triple_self_23] <;> linarith
    · have hi' : (i + 1) % 5 = 3 := by omega
      rcases hm j with hj | hj | hj | hj | hj <;>
        simp only [pent5, hi, hi', hj] <;> norm_num [triple_self_13, triple_self_23] <;> linarith
    · have hi' : (i + 1) % 5 = 4 := by omega
      rcases hm j with hj | hj | hj | hj | hj <;>
        simp only [pent5, hi, hi', hj] <;> norm_num [triple_self_13, triple_self_23] <;> linarith
    · have hi' : (i + 1) % 5 = 0 := by omega
      rcases hm j with hj | hj | hj | hj | hj <;>
        simp only [pent5, hi, hi', hj] <;> norm_num [triple_self_13, triple_self_23] <;> linarith

end

/-- `tauS` is least at the pentagon. -/
def PLe (l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 : ℝ) (a b c d e : Space) : Prop :=
  ∀ a' b' c' d' e', PB l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a' b' c' d' e' →
    tauP a b c d e ≤ tauP a' b' c' d' e'

open Classical in
/-- The number of edges at their lower bounds. -/
noncomputable def idxP (l1 l2 l3 l4 l5 : ℝ) (a b c d e : Space) : ℕ :=
  (if dist a b = l1 then 1 else 0) + (if dist b c = l2 then 1 else 0) +
    (if dist c d = l3 then 1 else 0) + (if dist d e = l4 then 1 else 0) +
    (if dist e a = l5 then 1 else 0)

/-- The number of edges at their lower bounds is least. -/
def PIdx (l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 : ℝ) (a b c d e : Space) : Prop :=
  ∀ a' b' c' d' e', PB l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a' b' c' d' e' →
    tauP a' b' c' d' e' = tauP a b c d e →
    idxP l1 l2 l3 l4 l5 a b c d e ≤ idxP l1 l2 l3 l4 l5 a' b' c' d' e'

section
variable {l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 : ℝ} {a b c d e : Space}

theorem PLe.rot (m : PLe l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b c d e) :
    PLe l2 h2 l3 h3 l4 h4 l5 h5 l1 h1 b c d e a := by
  intro a' b' c' d' e' h'
  have := m _ _ _ _ _ h'.rot.rot.rot.rot
  rw [tauP_rot a b c d e, tauP_rot e' a' b' c' d'] at this
  exact this

theorem PLe.refl (m : PLe l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b c d e) :
    PLe l1 h1 l5 h5 l4 h4 l3 h3 l2 h2 (-b) (-a) (-e) (-d) (-c) := by
  intro a' b' c' d' e' h'
  have := m _ _ _ _ _ h'.refl
  rw [tauP_refl a' b' c' d' e'] at this
  rw [tauP_refl a b c d e]
  exact this

theorem idxP_rot (l1 l2 l3 l4 l5 : ℝ) (a b c d e : Space) :
    idxP l2 l3 l4 l5 l1 b c d e a = idxP l1 l2 l3 l4 l5 a b c d e := by
  unfold idxP
  ring

theorem idxP_refl (l1 l2 l3 l4 l5 : ℝ) (a b c d e : Space) :
    idxP l1 l5 l4 l3 l2 (-b) (-a) (-e) (-d) (-c) = idxP l1 l2 l3 l4 l5 a b c d e := by
  unfold idxP
  rw [dist_neg_neg, dist_neg_neg, dist_neg_neg, dist_neg_neg, dist_neg_neg, dist_comm b a,
    dist_comm a e, dist_comm e d, dist_comm d c, dist_comm c b]
  ring

theorem PIdx.rot (m : PIdx l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b c d e) :
    PIdx l2 h2 l3 h3 l4 h4 l5 h5 l1 h1 b c d e a := by
  intro a' b' c' d' e' h' e0
  have := m _ _ _ _ _ h'.rot.rot.rot.rot
    (by rw [tauP_rot e' a' b' c' d', e0, ← tauP_rot a b c d e])
  rw [idxP_rot l1 l2 l3 l4 l5 a b c d e, idxP_rot l1 l2 l3 l4 l5 e' a' b' c' d']
  exact this

theorem PIdx.refl (m : PIdx l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b c d e) :
    PIdx l1 h1 l5 h5 l4 h4 l3 h3 l2 h2 (-b) (-a) (-e) (-d) (-c) := by
  intro a' b' c' d' e' h' e0
  have := m _ _ _ _ _ h'.refl (by rw [tauP_refl a' b' c' d' e', e0, tauP_refl a b c d e])
  rw [idxP_refl, ← idxP_refl l1 l5 l4 l3 l2 a' b' c' d' e']
  exact this

end

end Kepler.Sample
