/-
Sample port: `HIJQAHA` of `local/HIJQAHA.hl` (with `JCYFMRP`, `JLXFDMJ`, `IUNBUIG`, `NUXCOEA`,
`ODXLSTC` of `local/`), not as in Flyspeck.

`scs_5M2` is the pentagon with the edge `(0, 1)` in `[2, 3.01]`, the other edges in `[2, 2.52]`
and the diagonals at least `3.01`.  A configuration with a diagonal `3.01` is a configuration of
`scs_5I2` or `scs_5M1` with a stabilized diagonal (`hij_cut`).  Otherwise all the edges of a
minimizer are `2`, and it is a configuration of `scs_5T1` (`hij_claim`):

* some edge other than `(0, 1)` is `2` (`hij_A`): otherwise the nodes `2`, `3`, `4` have norm
  `2` (`pb_norm`), the angle at the node `3` is obtuse (`obtuse_norms`), so that the node `3`
  is straight (`pmove`), then the nodes `2`, `4` are straight, the five nodes are in a plane
  through the origin, and `tauS` is at least `2` (`PB.flat`);
* then the four edges other than `(0, 1)` are `2` (`prop_fwd`, `prop_bwd`);
* then the edge `(0, 1)` is `2`: at a straight node by the index (`pb_idx`), otherwise by the
  turn of two nodes (`pmove2`).
-/
import KeplerSample.PentTwo

namespace Kepler.Sample
open Set Function Real Filter Topology

local macro "cr" : tactic =>
  `(tactic| (simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, PiLp.neg_apply, smul_eq_mul]; ring))

local notation "s8" => Flyspeck.sqrt8
local notation "P5" =>
  PB 2 (301 / 100) 2 (63 / 25) 2 (63 / 25) 2 (63 / 25) 2 (63 / 25)
local notation "PLe5" =>
  PLe 2 (301 / 100) 2 (63 / 25) 2 (63 / 25) 2 (63 / 25) 2 (63 / 25)
local notation "PIdx5" =>
  PIdx 2 (301 / 100) 2 (63 / 25) 2 (63 / 25) 2 (63 / 25) 2 (63 / 25)

/-- The diagonals of a pentagon are longer than `3.01`. -/
def PDiag (a b c d e : Space) : Prop :=
  301 / 100 < dist a c ∧ 301 / 100 < dist a d ∧ 301 / 100 < dist b d ∧ 301 / 100 < dist b e ∧
    301 / 100 < dist c e

section
variable {l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 : ℝ} {a b c d e : Space}

theorem PDiag.rot (D : PDiag a b c d e) : PDiag b c d e a :=
  ⟨D.2.2.1, D.2.2.2.1, D.2.2.2.2, by rw [dist_comm]; exact D.1, by rw [dist_comm]; exact D.2.1⟩

theorem PDiag.refl (D : PDiag a b c d e) : PDiag (-b) (-a) (-e) (-d) (-c) :=
  ⟨by rw [dist_neg_neg]; exact D.2.2.2.1, by rw [dist_neg_neg]; exact D.2.2.1,
    by rw [dist_neg_neg]; exact D.2.1, by rw [dist_neg_neg]; exact D.1,
    by rw [dist_neg_neg, dist_comm]; exact D.2.2.2.2⟩

/-! ### The lemmas at a node -/

theorem PB.ang_pos (h : PB l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b c d e) : 0 < dihV 0 b c a := by
  rcases eq_or_lt_of_le h.tb with t0 | t
  · obtain ⟨α, γ, hα, hγ, hb⟩ := h.cone t0.symm
    rw [cone_dihV hα hγ hb h.iac]
    exact pi_pos
  · exact dihV_pos (by rw [← triple_rot]; exact t.ne')

/-- `ODXLSTC`: a node has norm `2`, or one of its edges has its least length. -/
theorem pb_norm (h : PB l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b c d e)
    (hmin : PLe l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b c d e) (D : PDiag a b c d e) :
    ‖b‖ = 2 ∨ dist a b = l1 ∨ dist b c = l2 := by
  by_contra hcon
  rw [not_or, not_or] at hcon
  obtain ⟨n, e1, e2⟩ := hcon
  exact pradial h hmin D.2.2.1 D.2.2.2.1 h.ang_pos (lt_of_le_of_ne h.nb.1 (Ne.symm n))
    (lt_of_le_of_ne h.eab.1 (Ne.symm e1)) (lt_of_le_of_ne h.ebc.1 (Ne.symm e2))

theorem pb_snorm (h : PB l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b c d e)
    (hmin : PLe l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b c d e) (D : PDiag a b c d e)
    (T0 : triple a b c = 0) (L1 : l1 < h1) (L2 : l2 < h2) :
    ‖b‖ = 2 ∨ (dist a b = l1 ∧ dist b c = l2) := by
  obtain ⟨α, γ, hα, hγ, hb⟩ := h.cone T0
  exact pstraight_norm h hmin D.2.2.1 D.2.2.2.1 hα hγ hb h.iac L1 L2

theorem pb_idx (h : PB l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b c d e)
    (hidx : PIdx l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b c d e) (D : PDiag a b c d e)
    (T0 : triple a b c = 0) (L1 : l1 < h1) (L2 : l2 < h2) :
    dist a b = l1 ↔ dist b c = l2 := by
  obtain ⟨α, γ, hα, hγ, hb⟩ := h.cone T0
  exact pstraight_idx h hidx D.2.2.1 D.2.2.2.1 hα hγ hb h.iac L1 L2

theorem pmoveD (tm : Flyspeck.P_main_nonlinear_terminal_v11)
    (h : PB l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b c d e)
    (hmin : PLe l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b c d e) (D : PDiag a b c d e)
    (H2 : h2 ≤ 63 / 25) (T1 : 0 < triple a b c)
    (G : 0 < triple b c d ∨ inner ℝ (cross b a) (cross b c) < 0) : dist b c = l2 :=
  pmove tm h hmin D.2.2.1 D.2.2.2.1 H2 T1 G

/-- The mirror image of `pmove`: the node `b` turns about `c` towards `a`. -/
theorem pmove' (tm : Flyspeck.P_main_nonlinear_terminal_v11)
    (h : PB l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b c d e)
    (hmin : PLe l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b c d e) (D : PDiag a b c d e)
    (H1 : h1 ≤ 63 / 25) (T1 : 0 < triple a b c)
    (G : 0 < triple e a b ∨ inner ℝ (cross b c) (cross b a) < 0) : dist a b = l1 := by
  have s1 : triple (-c) (-b) (-a) = triple a b c := by cr
  have s2 : triple (-b) (-a) (-e) = triple e a b := by cr
  have s3 : inner ℝ (cross (-b) (-c)) (cross (-b) (-a)) = inner ℝ (cross b c) (cross b a) := by
    cr
  have := pmoveD tm h.rot.refl hmin.rot.refl D.rot.refl H1 (by rw [s1]; exact T1)
    (by rw [s2, s3]; exact G)
  rwa [dist_neg_neg, dist_comm] at this

/-- `JLXFDMJ`: the edge after an edge `2` at `b` has its least length. -/
theorem prop_fwd (tm : Flyspeck.P_main_nonlinear_terminal_v11)
    (h : PB l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b c d e)
    (hmin : PLe l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b c d e)
    (hidx : PIdx l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b c d e) (D : PDiag a b c d e)
    (hl1 : l1 = 2) (H2 : h2 ≤ 63 / 25) (L1 : l1 < h1) (L2 : l2 < h2) (L3 : l3 < h3)
    (e1 : dist a b = l1) : dist b c = l2 := by
  rcases eq_or_lt_of_le h.tb with tb0 | tb
  · exact (pb_idx h hidx D tb0.symm L1 L2).1 e1
  rcases eq_or_lt_of_le h.tc with tc0 | tc
  swap
  · exact pmoveD tm h hmin D H2 tb (Or.inl tc)
  rcases pb_snorm h.rot hmin.rot D.rot tc0.symm L2 L3 with n | ⟨e, -⟩
  swap
  · exact e
  refine pmoveD tm h hmin D H2 tb (Or.inr ?_)
  exact obtuse_inner tm h.nb n h.na (by rw [dist_comm, e1, hl1])
    ⟨by linarith [h.ebc.1, h.lo.2.1], by linarith [h.ebc.2]⟩ (by rw [dist_comm]; exact h.dac)

/-- The mirror image of `prop_fwd`. -/
theorem prop_bwd (tm : Flyspeck.P_main_nonlinear_terminal_v11)
    (h : PB l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b c d e)
    (hmin : PLe l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b c d e)
    (hidx : PIdx l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b c d e) (D : PDiag a b c d e)
    (hl2 : l2 = 2) (H1 : h1 ≤ 63 / 25) (L1 : l1 < h1) (L2 : l2 < h2) (L5 : l5 < h5)
    (e2 : dist b c = l2) : dist a b = l1 := by
  have := prop_fwd tm h.rot.refl hmin.rot.refl hidx.rot.refl D.rot.refl hl2 H1 L2 L1 L5
    (by rw [dist_neg_neg, dist_comm]; exact e2)
  rwa [dist_neg_neg, dist_comm] at this

/-- Three straight nodes in a row: the pentagon is in a plane through the origin. -/
theorem PB.flat (h : PB l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b c d e) (tc0 : triple b c d = 0)
    (td0 : triple c d e = 0) (te0 : triple d e a = 0) : 2 ≤ tauP a b c d e := by
  obtain ⟨α2, γ2, hα2, hγ2, hc⟩ := h.rot.cone tc0
  obtain ⟨α1, γ1, hα1, hγ1, hd⟩ := h.rot.rot.cone td0
  obtain ⟨α3, γ3, hα3, hγ3, he⟩ := h.rot.rot.rot.cone te0
  have hb' : α2 • b = c - γ2 • d := by
    rw [hc]
    module
  have ha' : γ3 • a = e - α3 • d := by
    rw [he]
    module
  have k1 : (γ3 * α2) * triple a b c = triple (γ3 • a) (α2 • b) c := by cr
  have k2 : triple (e - α3 • (α1 • c + γ1 • e)) (c - γ2 • (α1 • c + γ1 • e)) c = 0 := by cr
  have k3 : (γ3 * α2) * triple e a b = triple e (γ3 • a) (α2 • b) := by cr
  have k4 : triple e (e - α3 • (α1 • c + γ1 • e)) (c - γ2 • (α1 • c + γ1 • e)) = 0 := by cr
  have pos := (mul_pos hγ3 hα2).ne'
  have tb0 : triple a b c = 0 := by
    rw [ha', hb', hd, k2] at k1
    rcases mul_eq_zero.1 k1 with h0 | h0
    · exact absurd h0 pos
    · exact h0
  have ta0 : triple e a b = 0 := by
    rw [ha', hb', hd, k4] at k3
    rcases mul_eq_zero.1 k3 with h0 | h0
    · exact absurd h0 pos
    · exact h0
  obtain ⟨p, q, hp, hq, hbb⟩ := h.cone tb0
  obtain ⟨p', q', hp', hq', haa⟩ := h.rot.rot.rot.rot.cone ta0
  have Ab := cone_dihV hp hq hbb h.iac
  have Ac := cone_dihV hα2 hγ2 hc h.rot.iac
  have Ad := cone_dihV hα1 hγ1 hd h.rot.rot.iac
  have Ae := cone_dihV hα3 hγ3 he h.rot.rot.rot.iac
  have Aa := cone_dihV hp' hq' haa h.rot.rot.rot.rot.iac
  rw [tauP_eq, Aa, Ab, Ac, Ad, Ae]
  have ra := mul_nonneg (sub_nonneg.2 (rho_ge_one h.na.1)) pi_pos.le
  have rb := mul_nonneg (sub_nonneg.2 (rho_ge_one h.nb.1)) pi_pos.le
  have rc := mul_nonneg (sub_nonneg.2 (rho_ge_one h.nc.1)) pi_pos.le
  have rd := mul_nonneg (sub_nonneg.2 (rho_ge_one h.nd.1)) pi_pos.le
  have re := mul_nonneg (sub_nonneg.2 (rho_ge_one h.ne.1)) pi_pos.le
  have := sol0_lt
  have := pi_gt_three
  linarith

end

/-! ### The minimizers -/

section
variable {a b c d e : Space}

/-- `JCYFMRP`: an edge other than `(a, b)` of a minimizer is `2`. -/
theorem hij_A (tm : Flyspeck.P_main_nonlinear_terminal_v11) (h : P5 a b c d e)
    (hmin : PLe5 a b c d e) (D : PDiag a b c d e) (hneg : tauP a b c d e < 2) :
    dist b c = 2 ∨ dist c d = 2 ∨ dist d e = 2 ∨ dist e a = 2 := by
  by_contra hcon
  rw [not_or, not_or, not_or] at hcon
  obtain ⟨g2, g3, g4, g5⟩ := hcon
  have r1 := h.rot
  have r2 := r1.rot
  have r3 := r2.rot
  have r4 := r3.rot
  have m1 := hmin.rot
  have m2 := m1.rot
  have m3 := m2.rot
  have m4 := m3.rot
  have D1 := D.rot
  have D2 := D1.rot
  have D3 := D2.rot
  have D4 := D3.rot
  have nc : ‖c‖ = 2 := by
    rcases pb_norm r1 m1 D1 with n | e | e
    exacts [n, absurd e g2, absurd e g3]
  have nd : ‖d‖ = 2 := by
    rcases pb_norm r2 m2 D2 with n | e | e
    exacts [n, absurd e g3, absurd e g4]
  have ne : ‖e‖ = 2 := by
    rcases pb_norm r3 m3 D3 with n | e | e
    exacts [n, absurd e g4, absurd e g5]
  have td0 : triple c d e = 0 := by
    by_contra hT
    have T : 0 < triple c d e := lt_of_le_of_ne h.td (Ne.symm hT)
    have ob : inner ℝ (cross d c) (cross d e) < 0 :=
      obtuse_norms tm h.nd ne nc ⟨by rw [dist_comm]; exact h.ecd.1, by rw [dist_comm]; exact h.ecd.2⟩
        h.ede (by rw [dist_comm]; exact h.dce)
    exact g4 (pmoveD tm r2 m2 D2 le_rfl T (Or.inr ob))
  have tc0 : triple b c d = 0 := by
    by_contra hT
    have T : 0 < triple b c d := lt_of_le_of_ne h.tc (Ne.symm hT)
    rcases eq_or_lt_of_le h.tb with tb0 | tb
    · have nb : ‖b‖ = 2 := by
        rcases pb_snorm h hmin D tb0.symm (by norm_num) (by norm_num) with n | ⟨-, e⟩
        exacts [n, absurd e g2]
      have ob : inner ℝ (cross c b) (cross c d) < 0 :=
        obtuse_norms tm h.nc nd nb
          ⟨by rw [dist_comm]; exact h.ebc.1, by rw [dist_comm]; exact h.ebc.2⟩ h.ecd
          (by rw [dist_comm]; exact h.dbd)
      exact g3 (pmoveD tm r1 m1 D1 le_rfl T (Or.inr ob))
    · exact g2 (pmove' tm r1 m1 D1 le_rfl T (Or.inl tb))
  have te0 : triple d e a = 0 := by
    by_contra hT
    have T : 0 < triple d e a := lt_of_le_of_ne h.te (Ne.symm hT)
    rcases eq_or_lt_of_le h.ta with ta0 | ta
    · have na : ‖a‖ = 2 := by
        rcases pb_snorm r4 m4 D4 ta0.symm (by norm_num) (by norm_num) with n | ⟨e, -⟩
        exacts [n, absurd e g5]
      have ob : inner ℝ (cross e a) (cross e d) < 0 :=
        obtuse_norms tm h.ne nd na h.eea
          ⟨by rw [dist_comm]; exact h.ede.1, by rw [dist_comm]; exact h.ede.2⟩
          (by rw [dist_comm]; exact h.dad)
      exact g4 (pmove' tm r3 m3 D3 le_rfl T (Or.inr ob))
    · exact g5 (pmoveD tm r3 m3 D3 le_rfl T (Or.inl ta))
  exact absurd hneg (not_lt.2 (h.flat tc0 td0 te0))

/-- All the edges of a minimizer with diagonals longer than `3.01` are `2`. -/
theorem hij_claim (tm : Flyspeck.P_main_nonlinear_terminal_v11) (h : P5 a b c d e)
    (hmin : PLe5 a b c d e) (hidx : PIdx5 a b c d e) (D : PDiag a b c d e)
    (hneg : tauP a b c d e < 2) :
    dist a b = 2 ∧ dist b c = 2 ∧ dist c d = 2 ∧ dist d e = 2 ∧ dist e a = 2 := by
  have r1 := h.rot
  have r2 := r1.rot
  have r3 := r2.rot
  have r4 := r3.rot
  have m1 := hmin.rot
  have m2 := m1.rot
  have m3 := m2.rot
  have i1 := hidx.rot
  have i2 := i1.rot
  have i3 := i2.rot
  have i4 := i3.rot
  have D1 := D.rot
  have D2 := D1.rot
  have D3 := D2.rot
  have D4 := D3.rot
  have f_c : dist b c = 2 → dist c d = 2 :=
    prop_fwd tm r1 m1 i1 D1 rfl le_rfl (by norm_num) (by norm_num) (by norm_num)
  have b_c : dist c d = 2 → dist b c = 2 :=
    prop_bwd tm r1 m1 i1 D1 rfl le_rfl (by norm_num) (by norm_num) (by norm_num)
  have f_d : dist c d = 2 → dist d e = 2 :=
    prop_fwd tm r2 m2 i2 D2 rfl le_rfl (by norm_num) (by norm_num) (by norm_num)
  have b_d : dist d e = 2 → dist c d = 2 :=
    prop_bwd tm r2 m2 i2 D2 rfl le_rfl (by norm_num) (by norm_num) (by norm_num)
  have f_e : dist d e = 2 → dist e a = 2 :=
    prop_fwd tm r3 m3 i3 D3 rfl le_rfl (by norm_num) (by norm_num) (by norm_num)
  have b_e : dist e a = 2 → dist d e = 2 :=
    prop_bwd tm r3 m3 i3 D3 rfl le_rfl (by norm_num) (by norm_num) (by norm_num)
  have all : dist b c = 2 ∧ dist c d = 2 ∧ dist d e = 2 ∧ dist e a = 2 := by
    rcases hij_A tm h hmin D hneg with e | e | e | e
    · exact ⟨e, f_c e, f_d (f_c e), f_e (f_d (f_c e))⟩
    · exact ⟨b_c e, e, f_d e, f_e (f_d e)⟩
    · exact ⟨b_c (b_d e), b_d e, e, f_e e⟩
    · exact ⟨b_c (b_d (b_e e)), b_d (b_e e), b_e e, e⟩
  refine ⟨?_, all⟩
  rcases eq_or_lt_of_le h.tb with tb0 | tb
  · exact (pb_idx h hidx D tb0.symm (by norm_num) (by norm_num)).2 all.1
  rcases eq_or_lt_of_le h.ta with ta0 | ta
  · exact (pb_idx r4 i4 D4 ta0.symm (by norm_num) (by norm_num)).1 all.2.2.2
  exact pmove2 tm h hmin D.1 D.2.2.2.1 D.2.2.2.2 le_rfl le_rfl le_rfl le_rfl ta tb

/-! ### The system -/

theorem mem_5M2 (h : P5 a b c d e) : pent5 a b c d e ∈ scs_5M2.BBs := by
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
  obtain ⟨q1l, q1u⟩ := h.eab
  obtain ⟨q2l, q2u⟩ := h.ebc
  obtain ⟨q3l, q3u⟩ := h.ecd
  obtain ⟨q4l, q4u⟩ := h.ede
  obtain ⟨q5l, q5u⟩ := h.eea
  have q6 := h.dac
  have q7 := h.dad
  have q8 := h.dbd
  have q9 := h.dbe
  have q10 := h.dce
  have u6 : dist a c ≤ 6 := by
    have := dist_le_norm_add_norm a c
    linarith [h.na.2, h.nc.2]
  have u7 : dist a d ≤ 6 := by
    have := dist_le_norm_add_norm a d
    linarith [h.na.2, h.nd.2]
  have u8 : dist b d ≤ 6 := by
    have := dist_le_norm_add_norm b d
    linarith [h.nb.2, h.nd.2]
  have u9 : dist b e ≤ 6 := by
    have := dist_le_norm_add_norm b e
    linarith [h.nb.2, h.ne.2]
  have u10 : dist c e ≤ 6 := by
    have := dist_le_norm_add_norm c e
    linarith [h.nc.2, h.ne.2]
  obtain ⟨hh, h8, h8', hc⟩ := scs_consts
  unfold scs_5M2
  refine mem_BBs_poly (by norm_num) h.poly (periodic2_funlist _ _ _) (periodic2_funlist _ _ _) ?_
  intro i hi j hj
  interval_cases i <;> interval_cases j <;>
    simp [funlist, psort, assocD, pent5, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10] <;>
    first
    | done
    | (constructor <;> linarith)

theorem taustar_5M2 (hP : PolyCond 5 (pent5 a b c d e)) :
    scs_5M2.taustar (pent5 a b c d e) = tauP a b c d e - 0.616 := by
  unfold scs_5M2 tauP
  exact taustar_poly (by norm_num) hP _ _ _

end

/-- A configuration of `scs_5M2` is a pentagon `P5`. -/
theorem p5_of_BBs {vv : ℕ → Space} (hvv : vv ∈ scs_5M2.BBs) :
    P5 (vv 0) (vv 1) (vv 2) (vv 3) (vv 4) ∧ vv = pent5 (vv 0) (vv 1) (vv 2) (vv 3) (vv 4) := by
  have hP := poly_of_BBs isScs_5M2 (by norm_num) hvv
  unfold scs_5M2 at hvv
  have H := BBs_dist hvv
  have h01 := H 0 1
  have h12 := H 1 2
  have h23 := H 2 3
  have h34 := H 3 4
  have h40 := H 4 0
  have h02 := H 0 2
  have h03 := H 0 3
  have h13 := H 1 3
  have h14 := H 1 4
  have h24 := H 2 4
  simp [funlist, psort, assocD] at h01 h12 h23 h34 h40 h02 h03 h13 h14 h24
  obtain ⟨hh, h8, h8', hc⟩ := scs_consts
  have nn : ∀ i, 2 ≤ ‖vv i‖ ∧ ‖vv i‖ ≤ 63 / 25 := by
    intro i
    have := annulus_norm (hP.2.1 i)
    exact ⟨this.1, by linarith [this.2]⟩
  have p5 : vv 5 = vv 0 := hP.1 0
  have ta := hP.2.2.2.2 4 1
  rw [show (4 : ℕ) + 1 = 5 from rfl, p5] at ta
  have se := hP.2.2.2.2 4 2
  rw [show (4 : ℕ) + 1 = 5 from rfl, p5] at se
  refine ⟨⟨nn 0, nn 1, nn 2, nn 3, nn 4, ⟨by linarith [h01.1], by linarith [h01.2]⟩,
    ⟨by linarith [h12.1], by linarith [h12.2]⟩, ⟨by linarith [h23.1], by linarith [h23.2]⟩,
    ⟨by linarith [h34.1], by linarith [h34.2]⟩, ⟨by linarith [h40.1], by linarith [h40.2]⟩,
    by linarith [h02.1], by linarith [h03.1], by linarith [h13.1], by linarith [h14.1],
    by linarith [h24.1], hP.2.2.2.2 0 2, hP.2.2.2.2 1 3, hP.2.2.2.2 2 4, hP.2.2.2.2 3 0, ta,
    hP.2.2.2.2 0 3, hP.2.2.2.2 1 4, hP.2.2.2.2 2 0, hP.2.2.2.2 3 1, se, by norm_num,
    by norm_num, by norm_num⟩, ?_⟩
  funext i
  rw [periodic_mod hP.1 i]
  have hm : i % 5 = 0 ∨ i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 3 ∨ i % 5 = 4 := by omega
  rcases hm with h | h | h | h | h <;> simp [pent5, h]

open Classical in
theorem ncard5 (P : ℕ → Prop) : {i | i < 5 ∧ P i}.ncard =
    (if P 0 then 1 else 0) + (if P 1 then 1 else 0) + (if P 2 then 1 else 0) +
      (if P 3 then 1 else 0) + (if P 4 then 1 else 0) := by
  have : {i | i < 5 ∧ P i} = ↑((Finset.range 5).filter P) := by
    ext i
    simp
  rw [this, Set.ncard_coe_finset, Finset.card_filter, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]

theorem add5 {x1 x2 x3 x4 x5 y1 y2 y3 y4 y5 : ℕ} (e1 : x1 = y1) (e2 : x2 = y2) (e3 : x3 = y3)
    (e4 : x4 = y4) (e5 : x5 = y5) : x1 + x2 + x3 + x4 + x5 = y1 + y2 + y3 + y4 + y5 := by
  rw [e1, e2, e3, e4, e5]

theorem bbindex_5M2 (a b c d e : Space) :
    scs_5M2.BBindex (pent5 a b c d e) = idxP 2 2 2 2 2 a b c d e := by
  unfold Scs.BBindex idxP
  have hk : scs_5M2.k = 5 := rfl
  have hh := two_h0_eq'
  rw [hk, ncard5]
  refine add5 (ite_iff ?_) (ite_iff ?_) (ite_iff ?_) (ite_iff ?_) (ite_iff ?_) <;>
    simp [scs_5M2, mkUnadorned, funlist, psort, assocD, pent5, hh, eq_comm]

/-- A minimizer of `scs_5M2` with diagonals longer than `3.01` has its edges `2`. -/
theorem hij_core (tm : Flyspeck.P_main_nonlinear_terminal_v11) {a b c d e : Space}
    (h : P5 a b c d e)
    (hmin0 : ∀ ww ∈ scs_5M2.BBs, scs_5M2.taustar (pent5 a b c d e) ≤ scs_5M2.taustar ww)
    (hneg : scs_5M2.taustar (pent5 a b c d e) < 0)
    (hi0 : scs_5M2.BBindex (pent5 a b c d e) = scs_5M2.BBindexMin) (D : PDiag a b c d e) :
    dist a b = 2 ∧ dist b c = 2 ∧ dist c d = 2 ∧ dist d e = 2 ∧ dist e a = 2 := by
  have tq := taustar_5M2 h.poly
  have hmin : PLe5 a b c d e := by
    intro a' b' c' d' e' h'
    have := hmin0 _ (mem_5M2 h')
    rw [tq, taustar_5M2 h'.poly] at this
    linarith
  have hidx : PIdx5 a b c d e := by
    intro a' b' c' d' e' h' et
    have hp : pent5 a' b' c' d' e' ∈ scs_5M2.BBprime := by
      refine ⟨mem_5M2 h', fun ww hww => ?_, ?_⟩
      · rw [taustar_5M2 h'.poly, et, ← tq]
        exact hmin0 ww hww
      · rw [taustar_5M2 h'.poly, et, ← tq]
        exact hneg
    have := Nat.sInf_le (Set.mem_image_of_mem scs_5M2.BBindex hp)
    rw [← bbindex_5M2 a b c d e, ← bbindex_5M2 a' b' c' d' e', hi0]
    exact this
  rw [tq] at hneg
  exact hij_claim tm h hmin hidx D (by norm_num at hneg; linarith)

/-! ### The cuts -/

/-- A configuration of `scs_5M2` with the edge `(0, 1)` at most `2.52` is one of `scs_5I2`. -/
theorem hij_5I2 {vv : ℕ → Space} (hvv : vv ∈ scs_5M2.BBs)
    (hs : dist (vv 0) (vv 1) ≤ 2 * h0) : vv ∈ scs_5I2.BBs := by
  have hP := poly_of_BBs isScs_5M2 (by norm_num) hvv
  unfold scs_5M2 at hvv
  have H := BBs_dist hvv
  bb_facts H
  unfold scs_5I2
  exact mem_BBs_poly (by norm_num) hP (periodic2_csAdj _ _ _) (periodic2_csAdj _ _ _)
    (by bb_goal vv [])

/-- A configuration of `scs_5M2` with the edge `(0, 1)` at most `2.52` and a diagonal at most
`3.01`. -/
theorem hij_cut_I {vv : ℕ → Space} (hvv : vv ∈ scs_5M2.BBs) (hneg : scs_5M2.taustar vv < 0)
    (hs : dist (vv 0) (vv 1) ≤ 2 * h0)
    (hd : dist (vv 0) (vv 2) ≤ cstab ∨ dist (vv 0) (vv 3) ≤ cstab ∨
      dist (vv 1) (vv 3) ≤ cstab ∨ dist (vv 1) (vv 4) ≤ cstab ∨ dist (vv 2) (vv 4) ≤ cstab) :
    ∃ t ∈ ({scs_5T1, scsStabDiag scs_5I2 0 2, scsStabDiag scs_5M1 0 2, scsStabDiag scs_5M1 0 3,
      scsStabDiag scs_5M1 2 4, scs_4M6, scs_4M7, scs_4M8, scs_3T1, scs_3T4} : Set Scs),
      ∃ ww ∈ t.BBs, t.taustar ww < 0 := by
  have hP := poly_of_BBs isScs_5M2 (by norm_num) hvv
  have hI := hij_5I2 hvv hs
  unfold scs_5M2 at hneg
  rw [taustar_poly (by norm_num) hP] at hneg
  unfold scs_5I2 at hI
  have p5 : vv 5 = vv 0 := hP.1 0
  have p6 : vv 6 = vv 1 := hP.1 1
  have key : ∀ c, dist (vv c) (vv (c + 2)) ≤ cstab →
      ∃ t ∈ ({scs_5T1, scsStabDiag scs_5I2 0 2, scsStabDiag scs_5M1 0 2, scsStabDiag scs_5M1 0 3,
      scsStabDiag scs_5M1 2 4, scs_4M6, scs_4M7, scs_4M8, scs_3T1, scs_3T4} : Set Scs),
      ∃ ww ∈ t.BBs, t.taustar ww < 0 := fun c hc' =>
    ⟨_, Or.inr (Or.inl rfl), fun i => vv (i + c), by
      rw [stab_5I2]
      exact stab_shift hI (by norm_num) hP c 2 (by norm_num) hc', by
      rw [stab_5I2, taustar_poly (by norm_num) (shift_poly hP c), tauS_shift hP.1 c]
      exact hneg⟩
  rcases hd with h' | h' | h' | h' | h'
  · exact key 0 h'
  · exact key 3 (by rw [show 3 + 2 = 5 from rfl, p5, dist_comm]; exact h')
  · exact key 1 h'
  · exact key 4 (by rw [show 4 + 2 = 6 from rfl, p6, dist_comm]; exact h')
  · exact key 2 h'

theorem hij_cut_02 {vv : ℕ → Space} (hvv : vv ∈ scs_5M2.BBs)
    (hneg : scs_5M2.taustar vv < 0) (hs' : 2 * h0 < dist (vv 0) (vv 1))
    (h' : dist (vv 0) (vv 2) ≤ cstab) :
    ∃ t ∈ ({scs_5T1, scsStabDiag scs_5I2 0 2, scsStabDiag scs_5M1 0 2, scsStabDiag scs_5M1 0 3,
      scsStabDiag scs_5M1 2 4, scs_4M6, scs_4M7, scs_4M8, scs_3T1, scs_3T4} : Set Scs),
      ∃ ww ∈ t.BBs, t.taustar ww < 0 := by
  have hP := poly_of_BBs isScs_5M2 (by norm_num) hvv
  unfold scs_5M2 at hvv hneg
  rw [taustar_poly (by norm_num) hP] at hneg
  have H := BBs_dist hvv
  bb_facts H
  obtain ⟨hh, h8, h8', hc⟩ := scs_consts
  have p5 : vv 5 = vv 0 := hP.1 0
  have p6 : vv 6 = vv 1 := hP.1 1
  rw [stab_5M1, stab_5M1, stab_5M1]
  exact stab_target (p := 0) (q := 2) (Or.inr (Or.inr (Or.inl rfl))) (by norm_num) hP
    (by bb_goal vv []) (by linarith)

theorem hij_cut_03 {vv : ℕ → Space} (hvv : vv ∈ scs_5M2.BBs)
    (hneg : scs_5M2.taustar vv < 0) (hs' : 2 * h0 < dist (vv 0) (vv 1))
    (h' : dist (vv 0) (vv 3) ≤ cstab) :
    ∃ t ∈ ({scs_5T1, scsStabDiag scs_5I2 0 2, scsStabDiag scs_5M1 0 2, scsStabDiag scs_5M1 0 3,
      scsStabDiag scs_5M1 2 4, scs_4M6, scs_4M7, scs_4M8, scs_3T1, scs_3T4} : Set Scs),
      ∃ ww ∈ t.BBs, t.taustar ww < 0 := by
  have hP := poly_of_BBs isScs_5M2 (by norm_num) hvv
  unfold scs_5M2 at hvv hneg
  rw [taustar_poly (by norm_num) hP] at hneg
  have H := BBs_dist hvv
  bb_facts H
  obtain ⟨hh, h8, h8', hc⟩ := scs_consts
  have p5 : vv 5 = vv 0 := hP.1 0
  have p6 : vv 6 = vv 1 := hP.1 1
  rw [stab_5M1, stab_5M1, stab_5M1]
  exact stab_target (p := 0) (q := 3) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (by norm_num) hP
    (by bb_goal vv []) (by linarith)

theorem hij_cut_13 {vv : ℕ → Space} (hvv : vv ∈ scs_5M2.BBs)
    (hneg : scs_5M2.taustar vv < 0) (hs' : 2 * h0 < dist (vv 0) (vv 1))
    (h' : dist (vv 1) (vv 3) ≤ cstab) :
    ∃ t ∈ ({scs_5T1, scsStabDiag scs_5I2 0 2, scsStabDiag scs_5M1 0 2, scsStabDiag scs_5M1 0 3,
      scsStabDiag scs_5M1 2 4, scs_4M6, scs_4M7, scs_4M8, scs_3T1, scs_3T4} : Set Scs),
      ∃ ww ∈ t.BBs, t.taustar ww < 0 := by
  have hP := poly_of_BBs isScs_5M2 (by norm_num) hvv
  unfold scs_5M2 at hvv hneg
  rw [taustar_poly (by norm_num) hP] at hneg
  have H := BBs_dist hvv
  bb_facts H
  obtain ⟨hh, h8, h8', hc⟩ := scs_consts
  have p5 : vv 5 = vv 0 := hP.1 0
  have p6 : vv 6 = vv 1 := hP.1 1
  rw [stab_5M1, stab_5M1, stab_5M1]
  exact stab_target (p := 0) (q := 3) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (by norm_num)
    (refl_poly (by norm_num) hP 1) (by bb_goal vv [p5, p6])
    (by rw [tauS_refl5 hP.1]; linarith)

theorem hij_cut_14 {vv : ℕ → Space} (hvv : vv ∈ scs_5M2.BBs)
    (hneg : scs_5M2.taustar vv < 0) (hs' : 2 * h0 < dist (vv 0) (vv 1))
    (h' : dist (vv 1) (vv 4) ≤ cstab) :
    ∃ t ∈ ({scs_5T1, scsStabDiag scs_5I2 0 2, scsStabDiag scs_5M1 0 2, scsStabDiag scs_5M1 0 3,
      scsStabDiag scs_5M1 2 4, scs_4M6, scs_4M7, scs_4M8, scs_3T1, scs_3T4} : Set Scs),
      ∃ ww ∈ t.BBs, t.taustar ww < 0 := by
  have hP := poly_of_BBs isScs_5M2 (by norm_num) hvv
  unfold scs_5M2 at hvv hneg
  rw [taustar_poly (by norm_num) hP] at hneg
  have H := BBs_dist hvv
  bb_facts H
  obtain ⟨hh, h8, h8', hc⟩ := scs_consts
  have p5 : vv 5 = vv 0 := hP.1 0
  have p6 : vv 6 = vv 1 := hP.1 1
  rw [stab_5M1, stab_5M1, stab_5M1]
  exact stab_target (p := 0) (q := 2) (Or.inr (Or.inr (Or.inl rfl))) (by norm_num)
    (refl_poly (by norm_num) hP 1) (by bb_goal vv [p5, p6])
    (by rw [tauS_refl5 hP.1]; linarith)

theorem hij_cut_24 {vv : ℕ → Space} (hvv : vv ∈ scs_5M2.BBs)
    (hneg : scs_5M2.taustar vv < 0) (hs' : 2 * h0 < dist (vv 0) (vv 1))
    (h' : dist (vv 2) (vv 4) ≤ cstab) :
    ∃ t ∈ ({scs_5T1, scsStabDiag scs_5I2 0 2, scsStabDiag scs_5M1 0 2, scsStabDiag scs_5M1 0 3,
      scsStabDiag scs_5M1 2 4, scs_4M6, scs_4M7, scs_4M8, scs_3T1, scs_3T4} : Set Scs),
      ∃ ww ∈ t.BBs, t.taustar ww < 0 := by
  have hP := poly_of_BBs isScs_5M2 (by norm_num) hvv
  unfold scs_5M2 at hvv hneg
  rw [taustar_poly (by norm_num) hP] at hneg
  have H := BBs_dist hvv
  bb_facts H
  obtain ⟨hh, h8, h8', hc⟩ := scs_consts
  have p5 : vv 5 = vv 0 := hP.1 0
  have p6 : vv 6 = vv 1 := hP.1 1
  rw [stab_5M1, stab_5M1, stab_5M1]
  exact stab_target (p := 2) (q := 4) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    (by norm_num) hP (by bb_goal vv []) (by linarith)

/-- A configuration of `scs_5M2` with a diagonal at most `3.01`. -/
theorem hij_cut {vv : ℕ → Space} (hvv : vv ∈ scs_5M2.BBs) (hneg : scs_5M2.taustar vv < 0)
    (hd : dist (vv 0) (vv 2) ≤ cstab ∨ dist (vv 0) (vv 3) ≤ cstab ∨
      dist (vv 1) (vv 3) ≤ cstab ∨ dist (vv 1) (vv 4) ≤ cstab ∨ dist (vv 2) (vv 4) ≤ cstab) :
    ∃ t ∈ ({scs_5T1, scsStabDiag scs_5I2 0 2, scsStabDiag scs_5M1 0 2, scsStabDiag scs_5M1 0 3,
      scsStabDiag scs_5M1 2 4, scs_4M6, scs_4M7, scs_4M8, scs_3T1, scs_3T4} : Set Scs),
      ∃ ww ∈ t.BBs, t.taustar ww < 0 := by
  by_cases hs : dist (vv 0) (vv 1) ≤ 2 * h0
  · exact hij_cut_I hvv hneg hs hd
  have hs' := not_le.1 hs
  rcases hd with h' | h' | h' | h' | h'
  · exact hij_cut_02 hvv hneg hs' h'
  · exact hij_cut_03 hvv hneg hs' h'
  · exact hij_cut_13 hvv hneg hs' h'
  · exact hij_cut_14 hvv hneg hs' h'
  · exact hij_cut_24 hvv hneg hs' h'

/-- A configuration of `scs_5M2` with its edges `2` is a configuration of `scs_5T1`. -/
theorem hij_5T1 {vv : ℕ → Space} (hB : vv ∈ scs_5M2.BBs) (hneg : scs_5M2.taustar vv < 0)
    (e1 : dist (vv 0) (vv 1) = 2) (e2 : dist (vv 1) (vv 2) = 2) (e3 : dist (vv 2) (vv 3) = 2)
    (e4 : dist (vv 3) (vv 4) = 2) (e5 : dist (vv 4) (vv 0) = 2) :
    ∃ t ∈ ({scs_5T1, scsStabDiag scs_5I2 0 2, scsStabDiag scs_5M1 0 2, scsStabDiag scs_5M1 0 3,
      scsStabDiag scs_5M1 2 4, scs_4M6, scs_4M7, scs_4M8, scs_3T1, scs_3T4} : Set Scs),
      ∃ ww ∈ t.BBs, t.taustar ww < 0 := by
  have hP := poly_of_BBs isScs_5M2 (by norm_num) hB
  unfold scs_5M2 at hB hneg
  rw [taustar_poly (by norm_num) hP] at hneg
  have H := BBs_dist hB
  bb_facts H
  have e5' : dist (vv 0) (vv 4) = 2 := by rw [dist_comm]; exact e5
  refine ⟨scs_5T1, Or.inl rfl, vv, ?_, ?_⟩
  · unfold scs_5T1
    exact mem_BBs_poly (by norm_num) hP (periodic2_csAdj _ _ _) (periodic2_csAdj _ _ _)
      (by bb_goal vv [])
  · unfold scs_5T1
    rw [taustar_poly (by norm_num) hP]
    exact hneg

/-- `HIJQAHA`. -/
theorem HIJQAHA (tm : Flyspeck.P_main_nonlinear_terminal_v11) :
    scsArrow {scs_5M2} {scs_5T1, scsStabDiag scs_5I2 0 2, scsStabDiag scs_5M1 0 2,
      scsStabDiag scs_5M1 0 3, scsStabDiag scs_5M1 2 4, scs_4M6, scs_4M7, scs_4M8, scs_3T1,
      scs_3T4} := by
  refine arrow_of_mm ?_ ?_ ?_
  · simp only [mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq]
    exact ⟨isScs_5T1, isScs_stab_5I2_02, isScs_stab_5M1_02, isScs_stab_5M1_03,
      isScs_stab_5M1_24, isScs_4M6, isScs_4M7, isScs_4M8, isScs_3T1, isScs_3T4⟩
  · simp only [mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq]
    exact ⟨Scs.basic_mk _ _ _ _, Scs.basic_mk _ _ _ _, Scs.basic_mk _ _ _ _,
      Scs.basic_mk _ _ _ _, Scs.basic_mk _ _ _ _, Scs.basic_mk _ _ _ _, Scs.basic_mk _ _ _ _,
      Scs.basic_mk _ _ _ _, Scs.basic_mk _ _ _ _, Scs.basic_mk _ _ _ _⟩
  intro vv hvv
  obtain ⟨hB, hmin0, hneg⟩ := hvv.1.1
  have hi0 := hvv.1.2
  have hc : cstab = 301 / 100 := scs_consts.2.2.2
  by_cases d1 : dist (vv 0) (vv 2) ≤ cstab
  · exact hij_cut hB hneg (Or.inl d1)
  by_cases d2 : dist (vv 0) (vv 3) ≤ cstab
  · exact hij_cut hB hneg (Or.inr (Or.inl d2))
  by_cases d3 : dist (vv 1) (vv 3) ≤ cstab
  · exact hij_cut hB hneg (Or.inr (Or.inr (Or.inl d3)))
  by_cases d4 : dist (vv 1) (vv 4) ≤ cstab
  · exact hij_cut hB hneg (Or.inr (Or.inr (Or.inr (Or.inl d4))))
  by_cases d5 : dist (vv 2) (vv 4) ≤ cstab
  · exact hij_cut hB hneg (Or.inr (Or.inr (Or.inr (Or.inr d5))))
  obtain ⟨hq, e⟩ := p5_of_BBs hB
  rw [hc] at d1 d2 d3 d4 d5
  have D : PDiag (vv 0) (vv 1) (vv 2) (vv 3) (vv 4) :=
    ⟨not_le.1 d1, not_le.1 d2, not_le.1 d3, not_le.1 d4, not_le.1 d5⟩
  obtain ⟨e1, e2, e3, e4, e5⟩ := hij_core tm hq (by rw [← e]; exact hmin0)
    (by rw [← e]; exact hneg) (by rw [← e]; exact hi0) D
  exact hij_5T1 hB hneg e1 e2 e3 e4 e5

end Kepler.Sample
