/-
Sample port: `NWDGKXH` of `local/MIQMCSN.hl` (with `PWEIWBZ`, `VASYYAU` of `local/VASYYAU.hl`),
not as in Flyspeck.

`scs_4M6` is the quadrilateral with an edge `(0, 1)` in `[2.52, 3.01]`, the other edges in
`[2, 2.52]` and the diagonals at least `3.01`.  A minimizer with a diagonal `3.01` is, perhaps
reflected, a configuration of `scs_4T5`.  Otherwise the deformations of `DeformGen` give the
edges `3.01, 2, 2, 2`, a configuration of `scs_4T3`:

* at most one node is straight (`QB.straight`), and by the reflection the nodes `1`, `2` are not;
* the edge `(1, 2)` is `2` (`q6_bc`), then the edges `(2, 3)`, `(3, 0)` (`q6_cd`, `q6_da`,
  `q6_d_straight`), where a straight node has norm `2`, so that an angle is obtuse and the
  quadrilateral remains convex;
* the edge `(0, 1)` is not `2.52` (`no_quad_849`) and not between its bounds (`long_edge`).
-/
import KeplerSample.DeformGen

namespace Kepler.Sample
open Set Function Real Filter Topology

local macro "cr" : tactic =>
  `(tactic| (simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, PiLp.neg_apply, smul_eq_mul]; ring))

local notation "Q6" => QB (63 / 25) (301 / 100) 2 (63 / 25) 2 (63 / 25) 2 (63 / 25)
local notation "QLe6" => QLe (63 / 25) (301 / 100) 2 (63 / 25) 2 (63 / 25) 2 (63 / 25)
local notation "QIdx6" => QIdx (63 / 25) (301 / 100) 2 (63 / 25) 2 (63 / 25) 2 (63 / 25)

theorem triple_cc (x y : Space) : triple y x (cross y x) = triple x y (cross x y) := by cr

theorem alg_a (d b : Space) (l m : ℝ) :
    triple (l • d + m • b) b (cross d (l • d + m • b)) = l * m * triple d b (cross d b) := by cr

theorem alg_b (c d b : Space) (l m : ℝ) :
    m * triple c d (cross (l • d + m • b) b) =
      -(l * inner ℝ (cross d c) (cross d (l • d + m • b))) := by cr

theorem alg_c (b c a : Space) (p q : ℝ) :
    q * triple b c (cross (p • c + q • a) a) =
      -(p * inner ℝ (cross c b) (cross c (p • c + q • a))) := by cr

/-- A straight node is in the cone on its neighbours, and the other nodes are not straight. -/
theorem QB.straight {l1 h1 l2 h2 l3 h3 l4 h4 : ℝ} {a b c d : Space}
    (h : QB l1 h1 l2 h2 l3 h3 l4 h4 a b c d) (hI : 0 < triple a c (cross a c))
    (hT : triple a b c = 0) (sb : dist a b ≤ 63 / 25 ∨ dist b c ≤ 63 / 25)
    (sd : dist c d ≤ 63 / 25 ∨ dist d a ≤ 63 / 25) :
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
  obtain ⟨α, γ, hα, hγ, hb⟩ := straight_cone h.na h.nb h.nc hI hT
    (by rw [dist_comm b a]; exact eab) ebc (by rw [dist_comm b a]; exact sb)
    (by linarith [h.dac])
  have n3 := opp_not_straight h.na h.nb h.nc h.nd hα hγ hb hI eab.2 ebc.2 ecd eda sd
    (by linarith [h.dac]) (by linarith [h.dbd])
  have T3 : 0 < triple c d a := lt_of_le_of_ne h.t3 (Ne.symm n3)
  obtain ⟨c2, c4⟩ := cone_triples d hb
  exact ⟨α, γ, hα, hγ, hb, by rw [c2]; exact mul_pos hα T3, T3, by rw [c4]; exact mul_pos hγ T3⟩

/-! ### The systems -/

section
variable {a b c d : Space}

theorem mem_4M6 (h : Q6 a b c d) : quad4 a b c d ∈ scs_4M6.BBs := by
  have c1 : dist b a = dist a b := dist_comm _ _
  have c2 : dist c b = dist b c := dist_comm _ _
  have c3 : dist d c = dist c d := dist_comm _ _
  have c4 : dist a d = dist d a := dist_comm _ _
  have c5 : dist c a = dist a c := dist_comm _ _
  have c6 : dist d b = dist b d := dist_comm _ _
  obtain ⟨q1l, q1u⟩ := h.eab
  obtain ⟨q2l, q2u⟩ := h.ebc
  obtain ⟨q3l, q3u⟩ := h.ecd
  obtain ⟨q4l, q4u⟩ := h.eda
  have q5 := h.dac
  have q6 := h.dbd
  have u5 : dist a c ≤ 6 := by
    have := dist_le_norm_add_norm a c
    linarith [h.na.2, h.nc.2]
  have u6 : dist b d ≤ 6 := by
    have := dist_le_norm_add_norm b d
    linarith [h.nb.2, h.nd.2]
  obtain ⟨hh, h8, h8', hc⟩ := scs_consts
  unfold scs_4M6
  refine mem_BBs_poly (by norm_num) h.poly (periodic2_funlist _ _ _) (periodic2_funlist _ _ _) ?_
  intro i hi j hj
  interval_cases i <;> interval_cases j <;>
    simp [funlist, psort, assocD, quad4, c1, c2, c3, c4, c5, c6] <;>
    first
    | done
    | linarith
    | (constructor <;> linarith)

theorem mem_4T5 (h : Q6 a b c d) (e : dist b d = 301 / 100) : quad4 a b c d ∈ scs_4T5.BBs := by
  have c1 : dist b a = dist a b := dist_comm _ _
  have c2 : dist c b = dist b c := dist_comm _ _
  have c3 : dist d c = dist c d := dist_comm _ _
  have c4 : dist a d = dist d a := dist_comm _ _
  have c5 : dist c a = dist a c := dist_comm _ _
  have c6 : dist d b = dist b d := dist_comm _ _
  obtain ⟨q1l, q1u⟩ := h.eab
  obtain ⟨q2l, q2u⟩ := h.ebc
  obtain ⟨q3l, q3u⟩ := h.ecd
  obtain ⟨q4l, q4u⟩ := h.eda
  have q5 := h.dac
  have u5 : dist a c ≤ 6 := by
    have := dist_le_norm_add_norm a c
    linarith [h.na.2, h.nc.2]
  obtain ⟨hh, h8, h8', hc⟩ := scs_consts
  unfold scs_4T5
  refine mem_BBs_poly (by norm_num) h.poly (periodic2_funlist _ _ _) (periodic2_funlist _ _ _) ?_
  intro i hi j hj
  interval_cases i <;> interval_cases j <;>
    simp [funlist, psort, assocD, quad4, c1, c2, c3, c4, c5, c6] <;>
    first
    | done
    | linarith
    | (constructor <;> linarith)

theorem mem_4T3 (h : Q6 a b c d) (e1 : dist a b = 301 / 100) (e2 : dist b c = 2)
    (e3 : dist c d = 2) (e4 : dist d a = 2) : quad4 a b c d ∈ scs_4T3.BBs := by
  have c1 : dist b a = dist a b := dist_comm _ _
  have c2 : dist c b = dist b c := dist_comm _ _
  have c3 : dist d c = dist c d := dist_comm _ _
  have c4 : dist a d = dist d a := dist_comm _ _
  have c5 : dist c a = dist a c := dist_comm _ _
  have c6 : dist d b = dist b d := dist_comm _ _
  have q5 := h.dac
  have q6 := h.dbd
  have u5 : dist a c ≤ 6 := by
    have := dist_le_norm_add_norm a c
    linarith [h.na.2, h.nc.2]
  have u6 : dist b d ≤ 6 := by
    have := dist_le_norm_add_norm b d
    linarith [h.nb.2, h.nd.2]
  obtain ⟨hh, h8, h8', hc⟩ := scs_consts
  unfold scs_4T3
  refine mem_BBs_poly (by norm_num) h.poly (periodic2_funlist _ _ _) (periodic2_funlist _ _ _) ?_
  intro i hi j hj
  interval_cases i <;> interval_cases j <;>
    simp [funlist, psort, assocD, quad4, c1, c2, c3, c4, c5, c6] <;>
    first
    | done
    | linarith
    | (constructor <;> linarith)

theorem taustar_4M6 (hP : PolyCond 4 (quad4 a b c d)) :
    scs_4M6.taustar (quad4 a b c d) = tauQ a b c d - 0.513 := by
  unfold scs_4M6 tauQ
  exact taustar_poly (by norm_num) hP _ _ _

theorem taustar_4T5 (hP : PolyCond 4 (quad4 a b c d)) :
    scs_4T5.taustar (quad4 a b c d) = tauQ a b c d - 0.513 := by
  unfold scs_4T5 tauQ
  exact taustar_poly (by norm_num) hP _ _ _

theorem taustar_4T3 (hP : PolyCond 4 (quad4 a b c d)) :
    scs_4T3.taustar (quad4 a b c d) = tauQ a b c d - 0.513 := by
  unfold scs_4T3 tauQ
  exact taustar_poly (by norm_num) hP _ _ _

end

/-- A configuration of `scs_4M6` is a quadrilateral `Q6`. -/
theorem q6_of_BBs {vv : ℕ → Space} (hvv : vv ∈ scs_4M6.BBs) :
    Q6 (vv 0) (vv 1) (vv 2) (vv 3) ∧ vv = quad4 (vv 0) (vv 1) (vv 2) (vv 3) := by
  have hP := poly_of_BBs isScs_4M6 (by norm_num) hvv
  unfold scs_4M6 at hvv
  have H := BBs_dist hvv
  have h01 := H 0 1
  have h12 := H 1 2
  have h23 := H 2 3
  have h30 := H 3 0
  have h02 := H 0 2
  have h13 := H 1 3
  simp [funlist, psort, assocD] at h01 h12 h23 h30 h02 h13
  obtain ⟨hh, h8, h8', hc⟩ := scs_consts
  have nn : ∀ i, 2 ≤ ‖vv i‖ ∧ ‖vv i‖ ≤ 63 / 25 := by
    intro i
    have := annulus_norm (hP.2.1 i)
    exact ⟨this.1, by linarith [this.2]⟩
  have p4 : vv 4 = vv 0 := hP.1 0
  have t4 := hP.2.2.2.2 3 1
  rw [show (3 : ℕ) + 1 = 4 from rfl, p4] at t4
  refine ⟨⟨nn 0, nn 1, nn 2, nn 3, ⟨by linarith [h01.1], by linarith [h01.2]⟩,
    ⟨by linarith [h12.1], by linarith [h12.2]⟩, ⟨by linarith [h23.1], by linarith [h23.2]⟩,
    ⟨by linarith [h30.1], by linarith [h30.2]⟩, by linarith [h02.1], by linarith [h13.1],
    hP.2.2.2.2 0 2, hP.2.2.2.2 1 3, hP.2.2.2.2 2 0, t4, by norm_num, by norm_num⟩, ?_⟩
  funext i
  rw [periodic_mod hP.1 i]
  have hm : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  rcases hm with h | h | h | h <;> simp [quad4, h]

open Classical in
theorem ncard4 (P : ℕ → Prop) : {i | i < 4 ∧ P i}.ncard =
    (if P 0 then 1 else 0) + (if P 1 then 1 else 0) + (if P 2 then 1 else 0) +
      (if P 3 then 1 else 0) := by
  have : {i | i < 4 ∧ P i} = ↑((Finset.range 4).filter P) := by
    ext i
    simp
  rw [this, Set.ncard_coe_finset, Finset.card_filter, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]

theorem ite_iff {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) :
    (if p then 1 else 0 : ℕ) = if q then 1 else 0 := by
  by_cases hq : q
  · have hp := h.2 hq
    simp [hp, hq]
  · have hp := mt h.1 hq
    simp [hp, hq]

theorem add4 {x1 x2 x3 x4 y1 y2 y3 y4 : ℕ} (e1 : x1 = y1) (e2 : x2 = y2) (e3 : x3 = y3)
    (e4 : x4 = y4) : x1 + x2 + x3 + x4 = y1 + y2 + y3 + y4 := by
  rw [e1, e2, e3, e4]

theorem bbindex_4M6 (a b c d : Space) :
    scs_4M6.BBindex (quad4 a b c d) = idxQ (63 / 25) 2 2 2 a b c d := by
  unfold Scs.BBindex idxQ
  have hk : scs_4M6.k = 4 := rfl
  have hh := two_h0_eq'
  rw [hk, ncard4]
  refine add4 (ite_iff ?_) (ite_iff ?_) (ite_iff ?_) (ite_iff ?_) <;>
    simp [scs_4M6, mkUnadorned, funlist, psort, assocD, quad4, hh, eq_comm]

/-! ### The edges of a minimizer -/

section
variable {a b c d : Space}

theorem q6_indep (h : Q6 a b c d) :
    0 < triple a c (cross a c) ∧ 0 < triple b d (cross b d) :=
  ⟨diag_indep h.na h.nc h.nd.1 h.eda.2 (by rw [dist_comm]; exact h.ecd.2) (by linarith [h.dac]),
    diag_indep h.nb h.nd h.nc.1 (by rw [dist_comm]; exact h.ebc.2) h.ecd.2
      (by linarith [h.dbd])⟩

theorem q6_a_straight (h : Q6 a b c d) (T4 : triple d a b = 0) :
    ∃ l m : ℝ, 0 < l ∧ 0 < m ∧ a = l • d + m • b := by
  have hJ' : 0 < triple d b (cross d b) := by rw [triple_cc b d]; exact (q6_indep h).2
  obtain ⟨l, m, hl, hm, ha, -⟩ :=
    h.rot.rot.rot.straight hJ' T4 (Or.inl h.eda.2) (Or.inl h.ebc.2)
  exact ⟨l, m, hl, hm, ha⟩

theorem q6_bc (tm : Flyspeck.P_main_nonlinear_terminal_v11) (h : Q6 a b c d)
    (hmin : QLe6 a b c d) (hbd : 301 / 100 < dist b d) (T1 : 0 < triple a b c)
    (T2 : 0 < triple b c d) : dist b c = 2 := by
  obtain ⟨hI, hJ⟩ := q6_indep h
  refine move_b tm h hmin hbd le_rfl hI T1 (Or.inl T2) ?_
  rcases eq_or_lt_of_le h.t4 with e | e
  · obtain ⟨l, m, hl, hm, ha⟩ := q6_a_straight h e.symm
    refine Or.inr ⟨e.symm, ?_⟩
    have := alg_a d b l m
    rw [← ha] at this
    rw [this, triple_cc b d]
    exact mul_pos (mul_pos hl hm) hJ
  · exact Or.inl e

theorem q6_cd (tm : Flyspeck.P_main_nonlinear_terminal_v11) (h : Q6 a b c d)
    (hmin : QLe6 a b c d) (hac : 301 / 100 < dist a c) (T1 : 0 < triple a b c)
    (T2 : 0 < triple b c d) (T3 : 0 < triple c d a) : dist c d = 2 :=
  move_b tm h.rot hmin.rot (by rw [dist_comm]; exact hac) le_rfl (q6_indep h).2 T2 (Or.inl T3)
    (Or.inl T1)

theorem q6_da (tm : Flyspeck.P_main_nonlinear_terminal_v11) (h : Q6 a b c d)
    (hmin : QLe6 a b c d) (hac : 301 / 100 < dist a c) (hbd : 301 / 100 < dist b d)
    (T2 : 0 < triple b c d) (T3 : 0 < triple c d a) (ecd : dist c d = 2) : dist d a = 2 := by
  obtain ⟨hI, hJ⟩ := q6_indep h
  have hI' : 0 < triple c a (cross c a) := by rw [triple_cc a c]; exact hI
  have hJ' : 0 < triple d b (cross d b) := by rw [triple_cc b d]; exact hJ
  have hdb : 301 / 100 < dist d b := by rw [dist_comm]; exact hbd
  rcases eq_or_lt_of_le h.t4 with e | e
  · obtain ⟨l, m, hl, hm, ha⟩ := q6_a_straight h e.symm
    rcases straight_norm h.rot.rot.rot hmin.rot.rot.rot hac hl hm ha hJ' (by norm_num)
      (by norm_num) with n | ⟨k, -⟩
    · have ob := obtuse_inner tm h.nd n h.nc (by rw [dist_comm]; exact ecd) h.eda
        (by linarith [h.dac])
      refine move_b tm h.rot.rot hmin.rot.rot hdb le_rfl hI' T3 (Or.inr ⟨e.symm, ?_⟩) (Or.inl T2)
      have key := alg_b c d b l m
      rw [← ha] at key
      by_contra hc
      have k1 := mul_nonneg hm.le (neg_nonneg.2 (not_lt.1 hc))
      have k2 := mul_pos hl (neg_pos.2 ob)
      linarith
    · exact k
  · exact move_b tm h.rot.rot hmin.rot.rot hdb le_rfl hI' T3 (Or.inl e) (Or.inl T2)

theorem q6_d_straight (tm : Flyspeck.P_main_nonlinear_terminal_v11) (h : Q6 a b c d)
    (hmin : QLe6 a b c d) (hidx : QIdx6 a b c d) (hac : 301 / 100 < dist a c)
    (hbd : 301 / 100 < dist b d) (T2 : 0 < triple b c d) (T3 : triple c d a = 0)
    (ebc : dist b c = 2) : dist c d = 2 ∧ dist d a = 2 := by
  obtain ⟨hI, hJ⟩ := q6_indep h
  have hI' : 0 < triple c a (cross c a) := by rw [triple_cc a c]; exact hI
  have hdb : 301 / 100 < dist d b := by rw [dist_comm]; exact hbd
  obtain ⟨p, q, hp, hq, hd, U4, U1, U2⟩ :=
    h.rot.rot.straight hI' T3 (Or.inl h.ecd.2) (Or.inr h.ebc.2)
  rcases straight_norm h.rot.rot hmin.rot.rot hdb hp hq hd hI' (by norm_num) (by norm_num)
    with n | k
  · have ob := obtuse_inner tm h.nc n h.nb (by rw [dist_comm]; exact ebc) h.ecd
      (by rw [dist_comm]; exact h.dbd)
    have ecd : dist c d = 2 := by
      refine move_b tm h.rot hmin.rot (by rw [dist_comm]; exact hac) le_rfl hJ T2
        (Or.inr ⟨T3, ?_⟩) (Or.inl U1)
      have key := alg_c b c a p q
      rw [← hd] at key
      by_contra hc
      have k1 := mul_nonneg hq.le (neg_nonneg.2 (not_lt.1 hc))
      have k2 := mul_pos hp (neg_pos.2 ob)
      linarith
    exact ⟨ecd, (straight_idx h.rot.rot hidx.rot.rot hdb hp hq hd hI' (by norm_num)
      (by norm_num)).1 ecd⟩
  · exact k

theorem q6_ab (tm : Flyspeck.P_main_nonlinear_terminal_v11) (h : Q6 a b c d)
    (hmin : QLe6 a b c d) (hidx : QIdx6 a b c d) (hac : 301 / 100 < dist a c)
    (hbd : 301 / 100 < dist b d) (T1 : 0 < triple a b c) (T2 : 0 < triple b c d)
    (ebc : dist b c = 2) (ecd : dist c d = 2) (eda : dist d a = 2) :
    dist a b = 301 / 100 := by
  obtain ⟨hI, hJ⟩ := q6_indep h
  have hJ' : 0 < triple d b (cross d b) := by rw [triple_cc b d]; exact hJ
  have u5 : dist a c ≤ 6 := by
    have := dist_le_norm_add_norm a c
    linarith [h.na.2, h.nc.2]
  have u6 : dist b d ≤ 6 := by
    have := dist_le_norm_add_norm b d
    linarith [h.nb.2, h.nd.2]
  have no : dist a b ≠ 63 / 25 := fun e => no_quad_849 tm e ebc ecd eda ⟨h.dac, u5⟩ ⟨h.dbd, u6⟩
  rcases eq_or_lt_of_le h.t4 with e | e
  · obtain ⟨l, m, hl, hm, ha⟩ := q6_a_straight h e.symm
    exact absurd ((straight_idx h.rot.rot.rot hidx.rot.rot.rot hac hl hm ha hJ' (by norm_num)
      (by norm_num)).1 eda) no
  · by_contra hne
    exact long_edge tm h hmin hbd hI T1 T2 e (lt_of_le_of_ne h.eab.1 (Ne.symm no))
      (lt_of_le_of_ne h.eab.2 hne)

theorem q6_main (tm : Flyspeck.P_main_nonlinear_terminal_v11) (h : Q6 a b c d)
    (hmin : QLe6 a b c d) (hidx : QIdx6 a b c d) (hac : 301 / 100 < dist a c)
    (hbd : 301 / 100 < dist b d) (T1 : 0 < triple a b c) (T2 : 0 < triple b c d) :
    dist a b = 301 / 100 ∧ dist b c = 2 ∧ dist c d = 2 ∧ dist d a = 2 := by
  have ebc := q6_bc tm h hmin hbd T1 T2
  have h34 : dist c d = 2 ∧ dist d a = 2 := by
    rcases eq_or_lt_of_le h.t3 with e | e
    · exact q6_d_straight tm h hmin hidx hac hbd T2 e.symm ebc
    · have ecd := q6_cd tm h hmin hac T1 T2 e
      exact ⟨ecd, q6_da tm h hmin hac hbd T2 e ecd⟩
  exact ⟨q6_ab tm h hmin hidx hac hbd T1 T2 ebc h34.1 h34.2, ebc, h34⟩

/-- `PWEIWBZ`: the edges of a minimizer whose diagonals are longer than `3.01`. -/
theorem q6_edges (tm : Flyspeck.P_main_nonlinear_terminal_v11) (h : Q6 a b c d)
    (hmin : QLe6 a b c d) (hidx : QIdx6 a b c d) (hac : 301 / 100 < dist a c)
    (hbd : 301 / 100 < dist b d) :
    dist a b = 301 / 100 ∧ dist b c = 2 ∧ dist c d = 2 ∧ dist d a = 2 := by
  obtain ⟨hI, hJ⟩ := q6_indep h
  by_cases T : 0 < triple a b c ∧ 0 < triple b c d
  · exact q6_main tm h hmin hidx hac hbd T.1 T.2
  have T' : 0 < triple d a b ∧ 0 < triple c d a := by
    rcases eq_or_lt_of_le h.t1 with e | e
    · obtain ⟨-, -, -, -, -, -, U3, U4⟩ :=
        h.straight hI e.symm (Or.inr h.ebc.2) (Or.inl h.ecd.2)
      exact ⟨U4, U3⟩
    · rcases eq_or_lt_of_le h.t2 with e2 | e2
      · obtain ⟨-, -, -, -, -, U3, U4, -⟩ :=
          h.rot.straight hJ e2.symm (Or.inl h.ebc.2) (Or.inl h.eda.2)
        exact ⟨U4, U3⟩
      · exact absurd ⟨e, e2⟩ T
  have r1 : triple (-b) (-a) (-d) = triple d a b := by cr
  have r2 : triple (-a) (-d) (-c) = triple c d a := by cr
  obtain ⟨k1, k2, k3, k4⟩ := q6_main tm h.refl hmin.refl hidx.refl
    (by rw [dist_neg_neg]; exact hbd) (by rw [dist_neg_neg]; exact hac)
    (by rw [r1]; exact T'.1) (by rw [r2]; exact T'.2)
  rw [dist_neg_neg] at k1 k2 k3 k4
  exact ⟨by rw [dist_comm]; exact k1, by rw [dist_comm]; exact k4, by rw [dist_comm]; exact k3,
    by rw [dist_comm]; exact k2⟩

/-- A minimizer of `scs_4M6` gives a configuration of `scs_4T3` or of `scs_4T5`. -/
theorem nwd_core (tm : Flyspeck.P_main_nonlinear_terminal_v11) (h : Q6 a b c d)
    (hmin0 : ∀ ww ∈ scs_4M6.BBs, scs_4M6.taustar (quad4 a b c d) ≤ scs_4M6.taustar ww)
    (hneg : scs_4M6.taustar (quad4 a b c d) < 0)
    (hi0 : scs_4M6.BBindex (quad4 a b c d) = scs_4M6.BBindexMin) :
    ∃ t ∈ ({scs_4T3, scs_4T5} : Set Scs), ∃ ww ∈ t.BBs, t.taustar ww < 0 := by
  have tq := taustar_4M6 h.poly
  have hmin : QLe6 a b c d := by
    intro a' b' c' d' h'
    have := hmin0 _ (mem_4M6 h')
    rw [tq, taustar_4M6 h'.poly] at this
    linarith
  have hidx : QIdx6 a b c d := by
    intro a' b' c' d' h' et
    have hp : quad4 a' b' c' d' ∈ scs_4M6.BBprime := by
      refine ⟨mem_4M6 h', fun ww hww => ?_, ?_⟩
      · rw [taustar_4M6 h'.poly, et, ← tq]
        exact hmin0 ww hww
      · rw [taustar_4M6 h'.poly, et, ← tq]
        exact hneg
    have := Nat.sInf_le (Set.mem_image_of_mem scs_4M6.BBindex hp)
    rw [← bbindex_4M6 a b c d, ← bbindex_4M6 a' b' c' d', hi0]
    exact this
  rw [tq] at hneg
  by_cases hbd : dist b d = 301 / 100
  · exact ⟨scs_4T5, Or.inr rfl, _, mem_4T5 h hbd, by rw [taustar_4T5 h.poly]; exact hneg⟩
  by_cases hac : dist a c = 301 / 100
  · refine ⟨scs_4T5, Or.inr rfl, _, mem_4T5 h.refl (by rw [dist_neg_neg]; exact hac), ?_⟩
    rw [taustar_4T5 h.refl.poly, tauQ_refl]
    exact hneg
  obtain ⟨e1, e2, e3, e4⟩ := q6_edges tm h hmin hidx (lt_of_le_of_ne h.dac (Ne.symm hac))
    (lt_of_le_of_ne h.dbd (Ne.symm hbd))
  exact ⟨scs_4T3, Or.inl rfl, _, mem_4T3 h e1 e2 e3 e4, by rw [taustar_4T3 h.poly]; exact hneg⟩

end

/-- `NWDGKXH`. -/
theorem NWDGKXH (tm : Flyspeck.P_main_nonlinear_terminal_v11) :
    scsArrow {scs_4M6} {scs_4T3, scs_4T5} := by
  refine arrow_of_mm ?_ ?_ ?_
  · simp only [mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq]
    exact ⟨isScs_4T3, isScs_4T5⟩
  · simp only [mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq]
    exact ⟨Scs.basic_mk _ _ _ _, Scs.basic_mk _ _ _ _⟩
  intro vv hvv
  obtain ⟨hB, hmin0, hneg⟩ := hvv.1.1
  have hi0 := hvv.1.2
  obtain ⟨hq, e⟩ := q6_of_BBs hB
  exact nwd_core tm hq (by rw [← e]; exact hmin0) (by rw [← e]; exact hneg)
    (by rw [← e]; exact hi0)

end Kepler.Sample
