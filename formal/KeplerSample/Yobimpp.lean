/-
Sample port: `YOBIMPP` of `local/MIQMCSN.hl` (`MIN_NOT_STAND_4M7`, with `VASYYAU`, `WKZZEEH` of
`local/VASYYAU.hl`), not as in Flyspeck.

`scs_4M7` is the quadrilateral with the edges `(0, 1)`, `(1, 2)` in `[2.52, 3.01]`, the other
edges in `[2, 2.52]` and the diagonals at least `3.01`.  A configuration with a diagonal `3.01`
is cut into two triangles (`yob_cut13`, `yob_cut02`).  Otherwise an edge `(0, 1)` or `(1, 2)` of
a minimizer is `2.52` (`q7_claim`), and the minimizer, perhaps reflected, is a configuration of
`scs_4M6`:

* if the node `1` is straight, it has norm `2` and the edges at the node `3` are `2`, against
  the triangle inequality of the angles at the origin (`q7_b`, `arc_contra`);
* if the node `0` is straight, its edges have their least lengths (`q7_a`); the node `2` is the
  same by the reflection;
* otherwise the edge `(0, 1)` is `3.01` or `2.52` (`long_edge`), and if it is `3.01` the edge
  `(1, 2)` is `2.52` by the inequality `6843920790` (`q7_c`, `move_b2`).
-/
import KeplerSample.DeformAngle

namespace Kepler.Sample
open Set Function Real Filter Topology

local macro "cr" : tactic =>
  `(tactic| (simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, PiLp.neg_apply, smul_eq_mul]; ring))

local notation "Q6" => QB (63 / 25) (301 / 100) 2 (63 / 25) 2 (63 / 25) 2 (63 / 25)
local notation "Q7" => QB (63 / 25) (301 / 100) (63 / 25) (301 / 100) 2 (63 / 25) 2 (63 / 25)
local notation "QLe7" =>
  QLe (63 / 25) (301 / 100) (63 / 25) (301 / 100) 2 (63 / 25) 2 (63 / 25)
local notation "QIdx7" =>
  QIdx (63 / 25) (301 / 100) (63 / 25) (301 / 100) 2 (63 / 25) 2 (63 / 25)

/-! ### The system -/

section
variable {a b c d : Space}

theorem mem_4M7 (h : Q7 a b c d) : quad4 a b c d ∈ scs_4M7.BBs := by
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
  unfold scs_4M7
  refine mem_BBs_poly (by norm_num) h.poly (periodic2_funlist _ _ _) (periodic2_funlist _ _ _) ?_
  intro i hi j hj
  interval_cases i <;> interval_cases j <;>
    simp [funlist, psort, assocD, quad4, c1, c2, c3, c4, c5, c6] <;>
    first
    | done
    | (constructor <;> linarith)

theorem taustar_4M7 (hP : PolyCond 4 (quad4 a b c d)) :
    scs_4M7.taustar (quad4 a b c d) = tauQ a b c d - 0.513 := by
  unfold scs_4M7 tauQ
  exact taustar_poly (by norm_num) hP _ _ _

theorem q6_of_q7 (h : Q7 a b c d) (e : dist b c = 63 / 25) : Q6 a b c d :=
  ⟨h.na, h.nb, h.nc, h.nd, h.eab, ⟨by linarith [h.ebc.1], e.le⟩, h.ecd, h.eda, h.dac, h.dbd,
    h.t1, h.t2, h.t3, h.t4, by norm_num, by norm_num⟩

end

/-- A configuration of `scs_4M7` is a quadrilateral `Q7`. -/
theorem q7_of_BBs {vv : ℕ → Space} (hvv : vv ∈ scs_4M7.BBs) :
    Q7 (vv 0) (vv 1) (vv 2) (vv 3) ∧ vv = quad4 (vv 0) (vv 1) (vv 2) (vv 3) := by
  have hP := poly_of_BBs isScs_4M7 (by norm_num) hvv
  unfold scs_4M7 at hvv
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

theorem bbindex_4M7 (a b c d : Space) :
    scs_4M7.BBindex (quad4 a b c d) = idxQ (63 / 25) (63 / 25) 2 2 a b c d := by
  unfold Scs.BBindex idxQ
  have hk : scs_4M7.k = 4 := rfl
  have hh := two_h0_eq'
  rw [hk, ncard4]
  refine add4 (ite_iff ?_) (ite_iff ?_) (ite_iff ?_) (ite_iff ?_) <;>
    simp [scs_4M7, mkUnadorned, funlist, psort, assocD, quad4, hh, eq_comm]

/-- A configuration of `scs_4M7` with the diagonal `(1, 3)` at most `3.01`. -/
theorem yob_cut13 {vv : ℕ → Space} (hvv : vv ∈ scs_4M7.BBs) (hneg : scs_4M7.taustar vv < 0)
    (h' : dist (vv 1) (vv 3) ≤ cstab) :
    ∃ t ∈ ({scs_4M6, scs_3T3, scs_3M1, scs_3T4} : Set Scs), ∃ ww ∈ t.BBs, t.taustar ww < 0 := by
  have hP := poly_of_BBs isScs_4M7 (by norm_num) hvv
  unfold scs_4M7 at hvv hneg
  rw [taustar_poly (by norm_num) hP] at hneg
  have H := BBs_dist hvv
  bb_facts H
  obtain ⟨hh, h8, h8', hc⟩ := scs_consts
  have hS := quad_slice_13 hP (poly_nc hP 1 3 (by linarith) (by linarith))
  by_cases ht : tau3 (vv 3) (vv 0) (vv 1) < 0.2759
  · exact tri_target (x := vv 3) (y := vv 0) (z := vv 1) (Or.inr (Or.inr (Or.inr rfl)))
      (hP.2.1 3) (hP.2.1 0) (hP.2.1 1) (by bb_goal vv []) ht
  · exact tri_target (x := vv 2) (y := vv 3) (z := vv 1) (Or.inr (Or.inr (Or.inr rfl)))
      (hP.2.1 2) (hP.2.1 3) (hP.2.1 1) (by bb_goal vv []) (by rw [← tau3_rot]; linarith)

/-- A configuration of `scs_4M7` with the diagonal `(0, 2)` at most `3.01`. -/
theorem yob_cut02 {vv : ℕ → Space} (hvv : vv ∈ scs_4M7.BBs) (hneg : scs_4M7.taustar vv < 0)
    (h' : dist (vv 0) (vv 2) ≤ cstab) :
    ∃ t ∈ ({scs_4M6, scs_3T3, scs_3M1, scs_3T4} : Set Scs), ∃ ww ∈ t.BBs, t.taustar ww < 0 := by
  have hP := poly_of_BBs isScs_4M7 (by norm_num) hvv
  unfold scs_4M7 at hvv hneg
  rw [taustar_poly (by norm_num) hP] at hneg
  have H := BBs_dist hvv
  bb_facts H
  obtain ⟨hh, h8, h8', hc⟩ := scs_consts
  have hS := quad_slice_02 hP (poly_nc hP 0 2 (by linarith) (by linarith))
  by_cases ht : tau3 (vv 0) (vv 1) (vv 2) < 0.476
  · exact tri_target (x := vv 0) (y := vv 1) (z := vv 2) (Or.inr (Or.inl rfl)) (hP.2.1 0)
      (hP.2.1 1) (hP.2.1 2) (by bb_goal vv []) ht
  · exact tri_target (x := vv 0) (y := vv 2) (z := vv 3) (Or.inr (Or.inr (Or.inl rfl)))
      (hP.2.1 0) (hP.2.1 2) (hP.2.1 3) (by bb_goal vv []) (by rw [tau3_rot]; linarith)

/-! ### The edges of a minimizer -/

section
variable {a b c d : Space}

theorem q7_indep (h : Q7 a b c d) :
    0 < triple a c (cross a c) ∧ 0 < triple b d (cross b d) :=
  ⟨diag_indep h.na h.nc h.nd.1 h.eda.2 (by rw [dist_comm]; exact h.ecd.2) (by linarith [h.dac]),
    diag_indep2 h.nb h.nd h.nc.1 (by rw [dist_comm]; exact h.ebc.2) h.ecd.2
      (by linarith [h.dbd])⟩

/-- The node `b`, with two long edges, is not straight. -/
theorem q7_b (tm : Flyspeck.P_main_nonlinear_terminal_v11) (h : Q7 a b c d)
    (hmin : QLe7 a b c d) (hac : 301 / 100 < dist a c) (hbd : 301 / 100 < dist b d)
    (T1 : triple a b c = 0) (hab : 63 / 25 < dist a b) (hbc : 63 / 25 < dist b c) : False := by
  obtain ⟨hI, hJ⟩ := q7_indep h
  have hI' : 0 < triple c a (cross c a) := by rw [triple_cc a c]; exact hI
  obtain ⟨α, γ, hα, hγ, hb, T2, T3, T4⟩ :=
    h.straight2 hI T1 (Or.inr (Or.inr ⟨h.eda.2, h.ecd.2⟩)) (Or.inl h.ecd.2)
  rcases straight_norm h hmin hbd hα hγ hb hI (by norm_num) (by norm_num) with n | ⟨k, -⟩
  · have ecd : dist c d = 2 := by
      refine move_b tm h.rot hmin.rot (by rw [dist_comm]; exact hac) le_rfl hJ T2 (Or.inl T3)
        (Or.inr ⟨T1, ?_⟩)
      have key := alg_a a c α γ
      rw [← hb] at key
      rw [key]
      exact mul_pos (mul_pos hα hγ) hI
    have eda : dist d a = 2 :=
      move_b tm h.rot.rot hmin.rot.rot (by rw [dist_comm]; exact hbd) le_rfl hI' T3 (Or.inl T4)
        (Or.inl T2)
    exact arc_contra hα hγ hb n h.na h.nc h.nd.1 (by linarith) (by linarith) eda ecd
  · linarith

/-- The node `a` is not straight, when the edge `(a, b)` is more than `2.52`. -/
theorem q7_a (tm : Flyspeck.P_main_nonlinear_terminal_v11) (h : Q7 a b c d)
    (hmin : QLe7 a b c d) (hidx : QIdx7 a b c d) (hac : 301 / 100 < dist a c)
    (hbd : 301 / 100 < dist b d) (T4 : triple d a b = 0) (hab : 63 / 25 < dist a b) :
    False := by
  obtain ⟨hI, hJ⟩ := q7_indep h
  have hI' : 0 < triple c a (cross c a) := by rw [triple_cc a c]; exact hI
  have hJ' : 0 < triple d b (cross d b) := by rw [triple_cc b d]; exact hJ
  obtain ⟨l, m, hl, hm, ha, T1, T2, T3⟩ :=
    h.rot.rot.rot.straight2 hJ' T4 (Or.inl h.eda.2) (Or.inr (Or.inl h.ecd.2))
  rcases straight_norm h.rot.rot.rot hmin.rot.rot.rot hac hl hm ha hJ' (by norm_num)
    (by norm_num) with n | ⟨-, k⟩
  · have ecd : dist c d = 2 :=
      move_b tm h.rot hmin.rot (by rw [dist_comm]; exact hac) le_rfl hJ T2 (Or.inl T3)
        (Or.inl T1)
    have ob := obtuse_inner tm h.nd n h.nc (by rw [dist_comm]; exact ecd) h.eda
      (by linarith [h.dac])
    have eda : dist d a = 2 := by
      refine move_b tm h.rot.rot hmin.rot.rot (by rw [dist_comm]; exact hbd) le_rfl hI' T3
        (Or.inr ⟨T4, ?_⟩) (Or.inl T2)
      have key := alg_b c d b l m
      rw [← ha] at key
      by_contra hc
      have k1 := mul_nonneg hm.le (neg_nonneg.2 (not_lt.1 hc))
      have k2 := mul_pos hl (neg_pos.2 ob)
      linarith
    have := (straight_idx h.rot.rot.rot hidx.rot.rot.rot hac hl hm ha hJ' (by norm_num)
      (by norm_num)).1 eda
    linarith
  · linarith

/-- `WKZZEEH`: when the nodes `a`, `b`, `c` are not straight. -/
theorem q7_c (tm : Flyspeck.P_main_nonlinear_terminal_v11) (h : Q7 a b c d)
    (hmin : QLe7 a b c d) (hbd : 301 / 100 < dist b d) (T1 : 0 < triple a b c)
    (T2 : 0 < triple b c d) (T4 : 0 < triple d a b) (hab : 63 / 25 < dist a b) :
    dist b c = 63 / 25 := by
  obtain ⟨hI, hJ⟩ := q7_indep h
  have e : dist a b = 301 / 100 := by
    by_contra hne
    exact long_edge tm h hmin hbd hI T1 T2 T4 hab (lt_of_le_of_ne h.eab.2 hne)
  exact move_b2 tm h hmin hbd (by rw [e]; norm_num)
    (xrr_diag_le h.na.1 h.nc.1 h.nd.1 h.eda.2 (by rw [dist_comm]; exact h.ecd.2)) hI T1
    (Or.inl T2) (Or.inl T4)

/-- `MIN_NOT_STAND_4M7`. -/
theorem q7_claim (tm : Flyspeck.P_main_nonlinear_terminal_v11) (h : Q7 a b c d)
    (hmin : QLe7 a b c d) (hidx : QIdx7 a b c d) (hac : 301 / 100 < dist a c)
    (hbd : 301 / 100 < dist b d) : dist a b = 63 / 25 ∨ dist b c = 63 / 25 := by
  by_contra hcon
  rw [not_or] at hcon
  have hab : 63 / 25 < dist a b := lt_of_le_of_ne h.eab.1 (Ne.symm hcon.1)
  have hbc : 63 / 25 < dist b c := lt_of_le_of_ne h.ebc.1 (Ne.symm hcon.2)
  rcases eq_or_lt_of_le h.t1 with e | T1
  · exact q7_b tm h hmin hac hbd e.symm hab hbc
  rcases eq_or_lt_of_le h.t4 with e | T4
  · exact q7_a tm h hmin hidx hac hbd e.symm hab
  rcases eq_or_lt_of_le h.t2 with e | T2
  · have r4 : triple (-d) (-c) (-b) = triple b c d := by cr
    exact q7_a tm h.refl.rot.rot.rot hmin.refl.rot.rot.rot hidx.refl.rot.rot.rot
      (by rw [dist_neg_neg, dist_comm]; exact hac) (by rw [dist_neg_neg]; exact hbd)
      (by rw [r4]; exact e.symm) (by rw [dist_neg_neg, dist_comm]; exact hbc)
  · exact hcon.2 (q7_c tm h hmin hbd T1 T2 T4 hab)

/-- A minimizer of `scs_4M7` with diagonals longer than `3.01` gives a configuration of
`scs_4M6`. -/
theorem yob_core (tm : Flyspeck.P_main_nonlinear_terminal_v11) (h : Q7 a b c d)
    (hmin0 : ∀ ww ∈ scs_4M7.BBs, scs_4M7.taustar (quad4 a b c d) ≤ scs_4M7.taustar ww)
    (hneg : scs_4M7.taustar (quad4 a b c d) < 0)
    (hi0 : scs_4M7.BBindex (quad4 a b c d) = scs_4M7.BBindexMin)
    (hac : 301 / 100 < dist a c) (hbd : 301 / 100 < dist b d) :
    ∃ t ∈ ({scs_4M6, scs_3T3, scs_3M1, scs_3T4} : Set Scs), ∃ ww ∈ t.BBs, t.taustar ww < 0 := by
  have tq := taustar_4M7 h.poly
  have hmin : QLe7 a b c d := by
    intro a' b' c' d' h'
    have := hmin0 _ (mem_4M7 h')
    rw [tq, taustar_4M7 h'.poly] at this
    linarith
  have hidx : QIdx7 a b c d := by
    intro a' b' c' d' h' et
    have hp : quad4 a' b' c' d' ∈ scs_4M7.BBprime := by
      refine ⟨mem_4M7 h', fun ww hww => ?_, ?_⟩
      · rw [taustar_4M7 h'.poly, et, ← tq]
        exact hmin0 ww hww
      · rw [taustar_4M7 h'.poly, et, ← tq]
        exact hneg
    have := Nat.sInf_le (Set.mem_image_of_mem scs_4M7.BBindex hp)
    rw [← bbindex_4M7 a b c d, ← bbindex_4M7 a' b' c' d', hi0]
    exact this
  rw [tq] at hneg
  rcases q7_claim tm h hmin hidx hac hbd with e | e
  · have h' := h.refl.rot.rot.rot
    refine ⟨scs_4M6, Or.inl rfl, _,
      mem_4M6 (q6_of_q7 h' (by rw [dist_neg_neg, dist_comm]; exact e)), ?_⟩
    rw [taustar_4M6 h'.poly, tauQ_rot, tauQ_refl]
    exact hneg
  · exact ⟨scs_4M6, Or.inl rfl, _, mem_4M6 (q6_of_q7 h e), by
      rw [taustar_4M6 h.poly]; exact hneg⟩

end

/-- `YOBIMPP`. -/
theorem YOBIMPP (tm : Flyspeck.P_main_nonlinear_terminal_v11) :
    scsArrow {scs_4M7} {scs_4M6, scs_3T3, scs_3M1, scs_3T4} := by
  refine arrow_of_mm ?_ ?_ ?_
  · simp only [mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq]
    exact ⟨isScs_4M6, isScs_3T3, isScs_3M1, isScs_3T4⟩
  · simp only [mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq]
    exact ⟨Scs.basic_mk _ _ _ _, Scs.basic_mk _ _ _ _, Scs.basic_mk _ _ _ _,
      Scs.basic_mk _ _ _ _⟩
  intro vv hvv
  obtain ⟨hB, hmin0, hneg⟩ := hvv.1.1
  have hi0 := hvv.1.2
  obtain ⟨hq, e⟩ := q7_of_BBs hB
  have hc : cstab = 301 / 100 := scs_consts.2.2.2
  by_cases h13 : dist (vv 1) (vv 3) ≤ cstab
  · exact yob_cut13 hB hneg h13
  by_cases h02 : dist (vv 0) (vv 2) ≤ cstab
  · exact yob_cut02 hB hneg h02
  rw [hc] at h13 h02
  exact yob_core tm hq (by rw [← e]; exact hmin0) (by rw [← e]; exact hneg)
    (by rw [← e]; exact hi0) (not_le.1 h02) (not_le.1 h13)

end Kepler.Sample
