/-
Sample port of `OEHDBEN` (`local/hexagons.hl`): the reduction of the hexagon `scs_6I1`, not as
in Flyspeck.

A minimizer of `scs_6I1` with a diagonal at most `3.01` is cut along the diagonal, into a
triangle `scs_3M1` and a pentagon `scs_5M1`, or into two quadrilaterals `scs_4M2`.  When its
diagonals are longer than `3.01`, its edges are `2` and it is a configuration of `scs_6T1`:

* `oeh_A` (`JCYFMRP`): some edge is `2`.  Otherwise the nodes have norm `2` (`hradial`), the
  angles are obtuse (`obtuse_norms`), the nodes are straight (`hmove`), and `tauS` is more than
  `0.712`.
* `hprop_fwd` (`JLXFDMJ`): the edge after an edge `2` is `2`.
-/
import KeplerSample.HexStraight

namespace Kepler.Sample
open Set Function Real Filter Topology

/-- The bounds of a hexagon `h`, for `linarith`. -/
local macro "hb_facts" h:ident a:term:max b:term:max c:term:max d:term:max e:term:max
    f:term:max : tactic => `(tactic|
  (have := ($h).na.2
   have := ($h).nb.2
   have := ($h).nc.2
   have := ($h).nd.2
   have := ($h).ne.2
   have := ($h).nf.2
   have := ($h).eab.1
   have := ($h).eab.2
   have := ($h).ebc.1
   have := ($h).ebc.2
   have := ($h).ecd.1
   have := ($h).ecd.2
   have := ($h).ede.1
   have := ($h).ede.2
   have := ($h).eef.1
   have := ($h).eef.2
   have := ($h).efa.1
   have := ($h).efa.2
   have := ($h).dac
   have := ($h).dbd
   have := ($h).dce
   have := ($h).ddf
   have := ($h).dea
   have := ($h).dfb
   have := ($h).dad
   have := ($h).dbe
   have := ($h).dcf
   have := dist_le_norm_add_norm $a $c
   have := dist_le_norm_add_norm $b $d
   have := dist_le_norm_add_norm $c $e
   have := dist_le_norm_add_norm $d $f
   have := dist_le_norm_add_norm $e $a
   have := dist_le_norm_add_norm $f $b
   have := dist_le_norm_add_norm $a $d
   have := dist_le_norm_add_norm $b $e
   have := dist_le_norm_add_norm $c $f))

/-- The bounds of a system for a sequence made from six points, from the facts at hand. -/
local macro "hx_goal" a:term:max b:term:max c:term:max d:term:max e:term:max
    f:term:max : tactic => `(tactic|
  (obtain ⟨hh, h8, h8', hc⟩ := scs_consts
   intro i hi j hj
   interval_cases i <;> interval_cases j <;>
     simp [funlist, psort, assocD, csAdj, tri3, pent5, quad4, hex6,
       dist_comm $b $a, dist_comm $c $b, dist_comm $d $c, dist_comm $e $d, dist_comm $f $e,
       dist_comm $a $f, dist_comm $c $a, dist_comm $d $b, dist_comm $e $c, dist_comm $f $d,
       dist_comm $a $e, dist_comm $b $f, dist_comm $d $a, dist_comm $e $b, dist_comm $f $c] <;>
     first
     | done
     | linarith
     | (constructor <;> linarith)))

/-- One row of the bounds of a system. -/
local macro "hx_row" a:term:max b:term:max c:term:max d:term:max e:term:max
    f:term:max : tactic => `(tactic|
  (obtain ⟨hh, h8, h8', hc⟩ := scs_consts
   intro j hj
   interval_cases j <;>
     simp [funlist, psort, assocD, csAdj, pent5, hex6,
       dist_comm $b $a, dist_comm $c $b, dist_comm $d $c, dist_comm $e $d, dist_comm $f $e,
       dist_comm $a $f, dist_comm $c $a, dist_comm $d $b, dist_comm $e $c, dist_comm $f $d,
       dist_comm $a $e, dist_comm $b $f, dist_comm $d $a, dist_comm $e $b, dist_comm $f $c] <;>
     first
     | done
     | linarith
     | (constructor <;> linarith)))

section
variable {a b c d e f : Space}

/-! ### The lemmas at a node -/

theorem HB.ang_pos (h : HB a b c d e f) : 0 < dihV 0 b c a := by
  rcases eq_or_lt_of_le h.tb with t0 | t
  · obtain ⟨α, γ, hα, hγ, hb⟩ := h.cone t0.symm
    rw [cone_dihV hα hγ hb h.iac]
    exact pi_pos
  · exact dihV_pos (by rw [← triple_rot]; exact t.ne')

theorem HB.ang_pi (h : HB a b c d e f) (t0 : triple a b c = 0) : dihV 0 b c a = π := by
  obtain ⟨α, γ, hα, hγ, hb⟩ := h.cone t0
  exact cone_dihV hα hγ hb h.iac

/-- `ODXLSTC`: a node has norm `2`, or one of its edges is `2`. -/
theorem hb_norm (h : HB a b c d e f) (hmin : HLe a b c d e f) (D : HDiag a b c d e f) :
    ‖b‖ = 2 ∨ dist a b = 2 ∨ dist b c = 2 := by
  obtain ⟨dac, dbd, dce, ddf, dea, dfb, dad, dbe, dcf⟩ := D
  by_contra hcon
  rw [not_or, not_or] at hcon
  obtain ⟨n, e1, e2⟩ := hcon
  exact hradial h hmin dbd dbe dfb h.ang_pos (lt_of_le_of_ne h.nb.1 (Ne.symm n))
    (lt_of_le_of_ne h.eab.1 (Ne.symm e1)) (lt_of_le_of_ne h.ebc.1 (Ne.symm e2))

/-- A node between two nodes of norm `2` is straight, or its second edge is `2`. -/
theorem oeh_straight (tm : Flyspeck.P_main_nonlinear_terminal_v11) (h : HB a b c d e f)
    (hmin : HLe a b c d e f) (D : HDiag a b c d e f) (na : ‖a‖ = 2) (nc : ‖c‖ = 2)
    (hbc : dist b c ≠ 2) : triple a b c = 0 := by
  obtain ⟨dac, dbd, dce, ddf, dea, dfb, dad, dbe, dcf⟩ := D
  by_contra hne
  have T1 : 0 < triple a b c := lt_of_le_of_ne h.tb (Ne.symm hne)
  have ob : inner ℝ (cross b a) (cross b c) < 0 :=
    obtuse_norms tm h.nb nc na
      ⟨by rw [dist_comm]; exact h.eab.1, by rw [dist_comm]; exact h.eab.2⟩ h.ebc
      (by rw [dist_comm]; exact dac.le)
  exact hbc (hmove tm h hmin dac dbd dbe dfb T1 (Or.inr ob))

/-- `JLXFDMJ`: the edge after an edge `2` at `b` is `2`. -/
theorem hprop_fwd (tm : Flyspeck.P_main_nonlinear_terminal_v11) (h : HB a b c d e f)
    (hmin : HLe a b c d e f) (hidx : HIdx a b c d e f) (D : HDiag a b c d e f)
    (e1 : dist a b = 2) : dist b c = 2 := by
  obtain ⟨dac, dbd, dce, ddf, dea, dfb, dad, dbe, dcf⟩ := D
  rcases eq_or_lt_of_le h.tb with tb0 | tb
  · obtain ⟨α, γ, hα, hγ, hb⟩ := h.cone tb0.symm
    exact (hstraight_idx h hidx dbd dbe dfb hα hγ hb h.iac).1 e1
  rcases eq_or_lt_of_le h.tc with tc0 | tc
  swap
  · exact hmove tm h hmin dac dbd dbe dfb tb (Or.inl tc)
  obtain ⟨α, γ, hα, hγ, hc⟩ := h.rot.cone tc0.symm
  rcases hstraight_norm h.rot hmin.rot dce dcf dac hα hγ hc h.rot.iac with n | ⟨e, -⟩
  swap
  · exact e
  refine hmove tm h hmin dac dbd dbe dfb tb (Or.inr ?_)
  exact obtuse_inner tm h.nb n h.na (by rw [dist_comm, e1]) h.ebc
    (by rw [dist_comm]; exact dac.le)

/-- `JCYFMRP`: some edge of a minimizer is `2`. -/
theorem oeh_A (tm : Flyspeck.P_main_nonlinear_terminal_v11) (h : HB a b c d e f)
    (hmin : HLe a b c d e f) (D : HDiag a b c d e f) (ht : tauH a b c d e f < 89 / 125) :
    dist a b = 2 ∨ dist b c = 2 ∨ dist c d = 2 ∨ dist d e = 2 ∨ dist e f = 2 ∨
      dist f a = 2 := by
  by_contra hcon
  simp only [not_or] at hcon
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hcon
  have r1 := h.rot
  have r2 := r1.rot
  have r3 := r2.rot
  have r4 := r3.rot
  have r5 := r4.rot
  have m1 := hmin.rot
  have m2 := m1.rot
  have m3 := m2.rot
  have m4 := m3.rot
  have m5 := m4.rot
  have D1 := D.rot
  have D2 := D1.rot
  have D3 := D2.rot
  have D4 := D3.rot
  have D5 := D4.rot
  have nb : ‖b‖ = 2 := (hb_norm h hmin D).resolve_right (not_or.2 ⟨n1, n2⟩)
  have nc : ‖c‖ = 2 := (hb_norm r1 m1 D1).resolve_right (not_or.2 ⟨n2, n3⟩)
  have nd : ‖d‖ = 2 := (hb_norm r2 m2 D2).resolve_right (not_or.2 ⟨n3, n4⟩)
  have ne : ‖e‖ = 2 := (hb_norm r3 m3 D3).resolve_right (not_or.2 ⟨n4, n5⟩)
  have nf : ‖f‖ = 2 := (hb_norm r4 m4 D4).resolve_right (not_or.2 ⟨n5, n6⟩)
  have na : ‖a‖ = 2 := (hb_norm r5 m5 D5).resolve_right (not_or.2 ⟨n6, n1⟩)
  have ab := h.ang_pi (oeh_straight tm h hmin D na nc n2)
  have ac := r1.ang_pi (oeh_straight tm r1 m1 D1 nb nd n3)
  have ad := r2.ang_pi (oeh_straight tm r2 m2 D2 nc ne n4)
  have ae := r3.ang_pi (oeh_straight tm r3 m3 D3 nd nf n5)
  have af := r4.ang_pi (oeh_straight tm r4 m4 D4 ne na n6)
  have aa := r5.ang_pi (oeh_straight tm r5 m5 D5 nf nb n1)
  rw [tauH_eq, aa, ab, ac, ad, ae, af] at ht
  have pa := mul_le_mul_of_nonneg_right (rho_ge_one h.na.1) pi_pos.le
  have pb := mul_le_mul_of_nonneg_right (rho_ge_one h.nb.1) pi_pos.le
  have pc := mul_le_mul_of_nonneg_right (rho_ge_one h.nc.1) pi_pos.le
  have pd := mul_le_mul_of_nonneg_right (rho_ge_one h.nd.1) pi_pos.le
  have pe := mul_le_mul_of_nonneg_right (rho_ge_one h.ne.1) pi_pos.le
  have pf := mul_le_mul_of_nonneg_right (rho_ge_one h.nf.1) pi_pos.le
  linarith [pi_gt_three, sol0_lt]

/-- `SCS_6M1_IMP_SCS_6T1`: the edges of a minimizer with diagonals longer than `3.01` are `2`. -/
theorem oeh_claim (tm : Flyspeck.P_main_nonlinear_terminal_v11) (h : HB a b c d e f)
    (hmin : HLe a b c d e f) (hidx : HIdx a b c d e f) (D : HDiag a b c d e f)
    (ht : tauH a b c d e f < 89 / 125) :
    dist a b = 2 ∧ dist b c = 2 ∧ dist c d = 2 ∧ dist d e = 2 ∧ dist e f = 2 ∧
      dist f a = 2 := by
  have r1 := h.rot
  have r2 := r1.rot
  have r3 := r2.rot
  have r4 := r3.rot
  have r5 := r4.rot
  have m1 := hmin.rot
  have m2 := m1.rot
  have m3 := m2.rot
  have m4 := m3.rot
  have m5 := m4.rot
  have i1 := hidx.rot
  have i2 := i1.rot
  have i3 := i2.rot
  have i4 := i3.rot
  have i5 := i4.rot
  have D1 := D.rot
  have D2 := D1.rot
  have D3 := D2.rot
  have D4 := D3.rot
  have D5 := D4.rot
  have F1 := hprop_fwd tm h hmin hidx D
  have F2 := hprop_fwd tm r1 m1 i1 D1
  have F3 := hprop_fwd tm r2 m2 i2 D2
  have F4 := hprop_fwd tm r3 m3 i3 D3
  have F5 := hprop_fwd tm r4 m4 i4 D4
  have F6 := hprop_fwd tm r5 m5 i5 D5
  have all : dist a b = 2 → dist a b = 2 ∧ dist b c = 2 ∧ dist c d = 2 ∧ dist d e = 2 ∧
      dist e f = 2 ∧ dist f a = 2 := fun x =>
    ⟨x, F1 x, F2 (F1 x), F3 (F2 (F1 x)), F4 (F3 (F2 (F1 x))), F5 (F4 (F3 (F2 (F1 x))))⟩
  rcases oeh_A tm h hmin D ht with x | x | x | x | x | x
  · exact all x
  · exact all (F6 (F5 (F4 (F3 (F2 x)))))
  · exact all (F6 (F5 (F4 (F3 x))))
  · exact all (F6 (F5 (F4 x)))
  · exact all (F6 (F5 x))
  · exact all (F6 x)

/-! ### The system -/

theorem dTame6 : dTame 6 = 89 / 125 := by
  unfold dTame
  norm_num

theorem mem_6I1_row0 (h : HB a b c d e f) : ∀ j, j < 6 →
    csAdj 6 2 (2 * h0) 0 j ≤ dist (hex6 a b c d e f 0) (hex6 a b c d e f j) ∧
      dist (hex6 a b c d e f 0) (hex6 a b c d e f j) ≤ csAdj 6 (2 * h0) 6 0 j := by
  hb_facts h a b c d e f
  hx_row a b c d e f

theorem mem_6I1_row1 (h : HB a b c d e f) : ∀ j, j < 6 →
    csAdj 6 2 (2 * h0) 1 j ≤ dist (hex6 a b c d e f 1) (hex6 a b c d e f j) ∧
      dist (hex6 a b c d e f 1) (hex6 a b c d e f j) ≤ csAdj 6 (2 * h0) 6 1 j := by
  hb_facts h a b c d e f
  hx_row a b c d e f

theorem mem_6I1_row2 (h : HB a b c d e f) : ∀ j, j < 6 →
    csAdj 6 2 (2 * h0) 2 j ≤ dist (hex6 a b c d e f 2) (hex6 a b c d e f j) ∧
      dist (hex6 a b c d e f 2) (hex6 a b c d e f j) ≤ csAdj 6 (2 * h0) 6 2 j := by
  hb_facts h a b c d e f
  hx_row a b c d e f

theorem mem_6I1_row3 (h : HB a b c d e f) : ∀ j, j < 6 →
    csAdj 6 2 (2 * h0) 3 j ≤ dist (hex6 a b c d e f 3) (hex6 a b c d e f j) ∧
      dist (hex6 a b c d e f 3) (hex6 a b c d e f j) ≤ csAdj 6 (2 * h0) 6 3 j := by
  hb_facts h a b c d e f
  hx_row a b c d e f

theorem mem_6I1_row4 (h : HB a b c d e f) : ∀ j, j < 6 →
    csAdj 6 2 (2 * h0) 4 j ≤ dist (hex6 a b c d e f 4) (hex6 a b c d e f j) ∧
      dist (hex6 a b c d e f 4) (hex6 a b c d e f j) ≤ csAdj 6 (2 * h0) 6 4 j := by
  hb_facts h a b c d e f
  hx_row a b c d e f

theorem mem_6I1_row5 (h : HB a b c d e f) : ∀ j, j < 6 →
    csAdj 6 2 (2 * h0) 5 j ≤ dist (hex6 a b c d e f 5) (hex6 a b c d e f j) ∧
      dist (hex6 a b c d e f 5) (hex6 a b c d e f j) ≤ csAdj 6 (2 * h0) 6 5 j := by
  hb_facts h a b c d e f
  hx_row a b c d e f

theorem mem_6I1 (h : HB a b c d e f) : hex6 a b c d e f ∈ scs_6I1.BBs := by
  unfold scs_6I1
  refine mem_BBs_poly (by norm_num) h.poly (periodic2_csAdj _ _ _) (periodic2_csAdj _ _ _) ?_
  intro i hi j hj
  interval_cases i
  · exact mem_6I1_row0 h j hj
  · exact mem_6I1_row1 h j hj
  · exact mem_6I1_row2 h j hj
  · exact mem_6I1_row3 h j hj
  · exact mem_6I1_row4 h j hj
  · exact mem_6I1_row5 h j hj

theorem taustar_6I1 (hP : PolyCond 6 (hex6 a b c d e f)) :
    scs_6I1.taustar (hex6 a b c d e f) = tauH a b c d e f - 89 / 125 := by
  unfold scs_6I1 tauH
  rw [taustar_poly (by norm_num) hP, dTame6]

end

/-- A configuration of `scs_6I1` is a hexagon `HB`. -/
theorem h6_of_BBs {vv : ℕ → Space} (hvv : vv ∈ scs_6I1.BBs) :
    HB (vv 0) (vv 1) (vv 2) (vv 3) (vv 4) (vv 5) ∧
      vv = hex6 (vv 0) (vv 1) (vv 2) (vv 3) (vv 4) (vv 5) := by
  have hP := poly_of_BBs isScs_6I1 (by norm_num) hvv
  unfold scs_6I1 at hvv
  have H := BBs_dist hvv
  have h01 := H 0 1
  have h12 := H 1 2
  have h23 := H 2 3
  have h34 := H 3 4
  have h45 := H 4 5
  have h50 := H 5 0
  have h02 := H 0 2
  have h13 := H 1 3
  have h24 := H 2 4
  have h35 := H 3 5
  have h40 := H 4 0
  have h51 := H 5 1
  have h03 := H 0 3
  have h14 := H 1 4
  have h25 := H 2 5
  simp [csAdj] at h01 h12 h23 h34 h45 h50 h02 h13 h24 h35 h40 h51 h03 h14 h25
  obtain ⟨hh, h8, h8', hc⟩ := scs_consts
  have nn : ∀ i, 2 ≤ ‖vv i‖ ∧ ‖vv i‖ ≤ 63 / 25 := by
    intro i
    have := annulus_norm (hP.2.1 i)
    exact ⟨this.1, by linarith [this.2]⟩
  have p6 : vv 6 = vv 0 := hP.1 0
  have T := hP.2.2.2.2
  have ta := T 5 1
  have pf := T 5 2
  have qf := T 5 3
  rw [show (5 : ℕ) + 1 = 6 from rfl, p6] at ta pf qf
  refine ⟨⟨nn 0, nn 1, nn 2, nn 3, nn 4, nn 5, ⟨by linarith [h01.1], by linarith [h01.2]⟩,
    ⟨by linarith [h12.1], by linarith [h12.2]⟩, ⟨by linarith [h23.1], by linarith [h23.2]⟩,
    ⟨by linarith [h34.1], by linarith [h34.2]⟩, ⟨by linarith [h45.1], by linarith [h45.2]⟩,
    ⟨by linarith [h50.1], by linarith [h50.2]⟩, by linarith [h02.1], by linarith [h13.1],
    by linarith [h24.1], by linarith [h35.1], by linarith [h40.1], by linarith [h51.1],
    by linarith [h03.1], by linarith [h14.1], by linarith [h25.1], T 0 2, T 1 3, T 2 4, T 3 5,
    T 4 0, ta, T 0 3, T 1 4, T 2 5, T 3 0, T 4 1, pf, T 0 4, T 1 5, T 2 0, T 3 1, T 4 2, qf⟩,
    ?_⟩
  funext i
  rw [periodic_mod hP.1 i]
  have hm : i % 6 = 0 ∨ i % 6 = 1 ∨ i % 6 = 2 ∨ i % 6 = 3 ∨ i % 6 = 4 ∨ i % 6 = 5 := by omega
  rcases hm with h | h | h | h | h | h <;> simp [hex6, h]

open Classical in
theorem ncard6 (P : ℕ → Prop) : {i | i < 6 ∧ P i}.ncard =
    (if P 0 then 1 else 0) + (if P 1 then 1 else 0) + (if P 2 then 1 else 0) +
      (if P 3 then 1 else 0) + (if P 4 then 1 else 0) + (if P 5 then 1 else 0) := by
  have : {i | i < 6 ∧ P i} = ↑((Finset.range 6).filter P) := by
    ext i
    simp
  rw [this, Set.ncard_coe_finset, Finset.card_filter, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]

theorem add6 {x1 x2 x3 x4 x5 x6 y1 y2 y3 y4 y5 y6 : ℕ} (e1 : x1 = y1) (e2 : x2 = y2)
    (e3 : x3 = y3) (e4 : x4 = y4) (e5 : x5 = y5) (e6 : x6 = y6) :
    x1 + x2 + x3 + x4 + x5 + x6 = y1 + y2 + y3 + y4 + y5 + y6 := by
  rw [e1, e2, e3, e4, e5, e6]

theorem bbindex_6I1 (a b c d e f : Space) :
    scs_6I1.BBindex (hex6 a b c d e f) = idxH a b c d e f := by
  unfold Scs.BBindex idxH
  have hk : scs_6I1.k = 6 := rfl
  rw [hk, ncard6]
  refine add6 (ite_iff ?_) (ite_iff ?_) (ite_iff ?_) (ite_iff ?_) (ite_iff ?_) (ite_iff ?_) <;>
    simp [scs_6I1, mkUnadorned, csAdj, hex6, eq_comm]

/-- A minimizer of `scs_6I1` with diagonals longer than `3.01` has its edges `2`. -/
theorem oeh_core (tm : Flyspeck.P_main_nonlinear_terminal_v11) {a b c d e f : Space}
    (h : HB a b c d e f)
    (hmin0 : ∀ ww ∈ scs_6I1.BBs, scs_6I1.taustar (hex6 a b c d e f) ≤ scs_6I1.taustar ww)
    (hneg : scs_6I1.taustar (hex6 a b c d e f) < 0)
    (hi0 : scs_6I1.BBindex (hex6 a b c d e f) = scs_6I1.BBindexMin) (D : HDiag a b c d e f) :
    dist a b = 2 ∧ dist b c = 2 ∧ dist c d = 2 ∧ dist d e = 2 ∧ dist e f = 2 ∧
      dist f a = 2 := by
  have tq := taustar_6I1 h.poly
  have hmin : HLe a b c d e f := by
    intro a' b' c' d' e' f' h'
    have := hmin0 _ (mem_6I1 h')
    rw [tq, taustar_6I1 h'.poly] at this
    linarith
  have hidx : HIdx a b c d e f := by
    intro a' b' c' d' e' f' h' et
    have hp : hex6 a' b' c' d' e' f' ∈ scs_6I1.BBprime := by
      refine ⟨mem_6I1 h', fun ww hww => ?_, ?_⟩
      · rw [taustar_6I1 h'.poly, et, ← tq]
        exact hmin0 ww hww
      · rw [taustar_6I1 h'.poly, et, ← tq]
        exact hneg
    have := Nat.sInf_le (Set.mem_image_of_mem scs_6I1.BBindex hp)
    rw [← bbindex_6I1 a b c d e f, ← bbindex_6I1 a' b' c' d' e' f', hi0]
    exact this
  rw [tq] at hneg
  exact oeh_claim tm h hmin hidx D (by linarith)

/-! ### The cuts -/

/-- The indices of five nodes. -/
def sel5f (a b c d e k : ℕ) (i : ℕ) : ℕ :=
  (if i % 5 = 0 then a else if i % 5 = 1 then b else if i % 5 = 2 then c
    else if i % 5 = 3 then d else e) + k * (i / 5)

section
variable {k : ℕ} {vv : ℕ → Space}

theorem pent5_sel (hper : periodic vv k) (a b c d e : ℕ) :
    pent5 (vv a) (vv b) (vv c) (vv d) (vv e) = fun i => vv (sel5f a b c d e k i) := by
  funext i
  unfold pent5 sel5f
  rw [periodic_add_mul hper]
  split_ifs <;> rfl

/-- A pentagon on five of the nodes of a polygon. -/
theorem pent5_poly (hP : PolyCond k vv) (hC : Cyc k vv) {a b c d e : ℕ} (h1 : a < b)
    (h2 : b < c) (h3 : c < d) (h4 : d < e) (h5 : e < a + k)
    (d1 : dist (vv a) (vv b) ≤ 3.01) (d2 : dist (vv b) (vv c) ≤ 3.01)
    (d3 : dist (vv c) (vv d) ≤ 3.01) (d4 : dist (vv d) (vv e) ≤ 3.01)
    (d5 : dist (vv e) (vv a) ≤ 3.01) :
    PolyCond 5 (pent5 (vv a) (vv b) (vv c) (vv d) (vv e)) := by
  have hper := hP.1
  rw [pent5_sel hper]
  have cases5 : ∀ i : ℕ, (i % 5 = 0 ∧ (i + 1) % 5 = 1 ∧ (i + 1) / 5 = i / 5) ∨
      (i % 5 = 1 ∧ (i + 1) % 5 = 2 ∧ (i + 1) / 5 = i / 5) ∨
      (i % 5 = 2 ∧ (i + 1) % 5 = 3 ∧ (i + 1) / 5 = i / 5) ∨
      (i % 5 = 3 ∧ (i + 1) % 5 = 4 ∧ (i + 1) / 5 = i / 5) ∨
      (i % 5 = 4 ∧ (i + 1) % 5 = 0 ∧ (i + 1) / 5 = i / 5 + 1) := fun i => by omega
  refine sub_poly (by norm_num) hP hC ?_ ?_ ?_
  · intro i
    unfold sel5f
    rcases cases5 i with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ |
      ⟨e1, e2, e3⟩ <;> simp only [e1, e2, e3] <;> norm_num
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · rw [Nat.mul_add, Nat.mul_one]
      omega
  · intro i
    unfold sel5f
    rw [Nat.add_mod_right, Nat.add_div_right _ (by norm_num)]
    ring
  · intro i
    unfold sel5f
    rcases cases5 i with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ |
      ⟨e1, e2, e3⟩ <;> simp only [e1, e2, e3] <;> norm_num <;>
      rw [periodic_add_mul hper, periodic_add_mul hper] <;> linarith

end

section
variable {a b c d e f : Space}

theorem hex6_vals (a b c d e f : Space) :
    hex6 a b c d e f 0 = a ∧ hex6 a b c d e f 1 = b ∧ hex6 a b c d e f 2 = c ∧
      hex6 a b c d e f 3 = d ∧ hex6 a b c d e f 4 = e ∧ hex6 a b c d e f 5 = f ∧
      hex6 a b c d e f 6 = a ∧ hex6 a b c d e f 7 = b ∧ hex6 a b c d e f 8 = c := by
  simp [hex6]

/-- The triangle of a hexagon with the diagonal `(a, c)` at most `3.01`. -/
theorem oeh_tri (h : HB a b c d e f) (hd : dist a c ≤ 301 / 100) (ht : tau3 a b c < 0.103) :
    ∃ t ∈ ({scs_6T1, scs_5M1, scs_4M2, scs_3M1} : Set Scs), ∃ ww ∈ t.BBs, t.taustar ww < 0 := by
  hb_facts h a b c d e f
  exact tri_target (x := c) (y := a) (z := b) (Or.inr (Or.inr (Or.inr rfl))) (ann h.nc)
    (ann h.na) (ann h.nb) (by hx_goal a b c d e f) (by rw [tau3_rot]; exact ht)

theorem oeh_pent_row0 (h : HB a b c d e f) (hd : dist a c ≤ 301 / 100) : ∀ j, j < 5 →
    funlist [((0, 1), 2 * h0), ((0, 2), 2 * h0), ((0, 3), 2 * h0), ((1, 3), 2 * h0),
      ((1, 4), 2 * h0), ((2, 4), 2 * h0)] 2 5 0 j ≤
        dist (pent5 a c d e f 0) (pent5 a c d e f j) ∧
      dist (pent5 a c d e f 0) (pent5 a c d e f j) ≤
        funlist [((0, 1), cstab), ((0, 2), 6), ((0, 3), 6), ((1, 3), 6), ((1, 4), 6),
          ((2, 4), 6)] (2 * h0) 5 0 j := by
  hb_facts h a b c d e f
  hx_row a b c d e f

theorem oeh_pent_row1 (h : HB a b c d e f) (hd : dist a c ≤ 301 / 100) : ∀ j, j < 5 →
    funlist [((0, 1), 2 * h0), ((0, 2), 2 * h0), ((0, 3), 2 * h0), ((1, 3), 2 * h0),
      ((1, 4), 2 * h0), ((2, 4), 2 * h0)] 2 5 1 j ≤
        dist (pent5 a c d e f 1) (pent5 a c d e f j) ∧
      dist (pent5 a c d e f 1) (pent5 a c d e f j) ≤
        funlist [((0, 1), cstab), ((0, 2), 6), ((0, 3), 6), ((1, 3), 6), ((1, 4), 6),
          ((2, 4), 6)] (2 * h0) 5 1 j := by
  hb_facts h a b c d e f
  hx_row a b c d e f

theorem oeh_pent_row2 (h : HB a b c d e f) (_hd : dist a c ≤ 301 / 100) : ∀ j, j < 5 →
    funlist [((0, 1), 2 * h0), ((0, 2), 2 * h0), ((0, 3), 2 * h0), ((1, 3), 2 * h0),
      ((1, 4), 2 * h0), ((2, 4), 2 * h0)] 2 5 2 j ≤
        dist (pent5 a c d e f 2) (pent5 a c d e f j) ∧
      dist (pent5 a c d e f 2) (pent5 a c d e f j) ≤
        funlist [((0, 1), cstab), ((0, 2), 6), ((0, 3), 6), ((1, 3), 6), ((1, 4), 6),
          ((2, 4), 6)] (2 * h0) 5 2 j := by
  hb_facts h a b c d e f
  hx_row a b c d e f

theorem oeh_pent_row3 (h : HB a b c d e f) (_hd : dist a c ≤ 301 / 100) : ∀ j, j < 5 →
    funlist [((0, 1), 2 * h0), ((0, 2), 2 * h0), ((0, 3), 2 * h0), ((1, 3), 2 * h0),
      ((1, 4), 2 * h0), ((2, 4), 2 * h0)] 2 5 3 j ≤
        dist (pent5 a c d e f 3) (pent5 a c d e f j) ∧
      dist (pent5 a c d e f 3) (pent5 a c d e f j) ≤
        funlist [((0, 1), cstab), ((0, 2), 6), ((0, 3), 6), ((1, 3), 6), ((1, 4), 6),
          ((2, 4), 6)] (2 * h0) 5 3 j := by
  hb_facts h a b c d e f
  hx_row a b c d e f

theorem oeh_pent_row4 (h : HB a b c d e f) (_hd : dist a c ≤ 301 / 100) : ∀ j, j < 5 →
    funlist [((0, 1), 2 * h0), ((0, 2), 2 * h0), ((0, 3), 2 * h0), ((1, 3), 2 * h0),
      ((1, 4), 2 * h0), ((2, 4), 2 * h0)] 2 5 4 j ≤
        dist (pent5 a c d e f 4) (pent5 a c d e f j) ∧
      dist (pent5 a c d e f 4) (pent5 a c d e f j) ≤
        funlist [((0, 1), cstab), ((0, 2), 6), ((0, 3), 6), ((1, 3), 6), ((1, 4), 6),
          ((2, 4), 6)] (2 * h0) 5 4 j := by
  hb_facts h a b c d e f
  hx_row a b c d e f

/-- The pentagon of a hexagon with the diagonal `(a, c)` at most `3.01`. -/
theorem oeh_pent (h : HB a b c d e f) (hd : dist a c ≤ 301 / 100)
    (ht : tauP a c d e f < 0.616) : ∃ t ∈ ({scs_6T1, scs_5M1, scs_4M2, scs_3M1} : Set Scs), ∃ ww ∈ t.BBs, t.taustar ww < 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8⟩ := hex6_vals a b c d e f
  have hQ := pent5_poly h.poly h.cyc (a := 0) (b := 2) (c := 3) (d := 4) (e := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [e0, e2]; linarith) (by rw [e2, e3]; linarith [h.ecd.2])
    (by rw [e3, e4]; linarith [h.ede.2]) (by rw [e4, e5]; linarith [h.eef.2])
    (by rw [e5, e0]; linarith [h.efa.2])
  rw [e0, e2, e3, e4, e5] at hQ
  refine poly_target (Or.inr (Or.inl rfl)) (by norm_num) hQ ?_ ht
  intro i hi j hj
  interval_cases i
  · exact oeh_pent_row0 h hd j hj
  · exact oeh_pent_row1 h hd j hj
  · exact oeh_pent_row2 h hd j hj
  · exact oeh_pent_row3 h hd j hj
  · exact oeh_pent_row4 h hd j hj

/-- A quadrilateral of a hexagon with the diagonal `(a, d)` at most `3.01`. -/
theorem oeh_quad (h : HB a b c d e f) (hd : dist a d ≤ 301 / 100)
    (ht : tauQ a d e f < 0.3789) : ∃ t ∈ ({scs_6T1, scs_5M1, scs_4M2, scs_3M1} : Set Scs), ∃ ww ∈ t.BBs, t.taustar ww < 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8⟩ := hex6_vals a b c d e f
  have hQ := quad4_poly h.poly h.cyc (a := 0) (b := 3) (c := 4) (d := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [e0, e3]; linarith) (by rw [e3, e4]; linarith [h.ede.2])
    (by rw [e4, e5]; linarith [h.eef.2]) (by rw [e5, e0]; linarith [h.efa.2])
  rw [e0, e3, e4, e5] at hQ
  hb_facts h a b c d e f
  exact poly_target (Or.inr (Or.inr (Or.inl rfl))) (by norm_num) hQ (by hx_goal a b c d e f) ht

/-- A hexagon with the diagonal `(a, c)` at most `3.01`. -/
theorem oeh_cut2 (h : HB a b c d e f) (hd : dist a c ≤ 301 / 100)
    (ht : tauH a b c d e f < 89 / 125) : ∃ t ∈ ({scs_6T1, scs_5M1, scs_4M2, scs_3M1} : Set Scs), ∃ ww ∈ t.BBs, t.taustar ww < 0 := by
  have hS := h.slice
  by_cases t3 : tau3 a b c < 0.103
  · exact oeh_tri h hd t3
  · exact oeh_pent h hd (by norm_num at t3 ⊢; linarith)

/-- A hexagon with the diagonal `(a, d)` at most `3.01`. -/
theorem oeh_cut3 (h : HB a b c d e f) (hd : dist a d ≤ 301 / 100)
    (ht : tauH a b c d e f < 89 / 125) : ∃ t ∈ ({scs_6T1, scs_5M1, scs_4M2, scs_3M1} : Set Scs), ∃ ww ∈ t.BBs, t.taustar ww < 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8⟩ := hex6_vals a b c d e f
  have hz := poly_nc h.poly 0 3 (by rw [e0, e3]; linarith [h.dad]) (by rw [e0, e3]; linarith)
  rw [e0, e3] at hz
  have hS := h.slice3 hz
  by_cases t4 : tauQ a d e f < 0.3789
  · exact oeh_quad h hd t4
  · exact oeh_quad h.rot.rot.rot (by rw [dist_comm]; exact hd) (by norm_num at t4 ⊢; linarith)

/-- A hexagon with a diagonal at most `3.01`. -/
theorem oeh_cut (h : HB a b c d e f) (ht : tauH a b c d e f < 89 / 125)
    (hd : dist a c ≤ 301 / 100 ∨ dist b d ≤ 301 / 100 ∨ dist c e ≤ 301 / 100 ∨
      dist d f ≤ 301 / 100 ∨ dist e a ≤ 301 / 100 ∨ dist f b ≤ 301 / 100 ∨
      dist a d ≤ 301 / 100 ∨ dist b e ≤ 301 / 100 ∨ dist c f ≤ 301 / 100) :
    ∃ t ∈ ({scs_6T1, scs_5M1, scs_4M2, scs_3M1} : Set Scs), ∃ ww ∈ t.BBs, t.taustar ww < 0 := by
  have t1 : tauH b c d e f a < 89 / 125 := by rw [← tauH_rot]; exact ht
  have t2 : tauH c d e f a b < 89 / 125 := by rw [← tauH_rot]; exact t1
  have t3 : tauH d e f a b c < 89 / 125 := by rw [← tauH_rot]; exact t2
  have t4 : tauH e f a b c d < 89 / 125 := by rw [← tauH_rot]; exact t3
  have t5 : tauH f a b c d e < 89 / 125 := by rw [← tauH_rot]; exact t4
  rcases hd with x | x | x | x | x | x | x | x | x
  · exact oeh_cut2 h x ht
  · exact oeh_cut2 h.rot x t1
  · exact oeh_cut2 h.rot.rot x t2
  · exact oeh_cut2 h.rot.rot.rot x t3
  · exact oeh_cut2 h.rot.rot.rot.rot x t4
  · exact oeh_cut2 h.rot.rot.rot.rot.rot x t5
  · exact oeh_cut3 h x ht
  · exact oeh_cut3 h.rot x t1
  · exact oeh_cut3 h.rot.rot x t2

end

theorem oeh_6T1_row0 {a b c d e f : Space} (h : HB a b c d e f)
    (E : dist a b = 2 ∧ dist b c = 2 ∧ dist c d = 2 ∧ dist d e = 2 ∧ dist e f = 2 ∧
      dist f a = 2) (D : HDiag a b c d e f) : ∀ j, j < 6 →
    csAdj 6 2 cstab 0 j ≤ dist (hex6 a b c d e f 0) (hex6 a b c d e f j) ∧
      dist (hex6 a b c d e f 0) (hex6 a b c d e f j) ≤ csAdj 6 2 6 0 j := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := E
  obtain ⟨dac, dbd, dce, ddf, dea, dfb, dad, dbe, dcf⟩ := D
  hb_facts h a b c d e f
  hx_row a b c d e f

theorem oeh_6T1_row1 {a b c d e f : Space} (h : HB a b c d e f)
    (E : dist a b = 2 ∧ dist b c = 2 ∧ dist c d = 2 ∧ dist d e = 2 ∧ dist e f = 2 ∧
      dist f a = 2) (D : HDiag a b c d e f) : ∀ j, j < 6 →
    csAdj 6 2 cstab 1 j ≤ dist (hex6 a b c d e f 1) (hex6 a b c d e f j) ∧
      dist (hex6 a b c d e f 1) (hex6 a b c d e f j) ≤ csAdj 6 2 6 1 j := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := E
  obtain ⟨dac, dbd, dce, ddf, dea, dfb, dad, dbe, dcf⟩ := D
  hb_facts h a b c d e f
  hx_row a b c d e f

theorem oeh_6T1_row2 {a b c d e f : Space} (h : HB a b c d e f)
    (E : dist a b = 2 ∧ dist b c = 2 ∧ dist c d = 2 ∧ dist d e = 2 ∧ dist e f = 2 ∧
      dist f a = 2) (D : HDiag a b c d e f) : ∀ j, j < 6 →
    csAdj 6 2 cstab 2 j ≤ dist (hex6 a b c d e f 2) (hex6 a b c d e f j) ∧
      dist (hex6 a b c d e f 2) (hex6 a b c d e f j) ≤ csAdj 6 2 6 2 j := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := E
  obtain ⟨dac, dbd, dce, ddf, dea, dfb, dad, dbe, dcf⟩ := D
  hb_facts h a b c d e f
  hx_row a b c d e f

theorem oeh_6T1_row3 {a b c d e f : Space} (h : HB a b c d e f)
    (E : dist a b = 2 ∧ dist b c = 2 ∧ dist c d = 2 ∧ dist d e = 2 ∧ dist e f = 2 ∧
      dist f a = 2) (D : HDiag a b c d e f) : ∀ j, j < 6 →
    csAdj 6 2 cstab 3 j ≤ dist (hex6 a b c d e f 3) (hex6 a b c d e f j) ∧
      dist (hex6 a b c d e f 3) (hex6 a b c d e f j) ≤ csAdj 6 2 6 3 j := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := E
  obtain ⟨dac, dbd, dce, ddf, dea, dfb, dad, dbe, dcf⟩ := D
  hb_facts h a b c d e f
  hx_row a b c d e f

theorem oeh_6T1_row4 {a b c d e f : Space} (h : HB a b c d e f)
    (E : dist a b = 2 ∧ dist b c = 2 ∧ dist c d = 2 ∧ dist d e = 2 ∧ dist e f = 2 ∧
      dist f a = 2) (D : HDiag a b c d e f) : ∀ j, j < 6 →
    csAdj 6 2 cstab 4 j ≤ dist (hex6 a b c d e f 4) (hex6 a b c d e f j) ∧
      dist (hex6 a b c d e f 4) (hex6 a b c d e f j) ≤ csAdj 6 2 6 4 j := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := E
  obtain ⟨dac, dbd, dce, ddf, dea, dfb, dad, dbe, dcf⟩ := D
  hb_facts h a b c d e f
  hx_row a b c d e f

theorem oeh_6T1_row5 {a b c d e f : Space} (h : HB a b c d e f)
    (E : dist a b = 2 ∧ dist b c = 2 ∧ dist c d = 2 ∧ dist d e = 2 ∧ dist e f = 2 ∧
      dist f a = 2) (D : HDiag a b c d e f) : ∀ j, j < 6 →
    csAdj 6 2 cstab 5 j ≤ dist (hex6 a b c d e f 5) (hex6 a b c d e f j) ∧
      dist (hex6 a b c d e f 5) (hex6 a b c d e f j) ≤ csAdj 6 2 6 5 j := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := E
  obtain ⟨dac, dbd, dce, ddf, dea, dfb, dad, dbe, dcf⟩ := D
  hb_facts h a b c d e f
  hx_row a b c d e f

/-- A hexagon with its edges `2` and its diagonals longer than `3.01` is a configuration of
`scs_6T1`. -/
theorem oeh_6T1 {a b c d e f : Space} (h : HB a b c d e f) (ht : tauH a b c d e f < 89 / 125)
    (E : dist a b = 2 ∧ dist b c = 2 ∧ dist c d = 2 ∧ dist d e = 2 ∧ dist e f = 2 ∧
      dist f a = 2) (D : HDiag a b c d e f) :
    ∃ t ∈ ({scs_6T1, scs_5M1, scs_4M2, scs_3M1} : Set Scs), ∃ ww ∈ t.BBs, t.taustar ww < 0 := by
  refine ⟨scs_6T1, Or.inl rfl, hex6 a b c d e f, ?_, ?_⟩
  · unfold scs_6T1
    refine mem_BBs_poly (by norm_num) h.poly (periodic2_csAdj _ _ _) (periodic2_csAdj _ _ _) ?_
    intro i hi j hj
    interval_cases i
    · exact oeh_6T1_row0 h E D j hj
    · exact oeh_6T1_row1 h E D j hj
    · exact oeh_6T1_row2 h E D j hj
    · exact oeh_6T1_row3 h E D j hj
    · exact oeh_6T1_row4 h E D j hj
    · exact oeh_6T1_row5 h E D j hj
  · unfold scs_6T1
    rw [taustar_poly (by norm_num) h.poly, dTame6]
    have : tauH a b c d e f = tauS 6 (hex6 a b c d e f) := rfl
    linarith

/-- `OEHDBEN`. -/
theorem OEHDBEN (tm : Flyspeck.P_main_nonlinear_terminal_v11) :
    scsArrow {scs_6I1} {scs_6T1, scs_5M1, scs_4M2, scs_3M1} := by
  refine arrow_of_mm ?_ ?_ ?_
  · simp only [mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq]
    exact ⟨isScs_6T1, isScs_5M1, isScs_4M2, isScs_3M1⟩
  · simp only [mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq]
    exact ⟨Scs.basic_mk _ _ _ _, Scs.basic_mk _ _ _ _, Scs.basic_mk _ _ _ _,
      Scs.basic_mk _ _ _ _⟩
  intro vv hvv
  obtain ⟨hB, hmin0, hneg⟩ := hvv.1.1
  have hi0 := hvv.1.2
  obtain ⟨hq, e⟩ := h6_of_BBs hB
  have hneg' : scs_6I1.taustar (hex6 (vv 0) (vv 1) (vv 2) (vv 3) (vv 4) (vv 5)) < 0 := by
    rw [← e]
    exact hneg
  have ht : tauH (vv 0) (vv 1) (vv 2) (vv 3) (vv 4) (vv 5) < 89 / 125 := by
    have := hneg'
    rw [taustar_6I1 hq.poly] at this
    linarith
  by_cases hd : dist (vv 0) (vv 2) ≤ 301 / 100 ∨ dist (vv 1) (vv 3) ≤ 301 / 100 ∨
      dist (vv 2) (vv 4) ≤ 301 / 100 ∨ dist (vv 3) (vv 5) ≤ 301 / 100 ∨
      dist (vv 4) (vv 0) ≤ 301 / 100 ∨ dist (vv 5) (vv 1) ≤ 301 / 100 ∨
      dist (vv 0) (vv 3) ≤ 301 / 100 ∨ dist (vv 1) (vv 4) ≤ 301 / 100 ∨
      dist (vv 2) (vv 5) ≤ 301 / 100
  · exact oeh_cut hq ht hd
  simp only [not_or, not_le] at hd
  have D : HDiag (vv 0) (vv 1) (vv 2) (vv 3) (vv 4) (vv 5) := hd
  exact oeh_6T1 hq ht (oeh_core tm hq (by rw [← e]; exact hmin0) hneg'
    (by rw [← e]; exact hi0) D) D

end Kepler.Sample
