/-
Sample port, towards Flyspeck's `KCBLRQC` (`tame/ssreflect/KCBLRQC-compiled.hl`): the other
bounds of the average angles at a node, with `DIH_Y_INEQ` of `tame/Inequalities.hl`.

* `dih_x_arccos`, `dih_x_mono4`: the dihedral angle as an arccosine, and its growth with the
  opposite edge (`DIH_X_MONO_LT_4`, not strict);
* `dih_y_ineq`: the inequality `2570626711`, which has the opposite edge `2.52`, for all
  opposite edges of length at least `2.52` (`DIH_Y_INEQ`);
* `big_dart_bound`: the angle of a dart of a face with more than three darts is more than
  `1.15` (`non_triangular_face_azim_dart_bound`);
* `azimp_hi`, `azimq_lo`, `azimr_lo`: the average angle of the triangles at a node is at most
  `1.9`, and those of the quadrilaterals and of the exceptional faces are at least `1.15`.

The nonlinear inequalities `5490182221` and `2570626711` are hypotheses.
-/
import KeplerSample.DihY

namespace Kepler.Sample
open Set Function Real

variable {V : Set Space}

/-! ### The dihedral angle and the opposite edge -/

theorem arccos_arctan_aux {n P : ℝ} (hP : 0 < P) :
    arccos (n / √(n ^ 2 + P)) = π / 2 + arctan (-n / √P) := by
  have hSS : 0 < n ^ 2 + P := by positivity
  obtain ⟨S, hSdef⟩ : ∃ S, S = √(n ^ 2 + P) := ⟨_, rfl⟩
  have hS : 0 < S := by rw [hSdef]; exact sqrt_pos.2 hSS
  have hS2 : S ^ 2 = n ^ 2 + P := by rw [hSdef, sq_sqrt hSS.le]
  rw [← hSdef]
  have habs : -S < n ∧ n < S := abs_lt_of_sq_lt_sq' (by rw [hS2]; linarith) hS.le
  have hc : n / S ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by rw [lt_div_iff₀ hS]; linarith [habs.1], (div_lt_one hS).2 habs.2⟩
  have e1 : 1 - (n / S) ^ 2 = P / S ^ 2 := by
    field_simp
    linarith
  have e2 : √(1 - (n / S) ^ 2) = √P / S := by
    rw [e1, Real.sqrt_div hP.le, Real.sqrt_sq hS.le]
  have hR : 0 < √P := sqrt_pos.2 hP
  have e3 : n / S / (√P / S) = n / √P := by
    field_simp
  rw [arccos, arcsin_eq_arctan hc, e2, e3, neg_div, arctan_neg]
  ring

/-- The dihedral angle as an arccosine. -/
theorem dih_x_arccos {x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 0 < x1)
    (hd : 0 < FS.delta_x x1 x2 x3 x4 x5 x6) :
    FS.dih_x x1 x2 x3 x4 x5 x6 = arccos (FS.delta_x4 x1 x2 x3 x4 x5 x6 /
      √(FS.delta_x4 x1 x2 x3 x4 x5 x6 ^ 2 + 4 * x1 * FS.delta_x x1 x2 x3 x4 x5 x6)) :=
  (arccos_arctan_aux (mul_pos (mul_pos four_pos h1) hd)).symm

/-- The number under the square root does not depend on the opposite edge. -/
theorem delta_K (x1 x2 x3 x4 x4' x5 x6 : ℝ) :
    FS.delta_x4 x1 x2 x3 x4 x5 x6 ^ 2 + 4 * x1 * FS.delta_x x1 x2 x3 x4 x5 x6 =
      FS.delta_x4 x1 x2 x3 x4' x5 x6 ^ 2 + 4 * x1 * FS.delta_x x1 x2 x3 x4' x5 x6 := by
  unfold FS.delta_x4 FS.delta_x; ring

theorem delta_x4_sub (x1 x2 x3 x4 x4' x5 x6 : ℝ) :
    FS.delta_x4 x1 x2 x3 x4 x5 x6 = FS.delta_x4 x1 x2 x3 x4' x5 x6 - 2 * x1 * (x4 - x4') := by
  unfold FS.delta_x4; ring

/-- `DIH_X_MONO_LT_4`, not strict. -/
theorem dih_x_mono4 {x1 x2 x3 x4 x4' x5 x6 : ℝ} (h1 : 0 < x1) (h4 : x4' ≤ x4)
    (hd : 0 < FS.delta_x x1 x2 x3 x4 x5 x6) (hd' : 0 < FS.delta_x x1 x2 x3 x4' x5 x6) :
    FS.dih_x x1 x2 x3 x4' x5 x6 ≤ FS.dih_x x1 x2 x3 x4 x5 x6 := by
  rw [dih_x_arccos h1 hd, dih_x_arccos h1 hd', delta_K x1 x2 x3 x4 x4' x5 x6]
  apply arccos_le_arccos
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  rw [delta_x4_sub x1 x2 x3 x4 x4' x5 x6]
  nlinarith [mul_nonneg h1.le (sub_nonneg.2 h4)]

theorem hsqrt_nonpos {x : ℝ} (h : x ≤ 0) : Flyspeck.hsqrt x ≤ 0 := by
  unfold Flyspeck.hsqrt
  split_ifs
  · rw [Real.sqrt_eq_zero'.2 h]
  · exact neg_nonpos.2 (sqrt_nonneg _)

/-- Flyspeck's dihedral angle of a degenerate simplex, where it is not positive. -/
theorem dih_x_degenerate {x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 0 ≤ x1)
    (hd : FS.delta_x x1 x2 x3 x4 x5 x6 ≤ 0) (ht : 0 < FS.delta_x4 x1 x2 x3 x4 x5 x6) :
    Flyspeck.dih_x x1 x2 x3 x4 x5 x6 ≤ 0 := by
  unfold Flyspeck.dih_x
  rw [Flyspeck.Derive.delta_x_eq, Flyspeck.Derive.delta_x4_eq]
  have hs : Flyspeck.hsqrt (4 * x1 * FS.delta_x x1 x2 x3 x4 x5 x6) ≤ 0 :=
    hsqrt_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hd)
  unfold Flyspeck.atn2
  simp only
  rw [if_neg (not_lt.2 (hs.trans (abs_nonneg _))), if_neg (by linarith), if_pos (by linarith)]
  have := arctan_nonneg.2 (div_nonneg_of_nonpos hs
    (by linarith : -FS.delta_x4 x1 x2 x3 x4 x5 x6 ≤ 0))
  linarith

/-- `DIH_Y_INEQ`: the inequality `2570626711` for all opposite edges of length at least
`2.52`. -/
theorem dih_y_ineq (hineq : Flyspeck.r_2570626711) {y1 y2 y3 y4 y5 y6 : ℝ}
    (b1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (b2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (b3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (b4 : 63 / 25 ≤ y4) (b5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (b6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25)
    (hd : 0 < FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) :
    23 / 20 < Flyspeck.dih_y y1 y2 y3 y4 y5 y6 := by
  have hh : (2 : ℝ) * Flyspeck.h0 = 63 / 25 := by unfold Flyspeck.h0; norm_num
  have key := hineq y1 y2 y3 (63 / 25) y5 y6
  simp only [Flyspeck.ineq, hh] at key
  have k := key b1 b2 b3 ⟨le_rfl, le_rfl⟩ b5 b6
  have h1 : 0 < y1 * y1 := by nlinarith [b1.1]
  have h44 : (63 / 25 : ℝ) * (63 / 25) ≤ y4 * y4 := by nlinarith
  rw [Flyspeck.Derive.dih_y_eq (by linarith [b1.1]) hd]
  by_cases hd' : 0 < FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (63 / 25 * (63 / 25)) (y5 * y5)
      (y6 * y6)
  · rw [Flyspeck.Derive.dih_y_eq (by linarith [b1.1]) hd'] at k
    exact lt_of_lt_of_le k (dih_x_mono4 h1 h44 hd hd')
  · have ht' : FS.delta_x4 (y1 * y1) (y2 * y2) (y3 * y3) (63 / 25 * (63 / 25)) (y5 * y5)
        (y6 * y6) ≤ 0 := by
      by_contra hn
      have := dih_x_degenerate h1.le (not_lt.1 hd') (not_le.1 hn)
      unfold Flyspeck.dih_y at k
      linarith
    have ht : FS.delta_x4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) ≤ 0 := by
      rw [delta_x4_sub (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (63 / 25 * (63 / 25))]
      nlinarith [mul_nonneg h1.le (sub_nonneg.2 h44)]
    rw [dih_x_arccos h1 hd]
    have := arccos_le_arccos (div_nonpos_of_nonpos_of_nonneg ht (sqrt_nonneg
      (FS.delta_x4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) ^ 2 +
        4 * (y1 * y1) *
          FS.delta_x (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))))
    rw [arccos_zero] at this
    linarith [pi_gt_three]

/-! ### Faces with more than three darts -/

/-- `non_triangular_face_azim_dart_bound`. -/
theorem big_dart_bound (h : contravening V) (hineq : Flyspeck.r_2570626711)
    {y : Space × Space} (hy : y ∈ (hypermapOfFan V (ESTD V)).dart)
    (h4 : 3 < ((hypermapOfFan V (ESTD V)).face y).ncard) :
    23 / 20 < azimDart V (ESTD V) y := by
  have hfan := CONTRAVENING_FAN h
  have hfs := CONTRAVENING_IMP_FULLY_SURROUNDED h
  obtain ⟨hd, -, -, hf⟩ := fan_elms hfan
  unfold Hypermap.face at h4
  rw [hd] at hy
  rw [hf] at h4
  have hD : FaceData V (ESTD V) y (orbitMap (ffOfHyp 0 V (ESTD V)) y)
      (nodesOf (orbitMap (ffOfHyp 0 V (ESTD V)) y))
      (edgesOf (orbitMap (ffOfHyp 0 V (ESTD V)) y)) := ⟨hfan, hfs, hy, rfl, rfl, rfl⟩
  obtain ⟨K, hcard, -, -, hne⟩ := hD.period
  have hfst := face_fst_injOn hfan hfs hy
  have hF := hD.ff_mem hD.mem0
  have hFD := hD.dart hF
  obtain ⟨r, hro, hrp, hr2, hT, -⟩ := face_prev hfan hfs hy hD.mem0
  have hrD := hD.dart hro
  have e1 : (ffOfHyp 0 V (ESTD V) y).1 = y.2 := ff_fst hy
  have n1 : (ffOfHyp 0 V (ESTD V) y).1 ≠ r.1 := by
    intro e
    have e' : ffOfHyp 0 V (ESTD V) y = r := hfst hF hro e
    refine hne 2 (by norm_num) (by omega) ?_
    show ffOfHyp 0 V (ESTD V) (ffOfHyp 0 V (ESTD V) y) = y
    rw [e']; exact hrp
  have n2 : ((ffOfHyp 0 V (ESTD V) y).1, r.1) ∉ orbitMap (ffOfHyp 0 V (ESTD V)) y := by
    intro hm
    have e' : ((ffOfHyp 0 V (ESTD V) y).1, r.1) = ffOfHyp 0 V (ESTD V) y := hfst hm hF rfl
    have e2 : (ffOfHyp 0 V (ESTD V) y).2 = r.1 := (congrArg Prod.snd e').symm
    have e3 : ffOfHyp 0 V (ESTD V) (ffOfHyp 0 V (ESTD V) y) = r :=
      hfst (hD.ff_mem hF) hro (by show (ffOfHyp 0 V (ESTD V) (ffOfHyp 0 V (ESTD V) y)).1 = r.1
                                  rw [ff_fst hFD, e2])
    refine hne 3 (by norm_num) (by omega) ?_
    show ffOfHyp 0 V (ESTD V) (ffOfHyp 0 V (ESTD V) (ffOfHyp 0 V (ESTD V) y)) = y
    rw [e3]; exact hrp
  have n3 : (r.1, (ffOfHyp 0 V (ESTD V) y).1) ∉ orbitMap (ffOfHyp 0 V (ESTD V)) y := by
    intro hm
    have e' : (r.1, (ffOfHyp 0 V (ESTD V) y).1) = r := hfst hm hro rfl
    have e2 : (ffOfHyp 0 V (ESTD V) y).1 = r.2 := congrArg Prod.snd e'
    exact (dart_edge hfan hfs (v := y.1) (u := y.2) hy).2.2.2.2.2 (by rw [← hr2, ← e2, e1])
  have hdiag := face_diag h hy hF hro n1 n2 n3
  rw [e1] at hdiag
  have hh : (2 : ℝ) * h0 = 252 / 100 := by unfold h0; norm_num
  obtain ⟨-, m0, m1, -⟩ := dart_edge hfan hfs (v := y.1) (u := y.2) hy
  obtain ⟨-, m2, -⟩ := dart_edge hfan hfs (v := r.1) (u := r.2) hrD
  obtain ⟨a0, b0⟩ := annulus_norm (h.2.1 m0)
  obtain ⟨a1, b1⟩ := annulus_norm (h.2.1 m1)
  obtain ⟨a2, b2⟩ := annulus_norm (h.2.1 m2)
  obtain ⟨p6, q6⟩ := dart_dist h (a := y.1) (b := y.2) hy
  obtain ⟨p5, q5⟩ := dart_dist h (a := r.1) (b := r.2) hrD
  rw [hr2, dist_comm] at p5 q5
  rw [hh] at q5 q6 hdiag
  have hdel := delta_x_triple y.1 y.2 r.1
  simp only [pow_two] at hdel
  rw [azimDart_dih_y hfan hfs hrD hrp]
  exact dih_y_ineq hineq ⟨a0, by linarith⟩ ⟨a1, by linarith⟩ ⟨a2, by linarith⟩ (by linarith)
    ⟨p5, by linarith⟩ ⟨p6, by linarith⟩
    (by rw [hdel]; have := mul_pos hT hT; linarith)

/-! ### The averages -/

theorem aAzim_ge (P : ℕ → Prop) {d : Space × Space}
    (hd : d ∈ (hypermapOfFan V (ESTD V)).dart) {c : ℝ}
    (hne : ((hypermapOfFan V (ESTD V)).nodeDarts P d).ncard ≠ 0)
    (hb : ∀ y ∈ (hypermapOfFan V (ESTD V)).nodeDarts P d, c ≤ azimDart V (ESTD V) y) :
    c ≤ aAzim P V d := by
  have hfin := Hypermap.nodeDarts_finite (hypermapOfFan V (ESTD V)) hd P
  have hpos : (0 : ℝ) < ((hypermapOfFan V (ESTD V)).nodeDarts P d).ncard := by
    exact_mod_cast Nat.pos_of_ne_zero hne
  unfold aAzim
  rw [le_div_iff₀ hpos, finsum_mem_eq_finite_toFinset_sum _ hfin, ncard_eq_toFinset_card _ hfin]
  have := Finset.card_nsmul_le_sum hfin.toFinset (fun y => azimDart V (ESTD V) y) c
    (fun y hy => hb y ((Finite.mem_toFinset hfin).1 hy))
  rw [nsmul_eq_mul] at this
  linarith

theorem aAzim_le (P : ℕ → Prop) {d : Space × Space}
    (hd : d ∈ (hypermapOfFan V (ESTD V)).dart) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ y ∈ (hypermapOfFan V (ESTD V)).nodeDarts P d, azimDart V (ESTD V) y ≤ c) :
    aAzim P V d ≤ c := by
  have hfin := Hypermap.nodeDarts_finite (hypermapOfFan V (ESTD V)) hd P
  by_cases h0 : ((hypermapOfFan V (ESTD V)).nodeDarts P d).ncard = 0
  · unfold aAzim
    rw [h0]
    simpa using hc
  have hpos : (0 : ℝ) < ((hypermapOfFan V (ESTD V)).nodeDarts P d).ncard := by
    exact_mod_cast Nat.pos_of_ne_zero h0
  unfold aAzim
  rw [div_le_iff₀ hpos, finsum_mem_eq_finite_toFinset_sum _ hfin, ncard_eq_toFinset_card _ hfin]
  have := Finset.sum_le_card_nsmul hfin.toFinset (fun y => azimDart V (ESTD V) y) c
    (fun y hy => hb y ((Finite.mem_toFinset hfin).1 hy))
  rw [nsmul_eq_mul] at this
  linarith

/-- `azimp_hi`. -/
theorem azimp_hi (h : contravening V) (hineq : Flyspeck.r_5490182221) {d : Space × Space}
    (hd : d ∈ (hypermapOfFan V (ESTD V)).dart) : aAzim (fun n => n = 3) V d ≤ 19 / 10 := by
  refine aAzim_le _ hd (by norm_num) fun y hy => ?_
  obtain ⟨y1, y2, y3, y4, y5, y6, e, b1, b2, b3, b4, b5, b6⟩ :=
    tri_dart_std h (Hypermap.node_subset _ hd hy.1) hy.2
  have key := hineq y1 y2 y3 y4 y5 y6
  simp only [Flyspeck.dart_std3, Flyspeck.ineq] at key
  have := key b1 b2 b3 b4 b5 b6
  rw [e]
  linarith

/-- `azimq_lo`. -/
theorem azimq_lo (h : contravening V) (hineq : Flyspeck.r_2570626711) {d : Space × Space}
    (hd : d ∈ (hypermapOfFan V (ESTD V)).dart)
    (hq : ((hypermapOfFan V (ESTD V)).setOfQuadrilateralsMeetingNode d).ncard ≠ 0) :
    23 / 20 ≤ aAzim (fun n => n = 4) V d := by
  rw [(type_card h hd).2.1] at hq
  refine aAzim_ge _ hd hq fun y hy => ?_
  have h4 : ((hypermapOfFan V (ESTD V)).face y).ncard = 4 := hy.2
  exact (big_dart_bound h hineq (Hypermap.node_subset _ hd hy.1) (by omega)).le

/-- `azimr_lo`. -/
theorem azimr_lo (h : contravening V) (hineq : Flyspeck.r_2570626711) {d : Space × Space}
    (hd : d ∈ (hypermapOfFan V (ESTD V)).dart)
    (hr : ((hypermapOfFan V (ESTD V)).setOfExceptionalMeetingNode d).ncard ≠ 0) :
    23 / 20 ≤ aAzim (fun n => n ≥ 5) V d := by
  rw [(type_card h hd).2.2] at hr
  refine aAzim_ge _ hd hr fun y hy => ?_
  have h5 : ((hypermapOfFan V (ESTD V)).face y).ncard ≥ 5 := hy.2
  exact (big_dart_bound h hineq (Hypermap.node_subset _ hd hy.1) (by omega)).le

end Kepler.Sample
