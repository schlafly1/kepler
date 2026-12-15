/-
Sample port, towards `q3_ineq` and `q4_ineq` of Flyspeck's `KCBLRQC`: the faces with four darts,
cut along a diagonal (`formal_lp/hypermap/ineqs/lp_ineqs_proofs.vhl`: `dart4_tauVEF_eq_tauq`,
`tauq_cross_split`, `dart4_azim_cross_split`, `dart4_y4'_lo`).

* `tauq`: Flyspeck's `tauq` (`general/sphere.hl`);
* `dihV_swap`, `azim_dihV`, `delta_y_pos`: the angle `dihV` and `delta_y` of three points;
* `tauVEF_quad`: for a face with the nodes `v0 v1 v2 v3`, `tauVEF` is `tau3 v0 v1 v3 + tau3 v2 v1 v3`
  and also `tau3 v0 v3 v2 + tau3 v0 v1 v2`, and the angle at `v0` is the sum of the angles of the
  two triangles at `v0`;
* `quad_dart_tauq`: for a dart of a face with four darts of a contravening packing, the angle is
  `dih_y` and `tauVEF` of the face is `tauq` of nine lengths, both are sums for the other
  diagonal, with the bounds of the lengths;
* `delta_y_nonneg4`: `delta_y` of four points is not negative.
-/
import KeplerSample.PIneq
import KeplerSample.FaceSolid

namespace Kepler.Sample
open Set Function Real

variable {V : Set Space} {E : Set (Set Space)}

local macro "tr" : tactic =>
  `(tactic| (simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]; ring))

/-- `tauq` (`general/sphere.hl`). -/
noncomputable def tauq (y1 y2 y3 y4 y5 y6 y7 y8 y9 : ℝ) : ℝ :=
  Flyspeck.taum y1 y2 y3 y4 y5 y6 + Flyspeck.taum y7 y2 y3 y4 y8 y9

theorem dihV_swap (a b c : Space) : dihV 0 a b c = dihV 0 a c b := by
  rw [dihV_proj, dihV_proj, real_inner_comm, mul_comm]

theorem azim_dihV {a b c : Space} (hT : 0 < triple a b c) : azim 0 a b c = dihV 0 a b c :=
  azim_eq_dihV (not_collinear_of_triple hT.ne')
    (not_collinear_of_triple (b := c) (c := b) (by rw [triple_swap]; exact neg_ne_zero.2 hT.ne'))
    (mu_wedge hT).2.2.le

theorem triple_ne {a b c : Space} (h : triple a b c ≠ 0) : a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; exact h (by tr))

theorem delta_y_pos {a b c : Space} (hT : triple a b c ≠ 0) :
    0 < Flyspeck.delta_y ‖a‖ ‖b‖ ‖c‖ (dist b c) (dist a c) (dist a b) := by
  have hd := delta_x_triple a b c
  simp only [pow_two] at hd
  unfold Flyspeck.delta_y
  rw [Flyspeck.Derive.delta_x_eq, hd]
  linarith [mul_self_pos.2 hT]

/-- `delta_y` of four points is not negative (`DELTA_POS_4POINTS`). -/
theorem delta_y_nonneg4 (x0 x1 x2 x3 : Space) :
    0 ≤ Flyspeck.delta_y (dist x1 x0) (dist x2 x0) (dist x3 x0) (dist x2 x3) (dist x1 x3)
      (dist x1 x2) := by
  have hd := delta_x_triple (x1 - x0) (x2 - x0) (x3 - x0)
  simp only [pow_two, dist_sub_right, ← dist_eq_norm] at hd
  unfold Flyspeck.delta_y
  rw [Flyspeck.Derive.delta_x_eq, hd]
  nlinarith [mul_self_nonneg (triple (x1 - x0) (x2 - x0) (x3 - x0))]

/-- `tauVEF` of a face with four darts, for the two diagonals. -/
theorem tauVEF_quad (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {d0 : Space × Space}
    (hd0 : d0 ∈ dartsOfHyp E V) (hV : ∀ v ∈ V, ‖v‖ ≤ 252 / 100)
    (h4 : (orbitMap (ffOfHyp 0 V E) d0).ncard = 4) :
    ∃ v0 v1 v2 v3 : Space, d0 = (v0, v1) ∧
      ((v0, v1) ∈ orbitMap (ffOfHyp 0 V E) d0 ∧ (v1, v2) ∈ orbitMap (ffOfHyp 0 V E) d0 ∧
        (v2, v3) ∈ orbitMap (ffOfHyp 0 V E) d0 ∧ (v3, v0) ∈ orbitMap (ffOfHyp 0 V E) d0) ∧
      (∀ q ∈ orbitMap (ffOfHyp 0 V E) d0,
        q = (v0, v1) ∨ q = (v1, v2) ∨ q = (v2, v3) ∨ q = (v3, v0)) ∧
      (0 < triple v0 v1 v3 ∧ 0 < triple v1 v2 v0 ∧ 0 < triple v2 v3 v1 ∧ 0 < triple v3 v0 v2) ∧
      azimDart V E (v0, v1) = dihV 0 v0 v1 v3 ∧
      tauVEF V E (orbitMap (ffOfHyp 0 V E) d0) = tau3 v0 v1 v3 + tau3 v2 v1 v3 ∧
      tauVEF V E (orbitMap (ffOfHyp 0 V E) d0) = tau3 v0 v3 v2 + tau3 v0 v1 v2 ∧
      dihV 0 v0 v1 v3 = dihV 0 v0 v3 v2 + dihV 0 v0 v1 v2 := by
  obtain ⟨v, K, hC, hpair, hper, hinj⟩ := exists_chain hfan hfs hd0
  have hne : ∀ i i', i ≤ K → i' ≤ K → (v i, v (i + 1)) = (v i', v (i' + 1)) → i = i' :=
    fun i i' hi hi' h => hinj i i' hi hi' (by rw [hpair i, hpair i']; exact h)
  have himg : orbitMap (ffOfHyp 0 V E) d0 =
      (fun j => (v j, v (j + 1))) '' ↑(Finset.range (K + 1)) := by
    ext q
    constructor
    · rintro ⟨n, -, rfl⟩
      have hmod : (ffOfHyp 0 V E)^[n % (K + 1)] d0 = (ffOfHyp 0 V E)^[n] d0 :=
        (show IsPeriodicPt (ffOfHyp 0 V E) (K + 1) d0 from hper).iterate_mod_apply n
      refine ⟨n % (K + 1), ?_, ?_⟩
      · rw [Finset.coe_range, mem_Iio]; exact Nat.mod_lt _ (by omega)
      · show (v (n % (K + 1)), v (n % (K + 1) + 1)) = _
        rw [← hpair, hmod]
    · rintro ⟨j, -, rfl⟩
      exact ⟨j, Nat.zero_le _, (hpair j).symm⟩
  have hinjOn : InjOn (fun j => (v j, v (j + 1))) ↑(Finset.range (K + 1)) := by
    intro i hi j hj h
    rw [Finset.coe_range, mem_Iio] at hi hj
    exact hne i j (by omega) (by omega) h
  have hK : K = 3 := by
    rw [himg, hinjOn.ncard_image, ncard_coe_finset, Finset.card_range] at h4
    omega
  subst hK
  have hv4 : v 4 = v 0 := by have := hC.per 0; simpa using this
  have hv5 : v 5 = v 1 := hC.per 1
  have hv6 : v 6 = v 2 := hC.per 2
  have hmem : ∀ j, (v j, v (j + 1)) ∈ orbitMap (ffOfHyp 0 V E) d0 :=
    fun j => ⟨j, Nat.zero_le _, (hpair j).symm⟩
  have hdartD : ∀ j, (v j, v (j + 1)) ∈ dartsOfHyp E V := fun j => Or.inl (hC.dart j)
  have hdart : ∀ j, azimDart V E (v (j + 1), v (j + 2)) = dihV 0 (v (j + 1)) (v (j + 2)) (v j) :=
    fun j => by
      have := hpair (j + 1)
      rw [iterate_succ_apply', hpair j] at this
      rw [dart_azim hfan hfs (hC.dart j) this]
      exact azim_dihV (hC.conv j)
  have hadd : ∀ j, dihV 0 (v (j + 1)) (v (j + 2)) (v j) =
      dihV 0 (v (j + 1)) (v (j + 2)) (v (j + 3)) + dihV 0 (v (j + 1)) (v (j + 3)) (v j) :=
    fun j => by
      have T3 : 0 < triple (v (j + 1)) (v (j + 2)) (v j) := hC.conv j
      have T1 : 0 < triple (v (j + 1)) (v (j + 2)) (v (j + 3)) := by
        rw [triple_rot]; exact hC.conv (j + 1)
      have T2 : 0 < triple (v (j + 1)) (v (j + 3)) (v j) := by
        have key := hC.conv (j + 3)
        have e4 : v (j + 3 + 1) = v j := by
          have := hC.per j
          rwa [show j + (3 + 1) = j + 3 + 1 by omega] at this
        have e5 : v (j + 3 + 1 + 1) = v (j + 1) := by
          have := hC.per (j + 1)
          rwa [show j + 1 + (3 + 1) = j + 3 + 1 + 1 by omega] at this
        rw [e4, e5] at key
        rw [← triple_rot]; exact key
      rw [← azim_dihV T3, ← azim_dihV T1, ← azim_dihV T2]
      exact (azim_add_triple T1 T2 T3).symm
  have hw : ∀ j, 1 + sol0 / π * (1 - lmfun (hDart (v j, v (j + 1)))) = Flyspeck.rho ‖v j‖ :=
    fun j => by
      rw [rho_lmfun (hV _ (dart_edge hfan hfs (hdartD j)).2.1)]
      rfl
  -- the angles of the four darts
  have ea0 := hdart 3
  have ea1 := hdart 0
  have ea2 := hdart 1
  have ea3 := hdart 2
  simp only [zero_add, Nat.reduceAdd, hv4, hv5, hv6] at ea0 ea1 ea2 ea3
  have a0 := hadd 3
  have a1 := hadd 0
  have a2 := hadd 1
  have a3 := hadd 2
  simp only [zero_add, Nat.reduceAdd, hv4, hv5, hv6] at a0 a1 a2 a3
  have c0 : 0 < triple (v 0) (v 1) (v 3) := by
    have := hC.conv 3
    simp only [Nat.reduceAdd, hv4, hv5] at this
    exact this
  have c1 : 0 < triple (v 1) (v 2) (v 0) := hC.conv 0
  have c2 : 0 < triple (v 2) (v 3) (v 1) := hC.conv 1
  have c3 : 0 < triple (v 3) (v 0) (v 2) := by
    have := hC.conv 2
    simp only [Nat.reduceAdd, hv4] at this
    exact this
  have hsum : tauVEF V E (orbitMap (ffOfHyp 0 V E) d0) =
      Flyspeck.rho ‖v 0‖ * dihV 0 (v 0) (v 1) (v 3) +
        Flyspeck.rho ‖v 1‖ * dihV 0 (v 1) (v 2) (v 0) +
        Flyspeck.rho ‖v 2‖ * dihV 0 (v 2) (v 3) (v 1) +
        Flyspeck.rho ‖v 3‖ * dihV 0 (v 3) (v 0) (v 2) - 2 * (π + sol0) := by
    unfold tauVEF
    rw [h4, himg, finsum_mem_image hinjOn, finsum_mem_coe_finset, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hw, hw, hw, hw]
    simp only [zero_add, Nat.reduceAdd, hv4]
    rw [ea0, ea1, ea2, ea3]
    push_cast
    ring
  refine ⟨v 0, v 1, v 2, v 3, hpair 0, ⟨hmem 0, hmem 1, hmem 2, ?_⟩, ?_, ⟨c0, c1, c2, c3⟩, ea0,
    ?_, ?_, ?_⟩
  · have := hmem 3; rwa [show v (3 + 1) = v 0 from hv4] at this
  · intro q hq
    rw [himg] at hq
    obtain ⟨j, hj, rfl⟩ := hq
    rw [Finset.coe_range, mem_Iio] at hj
    interval_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (by show (v 3, v 4) = _; rw [hv4])))
  · rw [hsum]
    unfold tau3
    linear_combination Flyspeck.rho ‖v 1‖ * a1 - Flyspeck.rho ‖v 1‖ * dihV_swap (v 1) (v 3) (v 2) -
      Flyspeck.rho ‖v 2‖ * dihV_swap (v 2) (v 1) (v 3) + Flyspeck.rho ‖v 3‖ * a3 -
      Flyspeck.rho ‖v 3‖ * dihV_swap (v 3) (v 2) (v 1)
  · rw [hsum]
    unfold tau3
    linear_combination Flyspeck.rho ‖v 0‖ * a0 - Flyspeck.rho ‖v 0‖ * dihV_swap (v 0) (v 3) (v 2) +
      Flyspeck.rho ‖v 2‖ * a2 - Flyspeck.rho ‖v 2‖ * dihV_swap (v 2) (v 0) (v 3) -
      Flyspeck.rho ‖v 3‖ * dihV_swap (v 3) (v 2) (v 0)
  · linear_combination a0 - dihV_swap (v 0) (v 3) (v 2)

/-- `dart4_tauVEF_eq_tauq`, `tauq_cross_split`, `dart4_azim_cross_split` and `dart4_y4'_lo`: a
dart of a face with four darts. The lengths `y4` and `c` are the two diagonals. -/
theorem quad_dart_tauq (h : contravening V) {y : Space × Space}
    (hy : y ∈ (hypermapOfFan V (ESTD V)).dart)
    (h4 : ((hypermapOfFan V (ESTD V)).face y).ncard = 4) :
    ∃ y1 y2 y3 y4 y5 y6 y7 y8 y9 c : ℝ,
      azimDart V (ESTD V) y = Flyspeck.dih_y y1 y2 y3 y4 y5 y6 ∧
      tauVEF V (ESTD V) ((hypermapOfFan V (ESTD V)).face y) = tauq y1 y2 y3 y4 y5 y6 y7 y8 y9 ∧
      tauq y1 y2 y3 y4 y5 y6 y7 y8 y9 =
        Flyspeck.taum y1 y3 y7 y8 c y5 + Flyspeck.taum y1 y2 y7 y9 c y6 ∧
      Flyspeck.dih_y y1 y2 y3 y4 y5 y6 =
        Flyspeck.dih_y y1 y3 y7 y8 c y5 + Flyspeck.dih_y y1 y2 y7 y9 c y6 ∧
      ((2 ≤ y1 ∧ y1 ≤ 63 / 25) ∧ (2 ≤ y2 ∧ y2 ≤ 63 / 25) ∧ (2 ≤ y3 ∧ y3 ≤ 63 / 25) ∧
        (2 ≤ y7 ∧ y7 ≤ 63 / 25)) ∧
      ((2 ≤ y5 ∧ y5 ≤ 63 / 25) ∧ (2 ≤ y6 ∧ y6 ≤ 63 / 25) ∧ (2 ≤ y8 ∧ y8 ≤ 63 / 25) ∧
        (2 ≤ y9 ∧ y9 ≤ 63 / 25)) ∧
      (63 / 25 < y4 ∧ y4 ≤ y2 + y3 ∧ 63 / 25 < c ∧ c ≤ y1 + y7) ∧
      0 < Flyspeck.delta_y y1 y2 y3 y4 y5 y6 ∧ 0 < Flyspeck.delta_y y7 y2 y3 y4 y8 y9 ∧
      0 < Flyspeck.delta_y y1 y3 y7 y8 c y5 ∧ 0 < Flyspeck.delta_y y1 y2 y7 y9 c y6 ∧
      0 ≤ Flyspeck.delta_y y4 y9 y6 c y5 y8 := by
  have hfan := CONTRAVENING_FAN h
  have hfs := CONTRAVENING_IMP_FULLY_SURROUNDED h
  obtain ⟨hd, -, -, hf⟩ := fan_elms hfan
  unfold Hypermap.face at h4 ⊢
  rw [hd] at hy
  rw [hf] at h4 ⊢
  obtain ⟨v0, v1, v2, v3, rfl, ⟨m01, m12, m23, m30⟩, horb, ⟨c0, c1, c2, c3⟩, ea, e1, e2, eA⟩ :=
    tauVEF_quad hfan hfs hy (fun v hv => (annulus_norm (h.2.1 hv)).2) h4
  obtain ⟨hfinD, -, -, hperm, -⟩ := HYP_is_hypermap (x := 0) hfan
  have d01 := orbit_subset hperm hy m01
  have d12 := orbit_subset hperm hy m12
  have d23 := orbit_subset hperm hy m23
  have d30 := orbit_subset hperm hy m30
  obtain ⟨-, m0, m1, -⟩ := dart_edge hfan hfs d01
  obtain ⟨-, m2, m3, -⟩ := dart_edge hfan hfs d23
  obtain ⟨A0, B0⟩ := annulus_norm (h.2.1 m0)
  obtain ⟨A1, B1⟩ := annulus_norm (h.2.1 m1)
  obtain ⟨A2, B2⟩ := annulus_norm (h.2.1 m2)
  obtain ⟨A3, B3⟩ := annulus_norm (h.2.1 m3)
  obtain ⟨p01, q01⟩ := dart_dist h d01
  obtain ⟨p12, q12⟩ := dart_dist h d12
  obtain ⟨p23, q23⟩ := dart_dist h d23
  obtain ⟨p30, q30⟩ := dart_dist h d30
  -- the nodes are different
  obtain ⟨n01, n13, -⟩ := triple_ne c0.ne'
  obtain ⟨n12, -, n02'⟩ := triple_ne c1.ne'
  obtain ⟨n23, -, -⟩ := triple_ne c2.ne'
  obtain ⟨n30, -, -⟩ := triple_ne c3.ne'
  have n02 : v0 ≠ v2 := fun e => by
    have := (triple_ne c1.ne').2.1
    exact this e.symm
  -- the diagonals
  have g13 : 2 * h0 < dist v1 v3 := by
    refine face_diag h hy (p := (v1, v2)) (q := (v3, v0)) m12 m30 n13 (fun hm => ?_) (fun hm => ?_)
    · rcases horb _ hm with e | e | e | e
      · exact n01 (Prod.mk.inj e).1.symm
      · exact n23 (Prod.mk.inj e).2.symm
      · exact n12 (Prod.mk.inj e).1
      · exact n13 (Prod.mk.inj e).1
    · rcases horb _ hm with e | e | e | e
      · exact n30 (Prod.mk.inj e).1
      · exact n13 (Prod.mk.inj e).1.symm
      · exact n23 (Prod.mk.inj e).1.symm
      · exact n01 (Prod.mk.inj e).2.symm
  have g02 : 2 * h0 < dist v0 v2 := by
    refine face_diag h hy (p := (v0, v1)) (q := (v2, v3)) m01 m23 n02 (fun hm => ?_) (fun hm => ?_)
    · rcases horb _ hm with e | e | e | e
      · exact n12 (Prod.mk.inj e).2.symm
      · exact n01 (Prod.mk.inj e).1
      · exact n02 (Prod.mk.inj e).1
      · exact n30 (Prod.mk.inj e).1.symm
    · rcases horb _ hm with e | e | e | e
      · exact n02 (Prod.mk.inj e).1.symm
      · exact n12 (Prod.mk.inj e).1.symm
      · exact n30 (Prod.mk.inj e).2.symm
      · exact n23 (Prod.mk.inj e).1
  have hh : (2 : ℝ) * h0 = 63 / 25 := by unfold h0; norm_num
  rw [hh] at q01 q12 q23 q30 g13 g02
  have hB : (252 : ℝ) / 100 = 63 / 25 := by norm_num
  rw [hB] at B0 B1 B2 B3
  -- the triples of the four triangles
  have t013 : triple v0 v1 v3 ≠ 0 := c0.ne'
  have t213 : triple v2 v1 v3 ≠ 0 := by
    rw [triple_swap]; exact neg_ne_zero.2 c2.ne'
  have t032 : triple v0 v3 v2 ≠ 0 := by
    rw [triple_swap, ← triple_rot]; exact neg_ne_zero.2 c3.ne'
  have t012 : triple v0 v1 v2 ≠ 0 := by
    rw [triple_rot]; exact c1.ne'
  have E1 : tau3 v0 v1 v3 + tau3 v2 v1 v3 =
      tauq ‖v0‖ ‖v1‖ ‖v3‖ (dist v1 v3) (dist v0 v3) (dist v0 v1) ‖v2‖ (dist v2 v3)
        (dist v2 v1) := by
    unfold tauq
    rw [tau3_eq_taum t013, tau3_eq_taum t213]
  have E2 : tau3 v0 v3 v2 + tau3 v0 v1 v2 =
      Flyspeck.taum ‖v0‖ ‖v3‖ ‖v2‖ (dist v2 v3) (dist v0 v2) (dist v0 v3) +
        Flyspeck.taum ‖v0‖ ‖v1‖ ‖v2‖ (dist v2 v1) (dist v0 v2) (dist v0 v1) := by
    rw [tau3_eq_taum t032, tau3_eq_taum t012, dist_comm v3 v2, dist_comm v1 v2]
  have D2 := delta_y_pos t213
  have D3 := delta_y_pos t032
  have D4 := delta_y_pos t012
  rw [dist_comm v3 v2] at D3
  rw [dist_comm v1 v2] at D4
  have D5 := delta_y_nonneg4 v1 v3 v2 v0
  rw [dist_comm v3 v1, dist_comm v2 v0, dist_comm v3 v0, dist_comm v3 v2] at D5
  refine ⟨‖v0‖, ‖v1‖, ‖v3‖, dist v1 v3, dist v0 v3, dist v0 v1, ‖v2‖, dist v2 v3, dist v2 v1,
    dist v0 v2, ea.trans (dihV_eq_dih_y t013), e1.trans E1, ?_, ?_,
    ⟨⟨A0, B0⟩, ⟨A1, B1⟩, ⟨A3, B3⟩, ⟨A2, B2⟩⟩, ⟨⟨?_, ?_⟩, ⟨p01, q01⟩, ⟨p23, q23⟩, ⟨?_, ?_⟩⟩,
    ⟨g13, ?_, g02, ?_⟩, delta_y_pos t013, D2, D3, D4, D5⟩
  · rw [← E1, ← e1, e2, E2]
  · rw [← dihV_eq_dih_y t013, eA, dihV_eq_dih_y t032, dihV_eq_dih_y t012, dist_comm v3 v2,
      dist_comm v1 v2]
  · rw [dist_comm]; exact p30
  · rw [dist_comm]; exact q30
  · rw [dist_comm]; exact p12
  · rw [dist_comm]; exact q12
  · have := dist_triangle v1 0 v3
    rwa [dist_zero_right, dist_zero_left] at this
  · have := dist_triangle v0 0 v2
    rwa [dist_zero_right, dist_zero_left] at this

end Kepler.Sample
