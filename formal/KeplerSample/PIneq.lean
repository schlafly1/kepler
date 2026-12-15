/-
Sample port, towards Flyspeck's `KCBLRQC` (`tame/ssreflect/KCBLRQC-compiled.hl`): the linear
inequalities between `tauVEF` and the angle for the triangles at a node.

* `tau3_eq_taum`: `tau3` of three points is Flyspeck's `taum` of the six lengths;
* `tri_dart_taum`: for a dart of a face with three darts, the angle is `dih_y` and `tauVEF` of
  the face is `taum` of the same six lengths, which are between `2` and `2.52`
  (`dart3_tauVEF_eq_taum`);
* `aux_ineq`: a bound `0 ≤ tauVEF + a azim + b` for the darts passes to the averages;
* `p1_ineq`, `p2_ineq`, `p3_ineq`: at a node with a triangle, `0.77 ≤ t3 + 0.626 a3`,
  `-0.32 ≤ t3 - 0.259 a3` and `-0.724 ≤ t3 - 0.507 a3`.

The nonlinear inequalities `3296257235`, `8519146937` and `4667071578` are hypotheses.
-/
import KeplerSample.Cdtetat

namespace Kepler.Sample
open Set Function Real

variable {V : Set Space}

/-- `tau3` as Flyspeck's `taum` of the six lengths. -/
theorem tau3_eq_taum {a b c : Space} (hT : triple a b c ≠ 0) :
    tau3 a b c = Flyspeck.taum ‖a‖ ‖b‖ ‖c‖ (dist b c) (dist a c) (dist a b) := by
  have hT2 : triple b c a ≠ 0 := by rw [← triple_rot]; exact hT
  have hT3 : triple c a b ≠ 0 := by rw [← triple_rot]; exact hT2
  have hs : π + sol0 = π * (1 + Flyspeck.const1) := by
    rw [Flyspeck.Derive.const1_eq]
    unfold FS.const1 FS.sol0 sol0
    field_simp
  unfold tau3 Flyspeck.taum Flyspeck.sol_y Flyspeck.lnazim Flyspeck.rho
  rw [dihV_eq_dih_y hT, dihV_eq_dih_y hT2, dihV_eq_dih_y hT3, dist_comm c a, dist_comm b a,
    dist_comm c b]
  linear_combination (-1 : ℝ) * hs

/-- `dart3_tauVEF_eq_taum`, with the angle of the dart and the bounds of the lengths. -/
theorem tri_dart_taum (h : contravening V) {y : Space × Space}
    (hy : y ∈ (hypermapOfFan V (ESTD V)).dart)
    (h3 : ((hypermapOfFan V (ESTD V)).face y).ncard = 3) :
    ∃ y1 y2 y3 y4 y5 y6 : ℝ, azimDart V (ESTD V) y = Flyspeck.dih_y y1 y2 y3 y4 y5 y6 ∧
      tauVEF V (ESTD V) ((hypermapOfFan V (ESTD V)).face y) = Flyspeck.taum y1 y2 y3 y4 y5 y6 ∧
      (2 ≤ y1 ∧ y1 ≤ 63 / 25) ∧ (2 ≤ y2 ∧ y2 ≤ 63 / 25) ∧ (2 ≤ y3 ∧ y3 ≤ 63 / 25) ∧
      (2 ≤ y4 ∧ y4 ≤ 63 / 25) ∧ (2 ≤ y5 ∧ y5 ≤ 63 / 25) ∧ (2 ≤ y6 ∧ y6 ≤ 63 / 25) := by
  have hfan := CONTRAVENING_FAN h
  have hfs := CONTRAVENING_IMP_FULLY_SURROUNDED h
  obtain ⟨hd, -, -, hf⟩ := fan_elms hfan
  unfold Hypermap.face at h3 ⊢
  rw [hd] at hy
  rw [hf] at h3 ⊢
  obtain ⟨v0, v1, v2, d01, d12, d20, e, rfl, ea, hT⟩ := tauVEF_tri hfan hfs hy
    (fun v hv => (annulus_norm (h.2.1 hv)).2) h3
  obtain ⟨-, m0, m1, -⟩ := dart_edge hfan hfs d01
  obtain ⟨-, -, m2, -⟩ := dart_edge hfan hfs d12
  obtain ⟨a0, b0⟩ := annulus_norm (h.2.1 m0)
  obtain ⟨a1, b1⟩ := annulus_norm (h.2.1 m1)
  obtain ⟨a2, b2⟩ := annulus_norm (h.2.1 m2)
  obtain ⟨p01, q01⟩ := dart_dist h d01
  obtain ⟨p12, q12⟩ := dart_dist h d12
  obtain ⟨p20, q20⟩ := dart_dist h d20
  rw [dist_comm] at p20 q20
  have hh : (2 : ℝ) * h0 = 252 / 100 := by unfold h0; norm_num
  rw [hh] at q01 q12 q20
  exact ⟨‖v0‖, ‖v1‖, ‖v2‖, dist v1 v2, dist v0 v2, dist v0 v1,
    ea.trans (dihV_eq_dih_y hT.ne'), e.trans (tau3_eq_taum hT.ne'), ⟨a0, by linarith⟩,
    ⟨a1, by linarith⟩, ⟨a2, by linarith⟩, ⟨p12, by linarith⟩, ⟨p20, by linarith⟩,
    ⟨p01, by linarith⟩⟩

/-- `aux_ineq`: a bound for the darts passes to the averages. -/
theorem aux_ineq (P : ℕ → Prop) {d : Space × Space}
    (hd : d ∈ (hypermapOfFan V (ESTD V)).dart) {a b : ℝ}
    (hne : ((hypermapOfFan V (ESTD V)).nodeDarts P d).ncard ≠ 0)
    (hb : ∀ y ∈ (hypermapOfFan V (ESTD V)).nodeDarts P d,
      0 ≤ tauVEF V (ESTD V) ((hypermapOfFan V (ESTD V)).face y) + a * azimDart V (ESTD V) y + b) :
    0 ≤ aTau P V d + a * aAzim P V d + b := by
  have hfin := Hypermap.nodeDarts_finite (hypermapOfFan V (ESTD V)) hd P
  have hpos : (0 : ℝ) < ((hypermapOfFan V (ESTD V)).nodeDarts P d).ncard := by
    exact_mod_cast Nat.pos_of_ne_zero hne
  unfold aTau aAzim
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin]
  have hs := Finset.sum_nonneg (s := hfin.toFinset)
    (f := fun y => tauVEF V (ESTD V) ((hypermapOfFan V (ESTD V)).face y) +
      a * azimDart V (ESTD V) y + b)
    (fun y hy => hb y ((Finite.mem_toFinset hfin).1 hy))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul, ← ncard_eq_toFinset_card _ hfin] at hs
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = ((hypermapOfFan V (ESTD V)).nodeDarts P d).ncard := ⟨_, rfl⟩
  rw [← hn] at hs hpos ⊢
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ y ∈ hfin.toFinset,
      tauVEF V (ESTD V) ((hypermapOfFan V (ESTD V)).face y) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ∑ y ∈ hfin.toFinset, azimDart V (ESTD V) y := ⟨_, rfl⟩
  rw [← hS, ← hT] at hs ⊢
  have e : S / n + a * (T / n) + b = (S + a * T + n * b) / n := by
    field_simp
  rw [e]
  exact div_nonneg hs hpos.le

/-- `p1_ineq`. -/
theorem p1_ineq (h : contravening V) (hineq : Flyspeck.r_3296257235) {d : Space × Space}
    (hd : d ∈ (hypermapOfFan V (ESTD V)).dart)
    (hp : ((hypermapOfFan V (ESTD V)).setOfTrianglesMeetingNode d).ncard ≠ 0) :
    77 / 100 ≤ aTau (fun n => n = 3) V d + 313 / 500 * aAzim (fun n => n = 3) V d := by
  rw [(type_card h hd).1] at hp
  have := aux_ineq (fun n => n = 3) hd (a := 313 / 500) (b := -(77 / 100)) hp fun y hy => by
    obtain ⟨y1, y2, y3, y4, y5, y6, ea, et, b1, b2, b3, b4, b5, b6⟩ :=
      tri_dart_taum h (Hypermap.node_subset _ hd hy.1) hy.2
    have key := hineq y1 y2 y3 y4 y5 y6
    simp only [Flyspeck.dart_std3, Flyspeck.ineq] at key
    have := key b1 b2 b3 b4 b5 b6
    rw [ea, et]
    linarith
  linarith

/-- `p2_ineq`. -/
theorem p2_ineq (h : contravening V) (hineq : Flyspeck.r_8519146937) {d : Space × Space}
    (hd : d ∈ (hypermapOfFan V (ESTD V)).dart)
    (hp : ((hypermapOfFan V (ESTD V)).setOfTrianglesMeetingNode d).ncard ≠ 0) :
    -(8 / 25) ≤ aTau (fun n => n = 3) V d - 259 / 1000 * aAzim (fun n => n = 3) V d := by
  rw [(type_card h hd).1] at hp
  have := aux_ineq (fun n => n = 3) hd (a := -(259 / 1000)) (b := 8 / 25) hp fun y hy => by
    obtain ⟨y1, y2, y3, y4, y5, y6, ea, et, b1, b2, b3, b4, b5, b6⟩ :=
      tri_dart_taum h (Hypermap.node_subset _ hd hy.1) hy.2
    have key := hineq y1 y2 y3 y4 y5 y6
    simp only [Flyspeck.dart_std3, Flyspeck.ineq] at key
    have := key b1 b2 b3 b4 b5 b6
    rw [ea, et]
    linarith
  linarith

/-- `p3_ineq`. -/
theorem p3_ineq (h : contravening V) (hineq : Flyspeck.r_4667071578) {d : Space × Space}
    (hd : d ∈ (hypermapOfFan V (ESTD V)).dart)
    (hp : ((hypermapOfFan V (ESTD V)).setOfTrianglesMeetingNode d).ncard ≠ 0) :
    -(181 / 250) ≤ aTau (fun n => n = 3) V d - 507 / 1000 * aAzim (fun n => n = 3) V d := by
  rw [(type_card h hd).1] at hp
  have := aux_ineq (fun n => n = 3) hd (a := -(507 / 1000)) (b := 181 / 250) hp fun y hy => by
    obtain ⟨y1, y2, y3, y4, y5, y6, ea, et, b1, b2, b3, b4, b5, b6⟩ :=
      tri_dart_taum h (Hypermap.node_subset _ hd hy.1) hy.2
    have key := hineq y1 y2 y3 y4 y5 y6
    simp only [Flyspeck.dart_std3, Flyspeck.ineq] at key
    have := key b1 b2 b3 b4 b5 b6
    rw [ea, et]
    linarith
  linarith

end Kepler.Sample
