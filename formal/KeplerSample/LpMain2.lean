/-
Sample port, stage 11 of `linear_programming_results`: the main estimate for the faces with
three, five and six darts (`formal_lp/hypermap/ineqs/lp_main_estimate.vhl`, sections `Face3`,
`Face5` and `Face6`).

* `fan_dart_nc`: the nodes of a dart are not collinear with the origin;
* `ineq_tau3_tauVEF`, `ineq_tau3`, `ineq_tau3_tauVEF_std`;
* `lp_face_iter`, `fInv_iter`: the darts of a face as iterates of the face map;
* `ineq_tau5_tauVEF`, `ineq_tau5`, `ineq_tau6_tauVEF`, `ineq_tau6`;
* `ineq_tau_std_std` and the forms for the standard fan.
-/
import KeplerSample.LpMain
import KeplerSample.TriTerminal

namespace Kepler.Sample
open Set Function Real

variable {V : Set Space} {E : Set (Set Space)}

/-- The nodes of a dart are not collinear with the origin. -/
theorem fan_dart_nc (h : lpFan V E) {v w : Space} (hd : (v, w) ∈ dartsOfHyp E V) :
    ¬ Collinear ℝ {0, v, w} := by
  have he := (dart_edge h.1 h.2.1 hd).1
  have := h.1.2.2.2.2.1 _ he
  rwa [singleton_union] at this

/-- The darts of a face as iterates of the face map. -/
theorem lp_face_iter (h : lpFan V E) {d : Space × Space} (hd : d ∈ dartsOfHyp E V) {K : ℕ}
    (hK : ((hypermapOfFan V E).face d).ncard = K + 1) :
    (fFan V E)^[K + 1] d = d ∧
      ∀ p ∈ (hypermapOfFan V E).face d, ∃ i, i ≤ K ∧ p = (fFan V E)^[i] d := by
  have hF : fFan V E = ffOfHyp 0 V E := (fan_elms h.1).2.2.2
  have hface : (hypermapOfFan V E).face d = orbitMap (ffOfHyp 0 V E) d := by
    rw [← hF]
    rfl
  rw [hface] at hK ⊢
  rw [hF]
  have hD : FaceData V E d (orbitMap (ffOfHyp 0 V E) d) (nodesOf (orbitMap (ffOfHyp 0 V E) d))
      (edgesOf (orbitMap (ffOfHyp 0 V E) d)) := ⟨h.1, h.2.1, hd, rfl, rfl, rfl⟩
  obtain ⟨K', hcard, -, hper, -⟩ := hD.period
  obtain rfl : K' = K := by omega
  have hp : IsPeriodicPt (ffOfHyp 0 V E) (K' + 1) d := hper d hD.mem0
  refine ⟨hp, fun p hpm => ?_⟩
  obtain ⟨n, rfl⟩ := mem_orbitMap.1 hpm
  exact ⟨n % (K' + 1), Nat.lt_succ_iff.1 (Nat.mod_lt _ (Nat.succ_pos _)),
    (hp.iterate_mod_apply n).symm⟩

theorem fInv_iter (d : Space × Space) (n : ℕ) :
    fInvFan V E ((fFan V E)^[n + 1] d) = (fFan V E)^[n] d := by
  rw [iterate_succ_apply']
  exact fInv_fFan _

section dart
variable {d : Space × Space}

/-- `ineq_tau3_tauVEF`. -/
theorem ineq_tau3_tauVEF (hstd3 : JEJTVGB_std3_concl) (h : lpFan V E)
    (hd : d ∈ dartsOfHyp E V) (h3 : ((hypermapOfFan V E).face d).ncard = 3)
    (b5 : y5Fan V E d ≤ 252 / 100) (b6 : y6Fan d ≤ 252 / 100) (b4 : y4Fan V E d ≤ 252 / 100) :
    0 ≤ tauVEF V E ((hypermapOfFan V E).face d) := by
  obtain ⟨v, w⟩ := d
  obtain ⟨c, m1, m2, f1, -, -, i1, -, -⟩ := tri_struct h hd h3
  obtain ⟨a3, a4, a5, -⟩ := ys_of i1 f1
  have E1 : y1Fan (v, w) = ‖v‖ := rfl
  have E2 : y2Fan (v, w) = ‖w‖ := rfl
  have E6 : y6Fan (v, w) = dist v w := rfl
  have nc1 := fan_dart_nc h hd
  have nc2 : ¬ Collinear ℝ {0, v, c} := by
    rw [pair_comm v c]
    exact fan_dart_nc h m2
  have nc3 := fan_dart_nc h m1
  have hh : 2 * h0 = 252 / 100 := by
    unfold h0
    norm_num
  rw [a5] at b5
  rw [a4] at b4
  rw [E6] at b6
  rw [dart3_tauVEF_eq_taum h hd h3, a3, a4, a5, E1, E2, E6, dist_comm c v,
    ← tau3_eq_taum_nc nc1 nc2 nc3]
  have nv := norm_bounds h.2.2.2.1 (dart_V h hd).1
  have nw := norm_bounds h.2.2.2.1 (dart_V h hd).2
  have nc := norm_bounds h.2.2.2.1 (dart_V h m1).2
  have l1 := ye_lo h hd
  have l2 := ye_lo h m1
  have l3 := ye_lo h m2
  simp only [yeFan] at l1 l2 l3
  rw [dist_comm c v] at l3 b5
  refine hstd3 v w c ?_
  rw [hh]
  exact ⟨nv.1, nw.1, nc.1, nv.2, nw.2, nc.2, l1, l3, l2, b6, b5, b4⟩

/-- `ineq_tau3`. -/
theorem ineq_tau3 (f : Set (Space × Space)) : 0 ≤ tauFan V E f := abs_nonneg _

/-- `ineq_tau3_tauVEF_std`. -/
theorem ineq_tau3_tauVEF_std (hstd3 : JEJTVGB_std3_concl) (h : lpFan V (ESTD V))
    (hd : d ∈ dartsOfHyp (ESTD V) V) (h3 : ((hypermapOfFan V (ESTD V)).face d).ncard = 3) :
    0 ≤ tauVEF V (ESTD V) ((hypermapOfFan V (ESTD V)).face d) :=
  ineq_tau3_tauVEF hstd3 h hd h3 (ye_hi_std h (fInvFan_mem h.1 h.2.1 hd)) (ye_hi_std h hd)
    (ye_hi_std h (fFan_mem h.1 hd))

/-- `ineq_tau5_tauVEF`. -/
theorem ineq_tau5_tauVEF (hstd : JEJTVGB_std_concl) (h : lpFan V E) (hd : d ∈ dartsOfHyp E V)
    (h5 : ((hypermapOfFan V E).face d).ncard = 5) (b5 : y5Fan V E d ≤ 252 / 100)
    (b6 : y6Fan d ≤ 252 / 100) (b8 : y8Fan V E d ≤ 252 / 100) (b9 : y9Fan V E d ≤ 252 / 100)
    (b2 : yeFan ((fFan V E)^[2] d) ≤ 252 / 100) :
    4819 / 10000 ≤ tauVEF V E ((hypermapOfFan V E).face d) := by
  obtain ⟨hper, hall⟩ := lp_face_iter h hd (K := 4) h5
  have e4 : fInvFan V E d = (fFan V E)^[4] d := by
    have := fInv_iter (V := V) (E := E) d 4
    rwa [hper] at this
  have e3 : fInvFan V E (fInvFan V E d) = (fFan V E)^[3] d := by
    rw [e4]
    exact fInv_iter d 3
  have key := ineq_tau_std hstd h hd (by omega) (by omega) (by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := hall p hp
    interval_cases i
    · exact b6
    · exact b9
    · exact b2
    · unfold y8Fan y5Fan at b8
      rw [e3] at b8
      exact b8
    · unfold y5Fan at b5
      rw [e4] at b5
      exact b5)
  rw [h5] at key
  norm_num [dTame] at key ⊢
  exact key

/-- `ineq_tau5`. -/
theorem ineq_tau5 (hstd : JEJTVGB_std_concl) (h : lpFan V E) (hd : d ∈ dartsOfHyp E V)
    (h5 : ((hypermapOfFan V E).face d).ncard = 5) (b5 : y5Fan V E d ≤ 252 / 100)
    (b6 : y6Fan d ≤ 252 / 100) (b8 : y8Fan V E d ≤ 252 / 100) (b9 : y9Fan V E d ≤ 252 / 100)
    (b2 : yeFan ((fFan V E)^[2] d) ≤ 252 / 100) :
    4819 / 10000 ≤ tauFan V E ((hypermapOfFan V E).face d) :=
  (ineq_tau5_tauVEF hstd h hd h5 b5 b6 b8 b9 b2).trans (le_abs_self _)

/-- `ineq_tau6_tauVEF`. -/
theorem ineq_tau6_tauVEF (hstd : JEJTVGB_std_concl) (h : lpFan V E) (hd : d ∈ dartsOfHyp E V)
    (h6 : ((hypermapOfFan V E).face d).ncard = 6) (b5 : y5Fan V E d ≤ 252 / 100)
    (b6 : y6Fan d ≤ 252 / 100) (b8 : y8Fan V E d ≤ 252 / 100) (b9 : y9Fan V E d ≤ 252 / 100)
    (b2 : yeFan ((fFan V E)^[2] d) ≤ 252 / 100) (b3 : yeFan ((fFan V E)^[3] d) ≤ 252 / 100) :
    712 / 1000 ≤ tauVEF V E ((hypermapOfFan V E).face d) := by
  obtain ⟨hper, hall⟩ := lp_face_iter h hd (K := 5) h6
  have e5 : fInvFan V E d = (fFan V E)^[5] d := by
    have := fInv_iter (V := V) (E := E) d 5
    rwa [hper] at this
  have e4 : fInvFan V E (fInvFan V E d) = (fFan V E)^[4] d := by
    rw [e5]
    exact fInv_iter d 4
  have key := ineq_tau_std hstd h hd (by omega) (by omega) (by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := hall p hp
    interval_cases i
    · exact b6
    · exact b9
    · exact b2
    · exact b3
    · unfold y8Fan y5Fan at b8
      rw [e4] at b8
      exact b8
    · unfold y5Fan at b5
      rw [e5] at b5
      exact b5)
  rw [h6] at key
  norm_num [dTame] at key ⊢
  exact key

/-- `ineq_tau6`. -/
theorem ineq_tau6 (hstd : JEJTVGB_std_concl) (h : lpFan V E) (hd : d ∈ dartsOfHyp E V)
    (h6 : ((hypermapOfFan V E).face d).ncard = 6) (b5 : y5Fan V E d ≤ 252 / 100)
    (b6 : y6Fan d ≤ 252 / 100) (b8 : y8Fan V E d ≤ 252 / 100) (b9 : y9Fan V E d ≤ 252 / 100)
    (b2 : yeFan ((fFan V E)^[2] d) ≤ 252 / 100) (b3 : yeFan ((fFan V E)^[3] d) ≤ 252 / 100) :
    712 / 1000 ≤ tauFan V E ((hypermapOfFan V E).face d) :=
  (ineq_tau6_tauVEF hstd h hd h6 b5 b6 b8 b9 b2 b3).trans (le_abs_self _)

/-- The main estimate for a face of the standard fan with four to six darts. -/
theorem ineq_tau_std_std (hstd : JEJTVGB_std_concl) (h : lpFan V (ESTD V))
    (hd : d ∈ dartsOfHyp (ESTD V) V) (h4 : 4 ≤ ((hypermapOfFan V (ESTD V)).face d).ncard)
    (h6 : ((hypermapOfFan V (ESTD V)).face d).ncard ≤ 6) :
    dTame ((hypermapOfFan V (ESTD V)).face d).ncard ≤
      tauVEF V (ESTD V) ((hypermapOfFan V (ESTD V)).face d) := by
  have hf : (hypermapOfFan V (ESTD V)).face d ∈ (hypermapOfFan V (ESTD V)).faceSet :=
    ⟨d, by rw [(fan_elms h.1).1]; exact hd, rfl⟩
  exact ineq_tau_std hstd h hd h4 h6 fun p hp => ye_hi_std h (lp_face_darts h.1 hf p hp)

/-- `ineq_tau5_tauVEF_std`. -/
theorem ineq_tau5_tauVEF_std (hstd : JEJTVGB_std_concl) (h : lpFan V (ESTD V))
    (hd : d ∈ dartsOfHyp (ESTD V) V) (h5 : ((hypermapOfFan V (ESTD V)).face d).ncard = 5) :
    4819 / 10000 ≤ tauVEF V (ESTD V) ((hypermapOfFan V (ESTD V)).face d) := by
  have key := ineq_tau_std_std hstd h hd (by omega) (by omega)
  rw [h5] at key
  norm_num [dTame] at key ⊢
  exact key

/-- `ineq_tau5_std`. -/
theorem ineq_tau5_std (hstd : JEJTVGB_std_concl) (h : lpFan V (ESTD V))
    (hd : d ∈ dartsOfHyp (ESTD V) V) (h5 : ((hypermapOfFan V (ESTD V)).face d).ncard = 5) :
    4819 / 10000 ≤ tauFan V (ESTD V) ((hypermapOfFan V (ESTD V)).face d) :=
  (ineq_tau5_tauVEF_std hstd h hd h5).trans (le_abs_self _)

/-- `ineq_tau6_tauVEF_std`. -/
theorem ineq_tau6_tauVEF_std (hstd : JEJTVGB_std_concl) (h : lpFan V (ESTD V))
    (hd : d ∈ dartsOfHyp (ESTD V) V) (h6 : ((hypermapOfFan V (ESTD V)).face d).ncard = 6) :
    712 / 1000 ≤ tauVEF V (ESTD V) ((hypermapOfFan V (ESTD V)).face d) := by
  have key := ineq_tau_std_std hstd h hd (by omega) (by omega)
  rw [h6] at key
  norm_num [dTame] at key ⊢
  exact key

/-- `ineq_tau6_std`. -/
theorem ineq_tau6_std (hstd : JEJTVGB_std_concl) (h : lpFan V (ESTD V))
    (hd : d ∈ dartsOfHyp (ESTD V) V) (h6 : ((hypermapOfFan V (ESTD V)).face d).ncard = 6) :
    712 / 1000 ≤ tauFan V (ESTD V) ((hypermapOfFan V (ESTD V)).face d) :=
  (ineq_tau6_tauVEF_std hstd h hd h6).trans (le_abs_self _)

end dart

end Kepler.Sample
