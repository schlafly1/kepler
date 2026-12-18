/-
Sample port, stage 18 of `linear_programming_results`: `lp_tau` for the fan with a diagonal of
a face with four darts (`formal_lp/hypermap/ineqs/lp_main_estimate.vhl`, `lp_tau_split4_extra`
of section `ExtraPentSplit` and section `Split4` of section `LpTau`).

* `split_tri_tau`: `tauVEF` of the triangle that the diagonal cuts off;
* `split4_tau2`: `tauVEF` of the other triangle, for a face with four darts;
* `lp_dart_bounds`: the bounds on the lengths at a dart;
* `lp_tau_split4_extra`, `lp_tau_split4_apex_flat`, `lp_tau_split4_apex_sup_flat`,
  `lp_tau_split4`.
-/
import KeplerSample.LpAddTau

namespace Kepler.Sample
open Set Function Real

variable {V : Set Space} {E : Set (Set Space)} {v w : Space}

/-- `tauVEF` of the triangle that the diagonal cuts off, in the fan with the diagonal. -/
theorem split_tri_tau (h : lpFan V E) (hd : (v, w) ∈ dartsOfHyp E V)
    (hk : 3 < ((hypermapOfFan V E).face (v, w)).ncard) :
    tauVEF V (addDiag V E (v, w)) ((hypermapOfFan V (addDiag V E (v, w))).face (v, w)) =
      Flyspeck.taum (y1Fan (v, w)) (y2Fan (v, w)) (y3Fan V E (v, w)) (y4'Fan V E (v, w))
        (y5Fan V E (v, w)) (y6Fan (v, w)) := by
  have hl' := lpFan_add_diag h hd hk
  obtain ⟨u, -, hadd, -, h3, -⟩ := face_add_diag h hd hk
  have hd' : (v, w) ∈ dartsOfHyp (addDiag V E (v, w)) V := by
    rw [hadd, darts_insert h.1 h.2.1]
    exact Or.inl hd
  obtain ⟨e3, e4, e5⟩ := ys_split_eq h hd hk
  rw [dart3_tauVEF_eq_taum hl' hd' h3, ← y4'_eq_y4 hl' hd' h3, e3, e4, e5]

/-- `tauVEF` of the second triangle of a face with four darts, in the fan with the diagonal. -/
theorem split4_tau2 (h : lpFan V E) (hd : (v, w) ∈ dartsOfHyp E V)
    (h4 : ((hypermapOfFan V E).face (v, w)).ncard = 4) {u : Space}
    (hu : fInvFan V E (v, w) = (u, v)) :
    tauVEF V (addDiag V E (v, w)) ((hypermapOfFan V (addDiag V E (v, w))).face (u, w)) =
      Flyspeck.taum (y7Fan V E (v, w)) (y2Fan (v, w)) (y3Fan V E (v, w)) (y4'Fan V E (v, w))
        (y8Fan V E (v, w)) (y9Fan V E (v, w)) := by
  have hk : 3 < ((hypermapOfFan V E).face (v, w)).ncard := by omega
  have hl' := lpFan_add_diag h hd hk
  obtain ⟨u', e, hadd, -, -, -, hcard, -⟩ := face_add_diag h hd hk
  have eu : u' = u := (Prod.mk.inj (e.symm.trans hu)).1
  subst eu
  have h3 : ((hypermapOfFan V (addDiag V E (v, w))).face (u', w)).ncard = 3 := by omega
  have hd' : (u', w) ∈ dartsOfHyp (addDiag V E (v, w)) V := by
    rw [hadd, darts_insert h.1 h.2.1]
    exact Or.inr (Or.inr rfl)
  obtain ⟨a1, a2, a3, a5, a6, a9⟩ := ys_split_eq2 h hd hk hu
  have a4 : y4Fan V (addDiag V E (v, w)) (u', w) = y9Fan V E (v, w) := a9
  rw [dart3_tauVEF_eq_taum hl' hd' h3, a1, a2, a3, a4, a5, a6]
  exact (taum_sym (y3Fan V E (v, w)) (y7Fan V E (v, w)) (y2Fan (v, w)) (y9Fan V E (v, w))
    (y4'Fan V E (v, w)) (y8Fan V E (v, w))).trans
    (taum_rot2 (y7Fan V E (v, w)) (y2Fan (v, w)) (y3Fan V E (v, w)) (y4'Fan V E (v, w))
      (y8Fan V E (v, w)) (y9Fan V E (v, w)))

/-- The bounds on the lengths at a dart. -/
theorem lp_dart_bounds (h : lpFan V E) {d : Space × Space} (hd : d ∈ dartsOfHyp E V) :
    (2 ≤ y1Fan d ∧ y1Fan d ≤ 252 / 100) ∧ (2 ≤ y2Fan d ∧ y2Fan d ≤ 252 / 100) ∧
      (2 ≤ y3Fan V E d ∧ y3Fan V E d ≤ 252 / 100) ∧
      (2 ≤ y7Fan V E d ∧ y7Fan V E d ≤ 252 / 100) ∧
      2 ≤ y5Fan V E d ∧ 2 ≤ y6Fan d ∧ 2 ≤ y8Fan V E d ∧ 2 ≤ y9Fan V E d := by
  have hi := fInvFan_mem h.1 h.2.1 hd
  have hii := fInvFan_mem h.1 h.2.1 hi
  have hf := fFan_mem h.1 hd
  exact ⟨⟨y1_lo h hd, y1_hi h hd⟩, ⟨y2_lo h hd, y2_hi h hd⟩, ⟨y1_lo h hi, y1_hi h hi⟩,
    ⟨y1_lo h hii, y1_hi h hii⟩, ye_lo h hi, ye_lo h hd, ye_lo h hii, ye_lo h hf⟩

/-- `lp_tau_split4_extra`. -/
theorem lp_tau_split4_extra (iflat : Flyspeck.r_6988401556) (iA : Flyspeck.r_8082208587)
    (h : lpFan V E) (htau : lpTau V E) (hd : (v, w) ∈ dartsOfHyp E V)
    (h4 : ((hypermapOfFan V E).face (v, w)).ncard = 4)
    (b5 : y5Fan V E (v, w) ≤ 252 / 100)
    (b6 : 252 / 100 ≤ y6Fan (v, w) ∧ y6Fan (v, w) ≤ Flyspeck.sqrt8)
    (b8 : y8Fan V E (v, w) ≤ 252 / 100) (b9 : y9Fan V E (v, w) ≤ 252 / 100)
    (b4 : y4'Fan V E (v, w) ≤ Flyspeck.sqrt8) : lpTau V (addDiag V E (v, w)) := by
  have hk : 3 < ((hypermapOfFan V E).face (v, w)).ncard := by omega
  obtain ⟨t, u, c, hu, -, -⟩ := add_diag_names h hd
  obtain ⟨⟨l1, u1⟩, ⟨l2, u2⟩, ⟨l3, u3⟩, ⟨l7, u7⟩, l5, l6, l8, l9⟩ := lp_dart_bounds h hd
  have lc := dart4_y4'_lo h hd h4
  refine lpTau_add_diag h htau hd hk hu ?_ ?_
  · rw [split_tri_tau h hd hk]
    have e := taum_rot (y1Fan (v, w)) (y2Fan (v, w)) (y3Fan V E (v, w)) (y4'Fan V E (v, w))
      (y5Fan V E (v, w)) (y6Fan (v, w))
    have k1 := iA (y2Fan (v, w)) (y3Fan V E (v, w)) (y1Fan (v, w)) (y5Fan V E (v, w))
      (y6Fan (v, w)) (y4'Fan V E (v, w))
    simp only [Flyspeck.ineq, Flyspeck.apex_A] at k1
    have r1 := k1 ⟨l2, by linarith⟩ ⟨l3, by linarith⟩ ⟨l1, by linarith⟩ ⟨l5, by linarith⟩
      ⟨by linarith [b6.1], b6.2⟩ ⟨by linarith, b4⟩
    linarith
  · rw [split4_tau2 h hd h4 hu]
    have k2 := iflat (y7Fan V E (v, w)) (y2Fan (v, w)) (y3Fan V E (v, w)) (y4'Fan V E (v, w))
      (y8Fan V E (v, w)) (y9Fan V E (v, w))
    simp only [Flyspeck.ineq, Flyspeck.apex_flat] at k2
    have r2 := k2 ⟨l7, by linarith⟩ ⟨l2, by linarith⟩ ⟨l3, by linarith⟩ ⟨by linarith, b4⟩
      ⟨l8, by linarith⟩ ⟨l9, by linarith⟩
    linarith

/-- `lp_tau_split4_apex_flat`. -/
theorem lp_tau_split4_apex_flat (iflat : Flyspeck.r_6988401556) (h : lpFan V E)
    (htau : lpTau V E) (hd : (v, w) ∈ dartsOfHyp E V)
    (h4 : ((hypermapOfFan V E).face (v, w)).ncard = 4)
    (b5 : y5Fan V E (v, w) ≤ 252 / 100) (b6 : y6Fan (v, w) ≤ 252 / 100)
    (b8 : y8Fan V E (v, w) ≤ 252 / 100) (b9 : y9Fan V E (v, w) ≤ 252 / 100)
    (b4 : y4'Fan V E (v, w) ≤ Flyspeck.sqrt8) : lpTau V (addDiag V E (v, w)) := by
  have hk : 3 < ((hypermapOfFan V E).face (v, w)).ncard := by omega
  obtain ⟨t, u, c, hu, -, -⟩ := add_diag_names h hd
  obtain ⟨⟨l1, u1⟩, ⟨l2, u2⟩, ⟨l3, u3⟩, ⟨l7, u7⟩, l5, l6, l8, l9⟩ := lp_dart_bounds h hd
  have lc := dart4_y4'_lo h hd h4
  refine lpTau_add_diag h htau hd hk hu ?_ ?_
  · rw [split_tri_tau h hd hk]
    have k1 := iflat (y1Fan (v, w)) (y2Fan (v, w)) (y3Fan V E (v, w)) (y4'Fan V E (v, w))
      (y5Fan V E (v, w)) (y6Fan (v, w))
    simp only [Flyspeck.ineq, Flyspeck.apex_flat] at k1
    have r1 := k1 ⟨l1, by linarith⟩ ⟨l2, by linarith⟩ ⟨l3, by linarith⟩ ⟨by linarith, b4⟩
      ⟨l5, by linarith⟩ ⟨l6, by linarith⟩
    linarith
  · rw [split4_tau2 h hd h4 hu]
    have k2 := iflat (y7Fan V E (v, w)) (y2Fan (v, w)) (y3Fan V E (v, w)) (y4'Fan V E (v, w))
      (y8Fan V E (v, w)) (y9Fan V E (v, w))
    simp only [Flyspeck.ineq, Flyspeck.apex_flat] at k2
    have r2 := k2 ⟨l7, by linarith⟩ ⟨l2, by linarith⟩ ⟨l3, by linarith⟩ ⟨by linarith, b4⟩
      ⟨l8, by linarith⟩ ⟨l9, by linarith⟩
    linarith

/-- `taum` is not negative on `apex_sup_flat`. -/
theorem taum_sup_flat (isup : Flyspeck.r_1642527039) {y1 y2 y3 y4 y5 y6 : ℝ}
    (b1 : 2 ≤ y1 ∧ y1 ≤ 252 / 100) (b2 : 2 ≤ y2 ∧ y2 ≤ 252 / 100)
    (b3 : 2 ≤ y3 ∧ y3 ≤ 252 / 100) (b4 : Flyspeck.sqrt8 ≤ y4 ∧ y4 ≤ 3)
    (b5 : 2 ≤ y5 ∧ y5 ≤ 252 / 100) (b6 : 2 ≤ y6 ∧ y6 ≤ 252 / 100) :
    0 ≤ Flyspeck.taum y1 y2 y3 y4 y5 y6 := by
  have k := isup y1 y2 y3 y4 y5 y6
  simp only [Flyspeck.ineq, Flyspeck.apex_sup_flat] at k
  have r := k ⟨b1.1, by linarith [b1.2]⟩ ⟨b2.1, by linarith [b2.2]⟩ ⟨b3.1, by linarith [b3.2]⟩
    b4 ⟨b5.1, by linarith [b5.2]⟩ ⟨b6.1, by linarith [b6.2]⟩
  have s := sqrt8_lo
  linarith [b4.2, b5.1, b6.1]

/-- `lp_tau_split4_apex_sup_flat`. -/
theorem lp_tau_split4_apex_sup_flat (isup : Flyspeck.r_1642527039) (h : lpFan V E)
    (htau : lpTau V E) (hd : (v, w) ∈ dartsOfHyp E V)
    (h4 : ((hypermapOfFan V E).face (v, w)).ncard = 4)
    (b5 : y5Fan V E (v, w) ≤ 252 / 100) (b6 : y6Fan (v, w) ≤ 252 / 100)
    (b8 : y8Fan V E (v, w) ≤ 252 / 100) (b9 : y9Fan V E (v, w) ≤ 252 / 100)
    (b4 : Flyspeck.sqrt8 ≤ y4'Fan V E (v, w) ∧ y4'Fan V E (v, w) ≤ 3) :
    lpTau V (addDiag V E (v, w)) := by
  have hk : 3 < ((hypermapOfFan V E).face (v, w)).ncard := by omega
  obtain ⟨t, u, c, hu, -, -⟩ := add_diag_names h hd
  obtain ⟨b1', b2', b3', b7', l5, l6, l8, l9⟩ := lp_dart_bounds h hd
  refine lpTau_add_diag h htau hd hk hu ?_ ?_
  · rw [split_tri_tau h hd hk]
    exact taum_sup_flat isup b1' b2' b3' b4 ⟨l5, b5⟩ ⟨l6, b6⟩
  · rw [split4_tau2 h hd h4 hu]
    exact taum_sup_flat isup b7' b2' b3' b4 ⟨l8, b8⟩ ⟨l9, b9⟩

/-- `lp_tau_split4`. -/
theorem lp_tau_split4 (iflat : Flyspeck.r_6988401556) (isup : Flyspeck.r_1642527039)
    (h : lpFan V E) (htau : lpTau V E) (hd : (v, w) ∈ dartsOfHyp E V)
    (h4 : ((hypermapOfFan V E).face (v, w)).ncard = 4)
    (b5 : y5Fan V E (v, w) ≤ 252 / 100) (b6 : y6Fan (v, w) ≤ 252 / 100)
    (b8 : y8Fan V E (v, w) ≤ 252 / 100) (b9 : y9Fan V E (v, w) ≤ 252 / 100)
    (b4 : y4'Fan V E (v, w) ≤ 3) : lpTau V (addDiag V E (v, w)) := by
  rcases le_total (y4'Fan V E (v, w)) Flyspeck.sqrt8 with hc | hc
  · exact lp_tau_split4_apex_flat iflat h htau hd h4 b5 b6 b8 b9 hc
  · exact lp_tau_split4_apex_sup_flat isup h htau hd h4 b5 b6 b8 b9 ⟨hc, b4⟩

end Kepler.Sample
