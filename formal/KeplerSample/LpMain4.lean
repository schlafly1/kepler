/-
Sample port, stage 13 of `linear_programming_results`: the main estimate for the faces with five
darts and long diagonals (`formal_lp/hypermap/ineqs/lp_main_estimate.vhl`, section
`Face5_diags`, and `ineq_tau4_extra` of section `ExtraPentSplit`).

* `fFan_fst`, `pent_struct`: the five darts of a face with five darts;
* `pent_diag'`: the diagonals of the local fan of the face;
* `ineq_tau5_diags_tauVEF`, `ineq_tau5_diags`, `ineq_tau5_diags_std`;
* `ineq_tau4_extra`: a face with four darts, one long edge and a short diagonal.

The section `PerimeterBound` of that file is not ported: `perimeterbound` is not a hypothesis of
`CRTTXAT` in this project.
-/
import KeplerSample.LpMain3

namespace Kepler.Sample
open Set Function Real

variable {V : Set Space} {E : Set (Set Space)}

section dart
variable {d : Space × Space}

/-- The face map at a dart starts at the end of the dart. -/
theorem fFan_fst (h : lpFan V E) (hd : d ∈ dartsOfHyp E V) : (fFan V E d).1 = d.2 := by
  have hF : fFan V E = ffOfHyp 0 V E := (fan_elms h.1).2.2.2
  rw [hF]
  exact ff_fst hd

/-- The five darts of a face with five darts. -/
theorem pent_struct (h : lpFan V E) (hd : d ∈ dartsOfHyp E V)
    (h5 : ((hypermapOfFan V E).face d).ncard = 5) :
    ∃ n0 n1 n2 n3 n4 : Space, d = (n0, n1) ∧ fFan V E d = (n1, n2) ∧
      (fFan V E)^[2] d = (n2, n3) ∧ (fFan V E)^[3] d = (n3, n4) ∧
      (fFan V E)^[4] d = (n4, n0) := by
  obtain ⟨hper, -⟩ := lp_face_iter h hd (K := 4) h5
  have m1 := fFan_mem h.1 hd
  have m2 := fFan_mem h.1 m1
  have m3 := fFan_mem h.1 m2
  have m4 := fFan_mem h.1 m3
  have s1 := fFan_fst h hd
  have s2 := fFan_fst h m1
  have s3 := fFan_fst h m2
  have s4 := fFan_fst h m3
  have s5 := fFan_fst h m4
  have hper' : fFan V E (fFan V E (fFan V E (fFan V E (fFan V E d)))) = d := hper
  rw [hper'] at s5
  exact ⟨d.1, d.2, (fFan V E d).2, (fFan V E (fFan V E d)).2,
    (fFan V E (fFan V E (fFan V E d))).2, rfl, Prod.ext s1 rfl, Prod.ext s2 rfl,
    Prod.ext s3 rfl, Prod.ext s4 s5.symm⟩

/-- The diagonals of a face with five darts (`pent_diags_imp`). -/
theorem pent_diag' (h : lpFan V E) (hd : d ∈ dartsOfHyp E V)
    (h5 : ((hypermapOfFan V E).face d).ncard = 5) {C : ℝ} (c0 : C ≤ y4'Fan V E d)
    (c1 : C ≤ y4'Fan V E (fFan V E d)) (c2 : C ≤ y4'Fan V E ((fFan V E)^[2] d))
    (c3 : C ≤ y4'Fan V E ((fFan V E)^[3] d)) (c4 : C ≤ y4'Fan V E (fInvFan V E d)) :
    ∀ a b, a ≠ b ∧ a ∈ nodesOf ((hypermapOfFan V E).face d) ∧
      b ∈ nodesOf ((hypermapOfFan V E).face d) ∧
      ({a, b} : Set Space) ∉ edgesOf ((hypermapOfFan V E).face d) → C ≤ dist a b := by
  obtain ⟨hper, hall⟩ := lp_face_iter h hd (K := 4) h5
  have e4 : fInvFan V E d = (fFan V E)^[4] d := by
    have := fInv_iter (V := V) (E := E) d 4
    rwa [hper] at this
  obtain ⟨n0, n1, n2, n3, n4, rfl, f1, f2, f3, f4⟩ := pent_struct h hd h5
  have i1 : fInvFan V E (fFan V E (n0, n1)) = (n0, n1) := fInv_fFan _
  have i2 : fInvFan V E ((fFan V E)^[2] (n0, n1)) = fFan V E (n0, n1) := fInv_iter _ 1
  have i3 : fInvFan V E ((fFan V E)^[3] (n0, n1)) = (fFan V E)^[2] (n0, n1) := fInv_iter _ 2
  have i4 : fInvFan V E ((fFan V E)^[4] (n0, n1)) = (fFan V E)^[3] (n0, n1) := fInv_iter _ 3
  unfold y4'Fan at c0 c1 c2 c3 c4
  rw [e4, f4] at c0
  rw [i1, f1] at c1
  rw [i2, f2, f1] at c2
  rw [i3, f3, f2] at c3
  rw [e4, i4, f4, f3] at c4
  have c0' := c0
  have c1' := c1
  have c2' := c2
  have c3' := c3
  have c4' := c4
  rw [dist_comm] at c0' c1' c2' c3' c4'
  have hall' : ∀ p ∈ (hypermapOfFan V E).face (n0, n1),
      p = (n0, n1) ∨ p = (n1, n2) ∨ p = (n2, n3) ∨ p = (n3, n4) ∨ p = (n4, n0) := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := hall p hp
    interval_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl f1)
    · exact Or.inr (Or.inr (Or.inl f2))
    · exact Or.inr (Or.inr (Or.inr (Or.inl f3)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr f4)))
  have E0 : ({n0, n1} : Set Space) ∈ edgesOf ((hypermapOfFan V E).face (n0, n1)) :=
    ⟨(n0, n1), mem_orbitMap.2 ⟨0, rfl⟩, rfl⟩
  have E1 : ({n1, n2} : Set Space) ∈ edgesOf ((hypermapOfFan V E).face (n0, n1)) :=
    ⟨(n1, n2), mem_orbitMap.2 ⟨1, f1⟩, rfl⟩
  have E2 : ({n2, n3} : Set Space) ∈ edgesOf ((hypermapOfFan V E).face (n0, n1)) :=
    ⟨(n2, n3), mem_orbitMap.2 ⟨2, f2⟩, rfl⟩
  have E3 : ({n3, n4} : Set Space) ∈ edgesOf ((hypermapOfFan V E).face (n0, n1)) :=
    ⟨(n3, n4), mem_orbitMap.2 ⟨3, f3⟩, rfl⟩
  have E4 : ({n4, n0} : Set Space) ∈ edgesOf ((hypermapOfFan V E).face (n0, n1)) :=
    ⟨(n4, n0), mem_orbitMap.2 ⟨4, f4⟩, rfl⟩
  have E0' := E0
  have E1' := E1
  have E2' := E2
  have E3' := E3
  have E4' := E4
  rw [pair_comm n0 n1] at E0'
  rw [pair_comm n1 n2] at E1'
  rw [pair_comm n2 n3] at E2'
  rw [pair_comm n3 n4] at E3'
  rw [pair_comm n4 n0] at E4'
  rintro a b ⟨hne, ⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩, hnE⟩
  rcases hall' p hp with rfl | rfl | rfl | rfl | rfl <;>
    rcases hall' q hq with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hne
    | exact absurd E0 hnE
    | exact absurd E1 hnE
    | exact absurd E2 hnE
    | exact absurd E3 hnE
    | exact absurd E4 hnE
    | exact absurd E0' hnE
    | exact absurd E1' hnE
    | exact absurd E2' hnE
    | exact absurd E3' hnE
    | exact absurd E4' hnE
    | exact c0
    | exact c1
    | exact c2
    | exact c3
    | exact c4
    | exact c0'
    | exact c1'
    | exact c2'
    | exact c3'
    | exact c4'

/-- `ineq_tau5_diags_tauVEF`. -/
theorem ineq_tau5_diags_tauVEF (hdiag : JEJTVGB_pent_diag_concl) (h : lpFan V E)
    (hd : d ∈ dartsOfHyp E V) (h5 : ((hypermapOfFan V E).face d).ncard = 5)
    (b5 : y5Fan V E d ≤ 252 / 100) (b6 : y6Fan d ≤ 252 / 100)
    (b8 : y8Fan V E d ≤ 252 / 100) (b9 : y9Fan V E d ≤ 252 / 100)
    (b2 : yeFan ((fFan V E)^[2] d) ≤ 252 / 100)
    (c0 : Flyspeck.sqrt8 ≤ y4'Fan V E d) (c1 : Flyspeck.sqrt8 ≤ y4'Fan V E (fFan V E d))
    (c2 : Flyspeck.sqrt8 ≤ y4'Fan V E ((fFan V E)^[2] d))
    (c3 : Flyspeck.sqrt8 ≤ y4'Fan V E ((fFan V E)^[3] d))
    (c4 : Flyspeck.sqrt8 ≤ y4'Fan V E (fInvFan V E d)) :
    616 / 1000 ≤ tauVEF V E ((hypermapOfFan V E).face d) := by
  obtain ⟨hper, hall⟩ := lp_face_iter h hd (K := 4) h5
  have e4 : fInvFan V E d = (fFan V E)^[4] d := by
    have := fInv_iter (V := V) (E := E) d 4
    rwa [hper] at this
  have e3 : fInvFan V E (fInvFan V E d) = (fFan V E)^[3] d := by
    rw [e4]
    exact fInv_iter d 3
  obtain ⟨hconv, hpack, hsub, hcard, htau⟩ := lp_face_local h hd (by omega)
  have key := hdiag _ _ _ ⟨hconv, hpack, hsub, hcard.trans h5,
    pent_diag' h hd h5 c0 c1 c2 c3 c4, local_std' h hd (by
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
        exact b5)⟩
  rw [htau]
  norm_num at key ⊢
  exact key

/-- `ineq_tau5_diags`. -/
theorem ineq_tau5_diags (hdiag : JEJTVGB_pent_diag_concl) (h : lpFan V E)
    (hd : d ∈ dartsOfHyp E V) (h5 : ((hypermapOfFan V E).face d).ncard = 5)
    (b5 : y5Fan V E d ≤ 252 / 100) (b6 : y6Fan d ≤ 252 / 100)
    (b8 : y8Fan V E d ≤ 252 / 100) (b9 : y9Fan V E d ≤ 252 / 100)
    (b2 : yeFan ((fFan V E)^[2] d) ≤ 252 / 100)
    (c0 : Flyspeck.sqrt8 ≤ y4'Fan V E d) (c1 : Flyspeck.sqrt8 ≤ y4'Fan V E (fFan V E d))
    (c2 : Flyspeck.sqrt8 ≤ y4'Fan V E ((fFan V E)^[2] d))
    (c3 : Flyspeck.sqrt8 ≤ y4'Fan V E ((fFan V E)^[3] d))
    (c4 : Flyspeck.sqrt8 ≤ y4'Fan V E (fInvFan V E d)) :
    616 / 1000 ≤ tauFan V E ((hypermapOfFan V E).face d) :=
  (ineq_tau5_diags_tauVEF hdiag h hd h5 b5 b6 b8 b9 b2 c0 c1 c2 c3 c4).trans (le_abs_self _)

/-- `ineq_tau5_diags_std`. -/
theorem ineq_tau5_diags_std (hdiag : JEJTVGB_pent_diag_concl) (h : lpFan V (ESTD V))
    (hd : d ∈ dartsOfHyp (ESTD V) V) (h5 : ((hypermapOfFan V (ESTD V)).face d).ncard = 5)
    (c0 : Flyspeck.sqrt8 ≤ y4'Fan V (ESTD V) d)
    (c1 : Flyspeck.sqrt8 ≤ y4'Fan V (ESTD V) (fFan V (ESTD V) d))
    (c2 : Flyspeck.sqrt8 ≤ y4'Fan V (ESTD V) ((fFan V (ESTD V))^[2] d))
    (c3 : Flyspeck.sqrt8 ≤ y4'Fan V (ESTD V) ((fFan V (ESTD V))^[3] d))
    (c4 : Flyspeck.sqrt8 ≤ y4'Fan V (ESTD V) (fInvFan V (ESTD V) d)) :
    616 / 1000 ≤ tauFan V (ESTD V) ((hypermapOfFan V (ESTD V)).face d) := by
  obtain ⟨b5, b6, b8, b9⟩ := dart4_std_bounds h hd
  exact ineq_tau5_diags hdiag h hd h5 b5 b6 b8 b9
    (ye_hi_std h (fFan_mem h.1 (fFan_mem h.1 hd))) c0 c1 c2 c3 c4

/-- `ineq_tau4_extra`. -/
theorem ineq_tau4_extra (iflat : Flyspeck.r_6988401556) (iA : Flyspeck.r_8082208587)
    (h : lpFan V E) (hd : d ∈ dartsOfHyp E V) (h4 : ((hypermapOfFan V E).face d).ncard = 4)
    (b5 : y5Fan V E d ≤ 252 / 100)
    (b6 : 252 / 100 ≤ y6Fan d ∧ y6Fan d ≤ Flyspeck.sqrt8)
    (b8 : y8Fan V E d ≤ 252 / 100) (b9 : y9Fan V E d ≤ 252 / 100)
    (b4 : y4'Fan V E d ≤ Flyspeck.sqrt8) :
    0 ≤ tauVEF V E ((hypermapOfFan V E).face d) := by
  have hi := fInvFan_mem h.1 h.2.1 hd
  have hii := fInvFan_mem h.1 h.2.1 hi
  have hf := fFan_mem h.1 hd
  have l1 : 2 ≤ y1Fan d := y1_lo h hd
  have u1 : y1Fan d ≤ 252 / 100 := y1_hi h hd
  have l2 : 2 ≤ y2Fan d := y2_lo h hd
  have u2 : y2Fan d ≤ 252 / 100 := y2_hi h hd
  have l3 : 2 ≤ y3Fan V E d := y1_lo h hi
  have u3 : y3Fan V E d ≤ 252 / 100 := y1_hi h hi
  have l7 : 2 ≤ y7Fan V E d := y1_lo h hii
  have u7 : y7Fan V E d ≤ 252 / 100 := y1_hi h hii
  have l5 : 2 ≤ y5Fan V E d := ye_lo h hi
  have l8 : 2 ≤ y8Fan V E d := ye_lo h hii
  have l9 : 2 ≤ y9Fan V E d := ye_lo h hf
  have lc := dart4_y4'_lo h hd h4
  have e := taum_rot (y1Fan d) (y2Fan d) (y3Fan V E d) (y4'Fan V E d) (y5Fan V E d) (y6Fan d)
  have k1 := iA (y2Fan d) (y3Fan V E d) (y1Fan d) (y5Fan V E d) (y6Fan d) (y4'Fan V E d)
  have k2 := iflat (y7Fan V E d) (y2Fan d) (y3Fan V E d) (y4'Fan V E d) (y8Fan V E d)
    (y9Fan V E d)
  simp only [Flyspeck.ineq, Flyspeck.apex_A, Flyspeck.apex_flat] at k1 k2
  have r1 := k1 ⟨l2, by linarith⟩ ⟨l3, by linarith⟩ ⟨l1, by linarith⟩ ⟨l5, by linarith⟩
    ⟨by linarith [b6.1], b6.2⟩ ⟨by linarith, b4⟩
  have r2 := k2 ⟨l7, by linarith⟩ ⟨l2, by linarith⟩ ⟨l3, by linarith⟩ ⟨by linarith, b4⟩
    ⟨l8, by linarith⟩ ⟨l9, by linarith⟩
  rw [dart4_tauVEF_eq_tauq h hd h4]
  unfold tauq
  linarith

end dart

end Kepler.Sample
