/-
Sample port, stage 19 of `linear_programming_results`: `lp_tau` for the fan with one or two
diagonals of a face with five darts (`formal_lp/hypermap/ineqs/lp_main_estimate.vhl`, section
`Split5` of section `LpTau`).

* `pent_names`: the darts of a face with five darts;
* `split_tri_flat`: `tauVEF` of the triangle that a short diagonal cuts off is not negative;
* `split5_data`: the face with four darts in the fan with the diagonal;
* `lp_tau_split5_one_diag`, `lp_tau_split5_two_diags`.
-/
import KeplerSample.LpSplit4

namespace Kepler.Sample
open Set Function Real

variable {V : Set Space} {E : Set (Set Space)} {v w : Space}

/-- The darts of a face with five darts. -/
theorem pent_names (h : lpFan V E) (hd : (v, w) ∈ dartsOfHyp E V)
    (h5 : ((hypermapOfFan V E).face (v, w)).ncard = 5) :
    ∃ c s u : Space, fFan V E (v, w) = (w, c) ∧ fFan V E (w, c) = (c, s) ∧
      fFan V E (c, s) = (s, u) ∧ fFan V E (s, u) = (u, v) ∧ fFan V E (u, v) = (v, w) := by
  obtain ⟨hper, -⟩ := lp_face_iter h hd (K := 4) h5
  obtain ⟨n0, n1, n2, n3, n4, hd0, f1, f2, f3, f4⟩ := pent_struct h hd h5
  obtain ⟨e0, e1⟩ := Prod.mk.inj hd0
  subst e0
  subst e1
  refine ⟨n2, n3, n4, f1, ?_, ?_, ?_, ?_⟩
  · rw [← f1]
    exact f2
  · rw [← f2]
    exact f3
  · rw [← f3]
    exact f4
  · rw [← f4]
    exact hper

/-- `tauVEF` of the triangle that a diagonal of length at most `sqrt8` cuts off is not
negative. -/
theorem split_tri_flat (iflat : Flyspeck.r_6988401556) (h : lpFan V E)
    (hd : (v, w) ∈ dartsOfHyp E V) (hk : 3 < ((hypermapOfFan V E).face (v, w)).ncard)
    (b5 : y5Fan V E (v, w) ≤ 252 / 100) (b6 : y6Fan (v, w) ≤ 252 / 100)
    (b4 : y4'Fan V E (v, w) ≤ Flyspeck.sqrt8) :
    0 ≤ tauVEF V (addDiag V E (v, w)) ((hypermapOfFan V (addDiag V E (v, w))).face (v, w)) := by
  obtain ⟨⟨l1, u1⟩, ⟨l2, u2⟩, ⟨l3, u3⟩, -, l5, l6, -, -⟩ := lp_dart_bounds h hd
  have lc := y4'_lo_2h0 h hd hk
  rw [split_tri_tau h hd hk]
  have k1 := iflat (y1Fan (v, w)) (y2Fan (v, w)) (y3Fan V E (v, w)) (y4'Fan V E (v, w))
    (y5Fan V E (v, w)) (y6Fan (v, w))
  simp only [Flyspeck.ineq, Flyspeck.apex_flat] at k1
  have r1 := k1 ⟨l1, by linarith⟩ ⟨l2, by linarith⟩ ⟨l3, by linarith⟩ ⟨by linarith, b4⟩
    ⟨l5, by linarith⟩ ⟨l6, by linarith⟩
  linarith

/-- The face with four darts in the fan with a diagonal of a face with five darts. -/
theorem split5_data (h : lpFan V E) (hd : (v, w) ∈ dartsOfHyp E V)
    (h5 : ((hypermapOfFan V E).face (v, w)).ncard = 5) {u : Space}
    (hu : fInvFan V E (v, w) = (u, v)) :
    (u, w) ∈ dartsOfHyp (addDiag V E (v, w)) V ∧
      ((hypermapOfFan V (addDiag V E (v, w))).face (u, w)).ncard = 4 ∧
      y8Fan V (addDiag V E (v, w)) (u, w) = yeFan ((fFan V E)^[2] (v, w)) ∧
      y4'Fan V (addDiag V E (v, w)) (u, w) = y4'Fan V E ((fFan V E)^[2] (v, w)) ∧
      y4'Fan V (addDiag V E (v, w)) (fFan V (addDiag V E (v, w)) (u, w)) =
        y4'Fan V E ((fFan V E)^[3] (v, w)) ∧
      addDiag V (addDiag V E (v, w)) ((fFan V E)^[2] (v, w)) =
        addDiag V (addDiag V E (v, w)) (u, w) := by
  have hk : 3 < ((hypermapOfFan V E).face (v, w)).ncard := by omega
  have hl' := lpFan_add_diag h hd hk
  obtain ⟨c, s, u', f1, f2, f3, f4, f5⟩ := pent_names h hd h5
  have eu : u' = u := (Prod.mk.inj ((fInv_of_fFan f5).symm.trans hu)).1
  subst eu
  have ht : fInvFan V E (u', v) = (s, u') := fInv_of_fFan f4
  obtain ⟨hadd, -, hmt, hm, hdc, -, -, -, G4, G5, gen, -, -, -, I4, I5, inv⟩ :=
    add_diag_maps h hd hk hu ht f1
  have hcs : (c, s) ∈ dartsOfHyp E V := by
    have := fFan_mem h.1 hdc
    rwa [f2] at this
  have hvw : v ≠ w := (dart_edge h.1 h.2.1 hd).2.2.2.2.2
  have hwc : w ≠ c := (dart_edge h.1 h.2.1 hdc).2.2.2.2.2
  have hsu : s ≠ u' := (dart_edge h.1 h.2.1 hmt).2.2.2.2.2
  -- `(s, u) ≠ (w, c)` and `(c, s) ≠ (u, v)`
  have n1 : (s, u') ≠ (w, c) := by
    intro hq
    have e := f4.symm.trans ((congrArg (fFan V E) hq).trans f2)
    exact hvw ((Prod.mk.inj e).2.trans (Prod.mk.inj hq).1)
  have n2 : (c, s) ≠ (u', v) := by
    intro hq
    have e := f3.symm.trans ((congrArg (fFan V E) hq).trans f5)
    exact hwc (((Prod.mk.inj e).2.symm.trans (Prod.mk.inj hq).1.symm))
  have J1 : fInvFan V (addDiag V E (v, w)) (s, u') = (c, s) :=
    (inv (s, u') hmt (fun hq => hsu (Prod.mk.inj hq).1) n1).trans (fInv_of_fFan f3)
  have J2 : fInvFan V (addDiag V E (v, w)) (c, s) = (w, c) :=
    (inv (c, s) hcs n2 (fun hq => hwc (Prod.mk.inj hq).1.symm)).trans (fInv_of_fFan f2)
  have H2 : fFan V (addDiag V E (v, w)) (w, c) = (c, s) :=
    (gen (w, c) hdc (fun hq => hvw (Prod.mk.inj hq).1.symm) (fun hq => n1 hq.symm)).trans f2
  have e2 : (fFan V E)^[2] (v, w) = (c, s) := by
    show fFan V E (fFan V E (v, w)) = (c, s)
    rw [f1, f2]
  have e3 : (fFan V E)^[3] (v, w) = (s, u') := by
    show fFan V E (fFan V E (fFan V E (v, w))) = (s, u')
    rw [f1, f2, f3]
  obtain ⟨u2, e, hadd', -, -, -, hcard, -⟩ := face_add_diag h hd hk
  have eu2 : u2 = u' := (Prod.mk.inj (e.symm.trans hu)).1
  subst eu2
  have h4' : ((hypermapOfFan V (addDiag V E (v, w))).face (u2, w)).ncard = 4 := by omega
  have hdu : (u2, w) ∈ dartsOfHyp (addDiag V E (v, w)) V := by
    rw [hadd, darts_insert h.1 h.2.1]
    exact Or.inr (Or.inr rfl)
  have hcs' : (c, s) ∈ dartsOfHyp (addDiag V E (v, w)) V := by
    rw [hadd, darts_insert h.1 h.2.1]
    exact Or.inl hcs
  have hmem : (c, s) ∈ (hypermapOfFan V (addDiag V E (v, w))).face (u2, w) :=
    mem_orbitMap.2 ⟨2, by
      show fFan V (addDiag V E (v, w)) (fFan V (addDiag V E (v, w)) (u2, w)) = (c, s)
      rw [G4, H2]⟩
  have hk2 : 3 < ((hypermapOfFan V (addDiag V E (v, w))).face (c, s)).ncard := by
    rw [lp_face_eq_of_mem hl'.1 hmem]
    omega
  obtain ⟨x, ex, -, -, -, -, -, -, ax⟩ := add_diag_facts hl' hcs' hk2
  have hx : x = w := (Prod.mk.inj (ex.symm.trans J2)).1
  obtain ⟨y, ey, -, -, -, -, -, -, ay⟩ := add_diag_facts hl' hdu (by omega)
  have hy : y = s := (Prod.mk.inj (ey.symm.trans I5)).1
  refine ⟨hdu, h4', ?_, ?_, ?_, ?_⟩
  · unfold y8Fan y5Fan
    rw [I5, J1, e2]
  · unfold y4'Fan
    rw [I5, e2, fInv_of_fFan f2]
    exact dist_comm w s
  · unfold y4'Fan
    rw [G4, I4, e3, fInv_of_fFan f3]
    exact dist_comm c u2
  · rw [e2, ax, ay, hx, hy, Set.pair_comm s w]

/-- `lp_tau_split5_one_diag`. -/
theorem lp_tau_split5_one_diag (hpro : JEJTVGB_quad_pro_concl)
    (iflat : Flyspeck.r_6988401556) (h : lpFan V E) (htau : lpTau V E)
    (hd : (v, w) ∈ dartsOfHyp E V) (h5 : ((hypermapOfFan V E).face (v, w)).ncard = 5)
    (b5 : y5Fan V E (v, w) ≤ 252 / 100) (b6 : y6Fan (v, w) ≤ 252 / 100)
    (b8 : y8Fan V E (v, w) ≤ 252 / 100) (b9 : y9Fan V E (v, w) ≤ 252 / 100)
    (b2 : yeFan ((fFan V E)^[2] (v, w)) ≤ 252 / 100)
    (b4 : y4'Fan V E (v, w) ≤ Flyspeck.sqrt8)
    (c2 : Flyspeck.sqrt8 ≤ y4'Fan V E ((fFan V E)^[2] (v, w)))
    (c3 : Flyspeck.sqrt8 ≤ y4'Fan V E ((fFan V E)^[3] (v, w))) :
    lpTau V (addDiag V E (v, w)) := by
  have hk : 3 < ((hypermapOfFan V E).face (v, w)).ncard := by omega
  obtain ⟨t, u, c, hu, -, -⟩ := add_diag_names h hd
  have hl' := lpFan_add_diag h hd hk
  obtain ⟨hdu, h4', a8, a4, a4f, -⟩ := split5_data h hd h5 hu
  obtain ⟨-, -, -, a5, a6, a9⟩ := ys_split_eq2 h hd hk hu
  refine lpTau_add_diag h htau hd hk hu (split_tri_flat iflat h hd hk b5 b6 b4) ?_
  have key := ineq_tau4_pro_tauVEF_aux hpro hl' hdu h4' (by rw [a5]; exact b8)
    (by rw [a8]; exact b2) (by rw [a9]; exact b9)
    ⟨by rw [a6]; exact y4'_lo_2h0 h hd hk, by rw [a6]; exact b4⟩
    (by rw [a4]; exact c2) (by rw [a4f]; exact c3)
  linarith

/-- `lp_tau_split5_two_diags`. -/
theorem lp_tau_split5_two_diags (iflat : Flyspeck.r_6988401556)
    (iA : Flyspeck.r_8082208587) (h : lpFan V E) (htau : lpTau V E)
    (hd : (v, w) ∈ dartsOfHyp E V) (h5 : ((hypermapOfFan V E).face (v, w)).ncard = 5)
    (b5 : y5Fan V E (v, w) ≤ 252 / 100) (b6 : y6Fan (v, w) ≤ 252 / 100)
    (b8 : y8Fan V E (v, w) ≤ 252 / 100) (b9 : y9Fan V E (v, w) ≤ 252 / 100)
    (b2 : yeFan ((fFan V E)^[2] (v, w)) ≤ 252 / 100)
    (b4 : y4'Fan V E (v, w) ≤ Flyspeck.sqrt8)
    (c2 : y4'Fan V E ((fFan V E)^[2] (v, w)) ≤ Flyspeck.sqrt8) :
    lpTau V (addDiag V (addDiag V E (v, w)) ((fFan V E)^[2] (v, w))) := by
  have hk : 3 < ((hypermapOfFan V E).face (v, w)).ncard := by omega
  obtain ⟨t, u, c, hu, -, -⟩ := add_diag_names h hd
  have hl' := lpFan_add_diag h hd hk
  obtain ⟨hdu, h4', a8, a4, -, eadd⟩ := split5_data h hd h5 hu
  obtain ⟨-, -, -, a5, a6, a9⟩ := ys_split_eq2 h hd hk hu
  have b5' : y5Fan V (addDiag V E (v, w)) (u, w) ≤ 252 / 100 := by rw [a5]; exact b8
  have b6' : 252 / 100 ≤ y6Fan (u, w) ∧ y6Fan (u, w) ≤ Flyspeck.sqrt8 :=
    ⟨by rw [a6]; exact y4'_lo_2h0 h hd hk, by rw [a6]; exact b4⟩
  have b8' : y8Fan V (addDiag V E (v, w)) (u, w) ≤ 252 / 100 := by rw [a8]; exact b2
  have b9' : y9Fan V (addDiag V E (v, w)) (u, w) ≤ 252 / 100 := by rw [a9]; exact b9
  have b4' : y4'Fan V (addDiag V E (v, w)) (u, w) ≤ Flyspeck.sqrt8 := by rw [a4]; exact c2
  have htau' : lpTau V (addDiag V E (v, w)) :=
    lpTau_add_diag h htau hd hk hu (split_tri_flat iflat h hd hk b5 b6 b4)
      (ineq_tau4_extra iflat iA hl' hdu h4' b5' b6' b8' b9' b4')
  rw [eadd]
  exact lp_tau_split4_extra iflat iA hl' htau' hdu h4' b5' b6' b8' b9' b4'

end Kepler.Sample
