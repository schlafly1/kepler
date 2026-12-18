/-
Sample port, stage 17 of `linear_programming_results`: the azimuth angles, `tauVEF` and the
lengths in a fan with one more edge, a diagonal of a face
(`formal_lp/hypermap/ssreflect/add_triangle.vhl`: `azim_split_fan_face_eq`,
`tau_split_fan_face_eq`; `formal_lp/hypermap/ineqs/lp_main_estimate.vhl`: `tauVEF_add_diag_eq`;
`formal_lp/hypermap/ineqs/lp_ineqs_proofs.vhl`: `inverse_f_ext_d_split_eq`, `ys_split_eq`,
`ys_split_eq2`).

The darts `(t, u)`, `(u, v)`, `(v, w)`, `(w, c)` of the face are named by hypotheses on the face
map and its inverse, so that the statements can be used together.

* `add_diag_names`: the names;
* `add_diag_maps`: the face map of the fan with the diagonal `{w, u}` and its inverse;
* `azim_add_diag_eq`: the azimuth angle of a dart does not change, except at `(u, v)` and
  `(w, c)`;
* `tauVEF_add_diag_eq`: `tauVEF` of a face other than the face of `(v, w)` does not change;
* `ys_split_eq`, `ys_split_eq2`: the lengths at `(v, w)` and at `(u, w)` in the new fan;
* `lpTau_add_diag`: `lp_tau` for the new fan, from the two new faces.
-/
import KeplerSample.LpAddFaces

namespace Kepler.Sample
open Set Function Real

variable {V : Set Space} {E : Set (Set Space)}

theorem fInv_of_fFan {x y : Space × Space} (hxy : fFan V E x = y) : fInvFan V E y = x := by
  rw [← hxy]
  exact fInv_fFan x

/-- The darts before and after a dart `(v, w)`. -/
theorem add_diag_names (h : lpFan V E) {v w : Space} (hd : (v, w) ∈ dartsOfHyp E V) :
    ∃ t u c : Space, fInvFan V E (v, w) = (u, v) ∧ fInvFan V E (u, v) = (t, u) ∧
      fFan V E (v, w) = (w, c) := by
  obtain ⟨e, hm, -⟩ := fInvFan_eq h.1 h.2.1 hd
  obtain ⟨e2, -, -⟩ := fInvFan_eq h.1 h.2.1 hm
  obtain ⟨c, hc, -⟩ := face_step h.1 h.2.1 hd
  have hF : fFan V E = ffOfHyp 0 V E := (fan_elms h.1).2.2.2
  exact ⟨_, _, c, e, e2, by rw [hF]; exact hc⟩

/-- The face map of the fan with the diagonal `{w, u}` and its inverse, where `(t, u)`,
`(u, v)`, `(v, w)`, `(w, c)` are darts of the face in order (`f_split_fan_face`,
`inverse_f_ext_d_split_eq`). -/
theorem add_diag_maps (h : lpFan V E) {v w : Space} (hd : (v, w) ∈ dartsOfHyp E V)
    (hk : 3 < ((hypermapOfFan V E).face (v, w)).ncard) {t u c : Space}
    (hu : fInvFan V E (v, w) = (u, v)) (ht : fInvFan V E (u, v) = (t, u))
    (hc : fFan V E (v, w) = (w, c)) :
    addDiag V E (v, w) = insert {w, u} E ∧ {u, w} ∉ E ∧
      (t, u) ∈ dartsOfHyp E V ∧ (u, v) ∈ dartsOfHyp E V ∧ (w, c) ∈ dartsOfHyp E V ∧
      fFan V (addDiag V E (v, w)) (v, w) = (w, u) ∧
      fFan V (addDiag V E (v, w)) (w, u) = (u, v) ∧
      fFan V (addDiag V E (v, w)) (u, v) = (v, w) ∧
      fFan V (addDiag V E (v, w)) (u, w) = (w, c) ∧
      fFan V (addDiag V E (v, w)) (t, u) = (u, w) ∧
      (∀ d ∈ dartsOfHyp E V, d ≠ (v, w) → d ≠ (t, u) →
        fFan V (addDiag V E (v, w)) d = fFan V E d) ∧
      fInvFan V (addDiag V E (v, w)) (v, w) = (u, v) ∧
      fInvFan V (addDiag V E (v, w)) (w, u) = (v, w) ∧
      fInvFan V (addDiag V E (v, w)) (u, v) = (w, u) ∧
      fInvFan V (addDiag V E (v, w)) (w, c) = (u, w) ∧
      fInvFan V (addDiag V E (v, w)) (u, w) = (t, u) ∧
      ∀ d ∈ dartsOfHyp E V, d ≠ (u, v) → d ≠ (w, c) →
        fInvFan V (addDiag V E (v, w)) d = fInvFan V E d := by
  have hF : fFan V E = ffOfHyp 0 V E := (fan_elms h.1).2.2.2
  have hl' := lpFan_add_diag h hd hk
  have hF' : fFan V (addDiag V E (v, w)) = ffOfHyp 0 V (addDiag V E (v, w)) :=
    (fan_elms hl'.1).2.2.2
  obtain ⟨t', u', c', hadd, hnE, hmt, hm, hdc, f1, f2, f3, g1, g2, g4, g5, gen⟩ :=
    ff_add_diag h hd hk
  rw [← hF] at f1 f2 f3
  rw [← hF'] at g1 g2 g4 g5
  have eu : u' = u := (Prod.mk.inj ((fInv_of_fFan f2).symm.trans hu)).1
  subst eu
  have et : t' = t := (Prod.mk.inj ((fInv_of_fFan f1).symm.trans ht)).1
  subst et
  have ec : c' = c := (Prod.mk.inj (f3.symm.trans hc)).2
  subst ec
  have gen' : ∀ d ∈ dartsOfHyp E V, d ≠ (v, w) → d ≠ (t', u') →
      fFan V (addDiag V E (v, w)) d = fFan V E d := by
    intro d hdd h1 h2
    rw [hF', hF]
    exact gen d hdd h1 h2
  have huv : u' ≠ v := (dart_edge h.1 h.2.1 hm).2.2.2.2.2
  have htu : t' ≠ u' := (dart_edge h.1 h.2.1 hmt).2.2.2.2.2
  have G3 : fFan V (addDiag V E (v, w)) (u', v) = (v, w) :=
    (gen' (u', v) hm (fun hq => huv (Prod.mk.inj hq).1)
      (fun hq => htu (Prod.mk.inj hq).1.symm)).trans f2
  have inv : ∀ d ∈ dartsOfHyp E V, d ≠ (u', v) → d ≠ (w, c') →
      fInvFan V (addDiag V E (v, w)) d = fInvFan V E d := by
    intro d hdd h1 h2
    have hr := fInvFan_mem h.1 h.2.1 hdd
    have hfr := fFan_fInv (V := V) (E := E) d
    apply fInv_of_fFan
    rw [gen' _ hr (fun hq => h2 (by rw [← hfr, hq, f3])) (fun hq => h1 (by rw [← hfr, hq, f1]))]
    exact hfr
  exact ⟨hadd, hnE, hmt, hm, hdc, g1, g2, G3, g4, g5, gen', fInv_of_fFan G3, fInv_of_fFan g1,
    fInv_of_fFan g2, fInv_of_fFan g4, fInv_of_fFan g5, inv⟩

/-- `azim_split_fan_face_eq`: the azimuth angle of a dart is the same in the fan with the
diagonal, except at the two darts whose wedges the diagonal splits. -/
theorem azim_add_diag_eq (h : lpFan V E) {v w : Space} (hd : (v, w) ∈ dartsOfHyp E V)
    (hk : 3 < ((hypermapOfFan V E).face (v, w)).ncard) {u c : Space}
    (hu : fInvFan V E (v, w) = (u, v)) (hc : fFan V E (v, w) = (w, c)) :
    ∀ d ∈ dartsOfHyp E V, d ≠ (u, v) → d ≠ (w, c) →
      azimDart V (addDiag V E (v, w)) d = azimDart V E d := by
  have hm : (u, v) ∈ dartsOfHyp E V := by
    have := fInvFan_mem h.1 h.2.1 hd
    rwa [hu] at this
  obtain ⟨t, ht⟩ : ∃ t, fInvFan V E (u, v) = (t, u) := ⟨_, (fInvFan_eq h.1 h.2.1 hm).1⟩
  obtain ⟨hadd, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, inv⟩ :=
    add_diag_maps h hd hk hu ht hc
  intro d hdd h1 h2
  have hl' := lpFan_add_diag h hd hk
  have hdd' : d ∈ dartsOfHyp (addDiag V E (v, w)) V := by
    rw [hadd, darts_insert h.1 h.2.1]
    exact Or.inl hdd
  rw [azim_fan_eq_dih_y hl' hdd', azim_fan_eq_dih_y h hdd]
  unfold y3Fan y4'Fan y5Fan
  rw [inv d hdd h1 h2]

/-- `tau_split_fan_face_eq`, `tauVEF_add_diag_eq`: `tauVEF` of a face other than the face of
`(v, w)` is the same in the fan with the diagonal. -/
theorem tauVEF_add_diag_eq (h : lpFan V E) {v w : Space} (hd : (v, w) ∈ dartsOfHyp E V)
    (hk : 3 < ((hypermapOfFan V E).face (v, w)).ncard) {f : Set (Space × Space)}
    (hf : f ∈ (hypermapOfFan V E).faceSet) (hne : f ≠ (hypermapOfFan V E).face (v, w)) :
    tauVEF V (addDiag V E (v, w)) f = tauVEF V E f := by
  obtain ⟨t, u, c, hu, -, hc⟩ := add_diag_names h hd
  have key := azim_add_diag_eq h hd hk hu hc
  have hall : ∀ x ∈ f, azimDart V (addDiag V E (v, w)) x = azimDart V E x := by
    intro x hx
    have hxD := lp_face_darts h.1 hf x hx
    obtain ⟨d0, -, rfl⟩ := (lp_mem_faceSet h.1).1 hf
    refine key x hxD ?_ ?_
    · intro hq
      rw [hq] at hx
      apply hne
      rw [← lp_face_eq_of_mem h.1 hx]
      exact lp_face_eq_of_mem h.1 (by
        have := fInv_mem_face h (v, w)
        rwa [hu] at this)
    · intro hq
      rw [hq] at hx
      apply hne
      rw [← lp_face_eq_of_mem h.1 hx]
      exact lp_face_eq_of_mem h.1 (mem_orbitMap.2 ⟨1, hc⟩)
  have e : ∑ᶠ x ∈ f, azimDart V (addDiag V E (v, w)) x * (1 + sol0 / π * (1 - lmfun (hDart x))) =
      ∑ᶠ x ∈ f, azimDart V E x * (1 + sol0 / π * (1 - lmfun (hDart x))) :=
    finsum_mem_congr rfl fun x hx => by rw [hall x hx]
  unfold tauVEF
  rw [e]

/-- `ys_split_eq`: the lengths at the dart `(v, w)` in the fan with the diagonal. -/
theorem ys_split_eq (h : lpFan V E) {v w : Space} (hd : (v, w) ∈ dartsOfHyp E V)
    (hk : 3 < ((hypermapOfFan V E).face (v, w)).ncard) :
    y3Fan V (addDiag V E (v, w)) (v, w) = y3Fan V E (v, w) ∧
      y4'Fan V (addDiag V E (v, w)) (v, w) = y4'Fan V E (v, w) ∧
      y5Fan V (addDiag V E (v, w)) (v, w) = y5Fan V E (v, w) := by
  obtain ⟨t, u, c, hu, ht, hc⟩ := add_diag_names h hd
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, I1, -⟩ := add_diag_maps h hd hk hu ht hc
  have e : fInvFan V (addDiag V E (v, w)) (v, w) = fInvFan V E (v, w) := I1.trans hu.symm
  exact ⟨by unfold y3Fan; rw [e], by unfold y4'Fan; rw [e], by unfold y5Fan; rw [e]⟩

/-- `ys_split_eq2`: the lengths at the dart `(u, w)` on the diagonal, in the fan with the
diagonal, are lengths at the dart `(v, w)` in the fan. -/
theorem ys_split_eq2 (h : lpFan V E) {v w : Space} (hd : (v, w) ∈ dartsOfHyp E V)
    (hk : 3 < ((hypermapOfFan V E).face (v, w)).ncard) {u : Space}
    (hu : fInvFan V E (v, w) = (u, v)) :
    y1Fan (u, w) = y3Fan V E (v, w) ∧ y2Fan (u, w) = y2Fan (v, w) ∧
      y3Fan V (addDiag V E (v, w)) (u, w) = y7Fan V E (v, w) ∧
      y5Fan V (addDiag V E (v, w)) (u, w) = y8Fan V E (v, w) ∧
      y6Fan (u, w) = y4'Fan V E (v, w) ∧
      y9Fan V (addDiag V E (v, w)) (u, w) = y9Fan V E (v, w) := by
  obtain ⟨t', u', c, hu', ht', hc⟩ := add_diag_names h hd
  have eu : u' = u := (Prod.mk.inj (hu'.symm.trans hu)).1
  subst eu
  obtain ⟨-, -, -, -, -, -, -, -, G4, -, -, -, -, -, -, I5, -⟩ :=
    add_diag_maps h hd hk hu ht' hc
  have r7 : fInvFan V E (fInvFan V E (v, w)) = (t', u') := by rw [hu, ht']
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_⟩
  · unfold y3Fan
    rw [hu]
    rfl
  · unfold y3Fan y7Fan
    rw [I5, r7]
  · unfold y8Fan y5Fan
    rw [I5, r7]
  · unfold y4'Fan y6Fan yeFan
    rw [hu]
    exact dist_comm u' w
  · unfold y9Fan
    rw [G4, hc]

/-- `lp_tau` for the fan with the diagonal, from `lp_tau` for the fan and the two new faces. -/
theorem lpTau_add_diag (h : lpFan V E) (htau : lpTau V E) {v w : Space}
    (hd : (v, w) ∈ dartsOfHyp E V) (hk : 3 < ((hypermapOfFan V E).face (v, w)).ncard)
    {u : Space} (hu : fInvFan V E (v, w) = (u, v))
    (h1 : 0 ≤ tauVEF V (addDiag V E (v, w))
      ((hypermapOfFan V (addDiag V E (v, w))).face (v, w)))
    (h2 : 0 ≤ tauVEF V (addDiag V E (v, w))
      ((hypermapOfFan V (addDiag V E (v, w))).face (u, w))) :
    lpTau V (addDiag V E (v, w)) := by
  obtain ⟨u', e, hfs⟩ := faces_add_diag h hd hk
  have eu : u' = u := (Prod.mk.inj (e.symm.trans hu)).1
  subst eu
  intro f hf
  rw [hfs] at hf
  rcases hf with (hf | hf) | ⟨hf, hne⟩
  · rw [hf]
    exact h1
  · have hf' : f = (hypermapOfFan V (addDiag V E (v, w))).face (u', w) := hf
    rw [hf']
    exact h2
  · rw [tauVEF_add_diag_eq h hd hk hf hne]
    exact htau f hf

end Kepler.Sample
