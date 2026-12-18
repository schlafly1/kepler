/-
Sample port, stage 8 of `linear_programming_results`: `tau` and the angles of a face with four
darts (`formal_lp/hypermap/ineqs/lp_ineqs_proofs.vhl`, sections `Tau`, `Sym`, `Split4` and
`MoreSplit4`).

The face is `(v, w)`, `(w, c)`, `(c, u)`, `(u, v)`; the diagonals are `w u` (the length
`y4'_fan` of the dart `(v, w)`) and `v c` (the length `y4'_fan` of the next dart).

* `face_fFan`: the face of the next dart;
* `quad_geom`: the geometry of the face (from `tauVEF_quad`);
* `dart4_tauVEF_eq_tauq`, `dart4_tau_fan_eq_tauq`;
* `tauq_cross_split`, `dart4_azim_cross_split`, `dart4_azim2_eq_sum`;
* `sol_y_sym_reflect`, `taum_sym_reflect`.

The function `enclosed` of Flyspeck is not used here (`dart4_cross_eq_enclosed`): the second
diagonal is the length `y4'_fan` of the next dart, as in `tauq_cross_split`.
-/
import KeplerSample.LpQuad
import KeplerSample.QuadTau
import KeplerSample.PIneq

namespace Kepler.Sample
open Set Function Real

variable {V : Set Space} {E : Set (Set Space)}

/-- The face of the next dart. -/
theorem face_fFan (h : lpFan V E) (d : Space × Space) :
    (hypermapOfFan V E).face (fFan V E d) = (hypermapOfFan V E).face d := by
  have hF : fFan V E = ffOfHyp 0 V E := (fan_elms h.1).2.2.2
  obtain ⟨hfinD, -, -, hperm, -⟩ := HYP_is_hypermap (x := 0) h.1
  rw [← hF] at hperm
  exact orbitMap_eq (perm_perPerm hfinD hperm) (mem_orbitMap.2 ⟨1, rfl⟩)

/-- The geometry of a face with four darts. -/
theorem quad_geom (h : lpFan V E) {v w : Space} (hd : (v, w) ∈ dartsOfHyp E V)
    (h4 : ((hypermapOfFan V E).face (v, w)).ncard = 4) :
    ∃ c u, (fFan V E (v, w) = (w, c) ∧ fInvFan V E (v, w) = (u, v) ∧
        fInvFan V E (u, v) = (c, u) ∧ fInvFan V E (w, c) = (v, w)) ∧
      (0 < triple v w u ∧ 0 < triple w c v ∧ 0 < triple c u w ∧ 0 < triple u v c) ∧
      azimDart V E (v, w) = dihV 0 v w u ∧
      tauVEF V E ((hypermapOfFan V E).face (v, w)) = tau3 v w u + tau3 c w u ∧
      tauVEF V E ((hypermapOfFan V E).face (v, w)) = tau3 v u c + tau3 v w c ∧
      dihV 0 v w u = dihV 0 v u c + dihV 0 v w c := by
  have hF : fFan V E = ffOfHyp 0 V E := (fan_elms h.1).2.2.2
  obtain ⟨c, u, -, -, -, ⟨f0, f1, -, -⟩, ⟨i0, i1, -, i3⟩⟩ := quad_struct h hd h4
  have hface : (hypermapOfFan V E).face (v, w) = orbitMap (ffOfHyp 0 V E) (v, w) := by
    rw [← hF]
    rfl
  rw [hface] at h4 ⊢
  obtain ⟨v0, v1, v2, v3, e0, -, horb, ⟨c0, c1, c2, c3⟩, ea, e1, e2, eA⟩ :=
    tauVEF_quad h.1 h.2.1 hd (fun x hx => (annulus_norm (h.2.2.2.1 hx)).2) h4
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e0
  obtain ⟨n01, n13, -⟩ := triple_ne c0.ne'
  obtain ⟨n12, n20, -⟩ := triple_ne c1.ne'
  obtain ⟨n23, -, -⟩ := triple_ne c2.ne'
  have m1 : (w, c) ∈ orbitMap (ffOfHyp 0 V E) (v, w) :=
    mem_orbitMap.2 ⟨1, by rw [← hF]; exact f0⟩
  have m2 : (c, u) ∈ orbitMap (ffOfHyp 0 V E) (v, w) :=
    mem_orbitMap.2 ⟨2, by
      rw [← hF]
      show fFan V E (fFan V E (v, w)) = (c, u)
      rw [f0, f1]⟩
  have hc : c = v2 := by
    rcases horb _ m1 with e | e | e | e
    · exact absurd (Prod.mk.inj e).1.symm n01
    · exact (Prod.mk.inj e).2
    · exact absurd (Prod.mk.inj e).1 n12
    · exact absurd (Prod.mk.inj e).1 n13
  subst hc
  have hu : u = v3 := by
    rcases horb _ m2 with e | e | e | e
    · exact absurd (Prod.mk.inj e).1 n20
    · exact absurd (Prod.mk.inj e).1.symm n12
    · exact (Prod.mk.inj e).2
    · exact absurd (Prod.mk.inj e).1 n23
  subst hu
  exact ⟨c, u, ⟨f0, i0, i1, i3⟩, ⟨c0, c1, c2, c3⟩, ea, e1, e2, eA⟩

/-- The lengths at a dart of a face with four darts. -/
theorem quad_vals {v w c u : Space} (f0 : fFan V E (v, w) = (w, c))
    (i0 : fInvFan V E (v, w) = (u, v)) (i1 : fInvFan V E (u, v) = (c, u))
    (i3 : fInvFan V E (w, c) = (v, w)) :
    y3Fan V E (v, w) = ‖u‖ ∧ y4'Fan V E (v, w) = dist w u ∧ y5Fan V E (v, w) = dist u v ∧
      y7Fan V E (v, w) = ‖c‖ ∧ y8Fan V E (v, w) = dist c u ∧ y9Fan V E (v, w) = dist w c ∧
      y4'Fan V E (fFan V E (v, w)) = dist c v := by
  unfold y3Fan y4'Fan y7Fan y8Fan y9Fan y5Fan yeFan
  rw [f0, i3, i0, i1]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

section dart
variable {d : Space × Space}

/-- `dart4_tauVEF_eq_tauq`. -/
theorem dart4_tauVEF_eq_tauq (h : lpFan V E) (hd : d ∈ dartsOfHyp E V)
    (h4 : ((hypermapOfFan V E).face d).ncard = 4) :
    tauVEF V E ((hypermapOfFan V E).face d) = tauq (y1Fan d) (y2Fan d) (y3Fan V E d)
      (y4'Fan V E d) (y5Fan V E d) (y6Fan d) (y7Fan V E d) (y8Fan V E d) (y9Fan V E d) := by
  obtain ⟨v, w⟩ := d
  obtain ⟨c, u, ⟨f0, i0, i1, i3⟩, ⟨c0, -, c2, -⟩, -, e1, -, -⟩ := quad_geom h hd h4
  obtain ⟨a3, a4, a5, a7, a8, a9, -⟩ := quad_vals f0 i0 i1 i3
  have t013 : triple v w u ≠ 0 := c0.ne'
  have t213 : triple c w u ≠ 0 := by
    rw [triple_swap]
    exact neg_ne_zero.2 c2.ne'
  have E1 : y1Fan (v, w) = ‖v‖ := rfl
  have E2 : y2Fan (v, w) = ‖w‖ := rfl
  have E6 : y6Fan (v, w) = dist v w := rfl
  rw [e1, a3, a4, a5, a7, a8, a9, E1, E2, E6, tau3_eq_taum t013, tau3_eq_taum t213,
    dist_comm u v, dist_comm w c]
  rfl

/-- `dart4_tau_fan_eq_tauq`. -/
theorem dart4_tau_fan_eq_tauq (h : lpFan V E) (ht : lpTau V E) (hd : d ∈ dartsOfHyp E V)
    (h4 : ((hypermapOfFan V E).face d).ncard = 4) :
    tauFan V E ((hypermapOfFan V E).face d) = tauq (y1Fan d) (y2Fan d) (y3Fan V E d)
      (y4'Fan V E d) (y5Fan V E d) (y6Fan d) (y7Fan V E d) (y8Fan V E d) (y9Fan V E d) := by
  have hf : (hypermapOfFan V E).face d ∈ (hypermapOfFan V E).faceSet :=
    ⟨d, by rw [(fan_elms h.1).1]; exact hd, rfl⟩
  rw [tauFan_eq ht hf, dart4_tauVEF_eq_tauq h hd h4]

/-- `tauq_cross_split`. -/
theorem tauq_cross_split (h : lpFan V E) (hd : d ∈ dartsOfHyp E V)
    (h4 : ((hypermapOfFan V E).face d).ncard = 4) :
    tauq (y1Fan d) (y2Fan d) (y3Fan V E d) (y4'Fan V E d) (y5Fan V E d) (y6Fan d)
        (y7Fan V E d) (y8Fan V E d) (y9Fan V E d) =
      Flyspeck.taum (y1Fan d) (y3Fan V E d) (y7Fan V E d) (y8Fan V E d)
          (y4'Fan V E (fFan V E d)) (y5Fan V E d) +
        Flyspeck.taum (y1Fan d) (y2Fan d) (y7Fan V E d) (y9Fan V E d)
          (y4'Fan V E (fFan V E d)) (y6Fan d) := by
  obtain ⟨v, w⟩ := d
  have hq := dart4_tauVEF_eq_tauq h hd h4
  obtain ⟨c, u, ⟨f0, i0, i1, i3⟩, ⟨-, c1, -, c3⟩, -, -, e2, -⟩ := quad_geom h hd h4
  obtain ⟨a3, -, a5, a7, a8, a9, ax⟩ := quad_vals f0 i0 i1 i3
  have t032 : triple v u c ≠ 0 := by
    rw [triple_swap, ← triple_rot]
    exact neg_ne_zero.2 c3.ne'
  have t012 : triple v w c ≠ 0 := by
    rw [triple_rot]
    exact c1.ne'
  have E1 : y1Fan (v, w) = ‖v‖ := rfl
  have E2 : y2Fan (v, w) = ‖w‖ := rfl
  have E6 : y6Fan (v, w) = dist v w := rfl
  rw [← hq, e2, a3, a5, a7, a8, a9, ax, E1, E2, E6, tau3_eq_taum t032, tau3_eq_taum t012,
    dist_comm c u, dist_comm c v, dist_comm u v]

/-- `dart4_azim_cross_split`. -/
theorem dart4_azim_cross_split (h : lpFan V E) (hd : d ∈ dartsOfHyp E V)
    (h4 : ((hypermapOfFan V E).face d).ncard = 4) :
    azimDart V E d =
      Flyspeck.dih_y (y1Fan d) (y3Fan V E d) (y7Fan V E d) (y8Fan V E d)
          (y4'Fan V E (fFan V E d)) (y5Fan V E d) +
        Flyspeck.dih_y (y1Fan d) (y2Fan d) (y7Fan V E d) (y9Fan V E d)
          (y4'Fan V E (fFan V E d)) (y6Fan d) := by
  obtain ⟨v, w⟩ := d
  obtain ⟨c, u, ⟨f0, i0, i1, i3⟩, ⟨-, c1, -, c3⟩, ea, -, -, eA⟩ := quad_geom h hd h4
  obtain ⟨a3, -, a5, a7, a8, a9, ax⟩ := quad_vals f0 i0 i1 i3
  have t032 : triple v u c ≠ 0 := by
    rw [triple_swap, ← triple_rot]
    exact neg_ne_zero.2 c3.ne'
  have t012 : triple v w c ≠ 0 := by
    rw [triple_rot]
    exact c1.ne'
  have E1 : y1Fan (v, w) = ‖v‖ := rfl
  have E2 : y2Fan (v, w) = ‖w‖ := rfl
  have E6 : y6Fan (v, w) = dist v w := rfl
  rw [ea, eA, a3, a5, a7, a8, a9, ax, E1, E2, E6, dihV_eq_dih_y t032, dihV_eq_dih_y t012,
    dist_comm c u, dist_comm c v, dist_comm u v]

/-- `dart4_azim2_eq_sum`. -/
theorem dart4_azim2_eq_sum (h : lpFan V E) (hd : d ∈ dartsOfHyp E V)
    (h4 : ((hypermapOfFan V E).face d).ncard = 4) :
    azim2Fan V E d =
      Flyspeck.dih_y (y2Fan d) (y3Fan V E d) (y1Fan d) (y5Fan V E d) (y6Fan d) (y4'Fan V E d) +
        Flyspeck.dih_y (y2Fan d) (y7Fan V E d) (y3Fan V E d) (y8Fan V E d) (y4'Fan V E d)
          (y9Fan V E d) := by
  have hd' := fFan_mem h.1 hd
  have h4' : ((hypermapOfFan V E).face (fFan V E d)).ncard = 4 := by rw [face_fFan h, h4]
  obtain ⟨g1, g2, g3, g5, g6, g7, g8, g9⟩ := dart4_yf_eq h hd h4
  have hx : y4'Fan V E (fFan V E (fFan V E d)) = y4'Fan V E d := by
    rw [dart4_cross_eq_y4' h hd' h4', fInv_fFan]
  unfold azim2Fan
  rw [dart4_azim_cross_split h hd' h4', hx, g1, g2, g3, g5, g6, g7, g8, g9, dih_y_sym]

end dart

/-- `sol_y_sym_reflect`. -/
theorem sol_y_sym_reflect (y1 y2 y3 y4 y5 y6 : ℝ) :
    Flyspeck.sol_y y1 y2 y3 y4 y5 y6 = Flyspeck.sol_y y1 y3 y2 y4 y6 y5 := by
  unfold Flyspeck.sol_y
  rw [dih_y_sym y1 y2 y3 y4 y5 y6, dih_y_sym y3 y1 y2 y6 y4 y5, dih_y_sym y2 y3 y1 y5 y6 y4]
  ring

/-- `taum_sym_reflect`. -/
theorem taum_sym_reflect (y1 y2 y3 y4 y5 y6 : ℝ) :
    Flyspeck.taum y1 y2 y3 y4 y5 y6 = Flyspeck.taum y1 y3 y2 y4 y6 y5 :=
  (taum_sym y1 y2 y3 y4 y5 y6).symm

end Kepler.Sample
