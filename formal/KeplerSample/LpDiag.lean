/-
Sample port, stage 9 of `linear_programming_results`: the diagonal at a dart of a face with
more than three darts (`formal_lp/hypermap/ineqs/lp_ineqs_proofs.vhl`, section `QuadIneqs`).

* `fInv_mem_face`: the dart before a dart is in its face;
* `y4'_lo_2h0`, `dart4_y4'_lo`: the diagonal is at least `2.52`;
* `y4'_hi`: the diagonal is at most `4 h0`;
* `dart4_delta_cross`, `dart4_y4'_hi`, `dart4_y4'_hi_std`: the diagonal of a face with four
  darts is at most `4.37` (nonlinear inequality `3287695934`).
-/
import KeplerSample.LpQuadTau
import KeplerSample.FaceDiag
import KeplerSample.QIneq

namespace Kepler.Sample
open Set Function Real

variable {V : Set Space} {E : Set (Set Space)}

/-- The dart before a dart is in its face. -/
theorem fInv_mem_face (h : lpFan V E) (d : Space × Space) :
    fInvFan V E d ∈ (hypermapOfFan V E).face d := by
  have e := face_fFan h (fInvFan V E d)
  rw [fFan_fInv] at e
  rw [e]
  exact mem_orbitMap.2 ⟨0, rfl⟩

section dart
variable {d : Space × Space}

/-- `y4'_lo_2h0`. -/
theorem y4'_lo_2h0 (h : lpFan V E) (hd : d ∈ dartsOfHyp E V)
    (hk : 3 < ((hypermapOfFan V E).face d).ncard) : 252 / 100 ≤ y4'Fan V E d := by
  obtain ⟨v, w⟩ := d
  have hF : fFan V E = ffOfHyp 0 V E := (fan_elms h.1).2.2.2
  obtain ⟨e, hm, hne⟩ := fInvFan_eq h.1 h.2.1 hd
  obtain ⟨c, hc⟩ : ∃ c, c = azimCycle (EE v E) 0 v w := ⟨_, rfl⟩
  rw [← hc] at e hm hne
  have hface : (hypermapOfFan V E).face (v, w) = orbitMap (ffOfHyp 0 V E) (v, w) := by
    rw [← hF]
    rfl
  have hq : (c, v) ∈ orbitMap (ffOfHyp 0 V E) (v, w) := by
    rw [← hface, ← e]
    exact fInv_mem_face h _
  have h1D := fFan_mem h.1 hd
  obtain ⟨x, hx⟩ : ∃ x, x = (fFan V E (v, w)).2 := ⟨_, rfl⟩
  have f0 : fFan V E (v, w) = (w, x) := by
    refine Prod.ext ?_ hx.symm
    rw [hF]
    exact ff_fst hd
  rw [f0] at h1D
  have hp : (w, x) ∈ orbitMap (ffOfHyp 0 V E) (v, w) :=
    mem_orbitMap.2 ⟨1, by rw [← hF]; exact f0⟩
  have hinj := face_fst_injOn h.1 h.2.1 hd
  have hnotE : ({w, c} : Set Space) ∉ E := by
    intro hE
    rcases face_chord h.1 h.2.1 hd hp hq hE with ha | ha
    · have hxc : x = c := (Prod.mk.inj (hinj hp ha rfl)).2
      rw [hxc] at f0 h1D
      have h2 : fFan V E (w, c) ∈ orbitMap (ffOfHyp 0 V E) (v, w) :=
        mem_orbitMap.2 ⟨2, by
          rw [← hF]
          show fFan V E (fFan V E (v, w)) = fFan V E (w, c)
          rw [f0]⟩
      have h2a : (fFan V E (w, c)).1 = c := by
        rw [hF]
        exact ff_fst h1D
      have f1 : fFan V E (w, c) = (c, v) := hinj h2 hq h2a
      have f2 : fFan V E (c, v) = (v, w) := by
        rw [← e]
        exact fFan_fInv _
      rw [tri_face_eq f0 f1 f2] at hk
      have k1 := Set.ncard_insert_le (v, w) ({(w, c), (c, v)} : Set (Space × Space))
      have k2 := Set.ncard_insert_le (w, c) ({(c, v)} : Set (Space × Space))
      rw [Set.ncard_singleton] at k2
      omega
    · exact fan_dart_ne h hd (Prod.mk.inj (hinj hq ha rfl)).2
  have hb := h.2.2.1 w c (dart_V h hd).2 (dart_V h hm).1 (Ne.symm hne) hnotE
  unfold y4'Fan
  rw [e]
  norm_num at hb ⊢
  exact hb

/-- `dart4_y4'_lo`. -/
theorem dart4_y4'_lo (h : lpFan V E) (hd : d ∈ dartsOfHyp E V)
    (h4 : ((hypermapOfFan V E).face d).ncard = 4) : 252 / 100 ≤ y4'Fan V E d :=
  y4'_lo_2h0 h hd (by omega)

/-- `y4'_hi`. -/
theorem y4'_hi (h : lpFan V E) (hd : d ∈ dartsOfHyp E V) : y4'Fan V E d ≤ 504 / 100 := by
  obtain ⟨v, w⟩ := d
  obtain ⟨e, hm, -⟩ := fInvFan_eq h.1 h.2.1 hd
  unfold y4'Fan
  rw [e]
  have h1 := (norm_bounds h.2.2.2.1 (dart_V h hd).2).2
  have h2 := (norm_bounds h.2.2.2.1 (dart_V h hm).1).2
  have h3 := dist_triangle w 0 (azimCycle (EE v E) 0 v w)
  rw [dist_zero_right, dist_zero_left] at h3
  show dist w (azimCycle (EE v E) 0 v w) ≤ 504 / 100
  linarith

/-- The two diagonals and the four edges of a face with four darts. -/
theorem dart4_delta_cross (h : lpFan V E) (hd : d ∈ dartsOfHyp E V)
    (h4 : ((hypermapOfFan V E).face d).ncard = 4) :
    0 ≤ Flyspeck.delta_y (y4'Fan V E d) (y9Fan V E d) (y6Fan d) (y4'Fan V E (fFan V E d))
      (y5Fan V E d) (y8Fan V E d) := by
  obtain ⟨v, w⟩ := d
  obtain ⟨c, u, ⟨f0, i0, i1, i3⟩, -, -, -, -, -⟩ := quad_geom h hd h4
  obtain ⟨-, a4, a5, -, a8, a9, ax⟩ := quad_vals f0 i0 i1 i3
  have E6 : y6Fan (v, w) = dist v w := rfl
  have D := delta_y_nonneg4 w u c v
  rw [a4, a5, a8, a9, ax, E6, dist_comm w u, dist_comm w c, dist_comm c u]
  exact D

end dart

/-- `dart4_y4'_hi`, for the lengths. -/
theorem quad_diag_hi' (i : Flyspeck.r_3287695934) {y4 y5 y6 y8 y9 c : ℝ}
    (b5 : 2 ≤ y5 ∧ y5 ≤ 252 / 100) (b6 : 2 ≤ y6 ∧ y6 ≤ 252 / 100)
    (b8 : 2 ≤ y8 ∧ y8 ≤ 252 / 100) (b9 : 2 ≤ y9 ∧ y9 ≤ 252 / 100) (h4 : y4 ≤ 504 / 100)
    (hc : 252 / 100 ≤ c ∧ c ≤ 504 / 100) (hδ : 0 ≤ Flyspeck.delta_y y4 y9 y6 c y5 y8) :
    y4 ≤ 437 / 100 := by
  by_contra hn
  have hn' : 437 / 100 < y4 := lt_of_not_ge hn
  have key := i y4 y9 y6 c y5 y8
  simp only [Flyspeck.ineq, Flyspeck.h0] at key
  have := key ⟨hn'.le, by linarith⟩ ⟨b9.1, by linarith [b9.2]⟩ ⟨b6.1, by linarith [b6.2]⟩
    ⟨by linarith [hc.1], by linarith [hc.2]⟩ ⟨b5.1, by linarith [b5.2]⟩
    ⟨b8.1, by linarith [b8.2]⟩
  linarith

section dart
variable {d : Space × Space}

/-- `dart4_y4'_hi`. -/
theorem dart4_y4'_hi (i : Flyspeck.r_3287695934) (h : lpFan V E) (hd : d ∈ dartsOfHyp E V)
    (h4 : ((hypermapOfFan V E).face d).ncard = 4) (b5 : y5Fan V E d ≤ 252 / 100)
    (b6 : y6Fan d ≤ 252 / 100) (b8 : y8Fan V E d ≤ 252 / 100) (b9 : y9Fan V E d ≤ 252 / 100) :
    y4'Fan V E d ≤ 437 / 100 := by
  have hi := fInvFan_mem h.1 h.2.1 hd
  have hii := fInvFan_mem h.1 h.2.1 hi
  have hf := fFan_mem h.1 hd
  have h4' : ((hypermapOfFan V E).face (fFan V E d)).ncard = 4 := by rw [face_fFan h, h4]
  exact quad_diag_hi' i ⟨ye_lo h hi, b5⟩ ⟨ye_lo h hd, b6⟩ ⟨ye_lo h hii, b8⟩ ⟨ye_lo h hf, b9⟩
    (y4'_hi h hd) ⟨dart4_y4'_lo h hf h4', y4'_hi h hf⟩ (dart4_delta_cross h hd h4)

/-- `dart4_y4'_hi_std`. -/
theorem dart4_y4'_hi_std (i : Flyspeck.r_3287695934) (h : lpFan V (ESTD V))
    (hd : d ∈ dartsOfHyp (ESTD V) V) (h4 : ((hypermapOfFan V (ESTD V)).face d).ncard = 4) :
    y4'Fan V (ESTD V) d ≤ 437 / 100 := by
  have hi := fInvFan_mem h.1 h.2.1 hd
  have hii := fInvFan_mem h.1 h.2.1 hi
  have hf := fFan_mem h.1 hd
  exact dart4_y4'_hi i h hd h4 (ye_hi_std h hi) (ye_hi_std h hd) (ye_hi_std h hii)
    (ye_hi_std h hf)

end dart

end Kepler.Sample
