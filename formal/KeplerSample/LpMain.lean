/-
Sample port, stage 10 of `linear_programming_results`: the main estimate for a face with four
darts, and the inequalities `119` and `120` (`formal_lp/hypermap/ineqs/lp_main_estimate.vhl`,
section `Face4`, and `formal_lp/hypermap/ineqs/lp_ineqs_quads.vhl`).

* `ineq_tau_std`: `d_tame k ≤ tauVEF` for a face with `4 ≤ k ≤ 6` darts whose edges are at most
  `2.52`, from `JEJTVGB_std_concl` (`local_diag`, `local_std`);
* `quad_face_eq`, `ineq_tau4_tauVEF`, `ineq_tau4`, `ineq_tau4_tauVEF_std`, `ineq_tau4_std`;
* `ineq119_tauVEF`, `ineq119`, `ineq119_std`;
* `ineq120_tauVEF`, `ineq120`, `ineq120_std`.

As in `QIneq.lean`, the conclusions of `quad_3862621143_revised` and `quad_4240815464_a` are
hypotheses (they are proved in `QuadRev.lean` and `QuadA.lean`).
-/
import KeplerSample.LpDiag
import KeplerSample.Adm1

namespace Kepler.Sample
open Set Function Real

variable {V : Set Space} {E : Set (Set Space)}

/-- The main estimate for a face with four to six darts whose edges are at most `2.52`. -/
theorem ineq_tau_std (hstd : JEJTVGB_std_concl) (h : lpFan V E) {d : Space × Space}
    (hd : d ∈ dartsOfHyp E V) (h4 : 4 ≤ ((hypermapOfFan V E).face d).ncard)
    (h6 : ((hypermapOfFan V E).face d).ncard ≤ 6)
    (hedge : ∀ p ∈ (hypermapOfFan V E).face d, yeFan p ≤ 252 / 100) :
    dTame ((hypermapOfFan V E).face d).ncard ≤ tauVEF V E ((hypermapOfFan V E).face d) := by
  have hF : fFan V E = ffOfHyp 0 V E := (fan_elms h.1).2.2.2
  have hface : (hypermapOfFan V E).face d = orbitMap (ffOfHyp 0 V E) d := by
    rw [← hF]
    rfl
  rw [hface] at h4 h6 hedge ⊢
  have hD : FaceData V E d (orbitMap (ffOfHyp 0 V E) d) (nodesOf (orbitMap (ffOfHyp 0 V E) d))
      (edgesOf (orbitMap (ffOfHyp 0 V E) d)) := ⟨h.1, h.2.1, hd, rfl, rfl, rfl⟩
  obtain ⟨hfinD, -, -, hperm, -⟩ := HYP_is_hypermap (x := 0) h.1
  have hsub := orbit_subset hperm hd
  have hcard : (nodesOf (orbitMap (ffOfHyp 0 V E) d)).ncard =
      (orbitMap (ffOfHyp 0 V E) d).ncard := (face_fst_injOn h.1 h.2.1 hd).ncard_image
  have hVV : nodesOf (orbitMap (ffOfHyp 0 V E) d) ⊆ V := by
    rintro _ ⟨p, hp, rfl⟩
    exact (dart_V h (hsub hp)).1
  have hh : 2 * h0 = 252 / 100 := by
    unfold h0
    norm_num
  rw [hD.tau_eq (fun v hv => (norm_bounds h.2.2.2.1 hv).2) (by omega), ← hcard]
  refine hstd _ _ _ ⟨hD.convex, fun u hu v hv huv => h.2.2.2.2 u (hVV hu) v (hVV hv) huv,
    fun v hv => h.2.2.2.1 (hVV hv), by rw [hcard]; exact h4, by rw [hcard]; exact h6, ?_, ?_⟩
  · rintro v w ⟨hne, ⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩, hnE⟩
    have hnotE : ({p.1, q.1} : Set Space) ∉ E := fun hE =>
      (face_chord h.1 h.2.1 hd hp hq hE).elim (fun hin => hnE ⟨_, hin, rfl⟩)
        (fun hin => hnE ⟨_, hin, pair_comm _ _⟩)
    have hb := h.2.2.1 p.1 q.1 (hVV ⟨p, hp, rfl⟩) (hVV ⟨q, hq, rfl⟩) hne hnotE
    rw [hh]
    norm_num at hb ⊢
    exact hb
  · rintro v w ⟨q, hq, he⟩
    have he' : ({q.1, q.2} : Set Space) = {v, w} := he
    have hb : 2 ≤ dist q.1 q.2 ∧ dist q.1 q.2 ≤ 2 * h0 :=
      ⟨ye_lo h (hsub hq), by rw [hh]; exact hedge q hq⟩
    rcases pair_eq_pair_iff.1 he' with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [← e1, ← e2]
      exact hb
    · rw [← e1, ← e2, dist_comm]
      exact hb

/-- A face with four darts as a set. -/
theorem quad_face_eq {v w c u : Space} (f0 : fFan V E (v, w) = (w, c))
    (f1 : fFan V E (w, c) = (c, u)) (f2 : fFan V E (c, u) = (u, v))
    (f3 : fFan V E (u, v) = (v, w)) :
    (hypermapOfFan V E).face (v, w) = {(v, w), (w, c), (c, u), (u, v)} := by
  have hall : ∀ n : ℕ, (fFan V E)^[n] (v, w) ∈
      ({(v, w), (w, c), (c, u), (u, v)} : Set (Space × Space)) := by
    intro n
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [iterate_succ_apply']
      rcases ih with e | e | e | e
      · rw [e, f0]
        exact Or.inr (Or.inl rfl)
      · rw [e, f1]
        exact Or.inr (Or.inr (Or.inl rfl))
      · rw [e, f2]
        exact Or.inr (Or.inr (Or.inr rfl))
      · rw [e, f3]
        exact Or.inl rfl
  ext x
  constructor
  · intro hx
    obtain ⟨n, rfl⟩ := mem_orbitMap.1 hx
    exact hall n
  · rintro (rfl | rfl | rfl | rfl)
    · exact mem_orbitMap.2 ⟨0, rfl⟩
    · exact mem_orbitMap.2 ⟨1, f0⟩
    · exact mem_orbitMap.2 ⟨2, by
        show fFan V E (fFan V E (v, w)) = (c, u)
        rw [f0, f1]⟩
    · exact mem_orbitMap.2 ⟨3, by
        show fFan V E (fFan V E (fFan V E (v, w))) = (u, v)
        rw [f0, f1, f2]⟩

section dart
variable {d : Space × Space}

/-- `ineq_tau4_tauVEF`. -/
theorem ineq_tau4_tauVEF (hstd : JEJTVGB_std_concl) (h : lpFan V E) (hd : d ∈ dartsOfHyp E V)
    (h4 : ((hypermapOfFan V E).face d).ncard = 4) (b5 : y5Fan V E d ≤ 252 / 100)
    (b6 : y6Fan d ≤ 252 / 100) (b8 : y8Fan V E d ≤ 252 / 100) (b9 : y9Fan V E d ≤ 252 / 100) :
    206 / 1000 ≤ tauVEF V E ((hypermapOfFan V E).face d) := by
  obtain ⟨v, w⟩ := d
  obtain ⟨c, u, -, -, -, ⟨f0, f1, f2, f3⟩, ⟨i0, i1, -, -⟩⟩ := quad_struct h hd h4
  have key := ineq_tau_std hstd h hd (by omega) (by omega) (by
    rw [quad_face_eq f0 f1 f2 f3]
    rintro p (rfl | rfl | rfl | rfl)
    · exact b6
    · unfold y9Fan at b9
      rw [f0] at b9
      exact b9
    · unfold y8Fan y5Fan at b8
      rw [i0, i1] at b8
      exact b8
    · unfold y5Fan at b5
      rw [i0] at b5
      exact b5)
  rw [h4] at key
  norm_num [dTame] at key ⊢
  exact key

/-- `ineq_tau4`. -/
theorem ineq_tau4 (hstd : JEJTVGB_std_concl) (h : lpFan V E) (hd : d ∈ dartsOfHyp E V)
    (h4 : ((hypermapOfFan V E).face d).ncard = 4) (b5 : y5Fan V E d ≤ 252 / 100)
    (b6 : y6Fan d ≤ 252 / 100) (b8 : y8Fan V E d ≤ 252 / 100) (b9 : y9Fan V E d ≤ 252 / 100) :
    206 / 1000 ≤ tauFan V E ((hypermapOfFan V E).face d) :=
  (ineq_tau4_tauVEF hstd h hd h4 b5 b6 b8 b9).trans (le_abs_self _)

/-- The edges at a dart of the standard fan are at most `2.52`. -/
theorem dart4_std_bounds (h : lpFan V (ESTD V)) (hd : d ∈ dartsOfHyp (ESTD V) V) :
    y5Fan V (ESTD V) d ≤ 252 / 100 ∧ y6Fan d ≤ 252 / 100 ∧ y8Fan V (ESTD V) d ≤ 252 / 100 ∧
      y9Fan V (ESTD V) d ≤ 252 / 100 := by
  have hi := fInvFan_mem h.1 h.2.1 hd
  have hii := fInvFan_mem h.1 h.2.1 hi
  have hf := fFan_mem h.1 hd
  exact ⟨ye_hi_std h hi, ye_hi_std h hd, ye_hi_std h hii, ye_hi_std h hf⟩

/-- `ineq_tau4_tauVEF_std`. -/
theorem ineq_tau4_tauVEF_std (hstd : JEJTVGB_std_concl) (h : lpFan V (ESTD V))
    (hd : d ∈ dartsOfHyp (ESTD V) V) (h4 : ((hypermapOfFan V (ESTD V)).face d).ncard = 4) :
    206 / 1000 ≤ tauVEF V (ESTD V) ((hypermapOfFan V (ESTD V)).face d) := by
  obtain ⟨b5, b6, b8, b9⟩ := dart4_std_bounds h hd
  exact ineq_tau4_tauVEF hstd h hd h4 b5 b6 b8 b9

/-- `ineq_tau4_std`. -/
theorem ineq_tau4_std (hstd : JEJTVGB_std_concl) (h : lpFan V (ESTD V))
    (hd : d ∈ dartsOfHyp (ESTD V) V) (h4 : ((hypermapOfFan V (ESTD V)).face d).ncard = 4) :
    206 / 1000 ≤ tauFan V (ESTD V) ((hypermapOfFan V (ESTD V)).face d) :=
  (ineq_tau4_tauVEF_std hstd h hd h4).trans (le_abs_self _)

/-- The two triangles of the split by the other diagonal. -/
theorem dart4_delta_split (h : lpFan V E) (hd : d ∈ dartsOfHyp E V)
    (h4 : ((hypermapOfFan V E).face d).ncard = 4) :
    0 < Flyspeck.delta_y (y1Fan d) (y2Fan d) (y7Fan V E d) (y9Fan V E d)
        (y4'Fan V E (fFan V E d)) (y6Fan d) ∧
      0 < Flyspeck.delta_y (y1Fan d) (y3Fan V E d) (y7Fan V E d) (y8Fan V E d)
        (y4'Fan V E (fFan V E d)) (y5Fan V E d) := by
  obtain ⟨v, w⟩ := d
  obtain ⟨c, u, ⟨f0, i0, i1, i3⟩, ⟨-, c1, -, c3⟩, -, -, -, -⟩ := quad_geom h hd h4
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
  rw [a3, a5, a7, a8, a9, ax, E1, E2, E6, dist_comm c u, dist_comm c v, dist_comm u v]
  exact ⟨delta_y_pos t012, delta_y_pos t032⟩

/-- The diagonal is at most the sum of the two norms. -/
theorem y4'_tri (d : Space × Space) : y4'Fan V E d ≤ y2Fan d + y3Fan V E d := by
  have := dist_triangle d.2 0 (fInvFan V E d).1
  rw [dist_zero_right, dist_zero_left] at this
  exact this

/-- `ineq119_tauVEF`. -/
theorem ineq119_tauVEF (hquad : quad_3862621143_revised_concl)
    (iside : Flyspeck.r_3862621143_side) (hstd : JEJTVGB_std_concl) (h : lpFan V E)
    (hd : d ∈ dartsOfHyp E V) (h4 : ((hypermapOfFan V E).face d).ncard = 4)
    (b5 : y5Fan V E d ≤ 252 / 100) (b6 : y6Fan d ≤ 252 / 100) (b8 : y8Fan V E d ≤ 252 / 100)
    (b9 : y9Fan V E d ≤ 252 / 100) :
    0 ≤ tauVEF V E ((hypermapOfFan V E).face d) - 453 / 1000 * azimDart V E d + 777 / 1000 := by
  have hi := fInvFan_mem h.1 h.2.1 hd
  have hii := fInvFan_mem h.1 h.2.1 hi
  have hf := fFan_mem h.1 hd
  have h4' : ((hypermapOfFan V E).face (fFan V E d)).ncard = 4 := by rw [face_fFan h, h4]
  have hlo := ineq_tau4_tauVEF hstd h hd h4 b5 b6 b8 b9
  obtain ⟨D4, D3⟩ := dart4_delta_split h hd h4
  have l1 : 2 ≤ y1Fan d := y1_lo h hd
  have u1 : y1Fan d ≤ 252 / 100 := y1_hi h hd
  have l2 : 2 ≤ y2Fan d := y2_lo h hd
  have u2 : y2Fan d ≤ 252 / 100 := y2_hi h hd
  have l3 : 2 ≤ y3Fan V E d := y1_lo h hi
  have u3 : y3Fan V E d ≤ 252 / 100 := y1_hi h hi
  have l7 : 2 ≤ y7Fan V E d := y1_lo h hii
  have u7 : y7Fan V E d ≤ 252 / 100 := y1_hi h hii
  have l5 : 2 ≤ y5Fan V E d := ye_lo h hi
  have l6 : 2 ≤ y6Fan d := ye_lo h hd
  have l8 : 2 ≤ y8Fan V E d := ye_lo h hii
  have l9 : 2 ≤ y9Fan V E d := ye_lo h hf
  have lc := dart4_y4'_lo h hf h4'
  have uc := y4'_hi h hf
  rw [dart4_tauVEF_eq_tauq h hd h4, tauq_cross_split h hd h4] at hlo ⊢
  rw [dart4_azim_cross_split h hd h4]
  rcases le_or_gt (301 / 100 : ℝ) (y4'Fan V E (fFan V E d)) with hc | hc
  · have key := hquad (y4'Fan V E (fFan V E d)) (y1Fan d) (y2Fan d) (y3Fan V E d) (y5Fan V E d)
      (y6Fan d) (y7Fan V E d) (y8Fan V E d) (y9Fan V E d)
    simp only [Flyspeck.ineq, Flyspeck.h0] at key
    have := key ⟨hc, by linarith⟩ ⟨l1, by linarith⟩ ⟨l2, by linarith⟩ ⟨l3, by linarith⟩
      ⟨l5, by linarith⟩ ⟨l6, by linarith⟩ ⟨l7, by linarith⟩ ⟨l8, by linarith⟩
      ⟨l9, by linarith⟩
    rcases this with k | k | k | k <;> linarith
  · have k1 := iside (y1Fan d) (y3Fan V E d) (y7Fan V E d) (y8Fan V E d)
      (y4'Fan V E (fFan V E d)) (y5Fan V E d)
    have k2 := iside (y1Fan d) (y2Fan d) (y7Fan V E d) (y9Fan V E d)
      (y4'Fan V E (fFan V E d)) (y6Fan d)
    simp only [Flyspeck.ineq, Flyspeck.h0] at k1 k2
    have r1 := k1 ⟨l1, by linarith⟩ ⟨l3, by linarith⟩ ⟨l7, by linarith⟩ ⟨l8, by linarith⟩
      ⟨by linarith, hc.le⟩ ⟨l5, by linarith⟩
    have r2 := k2 ⟨l1, by linarith⟩ ⟨l2, by linarith⟩ ⟨l7, by linarith⟩ ⟨l9, by linarith⟩
      ⟨by linarith, hc.le⟩ ⟨l6, by linarith⟩
    linarith

/-- `ineq119`. -/
theorem ineq119 (hquad : quad_3862621143_revised_concl) (iside : Flyspeck.r_3862621143_side)
    (hstd : JEJTVGB_std_concl) (h : lpFan V E) (ht : lpTau V E) (hd : d ∈ dartsOfHyp E V)
    (h4 : ((hypermapOfFan V E).face d).ncard = 4) (b5 : y5Fan V E d ≤ 252 / 100)
    (b6 : y6Fan d ≤ 252 / 100) (b8 : y8Fan V E d ≤ 252 / 100) (b9 : y9Fan V E d ≤ 252 / 100) :
    0 ≤ tauFan V E ((hypermapOfFan V E).face d) - 453 / 1000 * azimDart V E d + 777 / 1000 := by
  have hf : (hypermapOfFan V E).face d ∈ (hypermapOfFan V E).faceSet :=
    ⟨d, by rw [(fan_elms h.1).1]; exact hd, rfl⟩
  rw [tauFan_eq ht hf]
  exact ineq119_tauVEF hquad iside hstd h hd h4 b5 b6 b8 b9

/-- `ineq119_std`. -/
theorem ineq119_std (hquad : quad_3862621143_revised_concl)
    (iside : Flyspeck.r_3862621143_side) (hstd : JEJTVGB_std_concl) (h : lpFan V (ESTD V))
    (ht : lpTau V (ESTD V)) (hd : d ∈ dartsOfHyp (ESTD V) V)
    (h4 : ((hypermapOfFan V (ESTD V)).face d).ncard = 4) :
    0 ≤ tauFan V (ESTD V) ((hypermapOfFan V (ESTD V)).face d) -
      453 / 1000 * azimDart V (ESTD V) d + 777 / 1000 := by
  obtain ⟨b5, b6, b8, b9⟩ := dart4_std_bounds h hd
  exact ineq119 hquad iside hstd h ht hd h4 b5 b6 b8 b9

/-- `ineq120_tauVEF`. -/
theorem ineq120_tauVEF (hquad : quad_4240815464_a_concl) (i : Flyspeck.r_3287695934)
    (hstd : JEJTVGB_std_concl) (h : lpFan V E) (hd : d ∈ dartsOfHyp E V)
    (h4 : ((hypermapOfFan V E).face d).ncard = 4) (b5 : y5Fan V E d ≤ 252 / 100)
    (b6 : y6Fan d ≤ 252 / 100) (b8 : y8Fan V E d ≤ 252 / 100) (b9 : y9Fan V E d ≤ 252 / 100) :
    0 ≤ tauVEF V E ((hypermapOfFan V E).face d) + 7573 / 10000 * azimDart V E d -
      1433 / 1000 := by
  have hi := fInvFan_mem h.1 h.2.1 hd
  have hii := fInvFan_mem h.1 h.2.1 hi
  have hf := fFan_mem h.1 hd
  have hlo := ineq_tau4_tauVEF hstd h hd h4 b5 b6 b8 b9
  have l1 : 2 ≤ y1Fan d := y1_lo h hd
  have u1 : y1Fan d ≤ 252 / 100 := y1_hi h hd
  have l2 : 2 ≤ y2Fan d := y2_lo h hd
  have u2 : y2Fan d ≤ 252 / 100 := y2_hi h hd
  have l3 : 2 ≤ y3Fan V E d := y1_lo h hi
  have u3 : y3Fan V E d ≤ 252 / 100 := y1_hi h hi
  have l7 : 2 ≤ y7Fan V E d := y1_lo h hii
  have u7 : y7Fan V E d ≤ 252 / 100 := y1_hi h hii
  have l5 : 2 ≤ y5Fan V E d := ye_lo h hi
  have l6 : 2 ≤ y6Fan d := ye_lo h hd
  have l8 : 2 ≤ y8Fan V E d := ye_lo h hii
  have l9 : 2 ≤ y9Fan V E d := ye_lo h hf
  have l4 := dart4_y4'_lo h hd h4
  have u4 := dart4_y4'_hi i h hd h4 b5 b6 b8 b9
  have htri := y4'_tri (V := V) (E := E) d
  have hδ := fan_delta_y_nonneg h hd
  rw [dart4_tauVEF_eq_tauq h hd h4] at hlo ⊢
  rw [azim_fan_eq_dih_y h hd]
  have key := hquad (y1Fan d) (y2Fan d) (y3Fan V E d) (y4'Fan V E d) (y5Fan V E d) (y6Fan d)
    (y7Fan V E d) (y8Fan V E d) (y9Fan V E d)
  simp only [Flyspeck.ineq, Flyspeck.h0] at key
  have := key ⟨l1, by linarith⟩ ⟨l2, by linarith⟩ ⟨l3, by linarith⟩ ⟨by linarith, u4⟩
    ⟨l5, by linarith⟩ ⟨l6, by linarith⟩ ⟨l7, by linarith⟩ ⟨l8, by linarith⟩ ⟨l9, by linarith⟩
  rcases this with k | k | k | k <;> linarith

/-- `ineq120`. -/
theorem ineq120 (hquad : quad_4240815464_a_concl) (i : Flyspeck.r_3287695934)
    (hstd : JEJTVGB_std_concl) (h : lpFan V E) (ht : lpTau V E) (hd : d ∈ dartsOfHyp E V)
    (h4 : ((hypermapOfFan V E).face d).ncard = 4) (b5 : y5Fan V E d ≤ 252 / 100)
    (b6 : y6Fan d ≤ 252 / 100) (b8 : y8Fan V E d ≤ 252 / 100) (b9 : y9Fan V E d ≤ 252 / 100) :
    0 ≤ tauFan V E ((hypermapOfFan V E).face d) + 7573 / 10000 * azimDart V E d -
      1433 / 1000 := by
  have hf : (hypermapOfFan V E).face d ∈ (hypermapOfFan V E).faceSet :=
    ⟨d, by rw [(fan_elms h.1).1]; exact hd, rfl⟩
  rw [tauFan_eq ht hf]
  exact ineq120_tauVEF hquad i hstd h hd h4 b5 b6 b8 b9

/-- `ineq120_std`. -/
theorem ineq120_std (hquad : quad_4240815464_a_concl) (i : Flyspeck.r_3287695934)
    (hstd : JEJTVGB_std_concl) (h : lpFan V (ESTD V)) (ht : lpTau V (ESTD V))
    (hd : d ∈ dartsOfHyp (ESTD V) V) (h4 : ((hypermapOfFan V (ESTD V)).face d).ncard = 4) :
    0 ≤ tauFan V (ESTD V) ((hypermapOfFan V (ESTD V)).face d) +
      7573 / 10000 * azimDart V (ESTD V) d - 1433 / 1000 := by
  obtain ⟨b5, b6, b8, b9⟩ := dart4_std_bounds h hd
  exact ineq120 hquad i hstd h ht hd h4 b5 b6 b8 b9

end dart

end Kepler.Sample
