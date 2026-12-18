/-
Sample port, stage 12 of `linear_programming_results`: the main estimate for the faces with one
long edge and for the faces with long diagonals
(`formal_lp/hypermap/ineqs/lp_main_estimate.vhl`, `local_diag`, `local_std`, `local_pro` and
sections `Face5_pro`, `Face4_pro`, `Face4_diag3`).

* `lp_face_local`: a face with its own nodes and edges is a convex local fan in a packing,
  and `tauVEF` of the face is `tau_fun` of that local fan;
* `local_diag'`, `local_std'`, `local_pro'`, `quad_diag'`, `lp_quad_edges`: the conditions on the
  edges and the diagonals of the local fan;
* `ineq_tau5_pro_tauVEF_aux`, `ineq_tau5_pro_tauVEF`, `ineq_tau5_pro`;
* `ineq_tau4_pro_tauVEF_aux`, `ineq_tau4_pro_tauVEF`, `ineq_tau4_pro`;
* `ineq_tau4_diag3_tauVEF`, `ineq_tau4_diag3`, `ineq_tau4_diag3_std`.
-/
import KeplerSample.LpMain2

namespace Kepler.Sample
open Set Function Real

variable {V : Set Space} {E : Set (Set Space)}

theorem lp_two_h0 : 2 * h0 = 252 / 100 := by
  unfold h0
  norm_num

section dart
variable {d : Space × Space}

theorem lp_face_mem (h : lpFan V E) (hd : d ∈ dartsOfHyp E V) :
    (hypermapOfFan V E).face d ∈ (hypermapOfFan V E).faceSet :=
  ⟨d, by rw [(fan_elms h.1).1]; exact hd, rfl⟩

/-- The local fan of a face. -/
theorem lp_face_local (h : lpFan V E) (hd : d ∈ dartsOfHyp E V)
    (h2 : 2 ≤ ((hypermapOfFan V E).face d).ncard) :
    convexLocalFan (nodesOf ((hypermapOfFan V E).face d)) (edgesOf ((hypermapOfFan V E).face d))
        ((hypermapOfFan V E).face d) ∧
      Packing (nodesOf ((hypermapOfFan V E).face d)) ∧
      nodesOf ((hypermapOfFan V E).face d) ⊆ ballAnnulus ∧
      (nodesOf ((hypermapOfFan V E).face d)).ncard = ((hypermapOfFan V E).face d).ncard ∧
      tauVEF V E ((hypermapOfFan V E).face d) =
        tauFun (nodesOf ((hypermapOfFan V E).face d)) (edgesOf ((hypermapOfFan V E).face d))
          ((hypermapOfFan V E).face d) := by
  have hF : fFan V E = ffOfHyp 0 V E := (fan_elms h.1).2.2.2
  have hface : (hypermapOfFan V E).face d = orbitMap (ffOfHyp 0 V E) d := by
    rw [← hF]
    rfl
  rw [hface] at h2 ⊢
  have hD : FaceData V E d (orbitMap (ffOfHyp 0 V E) d) (nodesOf (orbitMap (ffOfHyp 0 V E) d))
      (edgesOf (orbitMap (ffOfHyp 0 V E) d)) := ⟨h.1, h.2.1, hd, rfl, rfl, rfl⟩
  obtain ⟨hfinD, -, -, hperm, -⟩ := HYP_is_hypermap (x := 0) h.1
  have hsub := orbit_subset hperm hd
  have hVV : nodesOf (orbitMap (ffOfHyp 0 V E) d) ⊆ V := by
    rintro _ ⟨p, hp, rfl⟩
    exact (dart_V h (hsub hp)).1
  exact ⟨hD.convex, fun u hu v hv huv => h.2.2.2.2 u (hVV hu) v (hVV hv) huv,
    fun v hv => h.2.2.2.1 (hVV hv), (face_fst_injOn h.1 h.2.1 hd).ncard_image,
    hD.tau_eq (fun v hv => (norm_bounds h.2.2.2.1 hv).2) h2⟩

/-- `local_diag`. -/
theorem local_diag' (h : lpFan V E) (hd : d ∈ dartsOfHyp E V) :
    ∀ v w, v ≠ w ∧ v ∈ nodesOf ((hypermapOfFan V E).face d) ∧
      w ∈ nodesOf ((hypermapOfFan V E).face d) ∧
      ({v, w} : Set Space) ∉ edgesOf ((hypermapOfFan V E).face d) → 2 * h0 ≤ dist v w := by
  have hF : fFan V E = ffOfHyp 0 V E := (fan_elms h.1).2.2.2
  have hface : (hypermapOfFan V E).face d = orbitMap (ffOfHyp 0 V E) d := by
    rw [← hF]
    rfl
  have hf := lp_face_mem h hd
  rintro v w ⟨hne, ⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩, hnE⟩
  have hp' := hp
  have hq' := hq
  rw [hface] at hp' hq'
  have hnotE : ({p.1, q.1} : Set Space) ∉ E := fun hE =>
    (face_chord h.1 h.2.1 hd hp' hq' hE).elim
      (fun hin => hnE ⟨_, by rw [hface]; exact hin, rfl⟩)
      (fun hin => hnE ⟨_, by rw [hface]; exact hin, pair_comm _ _⟩)
  have hb := h.2.2.1 p.1 q.1 (dart_V h (lp_face_darts h.1 hf p hp)).1
    (dart_V h (lp_face_darts h.1 hf q hq)).1 hne hnotE
  rw [lp_two_h0]
  norm_num at hb ⊢
  exact hb

/-- `local_std`. -/
theorem local_std' (h : lpFan V E) (hd : d ∈ dartsOfHyp E V)
    (hedge : ∀ p ∈ (hypermapOfFan V E).face d, yeFan p ≤ 252 / 100) :
    ∀ v w, ({v, w} : Set Space) ∈ edgesOf ((hypermapOfFan V E).face d) →
      2 ≤ dist v w ∧ dist v w ≤ 2 * h0 := by
  have hf := lp_face_mem h hd
  rintro v w ⟨q, hq, he⟩
  have he' : ({q.1, q.2} : Set Space) = {v, w} := he
  have hb : 2 ≤ dist q.1 q.2 ∧ dist q.1 q.2 ≤ 2 * h0 :=
    ⟨ye_lo h (lp_face_darts h.1 hf q hq), by rw [lp_two_h0]; exact hedge q hq⟩
  rcases pair_eq_pair_iff.1 he' with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [← e1, ← e2]
    exact hb
  · rw [← e1, ← e2, dist_comm]
    exact hb

/-- `local_pro`. -/
theorem local_pro' (h : lpFan V E) (hd : d ∈ dartsOfHyp E V) {p0 : Space × Space}
    (hp0 : p0 ∈ (hypermapOfFan V E).face d)
    (hshort : ∀ p ∈ (hypermapOfFan V E).face d, p ≠ p0 → yeFan p ≤ 252 / 100)
    (hlong : 252 / 100 ≤ yeFan p0 ∧ yeFan p0 ≤ Flyspeck.sqrt8) :
    ∃ v0 w0 : Space,
      (∀ v w, ({v, w} : Set Space) ∈ edgesOf ((hypermapOfFan V E).face d) ∧
          ({v, w} : Set Space) ≠ {v0, w0} → 2 ≤ dist v w ∧ dist v w ≤ 2 * h0) ∧
        ({v0, w0} : Set Space) ∈ edgesOf ((hypermapOfFan V E).face d) ∧
        2 * h0 ≤ dist v0 w0 ∧ dist v0 w0 ≤ Flyspeck.sqrt8 := by
  have hf := lp_face_mem h hd
  refine ⟨p0.1, p0.2, ?_, ⟨p0, hp0, rfl⟩, by rw [lp_two_h0]; exact hlong.1, hlong.2⟩
  rintro v w ⟨⟨q, hq, he⟩, hne⟩
  have he' : ({q.1, q.2} : Set Space) = {v, w} := he
  have hqp : q ≠ p0 := by
    rintro rfl
    exact hne he'.symm
  have hb : 2 ≤ dist q.1 q.2 ∧ dist q.1 q.2 ≤ 2 * h0 :=
    ⟨ye_lo h (lp_face_darts h.1 hf q hq), by rw [lp_two_h0]; exact hshort q hq hqp⟩
  rcases pair_eq_pair_iff.1 he' with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [← e1, ← e2]
    exact hb
  · rw [← e1, ← e2, dist_comm]
    exact hb

/-- The diagonals of a face with four darts. -/
theorem quad_diag' (h : lpFan V E) (hd : d ∈ dartsOfHyp E V)
    (h4 : ((hypermapOfFan V E).face d).ncard = 4) {C : ℝ} (h1 : C ≤ y4'Fan V E d)
    (h2 : C ≤ y4'Fan V E (fFan V E d)) :
    ∀ a b, a ≠ b ∧ a ∈ nodesOf ((hypermapOfFan V E).face d) ∧
      b ∈ nodesOf ((hypermapOfFan V E).face d) ∧
      ({a, b} : Set Space) ∉ edgesOf ((hypermapOfFan V E).face d) → C ≤ dist a b := by
  obtain ⟨v, w⟩ := d
  obtain ⟨c, u, -, -, -, ⟨f0, f1, f2, f3⟩, ⟨i0, i1, -, i3⟩⟩ := quad_struct h hd h4
  obtain ⟨-, a4, -, -, -, -, ax⟩ := quad_vals f0 i0 i1 i3
  rw [a4] at h1
  rw [ax] at h2
  have h1' := h1
  have h2' := h2
  rw [dist_comm] at h1' h2'
  rw [quad_face_eq f0 f1 f2 f3]
  have E1 : ({v, w} : Set Space) ∈ edgesOf ({(v, w), (w, c), (c, u), (u, v)} :
      Set (Space × Space)) := ⟨(v, w), Or.inl rfl, rfl⟩
  have E2 : ({w, c} : Set Space) ∈ edgesOf ({(v, w), (w, c), (c, u), (u, v)} :
      Set (Space × Space)) := ⟨(w, c), Or.inr (Or.inl rfl), rfl⟩
  have E3 : ({c, u} : Set Space) ∈ edgesOf ({(v, w), (w, c), (c, u), (u, v)} :
      Set (Space × Space)) := ⟨(c, u), Or.inr (Or.inr (Or.inl rfl)), rfl⟩
  have E4 : ({u, v} : Set Space) ∈ edgesOf ({(v, w), (w, c), (c, u), (u, v)} :
      Set (Space × Space)) := ⟨(u, v), Or.inr (Or.inr (Or.inr rfl)), rfl⟩
  have E1' := E1
  have E2' := E2
  have E3' := E3
  have E4' := E4
  rw [pair_comm v w] at E1'
  rw [pair_comm w c] at E2'
  rw [pair_comm c u] at E3'
  rw [pair_comm u v] at E4'
  rintro a b ⟨hne, ⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩, hnE⟩
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hne
    | exact absurd E1 hnE
    | exact absurd E2 hnE
    | exact absurd E3 hnE
    | exact absurd E4 hnE
    | exact absurd E1' hnE
    | exact absurd E2' hnE
    | exact absurd E3' hnE
    | exact absurd E4' hnE
    | exact h1
    | exact h2
    | exact h1'
    | exact h2'

/-- `ineq_tau5_pro_tauVEF_aux`. -/
theorem ineq_tau5_pro_tauVEF_aux (hpro : JEJTVGB_pent_pro_concl) (h : lpFan V E)
    (hd : d ∈ dartsOfHyp E V) (h5 : ((hypermapOfFan V E).face d).ncard = 5)
    (b5 : y5Fan V E d ≤ 252 / 100) (b8 : y8Fan V E d ≤ 252 / 100)
    (b9 : y9Fan V E d ≤ 252 / 100) (b2 : yeFan ((fFan V E)^[2] d) ≤ 252 / 100)
    (b6 : 252 / 100 ≤ y6Fan d ∧ y6Fan d ≤ Flyspeck.sqrt8) :
    616 / 1000 ≤ tauVEF V E ((hypermapOfFan V E).face d) := by
  obtain ⟨hper, hall⟩ := lp_face_iter h hd (K := 4) h5
  have e4 : fInvFan V E d = (fFan V E)^[4] d := by
    have := fInv_iter (V := V) (E := E) d 4
    rwa [hper] at this
  have e3 : fInvFan V E (fInvFan V E d) = (fFan V E)^[3] d := by
    rw [e4]
    exact fInv_iter d 3
  obtain ⟨hconv, hpack, hsub, hcard, htau⟩ := lp_face_local h hd (by omega)
  have key := hpro _ _ _ ⟨hconv, hpack, hsub, hcard.trans h5, local_diag' h hd,
    local_pro' h hd (p0 := d) (mem_orbitMap.2 ⟨0, rfl⟩) (by
      intro p hp hne
      obtain ⟨i, hi, rfl⟩ := hall p hp
      interval_cases i
      · exact absurd rfl hne
      · exact b9
      · exact b2
      · unfold y8Fan y5Fan at b8
        rw [e3] at b8
        exact b8
      · unfold y5Fan at b5
        rw [e4] at b5
        exact b5) b6⟩
  rw [htau]
  norm_num at key ⊢
  exact key

/-- `ineq_tau5_pro_tauVEF`. -/
theorem ineq_tau5_pro_tauVEF (hpro : JEJTVGB_pent_pro_concl) (h : lpFan V E)
    (hd : d ∈ dartsOfHyp E V) (h5 : ((hypermapOfFan V E).face d).ncard = 5)
    (b5 : y5Fan V E d ≤ 252 / 100) (b6 : y6Fan d ≤ 252 / 100)
    (b8 : y8Fan V E d ≤ 252 / 100) (b2 : yeFan ((fFan V E)^[2] d) ≤ 252 / 100)
    (b9 : 252 / 100 ≤ y9Fan V E d ∧ y9Fan V E d ≤ Flyspeck.sqrt8) :
    616 / 1000 ≤ tauVEF V E ((hypermapOfFan V E).face d) := by
  obtain ⟨hper, hall⟩ := lp_face_iter h hd (K := 4) h5
  have e4 : fInvFan V E d = (fFan V E)^[4] d := by
    have := fInv_iter (V := V) (E := E) d 4
    rwa [hper] at this
  have e3 : fInvFan V E (fInvFan V E d) = (fFan V E)^[3] d := by
    rw [e4]
    exact fInv_iter d 3
  obtain ⟨hconv, hpack, hsub, hcard, htau⟩ := lp_face_local h hd (by omega)
  have key := hpro _ _ _ ⟨hconv, hpack, hsub, hcard.trans h5, local_diag' h hd,
    local_pro' h hd (p0 := fFan V E d) (mem_orbitMap.2 ⟨1, rfl⟩) (by
      intro p hp hne
      obtain ⟨i, hi, rfl⟩ := hall p hp
      interval_cases i
      · exact b6
      · exact absurd rfl hne
      · exact b2
      · unfold y8Fan y5Fan at b8
        rw [e3] at b8
        exact b8
      · unfold y5Fan at b5
        rw [e4] at b5
        exact b5) b9⟩
  rw [htau]
  norm_num at key ⊢
  exact key

/-- `ineq_tau5_pro`. -/
theorem ineq_tau5_pro (hpro : JEJTVGB_pent_pro_concl) (h : lpFan V E)
    (hd : d ∈ dartsOfHyp E V) (h5 : ((hypermapOfFan V E).face d).ncard = 5)
    (b5 : y5Fan V E d ≤ 252 / 100) (b6 : y6Fan d ≤ 252 / 100)
    (b8 : y8Fan V E d ≤ 252 / 100) (b2 : yeFan ((fFan V E)^[2] d) ≤ 252 / 100)
    (b9 : 252 / 100 ≤ y9Fan V E d ∧ y9Fan V E d ≤ Flyspeck.sqrt8) :
    616 / 1000 ≤ tauFan V E ((hypermapOfFan V E).face d) :=
  (ineq_tau5_pro_tauVEF hpro h hd h5 b5 b6 b8 b2 b9).trans (le_abs_self _)

/-- The darts of a face with four darts, by the bounds on their lengths. -/
theorem lp_quad_edges (h : lpFan V E) (hd : d ∈ dartsOfHyp E V)
    (h4 : ((hypermapOfFan V E).face d).ncard = 4) {P : Space × Space → Prop} (p6 : P d)
    (p9 : P (fFan V E d)) (p8 : P (fInvFan V E (fInvFan V E d))) (p5 : P (fInvFan V E d)) :
    ∀ p ∈ (hypermapOfFan V E).face d, P p := by
  obtain ⟨v, w⟩ := d
  obtain ⟨c, u, -, -, -, ⟨f0, f1, f2, f3⟩, ⟨i0, i1, -, -⟩⟩ := quad_struct h hd h4
  rw [quad_face_eq f0 f1 f2 f3]
  rw [f0] at p9
  rw [i0, i1] at p8
  rw [i0] at p5
  rintro p (rfl | rfl | rfl | rfl)
  · exact p6
  · exact p9
  · exact p8
  · exact p5

/-- `ineq_tau4_pro_tauVEF_aux`. -/
theorem ineq_tau4_pro_tauVEF_aux (hpro : JEJTVGB_quad_pro_concl) (h : lpFan V E)
    (hd : d ∈ dartsOfHyp E V) (h4 : ((hypermapOfFan V E).face d).ncard = 4)
    (b5 : y5Fan V E d ≤ 252 / 100) (b8 : y8Fan V E d ≤ 252 / 100)
    (b9 : y9Fan V E d ≤ 252 / 100)
    (b6 : 252 / 100 ≤ y6Fan d ∧ y6Fan d ≤ Flyspeck.sqrt8)
    (d1 : Flyspeck.sqrt8 ≤ y4'Fan V E d) (d2 : Flyspeck.sqrt8 ≤ y4'Fan V E (fFan V E d)) :
    477 / 1000 ≤ tauVEF V E ((hypermapOfFan V E).face d) := by
  obtain ⟨hconv, hpack, hsub, hcard, htau⟩ := lp_face_local h hd (by omega)
  have key := hpro _ _ _ ⟨hconv, hpack, hsub, hcard.trans h4, quad_diag' h hd h4 d1 d2,
    local_pro' h hd (p0 := d) (mem_orbitMap.2 ⟨0, rfl⟩)
      (lp_quad_edges h hd h4 (P := fun p => p ≠ d → yeFan p ≤ 252 / 100)
        (fun hne => absurd rfl hne) (fun _ => b9) (fun _ => b8) (fun _ => b5)) b6⟩
  rw [htau]
  norm_num at key ⊢
  exact key

/-- `ineq_tau4_pro_tauVEF`. -/
theorem ineq_tau4_pro_tauVEF (hpro : JEJTVGB_quad_pro_concl) (h : lpFan V E)
    (hd : d ∈ dartsOfHyp E V) (h4 : ((hypermapOfFan V E).face d).ncard = 4)
    (b5 : y5Fan V E d ≤ 252 / 100) (b6 : y6Fan d ≤ 252 / 100)
    (b8 : y8Fan V E d ≤ 252 / 100)
    (b9 : 252 / 100 ≤ y9Fan V E d ∧ y9Fan V E d ≤ Flyspeck.sqrt8)
    (d1 : Flyspeck.sqrt8 ≤ y4'Fan V E d) (d2 : Flyspeck.sqrt8 ≤ y4'Fan V E (fFan V E d)) :
    477 / 1000 ≤ tauVEF V E ((hypermapOfFan V E).face d) := by
  obtain ⟨hconv, hpack, hsub, hcard, htau⟩ := lp_face_local h hd (by omega)
  have key := hpro _ _ _ ⟨hconv, hpack, hsub, hcard.trans h4, quad_diag' h hd h4 d1 d2,
    local_pro' h hd (p0 := fFan V E d) (mem_orbitMap.2 ⟨1, rfl⟩)
      (lp_quad_edges h hd h4 (P := fun p => p ≠ fFan V E d → yeFan p ≤ 252 / 100)
        (fun _ => b6) (fun hne => absurd rfl hne) (fun _ => b8) (fun _ => b5)) b9⟩
  rw [htau]
  norm_num at key ⊢
  exact key

/-- `ineq_tau4_pro`. -/
theorem ineq_tau4_pro (hpro : JEJTVGB_quad_pro_concl) (h : lpFan V E)
    (hd : d ∈ dartsOfHyp E V) (h4 : ((hypermapOfFan V E).face d).ncard = 4)
    (b5 : y5Fan V E d ≤ 252 / 100) (b6 : y6Fan d ≤ 252 / 100)
    (b8 : y8Fan V E d ≤ 252 / 100)
    (b9 : 252 / 100 ≤ y9Fan V E d ∧ y9Fan V E d ≤ Flyspeck.sqrt8)
    (d1 : Flyspeck.sqrt8 ≤ y4'Fan V E d) (d2 : Flyspeck.sqrt8 ≤ y4'Fan V E (fFan V E d)) :
    477 / 1000 ≤ tauFan V E ((hypermapOfFan V E).face d) :=
  (ineq_tau4_pro_tauVEF hpro h hd h4 b5 b6 b8 b9 d1 d2).trans (le_abs_self _)

/-- `ineq_tau4_diag3_tauVEF`. -/
theorem ineq_tau4_diag3_tauVEF (hdiag : JEJTVGB_quad_diag_concl) (h : lpFan V E)
    (hd : d ∈ dartsOfHyp E V) (h4 : ((hypermapOfFan V E).face d).ncard = 4)
    (b5 : y5Fan V E d ≤ 252 / 100) (b6 : y6Fan d ≤ 252 / 100)
    (b8 : y8Fan V E d ≤ 252 / 100) (b9 : y9Fan V E d ≤ 252 / 100)
    (d1 : 3 ≤ y4'Fan V E d) (d2 : 3 ≤ y4'Fan V E (fFan V E d)) :
    467 / 1000 ≤ tauVEF V E ((hypermapOfFan V E).face d) := by
  obtain ⟨hconv, hpack, hsub, hcard, htau⟩ := lp_face_local h hd (by omega)
  have key := hdiag _ _ _ ⟨hconv, hpack, hsub, hcard.trans h4, quad_diag' h hd h4 d1 d2,
    local_std' h hd (lp_quad_edges h hd h4 (P := fun p => yeFan p ≤ 252 / 100) b6 b9 b8 b5)⟩
  rw [htau]
  norm_num at key ⊢
  exact key

/-- `ineq_tau4_diag3`. -/
theorem ineq_tau4_diag3 (hdiag : JEJTVGB_quad_diag_concl) (h : lpFan V E)
    (hd : d ∈ dartsOfHyp E V) (h4 : ((hypermapOfFan V E).face d).ncard = 4)
    (b5 : y5Fan V E d ≤ 252 / 100) (b6 : y6Fan d ≤ 252 / 100)
    (b8 : y8Fan V E d ≤ 252 / 100) (b9 : y9Fan V E d ≤ 252 / 100)
    (d1 : 3 ≤ y4'Fan V E d) (d2 : 3 ≤ y4'Fan V E (fFan V E d)) :
    467 / 1000 ≤ tauFan V E ((hypermapOfFan V E).face d) :=
  (ineq_tau4_diag3_tauVEF hdiag h hd h4 b5 b6 b8 b9 d1 d2).trans (le_abs_self _)

/-- `ineq_tau4_diag3_std`. -/
theorem ineq_tau4_diag3_std (hdiag : JEJTVGB_quad_diag_concl) (h : lpFan V (ESTD V))
    (hd : d ∈ dartsOfHyp (ESTD V) V) (h4 : ((hypermapOfFan V (ESTD V)).face d).ncard = 4)
    (d1 : 3 ≤ y4'Fan V (ESTD V) d) (d2 : 3 ≤ y4'Fan V (ESTD V) (fFan V (ESTD V) d)) :
    467 / 1000 ≤ tauFan V (ESTD V) ((hypermapOfFan V (ESTD V)).face d) := by
  obtain ⟨b5, b6, b8, b9⟩ := dart4_std_bounds h hd
  exact ineq_tau4_diag3 hdiag h hd h4 b5 b6 b8 b9 d1 d2

end dart

end Kepler.Sample
