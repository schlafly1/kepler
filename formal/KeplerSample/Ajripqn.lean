/-
The first half of the main statement, stage 15: two cells that meet in a set that is not null
are the same cell (`packing/AJRIPQN.hl`).

* `plane_eq`: the plane of the points at equal distances from `u` and `w` determines `w`;
* `barV_not_mem`: the points of a list of `barV V 3` are different;
* `last_eq`: a list with a small circumradius is determined by its Voronoi face and its first
  points;
* `mcell_eq_of_faces`: two lists of `barV V 3` with the same first point and the same Voronoi
  faces have the same cells;
* `AJRIPQN`: if `mcell i V ul ∩ mcell j V vl` is not a null set, for `i, j ≤ 4`, then `i = j` and
  the cells are equal.
The proofs are not Flyspeck's.
-/
import KeplerSample.Ajripqn1

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

theorem null_of_dm {s : Set Space} (h : dm s ≤ 2) : volume s = 0 := by
  have hne' : affineSpan ℝ s ≠ ⊤ := by
    intro htop
    have : dm s = 3 := by
      unfold dm
      rw [← direction_affineSpan, htop, AffineSubspace.direction_top, finrank_top]
      simp [Space]
    omega
  exact measure_mono_null (subset_affineSpan ℝ _) (Measure.addHaar_affineSubspace volume _ hne')

/-- The plane of the points at equal distances from `u` and `w` determines `w`. -/
theorem plane_eq {u w w' : Space} (hw : u ≠ w) (hw' : u ≠ w')
    (H : ∀ x, bis u w x = 0 → bis u w' x = 0) : w = w' := by
  have hE : 0 < ‖w - u‖ := norm_pos_iff.2 (sub_ne_zero.2 hw.symm)
  have hE2 : 0 < ‖w - u‖ ^ 2 := pow_pos hE 2
  obtain ⟨x1, hx1⟩ : ∃ x1, x1 = u + (1 / 2 : ℝ) • (w - u) := ⟨_, rfl⟩
  have b1 : bis u w x1 = 0 := by
    rw [bis_eq_zero_iff, dist_eq_norm, dist_eq_norm, hx1, add_sub_cancel_left,
      show u + (1 / 2 : ℝ) • (w - u) - w = (-(1 / 2 : ℝ)) • (w - u) by module, norm_smul,
      norm_smul]
    norm_num
  have b1' := H x1 b1
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = inner ℝ (w - u) (w' - u) / ‖w - u‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = (w' - u) - c • (w - u) := ⟨_, rfl⟩
  have hen : inner ℝ (w - u) n = 0 := by
    rw [hn, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hc,
      div_mul_cancel₀ _ hE2.ne', sub_self]
  have b2 : bis u w (x1 + n) = 0 := by
    have := bis_sub u w (x1 + n) x1
    rw [add_sub_cancel_left, hen, b1] at this
    linarith
  have b2' := H _ b2
  have hfn : inner ℝ (w' - u) n = 0 := by
    have := bis_sub u w' (x1 + n) x1
    rw [add_sub_cancel_left, b2', b1'] at this
    linarith
  have hnn : inner ℝ n n = 0 := by
    have e : inner ℝ n n = inner ℝ (w' - u) n - c * inner ℝ (w - u) n := by
      nth_rewrite 1 [hn]
      rw [inner_sub_left, real_inner_smul_left]
    rw [e, hfn, hen]; ring
  have hn0 : n = 0 := inner_self_eq_zero.1 hnn
  have hf : w' - u = c • (w - u) := by
    rw [hn0] at hn
    exact sub_eq_zero.1 hn.symm
  rw [bis_eq_zero_iff, dist_eq_norm, dist_eq_norm, hx1, add_sub_cancel_left,
    show u + (1 / 2 : ℝ) • (w - u) - w' = (1 / 2 : ℝ) • (w - u) - (w' - u) by abel, hf,
    ← sub_smul, norm_smul, norm_smul] at b1'
  have h3 : ‖(1 / 2 : ℝ)‖ = ‖(1 / 2 : ℝ) - c‖ := mul_right_cancel₀ hE.ne' b1'
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h3
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.1 h3.symm with h | h
  · exfalso
    have hc0 : c = 0 := by linarith
    rw [hc0, zero_smul] at hf
    exact hw' (sub_eq_zero.1 hf).symm
  · have hc1 : c = 1 := by linarith
    rw [hc1, one_smul] at hf
    exact (sub_left_injective hf).symm

/-- The points of a list of `barV V 3` are different. -/
theorem barV_not_mem {V : Set Space} {u0 u1 u2 u3 : Space} (hb : BarV V 3 [u0, u1, u2, u3]) :
    u2 ∉ [u0, u1] ∧ u3 ∉ [u0, u1, u2] := by
  obtain ⟨-, -, -, -, -, -, -, d1, d2, d3⟩ := tower hb
  constructor
  · intro h
    have e : voronoiList V [u0, u1, u2] = voronoiList V [u0, u1] :=
      voronoiList_congr V fun v => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at h ⊢
        rcases h with rfl | rfl <;> tauto
    rw [e] at d2
    omega
  · intro h
    have e : voronoiList V [u0, u1, u2, u3] = voronoiList V [u0, u1, u2] :=
      voronoiList_congr V fun v => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at h ⊢
        rcases h with rfl | rfl | rfl <;> tauto
    rw [e] at d3
    omega

/-- A list with a small circumradius is determined by its Voronoi face and its first points. -/
theorem last_eq {V : Set Space} (hP : Packing V) {k : ℕ} {l : List Space} {a b : Space}
    (hb : BarV V k (l ++ [a])) (hh : hl (l ++ [a]) < √2) (hne : l ≠ []) (hbV : b ∈ V)
    (hbl : b ∉ l) (hsub : ∀ v ∈ l ++ [b], v ∈ V)
    (hface : voronoiList V (l ++ [a]) = voronoiList V (l ++ [b])) : b = a := by
  obtain ⟨c, R, hc, h0, hR⟩ := hb.isCC hh
  have hcm := (voronoi_span hP hb.ne_nil (fun v hv => hb.subset hv) hc h0 hR).1
  rw [hface] at hcm
  obtain ⟨u0, hu0⟩ := List.exists_mem_of_ne_nil l hne
  have q := equidist_of_mem_voronoiList (V := V) (vl := l ++ [b]) (fun v hv => hsub v hv) hcm
    (u0 := u0) (List.mem_append_left _ hu0) b (by simp)
  rw [hc.2 u0 (List.mem_append_left _ hu0)] at q
  by_contra hba
  have hnot : b ∉ {v | v ∈ l ++ [a]} := by
    intro h
    rcases List.mem_append.1 h with h | h
    · exact hbl h
    · exact hba (List.mem_singleton.1 h)
  have hfar := far_of_not_mem hP (S := {v | v ∈ l ++ [a]}) (fun v hv => hb.subset hv)
    (List.finite_toSet _) hc hR hbV hnot
  rw [dist_comm, q] at hfar
  linarith

set_option maxHeartbeats 1600000 in
/-- Two lists of `barV V 3` with the same first point and the same Voronoi faces have the same
cells. -/
theorem mcell_eq_of_faces {V : Set Space} (hP : Packing V) {u0 u1 u2 u3 v1 v2 v3 : Space}
    (hu : BarV V 3 [u0, u1, u2, u3]) (hv : BarV V 3 [u0, v1, v2, v3])
    (h1 : voronoiList V [u0, u1] = voronoiList V [u0, v1])
    (h2 : voronoiList V [u0, u1, u2] = voronoiList V [u0, v1, v2])
    (h3 : voronoiList V [u0, u1, u2, u3] = voronoiList V [u0, v1, v2, v3]) :
    ∀ k, mcell k V [u0, u1, u2, u3] = mcell k V [u0, v1, v2, v3] := by
  have hVu : ∀ v ∈ [u0, u1, u2, u3], v ∈ V := fun v h => hu.subset h
  have hVv : ∀ v ∈ [u0, v1, v2, v3], v ∈ V := fun v h => hv.subset h
  -- the second point
  have e1 : u1 = v1 := by
    refine plane_eq (barV_ne hP hu) (barV_ne hP hv) ?_
    by_contra hcon
    push Not at hcon
    obtain ⟨y1, hy1, hy1'⟩ := hcon
    obtain ⟨-, m1, -, -, -, -, -, d1, -, -⟩ := tower hu
    have eu1 : voronoiList V [u0, u1] = voronoiList V [u0] ∩ {x | bis u0 u1 x = 0} :=
      vl_split (tl := []) (fun v h => hVu v (by simp at h ⊢; tauto))
    have ev1 : voronoiList V [u0, v1] = voronoiList V [u0] ∩ {x | bis u0 v1 x = 0} :=
      vl_split (tl := []) (fun v h => hVv v (by simp at h ⊢; tauto))
    have hsub : voronoiList V [u0, u1] ⊆ {x | bis u0 u1 x = 0} := fun x hx => by
      rw [eu1] at hx; exact hx.2
    have hz : ∀ x ∈ voronoiList V [u0, u1], bis u0 v1 x = 0 := fun x hx => by
      rw [h1, ev1] at hx; exact hx.2
    have := dm_inter_lt (u := u0) (w := v1) (G := {x | bis u0 u1 x = 0}) (y1 := y1)
      (y2 := om1 V u0 u1) hy1 (hsub m1) hy1' (hz _ m1) hsub hz
    have h2' := dm_hyperplane (barV_ne hP hu) (s := {x | bis u0 u1 x = 0}) (fun x hx => hx)
    omega
  subst e1
  have e2 : om2 V u0 u1 v2 = om2 V u0 u1 u2 := by unfold om2; rw [h2]
  have e3 : om3 V u0 u1 v2 v3 = om3 V u0 u1 u2 u3 := by unfold om3; rw [← h3, e2]
  have hrog : rogers V [u0, u1, v2, v3] = rogers V [u0, u1, u2, u3] := by
    rw [rogers_explicit, rogers_explicit, e2, e3]
  have hb2 : BarV V 2 [u0, u1, u2] := hu.of_prefix ⟨[u3], rfl⟩ rfl
  have hb2' : BarV V 2 [u0, u1, v2] := hv.of_prefix ⟨[v3], rfl⟩ rfl
  have hA : hl [u0, u1, u2] < √2 → v2 = u2 := fun hh =>
    last_eq hP (l := [u0, u1]) (a := u2) (b := v2) hb2 hh (by simp) (hVv v2 (by simp))
      (barV_not_mem hv).1 (fun v h => hVv v (by simp at h ⊢; tauto)) h2
  have hA' : hl [u0, u1, v2] < √2 → u2 = v2 := fun hh =>
    last_eq hP (l := [u0, u1]) (a := v2) (b := u2) hb2' hh (by simp) (hVu u2 (by simp))
      (barV_not_mem hu).1 (fun v h => hVu v (by simp at h ⊢; tauto)) h2.symm
  have ht2 : ∀ a b c d : Space, truncateSimplex 2 [a, b, c, d] = [a, b, c] := fun a b c d => by
    rw [truncateSimplex_eq_take (by simp)]; rfl
  have ht3 : ∀ a b c d : Space, truncateSimplex 3 [a, b, c, d] = [a, b, c, d] :=
    fun a b c d => by rw [truncateSimplex_eq_take (by simp)]; rfl
  have ht1 : ∀ a b c d : Space, truncateSimplex 1 [a, b, c, d] = [a, b] := fun a b c d => by
    rw [truncateSimplex_eq_take (by simp)]; rfl
  have hBA : hl [u0, u1, u2, u3] < √2 → hl [u0, u1, u2] < √2 := fun hh => by
    have := XNHPWAB4 V _ 3 hP hu hh 2 3 (by norm_num) le_rfl
    rw [ht2, ht3] at this
    exact this.trans hh
  have hBA' : hl [u0, u1, v2, v3] < √2 → hl [u0, u1, v2] < √2 := fun hh => by
    have := XNHPWAB4 V _ 3 hP hv hh 2 3 (by norm_num) le_rfl
    rw [ht2, ht3] at this
    exact this.trans hh
  -- lists with a small circumradius are equal
  by_cases hB : hl [u0, u1, u2, u3] < √2
  · have e := hA (hBA hB)
    subst e
    have e' := last_eq hP (l := [u0, u1, v2]) (a := u3) (b := v3) hu hB (by simp)
      (hVv v3 (by simp)) (barV_not_mem hv).2 hVv h3
    subst e'
    intro k; rfl
  by_cases hB' : hl [u0, u1, v2, v3] < √2
  · have e := hA' (hBA' hB')
    subst e
    have e' := last_eq hP (l := [u0, u1, u2]) (a := v3) (b := u3) hv hB' (by simp)
      (hVu u3 (by simp)) (barV_not_mem hu).2 hVu h3.symm
    subst e'
    intro k; rfl
  -- the cells
  have em : mxi V [u0, u1, v2, v3] = mxi V [u0, u1, u2, u3] := by
    rw [mxi_explicit, mxi_explicit, e2, e3]
    by_cases hh : hl [u0, u1, u2] < √2
    · have e := hA hh
      subst e
      rfl
    · have hh' : ¬ hl [u0, u1, v2] < √2 := fun h => by
        have e := hA' h
        subst e
        exact hh h
      rw [if_pos (not_lt.1 hh), if_pos (not_lt.1 hh')]
  have c0 : mcell0 V [u0, u1, v2, v3] = mcell0 V [u0, u1, u2, u3] := by
    unfold mcell0
    rw [hrog]
    rfl
  have c1 : mcell1 V [u0, u1, v2, v3] = mcell1 V [u0, u1, u2, u3] := by
    unfold mcell1
    rw [if_pos (not_lt.1 hB'), if_pos (not_lt.1 hB), hrog, ht1, ht1]
    rfl
  have c2 : mcell2 V [u0, u1, v2, v3] = mcell2 V [u0, u1, u2, u3] := by
    rw [mcell2_explicit, mcell2_explicit, em, e3]
    by_cases hc : hl [u0, u1] < √2
    · rw [if_pos ⟨hc, not_lt.1 hB'⟩, if_pos ⟨hc, not_lt.1 hB⟩]
    · rw [if_neg (fun h => hc h.1), if_neg (fun h => hc h.1)]
  have c3 : mcell3 V [u0, u1, v2, v3] = mcell3 V [u0, u1, u2, u3] := by
    rw [mcell3_explicit, mcell3_explicit, em]
    by_cases hh : hl [u0, u1, u2] < √2
    · have e := hA hh
      subst e
      rw [if_pos ⟨hh, not_lt.1 hB'⟩, if_pos ⟨hh, not_lt.1 hB⟩]
    · have hh' : ¬ hl [u0, u1, v2] < √2 := fun h => by
        have e := hA' h
        subst e
        exact hh h
      rw [if_neg (fun h => hh' h.1), if_neg (fun h => hh h.1)]
  have c4 : mcell4 V [u0, u1, v2, v3] = mcell4 V [u0, u1, u2, u3] := by
    unfold mcell4
    rw [if_neg hB', if_neg hB]
  intro k
  unfold mcell
  rw [c0, c1, c2, c3, c4]

set_option maxHeartbeats 1600000 in
/-- Lemma [AJRIPQN]: two cells that meet in a set that is not null are the same cell. -/
theorem AJRIPQN {V : Set Space} (hP : Packing V) {ul vl : List Space} (hu : BarV V 3 ul)
    (hv : BarV V 3 vl) {i j : ℕ} (hi : i ≤ 4) (hj : j ≤ 4)
    (hnn : ¬ NullSet (mcell i V ul ∩ mcell j V vl)) :
    i = j ∧ mcell i V ul = mcell j V vl := by
  classical
  have hPs : {l : List Space | l.Perm ul ∧ BarV V 3 l ∧ mcell i V l = mcell i V ul} ⊆
      {l | l ∈ ul.permutations} := fun l hl => List.mem_permutations.2 hl.1
  have hPc : {l : List Space | l.Perm ul ∧ BarV V 3 l ∧ mcell i V l = mcell i V ul}.Countable :=
    ((List.finite_toSet ul.permutations).subset hPs).countable
  have hQs : {l : List Space | l.Perm vl ∧ BarV V 3 l ∧ mcell j V l = mcell j V vl} ⊆
      {l | l ∈ vl.permutations} := fun l hl => List.mem_permutations.2 hl.1
  have hQc : {l : List Space | l.Perm vl ∧ BarV V 3 l ∧ mcell j V l = mcell j V vl}.Countable :=
    ((List.finite_toSet vl.permutations).subset hQs).countable
  have hcover : mcell i V ul ∩ mcell j V vl ⊆
      ⋃ l ∈ {l : List Space | l.Perm ul ∧ BarV V 3 l ∧ mcell i V l = mcell i V ul},
        ⋃ l' ∈ {l : List Space | l.Perm vl ∧ BarV V 3 l ∧ mcell j V l = mcell j V vl},
          (rogers V l ∩ rogers V l') ∩ (mcell i V ul ∩ mcell j V vl) := by
    rintro x ⟨hx, hx'⟩
    obtain ⟨l, hpl, hbl, hel, hxl, -⟩ := mcell_sub_rogers hP hu hi hx
    obtain ⟨l', hpl', hbl', hel', hxl', -⟩ := mcell_sub_rogers hP hv hj hx'
    simp only [mem_iUnion, mem_setOf_eq, exists_prop]
    exact ⟨l, ⟨hpl, hbl, hel⟩, l', ⟨hpl', hbl', hel'⟩, ⟨hxl, hxl'⟩, hx, hx'⟩
  obtain ⟨l, hl, l', hl', hT⟩ :
      ∃ l ∈ {l : List Space | l.Perm ul ∧ BarV V 3 l ∧ mcell i V l = mcell i V ul},
        ∃ l' ∈ {l : List Space | l.Perm vl ∧ BarV V 3 l ∧ mcell j V l = mcell j V vl},
          volume ((rogers V l ∩ rogers V l') ∩ (mcell i V ul ∩ mcell j V vl)) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hnn
    exact measure_mono_null hcover ((measure_biUnion_null_iff hPc).2 fun l hl =>
      (measure_biUnion_null_iff hQc).2 fun l' hl' => hcon l hl l' hl')
  obtain ⟨-, hbl, hel⟩ := hl
  obtain ⟨-, hbl', hel'⟩ := hl'
  obtain ⟨u0, u1, u2, u3, rfl⟩ := Marchal1.BARV_3_EXPLICIT V l hbl
  obtain ⟨v0, v1, v2, v3, rfl⟩ := Marchal1.BARV_3_EXPLICIT V l' hbl'
  have hfaces : u0 = v0 ∧ voronoiList V [u0, u1] = voronoiList V [v0, v1] ∧
      voronoiList V [u0, u1, u2] = voronoiList V [v0, v1, v2] ∧
      voronoiList V [u0, u1, u2, u3] = voronoiList V [v0, v1, v2, v3] := by
    by_contra hf
    exact hT (measure_mono_null inter_subset_left (null_of_dm (DUUNHOR_faces hbl hbl' hf)))
  obtain ⟨rfl, h1, h2, h3⟩ := hfaces
  have G := mcell_eq_of_faces hP hbl hbl' h1 h2 h3
  obtain ⟨Z, hZ, hZu⟩ := SLTSTLO2 hP hbl
  obtain ⟨p, hp, hpZ⟩ : ∃ p, p ∈ (rogers V [u0, u1, u2, u3] ∩ rogers V [u0, v1, v2, v3]) ∩
      (mcell i V ul ∩ mcell j V vl) ∧ p ∉ Z := by
    by_contra hcon
    push Not at hcon
    exact hT (measure_mono_null (fun p hp => hcon p hp) hZ)
  have hpi : p ∈ mcell i V [u0, u1, u2, u3] := by rw [hel]; exact hp.2.1
  have hpj : p ∈ mcell j V [u0, u1, u2, u3] := by rw [G j, hel']; exact hp.2.2
  have hij : i = j := (hZu p ⟨hp.1.1, hpZ⟩).unique ⟨hi, hpi⟩ ⟨hj, hpj⟩
  refine ⟨hij, ?_⟩
  subst hij
  rw [← hel, ← hel', G i]

end Kepler.Sample
