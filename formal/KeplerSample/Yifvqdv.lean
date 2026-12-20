/-
The first half of the main statement, stage 14: rearrangements of a list with a small
circumradius (`packing/YIFVQDV.hl`).

A rearrangement `left_action_list p ul` of a list is here a list `vl` with `vl.Perm ul`.

* `near_cc`, `voronoi_span`, `voronoi_dm`: when the circumradius of the points of a list of a
  packing is less than `√2`, the Voronoi cell of the list is, near the circumcenter, the set of
  the points at equal distances from the points of the list; its dimension is `3` minus the
  dimension of the list;
* `BarV.dm_eq`, `BarV.nodup`: the points of a list of `barV V k` with `hl ul < √2` are affinely
  independent;
* `barV_of_sub`: a list without repetition of points of such a list is in `barV`, and has a
  small circumradius;
* `YIFVQDV`: a rearrangement of such a list is in `barV V k`, with the same `hl` and the same
  `omega_list`.
The proofs are not Flyspeck's.
-/
import KeplerSample.Sltstlo2

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

theorem mem_voronoiList' {V : Set Space} {l : List Space} {x : Space} :
    x ∈ voronoiList V l ↔ ∀ v ∈ l, ∀ w ∈ V, dist x v ≤ dist x w := by
  simp only [voronoiList, voronoiSet, voronoiClosed, mem_iInter, mem_setOf_eq]

/-- Near the circumcenter, the points at equal distances from the points of the list are in the
Voronoi cell of the list. -/
theorem near_cc {V : Set Space} (hP : Packing V) {l : List Space} (hsub : ∀ v ∈ l, v ∈ V)
    {c : Space} {R : ℝ} (hc : IsCC {v | v ∈ l} c R) (hR : R ^ 2 < 2) {d : Space}
    (hd : d ∈ (vectorSpan ℝ {v | v ∈ l})ᗮ) (hdn : ‖d‖ ≤ (√2 - R) / 2) :
    c + d ∈ voronoiList V l := by
  rw [mem_voronoiList']
  intro v hv w hw
  have hsq : ∀ u ∈ l, dist (c + d) u ^ 2 = ‖d‖ ^ 2 + R ^ 2 := by
    intro u hu
    have hK : c - u ∈ vectorSpan ℝ {v | v ∈ l} := hc.sub_mem (subset_affineSpan ℝ _ hu)
    have h0 : inner ℝ d (c - u) = 0 := Submodule.inner_left_of_mem_orthogonal hK hd
    rw [dist_eq_norm, show c + d - u = d + (c - u) by abel, norm_add_sq_real, h0,
      ← dist_eq_norm, hc.2 u hu]
    ring
  by_cases hwl : w ∈ l
  · have := (hsq v hv).trans (hsq w hwl).symm
    exact ((sq_eq_sq₀ dist_nonneg dist_nonneg).1 this).le
  · have hfar := far_of_not_mem hP (S := {v | v ∈ l}) (fun u hu => hsub u hu)
      (List.finite_toSet l) hc hR hw hwl
    have h2 : √2 ≤ dist w c :=
      (Real.sqrt_le_sqrt (by linarith : (2 : ℝ) ≤ dist w c ^ 2)).trans_eq
        (Real.sqrt_sq dist_nonneg)
    have h3 : dist (c + d) c = ‖d‖ := by rw [dist_eq_norm, add_sub_cancel_left]
    have h4 := dist_triangle (c + d) c v
    have h5 := dist_triangle w (c + d) c
    rw [hc.2 v hv, h3] at h4
    rw [h3, dist_comm w (c + d)] at h5
    linarith

theorem voronoi_span {V : Set Space} (hP : Packing V) {l : List Space} (hne : l ≠ [])
    (hsub : ∀ v ∈ l, v ∈ V) {c : Space} {R : ℝ} (hc : IsCC {v | v ∈ l} c R) (hR0 : 0 ≤ R)
    (hR : R ^ 2 < 2) :
    c ∈ voronoiList V l ∧
      vectorSpan ℝ (voronoiList V l) = (vectorSpan ℝ {v | v ∈ l})ᗮ := by
  have h2 : (0 : ℝ) < (√2 - R) / 2 := by
    have : R < √2 := (Real.lt_sqrt hR0).2 hR
    linarith
  have hcm : c ∈ voronoiList V l := by
    have := near_cc hP hsub hc hR (d := 0) (Submodule.zero_mem _)
      (by rw [norm_zero]; exact h2.le)
    rwa [add_zero] at this
  refine ⟨hcm, le_antisymm ?_ ?_⟩
  · rw [vectorSpan_def]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨u0, hu0⟩ := List.exists_mem_of_ne_nil l hne
    have ex := equidist_of_mem_voronoiList (fun v hv => hsub v hv) hx hu0
    have ey := equidist_of_mem_voronoiList (fun v hv => hsub v hv) hy hu0
    rw [SetLike.mem_coe, Submodule.mem_orthogonal]
    intro k hk
    have := inner_vectorSpan_eq_zero ex ey k hk
    rw [real_inner_comm] at this
    exact this
  · intro d hd
    by_cases hd0 : d = 0
    · rw [hd0]; exact Submodule.zero_mem _
    have hn : 0 < ‖d‖ := norm_pos_iff.2 hd0
    have hn' : ‖d‖ ≠ 0 := hn.ne'
    have hδ : (√2 - R) / 2 ≠ 0 := h2.ne'
    have hmem := near_cc hP hsub hc hR (d := ((√2 - R) / 2 / ‖d‖) • d)
      (Submodule.smul_mem _ _ hd)
      (le_of_eq (by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg h2.le hn.le), div_mul_cancel₀ _ hn']))
    have hv : (c + ((√2 - R) / 2 / ‖d‖) • d) -ᵥ c ∈ vectorSpan ℝ (voronoiList V l) :=
      vsub_mem_vectorSpan ℝ hmem hcm
    rw [vsub_eq_sub, add_sub_cancel_left] at hv
    have := Submodule.smul_mem _ (‖d‖ / ((√2 - R) / 2)) hv
    rwa [smul_smul, show ‖d‖ / ((√2 - R) / 2) * ((√2 - R) / 2 / ‖d‖) = 1 by
        rw [div_mul_div_comm, mul_comm]; exact div_self (mul_ne_zero hδ hn'),
      one_smul] at this

theorem voronoi_dm {V : Set Space} (hP : Packing V) {l : List Space} (hne : l ≠ [])
    (hsub : ∀ v ∈ l, v ∈ V) {c : Space} {R : ℝ} (hc : IsCC {v | v ∈ l} c R) (hR0 : 0 ≤ R)
    (hR : R ^ 2 < 2) : dm (voronoiList V l) + dm {v | v ∈ l} = 3 := by
  obtain ⟨-, hs⟩ := voronoi_span hP hne hsub hc hR0 hR
  unfold dm
  rw [hs]
  have := Submodule.finrank_add_finrank_orthogonal (vectorSpan ℝ {v : Space | v ∈ l})
  have h3 : Module.finrank ℝ Space = 3 := by simp [Space]
  omega

/-! ### Counting dimensions -/

theorem dm_union_le (s : Set Space) (t : Finset Space) : dm (s ∪ ↑t) ≤ dm s + t.card := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.coe_insert, union_insert, Finset.card_insert_of_notMem ha]
    have := dm_insert_le a (s ∪ ↑t)
    omega

theorem dm_finset_le {t : Finset Space} (ht : t.Nonempty) :
    dm (↑t : Set Space) + 1 ≤ t.card := by
  classical
  obtain ⟨a, ha⟩ := ht
  have h := dm_union_le {a} (t.erase a)
  rw [Finset.coe_erase, singleton_union, insert_sdiff_singleton,
    insert_eq_of_mem (Finset.mem_coe.2 ha), dm_singleton, Finset.card_erase_of_mem ha] at h
  have := Finset.card_pos.2 ⟨a, ha⟩
  omega

/-! ### Lists with a small circumradius -/

/-- The circumcenter of a list of `barV V k` with `hl ul < √2`. -/
theorem BarV.isCC {V : Set Space} {k : ℕ} {ul : List Space} (hb : BarV V k ul)
    (hh : hl ul < √2) : ∃ c R, IsCC {v | v ∈ ul} c R ∧ 0 ≤ R ∧ R ^ 2 < 2 := by
  obtain ⟨c, R, hc⟩ := isCC_take hb (le_refl k)
  obtain ⟨h0, h2⟩ := small hb hh le_rfl hc
  rw [take_full hb] at hc
  exact ⟨c, R, hc, h0, h2⟩

theorem BarV.ne_nil {V : Set Space} {k : ℕ} {ul : List Space} (hb : BarV V k ul) : ul ≠ [] := by
  rintro rfl
  have := hb.1
  simp at this

/-- The points of a list of `barV V k` with `hl ul < √2` are affinely independent. -/
theorem BarV.dm_eq {V : Set Space} (hP : Packing V) {k : ℕ} {ul : List Space}
    (hb : BarV V k ul) (hh : hl ul < √2) : dm {v | v ∈ ul} = k := by
  obtain ⟨c, R, hc, h0, h2⟩ := hb.isCC hh
  have h1 := voronoi_dm hP hb.ne_nil (fun v hv => hb.subset hv) hc h0 h2
  have h3 := (hb.2 ul List.prefix_rfl (by rw [hb.1]; omega)).dims.2
  rw [hb.1] at h3
  omega

theorem BarV.nodup {V : Set Space} (hP : Packing V) {k : ℕ} {ul : List Space}
    (hb : BarV V k ul) (hh : hl ul < √2) : ul.Nodup := by
  classical
  have h1 := hb.dm_eq hP hh
  have hne : ul.toFinset.Nonempty := by
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil ul hb.ne_nil
    exact ⟨u, List.mem_toFinset.2 hu⟩
  have h2 := dm_finset_le hne
  rw [List.coe_toFinset, h1, List.card_toFinset] at h2
  have h3 := (List.dedup_sublist ul).length_le
  rw [hb.1] at h3
  have h4 : ul.dedup = ul := (List.dedup_sublist ul).eq_of_length (by rw [hb.1]; omega)
  rw [← h4]
  exact List.nodup_dedup ul

/-- A list without repetition of points of a list of `barV V k` with `hl ul < √2`. -/
theorem nondg_of_sub {V : Set Space} (hP : Packing V) {k : ℕ} {ul : List Space}
    (hb : BarV V k ul) (hh : hl ul < √2) {wl : List Space} (hne : wl ≠ [])
    (hsub : ∀ v ∈ wl, v ∈ ul) (hnd : wl.Nodup) : VoronoiNondg V wl ∧ hl wl < √2 := by
  classical
  obtain ⟨C, R0, hC, h0, h2⟩ := hb.isCC hh
  obtain ⟨u0, hu0⟩ := List.exists_mem_of_ne_nil wl hne
  obtain ⟨c, R, hc⟩ := exists_isCC (S := {v | v ∈ wl}) hu0 (y := C) (ρ := R0)
    (fun w hw => hC.2 w (hsub w hw))
  have hR0 : 0 ≤ R := hc.nonneg ⟨u0, hu0⟩
  have hsq := hc.sq_eq_of_subset hC (fun v hv => hsub v hv) ⟨u0, hu0⟩
  have hR : R ^ 2 < 2 := by nlinarith [sq_nonneg (dist C c)]
  have hV : ∀ v ∈ wl, v ∈ V := fun v hv => hb.subset (hsub v hv)
  obtain ⟨hcm, -⟩ := voronoi_span hP hne hV hc hR0 hR
  have hdm := voronoi_dm hP hne hV hc hR0 hR
  -- the dimension of the list
  have hBA : wl.toFinset ⊆ ul.toFinset := fun v hv =>
    List.mem_toFinset.2 (hsub v (List.mem_toFinset.1 hv))
  have hcB : wl.toFinset.card = wl.length := List.toFinset_card_of_nodup hnd
  have hcA : ul.toFinset.card ≤ k + 1 := by
    have := List.toFinset_card_le ul
    rwa [hb.1] at this
  have hcd := Finset.card_sdiff_add_card_eq_card hBA
  have hup := dm_finset_le (t := wl.toFinset) ⟨u0, List.mem_toFinset.2 hu0⟩
  rw [List.coe_toFinset] at hup
  have hlo := dm_union_le {v | v ∈ wl} (ul.toFinset \ wl.toFinset)
  have hsubset : {v : Space | v ∈ ul} ⊆ {v | v ∈ wl} ∪ ↑(ul.toFinset \ wl.toFinset) := by
    intro v hv
    by_cases hvw : v ∈ wl
    · exact Or.inl hvw
    · refine Or.inr ?_
      rw [Finset.mem_coe, Finset.mem_sdiff, List.mem_toFinset, List.mem_toFinset]
      exact ⟨hv, hvw⟩
  have hmono := dm_mono hsubset
  rw [hb.dm_eq hP hh] at hmono
  have hlen5 := (hb.2 ul List.prefix_rfl (by rw [hb.1]; omega)).1
  rw [hb.1] at hlen5
  refine ⟨⟨by omega, fun v hv => hV v hv, ?_⟩, ?_⟩
  · rw [affDim_of_nonempty ⟨c, hcm⟩]
    have : dm (voronoiList V wl) + wl.length = 4 := by omega
    exact_mod_cast this
  · have : hl wl = R := hc.radV_eq ⟨u0, hu0⟩
    rw [this]
    exact (Real.lt_sqrt hR0).2 hR

/-- A list without repetition of points of a list of `barV V k` with `hl ul < √2` is in
`barV`. -/
theorem barV_of_sub {V : Set Space} (hP : Packing V) {k : ℕ} {ul : List Space}
    (hb : BarV V k ul) (hh : hl ul < √2) {j : ℕ} {wl : List Space} (hlen : wl.length = j + 1)
    (hsub : ∀ v ∈ wl, v ∈ ul) (hnd : wl.Nodup) : BarV V j wl ∧ hl wl < √2 := by
  have hne : wl ≠ [] := by rintro rfl; simp at hlen
  refine ⟨⟨hlen, fun xl hx hpos => ?_⟩, (nondg_of_sub hP hb hh hne hsub hnd).2⟩
  exact (nondg_of_sub hP hb hh (by rintro rfl; simp at hpos)
    (fun v hv => hsub v (hx.subset hv)) (hnd.sublist hx.sublist)).1

/-- Lemma [YIFVQDV]: a rearrangement of a list of `barV V k` with `hl ul < √2`. -/
theorem YIFVQDV {V : Set Space} (hP : Packing V) {k : ℕ} {ul vl : List Space}
    (hb : BarV V k ul) (hh : hl ul < √2) (hp : vl.Perm ul) :
    BarV V k vl ∧ hl vl = hl ul ∧ omegaList V vl = omegaList V ul := by
  have hset : {v : Space | v ∈ vl} = {v | v ∈ ul} := by
    ext v; exact hp.mem_iff
  have hhl : hl vl = hl ul := by
    show radV _ = radV _
    rw [hset]
  obtain ⟨hb', -⟩ := barV_of_sub hP hb hh (wl := vl) (by rw [hp.length_eq, hb.1])
    (fun v hv => hp.subset hv) (hp.nodup_iff.2 (hb.nodup hP hh))
  refine ⟨hb', hhl, ?_⟩
  rw [XNHPWAB1 V vl k hP hb' (by rw [hhl]; exact hh), XNHPWAB1 V ul k hP hb hh, hset]

end Kepler.Sample
