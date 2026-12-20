/-
The first half of the main statement, stage 11: Lemma [DUUNHOR] (`packing/Rogers.hl`): two
Rogers simplices of lists of `barV V 3` that are not equal meet in a coplanar set.

The proof is not Flyspeck's.  A Rogers simplex is a tower of cones
`conv (ω0, conv (ω1, conv (ω2, {ω3})))` over the faces `F1 ⊇ F2 ⊇ F3` of the Voronoi cell.
* `facet_step`: at the first level where the faces of the two lists differ, the two cones with
  the same apex meet in the cone over the intersection of the two faces;
* `cone_step`: at the levels above it, two cones with the same apex over subsets of the same
  face meet in the cone over the intersection (or the apex is in the face).
The dimension `dm s` of a set is the dimension of its affine hull.
-/
import KeplerSample.Gltvhum

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

/-- The dimension of the affine hull of a set (`0` for the empty set). -/
noncomputable abbrev dm (s : Set Space) : ℕ := Module.finrank ℝ (vectorSpan ℝ s)

theorem dm_mono {s t : Set Space} (h : s ⊆ t) : dm s ≤ dm t :=
  Submodule.finrank_mono (vectorSpan_mono ℝ h)

theorem dm_convexHull (s : Set Space) : dm (convexHull ℝ s) = dm s := by
  unfold dm
  rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]

theorem dm_singleton (ω : Space) : dm ({ω} : Set Space) = 0 := by
  unfold dm
  rw [vectorSpan_singleton]
  simp

theorem dm_insert_le (ω : Space) (s : Set Space) : dm (insert ω s) ≤ dm s + 1 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨s0, hs0⟩
  · rw [insert_empty_eq, dm_singleton]; omega
  · unfold dm
    have h1 : vectorSpan ℝ (insert ω s) ≤ vectorSpan ℝ s ⊔ Submodule.span ℝ {ω - s0} := by
      rw [vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert_of_mem ω hs0)]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨x, hx, rfl⟩
      rcases hx with rfl | hx
      · exact Submodule.mem_sup_right (Submodule.subset_span rfl)
      · exact Submodule.mem_sup_left (vsub_mem_vectorSpan ℝ hx hs0)
    have h2 : Module.finrank ℝ (Submodule.span ℝ ({ω - s0} : Set Space)) ≤ 1 :=
      (finrank_span_le_card ({ω - s0} : Set Space)).trans (by simp)
    have h3 := Submodule.finrank_add_le_finrank_add_finrank (vectorSpan ℝ s)
      (Submodule.span ℝ ({ω - s0} : Set Space))
    have h4 := Submodule.finrank_mono h1
    omega

theorem bis_sub (u w a b : Space) : bis u w a - bis u w b = 2 * inner ℝ (w - u) (a - b) := by
  simp only [bis, inner_sub_right]; ring

/-- The points where `bis u w` vanishes, in a set that has a point where it does not: the
dimension is smaller. -/
theorem dm_inter_lt {u w : Space} {G : Set Space} {y1 y2 : Space} (h1 : y1 ∈ G) (h2 : y2 ∈ G)
    (hy1 : bis u w y1 ≠ 0) (hy2 : bis u w y2 = 0) {s : Set Space} (hs : s ⊆ G)
    (hs0 : ∀ x ∈ s, bis u w x = 0) : dm s + 1 ≤ dm G := by
  have hlt : vectorSpan ℝ s < vectorSpan ℝ G := by
    refine lt_of_le_of_ne (vectorSpan_mono ℝ hs) ?_
    intro heq
    have hmem : y1 - y2 ∈ vectorSpan ℝ s := by
      rw [heq]; exact vsub_mem_vectorSpan ℝ h1 h2
    have hker : vectorSpan ℝ s ≤ LinearMap.ker (innerₛₗ ℝ (w - u)) := by
      rw [vectorSpan_def]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨a, ha, b, hb, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      have := bis_sub u w a b
      rw [hs0 a ha, hs0 b hb] at this
      show inner ℝ (w - u) (a - b) = 0
      linarith
    have h0 := hker hmem
    rw [LinearMap.mem_ker] at h0
    have h0' : inner ℝ (w - u) (y1 - y2) = 0 := h0
    have := bis_sub u w y1 y2
    rw [hy2, h0'] at this
    exact hy1 (by linarith)
  exact Submodule.finrank_lt_finrank_of_lt hlt

/-- A set in a plane `bis u w = 0` has dimension at most `2`. -/
theorem dm_hyperplane {u w : Space} (h : u ≠ w) {s : Set Space} (hs : ∀ x ∈ s, bis u w x = 0) :
    dm s ≤ 2 := by
  have hker : vectorSpan ℝ s ≤ LinearMap.ker (innerₛₗ ℝ (w - u)) := by
    rw [vectorSpan_def]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    have := bis_sub u w a b
    rw [hs a ha, hs b hb] at this
    show inner ℝ (w - u) (a - b) = 0
    linarith
  have hlt : LinearMap.ker (innerₛₗ ℝ (w - u)) < (⊤ : Submodule ℝ Space) := by
    refine lt_top_iff_ne_top.2 fun htop => ?_
    have : w - u ∈ LinearMap.ker (innerₛₗ ℝ (w - u)) := by rw [htop]; trivial
    rw [LinearMap.mem_ker] at this
    have h0 : inner ℝ (w - u) (w - u) = 0 := this
    rw [inner_self_eq_zero, sub_eq_zero] at h0
    exact h h0.symm
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  have h2 := Submodule.finrank_mono hker
  rw [finrank_top] at h1
  have h3 : Module.finrank ℝ Space = 3 := by simp [Space]
  unfold dm
  omega

/-- The points of the cone with apex `ω` over a convex set. -/
theorem mem_cone {ω : Space} {T : Set Space} (hT : Convex ℝ T) {x : Space}
    (hx : x ∈ convexHull ℝ (insert ω T)) :
    x = ω ∨ ∃ y ∈ T, ∃ μ : ℝ, 0 ≤ μ ∧ μ ≤ 1 ∧ x = ω + μ • (y - ω) := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · left; simpa using hx
  · right
    rw [convexHull_insert hne, hT.convexHull_eq, convexJoin_singleton_left] at hx
    simp only [mem_iUnion] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    rw [segment_eq_image'] at hxy
    obtain ⟨μ, ⟨h0, h1⟩, rfl⟩ := hxy
    exact ⟨y, hy, μ, h0, h1, rfl⟩

theorem cone_mem {ω y : Space} {S : Set Space} (hy : y ∈ S) {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1) :
    ω + μ • (y - ω) ∈ convexHull ℝ (insert ω S) :=
  (convex_convexHull ℝ _).add_smul_sub_mem (subset_convexHull ℝ _ (mem_insert _ _))
    (subset_convexHull ℝ _ (mem_insert_of_mem _ hy)) ⟨h0, h1⟩

/-- Two cones with the same apex over subsets of a face. -/
theorem cone_step {u a ω : Space} {F T T' : Set Space} (hF : Convex ℝ F)
    (hg : ∀ x ∈ F, bis u a x = 0) (hω : bis u a ω = 0 → ω ∈ F) (hT : T ⊆ F) (hT' : T' ⊆ F)
    (cT : Convex ℝ T) (cT' : Convex ℝ T') {n : ℕ} (hn : dm (T ∩ T') ≤ n) (hFn : dm F ≤ n + 1) :
    dm (convexHull ℝ (insert ω T) ∩ convexHull ℝ (insert ω T')) ≤ n + 1 := by
  by_cases h0 : bis u a ω = 0
  · refine (dm_mono ?_).trans hFn
    intro x hx
    exact convexHull_min (insert_subset (hω h0) hT) hF hx.1
  · refine (dm_mono (t := convexHull ℝ (insert ω (T ∩ T'))) ?_).trans ?_
    · rintro x ⟨hx, hx'⟩
      rcases mem_cone cT hx with rfl | ⟨y, hy, μ, hμ0, hμ1, rfl⟩
      · exact subset_convexHull ℝ _ (mem_insert _ _)
      rcases mem_cone cT' hx' with h | ⟨y', hy', μ', hμ0', hμ1', h⟩
      · rw [h]; exact subset_convexHull ℝ _ (mem_insert _ _)
      · have e1 := congrArg (bis u a) h
        rw [bis_line, bis_line, hg y (hT hy), hg y' (hT' hy')] at e1
        have hμ : μ = μ' := by
          have : (μ - μ') * bis u a ω = 0 := by linarith
          rcases mul_eq_zero.1 this with h | h
          · linarith
          · exact absurd h h0
        subst hμ
        by_cases hz : μ = 0
        · subst hz
          simp only [zero_smul, add_zero]
          exact subset_convexHull ℝ _ (mem_insert _ _)
        · have h2 : μ • (y - ω) = μ • (y' - ω) := add_left_cancel h
          have h3 : y - ω = y' - ω := smul_right_injective Space hz h2
          have h4 : y = y' := sub_left_injective h3
          subst h4
          exact cone_mem (S := T ∩ T') ⟨hy, hy'⟩ hμ0 hμ1
    · rw [dm_convexHull]
      exact (dm_insert_le _ _).trans (by omega)

/-- Two cones with the same apex over subsets of two different faces of the same dimension. -/
theorem facet_step {u a b ω : Space} {F G G' T T' : Set Space}
    (ha : ∀ x ∈ F, bis u a x ≤ 0) (hb : ∀ x ∈ F, bis u b x ≤ 0) (hω : ω ∈ F)
    (hGe : G = F ∩ {x | bis u a x = 0}) (hGe' : G' = F ∩ {x | bis u b x = 0})
    (hT : T ⊆ G) (hT' : T' ⊆ G') (cT : Convex ℝ T) (cT' : Convex ℝ T') (hne : G ≠ G')
    {n : ℕ} (hG : dm G = n) (hG' : dm G' = n) :
    dm (convexHull ℝ (insert ω T) ∩ convexHull ℝ (insert ω T')) ≤ n := by
  refine (dm_mono (t := convexHull ℝ (insert ω (G ∩ G'))) ?_).trans ?_
  · rintro x ⟨hx, hx'⟩
    rcases mem_cone cT hx with rfl | ⟨y, hy, μ, hμ0, hμ1, rfl⟩
    · exact subset_convexHull ℝ _ (mem_insert _ _)
    rcases mem_cone cT' hx' with h | ⟨y', hy', μ', hμ0', hμ1', h⟩
    · rw [h]; exact subset_convexHull ℝ _ (mem_insert _ _)
    have hyG := hT hy
    have hyG' := hT' hy'
    have hyF : y ∈ F := by rw [hGe] at hyG; exact hyG.1
    have hya : bis u a y = 0 := by rw [hGe] at hyG; exact hyG.2
    have hyF' : y' ∈ F := by rw [hGe'] at hyG'; exact hyG'.1
    have hyb : bis u b y' = 0 := by rw [hGe'] at hyG'; exact hyG'.2
    have ea := congrArg (bis u a) h
    have eb := congrArg (bis u b) h
    rw [bis_line, bis_line, hya] at ea
    rw [bis_line, bis_line, hyb] at eb
    have hα := ha ω hω
    have hβ := hb ω hω
    have hA' := ha y' hyF'
    have hB := hb y hyF
    by_cases hz : μ = 0
    · subst hz
      simp only [zero_smul, add_zero]
      exact subset_convexHull ℝ _ (mem_insert _ _)
    by_cases hz' : μ' = 0
    · rw [h, hz']
      simp only [zero_smul, add_zero]
      exact subset_convexHull ℝ _ (mem_insert _ _)
    have hμp : 0 < μ := lt_of_le_of_ne hμ0 (Ne.symm hz)
    have hμp' : 0 < μ' := lt_of_le_of_ne hμ0' (Ne.symm hz')
    have hor : bis u a y' = 0 ∨ bis u b y = 0 := by
      by_contra hcon
      push Not at hcon
      have hA'' : bis u a y' < 0 := lt_of_le_of_ne hA' hcon.1
      have hB'' : bis u b y < 0 := lt_of_le_of_ne hB hcon.2
      have k1 : (μ' - μ) * bis u a ω = μ' * bis u a y' := by linarith
      have k2 : (μ' - μ) * bis u b ω = -(μ * bis u b y) := by linarith
      have k3 : μ' * bis u a y' < 0 := mul_neg_of_pos_of_neg hμp' hA''
      have k4 : 0 < -(μ * bis u b y) := by
        have := mul_neg_of_pos_of_neg hμp hB''
        linarith
      have k5 : 0 < μ' - μ := by
        by_contra hle
        have := mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hle) hα
        linarith
      have := mul_nonpos_of_nonneg_of_nonpos k5.le hβ
      linarith
    rcases hor with h1 | h1
    · rw [h]
      exact cone_mem (S := G ∩ G') ⟨by rw [hGe]; exact ⟨hyF', h1⟩, hyG'⟩ hμ0' hμ1'
    · exact cone_mem (S := G ∩ G') ⟨hyG, by rw [hGe']; exact ⟨hyF, h1⟩⟩ hμ0 hμ1
  · rw [dm_convexHull]
    rcases (G ∩ G').eq_empty_or_nonempty with he | ⟨y2, hy2, hy2'⟩
    · rw [he, insert_empty_eq, dm_singleton]; omega
    · refine (dm_insert_le _ _).trans ?_
      have hsplit : (∃ y1 ∈ G, y1 ∉ G') ∨ ∃ y1 ∈ G', y1 ∉ G := by
        by_contra hcon
        push Not at hcon
        exact hne (Subset.antisymm hcon.1 hcon.2)
      rcases hsplit with ⟨y1, hy1, hy1n⟩ | ⟨y1, hy1, hy1n⟩
      · have hy1F : y1 ∈ F := by rw [hGe] at hy1; exact hy1.1
        have hne1 : bis u b y1 ≠ 0 := fun h0 => hy1n (by rw [hGe']; exact ⟨hy1F, h0⟩)
        have hz2 : bis u b y2 = 0 := by rw [hGe'] at hy2'; exact hy2'.2
        have := dm_inter_lt hy1 hy2 hne1 hz2 (inter_subset_left (t := G'))
          (fun x hx => by have := hx.2; rw [hGe'] at this; exact this.2)
        omega
      · have hy1F : y1 ∈ F := by rw [hGe'] at hy1; exact hy1.1
        have hne1 : bis u a y1 ≠ 0 := fun h0 => hy1n (by rw [hGe]; exact ⟨hy1F, h0⟩)
        have hz2 : bis u a y2 = 0 := by rw [hGe] at hy2; exact hy2.2
        have := dm_inter_lt hy1 hy2' hne1 hz2 (inter_subset_right (s := G))
          (fun x hx => by have := hx.1; rw [hGe] at this; exact this.2)
        omega

/-! ### The tower of a list -/

/-- `omega_list_n V [u0; u1; ...] 1`. -/
noncomputable def om1 (V : Set Space) (u0 u1 : Space) : Space :=
  closestPoint (voronoiList V [u0, u1]) u0

/-- `omega_list_n V [u0; u1; u2; ...] 2`. -/
noncomputable def om2 (V : Set Space) (u0 u1 u2 : Space) : Space :=
  closestPoint (voronoiList V [u0, u1, u2]) (om1 V u0 u1)

/-- `omega_list_n V [u0; u1; u2; u3] 3`. -/
noncomputable def om3 (V : Set Space) (u0 u1 u2 u3 : Space) : Space :=
  closestPoint (voronoiList V [u0, u1, u2, u3]) (om2 V u0 u1 u2)

theorem omega_explicit (V : Set Space) (u0 u1 u2 u3 : Space) :
    omegaListN V [u0, u1, u2, u3] 0 = u0 ∧ omegaListN V [u0, u1, u2, u3] 1 = om1 V u0 u1 ∧
      omegaListN V [u0, u1, u2, u3] 2 = om2 V u0 u1 u2 ∧
      omegaListN V [u0, u1, u2, u3] 3 = om3 V u0 u1 u2 u3 := by
  have e1 : omegaListN V [u0, u1, u2, u3] 1 = om1 V u0 u1 := by
    show closestPoint (voronoiList V (truncateSimplex 1 [u0, u1, u2, u3])) u0 = _
    rw [truncateSimplex_eq_take (by simp)]
    rfl
  have e2 : omegaListN V [u0, u1, u2, u3] 2 = om2 V u0 u1 u2 := by
    show closestPoint (voronoiList V (truncateSimplex 2 [u0, u1, u2, u3]))
      (omegaListN V [u0, u1, u2, u3] 1) = _
    rw [e1, truncateSimplex_eq_take (by simp)]
    rfl
  have e3 : omegaListN V [u0, u1, u2, u3] 3 = om3 V u0 u1 u2 u3 := by
    show closestPoint (voronoiList V (truncateSimplex 3 [u0, u1, u2, u3]))
      (omegaListN V [u0, u1, u2, u3] 2) = _
    rw [e2, truncateSimplex_eq_take (by simp)]
    rfl
  exact ⟨rfl, e1, e2, e3⟩

/-- `ROGERS_EXPLICIT`. -/
theorem rogers_explicit (V : Set Space) (u0 u1 u2 u3 : Space) :
    rogers V [u0, u1, u2, u3] =
      convexHull ℝ {u0, om1 V u0 u1, om2 V u0 u1 u2, om3 V u0 u1 u2 u3} := by
  obtain ⟨e0, e1, e2, e3⟩ := omega_explicit V u0 u1 u2 u3
  unfold rogers
  congr 1
  ext x
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hj' : j < 4 := hj
    interval_cases j
    · rw [e0]; simp
    · rw [e1]; simp
    · rw [e2]; simp
    · rw [e3]; simp
  · intro hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨0, by show 0 < 4; norm_num, e0⟩
    · exact ⟨1, by show 1 < 4; norm_num, e1⟩
    · exact ⟨2, by show 2 < 4; norm_num, e2⟩
    · exact ⟨3, by show 3 < 4; norm_num, e3⟩

theorem VoronoiNondg.dims {V : Set Space} {l : List Space} (h : VoronoiNondg V l) :
    (voronoiList V l).Nonempty ∧ dm (voronoiList V l) + l.length = 4 := by
  refine ⟨h.nonempty, ?_⟩
  have := h.2.2
  rw [affDim_of_nonempty h.nonempty] at this
  exact_mod_cast this

theorem vl_split {V : Set Space} {u0 : Space} {tl : List Space} {w : Space}
    (hsub : ∀ v ∈ u0 :: tl ++ [w], v ∈ V) :
    voronoiList V (u0 :: tl ++ [w]) = voronoiList V (u0 :: tl) ∩ {x | bis u0 w x = 0} := by
  have h1 : {v | v ∈ u0 :: tl} ⊆ V := fun x hx => hsub x (List.mem_append_left _ hx)
  have h2 : w ∈ V := hsub w (List.mem_append_right _ (List.mem_singleton_self w))
  ext x
  exact mem_voronoiList_append h1 h2 x

theorem vl_le {V : Set Space} {u0 : Space} {tl : List Space} (hsub : ∀ v ∈ u0 :: tl, v ∈ V) :
    ∀ x ∈ voronoiList V (u0 :: tl), ∀ w ∈ V, bis u0 w x ≤ 0 := fun x hx w hw =>
  ((mem_voronoiList_iff (fun v hv => hsub v hv) x).1 hx).2 w hw

/-- The second cone of the tower. -/
noncomputable def tw2 (V : Set Space) (u0 u1 u2 u3 : Space) : Set Space :=
  convexHull ℝ (insert (om2 V u0 u1 u2) {om3 V u0 u1 u2 u3})

/-- The first cone of the tower. -/
noncomputable def tw1 (V : Set Space) (u0 u1 u2 u3 : Space) : Set Space :=
  convexHull ℝ (insert (om1 V u0 u1) (tw2 V u0 u1 u2 u3))

/-- The facts on the tower of a list of `barV V 3`. -/
theorem tower {V : Set Space} {u0 u1 u2 u3 : Space} (hb : BarV V 3 [u0, u1, u2, u3]) :
    u0 ∈ voronoiList V [u0] ∧ om1 V u0 u1 ∈ voronoiList V [u0, u1] ∧
      om2 V u0 u1 u2 ∈ voronoiList V [u0, u1, u2] ∧
      om3 V u0 u1 u2 u3 ∈ voronoiList V [u0, u1, u2, u3] ∧
      tw2 V u0 u1 u2 u3 ⊆ voronoiList V [u0, u1, u2] ∧
      tw1 V u0 u1 u2 u3 ⊆ voronoiList V [u0, u1] ∧
      rogers V [u0, u1, u2, u3] ⊆ convexHull ℝ (insert u0 (tw1 V u0 u1 u2 u3)) ∧
      dm (voronoiList V [u0, u1]) = 2 ∧ dm (voronoiList V [u0, u1, u2]) = 1 ∧
      dm (voronoiList V [u0, u1, u2, u3]) = 0 := by
  have n1 := (hb.2 [u0, u1] ⟨[u2, u3], rfl⟩ (by simp)).dims
  have n2 := (hb.2 [u0, u1, u2] ⟨[u3], rfl⟩ (by simp)).dims
  have n3 := (hb.2 [u0, u1, u2, u3] List.prefix_rfl (by simp)).dims
  have hV : ∀ v ∈ [u0, u1, u2, u3], v ∈ V := fun v hv => hb.subset hv
  have m0 : u0 ∈ voronoiList V [u0] := by
    rw [voronoiList_one]
    intro w _
    show dist u0 u0 ≤ dist u0 w
    rw [dist_self]; exact dist_nonneg
  have m1 : om1 V u0 u1 ∈ voronoiList V [u0, u1] :=
    (closestPoint_mem (isClosed_voronoiList V _) n1.1 _).1
  have m2 : om2 V u0 u1 u2 ∈ voronoiList V [u0, u1, u2] :=
    (closestPoint_mem (isClosed_voronoiList V _) n2.1 _).1
  have m3 : om3 V u0 u1 u2 u3 ∈ voronoiList V [u0, u1, u2, u3] :=
    (closestPoint_mem (isClosed_voronoiList V _) n3.1 _).1
  have s32 : voronoiList V [u0, u1, u2, u3] ⊆ voronoiList V [u0, u1, u2] := by
    have := vl_split (V := V) (u0 := u0) (tl := [u1, u2]) (w := u3) hV
    intro x hx
    have hx' : x ∈ voronoiList V (u0 :: [u1, u2] ++ [u3]) := hx
    rw [this] at hx'
    exact hx'.1
  have s21 : voronoiList V [u0, u1, u2] ⊆ voronoiList V [u0, u1] := by
    have := vl_split (V := V) (u0 := u0) (tl := [u1]) (w := u2)
      (fun v hv => hV v (by simp at hv ⊢; tauto))
    intro x hx
    have hx' : x ∈ voronoiList V (u0 :: [u1] ++ [u2]) := hx
    rw [this] at hx'
    exact hx'.1
  have t2 : tw2 V u0 u1 u2 u3 ⊆ voronoiList V [u0, u1, u2] :=
    convexHull_min (insert_subset m2 (singleton_subset_iff.2 (s32 m3))) (convex_voronoiList V _)
  have t1 : tw1 V u0 u1 u2 u3 ⊆ voronoiList V [u0, u1] :=
    convexHull_min (insert_subset m1 (t2.trans s21)) (convex_voronoiList V _)
  refine ⟨m0, m1, m2, m3, t2, t1, ?_, ?_, ?_, ?_⟩
  · rw [rogers_explicit]
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    have a3 : om3 V u0 u1 u2 u3 ∈ tw2 V u0 u1 u2 u3 :=
      subset_convexHull ℝ _ (mem_insert_of_mem _ rfl)
    have a2 : om2 V u0 u1 u2 ∈ tw2 V u0 u1 u2 u3 := subset_convexHull ℝ _ (mem_insert _ _)
    have b1 : om1 V u0 u1 ∈ tw1 V u0 u1 u2 u3 := subset_convexHull ℝ _ (mem_insert _ _)
    have b2 : tw2 V u0 u1 u2 u3 ⊆ tw1 V u0 u1 u2 u3 := fun x hx =>
      subset_convexHull ℝ _ (mem_insert_of_mem _ hx)
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact subset_convexHull ℝ _ (mem_insert _ _)
    · exact subset_convexHull ℝ _ (mem_insert_of_mem _ b1)
    · exact subset_convexHull ℝ _ (mem_insert_of_mem _ (b2 a2))
    · exact subset_convexHull ℝ _ (mem_insert_of_mem _ (b2 a3))
  · have := n1.2; have e : [u0, u1].length = 2 := rfl; omega
  · have := n2.2; have e : [u0, u1, u2].length = 3 := rfl; omega
  · have := n3.2; have e : [u0, u1, u2, u3].length = 4 := rfl; omega

set_option maxHeartbeats 1600000 in
/-- Two Rogers simplices meet in a set of dimension at most `2`, unless they have the same
first point and the same Voronoi faces. -/
theorem DUUNHOR_faces {V : Set Space} {u0 u1 u2 u3 v0 v1 v2 v3 : Space}
    (hu : BarV V 3 [u0, u1, u2, u3]) (hv : BarV V 3 [v0, v1, v2, v3])
    (hne : ¬ (u0 = v0 ∧ voronoiList V [u0, u1] = voronoiList V [v0, v1] ∧
      voronoiList V [u0, u1, u2] = voronoiList V [v0, v1, v2] ∧
      voronoiList V [u0, u1, u2, u3] = voronoiList V [v0, v1, v2, v3])) :
    dm (rogers V [u0, u1, u2, u3] ∩ rogers V [v0, v1, v2, v3]) ≤ 2 := by
  have hVu : ∀ v ∈ [u0, u1, u2, u3], v ∈ V := fun v h => hu.subset h
  have hVv : ∀ v ∈ [v0, v1, v2, v3], v ∈ V := fun v h => hv.subset h
  by_cases h0 : u0 = v0
  swap
  · refine dm_hyperplane h0 ?_
    rintro x ⟨hx, hx'⟩
    have a1 := rogers_subset_voronoiClosed hu hx
    have a2 := rogers_subset_voronoiClosed hv hx'
    rw [bis_eq_zero_iff]
    exact le_antisymm (a1 v0 (hVv v0 (by simp))) (a2 u0 (hVu u0 (by simp)))
  subst h0
  obtain ⟨m0, m1, m2, m3, t2, t1, hr, d1, d2, d3⟩ := tower hu
  obtain ⟨-, m1', m2', m3', t2', t1', hr', d1', d2', d3'⟩ := tower hv
  -- the faces as intersections
  have eu1 : voronoiList V [u0, u1] = voronoiList V [u0] ∩ {x | bis u0 u1 x = 0} :=
    vl_split (tl := []) (fun v h => hVu v (by simp at h ⊢; tauto))
  have ev1 : voronoiList V [u0, v1] = voronoiList V [u0] ∩ {x | bis u0 v1 x = 0} :=
    vl_split (tl := []) (fun v h => hVv v (by simp at h ⊢; tauto))
  have eu2 : voronoiList V [u0, u1, u2] = voronoiList V [u0, u1] ∩ {x | bis u0 u2 x = 0} :=
    vl_split (tl := [u1]) (fun v h => hVu v (by simp at h ⊢; tauto))
  have ev2 : voronoiList V [u0, v1, v2] = voronoiList V [u0, v1] ∩ {x | bis u0 v2 x = 0} :=
    vl_split (tl := [v1]) (fun v h => hVv v (by simp at h ⊢; tauto))
  have eu3 : voronoiList V [u0, u1, u2, u3] =
      voronoiList V [u0, u1, u2] ∩ {x | bis u0 u3 x = 0} :=
    vl_split (tl := [u1, u2]) hVu
  have ev3 : voronoiList V [u0, v1, v2, v3] =
      voronoiList V [u0, v1, v2] ∩ {x | bis u0 v3 x = 0} :=
    vl_split (tl := [v1, v2]) hVv
  have le0 := vl_le (V := V) (u0 := u0) (tl := []) (fun v h => hVu v (by simp at h ⊢; tauto))
  have le1 := vl_le (V := V) (u0 := u0) (tl := [u1]) (fun v h => hVu v (by simp at h ⊢; tauto))
  have le2 := vl_le (V := V) (u0 := u0) (tl := [u1, u2])
    (fun v h => hVu v (by simp at h ⊢; tauto))
  have hu1 : u1 ∈ V := hVu u1 (by simp)
  have hu2 : u2 ∈ V := hVu u2 (by simp)
  have hu3 : u3 ∈ V := hVu u3 (by simp)
  have hv1 : v1 ∈ V := hVv v1 (by simp)
  have hv2 : v2 ∈ V := hVv v2 (by simp)
  have hv3 : v3 ∈ V := hVv v3 (by simp)
  refine (dm_mono (inter_subset_inter hr hr')).trans ?_
  by_cases h1 : voronoiList V [u0, u1] = voronoiList V [u0, v1]
  swap
  · exact facet_step (fun x hx => le0 x hx u1 hu1) (fun x hx => le0 x hx v1 hv1) m0 eu1 ev1
      t1 t1' (convex_convexHull ℝ _) (convex_convexHull ℝ _) h1 d1 d1'
  have hom1 : om1 V u0 v1 = om1 V u0 u1 := by unfold om1; rw [h1]
  have key1 : dm (tw1 V u0 u1 u2 u3 ∩ tw1 V u0 v1 v2 v3) ≤ 1 := by
    have etw : tw1 V u0 v1 v2 v3 =
        convexHull ℝ (insert (om1 V u0 u1) (tw2 V u0 v1 v2 v3)) := by rw [← hom1]; rfl
    rw [etw]
    show dm (convexHull ℝ (insert (om1 V u0 u1) (tw2 V u0 u1 u2 u3)) ∩ _) ≤ 1
    by_cases h2 : voronoiList V [u0, u1, u2] = voronoiList V [u0, v1, v2]
    swap
    · have ev2' : voronoiList V [u0, v1, v2] =
          voronoiList V [u0, u1] ∩ {x | bis u0 v2 x = 0} := by rw [h1]; exact ev2
      exact facet_step (fun x hx => le1 x hx u2 hu2) (fun x hx => le1 x hx v2 hv2) m1 eu2 ev2'
        t2 t2' (convex_convexHull ℝ _) (convex_convexHull ℝ _) h2 d2 d2'
    have hom2 : om2 V u0 v1 v2 = om2 V u0 u1 u2 := by unfold om2; rw [← h2, hom1]
    have key2 : dm (tw2 V u0 u1 u2 u3 ∩ tw2 V u0 v1 v2 v3) ≤ 0 := by
      have etw2 : tw2 V u0 v1 v2 v3 =
          convexHull ℝ (insert (om2 V u0 u1 u2) {om3 V u0 v1 v2 v3}) := by rw [← hom2]; rfl
      rw [etw2]
      show dm (convexHull ℝ (insert (om2 V u0 u1 u2) {om3 V u0 u1 u2 u3}) ∩ _) ≤ 0
      by_cases h3 : voronoiList V [u0, u1, u2, u3] = voronoiList V [u0, v1, v2, v3]
      · exact absurd ⟨rfl, h1, h2, h3⟩ hne
      · have ev3' : voronoiList V [u0, v1, v2, v3] =
            voronoiList V [u0, u1, u2] ∩ {x | bis u0 v3 x = 0} := by rw [h2]; exact ev3
        exact facet_step (fun x hx => le2 x hx u3 hu3) (fun x hx => le2 x hx v3 hv3) m2 eu3 ev3'
          (singleton_subset_iff.2 m3) (singleton_subset_iff.2 m3') (convex_singleton _)
          (convex_singleton _) h3 d3 d3'
    have hz : ∀ x ∈ voronoiList V [u0, u1, u2], bis u0 u2 x = 0 := fun x hx => by
      rw [eu2] at hx; exact hx.2
    refine cone_step (convex_voronoiList V _) hz (fun h => ?_) t2 (by rw [h2]; exact t2')
      (convex_convexHull ℝ _) (convex_convexHull ℝ _) key2 (by omega)
    rw [eu2]; exact ⟨m1, h⟩
  have hz : ∀ x ∈ voronoiList V [u0, u1], bis u0 u1 x = 0 := fun x hx => by
    rw [eu1] at hx; exact hx.2
  refine cone_step (convex_voronoiList V _) hz (fun h => ?_) t1 (by rw [h1]; exact t1')
    (convex_convexHull ℝ _) (convex_convexHull ℝ _) key1 (by omega)
  rw [eu1]; exact ⟨m0, h⟩

set_option maxHeartbeats 400000 in
/-- Lemma [DUUNHOR]: two different Rogers simplices meet in a set of dimension at most `2`. -/
theorem DUUNHOR {V : Set Space} {ul vl : List Space} (hu : BarV V 3 ul) (hv : BarV V 3 vl)
    (hne : rogers V ul ≠ rogers V vl) : dm (rogers V ul ∩ rogers V vl) ≤ 2 := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := Marchal1.BARV_3_EXPLICIT V ul hu
  obtain ⟨v0, v1, v2, v3, rfl⟩ := Marchal1.BARV_3_EXPLICIT V vl hv
  refine DUUNHOR_faces hu hv ?_
  rintro ⟨h0, h1, h2, h3⟩
  apply hne
  subst h0
  have hom1 : om1 V u0 v1 = om1 V u0 u1 := by unfold om1; rw [h1]
  have hom2 : om2 V u0 v1 v2 = om2 V u0 u1 u2 := by unfold om2; rw [← h2, hom1]
  have hom3 : om3 V u0 v1 v2 v3 = om3 V u0 u1 u2 u3 := by unfold om3; rw [← h3, hom2]
  rw [rogers_explicit, rogers_explicit, hom1, hom2, hom3]

/-- Two different Rogers simplices meet in a null set. -/
theorem rogers_inter_null {V : Set Space} {ul vl : List Space} (hu : BarV V 3 ul)
    (hv : BarV V 3 vl) (hne : rogers V ul ≠ rogers V vl) :
    volume (rogers V ul ∩ rogers V vl) = 0 := by
  have h := DUUNHOR hu hv hne
  have hne' : affineSpan ℝ (rogers V ul ∩ rogers V vl) ≠ ⊤ := by
    intro htop
    have : dm (rogers V ul ∩ rogers V vl) = 3 := by
      unfold dm
      rw [← direction_affineSpan, htop, AffineSubspace.direction_top, finrank_top]
      simp [Space]
    omega
  exact measure_mono_null (subset_affineSpan ℝ _) (Measure.addHaar_affineSubspace volume _ hne')

end Kepler.Sample
