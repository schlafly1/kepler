/-
The first half of the main statement, stage 11: Lemma [GLTVHUM] (`packing/Rogers.hl`): the
Rogers simplices of the lists of `barV V 3` that begin with `u0` cover the Voronoi cell of
`u0`.

* `finrank_voronoi_one`: the Voronoi cell of a point of a packing has dimension `3`;
* `gltvhum_exists`: a point of the Voronoi cell of `u0` is in the Rogers simplex of a list
  `[u0; w1; w2; w3]` of `barV V 3`, by three uses of `exists_facet`;
* `GLTVHUM`.
-/
import KeplerSample.VoronoiFace

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

theorem affDim_of_nonempty {s : Set Space} (h : s.Nonempty) :
    affDim s = (Module.finrank ℝ (vectorSpan ℝ s) : ℤ) := by
  have : s ≠ ∅ := h.ne_empty
  simp [affDim, this]

theorem voronoiList_one (V : Set Space) (u0 : Space) : voronoiList V [u0] = voronoiClosed V u0 := by
  simp [voronoiList, voronoiSet]

theorem ball_subset_voronoiClosed {V : Set Space} (hP : Packing V) {u0 : Space} (hu0 : u0 ∈ V) :
    ball u0 1 ⊆ voronoiClosed V u0 := by
  intro x hx w hw
  rw [mem_ball] at hx
  by_cases h : w = u0
  · rw [h]
  · have h2 := hP u0 hu0 w hw (Ne.symm h)
    have := dist_triangle u0 x w
    rw [dist_comm u0 x] at this
    show dist x u0 ≤ dist x w
    linarith

/-- The Voronoi cell of a point of a packing has dimension `3`. -/
theorem finrank_voronoi_one {V : Set Space} (hP : Packing V) {u0 : Space} (hu0 : u0 ∈ V) :
    Module.finrank ℝ (vectorSpan ℝ (voronoiList V [u0])) = 3 := by
  have h1 : affineSpan ℝ (ball u0 (1 : ℝ)) = ⊤ :=
    isOpen_ball.affineSpan_eq_top ⟨u0, mem_ball_self one_pos⟩
  have h2 : affineSpan ℝ (voronoiList V [u0]) = ⊤ := by
    rw [voronoiList_one]
    exact top_le_iff.1 (h1 ▸ affineSpan_mono ℝ (ball_subset_voronoiClosed hP hu0))
  rw [← direction_affineSpan, h2, AffineSubspace.direction_top, finrank_top]
  simp [Space]

theorem eq_of_finrank_zero {s : Set Space} (h : Module.finrank ℝ (vectorSpan ℝ s) = 0)
    {x y : Space} (hx : x ∈ s) (hy : y ∈ s) : x = y := by
  have h0 : vectorSpan ℝ s = ⊥ := Submodule.finrank_eq_zero.1 h
  have := vsub_mem_vectorSpan ℝ hx hy
  rw [h0, Submodule.mem_bot, vsub_eq_sub, sub_eq_zero] at this
  exact this

theorem nondg_of {V : Set Space} {l : List Space} (hsub : {v | v ∈ l} ⊆ V)
    (hne : (voronoiList V l).Nonempty)
    (hfin : Module.finrank ℝ (vectorSpan ℝ (voronoiList V l)) + l.length = 4) :
    VoronoiNondg V l := by
  refine ⟨by omega, hsub, ?_⟩
  rw [affDim_of_nonempty hne]
  exact_mod_cast hfin

set_option maxHeartbeats 800000 in
/-- A point of the Voronoi cell of `u0` is in a Rogers simplex. -/
theorem gltvhum_exists {V : Set Space} (hP : Packing V) (hS : Saturated V) {u0 : Space}
    (hu0 : u0 ∈ V) {p : Space} (hp : p ∈ voronoiClosed V u0) :
    ∃ vl, BarV V 3 vl ∧ p ∈ rogers V vl ∧ truncateSimplex 0 vl = [u0] := by
  have hd0 := finrank_voronoi_one hP hu0
  have hsub0 : {v | v ∈ [u0]} ⊆ V := by
    intro v hv; have : v = u0 := by simpa using hv
    rw [this]; exact hu0
  have hp0 : p ∈ voronoiList V [u0] := by rw [voronoiList_one]; exact hp
  have hu00 : u0 ∈ voronoiList V [u0] := by
    rw [voronoiList_one]; exact ball_subset_voronoiClosed hP hu0 (mem_ball_self one_pos)
  obtain ⟨w1, hw1, hne1, hd1, p1, hp1, hseg1⟩ :=
    exists_facet hP hS hsub0 (by rw [hd0]; norm_num) hu00 hp0
  have hsub1 : {v | v ∈ [u0, w1]} ⊆ V := by
    intro v hv
    have : v = u0 ∨ v = w1 := by simpa using hv
    rcases this with rfl | rfl
    · exact hu0
    · exact hw1
  change (voronoiList V [u0, w1]).Nonempty at hne1
  change Module.finrank ℝ (vectorSpan ℝ (voronoiList V [u0, w1])) + 1 = _ at hd1
  change p1 ∈ voronoiList V [u0, w1] at hp1
  rw [hd0] at hd1
  set o1 := closestPoint (voronoiList V [u0, w1]) u0 with ho1
  have ho1m : o1 ∈ voronoiList V [u0, w1] :=
    (closestPoint_mem (isClosed_voronoiList V _) hne1 u0).1
  obtain ⟨w2, hw2, hne2, hd2, p2, hp2, hseg2⟩ :=
    exists_facet hP hS hsub1 (by omega) ho1m hp1
  have hsub2 : {v | v ∈ [u0, w1, w2]} ⊆ V := by
    intro v hv
    have : v = u0 ∨ v = w1 ∨ v = w2 := by simpa using hv
    rcases this with rfl | rfl | rfl
    · exact hu0
    · exact hw1
    · exact hw2
  change (voronoiList V [u0, w1, w2]).Nonempty at hne2
  change Module.finrank ℝ (vectorSpan ℝ (voronoiList V [u0, w1, w2])) + 1 = _ at hd2
  change p2 ∈ voronoiList V [u0, w1, w2] at hp2
  set o2 := closestPoint (voronoiList V [u0, w1, w2]) o1 with ho2
  have ho2m : o2 ∈ voronoiList V [u0, w1, w2] :=
    (closestPoint_mem (isClosed_voronoiList V _) hne2 o1).1
  obtain ⟨w3, hw3, hne3, hd3, p3, hp3, hseg3⟩ :=
    exists_facet hP hS hsub2 (by omega) ho2m hp2
  have hsub3 : {v | v ∈ [u0, w1, w2, w3]} ⊆ V := by
    intro v hv
    have : v = u0 ∨ v = w1 ∨ v = w2 ∨ v = w3 := by simpa using hv
    rcases this with rfl | rfl | rfl | rfl
    · exact hu0
    · exact hw1
    · exact hw2
    · exact hw3
  change (voronoiList V [u0, w1, w2, w3]).Nonempty at hne3
  change Module.finrank ℝ (vectorSpan ℝ (voronoiList V [u0, w1, w2, w3])) + 1 = _ at hd3
  change p3 ∈ voronoiList V [u0, w1, w2, w3] at hp3
  set o3 := closestPoint (voronoiList V [u0, w1, w2, w3]) o2 with ho3
  have ho3m : o3 ∈ voronoiList V [u0, w1, w2, w3] :=
    (closestPoint_mem (isClosed_voronoiList V _) hne3 o2).1
  have hp3o : p3 = o3 := eq_of_finrank_zero (by omega) hp3 ho3m
  set vl := [u0, w1, w2, w3] with hvl
  have e0 : omegaListN V vl 0 = u0 := rfl
  have e1 : omegaListN V vl 1 = o1 := by
    show closestPoint (voronoiList V (truncateSimplex 1 vl)) u0 = _
    rw [truncateSimplex_eq_take (by simp [hvl])]
    rfl
  have e2 : omegaListN V vl 2 = o2 := by
    show closestPoint (voronoiList V (truncateSimplex 2 vl)) (omegaListN V vl 1) = _
    rw [e1, truncateSimplex_eq_take (by simp [hvl])]
    rfl
  have e3 : omegaListN V vl 3 = o3 := by
    show closestPoint (voronoiList V (truncateSimplex 3 vl)) (omegaListN V vl 2) = _
    rw [e2, truncateSimplex_eq_take (by simp [hvl])]
    rfl
  have f0 : Module.finrank ℝ (vectorSpan ℝ (voronoiList V [u0])) + [u0].length = 4 := by
    rw [hd0]; rfl
  have f1 : Module.finrank ℝ (vectorSpan ℝ (voronoiList V [u0, w1])) + [u0, w1].length = 4 := by
    show _ + 2 = 4; omega
  have f2 : Module.finrank ℝ (vectorSpan ℝ (voronoiList V [u0, w1, w2])) +
      [u0, w1, w2].length = 4 := by
    show _ + 3 = 4; omega
  have f3 : Module.finrank ℝ (vectorSpan ℝ (voronoiList V [u0, w1, w2, w3])) +
      [u0, w1, w2, w3].length = 4 := by
    show Module.finrank ℝ (vectorSpan ℝ (voronoiList V vl)) + 4 = 4; omega
  refine ⟨vl, ⟨rfl, ?_⟩, ?_, by rw [truncateSimplex_eq_take (by simp [hvl])]; rfl⟩
  · intro pl hpre hpos
    have hlen := hpre.length_le
    have htake := List.prefix_iff_eq_take.1 hpre
    have hl4 : vl.length = 4 := rfl
    rw [hl4] at hlen
    generalize pl.length = n at htake hlen hpos
    interval_cases n
    · rw [htake]
      exact nondg_of hsub0 ⟨u0, hu00⟩ f0
    · rw [htake]
      exact nondg_of hsub1 hne1 f1
    · rw [htake]
      exact nondg_of hsub2 hne2 f2
    · rw [htake]
      exact nondg_of hsub3 hne3 f3
  · have hc : Convex ℝ (rogers V vl) := convex_convexHull ℝ _
    have hm : ∀ j, j < 4 → omegaListN V vl j ∈ rogers V vl := fun j hj =>
      subset_convexHull ℝ _ ⟨j, hj, rfl⟩
    have m0 := hm 0 (by norm_num)
    have m1 := hm 1 (by norm_num)
    have m2 := hm 2 (by norm_num)
    have m3 := hm 3 (by norm_num)
    rw [e0] at m0; rw [e1] at m1; rw [e2] at m2; rw [e3] at m3
    rw [hp3o] at hseg3
    exact hc.segment_subset m0 (hc.segment_subset m1 (hc.segment_subset m2 m3 hseg3) hseg2) hseg1

/-- Lemma [GLTVHUM]. -/
theorem GLTVHUM {V : Set Space} (hP : Packing V) (hS : Saturated V) {u0 : Space}
    (hu0 : u0 ∈ V) (p : Space) :
    p ∈ voronoiClosed V u0 ↔
      ∃ vl, BarV V 3 vl ∧ p ∈ rogers V vl ∧ truncateSimplex 0 vl = [u0] := by
  constructor
  · exact gltvhum_exists hP hS hu0
  · rintro ⟨vl, hb, hpr, ht⟩
    obtain ⟨a, b, c, d, rfl⟩ := Marchal1.BARV_3_EXPLICIT V vl hb
    rw [truncateSimplex_eq_take (by simp)] at ht
    have : a = u0 := by simpa using ht
    have := rogers_subset_voronoiClosed hb hpr
    simpa [‹a = u0›] using this

end Kepler.Sample
