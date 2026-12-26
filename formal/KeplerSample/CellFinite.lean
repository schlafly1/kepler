/-
The first half of the main statement, stage 10: first facts on Rogers simplices and Marchal
cells, and the finiteness of the cells in a ball (`packing/marchal3.hl`:
`FINITE_MCELL_SET_LEMMA`, `FINITE_MCELL_SET_lemma1`, `BARV_3_IMP_FINITE_lemma2`, `HD_IN_MCELL`;
`packing/Rogers.hl`: `ROGERS_SUBSET_VORONOI_CLOSED`).

* `closestPoint_mem`: the closest point of a nonempty closed set is in the set;
* `VoronoiNondg.nonempty`, `barV_dist_lt`: the points of a list in `barV V k`, for a saturated
  packing, are at distances less than `4`;
* `omegaListN_mem`, `rogers_subset_voronoiClosed`: the Rogers simplex of `ul` is in the Voronoi
  cell of the first point of `ul`;
* `head_mem_mcell`: a nonempty cell `mcell i V ul` with `i ≠ 0` has the first point of `ul`;
* `finiteMcellSet : FiniteMcellSet_concl`: finitely many cells are in a ball.
-/
import KeplerSample.Upfzbzm

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

theorem isClosed_voronoiClosed (V : Set Space) (v : Space) : IsClosed (voronoiClosed V v) := by
  have : voronoiClosed V v = ⋂ w ∈ V, {x | dist x v ≤ dist x w} := by
    ext x; simp [voronoiClosed]
  rw [this]
  exact isClosed_biInter fun w _ =>
    isClosed_le (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)

theorem isClosed_voronoiList (V : Set Space) (vl : List Space) : IsClosed (voronoiList V vl) := by
  unfold voronoiList voronoiSet
  exact isClosed_biInter fun v _ => isClosed_voronoiClosed V v

/-- The closest point of a nonempty closed set. -/
theorem closestPoint_mem {s : Set Space} (hc : IsClosed s) (hne : s.Nonempty) (a : Space) :
    closestPoint s a ∈ s ∧ ∀ y ∈ s, dist a (closestPoint s a) ≤ dist a y := by
  obtain ⟨x, hx, hd⟩ := hc.exists_infDist_eq_dist hne a
  exact Classical.epsilon_spec (p := fun x => x ∈ s ∧ ∀ y ∈ s, dist a x ≤ dist a y)
    ⟨x, hx, fun y hy => by rw [← hd]; exact Metric.infDist_le_dist_of_mem hy⟩

theorem VoronoiNondg.nonempty {V : Set Space} {vl : List Space} (h : VoronoiNondg V vl) :
    (voronoiList V vl).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have h3 := h.2.2
  have h1 := h.1
  simp [affDim, hne] at h3
  omega

theorem voronoiList_subset_closed {V : Set Space} {vl : List Space} {u : Space} (hu : u ∈ vl) :
    voronoiList V vl ⊆ voronoiClosed V u := by
  intro x hx
  simp only [voronoiList, voronoiSet, mem_iInter] at hx
  exact hx u hu

theorem dist_lt_of_mem_voronoiClosed {V : Set Space} (hS : Saturated V) {x u : Space}
    (hx : x ∈ voronoiClosed V u) : dist x u < 2 := by
  obtain ⟨y, hy, hxy⟩ := hS x
  exact (hx y hy).trans_lt hxy

/-- `BARV_3_IMP_FINITE_lemma2`: the points of a list of `barV V k` are at distances less than
`4`. -/
theorem barV_dist_lt {V : Set Space} {k : ℕ} {ul : List Space} (hS : Saturated V)
    (hb : BarV V k ul) {u w : Space} (hu : u ∈ ul) (hw : w ∈ ul) : dist u w < 4 := by
  obtain ⟨x, hx⟩ := (hb.2 ul List.prefix_rfl (by rw [hb.1]; omega)).nonempty
  have h1 := dist_lt_of_mem_voronoiClosed hS (voronoiList_subset_closed hu hx)
  have h2 := dist_lt_of_mem_voronoiClosed hS (voronoiList_subset_closed hw hx)
  have := dist_triangle_left u w x
  linarith

/-- The points `omega_list_n V ul j` are in the Voronoi cell of the first point. -/
theorem omegaListN_mem {V : Set Space} {ul : List Space} (hb : BarV V 3 ul) (j : ℕ)
    (hj : j ≤ 3) : omegaListN V ul j ∈ voronoiClosed V ul.headI := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := Marchal1.BARV_3_EXPLICIT V ul hb
  cases j with
  | zero =>
    intro w _
    show dist u0 u0 ≤ dist u0 w
    rw [dist_self]; exact dist_nonneg
  | succ j =>
    show closestPoint (voronoiList V (truncateSimplex (j + 1) [u0, u1, u2, u3])) _ ∈ _
    rw [truncateSimplex_eq_take (by simp; omega)]
    have hnd : VoronoiNondg V ([u0, u1, u2, u3].take (j + 1 + 1)) :=
      hb.2 _ (List.take_prefix _ _) (by simp)
    exact voronoiList_subset_closed (by simp)
      (closestPoint_mem (isClosed_voronoiList V _) hnd.nonempty _).1

/-- `ROGERS_SUBSET_VORONOI_CLOSED`. -/
theorem rogers_subset_voronoiClosed {V : Set Space} {ul : List Space} (hb : BarV V 3 ul) :
    rogers V ul ⊆ voronoiClosed V ul.headI := by
  refine convexHull_min ?_ (convex_voronoiClosed V _)
  rintro _ ⟨j, hj, rfl⟩
  have : j < ul.length := hj
  rw [hb.1] at this
  exact omegaListN_mem hb j (by omega)

theorem head_mem_rogers (V : Set Space) {ul : List Space} (h : 0 < ul.length) :
    ul.headI ∈ rogers V ul :=
  subset_convexHull ℝ _ ⟨0, h, rfl⟩

/-- The point `u` is in `aff_ge s t` when it is in `s`. -/
theorem mem_affGe_of_mem {s t : Set Space} {u : Space} (hu : u ∈ s) : u ∈ affGe s t := by
  classical
  refine ⟨fun w => if w = u then 1 else 0, ?_, ?_, ?_⟩
  · rw [finsum_eq_single _ u]
    · simp [hu]
    · intro x hx; simp [hx]
  · intro w _
    show (0 : ℝ) ≤ if w = u then 1 else 0
    split_ifs <;> norm_num
  · rw [finsum_eq_single _ u]
    · simp [hu]
    · intro x hx; simp [hx]

theorem mcell_ge_four {i : ℕ} (hi : 4 ≤ i) (V : Set Space) (ul : List Space) :
    mcell i V ul = mcell4 V ul := by
  unfold mcell
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- `HD_IN_MCELL`: a nonempty cell `mcell i V ul` with `i ≠ 0` has the first point of `ul`. -/
theorem head_mem_mcell {V : Set Space} {ul : List Space} (hb : BarV V 3 ul) {i : ℕ}
    (hi : i ≠ 0) (hne : (mcell i V ul).Nonempty) : ul.headI ∈ mcell i V ul := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := Marchal1.BARV_3_EXPLICIT V ul hb
  have h2pos : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  rcases Nat.lt_or_ge i 4 with h4 | h4
  · interval_cases i
    · exact absurd rfl hi
    · have e : mcell 1 V [u0, u1, u2, u3] = mcell1 V [u0, u1, u2, u3] := by simp [mcell]
      rw [e] at hne ⊢
      unfold mcell1 at hne ⊢
      by_cases h : √2 ≤ hl [u0, u1, u2, u3]
      · rw [if_pos h]
        refine ⟨⟨head_mem_rogers V (by simp), mem_closedBall_self h2pos.le⟩, ?_⟩
        simp [rconeGt]
      · rw [if_neg h] at hne; exact absurd hne (by simp)
    · have e : mcell 2 V [u0, u1, u2, u3] = mcell2 V [u0, u1, u2, u3] := by simp [mcell]
      rw [e] at hne ⊢
      unfold mcell2 at hne ⊢
      by_cases h : hl (truncateSimplex 1 [u0, u1, u2, u3]) < √2 ∧ √2 ≤ hl [u0, u1, u2, u3]
      · rw [if_pos h]
        refine ⟨⟨?_, ?_⟩, mem_affGe_of_mem (by simp)⟩
        · simp [rconeGe]
        · have ha : hl (truncateSimplex 1 [u0, u1, u2, u3]) / √2 < 1 :=
            (div_lt_one h2pos).2 h.1
          show inner ℝ (u0 - u1) (u0 - u1) ≥ dist u0 u1 * dist u0 u1 * _
          rw [real_inner_self_eq_norm_sq, ← dist_eq_norm]
          nlinarith [sq_nonneg (dist u0 u1)]
      · rw [if_neg h] at hne; exact absurd hne (by simp)
    · have e : mcell 3 V [u0, u1, u2, u3] = mcell3 V [u0, u1, u2, u3] := by simp [mcell]
      rw [e] at hne ⊢
      unfold mcell3 at hne ⊢
      by_cases h : hl (truncateSimplex 2 [u0, u1, u2, u3]) < √2 ∧ √2 ≤ hl [u0, u1, u2, u3]
      · rw [if_pos h]
        refine subset_convexHull ℝ _ (Or.inl ?_)
        rw [truncateSimplex_eq_take (by simp)]
        simp
      · rw [if_neg h] at hne; exact absurd hne (by simp)
  · rw [mcell_ge_four h4] at hne ⊢
    unfold mcell4 at hne ⊢
    by_cases h : hl [u0, u1, u2, u3] < √2
    · rw [if_pos h]
      exact subset_convexHull ℝ _ (by simp)
    · rw [if_neg h] at hne; exact absurd hne (by simp)

/-- `FINITE_MCELL_SET_lemma1`: the points of the list of a nonempty cell in the ball of radius
`r` are in the ball of radius `r + 6`. -/
theorem mcell_points_in_ball {V : Set Space} {ul : List Space} (hS : Saturated V)
    (hb : BarV V 3 ul) {i : ℕ} {r : ℝ} (hX : mcell i V ul ⊆ ball 0 r)
    (hne : (mcell i V ul).Nonempty) {u : Space} (hu : u ∈ ul) : u ∈ ball (0 : Space) (r + 6) := by
  have hlen : 0 < ul.length := by rw [hb.1]; omega
  have hhead : ul.headI ∈ ul := by
    cases ul with
    | nil => simp at hlen
    | cons a l => simp
  have h4 := barV_dist_lt hS hb hu hhead
  rw [mem_ball]
  by_cases hi : i = 0
  · obtain ⟨s, hs⟩ := hne
    have hsr := hX hs
    rw [mem_ball] at hsr
    have hs' : s ∈ rogers V ul := by
      rw [hi] at hs
      have : mcell 0 V ul = mcell0 V ul := by simp [mcell]
      rw [this] at hs
      exact hs.1
    have h2 := dist_lt_of_mem_voronoiClosed hS (rogers_subset_voronoiClosed hb hs')
    have t1 := dist_triangle u ul.headI 0
    have t2 := dist_triangle_left ul.headI 0 s
    linarith
  · have hh := hX (head_mem_mcell hb hi hne)
    rw [mem_ball] at hh
    have t1 := dist_triangle u ul.headI 0
    linarith

/-- The lists of a given length of points of a finite set. -/
theorem finite_lists {α : Type*} {s : Set α} (hs : s.Finite) (n : ℕ) :
    {l : List α | l.length = n ∧ ∀ u ∈ l, u ∈ s}.Finite := by
  haveI : Finite s := hs.to_subtype
  refine ((List.finite_length_eq s n).image (List.map Subtype.val)).subset ?_
  rintro l ⟨hl, hmem⟩
  refine ⟨l.pmap Subtype.mk hmem, by simp [hl], ?_⟩
  rw [List.map_pmap]
  simp

/-- `FINITE_MCELL_SET_LEMMA`. -/
theorem finiteMcellSet : FiniteMcellSet_concl := by
  intro V r hP hS
  have hfin := KIUMVTC 0 (r + 6) hP
  have hL := finite_lists hfin 4
  have hT : ((fun p : ℕ × List Space => mcell p.1 V p.2) ''
      ((↑(Finset.range 5) : Set ℕ) ×ˢ
        {l : List Space | l.length = 4 ∧ ∀ u ∈ l, u ∈ V ∩ ball 0 (r + 6)})).Finite :=
    ((Finset.finite_toSet _).prod hL).image _
  refine (hT.insert ∅).subset ?_
  rintro X ⟨hXr, i, ul, rfl, hb⟩
  by_cases hne : (mcell i V ul).Nonempty
  · right
    refine ⟨(min i 4, ul), ⟨by simp, hb.1, fun u hu =>
      ⟨hb.subset hu, mcell_points_in_ball hS hb hXr hne hu⟩⟩, ?_⟩
    rcases le_total i 4 with h | h
    · simp [min_eq_left h]
    · simp only [min_eq_right h]
      rw [mcell_ge_four h, mcell_ge_four le_rfl]
  · left
    exact not_nonempty_iff_eq_empty.1 hne

/-- The Kepler conjecture, from the nonlinear inequalities, the classification of tame graphs,
and the six statements of the packing chapter that are proved in later files. -/
theorem kepler_conjecture_of_six (h : Flyspeck.TheNonlinearInequalities)
    (hclass : Tame.TameClassification) (k1 : KIZHLTL1_concl) (k2 : KIZHLTL2_concl)
    (k4 : KIZHLTL4_concl) (sg : SumGammaX_concl) (ox : OXLZLEZ_concl) (ts : TSKAJXY_concl) :
    KeplerConjecture :=
  kepler_conjecture_of_cells h hclass k1 k2 k4 sg finiteMcellSet ox ts

end Kepler.Sample
