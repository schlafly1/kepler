/-
Sample port: Flyspeck `text_formalization/packing/pack1.hl`, lines 32-319
(Lemma 5.1 [KIUMVTC] and Lemma 5.2 [DRUQUFE]).
-/
import Kepler.Statement

namespace Kepler.Sample
open Metric Set MeasureTheory

/-- Flyspeck `voronoi_open S v = { x | !w. S w /\ ~(w=v) ==> dist(x,v) < dist(x,w) }`. -/
def voronoiOpen (S : Set Space) (v : Space) : Set Space :=
  {x | ∀ w ∈ S, w ≠ v → dist x v < dist x w}

/-- Flyspeck `saturated S = (!x. ?y. y IN S /\ dist(x,y) < &2)`. -/
def Saturated (S : Set Space) : Prop := ∀ x, ∃ y ∈ S, dist x y < 2

/-- Lemma 5.1 [KIUMVTC]: a packing has finitely many points in a ball.
(Flyspeck has the hypothesis `&0 <= r`, which is not needed.) -/
theorem KIUMVTC (p : Space) (r : ℝ) {S : Set Space} (hS : Packing S) :
    (S ∩ ball p r).Finite := by
  obtain ⟨t, -, ht, hcov⟩ :=
    finite_cover_balls_of_compact (isCompact_closedBall p r) (zero_lt_one' ℝ)
  refine (ht.biUnion (fun c _ => Set.Subsingleton.finite (s := S ∩ ball c 1) ?_)).subset ?_
  · rintro x ⟨hx, hxc⟩ y ⟨hy, hyc⟩
    by_contra hne
    have h2 := hS x hx y hy hne
    have h3 := dist_triangle_right x y c
    rw [mem_ball] at hxc hyc
    linarith
  · rintro x ⟨hx, hxp⟩
    have := hcov (ball_subset_closedBall hxp)
    simp only [mem_iUnion, exists_prop] at this ⊢
    obtain ⟨c, hc, hxc⟩ := this
    exact ⟨c, hc, hx, hxc⟩

/-- Flyspeck `nua_kg_version2`: the points nearer to `v` than to `w` form an open half-space. -/
theorem dist_lt_dist_iff (x v w : Space) :
    dist x v < dist x w ↔ inner ℝ (w - v) x < (‖w‖ ^ 2 - ‖v‖ ^ 2) / 2 := by
  rw [← abs_of_nonneg (dist_nonneg (x := x) (y := v)), ← abs_of_nonneg (dist_nonneg (x := x) (y := w)),
    ← sq_lt_sq, dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real, inner_sub_left,
    real_inner_comm x w, real_inner_comm x v]
  constructor <;> intro h <;> linarith

/-- Flyspeck `convex_voronoi`. -/
theorem convex_voronoiOpen (S : Set Space) (v : Space) : Convex ℝ (voronoiOpen S v) := by
  have : voronoiOpen S v = ⋂ w ∈ {w | w ∈ S ∧ w ≠ v},
      {x | inner ℝ (w - v) x < (‖w‖ ^ 2 - ‖v‖ ^ 2) / 2} := by
    ext x; simp [voronoiOpen, dist_lt_dist_iff]
  rw [this]
  refine convex_iInter₂ fun w _ => ?_
  exact convex_halfSpace_lt (innerₛₗ ℝ (w - v)).isLinear _

/-- Flyspeck `voronoi_in_ball` (there with the hypothesis `packing S`, which is not needed). -/
theorem voronoiOpen_subset_ball {S : Set Space} (hs : Saturated S) (v : Space) :
    voronoiOpen S v ⊆ ball v 2 := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hs x
  by_cases h : y = v
  · subst h; exact hxy
  · exact lt_trans (hx y hy h) hxy

/-- Flyspeck `bound_voronoi`. -/
theorem isBounded_voronoiOpen {S : Set Space} (hs : Saturated S) (v : Space) :
    Bornology.IsBounded (voronoiOpen S v) :=
  isBounded_ball.subset (voronoiOpen_subset_ball hs v)

/-- Flyspeck `open_voronoi`.  Flyspeck argues with sequences; here the cell is the intersection of
the ball of radius 2 with the finitely many half-spaces of the points of `S` in the ball of
radius 4. -/
theorem isOpen_voronoiOpen {S : Set Space} (hp : Packing S) (hs : Saturated S) (v : Space) :
    IsOpen (voronoiOpen S v) := by
  have : voronoiOpen S v = ball v 2 ∩ ⋂ w ∈ {w | w ∈ S ∩ ball v 4 ∧ w ≠ v},
      {x | dist x v < dist x w} := by
    ext x
    constructor
    · intro hx
      refine ⟨voronoiOpen_subset_ball hs v hx, ?_⟩
      simp only [mem_iInter]
      exact fun w hw => hx w hw.1.1 hw.2
    · rintro ⟨hx2, hx⟩ w hw hwv
      simp only [mem_iInter] at hx
      by_cases h4 : w ∈ ball v 4
      · exact hx w ⟨⟨hw, h4⟩, hwv⟩
      · rw [mem_ball] at hx2 h4
        have := dist_triangle_left w v x
        linarith
  rw [this]
  refine isOpen_ball.inter (Set.Finite.isOpen_biInter ?_ fun w _ => ?_)
  · exact (KIUMVTC v 4 hp).subset fun w hw => hw.1
  · exact isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)

/-- Lemma 5.2 [DRUQUFE].  HOL Light's `measurable` (the set has a Lebesgue measure) is rendered as
measurable with finite volume. -/
theorem DRUQUFE {S : Set Space} (hp : Packing S) (hs : Saturated S) (v : Space) :
    Convex ℝ (voronoiOpen S v) ∧ Bornology.IsBounded (voronoiOpen S v) ∧
      IsOpen (voronoiOpen S v) ∧ MeasurableSet (voronoiOpen S v) ∧ volume (voronoiOpen S v) < ⊤ :=
  ⟨convex_voronoiOpen S v, isBounded_voronoiOpen hs v, isOpen_voronoiOpen hp hs v,
    (isOpen_voronoiOpen hp hs v).measurableSet, (isBounded_voronoiOpen hs v).measure_lt_top⟩

end Kepler.Sample
