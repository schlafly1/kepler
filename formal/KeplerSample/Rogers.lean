/-
Sample port: Flyspeck `text_formalization/packing/Rogers.hl`, lines 30-170 (Lemma [KHEJKCI]: the
Voronoi cell of a list is a face of the Voronoi cell of its first point), with the definitions
of `general/sphere.hl` that it needs (`voronoi_closed`, `voronoi_set`, `voronoi_list`,
`voronoi_nondg`, `initial_sublist`, `barV`) and HOL Light's `face_of` and `aff_dim`.
-/
import Kepler.Statement

namespace Kepler.Sample
open Set

/-- `voronoi_closed S v = { x | !w. S w ==> dist(x,v) <= dist(x,w) }`. -/
def voronoiClosed (S : Set Space) (v : Space) : Set Space := {x | ∀ w ∈ S, dist x v ≤ dist x w}

/-- `voronoi_set V W = INTERS { voronoi_closed V v | v IN W }`. -/
def voronoiSet (V W : Set Space) : Set Space := ⋂ v ∈ W, voronoiClosed V v

/-- `voronoi_list V wl = voronoi_set V (set_of_list wl)`. -/
def voronoiList (V : Set Space) (wl : List Space) : Set Space := voronoiSet V {v | v ∈ wl}

/-- HOL Light's `aff_dim`: the dimension of the affine hull, and `-1` for the empty set. -/
noncomputable def affDim (s : Set Space) : ℤ := by
  classical exact if s = ∅ then -1 else (Module.finrank ℝ (vectorSpan ℝ s) : ℤ)

/-- `voronoi_nondg`. -/
def VoronoiNondg (V : Set Space) (ul : List Space) : Prop :=
  ul.length < 5 ∧ {v | v ∈ ul} ⊆ V ∧ affDim (voronoiList V ul) + ul.length = 4

/-- `barV V k ul`; `initial_sublist vl ul` is `vl <+: ul`. -/
def BarV (V : Set Space) (k : ℕ) (ul : List Space) : Prop :=
  ul.length = k + 1 ∧ ∀ vl : List Space, vl <+: ul → 0 < vl.length → VoronoiNondg V vl

/-- HOL Light's `t face_of s`. -/
def FaceOf (t s : Set Space) : Prop :=
  t ⊆ s ∧ Convex ℝ t ∧
    ∀ a b x, a ∈ s → b ∈ s → x ∈ t → x ∈ openSegment ℝ a b → a ∈ t ∧ b ∈ t

theorem dist_le_dist_iff (x v w : Space) :
    dist x v ≤ dist x w ↔ inner ℝ (w - v) x ≤ (‖w‖ ^ 2 - ‖v‖ ^ 2) / 2 := by
  rw [← abs_of_nonneg (dist_nonneg (x := x) (y := v)), ← abs_of_nonneg (dist_nonneg (x := x) (y := w)),
    ← sq_le_sq, dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real, inner_sub_left,
    real_inner_comm x w, real_inner_comm x v]
  constructor <;> intro h <;> linarith

theorem convex_voronoiClosed (V : Set Space) (v : Space) : Convex ℝ (voronoiClosed V v) := by
  have : voronoiClosed V v = ⋂ w ∈ V, {x | inner ℝ (w - v) x ≤ (‖w‖ ^ 2 - ‖v‖ ^ 2) / 2} := by
    ext x; simp [voronoiClosed, dist_le_dist_iff]
  rw [this]
  exact convex_iInter₂ fun w _ => convex_halfSpace_le (innerₛₗ ℝ (w - v)).isLinear _

theorem convex_voronoiSet (V W : Set Space) : Convex ℝ (voronoiSet V W) :=
  convex_iInter₂ fun v _ => convex_voronoiClosed V v

/-- One endpoint of a segment through a point of the smaller cell lies in that cell. -/
theorem voronoi_endpoint {V W W' : Set Space} {u0 : Space} (hu0 : u0 ∈ W) (hWW : W ⊆ W')
    (hV : W' ⊆ V) {a b : Space} (ha : a ∈ voronoiSet V W) (hb : b ∈ voronoiSet V W)
    {ta tb : ℝ} (hta : 0 < ta) (htb : 0 < tb) (hab : ta + tb = 1)
    (hx : ta • a + tb • b ∈ voronoiSet V W') : a ∈ voronoiSet V W' := by
  simp only [voronoiSet, mem_iInter] at ha hb hx ⊢
  intro v hv w hw
  have ha0 := (dist_le_dist_iff a u0 v).1 (ha u0 hu0 v (hV hv))
  have hb0 := (dist_le_dist_iff b u0 v).1 (hb u0 hu0 v (hV hv))
  have hx0 := (dist_le_dist_iff _ v u0).1 (hx v hv u0 (hV (hWW hu0)))
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
    ← neg_sub v u0, inner_neg_left, inner_neg_left] at hx0
  set p := inner ℝ (v - u0) a
  set q := inner ℝ (v - u0) b
  set c := (‖v‖ ^ 2 - ‖u0‖ ^ 2) / 2
  have h1 : 0 ≤ ta * (c - p) := mul_nonneg hta.le (by linarith)
  have h2 : 0 ≤ tb * (c - q) := mul_nonneg htb.le (by linarith)
  have h3 : ta * (c - p) + tb * (c - q) = c - (ta * p + tb * q) := by linear_combination c * hab
  have hc : (‖u0‖ ^ 2 - ‖v‖ ^ 2) / 2 = -c := by simp only [c]; ring
  rw [hc] at hx0
  have h4 : ta * (c - p) = 0 := by linarith
  have h5 : c - p = 0 := (mul_eq_zero.1 h4).resolve_left hta.ne'
  have h6 : dist a v ≤ dist a u0 := by
    rw [dist_le_dist_iff, ← neg_sub v u0, inner_neg_left]
    rw [hc]
    change -p ≤ _
    linarith
  exact h6.trans (ha u0 hu0 w hw)

theorem faceOf_voronoiSet {V W W' : Set Space} {u0 : Space} (hu0 : u0 ∈ W) (hWW : W ⊆ W')
    (hV : W' ⊆ V) : FaceOf (voronoiSet V W') (voronoiSet V W) := by
  refine ⟨biInter_subset_biInter_left hWW, convex_voronoiSet V W', ?_⟩
  rintro a b x ha hb hx ⟨ta, tb, hta, htb, hab, rfl⟩
  refine ⟨voronoi_endpoint hu0 hWW hV ha hb hta htb hab hx, ?_⟩
  rw [add_comm] at hab hx
  exact voronoi_endpoint hu0 hWW hV hb ha htb hta hab hx

theorem BarV.subset {V : Set Space} {k : ℕ} {ul : List Space} (h : BarV V k ul) :
    {v | v ∈ ul} ⊆ V :=
  (h.2 ul List.prefix_rfl (by rw [h.1]; omega)).2.1

/-- Flyspeck `KHEJKCI_GEN`.  (Flyspeck assumes `saturated V` and `packing V`, which are not
needed.) -/
theorem KHEJKCI_GEN {V : Set Space} {k r : ℕ} {ul vl : List Space} (hu : BarV V k ul)
    (hv : BarV V r vl) (h : ul <+: vl) : FaceOf (voronoiList V vl) (voronoiList V ul) := by
  obtain ⟨u0, tl, rfl⟩ : ∃ u0 tl, ul = u0 :: tl := by
    cases ul with
    | nil => have := hu.1; simp at this
    | cons a l => exact ⟨a, l, rfl⟩
  exact faceOf_voronoiSet (u0 := u0) (by simp) (fun x hx => h.subset hx) hv.subset

/-- Lemma [KHEJKCI]. -/
theorem KHEJKCI {V : Set Space} {k : ℕ} {ul : List Space} (hu : BarV V k ul) :
    FaceOf (voronoiList V ul) (voronoiClosed V ul.headI) := by
  obtain ⟨u0, tl, rfl⟩ : ∃ u0 tl, ul = u0 :: tl := by
    cases ul with
    | nil => have := hu.1; simp at this
    | cons a l => exact ⟨a, l, rfl⟩
  have : voronoiClosed V u0 = voronoiSet V {u0} := by simp [voronoiSet]
  rw [List.headI_cons, this]
  exact faceOf_voronoiSet (u0 := u0) rfl (by simp) hu.subset

end Kepler.Sample
