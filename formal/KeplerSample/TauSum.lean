/-
Sample port: two sums of `tauVEF` at a node, of Flyspeck's `KCBLRQC`
(`tame/ssreflect/KCBLRQC-compiled.hl`).

* `tausum_triangles`: `p t3` is the sum of `tauVEF` over the triangles that meet the node;
* `tauVEF_nonneg`: `tauVEF` of a face is not negative (`contravening_lp_tau`);
* `tausum_upper_bound`: the sum of `tauVEF` over the faces that meet a node is at most `1.541`.

The second and third have the hypothesis `lpMainEstimate`.
-/
import KeplerSample.TauBounds

namespace Kepler.Sample
open Set Function Real

variable {V : Set Space}

/-- `tausum_triangles`. -/
theorem tausum_triangles (h : contravening V) {d : Space × Space}
    (hd : d ∈ (hypermapOfFan V (ESTD V)).dart) :
    ((hypermapOfFan V (ESTD V)).setOfTrianglesMeetingNode d).ncard * aTau (fun n => n = 3) V d =
      ∑ᶠ f ∈ {f | f ∈ (hypermapOfFan V (ESTD V)).setOfFaceMeetingNode d ∧ f.ncard = 3},
        tauVEF V (ESTD V) f := by
  have hS := JGTDEBU4 h
  have hset : {f | f ∈ (hypermapOfFan V (ESTD V)).setOfFaceMeetingNode d ∧ f.ncard = 3} =
      (hypermapOfFan V (ESTD V)).face ''
        (hypermapOfFan V (ESTD V)).nodeDarts (fun n => n = 3) d := by
    ext f
    constructor
    · rintro ⟨⟨y, ⟨-, hy⟩, rfl⟩, h3⟩
      exact ⟨y, ⟨hy, h3⟩, rfl⟩
    · rintro ⟨y, ⟨hy, h3⟩, rfl⟩
      exact ⟨⟨y, ⟨Hypermap.node_subset _ hd hy, hy⟩, rfl⟩, h3⟩
  rw [(type_card h hd).1, hset]
  unfold aTau
  rw [ncard_mul_div (Hypermap.nodeDarts_finite _ hd _),
    finsum_mem_image ((Hypermap.face_injOn_node _ hS hd).mono
      (show (hypermapOfFan V (ESTD V)).nodeDarts (fun n => n = 3) d ⊆
        (hypermapOfFan V (ESTD V)).node d from fun _ hy => hy.1))]

theorem dTame_nonneg (n : ℕ) : 0 ≤ dTame n := by
  unfold dTame tgt
  split_ifs <;> norm_num

/-- `tauVEF` of a face is not negative (`contravening_lp_tau`). -/
theorem tauVEF_nonneg (h : contravening V) (hmain : lpMainEstimate) {f : Set (Space × Space)}
    (hf : f ∈ (hypermapOfFan V (ESTD V)).faceSet) : 0 ≤ tauVEF V (ESTD V) f := by
  obtain ⟨x, hx, rfl⟩ := hf
  have h1 : tauVEF V (ESTD V) ((hypermapOfFan V (ESTD V)).face x) ≥
      dTame ((hypermapOfFan V (ESTD V)).face x).ncard := adm1 h hmain x hx
  exact (dTame_nonneg _).trans h1

/-- `tausum_upper_bound`. -/
theorem tausum_upper_bound (h : contravening V) (hmain : lpMainEstimate) {d : Space × Space}
    (hd : d ∈ (hypermapOfFan V (ESTD V)).dart) :
    ∑ᶠ f ∈ (hypermapOfFan V (ESTD V)).setOfFaceMeetingNode d, tauVEF V (ESTD V) f ≤
      1541 / 1000 := by
  have hFfin : (hypermapOfFan V (ESTD V)).faceSet.Finite :=
    finite_setOfOrbits (hypermapOfFan V (ESTD V)).finite_dart _
  have hsub : (hypermapOfFan V (ESTD V)).setOfFaceMeetingNode d ⊆
      (hypermapOfFan V (ESTD V)).faceSet := by
    rintro f ⟨y, ⟨hy, -⟩, rfl⟩
    exact ⟨y, hy, rfl⟩
  have htot := HRXEFDM h
  unfold faceSetOfFan at htot
  rw [← union_diff_cancel hsub,
    finsum_mem_union disjoint_sdiff_right (hFfin.subset hsub) (hFfin.diff)] at htot
  have hrest : 0 ≤ ∑ᶠ f ∈ (hypermapOfFan V (ESTD V)).faceSet \
      (hypermapOfFan V (ESTD V)).setOfFaceMeetingNode d, tauVEF V (ESTD V) f :=
    finsum_nonneg fun f => finsum_nonneg fun hf => tauVEF_nonneg h hmain hf.1
  have h2 := tau0_lt_tgt
  unfold tgt at h2
  linarith
