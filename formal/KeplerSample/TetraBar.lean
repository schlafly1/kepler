/-
The first half of the main statement, stage 42: four points with a small circumradius (for
`OXLZLEZ`; Flyspeck `HL_IMP_BARV`, `RAD_PI_IMP_WEDGE4` and part of `CC_3_PROPS` in
`packing/OXLZLEZ3.hl`, with other proofs).

* `tetra_barV`: a leaf `[u, v, a]` and a point `b` of `V`, not in a plane, with `rad2_x` of
  the six distances less than `2`, make a list `[u, v, a, b]` of `BarV V 3` with
  `hl < √2`.
* `LeafEnum.block_rad`: in a block without a 4-cell, when `u, v, f i, f (i + 1)` are
  positively oriented, `rad2_x` of their six distances is at least `2`.
-/
import KeplerSample.BlockAngle

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

local macro "tr" : tactic =>
  `(tactic| (simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, PiLp.neg_apply, smul_eq_mul]; ring))

/-- A point at equal distances from four points that are not in a plane. -/
theorem exists_equidist {u v a b : Space} (hT : triple (v - u) (a - u) (b - u) ≠ 0) :
    ∃ (y : Space) (ρ : ℝ), dist y u = ρ ∧ dist y v = ρ ∧ dist y a = ρ ∧ dist y b = ρ := by
  obtain ⟨p, hp⟩ : ∃ p, p = v - u := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = a - u := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = b - u := ⟨_, rfl⟩
  rw [← hp, ← hq, ← hr] at hT
  obtain ⟨w, hw⟩ : ∃ w : Space, w = (1 / (2 * triple p q r)) •
      (inner ℝ p p • cross q r + inner ℝ q q • cross r p + inner ℝ r r • cross p q) := ⟨_, rfl⟩
  have k1 : inner ℝ (inner ℝ p p • cross q r + inner ℝ q q • cross r p +
      inner ℝ r r • cross p q) p = inner ℝ p p * triple p q r := by tr
  have k2 : inner ℝ (inner ℝ p p • cross q r + inner ℝ q q • cross r p +
      inner ℝ r r • cross p q) q = inner ℝ q q * triple p q r := by tr
  have k3 : inner ℝ (inner ℝ p p • cross q r + inner ℝ q q • cross r p +
      inner ℝ r r • cross p q) r = inner ℝ r r * triple p q r := by tr
  have i1 : 2 * inner ℝ w p = inner ℝ p p := by
    rw [hw, real_inner_smul_left, k1]; field_simp
  have i2 : 2 * inner ℝ w q = inner ℝ q q := by
    rw [hw, real_inner_smul_left, k2]; field_simp
  have i3 : 2 * inner ℝ w r = inner ℝ r r := by
    rw [hw, real_inner_smul_left, k3]; field_simp
  have key : ∀ (x z : Space), z = x - u → 2 * inner ℝ w z = inner ℝ z z →
      dist (u + w) x = ‖w‖ := by
    intro x z hz hi
    have h2 : dist (u + w) x ^ 2 = ‖w‖ ^ 2 := by
      rw [dist_eq_norm, show u + w - x = w - z by rw [hz]; abel, norm_sub_sq_real,
        ← real_inner_self_eq_norm_sq z]
      linarith
    exact (sq_eq_sq₀ dist_nonneg (norm_nonneg _)).1 h2
  refine ⟨u + w, ‖w‖, ?_, key v p hp i1, key a q hq i2, key b r hr i3⟩
  rw [dist_eq_norm, add_sub_cancel_left]

set_option maxHeartbeats 1600000 in
/-- `HL_IMP_BARV`. -/
theorem tetra_barV {V : Set Space} (hP : Packing V) {u v a b : Space}
    (hleaf : Leaf V [u, v, a]) (hbV : b ∈ V) (hT : triple (v - u) (a - u) (b - u) ≠ 0)
    (hr : Flyspeck.rad2_x (dist u v * dist u v) (dist u a * dist u a) (dist u b * dist u b)
      (dist a b * dist a b) (dist v b * dist v b) (dist v a * dist v a) < 2) :
    BarV V 3 [u, v, a, b] ∧ hl [u, v, a, b] < √2 := by
  obtain ⟨hu, hv, ha, -, -, -⟩ := leaf_basic hP hleaf
  obtain ⟨y, ρ, y0, y1, y2, y3⟩ := exists_equidist hT
  have hsub : ∀ x ∈ [u, v, a, b], x ∈ V := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hy : ∀ x ∈ ({x | x ∈ [u, v, a, b]} : Set Space), dist y x = ρ := by
    intro x hx
    simp only [mem_setOf_eq, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  obtain ⟨c, R, hc⟩ := exists_isCC (S := {x | x ∈ [u, v, a, b]}) (u0 := u) (by simp) hy
  have hcu : dist c u = R := hc.2 u (by simp)
  have hR0 : 0 ≤ R := by rw [← hcu]; exact dist_nonneg
  have hR2 : R ^ 2 < 2 := by
    rw [← circum_rad2 hcu (hc.2 v (by simp)) (hc.2 a (by simp)) (hc.2 b (by simp)) hT]
    exact hr
  have hRs : R < √2 := (Real.lt_sqrt hR0).2 hR2
  have hhl : hl [u, v, a, b] = R := by
    unfold hl
    exact hc.radV_eq ⟨u, by simp⟩
  refine ⟨⟨rfl, ?_⟩, by rw [hhl]; exact hRs⟩
  intro vl hvl hpos
  by_cases hlen : vl.length ≤ 3
  · have hpre : vl <+: [u, v, a] :=
      List.prefix_of_prefix_length_le hvl (⟨[b], rfl⟩ : [u, v, a] <+: [u, v, a, b])
        (by simpa using hlen)
    exact hleaf.1.2 vl hpre hpos
  · have hl4 := hvl.length_le
    have e : vl = [u, v, a, b] := hvl.eq_of_length (by simp at hl4 ⊢; omega)
    rw [e]
    obtain ⟨hmem, hspan⟩ := voronoi_span hP (by simp) hsub hc hR0 hR2
    have horth : (vectorSpan ℝ ({x | x ∈ [u, v, a, b]} : Set Space))ᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro z hz
      rw [Submodule.mem_orthogonal] at hz
      have m : ∀ x ∈ [u, v, a, b], inner ℝ z (x - u) = 0 := by
        intro x hx
        have := vsub_mem_vectorSpan ℝ (show x ∈ ({x | x ∈ [u, v, a, b]} : Set Space) from hx)
          (show u ∈ ({x | x ∈ [u, v, a, b]} : Set Space) by simp)
        rw [vsub_eq_sub] at this
        rw [real_inner_comm]
        exact hz _ this
      have key := tri_dual (v - u) (a - u) (b - u) z
      rw [m v (by simp), m a (by simp), m b (by simp)] at key
      simp only [zero_smul, add_zero] at key
      rcases smul_eq_zero.1 key with h | h
      · exact absurd h hT
      · exact h
    refine nondg_of (fun x hx => hsub x hx) ⟨c, hmem⟩ ?_
    rw [hspan, horth, finrank_bot]
    rfl

namespace LeafEnum

variable {V : Set Space} {u v : Space} {n : ℕ} {f : ℕ → Space}

/-- In a block without a 4-cell the circumradius of `u, v, f i, f (i + 1)` is at least
`√2`. -/
theorem block_rad (E : LeafEnum V u v n f) (hP : Packing V) (hS : Saturated V) {i : ℕ}
    (hi : i < n) (h4 : ¬ E.four0 i)
    (hT : 0 < triple (v - u) (f i - u) (f (i + 1) - u)) :
    2 ≤ Flyspeck.rad2_x (dist u v * dist u v) (dist u (f i) * dist u (f i))
      (dist u (f (i + 1)) * dist u (f (i + 1))) (dist (f i) (f (i + 1)) * dist (f i) (f (i + 1)))
      (dist v (f (i + 1)) * dist v (f (i + 1))) (dist v (f i) * dist v (f i)) := by
  by_contra hc
  push Not at hc
  obtain ⟨-, -, hbV, -, -, -⟩ := leaf_basic hP (E.leaf hP (i + 1))
  obtain ⟨hb, hh⟩ := tetra_barV hP (E.leaf hP i) hbV hT.ne' hc
  obtain ⟨-, hE, hw⟩ := four_cell_ok hP hb hh
  have hs := startAz_eq (leaf_nc hP hS (E.leaf hP 0)) (w0 := f 0) ⟨hw, hT⟩
  exact h4 ⟨f i, f (i + 1), hb, hh, E.starts_in_block hi hE hs⟩

end LeafEnum

end Kepler.Sample
