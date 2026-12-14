/-
Sample port: `INTERSECTION_LEMMA` of Flyspeck `text_formalization/local/local_lemmas.hl`
(line 2261, a proof of 270 lines), with the definitions `affsign`, `aff_gt`, `aff_lt`, `conv0`
of `general/sphere.hl`.

Let `u - x` be a combination of `v - x` and `w - x` with negative coefficients.  Then every line
through `x` in the plane of `x, v, w` meets the open segment between two of `u, v, w`.
-/
import Mathlib

namespace Kepler.Sample
open Set

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Flyspeck `affsign sgn s t = {v | ?f. v = vsum (s UNION t) (\w. f w % w) /\
(!w. t w ==> sgn (f w)) /\ sum (s UNION t) f = &1}`. -/
def affsign (sgn : ℝ → Prop) (s t : Set E) : Set E :=
  {v | ∃ f : E → ℝ, v = ∑ᶠ w ∈ s ∪ t, f w • w ∧ (∀ w ∈ t, sgn (f w)) ∧ ∑ᶠ w ∈ s ∪ t, f w = 1}

/-- `aff_gt = affsign sgn_gt`. -/
def affGt (s t : Set E) : Set E := affsign (fun r => 0 < r) s t

/-- `aff_lt = affsign sgn_lt`. -/
def affLt (s t : Set E) : Set E := affsign (fun r => r < 0) s t

/-- `conv0 S = affsign sgn_gt {} S`. -/
def conv0 (S : Set E) : Set E := affsign (fun r => 0 < r) ∅ S

/-! ### The sets in terms of coefficients -/

theorem mem_affGt_1_2 {x v w p : E} (hxv : x ≠ v) (hxw : x ≠ w) (hp : p ∈ affGt {x} {v, w}) :
    ∃ t1 t2 t3 : ℝ, 0 < t2 ∧ 0 < t3 ∧ t1 + t2 + t3 = 1 ∧ p = t1 • x + t2 • v + t3 • w := by
  obtain ⟨f, rfl, hs, h1⟩ := hp
  have hu : ({x} ∪ {v, w} : Set E) = {x, v, w} := singleton_union
  rw [hu] at h1 ⊢
  by_cases hvw : v = w
  · subst hvw
    have h2 : ({x, v, v} : Set E) = {x, v} := by simp
    have hv := hs v (by simp)
    rw [h2, finsum_mem_pair hxv] at h1
    rw [h2, finsum_mem_pair hxv]
    refine ⟨f x, f v / 2, f v / 2, by linarith, by linarith, by linarith, ?_⟩
    rw [add_assoc, ← add_smul, add_halves]
  · have hx : x ∉ ({v, w} : Set E) := by simp [hxv, hxw]
    rw [finsum_mem_insert _ hx (toFinite _), finsum_mem_pair hvw] at h1
    rw [finsum_mem_insert _ hx (toFinite _), finsum_mem_pair hvw]
    exact ⟨f x, f v, f w, hs v (by simp), hs w (by simp), by linarith, by rw [add_assoc]⟩

theorem mem_affLt_1_1 {x u p : E} (hxu : x ≠ u) (hp : p ∈ affLt {x} {u}) :
    ∃ s1 s2 : ℝ, s2 < 0 ∧ s1 + s2 = 1 ∧ p = s1 • x + s2 • u := by
  obtain ⟨f, rfl, hs, h1⟩ := hp
  have hu : ({x} ∪ {u} : Set E) = {x, u} := singleton_union
  rw [hu, finsum_mem_pair hxu] at h1
  rw [hu, finsum_mem_pair hxu]
  exact ⟨f x, f u, hs u rfl, h1, rfl⟩

theorem mem_conv0_pair {a b : E} {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1) :
    s • a + t • b ∈ conv0 {a, b} := by
  classical
  by_cases hab : a = b
  · subst hab
    refine ⟨fun _ => 1, ?_, fun _ _ => one_pos, ?_⟩
    · rw [← add_smul, hst, one_smul]; simp
    · simp
  · refine ⟨fun y => if y = a then s else t, ?_, ?_, ?_⟩
    · rw [empty_union, finsum_mem_pair hab]; simp [Ne.symm hab]
    · intro y _
      dsimp only
      split_ifs <;> assumption
    · rw [empty_union, finsum_mem_pair hab]; simp [Ne.symm hab, hst]

/-! ### The cases -/

/-- The line meets the open segment from `v` to `w`. -/
theorem meets_vw {x v w z : E} {b c : ℝ} (hz : z = x + b • (v - x) + c • (w - x))
    (hbc : 0 < b * c) : ∃ t, t ∈ affineSpan ℝ {x, z} ∧ t ∈ conv0 {v, w} := by
  have hsum : b + c ≠ 0 := by
    intro h
    have : c = -b := by linarith
    rw [this] at hbc
    nlinarith [sq_nonneg b]
  have hs : 0 < b / (b + c) := by
    rcases lt_or_gt_of_ne hsum with h | h
    · have hb : b < 0 := by nlinarith
      exact div_pos_of_neg_of_neg hb h
    · have hb : 0 < b := by nlinarith
      exact div_pos hb h
  have ht : 0 < c / (b + c) := by
    rcases lt_or_gt_of_ne hsum with h | h
    · have hc : c < 0 := by nlinarith
      exact div_pos_of_neg_of_neg hc h
    · have hc : 0 < c := by nlinarith
      exact div_pos hc h
  have hst : b / (b + c) + c / (b + c) = 1 := by field_simp
  refine ⟨(b / (b + c)) • v + (c / (b + c)) • w, ?_, mem_conv0_pair hs ht hst⟩
  have e : (b / (b + c)) • v + (c / (b + c)) • w = AffineMap.lineMap x z (1 / (b + c)) := by
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, hz, add_assoc, add_sub_cancel_left,
      smul_add, smul_smul, smul_smul, one_div_mul_eq_div, one_div_mul_eq_div]
    have ht' : c / (b + c) = 1 - b / (b + c) := by linarith
    rw [ht']
    module
  rw [e]
  exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

/-- The line meets the open segment from `u` to `w`. -/
theorem meets_uw {x u v w z : E} {p q b c e : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hu : u = x - p • (v - x) - q • (w - x)) (he : e ≠ 0)
    (hz : z = x + e • (b • (v - x) + c • (w - x))) (hb : 0 < b) (hc : c ≤ 0) :
    ∃ t, t ∈ affineSpan ℝ {x, z} ∧ t ∈ conv0 {u, w} := by
  set D := b * (1 + q) - c * p with hD
  have hDpos : 0 < D := by nlinarith [mul_pos hb hq, mul_nonneg (neg_nonneg.2 hc) hp.le]
  have hs : 0 < b / D := div_pos hb hDpos
  have h1s : 0 < 1 - b / D := by
    rw [sub_pos, div_lt_one hDpos]
    nlinarith [mul_pos hb hq, mul_nonneg (neg_nonneg.2 hc) hp.le]
  refine ⟨(b / D) • u + (1 - b / D) • w, ?_, mem_conv0_pair hs h1s (by ring)⟩
  have e1 : -p / D * b = -(b / D * p) := by ring
  have e2 : -p / D * c = 1 - b / D - b / D * q := by
    field_simp
    rw [hD]; ring
  have key : (b / D) • u + (1 - b / D) • w = AffineMap.lineMap x z (-p / D / e) := by
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, hz, add_sub_cancel_left, smul_smul,
      div_mul_cancel₀ _ he, smul_add, smul_smul, smul_smul, e1, e2, hu]
    module
  rw [key]
  exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

/-- The line meets the open segment from `u` to `v`. -/
theorem meets_uv {x u v w z : E} {p q b c e : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hu : u = x - p • (v - x) - q • (w - x)) (he : e ≠ 0)
    (hz : z = x + e • (b • (v - x) + c • (w - x))) (hb : b ≤ 0) (hc : 0 < c) :
    ∃ t, t ∈ affineSpan ℝ {x, z} ∧ t ∈ conv0 {u, v} :=
  meets_uw hq hp (by rw [hu]; abel) he (by rw [hz, add_comm (b • (v - x))]) hc hb

/-- Flyspeck `INTERSECTION_LEMMA`. -/
theorem INTERSECTION_LEMMA {x u v w z : E} (hzx : z ≠ x) (hd : Disjoint ({x} : Set E) {v, w})
    (hxu : x ≠ u) (hne : affGt {x} {v, w} ∩ affLt {x} {u} ≠ ∅)
    (hz : z ∈ affineSpan ℝ ({x, v, w} : Set E)) :
    ∃ a b t, ({a, b} : Set E) ⊆ {u, v, w} ∧ t ∈ (affineSpan ℝ {x, z} : Set E) ∩ conv0 {a, b} := by
  have hxvw : x ≠ v ∧ x ≠ w := by
    rw [disjoint_singleton_left] at hd
    simpa [not_or] using hd
  obtain ⟨hxv, hxw⟩ := hxvw
  obtain ⟨P, hP1, hP2⟩ := nonempty_iff_ne_empty.2 hne
  obtain ⟨t1, t2, t3, ht2, ht3, ht, hPt⟩ := mem_affGt_1_2 hxv hxw hP1
  obtain ⟨s1, s2, hs2, hs, hPs⟩ := mem_affLt_1_1 hxu hP2
  -- `u - x` is a combination of `v - x` and `w - x` with negative coefficients
  have hp : 0 < -t2 / s2 := div_pos_of_neg_of_neg (by linarith) hs2
  have hq : 0 < -t3 / s2 := div_pos_of_neg_of_neg (by linarith) hs2
  have hu : u = x - (-t2 / s2) • (v - x) - (-t3 / s2) • (w - x) := by
    have h1 : s2 • u = (t1 - s1) • x + t2 • v + t3 • w := by
      have := hPt.symm.trans hPs
      calc s2 • u = (s1 • x + s2 • u) - s1 • x := by abel
        _ = (t1 • x + t2 • v + t3 • w) - s1 • x := by rw [← this]
        _ = _ := by rw [sub_smul]; abel
    apply smul_right_injective E hs2.ne
    show s2 • u = s2 • (x - (-t2 / s2) • (v - x) - (-t3 / s2) • (w - x))
    have e1 : s2 * (-t2 / s2) = -t2 := by
      rw [mul_div_assoc']; exact mul_div_cancel_left₀ _ hs2.ne
    have e2 : s2 * (-t3 / s2) = -t3 := by
      rw [mul_div_assoc']; exact mul_div_cancel_left₀ _ hs2.ne
    have e3 : t1 - s1 = s2 - t2 - t3 := by linarith
    rw [h1, smul_sub, smul_sub, smul_smul, smul_smul, e1, e2, e3]
    module
  -- `z - x` is a combination of `v - x` and `w - x`
  obtain ⟨b, c, hzbc⟩ : ∃ b c : ℝ, z = x + b • (v - x) + c • (w - x) := by
    have h1 : z - x ∈ vectorSpan ℝ ({x, v, w} : Set E) :=
      vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan hz
        (subset_affineSpan ℝ _ (by simp))
    rw [vectorSpan_eq_span_vsub_set_right ℝ (show x ∈ ({x, v, w} : Set E) by simp)] at h1
    have h2 : ((· -ᵥ x) '' ({x, v, w} : Set E)) = {0, v - x, w - x} := by
      simp [image_insert_eq]
    rw [h2, Submodule.mem_span_insert] at h1
    obtain ⟨a, y, hy, hzy⟩ := h1
    obtain ⟨b, c, rfl⟩ := Submodule.mem_span_pair.1 hy
    exact ⟨b, c, by rw [add_assoc, ← sub_eq_iff_eq_add', hzy]; simp⟩
  have hz1 : z = x + (1 : ℝ) • (b • (v - x) + c • (w - x)) := by rw [hzbc, one_smul, add_assoc]
  have hz2 : z = x + (-1 : ℝ) • ((-b) • (v - x) + (-c) • (w - x)) := by rw [hzbc]; module
  have vw : 0 < b * c → ∃ a b t, ({a, b} : Set E) ⊆ {u, v, w} ∧
      t ∈ (affineSpan ℝ {x, z} : Set E) ∩ conv0 {a, b} := fun h => by
    obtain ⟨t, h1, h2⟩ := meets_vw hzbc h
    exact ⟨v, w, t, by simp, h1, h2⟩
  have uw : (∃ t, t ∈ affineSpan ℝ {x, z} ∧ t ∈ conv0 {u, w}) → ∃ a b t,
      ({a, b} : Set E) ⊆ {u, v, w} ∧ t ∈ (affineSpan ℝ {x, z} : Set E) ∩ conv0 {a, b} := by
    rintro ⟨t, h1, h2⟩
    exact ⟨u, w, t, by simp [insert_subset_iff], h1, h2⟩
  have uv : (∃ t, t ∈ affineSpan ℝ {x, z} ∧ t ∈ conv0 {u, v}) → ∃ a b t,
      ({a, b} : Set E) ⊆ {u, v, w} ∧ t ∈ (affineSpan ℝ {x, z} : Set E) ∩ conv0 {a, b} := by
    rintro ⟨t, h1, h2⟩
    exact ⟨u, v, t, by simp [insert_subset_iff], h1, h2⟩
  have m1 : (-1 : ℝ) ≠ 0 := by norm_num
  rcases lt_trichotomy b 0 with hb | hb | hb <;> rcases lt_trichotomy c 0 with hc | hc | hc
  · exact vw (mul_pos_of_neg_of_neg hb hc)
  · exact uw (meets_uw hp hq hu m1 hz2 (by linarith) (by linarith))
  · exact uw (meets_uw hp hq hu m1 hz2 (by linarith) (by linarith))
  · exact uv (meets_uv hp hq hu m1 hz2 (by linarith) (by linarith))
  · exact absurd (by rw [hzbc, hb, hc]; simp) hzx
  · exact uv (meets_uv hp hq hu one_ne_zero hz1 (by linarith) hc)
  · exact uw (meets_uw hp hq hu one_ne_zero hz1 hb (by linarith))
  · exact uw (meets_uw hp hq hu one_ne_zero hz1 hb (by linarith))
  · exact vw (mul_pos hb hc)

end Kepler.Sample
