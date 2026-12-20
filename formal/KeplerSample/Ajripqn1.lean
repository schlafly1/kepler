/-
The first half of the main statement, stage 15: a point of a cell is in the Rogers simplex of a
rearrangement of the list, with the same cell (towards `packing/AJRIPQN.hl`).

* `mem_affGe_four`: the points of `aff_ge {a, b} {c, d}` as combinations;
* `closestPoint_inner`: the inequality of the closest point of a convex set;
* `om1_mid`: the point `ω1` is the middle of the first two points, when `hl [u0, u1] < √2`;
* `wedge_core`, `mcell2_sub_rogers`: a point of `mcell2 V ul` that is not nearer to the second
  point than to the first is in the Rogers simplex of `ul`;
* `barV_rearr`: the list with its first `i` points rearranged is in `barV V 3`, when the first
  `i` points have a circumradius less than `√2`;
* `mcell_sub_rogers`: a point of `mcell i V ul`, `i ≤ 4`, is in `rogers V vl` for a
  rearrangement `vl` of `ul` in `barV V 3` with `mcell i V vl = mcell i V ul`, that rearranges
  the first `i` points.
The proofs are not Flyspeck's.
-/
import KeplerSample.Rvfxzbu

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

/-! ### The points of `aff_ge {a, b} {c, d}` -/

theorem mem_affGe_four {a b c d x : Space} (hx : x ∈ affGe {a, b} {c, d}) :
    ∃ α β γ δ : ℝ, 0 ≤ γ ∧ 0 ≤ δ ∧ α + β + γ + δ = 1 ∧
      x = α • a + β • b + γ • c + δ • d := by
  classical
  obtain ⟨f, rfl, hf, hf1⟩ := hx
  have hfin : (({a, b} : Set Space) ∪ {c, d}).Finite := Set.toFinite _
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hf1
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  obtain ⟨pts, hpts⟩ : ∃ pts : Fin 4 → Space, pts = ![a, b, c, d] := ⟨_, rfl⟩
  have p0 : pts 0 = a := by rw [hpts]; rfl
  have p1 : pts 1 = b := by rw [hpts]; rfl
  have p2 : pts 2 = c := by rw [hpts]; rfl
  have p3 : pts 3 = d := by rw [hpts]; rfl
  have hmem : ∀ i, pts i ∈ hfin.toFinset := by
    intro i
    rw [Set.Finite.mem_toFinset]
    fin_cases i
    · show pts 0 ∈ _
      rw [p0]; simp
    · show pts 1 ∈ _
      rw [p1]; simp
    · show pts 2 ∈ _
      rw [p2]; simp
    · show pts 3 ∈ _
      rw [p3]; simp
  have hex : ∀ w ∈ hfin.toFinset, ∃ i, pts i = w := by
    intro w hw
    rw [Set.Finite.mem_toFinset] at hw
    rcases hw with (h | h) | (h | h)
    · exact ⟨0, by rw [p0, h]⟩
    · exact ⟨1, by rw [p1, h]⟩
    · exact ⟨2, by rw [p2, h]⟩
    · exact ⟨3, by rw [p3, h]⟩
  obtain ⟨r, hr⟩ : ∃ r : Space → Fin 4, ∀ w ∈ hfin.toFinset, pts (r w) = w := by
    refine ⟨fun w => if h : ∃ i, pts i = w then Classical.choose h else 0, fun w hw => ?_⟩
    have h := hex w hw
    simp only [dif_pos h]
    exact Classical.choose_spec h
  have key : ∀ {M : Type} [AddCommMonoid M] (G : Space → M),
      ∑ w ∈ hfin.toFinset, G w = ∑ i : Fin 4, if r (pts i) = i then G (pts i) else 0 := by
    intro M _ G
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := hfin.toFinset) (g := pts)
      (fun i _ => hmem i)]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [Finset.sum_filter]
    have h3 : ∀ i : Fin 4,
        (if pts i = w then (if r (pts i) = i then G (pts i) else 0) else 0) =
          if r w = i then G w else 0 := by
      intro i
      by_cases h1 : pts i = w
      · rw [if_pos h1, h1]
      · rw [if_neg h1]
        by_cases h2 : r w = i
        · exact absurd (by rw [← h2]; exact hr w hw) h1
        · rw [if_neg h2]
    simp only [h3]
    rw [Finset.sum_ite_eq]
    simp
  have hw := key (fun w => f w)
  have hv := key (fun w => f w • w)
  rw [hw, Fin.sum_univ_four] at hf1
  rw [hv, Fin.sum_univ_four]
  refine ⟨if r (pts 0) = 0 then f (pts 0) else 0, if r (pts 1) = 1 then f (pts 1) else 0,
    if r (pts 2) = 2 then f (pts 2) else 0, if r (pts 3) = 3 then f (pts 3) else 0, ?_, ?_,
    hf1, ?_⟩
  · split_ifs
    · exact hf _ (by rw [p2]; simp)
    · exact le_rfl
  · split_ifs
    · exact hf _ (by rw [p3]; simp)
    · exact le_rfl
  · simp only [ite_smul, zero_smul, p0, p1, p2, p3]

/-! ### The closest point of a convex set -/

theorem closestPoint_inner {F : Set Space} (hF : Convex ℝ F) {a q : Space} (hq : q ∈ F)
    (hmin : ∀ y ∈ F, dist a q ≤ dist a y) {z : Space} (hz : z ∈ F) :
    0 ≤ inner ℝ (q - a) (z - q) := by
  by_contra hneg
  push Not at hneg
  have hη : 0 < -inner ℝ (q - a) (z - q) := by linarith
  have hN : 0 ≤ ‖z - q‖ ^ 2 := sq_nonneg _
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = min 1 (-inner ℝ (q - a) (z - q) / (‖z - q‖ ^ 2 + 1)) :=
    ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; exact lt_min one_pos (div_pos hη (by positivity))
  have ht1 : t ≤ 1 := by rw [ht]; exact min_le_left _ _
  have h1 : t * (‖z - q‖ ^ 2 + 1) ≤ -inner ℝ (q - a) (z - q) := by
    have h := min_le_right 1 (-inner ℝ (q - a) (z - q) / (‖z - q‖ ^ 2 + 1))
    rw [← ht] at h
    calc t * (‖z - q‖ ^ 2 + 1)
        ≤ -inner ℝ (q - a) (z - q) / (‖z - q‖ ^ 2 + 1) * (‖z - q‖ ^ 2 + 1) :=
          mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := div_mul_cancel₀ _ (by positivity)
  have hy : q + t • (z - q) ∈ F := hF.add_smul_sub_mem hq hz ⟨ht0.le, ht1⟩
  have h2 := pow_le_pow_left₀ dist_nonneg (hmin _ hy) 2
  rw [dist_comm a q, dist_comm a, dist_eq_norm, dist_eq_norm,
    show q + t • (z - q) - a = (q - a) + t • (z - q) by abel, norm_add_sq_real,
    real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h2
  have h3 : t * (t * ‖z - q‖ ^ 2) ≤ t * (-inner ℝ (q - a) (z - q) - t) :=
    mul_le_mul_of_nonneg_left (by linarith) ht0.le
  nlinarith [mul_pos ht0 hη, mul_pos ht0 ht0]

/-! ### Norms -/

theorem norm_comb_sq {a P : Space} (h : inner ℝ a P = 0) (σ l : ℝ) :
    ‖σ • a + l • P‖ ^ 2 = σ ^ 2 * ‖a‖ ^ 2 + l ^ 2 * ‖P‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, h, norm_smul, norm_smul,
    mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring

theorem norm_line_sq (v d : Space) (t : ℝ) :
    ‖v + t • d‖ ^ 2 = ‖v‖ ^ 2 + 2 * t * inner ℝ v d + t ^ 2 * ‖d‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

theorem inner_of_equidist {y u0 u1 : Space} (h : dist y u1 = dist y u0) :
    inner ℝ (y - u0) (u1 - u0) = ‖u1 - u0‖ ^ 2 / 2 := by
  rw [dist_eq_norm, dist_eq_norm, show y - u1 = (y - u0) - (u1 - u0) by abel] at h
  have hN := norm_sub_sq_real (y - u0) (u1 - u0)
  rw [h] at hN
  linarith

/-! ### The wedge of `mcell2` -/

set_option maxHeartbeats 1600000 in
/-- A point of the wedge, in the cone at `u0` and not nearer to `u1`, is in the simplex. -/
theorem wedge_core {u0 u1 w1 w2 w3 m x : Space} {α β γ δ : ℝ} (hne : u0 ≠ u1)
    (hh1 : ‖u1 - u0‖ / 2 < √2) (hw1 : w1 = u0 + (1 / 2 : ℝ) • (u1 - u0))
    (hmseg : m ∈ segment ℝ w2 w3) (hmd : √2 ≤ dist m u0)
    (eq2 : dist w2 u1 = dist w2 u0) (eq3 : dist w3 u1 = dist w3 u0)
    (hB : 0 ≤ inner ℝ (w2 - w1) (w3 - w2)) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hsum : α + β + γ + δ = 1) (hxe : x = α • u0 + β • u1 + γ • m + δ • w3)
    (hK : x ∈ rconeGe u0 u1 (‖u1 - u0‖ / 2 / √2)) (hd : dist x u0 ≤ dist x u1) :
    x ∈ convexHull ℝ ({u0, w1, w2, w3} : Set Space) := by
  have h2pos : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have hs2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hE : 0 < ‖u1 - u0‖ := norm_pos_iff.2 (sub_ne_zero.2 hne.symm)
  have hN4 : ‖u1 - u0‖ ^ 2 / 4 < 2 := by
    have := pow_lt_pow_left₀ hh1 (by positivity) two_ne_zero
    rw [hs2] at this
    have e : (‖u1 - u0‖ / 2) ^ 2 = ‖u1 - u0‖ ^ 2 / 4 := by ring
    linarith
  rw [segment_eq_image'] at hmseg
  obtain ⟨tm, ⟨htm0, htm1⟩, hmt⟩ := hmseg
  have hmt' : m = w2 + tm • (w3 - w2) := hmt.symm
  obtain ⟨κ, hκ0, hκ1, hκ⟩ : ∃ κ : ℝ, 0 ≤ κ ∧ κ ≤ 1 ∧ (γ + δ) * κ = δ := by
    by_cases h0 : γ + δ = 0
    · exact ⟨0, le_rfl, zero_le_one, by rw [mul_zero]; linarith⟩
    · have hpos : 0 < γ + δ := lt_of_le_of_ne (by linarith) (Ne.symm h0)
      exact ⟨δ / (γ + δ), div_nonneg hδ hpos.le, (div_le_one hpos).2 (by linarith), by
        field_simp⟩
  obtain ⟨y, hy⟩ : ∃ y, y = m + κ • (w3 - m) := ⟨_, rfl⟩
  have hyseg : y = w2 + (tm + κ * (1 - tm)) • (w3 - w2) := by
    rw [hy, hmt']; module
  have hk : 0 ≤ κ * (1 - tm) := mul_nonneg hκ0 (sub_nonneg.2 htm1)
  have hty0 : 0 ≤ tm + κ * (1 - tm) := by linarith
  have hty1 : tm + κ * (1 - tm) ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hκ1) (sub_nonneg.2 htm1)]
  have i2 := inner_of_equidist eq2
  have i3 := inner_of_equidist eq3
  have iline : ∀ t : ℝ, inner ℝ (w2 + t • (w3 - w2) - u0) (u1 - u0) = ‖u1 - u0‖ ^ 2 / 2 := by
    intro t
    rw [show w2 + t • (w3 - w2) - u0 = (w2 - u0) + t • ((w3 - u0) - (w2 - u0)) by module,
      inner_add_left, real_inner_smul_left, i2, inner_sub_left, i2, i3]
    ring
  have iy : inner ℝ (y - u0) (u1 - u0) = ‖u1 - u0‖ ^ 2 / 2 := by rw [hyseg]; exact iline _
  have im : inner ℝ (m - u0) (u1 - u0) = ‖u1 - u0‖ ^ 2 / 2 := by rw [hmt']; exact iline _
  have hw1' : w1 - u0 = (1 / 2 : ℝ) • (u1 - u0) := by rw [hw1, add_sub_cancel_left]
  have orth : ∀ z : Space, inner ℝ (z - u0) (u1 - u0) = ‖u1 - u0‖ ^ 2 / 2 →
      inner ℝ (z - w1) (u1 - u0) = 0 ∧ inner ℝ (w1 - u0) (z - w1) = 0 := by
    intro z hz
    have h1 : inner ℝ (z - w1) (u1 - u0) = 0 := by
      rw [show z - w1 = (z - u0) - (w1 - u0) by abel, hw1', inner_sub_left, hz,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
      ring
    refine ⟨h1, ?_⟩
    rw [hw1', real_inner_smul_left, real_inner_comm, h1, mul_zero]
  obtain ⟨hPe', hPe⟩ := orth y iy
  obtain ⟨-, hmP⟩ := orth m im
  have hw1n : ‖w1 - u0‖ ^ 2 = ‖u1 - u0‖ ^ 2 / 4 := by
    rw [hw1', norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have hMn : ‖m - u0‖ ^ 2 = ‖m - w1‖ ^ 2 + ‖u1 - u0‖ ^ 2 / 4 := by
    have := norm_add_sq_real (m - w1) (w1 - u0)
    rw [show m - w1 + (w1 - u0) = m - u0 by abel, real_inner_comm, hmP, hw1n] at this
    linarith
  have hM2 : 2 ≤ ‖m - u0‖ ^ 2 := by
    rw [← dist_eq_norm]
    have := pow_le_pow_left₀ h2pos.le hmd 2
    rwa [hs2] at this
  have hQ : ‖m - w1‖ ^ 2 ≤ ‖y - w1‖ ^ 2 := by
    have e1 : y - w1 = (w2 - w1) + (tm + κ * (1 - tm)) • (w3 - w2) := by rw [hyseg]; abel
    have e2 : m - w1 = (w2 - w1) + tm • (w3 - w2) := by rw [hmt']; abel
    rw [e1, e2, norm_line_sq, norm_line_sq]
    nlinarith [mul_nonneg hk hB, mul_nonneg (mul_nonneg hk
      (by linarith : 0 ≤ 2 * tm + κ * (1 - tm))) (sq_nonneg ‖w3 - w2‖)]
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = 2 * β + (γ + δ) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = γ + δ := ⟨_, rfl⟩
  have hly : (γ + δ) • y = γ • m + δ • w3 := by
    rw [hy, smul_add, smul_smul, hκ]; module
  have hX : x - u0 = σ • (w1 - u0) + L • (y - w1) := by
    have hα : α = 1 - β - γ - δ := by linarith
    rw [hσ, hL, smul_sub (γ + δ) y w1, hly, hxe, hw1, hα]
    module
  have hXe : inner ℝ (x - u0) (u1 - u0) = σ * (‖u1 - u0‖ ^ 2 / 2) := by
    rw [hX, inner_add_left, real_inner_smul_left, real_inner_smul_left, hPe', hw1',
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  have hNpos := pow_pos hE 2
  have hσ1 : σ ≤ 1 := by
    have h1 := pow_le_pow_left₀ dist_nonneg hd 2
    have hN := norm_sub_sq_real (x - u0) (u1 - u0)
    rw [dist_eq_norm, dist_eq_norm, show x - u1 = (x - u0) - (u1 - u0) by abel, hN, hXe] at h1
    by_contra hcon
    push Not at hcon
    nlinarith [mul_pos (sub_pos.2 hcon) hNpos]
  have hcone : ‖x - u0‖ ≤ √2 * σ := by
    have hK' := hK
    simp only [rconeGe, mem_setOf_eq, ge_iff_le] at hK'
    rw [dist_eq_norm, dist_eq_norm, hXe] at hK'
    have e' : ‖x - u0‖ * ‖u1 - u0‖ * (‖u1 - u0‖ / 2 / √2) =
        ‖x - u0‖ / √2 * (‖u1 - u0‖ ^ 2 / 2) := by ring
    rw [e'] at hK'
    have hpos : 0 < ‖u1 - u0‖ ^ 2 / 2 := by positivity
    have h3 : ‖x - u0‖ / √2 ≤ σ := le_of_mul_le_mul_right hK' hpos
    rw [div_le_iff₀ h2pos] at h3
    linarith
  have hσ0 : 0 ≤ σ := by
    by_contra h
    push Not at h
    have := mul_neg_of_pos_of_neg h2pos h
    linarith [norm_nonneg (x - u0)]
  have hXsq : ‖x - u0‖ ^ 2 ≤ 2 * σ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hcone 2
    rwa [mul_pow, hs2] at this
  have hXn : ‖x - u0‖ ^ 2 = σ ^ 2 * (‖u1 - u0‖ ^ 2 / 4) + L ^ 2 * ‖y - w1‖ ^ 2 := by
    rw [hX, norm_comb_sq hPe, hw1n]
  have hL0 : 0 ≤ L := by rw [hL]; linarith
  have hQpos : 0 < ‖y - w1‖ ^ 2 := by linarith
  have hLσ : L ≤ σ := by
    by_contra hcon
    push Not at hcon
    have h1 : σ ^ 2 < L ^ 2 := pow_lt_pow_left₀ hcon hσ0 two_ne_zero
    have h2 : σ ^ 2 * (2 - ‖u1 - u0‖ ^ 2 / 4) ≤ σ ^ 2 * ‖y - w1‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg σ)
    have h3 := mul_lt_mul_of_pos_right h1 hQpos
    nlinarith
  have hc := convex_convexHull ℝ ({u0, w1, w2, w3} : Set Space)
  have r0 : u0 ∈ convexHull ℝ ({u0, w1, w2, w3} : Set Space) :=
    subset_convexHull ℝ _ (by simp)
  have r1 : w1 ∈ convexHull ℝ ({u0, w1, w2, w3} : Set Space) :=
    subset_convexHull ℝ _ (by simp)
  have r2 : w2 ∈ convexHull ℝ ({u0, w1, w2, w3} : Set Space) :=
    subset_convexHull ℝ _ (by simp)
  have r3 : w3 ∈ convexHull ℝ ({u0, w1, w2, w3} : Set Space) :=
    subset_convexHull ℝ _ (by simp)
  have ry : y ∈ convexHull ℝ ({u0, w1, w2, w3} : Set Space) := by
    rw [hyseg]; exact hc.add_smul_sub_mem r2 r3 ⟨hty0, hty1⟩
  by_cases hσz : σ = 0
  · have h0 : ‖x - u0‖ ≤ 0 := by rw [hσz, mul_zero] at hcone; exact hcone
    rw [sub_eq_zero.1 (norm_le_zero_iff.1 h0)]
    exact r0
  have hσp : 0 < σ := lt_of_le_of_ne hσ0 (Ne.symm hσz)
  have rz := hc.add_smul_sub_mem r1 ry ⟨div_nonneg hL0 hσ0, (div_le_one hσp).2 hLσ⟩
  have rx := hc.add_smul_sub_mem r0 rz ⟨hσ0, hσ1⟩
  have hxe2 : x = u0 + σ • (w1 + (L / σ) • (y - w1) - u0) := by
    have h1 : σ • (w1 + (L / σ) • (y - w1) - u0) = σ • (w1 - u0) + L • (y - w1) := by
      rw [show w1 + (L / σ) • (y - w1) - u0 = (w1 - u0) + (L / σ) • (y - w1) by abel,
        smul_add, smul_smul, show σ * (L / σ) = L by field_simp]
    rw [h1, ← hX]
    abel
  rw [hxe2]
  exact rx

/-- The point `ω1` is the middle of the first two points. -/
theorem om1_mid {V : Set Space} (hP : Packing V) {u0 u1 u2 u3 : Space}
    (hb : BarV V 3 [u0, u1, u2, u3]) (h1 : hl [u0, u1] < √2) :
    om1 V u0 u1 = u0 + (1 / 2 : ℝ) • (u1 - u0) := by
  have hb1 : BarV V 1 [u0, u1] := hb.of_prefix ⟨[u2, u3], rfl⟩ rfl
  have hne := barV_ne hP hb
  have hE : 0 < ‖u1 - u0‖ := norm_pos_iff.2 (sub_ne_zero.2 hne.symm)
  have a := (omegaListN_mem_convexHull hP hb1 h1 (j := 1) le_rfl).1
  rw [omega_explicit2] at a
  have e : {v : Space | v ∈ ([u0, u1] : List Space).take (1 + 1)} = {u0, u1} := by
    ext v; simp
  rw [e, convexHull_pair, segment_eq_image'] at a
  obtain ⟨t, ⟨ht0, ht1⟩, ht⟩ := a
  obtain ⟨-, m1, -, -, -, -, -, -, -, -⟩ := tower hb
  have hV : ∀ v ∈ [u0, u1, u2, u3], v ∈ V := fun v h => hb.subset h
  have q := equidist_of_mem_voronoiList (V := V) (vl := [u0, u1])
    (fun v hv => hV v (by
      have : v ∈ [u0, u1] := hv
      simp at this ⊢
      tauto)) m1 (u0 := u0) (by simp) u1 (by simp)
  rw [← ht] at q ⊢
  dsimp only at q ⊢
  rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left,
    show u0 + t • (u1 - u0) - u1 = (t - 1) • (u1 - u0) by module, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht0, abs_of_nonpos (by linarith)] at q
  have h2 : -(t - 1) = t := mul_right_cancel₀ hE.ne' q
  have h3 : t = 1 / 2 := by linarith
  rw [h3]

/-- A point of `mcell2 V ul` that is not nearer to the second point than to the first is in the
Rogers simplex of `ul`. -/
theorem mcell2_sub_rogers {V : Set Space} (hP : Packing V) {u0 u1 u2 u3 : Space}
    (hb : BarV V 3 [u0, u1, u2, u3]) {x : Space} (hx : x ∈ mcell2 V [u0, u1, u2, u3])
    (hd : dist x u0 ≤ dist x u1) : x ∈ rogers V [u0, u1, u2, u3] := by
  rw [mcell2_explicit] at hx
  by_cases hc : hl [u0, u1] < √2 ∧ √2 ≤ hl [u0, u1, u2, u3]
  swap
  · rw [if_neg hc] at hx; exact hx.elim
  rw [if_pos hc] at hx
  obtain ⟨⟨hK, -⟩, hA⟩ := hx
  have hV : ∀ v ∈ [u0, u1, u2, u3], v ∈ V := fun v h => hb.subset h
  obtain ⟨m0, m1, m2, m3, t2, t1, -, -, -, -⟩ := tower hb
  obtain ⟨α, β, γ, δ, hγ, hδ, hsum, hxe⟩ := mem_affGe_four hA
  have ea : hl [u0, u1] = ‖u1 - u0‖ / 2 := by rw [hl_pair, dist_comm, dist_eq_norm]
  rw [ea] at hK
  have hmm : mxi V [u0, u1, u2, u3] ∈ segment ℝ (om2 V u0 u1 u2) (om3 V u0 u1 u2 u3) ∧
      √2 ≤ dist (mxi V [u0, u1, u2, u3]) u0 := by
    by_cases h : hl [u0, u1, u2] < √2
    · obtain ⟨a, b⟩ := mxi_mem hP hb h hc.2
      exact ⟨a, b.ge⟩
    · have e : mxi V [u0, u1, u2, u3] = om2 V u0 u1 u2 := by
        rw [mxi_explicit, if_pos (not_lt.1 h)]
      rw [e]
      refine ⟨left_mem_segment _ _ _, (not_lt.1 h).trans ?_⟩
      exact hl_le_dist (V := V) (l := [u0, u1, u2]) (fun v hv => hV v (by
        have : v ∈ [u0, u1, u2] := hv
        simp at this ⊢
        tauto)) m2 (u0 := u0) (by simp)
  have hw2tw : om2 V u0 u1 u2 ∈ convexHull ℝ {om2 V u0 u1 u2, om3 V u0 u1 u2 u3} :=
    subset_convexHull ℝ _ (by simp)
  have hw3tw : om3 V u0 u1 u2 u3 ∈ convexHull ℝ {om2 V u0 u1 u2, om3 V u0 u1 u2 u3} :=
    subset_convexHull ℝ _ (by simp)
  have hB : 0 ≤ inner ℝ (om2 V u0 u1 u2 - om1 V u0 u1) (om3 V u0 u1 u2 u3 - om2 V u0 u1 u2) :=
    closestPoint_inner (convex_voronoiList V [u0, u1, u2]) m2
      (closestPoint_mem (isClosed_voronoiList V _) ⟨_, m2⟩ (om1 V u0 u1)).2 (t2 hw3tw)
  rw [rogers_explicit]
  exact wedge_core (barV_ne hP hb) (by rw [← ea]; exact hc.1) (om1_mid hP hb hc.1) hmm.1 hmm.2
    (equidist_tw2 hb hw2tw (w := u1) (by simp)) (equidist_tw2 hb hw3tw (w := u1) (by simp))
    hB hγ hδ hsum hxe hK hd

/-! ### Rearranged lists -/

theorem nondg_congr {V : Set Space} {l l' : List Space} (h : VoronoiNondg V l)
    (hlen : l'.length = l.length) (hm : ∀ v, v ∈ l' ↔ v ∈ l) : VoronoiNondg V l' :=
  ⟨by rw [hlen]; exact h.1, fun v hv => h.2.1 ((hm v).1 hv), by
    rw [voronoiList_congr V hm, hlen]; exact h.2.2⟩

/-- The list with its first `i` points rearranged is in `barV V 3`, when the first `i` points
have a circumradius less than `√2`. -/
theorem barV_rearr {V : Set Space} (hP : Packing V) {ul vl : List Space} (hb : BarV V 3 ul)
    {i : ℕ} (hi : 1 ≤ i) (hh : hl (ul.take i) < √2) (hp : (vl.take i).Perm (ul.take i))
    (hd : vl.drop i = ul.drop i) : BarV V 3 vl := by
  have hpv : vl.Perm ul := by
    have h1 : (vl.take i ++ vl.drop i).Perm (ul.take i ++ ul.drop i) := by
      rw [hd]; exact hp.append_right _
    rwa [List.take_append_drop, List.take_append_drop] at h1
  by_cases hi4 : 4 ≤ i
  · rw [List.take_of_length_le (by rw [hb.1]; omega)] at hh
    exact (YIFVQDV hP hb hh hpv).1
  have hbi : BarV V (i - 1) (ul.take i) :=
    hb.of_prefix (List.take_prefix _ _) (by rw [List.length_take, hb.1]; omega)
  obtain ⟨hbv, -, -⟩ := YIFVQDV hP hbi hh hp
  refine ⟨by rw [hpv.length_eq, hb.1], fun wl hw hpos => ?_⟩
  have hwt : wl = vl.take wl.length := List.prefix_iff_eq_take.1 hw
  by_cases hn : wl.length ≤ i
  · have hpre : wl <+: vl.take i := by
      have e : (vl.take i).take wl.length = vl.take wl.length := by
        rw [List.take_take, min_eq_left hn]
      rw [hwt, ← e]
      exact List.take_prefix _ _
    exact hbv.2 wl hpre hpos
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hn)
    have hwt' : wl = vl.take (i + j) := by rw [← hj]; exact hwt
    have hperm : wl.Perm (ul.take (i + j)) := by
      rw [hwt', List.take_add, List.take_add, hd]
      exact hp.append_right _
    have hnd := hb.2 (ul.take (i + j)) (List.take_prefix _ _)
      (by rw [← hperm.length_eq]; exact hpos)
    exact nondg_congr hnd hperm.length_eq fun v => hperm.mem_iff

/-! ### The Rogers simplices that cover a cell -/

set_option maxHeartbeats 1600000 in
/-- A point of `mcell i V ul` is in the Rogers simplex of a rearrangement of `ul` with the same
cell. -/
theorem mcell_sub_rogers {V : Set Space} (hP : Packing V) {ul : List Space} (hb : BarV V 3 ul)
    {i : ℕ} (hi : i ≤ 4) {x : Space} (hx : x ∈ mcell i V ul) :
    ∃ vl : List Space, vl.Perm ul ∧ BarV V 3 vl ∧ mcell i V vl = mcell i V ul ∧
      x ∈ rogers V vl ∧ (vl.take i).Perm (ul.take i) := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := Marchal1.BARV_3_EXPLICIT V ul hb
  have hm0 : ∀ l : List Space, mcell 0 V l = mcell0 V l := fun l => by simp [mcell]
  have hm1 : ∀ l : List Space, mcell 1 V l = mcell1 V l := fun l => by simp [mcell]
  have hm2 : ∀ l : List Space, mcell 2 V l = mcell2 V l := fun l => by simp [mcell]
  have hm3 : ∀ l : List Space, mcell 3 V l = mcell3 V l := fun l => by simp [mcell]
  interval_cases i
  · rw [hm0] at hx
    exact ⟨_, List.Perm.refl _, hb, rfl, hx.1, List.Perm.refl _⟩
  · rw [hm1] at hx
    unfold mcell1 at hx
    by_cases hc : √2 ≤ hl [u0, u1, u2, u3]
    · rw [if_pos hc] at hx
      exact ⟨_, List.Perm.refl _, hb, rfl, hx.1.1, List.Perm.refl _⟩
    · rw [if_neg hc] at hx
      exact hx.elim
  · rw [hm2] at hx
    have hc : hl [u0, u1] < √2 := by
      by_contra hc
      rw [mcell2_explicit, if_neg (fun h => hc h.1)] at hx
      exact hx
    rcases le_total (dist x u0) (dist x u1) with h | h
    · exact ⟨_, List.Perm.refl _, hb, rfl, mcell2_sub_rogers hP hb hx h, List.Perm.refl _⟩
    · have hbsw : BarV V 3 [u1, u0, u2, u3] :=
        barV_rearr hP hb (i := 2) (by norm_num) (show hl [u0, u1] < √2 from hc)
          (show [u1, u0].Perm [u0, u1] from List.Perm.swap u0 u1 []) rfl
      have e := mcell2_swap hP hb
      refine ⟨[u1, u0, u2, u3], List.Perm.swap u0 u1 [u2, u3], hbsw, by rw [hm2, hm2, e], ?_,
        (show [u1, u0].Perm [u0, u1] from List.Perm.swap u0 u1 [])⟩
      rw [← e] at hx
      exact mcell2_sub_rogers hP hbsw hx h
  · rw [hm3, mcell3_explicit] at hx
    by_cases hc : hl [u0, u1, u2] < √2 ∧ √2 ≤ hl [u0, u1, u2, u3]
    swap
    · rw [if_neg hc] at hx
      exact hx.elim
    rw [if_pos hc, convexHull_union ⟨u0, by simp⟩ (singleton_nonempty _), convexHull_singleton,
      mem_convexJoin] at hx
    obtain ⟨y, hy, m', hm', hseg⟩ := hx
    rw [mem_singleton_iff.1 hm'] at hseg
    have hb2 : BarV V 2 [u0, u1, u2] := hb.of_prefix ⟨[u3], rfl⟩ rfl
    obtain ⟨wl, hpw, hyr⟩ := rogers_cover hP 2 _ hb2 hc.1 y hy
    obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 (by rw [hpw.length_eq]; rfl :
      wl.length = 3)
    have hbv : BarV V 3 [a, b, c, u3] :=
      barV_rearr hP hb (i := 3) (by norm_num) (show hl [u0, u1, u2] < √2 from hc.1)
        (show [a, b, c].Perm [u0, u1, u2] from hpw) rfl
    refine ⟨[a, b, c, u3], hpw.append_right [u3], hbv, by
      rw [hm3, hm3]; exact mcell3_perm hP hb hpw, ?_,
      (show [a, b, c].Perm [u0, u1, u2] from hpw)⟩
    rw [rogers_explicit]
    have hcv := convex_convexHull ℝ
      ({a, om1 V a b, om2 V a b c, om3 V a b c u3} : Set Space)
    have r2 : om2 V a b c ∈ convexHull ℝ
        ({a, om1 V a b, om2 V a b c, om3 V a b c u3} : Set Space) :=
      subset_convexHull ℝ _ (by simp)
    have r3 : om3 V a b c u3 ∈ convexHull ℝ
        ({a, om1 V a b, om2 V a b c, om3 V a b c u3} : Set Space) :=
      subset_convexHull ℝ _ (by simp)
    have ry : y ∈ convexHull ℝ ({a, om1 V a b, om2 V a b c, om3 V a b c u3} : Set Space) := by
      unfold rogers at hyr
      refine convexHull_min ?_ hcv hyr
      rintro _ ⟨j, hj, rfl⟩
      have hj' : j < 3 := hj
      interval_cases j
      · exact subset_convexHull ℝ _ (by
          show a ∈ ({a, om1 V a b, om2 V a b c, om3 V a b c u3} : Set Space)
          simp)
      · rw [(omega_explicit3 V a b c).1]
        exact subset_convexHull ℝ _ (by simp)
      · rw [(omega_explicit3 V a b c).2]
        exact r2
    have e2 := om2_perm hP hb hc.1 hpw
    have e3 : om3 V a b c u3 = om3 V u0 u1 u2 u3 := by
      unfold om3
      rw [e2, voronoiList_congr V (l := [a, b, c, u3]) (l' := [u0, u1, u2, u3])
        fun v => (hpw.append_right [u3]).mem_iff]
    have hmseg := (mxi_mem hP hb hc.1 hc.2).1
    rw [← e2, ← e3] at hmseg
    exact hcv.segment_subset ry (hcv.segment_subset r2 r3 hmseg) hseg
  · rw [mcell_ge_four le_rfl V _] at hx
    unfold mcell4 at hx
    by_cases hh : hl [u0, u1, u2, u3] < √2
    swap
    · rw [if_neg hh] at hx
      exact hx.elim
    rw [if_pos hh] at hx
    obtain ⟨vl, hp, hxr⟩ := rogers_cover hP 3 _ hb hh x hx
    refine ⟨vl, hp, (YIFVQDV hP hb hh hp).1, ?_, hxr, by
      rw [List.take_of_length_le (by rw [hp.length_eq]; simp),
        List.take_of_length_le (by simp)]
      exact hp⟩
    rw [mcell_ge_four le_rfl V _, mcell_ge_four le_rfl V _]
    unfold mcell4
    rw [hl_congr fun v => hp.mem_iff,
      show {v : Space | v ∈ vl} = {v | v ∈ [u0, u1, u2, u3]} from Set.ext fun v => hp.mem_iff]

end Kepler.Sample
