/-
Flyspeck's theorems [XNHPWAB1] and [XNHPWAB4] (`text_formalization/packing/Rogers.hl`), which
`packing/marchal1.hl` uses: for a packing `V` and `ul` in `barV V k` with `hl ul < sqrt 2`,

* `omega_list V ul = circumcenter (set_of_list ul)`,
* `hl (truncate_simplex i ul) < hl (truncate_simplex j ul)` for `i < j <= k`.

The proof is not Flyspeck's (`Rogers.hl`, lines 3141-7925).  It uses:

* a point of the affine hull of `S` at equal distances from the points of `S` is unique, and it
  exists if any point at equal distances exists (orthogonal projection);
* vectors with negative inner products in pairs: if an affine combination of them is zero, its
  weights are not negative (`weights_nonneg`).  So the circumcenter lies in the convex hull when
  the circumradius is less than `sqrt 2`, and then every other point `w` of the packing has
  `dist w c ^ 2 + R ^ 2 >= 4` (`far_of_not_mem`, Flyspeck's [XYOFCGX]);
* Pythagoras.
-/
import Kepler.Statement

namespace Kepler.Sample.Xnhpwab
open Set Metric

/-! ### Definitions (`general/sphere.hl`, `packing/pack_defs.hl`) -/

def voronoiClosed (S : Set Space) (v : Space) : Set Space := {x | ∀ w ∈ S, dist x v ≤ dist x w}

def voronoiSet (V W : Set Space) : Set Space := ⋂ v ∈ W, voronoiClosed V v

def voronoiList (V : Set Space) (wl : List Space) : Set Space := voronoiSet V {v | v ∈ wl}

noncomputable def affDim (s : Set Space) : ℤ := by
  classical exact if s = ∅ then -1 else (Module.finrank ℝ (vectorSpan ℝ s) : ℤ)

def VoronoiNondg (V : Set Space) (ul : List Space) : Prop :=
  ul.length < 5 ∧ {v | v ∈ ul} ⊆ V ∧ affDim (voronoiList V ul) + ul.length = 4

def BarV (V : Set Space) (k : ℕ) (ul : List Space) : Prop :=
  ul.length = k + 1 ∧ ∀ vl : List Space, vl <+: ul → 0 < vl.length → VoronoiNondg V vl

noncomputable def truncateSimplex {α : Type*} (j : ℕ) (ul : List α) : List α :=
  Classical.epsilon fun vl : List α => vl.length = j + 1 ∧ vl <+: ul

noncomputable def closestPoint (s : Set Space) (a : Space) : Space :=
  Classical.epsilon fun x => x ∈ s ∧ ∀ y ∈ s, dist a x ≤ dist a y

noncomputable def omegaListN (V : Set Space) (ul : List Space) : ℕ → Space
  | 0 => ul.headI
  | i + 1 => closestPoint (voronoiList V (truncateSimplex (i + 1) ul)) (omegaListN V ul i)

noncomputable def omegaList (V : Set Space) (ul : List Space) : Space :=
  omegaListN V ul (ul.length - 1)

noncomputable def circumcenter (S : Set Space) : Space :=
  Classical.epsilon fun v => v ∈ affineSpan ℝ S ∧ ∃ c : ℝ, ∀ w ∈ S, c = dist v w

noncomputable def radV (S : Set Space) : ℝ :=
  Classical.epsilon fun c => ∀ w ∈ S, c = dist (circumcenter S) w

noncomputable def hl (ul : List Space) : ℝ := radV {v | v ∈ ul}

theorem truncateSimplex_eq_take {α : Type*} {j : ℕ} {ul : List α} (h : j + 1 ≤ ul.length) :
    truncateSimplex j ul = ul.take (j + 1) := by
  have hex : ∃ vl : List α, vl.length = j + 1 ∧ vl <+: ul :=
    ⟨ul.take (j + 1), by simp [h], List.take_prefix _ _⟩
  have h2 : (truncateSimplex j ul).length = j + 1 ∧ truncateSimplex j ul <+: ul :=
    Classical.epsilon_spec hex
  rw [List.prefix_iff_eq_take.1 h2.2, h2.1]

/-! ### Points at equal distances -/

theorem dist_eq_iff (a u u' : Space) :
    dist a u = dist a u' ↔ 2 * inner ℝ a (u - u') = ‖u‖ ^ 2 - ‖u'‖ ^ 2 := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_eq_norm, dist_eq_norm, norm_sub_sq_real,
    norm_sub_sq_real, inner_sub_right]
  constructor <;> intro h <;> linarith

/-- The difference of two points at equal distances from `S` is orthogonal to `S`. -/
theorem inner_vectorSpan_eq_zero {S : Set Space} {a b : Space} {ra rb : ℝ}
    (ha : ∀ w ∈ S, dist a w = ra) (hb : ∀ w ∈ S, dist b w = rb) :
    ∀ v ∈ vectorSpan ℝ S, inner ℝ (a - b) v = 0 := by
  intro v hv
  rw [vectorSpan_def] at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, u', hu', rfl⟩ := hx
    have h1 := (dist_eq_iff a u u').1 ((ha u hu).trans (ha u' hu').symm)
    have h2 := (dist_eq_iff b u u').1 ((hb u hu).trans (hb u' hu').symm)
    show inner ℝ (a - b) (u - u') = 0
    rw [inner_sub_left]
    linarith
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul t x _ hx => rw [inner_smul_right, hx, mul_zero]

theorem pythagoras {a b d : Space} (h : inner ℝ (a - b) (b - d) = 0) :
    dist a d ^ 2 = dist a b ^ 2 + dist b d ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, show a - d = (a - b) + (b - d) by abel,
    norm_add_sq_real, h]
  ring

/-- `c` is in the affine hull of `S` and at distance `R` from the points of `S`. -/
def IsCC (S : Set Space) (c : Space) (R : ℝ) : Prop :=
  c ∈ affineSpan ℝ S ∧ ∀ w ∈ S, dist c w = R

namespace IsCC
variable {S T : Set Space} {c c' : Space} {R R' : ℝ}

theorem sub_mem (h : IsCC S c R) {z : Space} (hz : z ∈ affineSpan ℝ S) :
    c - z ∈ vectorSpan ℝ S := by
  have := AffineSubspace.vsub_mem_direction h.1 hz
  rwa [direction_affineSpan, vsub_eq_sub] at this

theorem dist_sq (h : IsCC S c R) {y : Space} {ρ : ℝ} (hy : ∀ w ∈ S, dist y w = ρ) {z : Space}
    (hz : z ∈ affineSpan ℝ S) : dist y z ^ 2 = dist y c ^ 2 + dist c z ^ 2 :=
  pythagoras (inner_vectorSpan_eq_zero hy h.2 _ (h.sub_mem hz))

theorem unique (h : IsCC S c R) (h' : IsCC S c' R') : c = c' := by
  have := inner_vectorSpan_eq_zero h.2 h'.2 _ (h.sub_mem h'.1)
  exact sub_eq_zero.1 (inner_self_eq_zero.1 this)

theorem circumcenter_eq (h : IsCC S c R) : circumcenter S = c := by
  have hex : ∃ v, v ∈ affineSpan ℝ S ∧ ∃ r : ℝ, ∀ w ∈ S, r = dist v w :=
    ⟨c, h.1, R, fun w hw => (h.2 w hw).symm⟩
  have hs : circumcenter S ∈ affineSpan ℝ S ∧ ∃ r : ℝ, ∀ w ∈ S, r = dist (circumcenter S) w :=
    Classical.epsilon_spec hex
  obtain ⟨h1, r, hr⟩ := hs
  exact IsCC.unique ⟨h1, fun w hw => (hr w hw).symm⟩ h

theorem radV_eq (h : IsCC S c R) (hne : S.Nonempty) : radV S = R := by
  obtain ⟨w0, hw0⟩ := hne
  have hex : ∃ r : ℝ, ∀ w ∈ S, r = dist (circumcenter S) w :=
    ⟨R, fun w hw => by rw [h.circumcenter_eq, h.2 w hw]⟩
  have hs : ∀ w ∈ S, radV S = dist (circumcenter S) w := Classical.epsilon_spec hex
  rw [hs w0 hw0, h.circumcenter_eq, h.2 w0 hw0]

theorem nonneg (h : IsCC S c R) (hne : S.Nonempty) : 0 ≤ R := by
  obtain ⟨w, hw⟩ := hne
  rw [← h.2 w hw]; exact dist_nonneg

theorem sq_eq_of_subset (h : IsCC S c R) (h' : IsCC T c' R') (hST : S ⊆ T) (hne : S.Nonempty) :
    R' ^ 2 = dist c' c ^ 2 + R ^ 2 := by
  obtain ⟨w, hw⟩ := hne
  have := h.dist_sq (y := c') (ρ := R') (fun w hw => h'.2 w (hST hw)) (subset_affineSpan ℝ S hw)
  rw [h'.2 w (hST hw), h.2 w hw] at this
  exact this

end IsCC

/-- If some point is at equal distances from the points of `S`, its projection to the affine
hull of `S` is too. -/
theorem exists_isCC {S : Set Space} {u0 : Space} (hu0 : u0 ∈ S) {y : Space} {ρ : ℝ}
    (hy : ∀ w ∈ S, dist y w = ρ) : ∃ c R, IsCC S c R := by
  set K := vectorSpan ℝ S with hK
  set c : Space := u0 + K.starProjection (y - u0) with hc
  have hp : K.starProjection (y - u0) ∈ K := Submodule.starProjection_apply_mem K _
  have hcK : ∀ w ∈ S, c - w ∈ K := by
    intro w hw
    have : c - w = (u0 - w) + K.starProjection (y - u0) := by rw [hc]; abel
    rw [this]
    exact K.add_mem (vsub_mem_vectorSpan ℝ hu0 hw) hp
  have hcs : c ∈ affineSpan ℝ S := by
    have := AffineSubspace.vadd_mem_of_mem_direction (s := affineSpan ℝ S)
      (v := K.starProjection (y - u0)) (by rw [direction_affineSpan]; exact hp)
      (subset_affineSpan ℝ S hu0)
    rwa [vadd_eq_add, add_comm] at this
  have horth : ∀ v ∈ K, inner ℝ (y - c) v = 0 := by
    intro v hv
    have := Submodule.starProjection_inner_eq_zero (K := K) (y - u0) v hv
    rwa [show y - u0 - K.starProjection (y - u0) = y - c by rw [hc]; abel] at this
  refine ⟨c, dist c u0, hcs, fun w hw => ?_⟩
  have e1 := pythagoras (horth _ (hcK w hw))
  have e2 := pythagoras (horth _ (hcK u0 hu0))
  rw [hy w hw] at e1
  rw [hy u0 hu0] at e2
  have : dist c w ^ 2 = dist c u0 ^ 2 := by linarith
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 this

/-! ### Vectors with negative inner products -/

theorem weights_nonneg {ι : Type*} [Fintype ι] (x : ι → Space) (l : ι → ℝ) (hl : ∑ i, l i = 1)
    (hx : ∑ i, l i • x i = 0) (hneg : ∀ i j, i ≠ j → inner ℝ (x i) (x j) < 0) :
    ∀ i, 0 ≤ l i := by
  classical
  set a : ι → ℝ := fun i => max (l i) 0 with ha_def
  set b : ι → ℝ := fun i => max (-l i) 0 with hb_def
  have ha : ∀ i, 0 ≤ a i := fun i => le_max_right _ _
  have hb : ∀ i, 0 ≤ b i := fun i => le_max_right _ _
  have hab : ∀ i, l i = a i - b i := fun i => (max_zero_sub_eq_self (l i)).symm
  have hab0 : ∀ i, a i * b i = 0 := by
    intro i
    rcases le_total (l i) 0 with h | h
    · simp only [ha_def, max_eq_right h, zero_mul]
    · simp only [hb_def, max_eq_right (neg_nonpos.2 h), mul_zero]
  have hPN : ∑ i, a i • x i = ∑ i, b i • x i := by
    have : ∑ i, a i • x i - ∑ i, b i • x i = 0 := by
      rw [← Finset.sum_sub_distrib, ← hx]
      exact Finset.sum_congr rfl fun i _ => by rw [hab i, sub_smul]
    exact sub_eq_zero.1 this
  have hle : inner ℝ (∑ i, a i • x i) (∑ j, b j • x j) ≤ 0 := by
    rw [sum_inner]
    refine Finset.sum_nonpos fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_nonpos fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
    by_cases hij : i = j
    · subst hij; rw [hab0 i, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (ha i) (hb j)) (hneg i j hij).le
  have hN : ∑ j, b j • x j = 0 := by
    rw [hPN] at hle
    exact inner_self_eq_zero.1 (le_antisymm hle real_inner_self_nonneg)
  by_contra hcon
  push Not at hcon
  obtain ⟨i0, hi0⟩ := hcon
  obtain ⟨j0, hj0⟩ : ∃ j, 0 < l j := by
    by_contra h
    push Not at h
    have := Finset.sum_nonpos (s := Finset.univ) fun i _ => h i
    rw [hl] at this
    linarith
  have hsum : ∑ i, b i * inner ℝ (x i) (x j0) = 0 := by
    have := congrArg (fun z => inner ℝ z (x j0)) hN
    simpa [sum_inner, real_inner_smul_left] using this
  have hterm : ∀ i ∈ Finset.univ, 0 ≤ -(b i * inner ℝ (x i) (x j0)) := by
    intro i _
    by_cases hij : i = j0
    · subst hij
      simp only [hb_def, max_eq_right (neg_nonpos.2 hj0.le), zero_mul, neg_zero, le_refl]
    · have := hneg i j0 hij
      nlinarith [hb i]
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hterm).1
    (by rw [Finset.sum_neg_distrib, hsum, neg_zero]) i0 (Finset.mem_univ _)
  have hb0 : b i0 = -l i0 := max_eq_left (by linarith)
  have hne : i0 ≠ j0 := by rintro rfl; linarith
  have := hneg i0 j0 hne
  rw [hb0] at h0
  nlinarith [mul_pos (neg_pos.2 hi0) (neg_pos.2 this)]

/-- Flyspeck's [XYOFCGX], in a stronger form. -/
theorem far_of_not_mem {V S : Set Space} (hV : Packing V) (hS : S ⊆ V) (hfin : S.Finite)
    {c : Space} {R : ℝ} (h : IsCC S c R) (hR : R ^ 2 < 2) {w : Space} (hw : w ∈ V)
    (hwS : w ∉ S) : 4 ≤ dist w c ^ 2 + R ^ 2 := by
  have := hfin.fintype
  have hc := h.1
  rw [← Subtype.range_coe (s := S)] at hc
  obtain ⟨l, hl, hcl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hc
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hl] at hcl
  have hx : ∑ i : S, l i • ((i : Space) - c) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hl, one_smul]
    rw [← hcl]; exact sub_self c
  have hRR : ∀ i : S, ‖(i : Space) - c‖ = R := fun i => by
    rw [← dist_eq_norm, dist_comm]; exact h.2 i i.2
  have hneg : ∀ i j : S, i ≠ j → inner ℝ ((i : Space) - c) ((j : Space) - c) < 0 := by
    intro i j hij
    have hd : 2 ≤ dist (i : Space) j := hV i (hS i.2) j (hS j.2) (fun e => hij (Subtype.ext e))
    have h4 : 4 ≤ dist (i : Space) j ^ 2 := by nlinarith
    have : dist (i : Space) j ^ 2 =
        R ^ 2 - 2 * inner ℝ ((i : Space) - c) ((j : Space) - c) + R ^ 2 := by
      rw [dist_eq_norm, show (i : Space) - j = ((i : Space) - c) - ((j : Space) - c) by abel,
        norm_sub_sq_real, hRR, hRR]
    linarith
  have hpos := weights_nonneg (fun i : S => (i : Space) - c) l hl hx hneg
  have key : ∀ i : S, 4 ≤ ‖w - c‖ ^ 2 - 2 * inner ℝ (w - c) ((i : Space) - c) + R ^ 2 := by
    intro i
    have hd : 2 ≤ dist w i := hV w hw i (hS i.2) (fun e => hwS (by rw [e]; exact i.2))
    have h4 : 4 ≤ dist w (i : Space) ^ 2 := by nlinarith
    rw [dist_eq_norm, show w - (i : Space) = (w - c) - ((i : Space) - c) by abel,
      norm_sub_sq_real, hRR] at h4
    exact h4
  have h0 : ∑ i : S, l i * inner ℝ (w - c) ((i : Space) - c) = 0 := by
    have := congrArg (fun z => inner ℝ (w - c) z) hx
    simpa [inner_sum, real_inner_smul_right] using this
  have hsum : ∑ i : S, l i * (‖w - c‖ ^ 2 - 2 * inner ℝ (w - c) ((i : Space) - c) + R ^ 2) =
      ‖w - c‖ ^ 2 + R ^ 2 := by
    calc _ = (∑ i : S, l i) * (‖w - c‖ ^ 2 + R ^ 2) -
          2 * ∑ i : S, l i * inner ℝ (w - c) ((i : Space) - c) := by
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [hl, h0]; ring
  have hge : (4 : ℝ) ≤
      ∑ i : S, l i * (‖w - c‖ ^ 2 - 2 * inner ℝ (w - c) ((i : Space) - c) + R ^ 2) := by
    calc (4 : ℝ) = ∑ i : S, l i * 4 := by rw [← Finset.sum_mul, hl, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (key i) (hpos i)
  rw [hsum] at hge
  rw [dist_eq_norm]
  exact hge

/-! ### Lists -/

theorem closestPoint_eq {s : Set Space} {a x0 : Space} (hx0 : x0 ∈ s)
    (h : ∀ y ∈ s, y ≠ x0 → dist a x0 < dist a y) : closestPoint s a = x0 := by
  have hex : ∃ x, x ∈ s ∧ ∀ y ∈ s, dist a x ≤ dist a y :=
    ⟨x0, hx0, fun y hy => by
      by_cases e : y = x0
      · rw [e]
      · exact (h y hy e).le⟩
  have hs : closestPoint s a ∈ s ∧ ∀ y ∈ s, dist a (closestPoint s a) ≤ dist a y :=
    Classical.epsilon_spec hex
  by_contra hne
  exact absurd (hs.2 x0 hx0) (not_le.2 (h _ hs.1 hne))

theorem equidist_of_mem_voronoiList {V : Set Space} {vl : List Space} (hsub : {v | v ∈ vl} ⊆ V)
    {y : Space} (hy : y ∈ voronoiList V vl) {u0 : Space} (hu0 : u0 ∈ vl) :
    ∀ w ∈ {v | v ∈ vl}, dist y w = dist y u0 := by
  intro w hw
  simp only [voronoiList, voronoiSet, mem_iInter] at hy
  exact le_antisymm (hy w hw u0 (hsub hu0)) (hy u0 hu0 w (hsub hw))

section
variable {V : Set Space} {k : ℕ} {ul : List Space}

theorem take_length (hb : BarV V k ul) {j : ℕ} (hj : j ≤ k) : (ul.take (j + 1)).length = j + 1 := by
  rw [List.length_take, hb.1]; omega

theorem take_nondg (hb : BarV V k ul) {j : ℕ} (hj : j ≤ k) : VoronoiNondg V (ul.take (j + 1)) :=
  hb.2 _ (List.take_prefix _ _) (by rw [take_length hb hj]; omega)

theorem take_nonempty (hb : BarV V k ul) {j : ℕ} (hj : j ≤ k) :
    {v | v ∈ ul.take (j + 1)}.Nonempty :=
  List.exists_mem_of_length_pos (by rw [take_length hb hj]; omega)

theorem take_subset_take {i j : ℕ} (hij : i ≤ j) :
    {v | v ∈ ul.take (i + 1)} ⊆ {v | v ∈ ul.take (j + 1)} := by
  intro v hv
  have e : ul.take (i + 1) = (ul.take (j + 1)).take (i + 1) := by
    rw [List.take_take, min_eq_left (by omega)]
  rw [mem_ofPred_eq, e] at hv
  exact List.mem_of_mem_take hv

theorem isCC_take (hb : BarV V k ul) {j : ℕ} (hj : j ≤ k) :
    ∃ c R, IsCC {v | v ∈ ul.take (j + 1)} c R := by
  have nd := take_nondg hb hj
  have hne : (voronoiList V (ul.take (j + 1))).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h3 := nd.2.2
    have h1 := nd.1
    rw [h] at h3
    unfold affDim at h3
    simp only [↓reduceIte] at h3
    omega
  obtain ⟨y, hy⟩ := hne
  obtain ⟨u0, hu0⟩ := take_nonempty hb hj
  exact exists_isCC hu0 (equidist_of_mem_voronoiList nd.2.1 hy hu0)

theorem take_full (hb : BarV V k ul) : ul.take (k + 1) = ul :=
  List.take_of_length_le (by rw [hb.1])

/-- The circumradius of each initial part is less than `sqrt 2`. -/
theorem small (hb : BarV V k ul) (hh : hl ul < Real.sqrt 2) {j : ℕ} (hj : j ≤ k) {c : Space}
    {R : ℝ} (h : IsCC {v | v ∈ ul.take (j + 1)} c R) : 0 ≤ R ∧ R ^ 2 < 2 := by
  obtain ⟨c', R', h'⟩ := isCC_take hb (le_refl k)
  have hR' : hl ul = R' := by
    have := h'.radV_eq (take_nonempty hb le_rfl)
    rwa [take_full hb] at this
  have h0 := h.nonneg (take_nonempty hb hj)
  have h0' := h'.nonneg (take_nonempty hb le_rfl)
  have e := h.sq_eq_of_subset h' (take_subset_take hj) (take_nonempty hb hj)
  rw [hR'] at hh
  have h2 : R' ^ 2 < 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  exact ⟨h0, by nlinarith [sq_nonneg (dist c' c)]⟩

theorem take_finite (j : ℕ) : {v | v ∈ ul.take (j + 1)}.Finite := List.finite_toSet _

/-- [XNHPWAB4]. -/
theorem XNHPWAB4 (V : Set Space) (ul : List Space) (k : ℕ) (hV : Packing V) (hb : BarV V k ul)
    (hh : hl ul < Real.sqrt 2) (i j : ℕ) (hij : i < j) (hj : j ≤ k) :
    hl (truncateSimplex i ul) < hl (truncateSimplex j ul) := by
  have hi : i ≤ k := by omega
  rw [truncateSimplex_eq_take (by rw [hb.1]; omega), truncateSimplex_eq_take (by rw [hb.1]; omega)]
  obtain ⟨ci, Ri, hci⟩ := isCC_take hb hi
  obtain ⟨cj, Rj, hcj⟩ := isCC_take hb hj
  show radV _ < radV _
  rw [hci.radV_eq (take_nonempty hb hi), hcj.radV_eq (take_nonempty hb hj)]
  obtain ⟨hi0, hi2⟩ := small hb hh hi hci
  obtain ⟨hj0, hj2⟩ := small hb hh hj hcj
  have hsub := take_subset_take (ul := ul) hij.le
  have e := hci.sq_eq_of_subset hcj hsub (take_nonempty hb hi)
  have hne : cj ≠ ci := by
    intro hc
    -- a point of the longer list that is not in the shorter one
    have hex : ∃ w, w ∈ {v | v ∈ ul.take (j + 1)} ∧ w ∉ {v | v ∈ ul.take (i + 1)} := by
      by_contra hcon
      push Not at hcon
      have hset : {v | v ∈ ul.take (j + 1)} = {v | v ∈ ul.take (i + 1)} :=
        Subset.antisymm hcon hsub
      have hvor : voronoiList V (ul.take (j + 1)) = voronoiList V (ul.take (i + 1)) := by
        unfold voronoiList; rw [hset]
      have h1 := (take_nondg hb hi).2.2
      have h2 := (take_nondg hb hj).2.2
      rw [hvor, take_length hb hj] at h2
      rw [take_length hb hi] at h1
      omega
    obtain ⟨w, hwj, hwi⟩ := hex
    have hfar := far_of_not_mem hV (take_nondg hb hi).2.1 (take_finite i) hci hi2
      ((take_nondg hb hj).2.1 hwj) hwi
    rw [← hc, dist_comm, hcj.2 w hwj] at hfar
    linarith
  have hpos : 0 < dist cj ci := dist_pos.2 hne
  nlinarith

/-- The points `omega_list_n` are the circumcenters of the initial parts. -/
theorem omegaListN_eq (hV : Packing V) (hb : BarV V k ul) (hh : hl ul < Real.sqrt 2) :
    ∀ j, j ≤ k → ∀ c R, IsCC {v | v ∈ ul.take (j + 1)} c R → omegaListN V ul j = c := by
  intro j
  induction j with
  | zero =>
    intro _ c R h
    obtain ⟨u0, tl, rfl⟩ : ∃ u0 tl, ul = u0 :: tl := by
      cases ul with
      | nil => have := hb.1; simp at this
      | cons a l => exact ⟨a, l, rfl⟩
    have h' : IsCC {v | v ∈ (u0 :: tl).take (0 + 1)} u0 0 := by
      refine ⟨subset_affineSpan ℝ _ (by simp), fun w hw => ?_⟩
      have : w = u0 := by simpa using hw
      rw [this, dist_self]
    exact h'.unique h
  | succ j ih =>
    intro hj c R h
    have hj' : j ≤ k := by omega
    obtain ⟨cj, Rj, hcj⟩ := isCC_take hb hj'
    have nd := take_nondg hb hj
    obtain ⟨h0, h2⟩ := small hb hh hj h
    show closestPoint (voronoiList V (truncateSimplex (j + 1) ul)) (omegaListN V ul j) = c
    rw [ih hj' cj Rj hcj, truncateSimplex_eq_take (by rw [hb.1]; omega)]
    obtain ⟨u0, hu0⟩ := take_nonempty hb hj
    refine closestPoint_eq ?_ ?_
    · simp only [voronoiList, voronoiSet, mem_iInter]
      intro u hu w hw
      show dist c u ≤ dist c w
      rw [h.2 u hu]
      by_cases hwS : w ∈ {v | v ∈ ul.take (j + 1 + 1)}
      · rw [h.2 w hwS]
      · have hfar := far_of_not_mem hV nd.2.1 (take_finite (j + 1)) h h2 hw hwS
        rw [dist_comm] at hfar
        by_contra hlt
        push Not at hlt
        nlinarith [dist_nonneg (x := c) (y := w)]
    · intro y hy hyc
      have hyd := equidist_of_mem_voronoiList nd.2.1 hy hu0
      have hcjs : cj ∈ affineSpan ℝ {v | v ∈ ul.take (j + 1 + 1)} :=
        affineSpan_mono ℝ (take_subset_take (Nat.le_succ j)) hcj.1
      have e := h.dist_sq hyd hcjs
      have hpos : 0 < dist y c := dist_pos.2 hyc
      rw [dist_comm cj c, dist_comm cj y]
      by_contra hle
      push Not at hle
      nlinarith [dist_nonneg (x := c) (y := cj), dist_nonneg (x := y) (y := cj)]

/-- [XNHPWAB1]. -/
theorem XNHPWAB1 (V : Set Space) (ul : List Space) (k : ℕ) (hV : Packing V) (hb : BarV V k ul)
    (hh : hl ul < Real.sqrt 2) : omegaList V ul = circumcenter {v | v ∈ ul} := by
  obtain ⟨c, R, h⟩ := isCC_take hb (le_refl k)
  have e := omegaListN_eq hV hb hh k le_rfl c R h
  rw [take_full hb] at h
  rw [h.circumcenter_eq, ← e]
  show omegaListN V ul (ul.length - 1) = omegaListN V ul k
  rw [hb.1]; rfl

end

end Kepler.Sample.Xnhpwab
