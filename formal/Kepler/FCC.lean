/-
The face-centered cubic lattice is a packing of density `π / √18`.

The Kepler conjecture (`Kepler.KeplerConjecture`, in `Kepler.Statement`) says that no packing of
unit balls has density greater than `π / √18`.  This file shows that the bound is achieved: the
face-centered cubic lattice `fcc` is a packing (`fcc_packing`), and the number of its points in the
ball of radius `r` is `π r³ / √18` up to an error of order `r²` (`fcc_density_lower_bound`,
`fcc_density_upper_bound`), so that

    `|fcc ∩ B(0, r)| / r³ → π / √18`    as `r → ∞`    (`fcc_density_tendsto`).

The proof is elementary and does not use the Kepler conjecture.  The lattice is the `ℤ`-span of the
basis `√2 (1, 1, 0)`, `√2 (1, 0, 1)`, `√2 (0, 1, 1)`, whose fundamental parallelepiped `fccCell`
has volume `4 √2 = (4/3) √18` and diameter at most `6`.  The translates of `fccCell` by the lattice
points tile space, and comparing the cells attached to the lattice points in `B(0, r)` with the
balls of radius `r - 6` and `r + 6` gives the two bounds.
-/
import Kepler.Statement
import Mathlib.Algebra.Module.ZLattice.Basic

namespace Kepler

open MeasureTheory Metric Set Module
open scoped Pointwise

/-! ### The lattice and its basis -/

/-- The face-centered cubic lattice, scaled so that the nearest-neighbor distance is `2`:
the points `√2 (a, b, c)` with `a, b, c` integers and `a + b + c` even. -/
def fcc : Set Space :=
  {x | ∃ a b c : ℤ, Even (a + b + c) ∧
    x 0 = Real.sqrt 2 * a ∧ x 1 = Real.sqrt 2 * b ∧ x 2 = Real.sqrt 2 * c}

/-- The basis `√2 (1, 1, 0)`, `√2 (1, 0, 1)`, `√2 (0, 1, 1)` of the face-centered cubic lattice. -/
noncomputable def fccVec : Fin 3 → Space :=
  ![!₂[Real.sqrt 2, Real.sqrt 2, 0],
    !₂[Real.sqrt 2, 0, Real.sqrt 2],
    !₂[0, Real.sqrt 2, Real.sqrt 2]]

/-- The coordinates of an integer combination of the basis vectors. -/
theorem sqrt_two_pos' : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)

/-- The coordinates of an integer combination of the basis vectors. -/
theorem fcc_comb_coords (n : Fin 3 → ℤ) :
    (∑ i, n i • fccVec i) 0 = Real.sqrt 2 * ((n 0 : ℝ) + n 1) ∧
    (∑ i, n i • fccVec i) 1 = Real.sqrt 2 * ((n 0 : ℝ) + n 2) ∧
    (∑ i, n i • fccVec i) 2 = Real.sqrt 2 * ((n 1 : ℝ) + n 2) := by
  simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, zsmul_eq_mul, fccVec]
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> ring

/-- The face-centered cubic lattice is exactly the set of integer combinations of `fccVec`. -/
theorem mem_fcc_iff_exists_comb (x : Space) :
    x ∈ fcc ↔ ∃ n : Fin 3 → ℤ, x = ∑ i, n i • fccVec i := by
  constructor
  · rintro ⟨a, b, c, heven, h0, h1, h2⟩
    rw [Int.even_iff] at heven
    refine ⟨![(a + b - c) / 2, (a - b + c) / 2, (-a + b + c) / 2], ?_⟩
    obtain ⟨e0, e1, e2⟩ := fcc_comb_coords ![(a + b - c) / 2, (a - b + c) / 2, (-a + b + c) / 2]
    have d0 : ((a + b - c) / 2) * 2 = a + b - c := Int.ediv_mul_cancel (by omega)
    have d1 : ((a - b + c) / 2) * 2 = a - b + c := Int.ediv_mul_cancel (by omega)
    have d2 : ((-a + b + c) / 2) * 2 = -a + b + c := Int.ediv_mul_cancel (by omega)
    have d0' : (((a + b - c) / 2 : ℤ) : ℝ) * 2 = (a : ℝ) + b - c := by exact_mod_cast d0
    have d1' : (((a - b + c) / 2 : ℤ) : ℝ) * 2 = (a : ℝ) - b + c := by exact_mod_cast d1
    have d2' : (((-a + b + c) / 2 : ℤ) : ℝ) * 2 = -(a : ℝ) + b + c := by exact_mod_cast d2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at e0 e1 e2
    have c0 : x 0 = (∑ i, ![(a + b - c) / 2, (a - b + c) / 2, (-a + b + c) / 2] i • fccVec i) 0 := by
      rw [h0, e0]; congr 1; linarith
    have c1 : x 1 = (∑ i, ![(a + b - c) / 2, (a - b + c) / 2, (-a + b + c) / 2] i • fccVec i) 1 := by
      rw [h1, e1]; congr 1; linarith
    have c2 : x 2 = (∑ i, ![(a + b - c) / 2, (a - b + c) / 2, (-a + b + c) / 2] i • fccVec i) 2 := by
      rw [h2, e2]; congr 1; linarith
    ext j
    fin_cases j
    · exact c0
    · exact c1
    · exact c2
  · rintro ⟨n, rfl⟩
    obtain ⟨e0, e1, e2⟩ := fcc_comb_coords n
    refine ⟨n 0 + n 1, n 0 + n 2, n 1 + n 2, ?_, ?_, ?_, ?_⟩
    · exact ⟨n 0 + n 1 + n 2, by ring⟩
    · rw [e0]; push_cast; ring
    · rw [e1]; push_cast; ring
    · rw [e2]; push_cast; ring

/-- The basis vectors are linearly independent. -/
theorem fccVec_linearIndependent : LinearIndependent ℝ fccVec := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hs := sqrt_two_pos'.ne'
  have key : ∀ j, (∑ i, g i • fccVec i) j = 0 := fun j => by rw [hg]; rfl
  have k0 := key 0
  have k1 := key 1
  have k2 := key 2
  simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, fccVec] at k0 k1 k2
  simp at k0 k1 k2
  have h0 : g 0 + g 1 = 0 :=
    (mul_eq_zero.1 (show Real.sqrt 2 * (g 0 + g 1) = 0 by linarith)).resolve_left hs
  have h1 : g 0 + g 2 = 0 :=
    (mul_eq_zero.1 (show Real.sqrt 2 * (g 0 + g 2) = 0 by linarith)).resolve_left hs
  have h2 : g 1 + g 2 = 0 :=
    (mul_eq_zero.1 (show Real.sqrt 2 * (g 1 + g 2) = 0 by linarith)).resolve_left hs
  fin_cases i
  · show g 0 = 0; linarith
  · show g 1 = 0; linarith
  · show g 2 = 0; linarith

/-- The basis `fccVec` of `ℝ³`. -/
noncomputable def fccBasis : Basis (Fin 3) ℝ Space :=
  basisOfLinearIndependentOfCardEqFinrank fccVec_linearIndependent (by simp)

@[simp] theorem fccBasis_apply (i : Fin 3) : fccBasis i = fccVec i := by
  simp [fccBasis]

/-- The face-centered cubic lattice is the `ℤ`-span of its basis. -/
theorem fcc_eq_span : fcc = (Submodule.span ℤ (Set.range fccVec) : Set Space) := by
  ext x
  rw [mem_fcc_iff_exists_comb, SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
  simp only [eq_comm]

theorem mem_fcc_iff_mem_span (x : Space) :
    x ∈ fcc ↔ x ∈ Submodule.span ℤ (Set.range (fccBasis : Fin 3 → Space)) := by
  have : (fccBasis : Fin 3 → Space) = fccVec := funext fccBasis_apply
  rw [this, fcc_eq_span]
  rfl

/-! ### The packing property -/

/-- A nonzero point of the face-centered cubic lattice has norm at least `2`. -/
theorem two_le_norm_of_mem_fcc {x : Space} (hx : x ∈ fcc) (hx0 : x ≠ 0) : 2 ≤ ‖x‖ := by
  obtain ⟨a, b, c, heven, h0, h1, h2⟩ := hx
  rw [Int.even_iff] at heven
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnorm : ‖x‖ ^ 2 = 2 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2 + (c : ℝ) ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, h0, h1, h2]
    linear_combination ((a : ℝ) ^ 2 + (b : ℝ) ^ 2 + (c : ℝ) ^ 2) * hsq
  have habc : ¬(a = 0 ∧ b = 0 ∧ c = 0) := by
    rintro ⟨rfl, rfl, rfl⟩
    apply hx0
    ext j
    fin_cases j <;> simp [h0, h1, h2]
  -- If a coordinate is the only nonzero one, it is even, hence at least 2 in absolute value.
  have even_abs : ∀ n : ℤ, n % 2 = 0 → n ≠ 0 → 2 ≤ |n| := by
    intro n he hn
    have hdvd : (2 : ℤ) ∣ n := Int.dvd_of_emod_eq_zero he
    have hn2 : n = 2 * (n / 2) := (Int.mul_ediv_cancel' hdvd).symm
    have hk : n / 2 ≠ 0 := by intro h; apply hn; rw [hn2, h, mul_zero]
    have := Int.one_le_abs hk
    rw [hn2, abs_mul]
    norm_num
    omega
  have sq_ge_one : ∀ n : ℤ, n ≠ 0 → 1 ≤ n ^ 2 := by
    intro n hn
    have := Int.one_le_abs hn
    nlinarith [sq_abs n]
  have sq_ge_four : ∀ n : ℤ, 2 ≤ |n| → 4 ≤ n ^ 2 := by
    intro n hn
    nlinarith [sq_abs n]
  have hint : (2 : ℤ) ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0
    · exact absurd ⟨ha, hb, hc⟩ habc
    · have := sq_ge_four c (even_abs c (by omega) hc); nlinarith [sq_nonneg a, sq_nonneg b]
    · have := sq_ge_four b (even_abs b (by omega) hb); nlinarith [sq_nonneg a, sq_nonneg c]
    · have := sq_ge_one b hb; have := sq_ge_one c hc; nlinarith [sq_nonneg a]
    · have := sq_ge_four a (even_abs a (by omega) ha); nlinarith [sq_nonneg b, sq_nonneg c]
    · have := sq_ge_one a ha; have := sq_ge_one c hc; nlinarith [sq_nonneg b]
    · have := sq_ge_one a ha; have := sq_ge_one b hb; nlinarith [sq_nonneg c]
    · have := sq_ge_one a ha; have := sq_ge_one b hb; nlinarith [sq_nonneg c]
  have hreal : (2 : ℝ) ≤ (a : ℝ) ^ 2 + (b : ℝ) ^ 2 + (c : ℝ) ^ 2 := by exact_mod_cast hint
  have h4 : 4 ≤ ‖x‖ ^ 2 := by rw [hnorm]; linarith
  nlinarith [norm_nonneg x]

/-- The face-centered cubic lattice is a packing: distinct points are at distance at least `2`. -/
theorem fcc_packing : Packing fcc := by
  intro u hu v hv huv
  have hsub : u - v ∈ fcc := by
    obtain ⟨a, b, c, he, h0, h1, h2⟩ := hu
    obtain ⟨a', b', c', he', h0', h1', h2'⟩ := hv
    refine ⟨a - a', b - b', c - c', ?_, ?_, ?_, ?_⟩
    · rw [Int.even_iff] at he he' ⊢; omega
    · simp [h0, h0']; ring
    · simp [h1, h1']; ring
    · simp [h2, h2']; ring
  rw [dist_eq_norm]
  exact two_le_norm_of_mem_fcc hsub (sub_ne_zero.2 huv)

/-! ### The fundamental cell -/

/-- The fundamental parallelepiped of the face-centered cubic lattice: the points whose
coordinates in the basis `fccVec` lie in `[0, 1)`. -/
noncomputable def fccCell : Set Space := ZSpan.fundamentalDomain fccBasis

theorem measurableSet_fccCell : MeasurableSet fccCell :=
  ZSpan.fundamentalDomain_measurableSet fccBasis

/-- Every basis vector has norm `2`. -/
theorem norm_fccVec (i : Fin 3) : ‖fccVec i‖ = 2 := by
  have hsq : ‖fccVec i‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    fin_cases i <;> simp [fccVec, Real.norm_eq_abs, sq_abs] <;> nlinarith
  nlinarith [norm_nonneg (fccVec i)]

/-- The fundamental cell lies in the closed ball of radius `6`. -/
theorem norm_le_six_of_mem_fccCell {y : Space} (hy : y ∈ fccCell) : ‖y‖ ≤ 6 := by
  have h := ZSpan.norm_fract_le fccBasis y
  rw [ZSpan.fract_eq_self.2 hy] at h
  simp only [fccBasis_apply, norm_fccVec, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  norm_num at h
  exact h

/-- Every point of space lies in the translate of the fundamental cell by a lattice point,
at distance at most `6` from that lattice point. -/
theorem exists_fcc_floor (x : Space) :
    ∃ v ∈ fcc, x - v ∈ fccCell ∧ ‖x - v‖ ≤ 6 := by
  refine ⟨ZSpan.floor fccBasis x, ?_, ?_, ?_⟩
  · exact (mem_fcc_iff_mem_span _).2 (ZSpan.floor fccBasis x).2
  · rw [← ZSpan.fract_apply]
    exact ZSpan.fract_mem_fundamentalDomain fccBasis x
  · rw [← ZSpan.fract_apply]
    have h := ZSpan.norm_fract_le fccBasis x
    simp only [fccBasis_apply, norm_fccVec, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    norm_num at h
    exact h

/-- Translates of the fundamental cell by distinct lattice points are disjoint. -/
theorem disjoint_fccCell_vadd {v w : Space} (hv : v ∈ fcc) (hw : w ∈ fcc) (hvw : v ≠ w) :
    Disjoint ((v + ·) '' fccCell) ((w + ·) '' fccCell) := by
  rw [Set.disjoint_left]
  rintro x ⟨y, hy, rfl⟩ ⟨z, hz, hzv⟩
  -- `y = v + y - v` and `z = v + y - w`, which differ by the lattice vector `v - w`.
  have hy' : y ∈ fccCell := hy
  have hz' : z ∈ fccCell := hz
  have hyf : ZSpan.fract fccBasis y = y := ZSpan.fract_eq_self.2 hy'
  have hzf : ZSpan.fract fccBasis z = z := ZSpan.fract_eq_self.2 hz'
  have hdiff : y - z ∈ Submodule.span ℤ (Set.range (fccBasis : Fin 3 → Space)) := by
    have : y - z = w - v := by
      have : v + y = w + z := hzv.symm
      linear_combination (norm := module) this
    rw [this]
    exact Submodule.sub_mem _ ((mem_fcc_iff_mem_span w).1 hw) ((mem_fcc_iff_mem_span v).1 hv)
  have : y = z := by
    have h := ZSpan.fract_add_ZSpan fccBasis z (v := y - z) hdiff
    rw [show z + (y - z) = y by abel, hzf] at h
    rw [← hyf, h]
  apply hvw
  have h : v + y = w + z := hzv.symm
  rw [‹y = z›] at h
  exact add_right_cancel h


/-- The fundamental cell has volume `4 √2`. -/
theorem volume_fccCell : volume fccCell = ENNReal.ofReal (4 * Real.sqrt 2) := by
  let e : Space ≃ₗ[ℝ] (Fin 3 → ℝ) := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
  have himg : (WithLp.ofLp : Space → (Fin 3 → ℝ)) '' fccCell =
      ZSpan.fundamentalDomain (fccBasis.map e) := by
    have := ZSpan.map_fundamentalDomain fccBasis e
    exact this
  have hpre : (WithLp.ofLp : Space → (Fin 3 → ℝ)) '' fccCell =
      (WithLp.toLp 2 : (Fin 3 → ℝ) → Space) ⁻¹' fccCell := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hy; exact ⟨WithLp.toLp 2 y, hy, rfl⟩
  have hvol : volume ((WithLp.ofLp : Space → (Fin 3 → ℝ)) '' fccCell) = volume fccCell := by
    rw [hpre]
    exact (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
      measurableSet_fccCell.nullMeasurableSet
  rw [← hvol, himg, ZSpan.volume_fundamentalDomain]
  congr 2
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Basis.map_apply]
  have he : ∀ i j, e (fccBasis j) i = fccVec j i := by
    intro i j
    rw [fccBasis_apply]
    rfl
  simp only [he, fccVec]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  rw [abs_of_nonpos]
  · ring_nf
  · nlinarith

/-- The face-centered cubic lattice has finitely many points in any ball. -/
theorem fcc_inter_ball_finite (r : ℝ) : (fcc ∩ Metric.ball (0 : Space) r).Finite := by
  have h := ZSpan.setFinite_inter fccBasis (s := Metric.ball (0 : Space) r) isBounded_ball
  rw [Set.inter_comm] at h
  convert h using 2
  ext x
  exact mem_fcc_iff_mem_span x


/-- The volume of a ball in `ℝ³`. -/
theorem volume_ball_three (x : Space) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) = ENNReal.ofReal (4 / 3 * Real.pi * r ^ 3) := by
  rw [EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin]
  have hG : Real.Gamma ((3 : ℝ) / 2 + 1) = 3 / 4 * Real.sqrt Real.pi := by
    rw [Real.Gamma_add_one (by norm_num)]
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  rw [show ((3 : ℕ) : ℝ) / 2 + 1 = (3 : ℝ) / 2 + 1 by norm_num, hG]
  rw [← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr _)]
  congr 1
  have hsp : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  field_simp
  ring_nf
  rw [hsp]

theorem measurableSet_vadd_fccCell (v : Space) : MeasurableSet ((v + ·) '' fccCell) := by
  rw [Set.image_add_left]
  exact measurableSet_fccCell.preimage (measurable_const_add _)

theorem volume_vadd_fccCell (v : Space) : volume ((v + ·) '' fccCell) = volume fccCell := by
  rw [Set.image_add_left, measure_preimage_add]

/-- The cells attached to a finite set of lattice points are pairwise disjoint. -/
theorem pairwiseDisjoint_fccCell {S : Finset Space} (hS : ∀ v ∈ S, v ∈ fcc) :
    (S : Set Space).PairwiseDisjoint fun v => (v + ·) '' fccCell := by
  intro v hv w hw hvw
  exact disjoint_fccCell_vadd (hS v hv) (hS w hw) hvw

/-- The volume of a finite union of lattice translates of the fundamental cell. -/
theorem volume_biUnion_fccCell {S : Finset Space} (hS : ∀ v ∈ S, v ∈ fcc) :
    volume (⋃ v ∈ S, (v + ·) '' fccCell) =
      S.card * ENNReal.ofReal (4 * Real.sqrt 2) := by
  rw [measure_biUnion_finset (pairwiseDisjoint_fccCell hS)
    (fun v _ => measurableSet_vadd_fccCell v)]
  simp only [volume_vadd_fccCell, volume_fccCell, Finset.sum_const, nsmul_eq_mul]


/-! ### Comparing cells with balls -/

/-- The lattice points of `fcc` in the ball of radius `r`, as a finite set. -/
noncomputable def fccPoints (r : ℝ) : Finset Space :=
  (fcc_inter_ball_finite r).toFinset

theorem mem_fccPoints {r : ℝ} {v : Space} : v ∈ fccPoints r ↔ v ∈ fcc ∧ v ∈ Metric.ball 0 r := by
  simp [fccPoints, Set.Finite.mem_toFinset]

theorem card_fccPoints (r : ℝ) : (fccPoints r).card = (fcc ∩ Metric.ball (0 : Space) r).ncard := by
  rw [Set.ncard_eq_toFinset_card _ (fcc_inter_ball_finite r)]
  rfl

/-- The ball of radius `r - 6` is contained in the cells attached to the lattice points in the
ball of radius `r`. -/
theorem ball_subset_biUnion_fccCell (r : ℝ) :
    Metric.ball (0 : Space) (r - 6) ⊆ ⋃ v ∈ fccPoints r, (v + ·) '' fccCell := by
  intro x hx
  obtain ⟨v, hv, hxv, hdist⟩ := exists_fcc_floor x
  have hxnorm : ‖x‖ < r - 6 := by
    simpa [mem_ball_zero_iff] using hx
  have hvball : v ∈ Metric.ball (0 : Space) r := by
    rw [mem_ball_zero_iff]
    have : ‖v‖ ≤ ‖x‖ + ‖x - v‖ := by
      calc ‖v‖ = ‖x - (x - v)‖ := by congr 1; abel
        _ ≤ ‖x‖ + ‖x - v‖ := norm_sub_le _ _
    linarith
  refine Set.mem_iUnion₂.2 ⟨v, mem_fccPoints.2 ⟨hv, hvball⟩, ⟨x - v, hxv, ?_⟩⟩
  simp

/-- The cells attached to the lattice points in the ball of radius `r` are contained in the ball
of radius `r + 6`. -/
theorem biUnion_fccCell_subset_ball (r : ℝ) :
    (⋃ v ∈ fccPoints r, (v + ·) '' fccCell) ⊆ Metric.ball (0 : Space) (r + 6) := by
  intro x hx
  obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.1 hx
  obtain ⟨hvfc, hvball⟩ := mem_fccPoints.1 hv
  obtain ⟨y, hy, rfl⟩ := hxv
  have hvnorm : ‖v‖ < r := by simpa [mem_ball_zero_iff] using hvball
  have hy6 : ‖y‖ ≤ 6 := norm_le_six_of_mem_fccCell hy
  rw [mem_ball_zero_iff]
  calc ‖v + y‖ ≤ ‖v‖ + ‖y‖ := norm_add_le _ _
    _ < r + 6 := by linarith

/-- Volume comparison, lower bound: the ball of radius `r - 6` fits in the cells. -/
theorem volume_ball_sub_le (r : ℝ) :
    volume (Metric.ball (0 : Space) (r - 6)) ≤
      (fcc ∩ Metric.ball (0 : Space) r).ncard * ENNReal.ofReal (4 * Real.sqrt 2) := by
  calc volume (Metric.ball (0 : Space) (r - 6))
      ≤ volume (⋃ v ∈ fccPoints r, (v + ·) '' fccCell) := measure_mono (ball_subset_biUnion_fccCell r)
    _ = (fccPoints r).card * ENNReal.ofReal (4 * Real.sqrt 2) :=
        volume_biUnion_fccCell (fun v hv => (mem_fccPoints.1 hv).1)
    _ = _ := by rw [card_fccPoints]

/-- Volume comparison, upper bound: the cells fit in the ball of radius `r + 6`. -/
theorem ncard_mul_volume_le (r : ℝ) :
    (fcc ∩ Metric.ball (0 : Space) r).ncard * ENNReal.ofReal (4 * Real.sqrt 2) ≤
      volume (Metric.ball (0 : Space) (r + 6)) := by
  calc (fcc ∩ Metric.ball (0 : Space) r).ncard * ENNReal.ofReal (4 * Real.sqrt 2)
      = volume (⋃ v ∈ fccPoints r, (v + ·) '' fccCell) := by
        rw [volume_biUnion_fccCell (fun v hv => (mem_fccPoints.1 hv).1), card_fccPoints]
    _ ≤ volume (Metric.ball (0 : Space) (r + 6)) := measure_mono (biUnion_fccCell_subset_ball r)


/-! ### The density bounds -/

theorem sqrt_eighteen_eq : Real.sqrt 18 = 3 * Real.sqrt 2 := by
  rw [show (18 : ℝ) = 9 * 2 by norm_num, Real.sqrt_mul (by norm_num)]
  norm_num

theorem sqrt_eighteen_pos : 0 < Real.sqrt 18 := Real.sqrt_pos.2 (by norm_num)

/-- Convert a comparison of volumes into a comparison of real numbers. -/
theorem ofReal_le_ncard_mul {a : ℝ} {n : ℕ}
    (h : ENNReal.ofReal a ≤ n * ENNReal.ofReal (4 * Real.sqrt 2)) :
    a ≤ n * (4 * Real.sqrt 2) := by
  have hfin : (n : ENNReal) * ENNReal.ofReal (4 * Real.sqrt 2) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) ENNReal.ofReal_ne_top
  have := ENNReal.toReal_mono hfin h
  rw [ENNReal.toReal_ofReal', ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity)] at this
  exact le_trans (le_max_left a 0) this


theorem ncard_mul_le_of_le_ofReal {b : ℝ} {n : ℕ} (hb : 0 ≤ b)
    (h : n * ENNReal.ofReal (4 * Real.sqrt 2) ≤ ENNReal.ofReal b) :
    n * (4 * Real.sqrt 2) ≤ b := by
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal hb] at this

/-- For `r > 6`, the number of lattice points in the ball of radius `r` is at least
`π (r - 6)³ / √18`. -/
theorem fcc_ncard_ge_of_six_lt {r : ℝ} (hr : 6 < r) :
    Real.pi * (r - 6) ^ 3 / Real.sqrt 18 ≤
      ((fcc ∩ Metric.ball (0 : Space) r).ncard : ℝ) := by
  have h := ofReal_le_ncard_mul (a := 4 / 3 * Real.pi * (r - 6) ^ 3) (by
    have := volume_ball_sub_le r
    rwa [volume_ball_three 0 (by linarith)] at this)
  have hs2 : 0 < Real.sqrt 2 := sqrt_two_pos'
  rw [sqrt_eighteen_eq]
  have hπ := Real.pi_pos
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- The number of lattice points in the ball of radius `r` is at most `π (r + 6)³ / √18`,
for `r ≥ 0`. -/
theorem fcc_ncard_le {r : ℝ} (hr : 0 ≤ r) :
    ((fcc ∩ Metric.ball (0 : Space) r).ncard : ℝ) ≤
      Real.pi * (r + 6) ^ 3 / Real.sqrt 18 := by
  have h := ncard_mul_le_of_le_ofReal (b := 4 / 3 * Real.pi * (r + 6) ^ 3) (by positivity) (by
    have := ncard_mul_volume_le r
    rwa [volume_ball_three 0 (by linarith)] at this)
  rw [sqrt_eighteen_eq]
  rw [le_div_iff₀ (by positivity)]
  nlinarith


/-- `(r - 6)³ ≥ r³ - 234 r²` for `r > 6`. -/
theorem sub_six_cube_ge {r : ℝ} (hr6 : 6 < r) :
    r ^ 3 - 234 * r ^ 2 ≤ (r - 6) ^ 3 := by
  nlinarith [sq_nonneg (r - 1), sq_nonneg r, mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ r) (sq_nonneg r)]

/-- `(r + 6)³ ≤ r³ + 342 r²` for `r > 6`. -/
theorem add_six_cube_le {r : ℝ} (hr : 1 ≤ r) : (r + 6) ^ 3 ≤ r ^ 3 + 342 * r ^ 2 := by
  nlinarith [sq_nonneg (r - 1), mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ r) (sq_nonneg r),
    mul_le_mul_of_nonneg_left hr (by linarith : (0 : ℝ) ≤ r)]

/-- Lower bound: the face-centered cubic lattice has at least `π r³ / √18 - c r²` points in the
ball of radius `r`, for some constant `c` and all `r ≥ 1`. -/
theorem fcc_density_lower_bound :
    ∃ c : ℝ, ∀ r : ℝ, 1 ≤ r →
      Real.pi * r ^ 3 / Real.sqrt 18 - c * r ^ 2 ≤
        ((fcc ∩ Metric.ball (0 : Space) r).ncard : ℝ) := by
  refine ⟨Real.pi * 234 / Real.sqrt 18 + Real.pi * 216 / Real.sqrt 18, fun r hr => ?_⟩
  have hπ := Real.pi_pos
  have hs := sqrt_eighteen_pos
  have hn : (0 : ℝ) ≤ ((fcc ∩ Metric.ball (0 : Space) r).ncard : ℝ) := Nat.cast_nonneg _
  by_cases hr6 : 6 < r
  · have h1 := fcc_ncard_ge_of_six_lt hr6
    have h2 := sub_six_cube_ge hr6
    have h3 : Real.pi * (r ^ 3 - 234 * r ^ 2) / Real.sqrt 18 ≤
        Real.pi * (r - 6) ^ 3 / Real.sqrt 18 := by
      gcongr
    have h4 : Real.pi * (r ^ 3 - 234 * r ^ 2) / Real.sqrt 18 =
        Real.pi * r ^ 3 / Real.sqrt 18 - (Real.pi * 234 / Real.sqrt 18) * r ^ 2 := by
      ring
    have hc : 0 ≤ Real.pi * 216 / Real.sqrt 18 * r ^ 2 := by positivity
    linarith
  · -- For `1 ≤ r ≤ 6` the left-hand side is nonpositive.
    have hr6' : r ≤ 6 := le_of_not_gt hr6
    have hr3 : r ^ 3 ≤ 216 := by
      calc r ^ 3 ≤ 6 ^ 3 := pow_le_pow_left₀ (by linarith) hr6' 3
        _ = 216 := by norm_num
    have hsmall : Real.pi * r ^ 3 / Real.sqrt 18 ≤ Real.pi * 216 / Real.sqrt 18 := by
      gcongr
    have hr2 : 1 ≤ r ^ 2 := by nlinarith
    have hbig : Real.pi * 216 / Real.sqrt 18 ≤
        (Real.pi * 234 / Real.sqrt 18 + Real.pi * 216 / Real.sqrt 18) * r ^ 2 := by
      have hpos : 0 ≤ Real.pi * 234 / Real.sqrt 18 + Real.pi * 216 / Real.sqrt 18 := by positivity
      have hle : Real.pi * 216 / Real.sqrt 18 ≤
          Real.pi * 234 / Real.sqrt 18 + Real.pi * 216 / Real.sqrt 18 := by
        have : 0 ≤ Real.pi * 234 / Real.sqrt 18 := by positivity
        linarith
      calc Real.pi * 216 / Real.sqrt 18
          = (Real.pi * 216 / Real.sqrt 18) * 1 := by ring
        _ ≤ (Real.pi * 234 / Real.sqrt 18 + Real.pi * 216 / Real.sqrt 18) * r ^ 2 :=
            mul_le_mul hle hr2 (by norm_num) hpos
    linarith

/-- Upper bound: the face-centered cubic lattice has at most `π r³ / √18 + c r²` points in the
ball of radius `r`, for some constant `c` and all `r ≥ 1`.  This is the elementary upper bound
for this particular packing, independent of the Kepler conjecture. -/
theorem fcc_density_upper_bound :
    ∃ c : ℝ, ∀ r : ℝ, 1 ≤ r →
      ((fcc ∩ Metric.ball (0 : Space) r).ncard : ℝ) ≤
        Real.pi * r ^ 3 / Real.sqrt 18 + c * r ^ 2 := by
  refine ⟨Real.pi * 342 / Real.sqrt 18, fun r hr => ?_⟩
  have h1 := fcc_ncard_le (r := r) (by linarith)
  have h2 := add_six_cube_le hr
  have h3 : Real.pi * (r + 6) ^ 3 / Real.sqrt 18 ≤
      Real.pi * (r ^ 3 + 342 * r ^ 2) / Real.sqrt 18 := by
    gcongr
  have h4 : Real.pi * (r ^ 3 + 342 * r ^ 2) / Real.sqrt 18 =
      Real.pi * r ^ 3 / Real.sqrt 18 + (Real.pi * 342 / Real.sqrt 18) * r ^ 2 := by
    ring
  linarith


/-! ### The density limit -/

/-- The density of the face-centered cubic lattice: `|fcc ∩ B(0, r)| / r³ → π / √18` as
`r → ∞`.  Since the unit ball has volume `4π/3`, this is equivalently the limit of the ratio of
the total volume of the packing balls centered in `B(0, r)` to the volume of `B(0, r)`. -/
theorem fcc_density_tendsto :
    Filter.Tendsto (fun r : ℝ => ((fcc ∩ Metric.ball (0 : Space) r).ncard : ℝ) / r ^ 3)
      Filter.atTop (nhds (Real.pi / Real.sqrt 18)) := by
  obtain ⟨c₁, hc₁⟩ := fcc_density_lower_bound
  obtain ⟨c₂, hc₂⟩ := fcc_density_upper_bound
  have hs := sqrt_eighteen_pos
  -- The error terms `c / r` tend to `0`.
  have hinv : Filter.Tendsto (fun r : ℝ => r⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero
  have hlow : Filter.Tendsto (fun r : ℝ => Real.pi / Real.sqrt 18 - c₁ * r⁻¹)
      Filter.atTop (nhds (Real.pi / Real.sqrt 18)) := by
    have := (hinv.const_mul c₁).const_sub (Real.pi / Real.sqrt 18)
    simpa using this
  have hupp : Filter.Tendsto (fun r : ℝ => Real.pi / Real.sqrt 18 + c₂ * r⁻¹)
      Filter.atTop (nhds (Real.pi / Real.sqrt 18)) := by
    have := (hinv.const_mul c₂).const_add (Real.pi / Real.sqrt 18)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
    have hr0 : 0 < r := by linarith
    have h := hc₁ r hr
    have hdiv : (Real.pi * r ^ 3 / Real.sqrt 18 - c₁ * r ^ 2) / r ^ 3 ≤
        ((fcc ∩ Metric.ball (0 : Space) r).ncard : ℝ) / r ^ 3 :=
      div_le_div_of_nonneg_right h (by positivity)
    have heq : (Real.pi * r ^ 3 / Real.sqrt 18 - c₁ * r ^ 2) / r ^ 3 =
        Real.pi / Real.sqrt 18 - c₁ * r⁻¹ := by
      field_simp
    linarith
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
    have hr0 : 0 < r := by linarith
    have h := hc₂ r hr
    have hdiv : ((fcc ∩ Metric.ball (0 : Space) r).ncard : ℝ) / r ^ 3 ≤
        (Real.pi * r ^ 3 / Real.sqrt 18 + c₂ * r ^ 2) / r ^ 3 :=
      div_le_div_of_nonneg_right h (by positivity)
    have heq : (Real.pi * r ^ 3 / Real.sqrt 18 + c₂ * r ^ 2) / r ^ 3 =
        Real.pi / Real.sqrt 18 + c₂ * r⁻¹ := by
      field_simp
    linarith

/-- The same limit, written as the ratio of the volume of the packing balls whose centers lie in
`B(0, r)` to the volume of `B(0, r)`. -/
theorem fcc_packing_density_tendsto :
    Filter.Tendsto
      (fun r : ℝ => ((fcc ∩ Metric.ball (0 : Space) r).ncard : ℝ) * (4 * Real.pi / 3) /
        (4 * Real.pi / 3 * r ^ 3))
      Filter.atTop (nhds (Real.pi / Real.sqrt 18)) := by
  have hπ := Real.pi_pos.ne'
  refine fcc_density_tendsto.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
  field_simp

end Kepler
