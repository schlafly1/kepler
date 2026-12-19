/-
Sample port, stage 34 of `linear_programming_results`: rational enclosures of the constants of
the linear programs, and the rows that contain `sol0`, `rho`, `rhazim`, `tau`
(`formal_lp/hypermap/ineqs/lp_head_ineqs.hl`).

* `sin_upper9`, `cos_lower10`, `sin_lower11`, `cos_upper12`: Taylor bounds;
* `arccos_third_bounds`: `1.2309593 < arccos (1/3) < 1.2309595`;
* `sol0_bounds`, `c1_bounds`: the enclosures `Tame.sol0Lo`, `Tame.sol0Hi` of `sol0` and
  `Tame.c1Lo`, `Tame.c1Hi` of `sol0 / π`;
* `holds_of`: a row with interval coefficients holds when a real row inside the intervals does;
* `rowsRho_hold`, `rowsRhazim_hold`, `rowsRhazimSum_hold`, `rowsFace_hold`,
  `headRowsAll_hold`: the generated rows hold.
-/
import KeplerSample.LpRows
import KeplerSample.PentEar
import KeplerTame.LpRowsSol

namespace Kepler.Sample
open Set Function Real

/-! ### Taylor bounds -/

theorem sin_upper9 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880) - sin x := by
  refine nonneg_of_deriv
    (f := fun x => (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880) - sin x)
    (g := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) - cos x)
    (fun x => ?_) (fun x hx => sub_nonneg.2 (cos_upper8 hx)) (by simp) hx
  have := (((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
    ((hasDerivAt_pow 5 x).div_const 120)).sub ((hasDerivAt_pow 7 x).div_const 5040)).add
    ((hasDerivAt_pow 9 x).div_const 362880)).sub (hasDerivAt_sin x)
  exact this.congr_deriv (by norm_num; ring)

theorem cos_lower10 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 ≤ cos x := by
  have h : 0 ≤ cos x -
      (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800) := by
    refine nonneg_of_deriv
      (f := fun x => cos x -
        (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800))
      (g := fun x => (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880) - sin x)
      (fun x => ?_) (fun x hx => sin_upper9 hx) (by simp) hx
    have := (hasDerivAt_cos x).sub
      ((((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
      ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720)).add
      ((hasDerivAt_pow 8 x).div_const 40320)).sub ((hasDerivAt_pow 10 x).div_const 3628800))
    exact this.congr_deriv (by norm_num; ring)
  linarith

theorem sin_lower11 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ sin x -
      (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800) := by
  refine nonneg_of_deriv
    (f := fun x => sin x -
      (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800))
    (g := fun x => cos x -
      (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800))
    (fun x => ?_) (fun x hx => sub_nonneg.2 (cos_lower10 hx)) (by simp) hx
  have := (hasDerivAt_sin x).sub ((((((hasDerivAt_id x).sub
    ((hasDerivAt_pow 3 x).div_const 6)).add
    ((hasDerivAt_pow 5 x).div_const 120)).sub ((hasDerivAt_pow 7 x).div_const 5040)).add
    ((hasDerivAt_pow 9 x).div_const 362880)).sub ((hasDerivAt_pow 11 x).div_const 39916800))
  exact this.congr_deriv (by norm_num; ring)

theorem cos_upper12 {x : ℝ} (hx : 0 ≤ x) :
    cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 +
      x ^ 12 / 479001600 := by
  have h : 0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 +
      x ^ 12 / 479001600) - cos x := by
    refine nonneg_of_deriv
      (f := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 -
        x ^ 10 / 3628800 + x ^ 12 / 479001600) - cos x)
      (g := fun x => sin x -
        (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800))
      (fun x => ?_) (fun x hx => sin_lower11 hx) (by simp) hx
    have := (((((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
      ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720)).add
      ((hasDerivAt_pow 8 x).div_const 40320)).sub ((hasDerivAt_pow 10 x).div_const 3628800)).add
      ((hasDerivAt_pow 12 x).div_const 479001600)).sub (hasDerivAt_cos x)
    exact this.congr_deriv (by norm_num; ring)
  linarith

/-! ### The constants -/

/-- `1.2309593 < arccos (1/3) < 1.2309595`. -/
theorem arccos_third_bounds :
    (12309593 / 10000000 : ℝ) < arccos (1 / 3) ∧ arccos (1 / 3) < (12309595 / 10000000 : ℝ) := by
  constructor
  · by_contra hle
    push Not at hle
    have h1 := cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg (1 / 3))
      (by linarith [pi_gt_d6] : (12309593 / 10000000 : ℝ) ≤ π) hle
    rw [cos_arccos (by norm_num) (by norm_num)] at h1
    have h2 := cos_lower10 (x := 12309593 / 10000000) (by norm_num)
    have h3 : (1 / 3 : ℝ) < 1 - (12309593 / 10000000 : ℝ) ^ 2 / 2 +
        (12309593 / 10000000) ^ 4 / 24 - (12309593 / 10000000) ^ 6 / 720 +
        (12309593 / 10000000) ^ 8 / 40320 - (12309593 / 10000000) ^ 10 / 3628800 := by norm_num
    linarith
  · by_contra hle
    push Not at hle
    have h1 := cos_le_cos_of_nonneg_of_le_pi (by norm_num : (0 : ℝ) ≤ 12309595 / 10000000)
      (arccos_le_pi _) hle
    rw [cos_arccos (by norm_num) (by norm_num)] at h1
    have h2 := cos_upper12 (x := 12309595 / 10000000) (by norm_num)
    have h3 : (1 - (12309595 / 10000000 : ℝ) ^ 2 / 2 + (12309595 / 10000000) ^ 4 / 24 -
        (12309595 / 10000000) ^ 6 / 720 + (12309595 / 10000000) ^ 8 / 40320 -
        (12309595 / 10000000) ^ 10 / 3628800 + (12309595 / 10000000) ^ 12 / 479001600) <
        1 / 3 := by norm_num
    linarith

/-- `0.5512849 < sol0 < 0.5512865`. -/
theorem sol0_bounds : ((Tame.sol0Lo : ℚ) : ℝ) < sol0 ∧ sol0 < ((Tame.sol0Hi : ℚ) : ℝ) := by
  have h1 := arccos_third_bounds
  have h2 := pi_gt_d6
  have h3 := pi_lt_d6
  unfold sol0 Tame.sol0Lo Tame.sol0Hi
  push_cast
  constructor <;> norm_num at h2 h3 ⊢ <;> linarith

/-- The enclosure of `const1 = sol0 / π`. -/
theorem c1_bounds : ((Tame.c1Lo : ℚ) : ℝ) ≤ sol0 / π ∧ sol0 / π ≤ ((Tame.c1Hi : ℚ) : ℝ) := by
  have h1 := sol0_bounds
  have h2 := piLo_lt
  have h3 := piHi_gt
  have hlo : (0 : ℝ) < ((Tame.piLo : ℚ) : ℝ) := by
    unfold Tame.piLo
    push_cast
    norm_num
  have hs : (0 : ℝ) ≤ ((Tame.sol0Lo : ℚ) : ℝ) := by
    unfold Tame.sol0Lo
    push_cast
    norm_num
  unfold Tame.c1Lo Tame.c1Hi
  push_cast
  constructor
  · exact div_le_div₀ sol0_pos.le h1.1.le pi_pos h3.le
  · exact div_le_div₀ (hs.trans h1.1.le |>.trans h1.2.le) h1.2.le hlo h2.le

/-! ### Rows with interval coefficients -/

/-- `Σ a x` for real coefficients. -/
noncomputable def linC (a : List (Tame.Var × ℝ)) (x : Tame.Var → ℝ) : ℝ :=
  (a.map fun p => p.2 * x p.1).sum

theorem linC_nil (x : Tame.Var → ℝ) : linC [] x = 0 := rfl

theorem linC_cons (p : Tame.Var × ℝ) (a : List (Tame.Var × ℝ)) (x : Tame.Var → ℝ) :
    linC (p :: a) x = p.2 * x p.1 + linC a x := by
  simp [linC]

theorem linC_append (a b : List (Tame.Var × ℝ)) (x : Tame.Var → ℝ) :
    linC (a ++ b) x = linC a x + linC b x := by
  simp [linC]

theorem linC_map_one {γ : Type*} (l : List γ) (v : γ → Tame.Var) (x : Tame.Var → ℝ) :
    linC (l.map fun d => (v d, (1 : ℝ))) x = (l.map fun d => x (v d)).sum := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    rw [List.map_cons, linC_cons, ih, List.map_cons, List.sum_cons, one_mul]

/-- The real coefficients `a` are in the intervals of the entries `es`. -/
def EnclC (es : List (Tame.Var × ℚ × ℚ)) (a : List (Tame.Var × ℝ)) : Prop :=
  List.Forall₂ (fun (p : Tame.Var × ℚ × ℚ) (q : Tame.Var × ℝ) =>
    p.1 = q.1 ∧ (p.2.1 : ℝ) ≤ q.2 ∧ q.2 ≤ (p.2.2 : ℝ)) es a

theorem enclC_nil : EnclC [] [] := List.Forall₂.nil

theorem enclC_cons {v : Tame.Var} {lo hi : ℚ} {c : ℝ} {es : List (Tame.Var × ℚ × ℚ)}
    {a : List (Tame.Var × ℝ)} (h1 : (lo : ℝ) ≤ c) (h2 : c ≤ (hi : ℝ)) (h : EnclC es a) :
    EnclC ((v, lo, hi) :: es) ((v, c) :: a) :=
  List.Forall₂.cons ⟨rfl, h1, h2⟩ h

theorem enclC_append {es es' : List (Tame.Var × ℚ × ℚ)} {a a' : List (Tame.Var × ℝ)}
    (h : EnclC es a) (h' : EnclC es' a') : EnclC (es ++ es') (a ++ a') :=
  List.rel_append h h'

theorem enclC_map_one {γ : Type*} (l : List γ) (v : γ → Tame.Var) :
    EnclC (l.map fun d => (v d, (1 : ℚ), (1 : ℚ))) (l.map fun d => (v d, (1 : ℝ))) := by
  induction l with
  | nil => exact enclC_nil
  | cons d l ih =>
    exact enclC_cons (by norm_num) (by norm_num) ih

theorem enclC_aux {es : List (Tame.Var × ℚ × ℚ)} {a : List (Tame.Var × ℝ)} (h : EnclC es a)
    (x : Tame.Var → ℝ) :
    List.Forall₂ (fun (p : Tame.Var × ℚ × ℚ) (ck : ℝ) => (p.2.1 : ℝ) ≤ ck ∧ ck ≤ (p.2.2 : ℝ))
        es (a.map fun q => q.2) ∧
      (List.zipWith (fun (p : Tame.Var × ℚ × ℚ) (ck : ℝ) => ck * x p.1) es
        (a.map fun q => q.2)).sum = linC a x := by
  induction h with
  | nil => exact ⟨List.Forall₂.nil, rfl⟩
  | cons hpq _ ih =>
    refine ⟨List.Forall₂.cons hpq.2 ih.1, ?_⟩
    rw [List.map_cons, List.zipWith_cons_cons, List.sum_cons, ih.2, linC_cons, hpq.1]

/-- A row holds when a real row inside its intervals holds. -/
theorem holds_of {r : Tame.SRow} {x : Tame.Var → ℝ} (a : List (Tame.Var × ℝ)) (β : ℝ)
    (henc : EnclC r.es a) (h1 : (r.lo : ℝ) ≤ β) (h2 : β ≤ (r.hi : ℝ))
    (hx : if r.eq then linC a x = β else linC a x ≤ β) : SRow.Holds r x := by
  refine ⟨_, β, (enclC_aux henc x).1, h1, h2, ?_⟩
  rw [(enclC_aux henc x).2]
  exact hx

/-! ### The rows hold -/

variable {L : List (List ℕ)} {g : ℕ × ℕ → Space × Space} {h : ℕ → Space} {V : Set Space}
  {E : Set (Set Space)}

/-- `ln_lo`, `ln_hi`, `rho_lo`, `rho_hi`, `rho_def`. -/
theorem rowsRho_hold (hc : lpCond L g h V E) :
    ∀ r ∈ Tame.rowsRho L, SRow.Holds r (lpVal g h V E) := by
  intro r hr
  obtain ⟨i, hi, hr⟩ := List.mem_flatMap.1 hr
  have hv := lpCond_elem hc hi
  have hsub := hc.1.2.2.2.1
  have h1 := ln_lo hsub hv
  have h2 := ln_hi hsub hv
  have h3 := rho_lo hsub hv
  have h4 := rho_hi hsub hv
  have h5 := rho_def hsub hv
  have c := c1_bounds
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · apply holds_le
    simp only [linR_cons, linR_nil, lpVal]
    push_cast
    linarith
  · apply holds_le
    simp only [linR_cons, linR_nil, lpVal]
    push_cast
    linarith
  · apply holds_le
    simp only [linR_cons, linR_nil, lpVal]
    push_cast
    linarith
  · apply holds_le
    simp only [linR_cons, linR_nil, lpVal]
    push_cast
    linarith
  · refine holds_of [(Tame.Var.rho i, 1), (Tame.Var.ln i, sol0 / π)] (1 + sol0 / π)
      (enclC_cons (by norm_num) (by norm_num) (enclC_cons c.1 c.2 enclC_nil)) ?_ ?_ ?_
    · show (((1 + Tame.c1Lo : ℚ) : ℝ)) ≤ 1 + sol0 / π
      push_cast
      linarith
    · show 1 + sol0 / π ≤ (((1 + Tame.c1Hi : ℚ) : ℝ))
      push_cast
      linarith
    · simp only [↓reduceIte, linC_cons, linC_nil, lpVal]
      rw [h5]
      ring

/-- `rhazim_lo`, `rhazim_hi`, `RHB`. -/
theorem rowsRhazim_hold (hc : lpCond L g h V E) :
    ∀ r ∈ Tame.rowsRhazim L, SRow.Holds r (lpVal g h V E) := by
  intro r hr
  obtain ⟨d, hd, hr⟩ := List.mem_flatMap.1 hr
  have hD := lpCond_dartB hc hd
  have hlp := hc.1
  have h1 := rhazim_lo hlp hD
  have h2 := rhazim_hi hlp hD
  have h3 := RHB hlp hD
  have p := piHi_gt
  have s := sol0_bounds
  have c := c1_bounds
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · apply holds_le
    simp only [linR_cons, linR_nil, lpVal]
    push_cast
    linarith
  · apply holds_le
    simp only [linR_cons, linR_nil, lpVal]
    push_cast
    linarith
  · refine holds_of [(Tame.Var.rhazim d.1 d.2, 1), (Tame.Var.azim d.1 d.2, -(1 + sol0 / π))] 0
      (enclC_cons (by norm_num) (by norm_num) (enclC_cons ?_ ?_ enclC_nil)) ?_ ?_ ?_
    · push_cast
      linarith
    · push_cast
      linarith
    · show ((0 : ℚ) : ℝ) ≤ 0
      norm_num
    · show (0 : ℝ) ≤ ((0 : ℚ) : ℝ)
      norm_num
    · simp only [Bool.false_eq_true, ↓reduceIte, linC_cons, linC_nil, lpVal]
      linarith

/-- `rhazim_sum`. -/
theorem rowsRhazimSum_hold (hc : lpCond L g h V E) :
    ∀ r ∈ Tame.rowsRhazimSum L, SRow.Holds r (lpVal g h V E) := by
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
  obtain ⟨d, hd, hdi, hs⟩ := lpCond_node_sum hc hi (rhazimFan V E)
  have hD : ((g d).1, (g d).2) ∈ dartsOfHyp E V := lpCond_dart hc hd
  have h1 : ∑ᶠ x ∈ (hypermapOfFan V E).node (g d), rhazimFan V E x =
      2 * π * rhoFan (g d).1 := rhazim_sum hc.1 hD
  have e1 : (g d).1 = h i := by
    rw [hc.2.2.2.2.2.1, hdi]
  rw [hs, e1] at h1
  have p1 := piLo_lt
  have p2 := piHi_gt
  refine holds_of (((Tame.nodeDarts L i).map fun d => (Tame.Var.rhazim d.1 d.2, (1 : ℝ))) ++
      [(Tame.Var.rho i, -(2 * π))]) 0
    (enclC_append (enclC_map_one _ _) (enclC_cons ?_ ?_ enclC_nil)) ?_ ?_ ?_
  · push_cast
    linarith
  · push_cast
    linarith
  · show ((0 : ℚ) : ℝ) ≤ 0
    norm_num
  · show (0 : ℝ) ≤ ((0 : ℚ) : ℝ)
    norm_num
  · simp only [↓reduceIte]
    rw [linC_append, linC_map_one, linC_cons, linC_nil]
    have e2 : ((Tame.nodeDarts L i).map fun d => lpVal g h V E (Tame.Var.rhazim d.1 d.2)) =
        (Tame.nodeDarts L i).map fun d => rhazimFan V E (g d) := rfl
    rw [e2, h1]
    simp only [lpVal]
    ring

/-- `sol_lo`, `sol_hi`, `tau_lo`, `tau_hi`, `tau_sum`. -/
theorem rowsFace_hold (hc : lpCond L g h V E) (ht : lpTau V E) (cV : contravening V) :
    ∀ r ∈ Tame.rowsFace L, SRow.Holds r (lpVal g h V E) := by
  intro r hr
  obtain ⟨l, hl, hr⟩ := List.mem_flatMap.1 hr
  match l, hl, hr with
  | [], _, hr => simp [Tame.rowFace] at hr
  | [_], _, hr => simp [Tame.rowFace] at hr
  | a :: b :: t, hl, hr =>
    obtain ⟨-, hf, hcard, hs⟩ := lpCond_face_sum hc hl (rhazimFan V E)
    have h1 := sol_lo (V := V) (E := E) ((hypermapOfFan V E).face (g (a, b)))
    have h2 := sol_hi hc.1 hf
    have h3 := tau_lo (V := V) (E := E) ((hypermapOfFan V E).face (g (a, b)))
    have h4 := tau_hi hc.1 ht cV hf
    have h5 := tau_sum hc.1 ht hf
    rw [hcard, hs] at h5
    have p1 := piLo_lt
    have p2 := piHi_gt
    have s := sol0_bounds
    have htgt : tgt = ((Tame.tgtQ : ℚ) : ℝ) := by
      unfold tgt Tame.tgtQ
      push_cast
      norm_num
    simp only [Tame.rowFace, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · apply holds_le
      simp only [linR_cons, linR_nil, lpVal]
      push_cast
      linarith
    · apply holds_le
      simp only [linR_cons, linR_nil, lpVal]
      push_cast
      linarith
    · apply holds_le
      simp only [linR_cons, linR_nil, lpVal]
      push_cast
      linarith
    · apply holds_le
      simp only [linR_cons, linR_nil, lpVal]
      rw [← htgt]
      push_cast
      linarith
    · have e : linR (((Tame.facePairs (a :: b :: t)).map fun d =>
          (Tame.Var.rhazim d.1 d.2, (1 : ℚ))) ++ [(Tame.Var.tau a b, -1)]) (lpVal g h V E) =
          (((a :: b :: t).length - 2 : ℕ) : ℝ) * (π + sol0) := by
        rw [linR_append, linR_map_one, linR_cons, linR_nil]
        have e1 : ((Tame.facePairs (a :: b :: t)).map fun d =>
            lpVal g h V E (Tame.Var.rhazim d.1 d.2)) =
            (Tame.facePairs (a :: b :: t)).map fun d => rhazimFan V E (g d) := rfl
        rw [e1, h5]
        simp only [lpVal, List.length_cons]
        push_cast
        ring
      have h6 : (0 : ℝ) ≤ (((a :: b :: t).length - 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      apply holds_eqI
      · rw [e]
        push_cast
        exact mul_le_mul_of_nonneg_left (by linarith) h6
      · rw [e]
        push_cast
        exact mul_le_mul_of_nonneg_left (by linarith) h6

/-- The rows of every case hold at a contravening packing. -/
theorem headRowsAll_hold (hc : lpCond L g h V E) (ht : lpTau V E) (cV : contravening V) :
    ∀ r ∈ Tame.headRowsAll L, SRow.Holds r (lpVal g h V E) := by
  intro r hr
  simp only [Tame.headRowsAll, List.mem_append] at hr
  rcases hr with (((hr | hr) | hr) | hr) | hr
  · exact headRows_hold hc cV r hr
  · exact rowsRho_hold hc r hr
  · exact rowsRhazim_hold hc r hr
  · exact rowsRhazimSum_hold hc r hr
  · exact rowsFace_hold hc ht cV r hr

end Kepler.Sample
