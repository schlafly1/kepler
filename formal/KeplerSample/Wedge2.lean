/-
The first half of the main statement, stage 18: a cell is a wedge near the middle of an edge
(towards `KIZHLTL4` of `packing/KIZHLTL.hl`).

* `affGe_null_of_triple`: `aff_ge {u, v} {A, B}` is null when the four points are in a plane;
* `ball_mid_sub_rconeGe`: a ball at the middle of `u` and `v` is in `rcone_ge u v a`, `a < 1`;
* `hull_eq_wedge_near`: the convex hull of four points that are not in a plane is
  `aff_ge {u, v} {A, B}` near the middle of `u` and `v`;
* `mcell_wedge_vol`: for a cell `mcell k V [u, v, c, d]`, `2 ≤ k ≤ 4`, that is not null, the
  volume of the cell in a small ball of radius `ε` at the middle of `u` and `v` is
  `2 / 3 * θ * ε ^ 3`, with `θ` the angle `dihu2`, `dihu3` or `dihu4` of the list.
The proofs are not Flyspeck's.
-/
import KeplerSample.Wedge

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

local macro "tr" : tactic =>
  `(tactic| (simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, PiLp.neg_apply, smul_eq_mul]; ring))

theorem exists_cross_ne {e : Space} (he : e ≠ 0) : ∃ w, cross e w ≠ 0 := by
  by_contra h
  push Not at h
  have a := h e0
  have b := h e1
  have h2 : e 2 = 0 := by
    have := congrArg (fun z : Space => z 1) a
    simpa [cross_1, e0] using this
  have h1 : e 1 = 0 := by
    have := congrArg (fun z : Space => z 2) a
    simpa [cross_2, e0] using this
  have h0 : e 0 = 0 := by
    have := congrArg (fun z : Space => z 2) b
    simpa [cross_2, e1] using this
  apply he
  ext i
  fin_cases i <;> simp [h0, h1, h2]

/-- `aff_ge {u, v} {A, B}` is null when the four points are in a plane. -/
theorem affGe_null_of_triple {u v A B : Space} (huv : u ≠ v)
    (h : triple (v - u) (A - u) (B - u) = 0) : volume (affGe {u, v} {A, B}) = 0 := by
  have he : v - u ≠ 0 := sub_ne_zero.2 huv.symm
  obtain ⟨N, hN, n1, n2, n3⟩ : ∃ N : Space, N ≠ 0 ∧ inner ℝ N (v - u) = 0 ∧
      inner ℝ N (A - u) = 0 ∧ inner ℝ N (B - u) = 0 := by
    by_cases c1 : cross (v - u) (A - u) = 0
    · by_cases c2 : cross (v - u) (B - u) = 0
      · obtain ⟨w, hw⟩ := exists_cross_ne he
        refine ⟨cross (v - u) w, hw, by tr, ?_, ?_⟩
        · have : inner ℝ (cross (v - u) w) (A - u) = -inner ℝ (cross (v - u) (A - u)) w := by tr
          rw [this, c1, inner_zero_left, neg_zero]
        · have : inner ℝ (cross (v - u) w) (B - u) = -inner ℝ (cross (v - u) (B - u)) w := by tr
          rw [this, c2, inner_zero_left, neg_zero]
      · refine ⟨cross (v - u) (B - u), c2, by tr, ?_, by tr⟩
        have : inner ℝ (cross (v - u) (B - u)) (A - u) =
            -inner ℝ (cross (v - u) (A - u)) (B - u) := by tr
        rw [this, c1, inner_zero_left, neg_zero]
    · refine ⟨cross (v - u) (A - u), c1, by tr, by tr, ?_⟩
      have : inner ℝ (cross (v - u) (A - u)) (B - u) = triple (v - u) (A - u) (B - u) := by tr
      rw [this, h]
  refine measure_mono_null ?_ (plane_null hN (inner ℝ N u))
  intro x hx
  obtain ⟨α, β, γ, δ, -, -, hsum, hxe⟩ := mem_affGe_four hx
  have hy : x - u = β • (v - u) + γ • (A - u) + δ • (B - u) := by
    have hα : α = 1 - β - γ - δ := by linarith
    rw [hxe, hα]
    module
  have h0 : inner ℝ N (x - u) = 0 := by
    rw [hy, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, n1, n2, n3]
    ring
  rw [inner_sub_right] at h0
  show inner ℝ N x = inner ℝ N u
  linarith

theorem ball_mid_sub_rconeGe {u v : Space} {a : ℝ} (ha0 : 0 ≤ a) :
    ball (u + (1 / 2 : ℝ) • (v - u)) (dist u v / 2 * (1 - a) / (1 + a)) ⊆ rconeGe u v a := by
  intro x hx
  rw [mem_ball, dist_eq_norm, lt_div_iff₀ (by linarith), dist_comm, dist_eq_norm] at hx
  show inner ℝ (x - u) (v - u) ≥ dist x u * dist v u * a
  rw [dist_eq_norm, dist_eq_norm]
  have e : x - u = (1 / 2 : ℝ) • (v - u) + (x - (u + (1 / 2 : ℝ) • (v - u))) := by abel
  have h1 : ‖x - u‖ ≤ ‖v - u‖ / 2 + ‖x - (u + (1 / 2 : ℝ) • (v - u))‖ := by
    have := norm_add_le ((1 / 2 : ℝ) • (v - u)) (x - (u + (1 / 2 : ℝ) • (v - u)))
    rw [← e, norm_smul] at this
    norm_num at this
    linarith
  have h2 : inner ℝ (x - u) (v - u) =
      ‖v - u‖ ^ 2 / 2 + inner ℝ (x - (u + (1 / 2 : ℝ) • (v - u))) (v - u) := by
    have e' : inner ℝ (x - u) (v - u) = inner ℝ ((1 / 2 : ℝ) • (v - u) +
        (x - (u + (1 / 2 : ℝ) • (v - u)))) (v - u) := by rw [← e]
    rw [e', inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  have h3 : -(‖x - (u + (1 / 2 : ℝ) • (v - u))‖ * ‖v - u‖) ≤
      inner ℝ (x - (u + (1 / 2 : ℝ) • (v - u))) (v - u) :=
    (abs_le.1 (abs_real_inner_le_norm _ _)).1
  have hd := norm_nonneg (v - u)
  have hy := norm_nonneg (x - (u + (1 / 2 : ℝ) • (v - u)))
  have h4 : ‖x - u‖ * ‖v - u‖ * a ≤
      (‖v - u‖ / 2 + ‖x - (u + (1 / 2 : ℝ) • (v - u))‖) * ‖v - u‖ * a :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hd) ha0
  have h5 : 0 ≤ ‖v - u‖ * (‖v - u‖ / 2 * (1 - a) -
      ‖x - (u + (1 / 2 : ℝ) • (v - u))‖ * (1 + a)) := mul_nonneg hd (by linarith)
  nlinarith

theorem pos_of_abs_lt {β D : ℝ} (h : |β * D - D / 2| < |D| / 2) : 0 < β := by
  rcases lt_trichotomy D 0 with hD | hD | hD
  · rw [abs_of_neg hD, abs_lt] at h
    by_contra hb
    push Not at hb
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hb hD.le]
  · rw [hD] at h
    simp at h
  · rw [abs_of_pos hD, abs_lt] at h
    by_contra hb
    push Not at hb
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hb hD.le]

set_option maxHeartbeats 1600000 in
/-- The convex hull of four points that are not in a plane is a wedge near the middle of two of
them. -/
theorem hull_eq_wedge_near {u v A B : Space} (hD : triple (v - u) (A - u) (B - u) ≠ 0) :
    ∃ ε > 0, convexHull ℝ ({u, v, A, B} : Set Space) ∩ ball (u + (1 / 2 : ℝ) • (v - u)) ε =
      affGe {u, v} {A, B} ∩ ball (u + (1 / 2 : ℝ) • (v - u)) ε := by
  obtain ⟨D, hDe⟩ : ∃ D, D = triple (v - u) (A - u) (B - u) := ⟨_, rfl⟩
  rw [← hDe] at hD
  obtain ⟨N1, hN1⟩ : ∃ N1, N1 = ‖cross (A - u) (B - u)‖ := ⟨_, rfl⟩
  obtain ⟨N2, hN2⟩ : ∃ N2, N2 = ‖cross (A - v) (B - v)‖ := ⟨_, rfl⟩
  have hN1' : 0 ≤ N1 := by rw [hN1]; exact norm_nonneg _
  have hN2' : 0 ≤ N2 := by rw [hN2]; exact norm_nonneg _
  have hden : 0 < 2 * (1 + N1 + N2) := by linarith
  have hU : ({u, v} : Set Space) ∪ {A, B} = {u, v, A, B} := by
    rw [Set.insert_union, Set.singleton_union]
  refine ⟨|D| / (2 * (1 + N1 + N2)), div_pos (abs_pos.2 hD) hden, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, hb⟩
    have := convexHull_subset_affGe (s := {u, v}) (t := {A, B}) (Set.toFinite _)
    rw [hU] at this
    exact ⟨this hx, hb⟩
  · rintro ⟨hx, hb⟩
    refine ⟨?_, hb⟩
    obtain ⟨α, β, γ, δ, hγ, hδ, hsum, hxe⟩ := mem_affGe_four hx
    have hα : α = 1 - β - γ - δ := by linarith
    rw [mem_ball, dist_eq_norm, lt_div_iff₀ hden] at hb
    have hy := norm_nonneg (x - (u + (1 / 2 : ℝ) • (v - u)))
    have hε1 : ‖x - (u + (1 / 2 : ℝ) • (v - u))‖ * N1 < |D| / 2 := by
      nlinarith [mul_nonneg hy hN2']
    have hε2 : ‖x - (u + (1 / 2 : ℝ) • (v - u))‖ * N2 < |D| / 2 := by
      nlinarith [mul_nonneg hy hN1']
    have b1 : β * D - D / 2 =
        inner ℝ (cross (A - u) (B - u)) (x - (u + (1 / 2 : ℝ) • (v - u))) := by
      rw [hDe, hxe, hα]; tr
    have b2 : α * (-D) - (-D) / 2 =
        inner ℝ (cross (A - v) (B - v)) (x - (u + (1 / 2 : ℝ) • (v - u))) := by
      rw [hDe, hxe, hα]; tr
    have hβ : 0 < β := by
      refine pos_of_abs_lt (D := D) ?_
      rw [b1]
      refine (abs_real_inner_le_norm _ _).trans_lt ?_
      rw [← hN1, mul_comm]
      exact hε1
    have hα0 : 0 < α := by
      refine pos_of_abs_lt (D := -D) ?_
      rw [b2, abs_neg]
      refine (abs_real_inner_le_norm _ _).trans_lt ?_
      rw [← hN2, mul_comm]
      exact hε2
    have hc := convex_convexHull ℝ ({u, v, A, B} : Set Space)
    have hm : ∀ i : Fin 4, ![u, v, A, B] i ∈ convexHull ℝ ({u, v, A, B} : Set Space) := by
      intro i
      refine subset_convexHull ℝ _ ?_
      fin_cases i <;> simp
    have hw : ∀ i : Fin 4, 0 ≤ ![α, β, γ, δ] i := by
      intro i
      fin_cases i
      · exact hα0.le
      · exact hβ.le
      · exact hγ
      · exact hδ
    have := hc.sum_mem (t := Finset.univ) (w := ![α, β, γ, δ]) (z := ![u, v, A, B])
      (fun i _ => hw i) (by rw [Fin.sum_univ_four]; exact hsum) (fun i _ => hm i)
    rw [Fin.sum_univ_four] at this
    rw [hxe]
    exact this

/-- A set in a wedge, equal to the wedge near the middle of the axis. -/
theorem wedge_local_vol {X : Set Space} {u v A B : Space} (huv : u ≠ v)
    (hsub : X ⊆ affGe {u, v} {A, B}) (hn : volume X ≠ 0)
    (hloc : triple (v - u) (A - u) (B - u) ≠ 0 → ∃ ε0 > 0,
      X ∩ ball (u + (1 / 2 : ℝ) • (v - u)) ε0 =
        affGe {u, v} {A, B} ∩ ball (u + (1 / 2 : ℝ) • (v - u)) ε0) :
    ∃ ε0 > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε0 →
      (volume (X ∩ ball (u + (1 / 2 : ℝ) • (v - u)) ε)).toReal =
        2 / 3 * dihV u v A B * ε ^ 3 := by
  have hD : triple (v - u) (A - u) (B - u) ≠ 0 := fun h =>
    hn (measure_mono_null hsub (affGe_null_of_triple huv h))
  obtain ⟨ε0, hε0, heq⟩ := hloc hD
  refine ⟨ε0, hε0, fun ε hε hle => ?_⟩
  have e : X ∩ ball (u + (1 / 2 : ℝ) • (v - u)) ε =
      affGe {u, v} {A, B} ∩ ball (u + (1 / 2 : ℝ) • (v - u)) ε := by
    ext x
    have hx := Set.ext_iff.1 heq x
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(hx.1 ⟨h1, ball_subset_ball hle h2⟩).1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(hx.2 ⟨h1, ball_subset_ball hle h2⟩).1, h2⟩
  rw [e]
  exact vol_wedge hD (1 / 2) hε

set_option maxHeartbeats 1600000 in
/-- The volume of a cell near the middle of its first edge. -/
theorem mcell_wedge_vol {V : Set Space} (hP : Packing V) {u v c d : Space}
    (hb : BarV V 3 [u, v, c, d]) {k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ 4)
    (hn : ¬ NullSet (mcell k V [u, v, c, d])) :
    ∃ ε0 > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε0 →
      (volume (mcell k V [u, v, c, d] ∩ ball (u + (1 / 2 : ℝ) • (v - u)) ε)).toReal =
        2 / 3 * (if k = 2 then dihu2 V [u, v, c, d] else if k = 3 then dihu3 V [u, v, c, d]
          else dihu4 [u, v, c, d]) * ε ^ 3 := by
  have huv := barV_ne hP hb
  have hne : (mcell k V [u, v, c, d]).Nonempty := by
    by_contra h
    exact hn (by rw [NullSet, not_nonempty_iff_eq_empty.1 h]; exact measure_empty)
  have hm2 : ∀ l : List Space, mcell 2 V l = mcell2 V l := fun l => by simp [mcell]
  have hm3 : ∀ l : List Space, mcell 3 V l = mcell3 V l := fun l => by simp [mcell]
  have h2pos : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  interval_cases k
  · -- `mcell2`
    rw [if_pos rfl]
    rw [hm2] at hn hne ⊢
    have hc : hl [u, v] < √2 ∧ √2 ≤ hl [u, v, c, d] := by
      by_contra hc
      obtain ⟨x, hx⟩ := hne
      rw [mcell2_explicit, if_neg hc] at hx
      exact hx
    rw [mcell2_explicit, if_pos hc] at hn ⊢
    have e2 : dihu2 V [u, v, c, d] = dihV u v (mxi V [u, v, c, d]) (om3 V u v c d) := by
      show dihV u v (mxi V [u, v, c, d]) (omegaListN V [u, v, c, d] 3) = _
      rw [(omega_explicit V u v c d).2.2.2]
    rw [e2]
    refine wedge_local_vol huv inter_subset_right hn fun _ => ?_
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = hl [u, v] / √2 := ⟨_, rfl⟩
    have ha0 : 0 ≤ a := by rw [ha, hl_pair]; positivity
    have ha1 : a < 1 := by rw [ha, div_lt_one h2pos]; exact hc.1
    have hd : 0 < dist u v := dist_pos.2 huv
    rw [← ha]
    refine ⟨dist u v / 2 * (1 - a) / (1 + a),
      div_pos (mul_pos (by linarith) (by linarith)) (by linarith), ?_⟩
    have hp' : u + (1 / 2 : ℝ) • (v - u) = v + (1 / 2 : ℝ) • (u - v) := by module
    ext x
    constructor
    · rintro ⟨⟨-, k3⟩, hx⟩
      exact ⟨k3, hx⟩
    · rintro ⟨k3, hx⟩
      refine ⟨⟨⟨ball_mid_sub_rconeGe ha0 hx, ?_⟩, k3⟩, hx⟩
      have hx' := hx
      rw [hp', dist_comm u v] at hx'
      exact ball_mid_sub_rconeGe ha0 hx'
  · -- `mcell3`
    rw [if_neg (by norm_num), if_pos rfl]
    rw [hm3] at hn hne ⊢
    have hc : hl [u, v, c] < √2 ∧ √2 ≤ hl [u, v, c, d] := by
      by_contra hc
      obtain ⟨x, hx⟩ := hne
      rw [mcell3_explicit, if_neg hc] at hx
      exact hx
    have hset : ({w | w ∈ [u, v, c]} ∪ {mxi V [u, v, c, d]} : Set Space) =
        {u, v, c, mxi V [u, v, c, d]} := by
      ext w
      simp only [mem_union, mem_setOf_eq, List.mem_cons, List.mem_nil_iff, or_false,
        mem_singleton_iff, mem_insert_iff]
      tauto
    rw [mcell3_explicit, if_pos hc, hset] at hn ⊢
    have e3 : dihu3 V [u, v, c, d] = dihV u v c (mxi V [u, v, c, d]) := rfl
    rw [e3]
    have hU : ({u, v} : Set Space) ∪ {c, mxi V [u, v, c, d]} = {u, v, c, mxi V [u, v, c, d]} := by
      rw [Set.insert_union, Set.singleton_union]
    have hsub := convexHull_subset_affGe (s := {u, v}) (t := {c, mxi V [u, v, c, d]})
      (Set.toFinite _)
    rw [hU] at hsub
    exact wedge_local_vol huv hsub hn hull_eq_wedge_near
  · -- `mcell4`
    rw [if_neg (by norm_num), if_neg (by norm_num)]
    rw [mcell_ge_four le_rfl V _] at hn hne ⊢
    unfold mcell4 at hn hne ⊢
    have hh : hl [u, v, c, d] < √2 := by
      by_contra hc
      obtain ⟨x, hx⟩ := hne
      rw [if_neg hc] at hx
      exact hx
    have hset : ({w | w ∈ [u, v, c, d]} : Set Space) = {u, v, c, d} := by
      ext w
      simp only [mem_setOf_eq, List.mem_cons, List.mem_nil_iff, or_false, mem_singleton_iff,
        mem_insert_iff]
    rw [if_pos hh, hset] at hn ⊢
    have e4 : dihu4 [u, v, c, d] = dihV u v c d := rfl
    rw [e4]
    have hU : ({u, v} : Set Space) ∪ {c, d} = {u, v, c, d} := by
      rw [Set.insert_union, Set.singleton_union]
    have hsub := convexHull_subset_affGe (s := {u, v}) (t := {c, d}) (Set.toFinite _)
    rw [hU] at hsub
    exact wedge_local_vol huv hsub hn hull_eq_wedge_near

end Kepler.Sample
