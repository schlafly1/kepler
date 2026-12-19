/-
The first half of the main statement, stage 4: the two lemmas on the contact graph of a packing
in the annulus (`tame/ssreflect/FNJLBXS.vhl`: `perturbation_lemma`,
`not_surrounded_imp_on_one_side_of_plane`, `not_surrounded_ECTC`, `isolated_node_norm_ECTC`).

* `mem_ballAnnulus`, `pair_mem_ECTC`, `mem_setOfEdge_ECTC`;
* `perturbation`: a point `v` whose neighbours are on one side of a plane through `0` and `v`
  can be turned about the origin, as little as one wants, so that it moves away from all of
  them;
* `one_side`: the neighbours of a node that is not surrounded are on one side of such a plane;
* `notSurroundedECTC : NotSurroundedECTC`: a node that is not surrounded in the contact graph
  can be moved, with the same norm, so that it touches no other point;
* `isolatedNodeNormECTC : IsolatedNodeNormECTC`: at a packing with the largest `scriptL`, a
  point that touches no other point has norm `2`.

`one_side` is for any set of edges of the standard fan, and does not use that it is a fan
(`CKQOWSA`, `UBHDEUU2`): the next edge at a node
is an edge with the least angle, which exists as the node has finitely many edges.  In
`isolatedNodeNormECTC` the case of a packing with one point is not separate.
-/
import KeplerSample.ScriptLMax

namespace Kepler.Sample
open Metric Set Real

theorem mem_ballAnnulus {v : Space} : v ∈ ballAnnulus ↔ 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 2.52 := by
  unfold ballAnnulus
  rw [mem_diff, mem_closedBall, mem_ball, dist_zero_right, not_lt]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, h1⟩

theorem pair_mem_ECTC {V : Set Space} {v w : Space} :
    {v, w} ∈ ECTC V ↔ v ∈ V ∧ w ∈ V ∧ dist v w = 2 := by
  constructor
  · rintro ⟨a, b, ha, hb, -, hd, he⟩
    rcases Set.pair_eq_pair_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ha, hb, hd⟩
    · exact ⟨hb, ha, by rw [dist_comm]; exact hd⟩
  · rintro ⟨hv, hw, hd⟩
    refine ⟨v, w, hv, hw, ?_, hd, rfl⟩
    rintro rfl
    rw [dist_self] at hd
    norm_num at hd

theorem pair_mem_ESTD {V : Set Space} {v w : Space} :
    {v, w} ∈ ESTD V ↔ v ∈ V ∧ w ∈ V ∧ v ≠ w ∧ dist v w ≤ 2 * h0 := by
  constructor
  · rintro ⟨a, b, ha, hb, hne, hd, he⟩
    rcases Set.pair_eq_pair_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ha, hb, hne, hd⟩
    · exact ⟨hb, ha, hne.symm, by rw [dist_comm]; exact hd⟩
  · rintro ⟨hv, hw, hne, hd⟩
    exact ⟨v, w, hv, hw, hne, hd, rfl⟩

/-- `in_set_of_edge_ECTC`. -/
theorem mem_setOfEdge_ECTC {V : Set Space} {v w : Space} :
    w ∈ setOfEdge v V (ECTC V) ↔ v ∈ V ∧ w ∈ V ∧ dist v w = 2 :=
  ⟨fun h => pair_mem_ECTC.1 h.1, fun h => ⟨pair_mem_ECTC.2 h, h.2.1⟩⟩

/-- The points of a finite set that are more than `2` from `v` are at least `2 + ε` from it. -/
theorem exists_gap {S : Set Space} (hfin : S.Finite) (v : Space) (h : ∀ u ∈ S, 2 < dist u v) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ S, 2 + ε ≤ dist u v := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun u hu => absurd hu (notMem_empty u)⟩
  · obtain ⟨u0, hu0, hmin⟩ :=
      hfin.toFinset.exists_min_image (fun u => dist u v) (hfin.toFinset_nonempty.2 hne)
    refine ⟨dist u0 v - 2, ?_, fun u hu => ?_⟩
    · have := h u0 (hfin.mem_toFinset.1 hu0)
      linarith
    · have := hmin u (hfin.mem_toFinset.2 hu)
      linarith

/-- `Ckqowsa_3_points.dot_pos_lemma`, for two points that touch. -/
theorem dot_pos {v w : Space} (hv : 2 ≤ ‖v‖) (hw : 2 ≤ ‖w‖) (hd : dist v w = 2) :
    0 < inner ℝ w v := by
  have h := norm_sub_sq_real v w
  rw [← dist_eq_norm, hd] at h
  have hc := real_inner_comm v w
  have hv2 : 4 ≤ ‖v‖ ^ 2 := by nlinarith
  have hw2 : 4 ≤ ‖w‖ ^ 2 := by nlinarith
  linarith

/-! ### The perturbation -/

/-- `perturbation_lemma`. -/
theorem perturbation {S : Set Space} {v n : Space} {d : ℝ} (hd : 0 < d) (hv : v ≠ 0)
    (hn : n ≠ 0) (hvn : inner ℝ v n = 0)
    (hS : ∀ w ∈ S, inner ℝ w n ≤ 0 ∧ 0 < inner ℝ w v) :
    ∃ v2 : Space, ‖v2‖ = ‖v‖ ∧ (∀ w ∈ S, dist v w < dist v2 w) ∧ dist v v2 < d := by
  have hr : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hnn : 0 < ‖n‖ := norm_pos_iff.2 hn
  set r := ‖v‖ with hrdef
  -- a normal of the same length as `v`
  set m : Space := (r / ‖n‖) • n with hm
  have hk : 0 < r / ‖n‖ := div_pos hr hnn
  have hmn : ‖m‖ = r := by
    rw [hm, norm_smul, Real.norm_eq_abs, abs_of_pos hk, div_mul_cancel₀ _ hnn.ne']
  have ivv : inner ℝ v v = r ^ 2 := real_inner_self_eq_norm_sq v
  have imm : inner ℝ m m = r ^ 2 := by rw [real_inner_self_eq_norm_sq, hmn]
  have ivm : inner ℝ v m = 0 := by rw [hm, real_inner_smul_right, hvn, mul_zero]
  have imv : inner ℝ m v = 0 := by rw [real_inner_comm]; exact ivm
  have iwm : ∀ w ∈ S, inner ℝ m w ≤ 0 := by
    intro w hw
    rw [hm, real_inner_smul_left, real_inner_comm]
    exact mul_nonpos_of_nonneg_of_nonpos hk.le (hS w hw).1
  -- the coefficients
  set a : ℝ := max 0 (1 - d ^ 2 / (4 * r ^ 2)) with ha
  have ha0 : 0 ≤ a := le_max_left _ _
  have hq : 0 < d ^ 2 / (4 * r ^ 2) := by positivity
  have ha1 : a < 1 := max_lt one_pos (by linarith)
  have ha2 : (1 - a) * (4 * r ^ 2) ≤ d ^ 2 := by
    have h1 : 1 - d ^ 2 / (4 * r ^ 2) ≤ a := le_max_right _ _
    have h2 : 1 - a ≤ d ^ 2 / (4 * r ^ 2) := by linarith
    exact (le_div_iff₀ (by positivity)).1 h2
  have hb0 : 0 ≤ 1 - a ^ 2 := by nlinarith
  set b : ℝ := √(1 - a ^ 2) with hb
  have hbn : 0 ≤ b := Real.sqrt_nonneg _
  have hb2 : b ^ 2 = 1 - a ^ 2 := Real.sq_sqrt hb0
  set v2 : Space := a • v + b • m with hv2
  have e1 : inner ℝ v2 v2 = r ^ 2 := by
    have : inner ℝ v2 v2 = a * a * inner ℝ v v + a * b * inner ℝ v m + b * a * inner ℝ m v +
        b * b * inner ℝ m m := by
      simp only [hv2, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right]
      ring
    rw [this, ivv, imm, ivm, imv]
    nlinarith
  have hn2 : ‖v2‖ = r := by
    have : ‖v2‖ ^ 2 = r ^ 2 := by rw [← real_inner_self_eq_norm_sq]; exact e1
    exact (sq_eq_sq₀ (norm_nonneg _) hr.le).1 this
  refine ⟨v2, hn2, ?_, ?_⟩
  · intro w hw
    have e2 : inner ℝ v2 w = a * inner ℝ v w + b * inner ℝ m w := by
      simp only [hv2, inner_add_left, real_inner_smul_left]
    have hvw : 0 < inner ℝ v w := by rw [real_inner_comm]; exact (hS w hw).2
    have hlt : inner ℝ v2 w < inner ℝ v w := by
      have h1 : b * inner ℝ m w ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hbn (iwm w hw)
      have h2 : 0 < (1 - a) * inner ℝ v w := mul_pos (by linarith) hvw
      rw [e2]
      nlinarith
    have s1 := norm_sub_sq_real v w
    have s2 := norm_sub_sq_real v2 w
    rw [hn2] at s2
    rw [dist_eq_norm, dist_eq_norm]
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    rw [s1, s2]
    linarith
  · have e3 : inner ℝ v v2 = a * r ^ 2 := by
      have : inner ℝ v v2 = a * inner ℝ v v + b * inner ℝ v m := by
        simp only [hv2, inner_add_right, real_inner_smul_right]
      rw [this, ivv, ivm]
      ring
    have s := norm_sub_sq_real v v2
    rw [hn2, e3] at s
    rw [dist_eq_norm]
    apply lt_of_pow_lt_pow_left₀ 2 hd.le
    rw [s]
    nlinarith [sq_nonneg d, sq_pos_of_pos hd]

/-! ### The neighbours of a node that is not surrounded -/

theorem inner_cross_eq_triple (y v w : Space) : inner ℝ y (cross v w) = triple v w y := by
  simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2]
  ring

theorem inner_cross_self (v w : Space) : inner ℝ v (cross v w) = 0 := by
  simp only [inner_coord, cross_0, cross_1, cross_2]
  ring

/-- `not_surrounded_imp_on_one_side_of_plane`, for a set of edges of the standard fan. -/
theorem one_side {V : Set Space} {E : Set (Set Space)} (hP : Packing V) (hV : V ⊆ ballAnnulus)
    (hE : E ⊆ ESTD V) {v : Space}
    (hne : setOfEdge v V E ≠ ∅) (hns : ¬ surroundedNode V E v) :
    ∃ n : Space, n ≠ 0 ∧ inner ℝ v n = 0 ∧ ∀ w ∈ setOfEdge v V E, inner ℝ w n ≤ 0 := by
  unfold surroundedNode at hns
  simp only [not_forall, not_lt] at hns
  obtain ⟨⟨v', w⟩, hx, rfl, hπ⟩ := hns
  simp only at hπ hne ⊢
  -- the dart is an edge
  have hE' : ({v', w} : Set Space) ∈ E := by
    rcases hx with ⟨-, -, h0⟩ | h
    · exact absurd h0 hne
    · exact h
  obtain ⟨hv, hw, hvw, hd⟩ := pair_mem_ESTD.1 (hE hE')
  rw [h0_eq] at hd
  have hd2 : 2 ≤ dist v' w := hP v' hv w hw hvw
  have hnv := mem_ballAnnulus.1 (hV hv)
  have hnw := mem_ballAnnulus.1 (hV hw)
  have hcol : ¬ Collinear ℝ {0, v', w} := estd_not_collinear hV hP hv hw hvw hd
  refine ⟨cross v' w, ?_, inner_cross_self v' w, ?_⟩
  · -- the cross product is not zero
    intro h0
    have h1 := inner_cross_cross v' w v' w
    rw [h0, inner_zero_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm v' w] at h1
    have h2 := norm_sub_sq_real v' w
    rw [← dist_eq_norm] at h2
    have h4 : (inner ℝ v' w - ‖v'‖ * ‖w‖) * (inner ℝ v' w + ‖v'‖ * ‖w‖) = 0 := by
      linear_combination h1
    rcases mul_eq_zero.1 h4 with h5 | h5
    · have h6 : dist v' w ^ 2 = (‖v'‖ - ‖w‖) ^ 2 := by
        rw [h2]; linear_combination -2 * h5
      have h7 : (‖v'‖ - ‖w‖) ^ 2 ≤ 0.52 ^ 2 :=
        sq_le_sq' (by linarith [hnv.1, hnw.2]) (by linarith [hnv.2, hnw.1])
      nlinarith
    · have h6 : dist v' w ^ 2 = (‖v'‖ + ‖w‖) ^ 2 := by
        rw [h2]; linear_combination -2 * h5
      have h7 : (4 : ℝ) ^ 2 ≤ (‖v'‖ + ‖w‖) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [hnv.1, hnw.1]) 2
      nlinarith
  · intro w2 hw2
    rw [inner_cross_eq_triple]
    by_cases hww : w2 = w
    · rw [hww]
      obtain ⟨k, -, -, hk⟩ := triple_eq_sin hcol w
      rw [hk, azim_self hcol, sin_zero, mul_zero]
    · -- the angle from `w` to `w2` is at least `π`
      have hfin : (setOfEdge v' V E).Finite :=
        (finite_packing_annulus hP hV).subset fun u hu => hu.2
      have hwS : w ∈ setOfEdge v' V E := ⟨hE', hw⟩
      have hS1 : setOfEdge v' V E ≠ {w} := by
        intro h
        rw [h] at hw2
        exact hww hw2
      have hcard : 1 < (setOfEdge v' V E).ncard := by
        rw [Set.one_lt_ncard_iff hfin]
        exact ⟨w2, w, hw2, hwS, hww⟩
      have hazim : π ≤ azim 0 v' w (sigmaFan 0 V E v' w) := by
        unfold azimDart at hπ
        rw [if_neg hvw] at hπ
        unfold azimFan at hπ
        rw [if_pos hcard] at hπ
        exact hπ
      -- an edge with the least angle exists
      have hex : ∃ u, u ∈ setOfEdge v' V E ∧ u ≠ w ∧
          ∀ w1, w1 ∈ setOfEdge v' V E ∧ w1 ≠ w → azim 0 v' w u ≤ azim 0 v' w w1 := by
        have hfin' : (setOfEdge v' V E \ {w}).Finite := hfin.subset sdiff_subset
        obtain ⟨u, hu, hmin⟩ := hfin'.toFinset.exists_min_image (fun u => azim 0 v' w u)
          (hfin'.toFinset_nonempty.2 ⟨w2, hw2, hww⟩)
        have hu' := hfin'.mem_toFinset.1 hu
        exact ⟨u, hu'.1, hu'.2, fun w1 h1 => hmin w1 (hfin'.mem_toFinset.2 ⟨h1.1, h1.2⟩)⟩
      have hspec := Classical.epsilon_spec hex
      have hσ : sigmaFan 0 V E v' w = Classical.epsilon fun u =>
          u ∈ setOfEdge v' V E ∧ u ≠ w ∧
          ∀ w1, w1 ∈ setOfEdge v' V E ∧ w1 ≠ w → azim 0 v' w u ≤ azim 0 v' w w1 := by
        unfold sigmaFan
        rw [if_neg hS1]
      rw [hσ] at hazim
      have hge : π ≤ azim 0 v' w w2 := hazim.trans (hspec.2.2 w2 ⟨hw2, hww⟩)
      have hlt := azim_lt 0 v' w w2
      obtain ⟨k, hk0, -, hk⟩ := triple_eq_sin hcol w2
      rw [hk]
      apply mul_nonpos_of_nonneg_of_nonpos hk0
      rw [← Real.sin_sub_two_pi]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)

/-! ### A node that is not surrounded can be made isolated -/

/-- `not_surrounded_ECTC`. -/
theorem notSurroundedECTC : NotSurroundedECTC := by
  intro V v hP hV hv hns
  by_cases hiso : setOfEdge v V (ECTC V) = ∅
  · exact ⟨V, id, bijOn_id V, hP, hV, fun u _ => rfl, hiso⟩
  obtain ⟨n, hn0, hvn, hside⟩ := one_side hP hV (ECTC_sub_ESTD V) hiso hns
  have hfin := finite_packing_annulus hP hV
  have hnv := mem_ballAnnulus.1 (hV hv)
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hnv
    linarith [hnv.1]
  -- the other points that do not touch `v`
  obtain ⟨ε, hε, hgap⟩ := exists_gap
    (S := {y | y ∈ V ∧ y ≠ v ∧ 2 < dist y v}) (hfin.subset fun y hy => hy.1) v
    (fun u hu => hu.2.2)
  obtain ⟨u, hnu, hfar, hnear⟩ := perturbation (S := setOfEdge v V (ECTC V))
    (lt_min hε one_pos) hv0 hn0 hvn (by
      intro w hw
      obtain ⟨-, hwV, hd⟩ := mem_setOfEdge_ECTC.1 hw
      exact ⟨hside w hw, dot_pos hnv.1 (mem_ballAnnulus.1 (hV hwV)).1 hd⟩)
  have hvu : v ≠ u := by
    rintro rfl
    obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.2 hiso
    exact lt_irrefl _ (hfar w hw)
  have huV : u ∉ V := by
    intro huV
    have := hP v hv u huV hvu
    have := min_le_right ε 1
    linarith
  -- the other points are more than `2` from the new point
  have hgt : ∀ x ∈ V, x ≠ v → 2 < dist x u := by
    intro x hx hxv
    by_cases hd : dist x v = 2
    · have hxS : x ∈ setOfEdge v V (ECTC V) :=
        mem_setOfEdge_ECTC.2 ⟨hv, hx, by rw [dist_comm]; exact hd⟩
      have := hfar x hxS
      rw [dist_comm v x, hd, dist_comm u x] at this
      exact this
    · have h2 : 2 < dist x v := lt_of_le_of_ne (hP x hx v hv hxv) (Ne.symm hd)
      have h3 := hgap x ⟨hx, hxv, h2⟩
      have h4 := dist_triangle x u v
      have h5 := min_le_left ε 1
      rw [dist_comm u v] at h4
      linarith
  classical
  refine ⟨insert u (V \ {v}), fun x => if x = v then u else x, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro x hx
      by_cases hxv : x = v
      · simp only [hxv, ↓reduceIte]
        exact mem_insert _ _
      · simp only [hxv, ↓reduceIte]
        exact mem_insert_of_mem _ ⟨hx, hxv⟩
    · intro x hx y hy hxy
      by_cases hxv : x = v <;> by_cases hyv : y = v
      · rw [hxv, hyv]
      · simp only [hxv, hyv, ↓reduceIte] at hxy
        exact absurd (hxy ▸ hy) huV
      · simp only [hxv, hyv, ↓reduceIte] at hxy
        exact absurd (hxy ▸ hx) huV
      · simpa only [hxv, hyv, ↓reduceIte] using hxy
    · rintro y (rfl | ⟨hy, hyv⟩)
      · exact ⟨v, hv, by simp⟩
      · exact ⟨y, hy, by simp only [show y ≠ v from hyv, ↓reduceIte]⟩
  · rintro x (rfl | ⟨hx, hxv⟩) y (rfl | ⟨hy, hyv⟩) hxy
    · exact absurd rfl hxy
    · rw [dist_comm]
      exact (hgt y hy hyv).le
    · exact (hgt x hx hxv).le
    · exact hP x hx y hy hxy
  · rintro x (rfl | ⟨hx, -⟩)
    · rw [mem_ballAnnulus, hnu]
      exact hnv
    · exact hV hx
  · intro x _
    by_cases hxv : x = v
    · simp only [hxv, ↓reduceIte]
      exact hnu.symm
    · simp only [hxv, ↓reduceIte]
  · simp only [↓reduceIte]
    apply eq_empty_of_forall_notMem
    intro w hw
    obtain ⟨-, hwW, hd⟩ := mem_setOfEdge_ECTC.1 hw
    rcases hwW with rfl | ⟨hwV, hwv⟩
    · rw [dist_self] at hd
      norm_num at hd
    · have := hgt w hwV hwv
      rw [dist_comm] at this
      linarith

/-! ### An isolated point of a packing with the largest `scriptL` -/

/-- `isolated_node_norm_ECTC`. -/
theorem isolatedNodeNormECTC : IsolatedNodeNormECTC := by
  intro V v hP hV hmax hv hiso
  have hnv := mem_ballAnnulus.1 (hV hv)
  by_contra hne
  have hgt : 2 < ‖v‖ := lt_of_le_of_ne hnv.1 (Ne.symm hne)
  have hfin := finite_packing_annulus hP hV
  -- the other points are more than `2` away
  have hfar : ∀ u ∈ V \ {v}, 2 < dist u v := by
    rintro u ⟨hu, huv⟩
    refine lt_of_le_of_ne (hP u hu v hv huv) fun h => ?_
    have : u ∈ setOfEdge v V (ECTC V) :=
      mem_setOfEdge_ECTC.2 ⟨hv, hu, by rw [dist_comm]; exact h.symm⟩
    rw [hiso] at this
    exact this
  obtain ⟨ε, hε, hgap⟩ := exists_gap (hfin.subset sdiff_subset) v hfar
  -- move `v` towards the origin
  set t : ℝ := min ε (‖v‖ - 2) with ht
  have ht0 : 0 < t := lt_min hε (by linarith)
  have ht1 : t ≤ ‖v‖ - 2 := min_le_right _ _
  have ht2 : t ≤ ε := min_le_left _ _
  have hr : 0 < ‖v‖ := by linarith
  set w : Space := (1 - t / ‖v‖) • v with hw
  have hc : 0 < 1 - t / ‖v‖ := by
    rw [sub_pos, div_lt_one hr]
    linarith
  have hnw : ‖w‖ = ‖v‖ - t := by
    rw [hw, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    field_simp
  have hdw : dist v w = t := by
    have : v - w = (t / ‖v‖) • v := by
      rw [hw, sub_smul, one_smul]
      abel
    rw [dist_eq_norm, this, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos ht0 hr),
      div_mul_cancel₀ _ hr.ne']
  have hd2 : ∀ u ∈ V \ {v}, 2 ≤ dist u w := by
    intro u hu
    have h1 := hgap u hu
    have h2 := dist_triangle u w v
    rw [dist_comm w v, hdw] at h2
    linarith
  have hwV : w ∉ V \ {v} := by
    intro h
    have := hd2 w h
    rw [dist_self] at this
    linarith
  have hvV : v ∉ V \ {v} := fun h => h.2 rfl
  have hfin' : (V \ {v}).Finite := hfin.subset sdiff_subset
  have hW := hmax (insert w (V \ {v})) ⟨?_, ?_⟩
  · -- `scriptL` is larger
    have hVe : V = insert v (V \ {v}) := by
      rw [insert_sdiff_singleton, insert_eq_of_mem hv]
    have e1 : scriptL (insert w (V \ {v})) =
        lmfun (‖w‖ / 2) + ∑ᶠ x ∈ V \ {v}, lmfun (‖x‖ / 2) := by
      unfold scriptL
      exact finsum_mem_insert _ hwV hfin'
    have e2 : scriptL V = lmfun (‖v‖ / 2) + ∑ᶠ x ∈ V \ {v}, lmfun (‖x‖ / 2) := by
      conv_lhs => rw [hVe]
      unfold scriptL
      exact finsum_mem_insert _ hvV hfin'
    have hlm : lmfun (‖v‖ / 2) < lmfun (‖w‖ / 2) := by
      have hp : (0 : ℝ) < h0 - 1 := by unfold h0; norm_num
      have h1 : ‖v‖ / 2 ≤ h0 := by unfold h0; linarith [hnv.2]
      have h2 : ‖w‖ / 2 ≤ h0 := by rw [hnw]; linarith
      unfold lmfun
      rw [if_pos h1, if_pos h2]
      apply div_lt_div_of_pos_right _ hp
      rw [hnw]
      linarith
    rw [e1, e2] at hW
    linarith
  · rintro x (rfl | hx) y (rfl | hy) hxy
    · exact absurd rfl hxy
    · rw [dist_comm]
      exact hd2 y hy
    · exact hd2 x hx
    · exact hP x hx.1 y hy.1 hxy
  · rintro x (rfl | hx)
    · rw [mem_ballAnnulus, hnw]
      exact ⟨by linarith, by linarith [hnv.2]⟩
    · exact hV hx.1

end Kepler.Sample
