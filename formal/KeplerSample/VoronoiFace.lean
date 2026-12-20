/-
The first half of the main statement, stage 11: the faces of a Voronoi cell.

`exists_facet`: for a nonempty list `ul` of points of a saturated packing `V` whose Voronoi
cell `voronoi_list V ul` has dimension `d ≥ 1`, and points `q`, `p` of that cell, there is `w`
in `V` such that `voronoi_list V (ul ++ [w])` has dimension `d - 1` and has a point `p'` with
`p` on the segment from `q` to `p'`.

The proof is not Flyspeck's (which uses HOL Light's library of polyhedra).  The half line from
`q` through `p` leaves the cell at a point `p*`.  Among the constraints that are active at `p*`
and do not hold with equality on the whole cell, take a smallest family that cuts out the same
cone at `p*`.  Each constraint of that family gives a face of dimension `d - 1` through `p*`.
-/
import KeplerSample.CellFinite

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

/-- `dist x u ^ 2 - dist x w ^ 2`, an affine function of `x`. -/
noncomputable def bis (u w x : Space) : ℝ := 2 * inner ℝ (w - u) x + (‖u‖ ^ 2 - ‖w‖ ^ 2)

theorem bis_eq (u w x : Space) : bis u w x = dist x u ^ 2 - dist x w ^ 2 := by
  rw [bis, dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real, inner_sub_left,
    real_inner_comm x w, real_inner_comm x u]
  ring

theorem bis_le_iff (u w x : Space) : bis u w x ≤ 0 ↔ dist x u ≤ dist x w := by
  rw [bis_eq, sub_nonpos, sq_le_sq₀ dist_nonneg dist_nonneg]

theorem bis_lt_iff (u w x : Space) : bis u w x < 0 ↔ dist x u < dist x w := by
  rw [bis_eq, sub_neg, sq_lt_sq₀ dist_nonneg dist_nonneg]

theorem bis_eq_zero_iff (u w x : Space) : bis u w x = 0 ↔ dist x u = dist x w := by
  rw [bis_eq, sub_eq_zero, sq_eq_sq₀ dist_nonneg dist_nonneg]

theorem bis_line (u w a b : Space) (t : ℝ) :
    bis u w (a + t • (b - a)) = bis u w a + t * (bis u w b - bis u w a) := by
  simp only [bis, inner_add_right, inner_smul_right, inner_sub_right]
  ring

theorem bis_comb (u w c a b : Space) (t : ℝ) :
    bis u w (t • (a - b) + c) = t * (bis u w a - bis u w b) + bis u w c := by
  simp only [bis, inner_add_right, inner_smul_right, inner_sub_right]
  ring

theorem continuous_bis (u w : Space) : Continuous (bis u w) := by
  unfold bis
  fun_prop

/-- An affine function that vanishes on a set vanishes on its affine span. -/
theorem bis_affineSpan {u w : Space} {s : Set Space} (h : ∀ x ∈ s, bis u w x = 0) {x : Space}
    (hx : x ∈ affineSpan ℝ s) : bis u w x = 0 := by
  refine affineSpan_induction (p := fun x => bis u w x = 0) hx h ?_
  intro c a b d ha hb hd
  rw [vsub_eq_sub, vadd_eq_add, bis_comb, ha, hb, hd]; ring

/-- The points of the Voronoi cell of a list. -/
theorem mem_voronoiList_iff {V : Set Space} {u0 : Space} {tl : List Space}
    (hsub : {v | v ∈ u0 :: tl} ⊆ V) (x : Space) :
    x ∈ voronoiList V (u0 :: tl) ↔
      (∀ u ∈ u0 :: tl, bis u0 u x = 0) ∧ ∀ w ∈ V, bis u0 w x ≤ 0 := by
  constructor
  · intro hx
    refine ⟨fun u hu => ?_, fun w hw => ?_⟩
    · rw [bis_eq_zero_iff]
      exact (equidist_of_mem_voronoiList hsub hx (List.mem_cons_self) u hu).symm
    · rw [bis_le_iff]
      simp only [voronoiList, voronoiSet, mem_iInter] at hx
      exact hx u0 List.mem_cons_self w hw
  · rintro ⟨h1, h2⟩
    simp only [voronoiList, voronoiSet, mem_iInter]
    intro v hv w hw
    have e := (bis_eq_zero_iff u0 v x).1 (h1 v hv)
    rw [← e]
    exact (bis_le_iff u0 w x).1 (h2 w hw)

/-- The Voronoi cell of a list with one more point. -/
theorem mem_voronoiList_append {V : Set Space} {u0 : Space} {tl : List Space}
    (hsub : {v | v ∈ u0 :: tl} ⊆ V) {w : Space} (hw : w ∈ V) (x : Space) :
    x ∈ voronoiList V (u0 :: tl ++ [w]) ↔ x ∈ voronoiList V (u0 :: tl) ∧ bis u0 w x = 0 := by
  have hsub' : {v | v ∈ u0 :: (tl ++ [w])} ⊆ V := by
    intro v hv
    have hv' : v ∈ u0 :: (tl ++ [w]) := hv
    rw [← List.cons_append, List.mem_append, List.mem_singleton] at hv'
    rcases hv' with h | rfl
    · exact hsub h
    · exact hw
  rw [List.cons_append, mem_voronoiList_iff hsub', mem_voronoiList_iff hsub]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun u hu => h1 u ?_, h2⟩, h1 w ?_⟩
    · rw [← List.cons_append]; exact List.mem_append_left _ hu
    · rw [← List.cons_append]; exact List.mem_append_right _ (List.mem_singleton_self w)
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun u hu => ?_, h2⟩
    rw [← List.cons_append, List.mem_append, List.mem_singleton] at hu
    rcases hu with h | rfl
    · exact h1 u h
    · exact h3

theorem convex_voronoiList (V : Set Space) (vl : List Space) : Convex ℝ (voronoiList V vl) :=
  convex_voronoiSet V _

/-- The half line from `q` through another point of a compact set leaves the set. -/
theorem exists_exit {F : Set Space} (hc : IsCompact F) {q v : Space} (hv : v ≠ 0)
    (hq : q ∈ F) :
    ∃ t : ℝ, 0 ≤ t ∧ q + t • v ∈ F ∧ (∀ s, 0 ≤ s → q + s • v ∈ F → s ≤ t) := by
  set T : Set ℝ := {t | 0 ≤ t ∧ q + t • v ∈ F} with hT
  have hTc : IsClosed T := by
    have h1 : IsClosed {t : ℝ | 0 ≤ t} := isClosed_Ici
    have h2 : IsClosed ((fun t : ℝ => q + t • v) ⁻¹' F) :=
      hc.isClosed.preimage (by fun_prop)
    exact h1.inter h2
  have hne : T.Nonempty := ⟨0, le_rfl, by simpa using hq⟩
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall q
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hbd : BddAbove T := by
    refine ⟨R / ‖v‖, ?_⟩
    rintro t ⟨ht0, ht⟩
    have := hR ht
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht0] at this
    rw [le_div_iff₀ hvn]; exact this
  have hmem := hTc.csSup_mem hne hbd
  exact ⟨sSup T, hmem.1, hmem.2, fun s hs0 hs => le_csSup hbd ⟨hs0, hs⟩⟩

theorem voronoiList_subset_ball {V : Set Space} (hS : Saturated V) {u0 : Space}
    {tl : List Space} : voronoiList V (u0 :: tl) ⊆ ball u0 2 := fun _ hx =>
  mem_ball.2 (dist_lt_of_mem_voronoiClosed hS (voronoiList_subset_closed List.mem_cons_self hx))

theorem isCompact_voronoiList {V : Set Space} (hS : Saturated V) {u0 : Space}
    {tl : List Space} : IsCompact (voronoiList V (u0 :: tl)) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_voronoiList V _)
    (isBounded_ball.subset (voronoiList_subset_ball hS))

/-- Far points of the packing give strict inequalities near `u0`. -/
theorem bis_far {u0 w x : Space} (hx : dist x u0 < 3) (hw : 8 ≤ dist w u0) : bis u0 w x < 0 := by
  rw [bis_lt_iff]
  have := dist_triangle w x u0
  rw [dist_comm w x] at this
  linarith

/-- A point of a Voronoi cell at which every one of finitely many constraints is strict, when
each of them is strict somewhere on the cell. -/
theorem exists_strict {V : Set Space} {u0 : Space} {tl : List Space}
    (hsub : {v | v ∈ u0 :: tl} ⊆ V) {q : Space} (hq : q ∈ voronoiList V (u0 :: tl))
    (S : Finset Space) (hSV : ↑S ⊆ V)
    (hS : ∀ w ∈ S, ∃ x ∈ voronoiList V (u0 :: tl), bis u0 w x ≠ 0) :
    ∃ x ∈ voronoiList V (u0 :: tl), ∀ w ∈ S, bis u0 w x < 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨q, hq, by simp⟩
  | insert a S ha ih =>
    obtain ⟨x, hx, hxs⟩ := ih (fun w hw => hSV (by simp [hw]))
      (fun w hw => hS w (by simp [hw]))
    obtain ⟨y, hy, hya⟩ := hS a (by simp)
    have hle : ∀ z ∈ voronoiList V (u0 :: tl), ∀ w ∈ V, bis u0 w z ≤ 0 := fun z hz =>
      ((mem_voronoiList_iff hsub z).1 hz).2
    have haV : a ∈ V := hSV (by simp)
    have hya' : bis u0 a y < 0 := lt_of_le_of_ne (hle y hy a haV) hya
    refine ⟨x + (1 / 2 : ℝ) • (y - x), ?_, ?_⟩
    · have := convex_voronoiList V (u0 :: tl) |>.add_smul_sub_mem hx hy
        (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 by constructor <;> norm_num)
      exact this
    · intro w hw
      rw [bis_line]
      rcases Finset.mem_insert.1 hw with rfl | hw'
      · have := hle x hx w haV
        linarith
      · have h1 := hxs w hw'
        have h2 := hle y hy w (hSV (by simp [hw']))
        linarith

theorem bis_add (u w x e : Space) : bis u w (x + e) = bis u w x + 2 * inner ℝ (w - u) e := by
  simp only [bis, inner_add_right]
  ring

theorem line_mem_affineSpan {s : Set Space} {a b : Space} (ha : a ∈ affineSpan ℝ s)
    (hb : b ∈ affineSpan ℝ s) (t : ℝ) : a + t • (b - a) ∈ affineSpan ℝ s := by
  have := (affineSpan ℝ s).smul_vsub_vadd_mem t hb ha ha
  rwa [vsub_eq_sub, vadd_eq_add, add_comm] at this

set_option maxHeartbeats 1600000 in
/-- A face of dimension one less through the point where a half line leaves the cell. -/
theorem exists_facet {V : Set Space} (hP : Packing V) (hS : Saturated V) {u0 : Space}
    {tl : List Space} (hsub : {v | v ∈ u0 :: tl} ⊆ V)
    (hd : 1 ≤ Module.finrank ℝ (vectorSpan ℝ (voronoiList V (u0 :: tl))))
    {q p : Space} (hq : q ∈ voronoiList V (u0 :: tl)) (hp : p ∈ voronoiList V (u0 :: tl)) :
    ∃ w ∈ V, (voronoiList V (u0 :: tl ++ [w])).Nonempty ∧
      Module.finrank ℝ (vectorSpan ℝ (voronoiList V (u0 :: tl ++ [w]))) + 1 =
        Module.finrank ℝ (vectorSpan ℝ (voronoiList V (u0 :: tl))) ∧
      ∃ p' ∈ voronoiList V (u0 :: tl ++ [w]), p ∈ segment ℝ q p' := by
  classical
  set F := voronoiList V (u0 :: tl) with hF
  have hFA : F ⊆ affineSpan ℝ F := subset_affineSpan ℝ F
  have hle : ∀ z ∈ F, ∀ w ∈ V, bis u0 w z ≤ 0 := fun z hz =>
    ((mem_voronoiList_iff hsub z).1 hz).2
  -- a direction
  obtain ⟨v, hv0, hqv, s, hs0, hs1, hps⟩ : ∃ v : Space, v ≠ 0 ∧ q + v ∈ F ∧
      ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ p = q + s • v := by
    by_cases hpq : p = q
    · have : ∃ p0 ∈ F, p0 ≠ q := by
        by_contra hcon
        push_neg at hcon
        have hsub1 : F ⊆ {q} := fun x hx => hcon x hx
        have h0 : vectorSpan ℝ F = ⊥ := by
          rw [eq_bot_iff, ← vectorSpan_singleton ℝ q]
          exact vectorSpan_mono ℝ hsub1
        rw [h0] at hd
        simp at hd
      obtain ⟨p0, hp0, hne⟩ := this
      exact ⟨p0 - q, sub_ne_zero.2 hne, by simpa using hp0, 0, le_rfl, zero_le_one, by simp [hpq]⟩
    · exact ⟨p - q, sub_ne_zero.2 hpq, by simpa using hp, 1, zero_le_one, le_rfl, by simp⟩
  -- the exit point
  obtain ⟨t, ht0, hpt, hmax⟩ := exists_exit (isCompact_voronoiList hS) hv0 hq
  have ht1 : 1 ≤ t := hmax 1 zero_le_one (by simpa using hqv)
  set ps := q + t • v with hps_def
  have hline : ∀ r : ℝ, q + r • v ∈ affineSpan ℝ F := by
    intro r
    have := line_mem_affineSpan (hFA hq) (hFA hqv) r
    simpa using this
  have hseg : p ∈ segment ℝ q ps := by
    rw [segment_eq_image']
    refine ⟨s / t, ⟨by positivity, (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
    rw [hps, hps_def, add_sub_cancel_left]
    show q + (s / t) • t • v = q + s • v
    rw [smul_smul, div_mul_cancel₀ _ (by linarith : t ≠ 0)]
  -- the constraints
  have hWfin := KIUMVTC u0 8 hP
  set W := hWfin.toFinset with hW
  have hWmem : ∀ w, w ∈ W ↔ w ∈ V ∧ dist w u0 < 8 := by intro w; simp [hW]
  set Wn := W.filter (fun w => ¬ ∀ x ∈ F, bis u0 w x = 0) with hWn
  have hWnV : ∀ w ∈ Wn, w ∈ V := fun w hw => ((hWmem w).1 (Finset.mem_filter.1 hw).1).1
  obtain ⟨x0, hx0, hx0s⟩ := exists_strict hsub hq Wn (fun w hw => hWnV w hw) (by
    intro w hw
    have := (Finset.mem_filter.1 hw).2
    push_neg at this
    exact this)
  have hchar : ∀ x ∈ affineSpan ℝ F, dist x u0 < 3 → (∀ w ∈ Wn, bis u0 w x ≤ 0) → x ∈ F := by
    intro x hxA hx3 hxW
    rw [hF, mem_voronoiList_iff hsub]
    refine ⟨fun u hu => bis_affineSpan (fun y hy => ((mem_voronoiList_iff hsub y).1 hy).1 u hu) hxA,
      fun w hw => ?_⟩
    by_cases hwW : w ∈ W
    · by_cases hz : ∀ y ∈ F, bis u0 w y = 0
      · exact (bis_affineSpan hz hxA).le
      · exact hxW w (Finset.mem_filter.2 ⟨hwW, hz⟩)
    · have : 8 ≤ dist w u0 := by
        by_contra hlt
        exact hwW ((hWmem w).2 ⟨hw, not_le.1 hlt⟩)
      exact (bis_far hx3 this).le
  set Act := Wn.filter (fun w => bis u0 w ps = 0) with hAct
  set Nact := Wn.filter (fun w => ¬ bis u0 w ps = 0) with hNact
  have hps2 : dist ps u0 < 2 := mem_ball.1 (voronoiList_subset_ball hS hpt)
  -- the open set of the points where the constraints that are not active are strict
  set O : Set Space := {x | dist x u0 < 3} ∩ ⋂ w ∈ Nact, {x | bis u0 w x < 0} with hO
  have hOopen : IsOpen O := by
    refine (isOpen_lt (continuous_id.dist continuous_const) continuous_const).inter ?_
    exact isOpen_biInter_finset fun w _ => isOpen_lt (continuous_bis u0 w) continuous_const
  have hOmem : ∀ x, x ∈ O ↔ dist x u0 < 3 ∧ ∀ w ∈ Nact, bis u0 w x < 0 := by
    intro x; simp [hO]
  have hpsO : ps ∈ O := by
    rw [hOmem]
    refine ⟨by linarith, fun w hw => ?_⟩
    have hw' := Finset.mem_filter.1 hw
    exact lt_of_le_of_ne (hle ps hpt w (hWnV w hw'.1)) hw'.2
  have hcharO : ∀ x ∈ affineSpan ℝ F, x ∈ O → (∀ w ∈ Act, bis u0 w x ≤ 0) → x ∈ F := by
    intro x hxA hxO hxAct
    rw [hOmem] at hxO
    refine hchar x hxA hxO.1 fun w hw => ?_
    by_cases ha : bis u0 w ps = 0
    · exact hxAct w (Finset.mem_filter.2 ⟨hw, ha⟩)
    · exact (hxO.2 w (Finset.mem_filter.2 ⟨hw, ha⟩)).le
  -- a point of the line beyond the exit point violates an active constraint
  obtain ⟨y0, hy0A, a, haAct, hay0⟩ : ∃ y0 ∈ affineSpan ℝ F, ∃ a ∈ Act, 0 < bis u0 a y0 := by
    have hcont : Continuous fun r : ℝ => q + r • v := by fun_prop
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hOopen.preimage hcont) t hpsO
    have ht1' : t + ε / 2 ∈ ball t ε := by
      rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
      linarith
    have hyO : q + (t + ε / 2) • v ∈ O := hball ht1'
    have hyF : q + (t + ε / 2) • v ∉ F := by
      intro hin
      have := hmax _ (by positivity) hin
      linarith
    by_contra hcon
    push_neg at hcon
    exact hyF (hcharO _ (hline _) hyO fun w hw => hcon _ (hline _) w hw)
  -- a smallest family of active constraints with the same cone
  set fam := Act.powerset.filter (fun I : Finset Space =>
    ∀ x ∈ affineSpan ℝ F, (∀ w ∈ I, bis u0 w x ≤ 0) → ∀ w ∈ Act, bis u0 w x ≤ 0) with hfam
  have hfamne : fam.Nonempty :=
    ⟨Act, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 subset_rfl, fun x _ h => h⟩⟩
  obtain ⟨I, hI, hImin⟩ := Finset.exists_min_image fam Finset.card hfamne
  obtain ⟨hIsub, hIprop⟩ := Finset.mem_filter.1 hI
  rw [Finset.mem_powerset] at hIsub
  have hIne : I.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have := hIprop y0 hy0A (by simp [hne]) a haAct
    linarith
  obtain ⟨i, hiI⟩ := hIne
  have hiAct : i ∈ Act := hIsub hiI
  have hiWn : i ∈ Wn := (Finset.mem_filter.1 hiAct).1
  have hips : bis u0 i ps = 0 := (Finset.mem_filter.1 hiAct).2
  have hiV : i ∈ V := hWnV i hiWn
  obtain ⟨y, hyA, hyI, hiy⟩ : ∃ y ∈ affineSpan ℝ F, (∀ w ∈ I.erase i, bis u0 w y ≤ 0) ∧
      0 < bis u0 i y := by
    have hnot : I.erase i ∉ fam := by
      intro hin
      have := hImin _ hin
      rw [Finset.card_erase_of_mem hiI] at this
      have hpos : 0 < I.card := Finset.card_pos.2 ⟨i, hiI⟩
      omega
    have h2 : ¬ ∀ x ∈ affineSpan ℝ F, (∀ w ∈ I.erase i, bis u0 w x ≤ 0) →
        ∀ w ∈ Act, bis u0 w x ≤ 0 := fun hall =>
      hnot (Finset.mem_filter.2 ⟨Finset.mem_powerset.2
        ((Finset.erase_subset _ _).trans hIsub), hall⟩)
    push_neg at h2
    obtain ⟨y, hyA, hyI, w, hwAct, hwy⟩ := h2
    refine ⟨y, hyA, hyI, ?_⟩
    by_contra hneg
    have := hIprop y hyA (fun j hj => by
      by_cases hji : j = i
      · rw [hji]; exact not_lt.1 hneg
      · exact hyI j (Finset.mem_erase.2 ⟨hji, hj⟩)) w hwAct
    linarith
  -- a point of the hyperplane of `i` where the other constraints of the family are strict
  have hb0 : bis u0 i x0 < 0 := hx0s i hiWn
  set lam := -bis u0 i x0 / (bis u0 i y - bis u0 i x0) with hlam
  have hden : 0 < bis u0 i y - bis u0 i x0 := by linarith
  have hlam0 : 0 < lam := div_pos (by linarith) hden
  set z := x0 + lam • (y - x0) with hz
  have hzA : z ∈ affineSpan ℝ F := line_mem_affineSpan (hFA hx0) hyA lam
  have hzi : bis u0 i z = 0 := by
    rw [hz, bis_line, hlam]
    field_simp
    ring
  have hzj : ∀ j ∈ I.erase i, bis u0 j z < 0 := by
    intro j hj
    have hjI := (Finset.mem_erase.1 hj).2
    have h1 : bis u0 j x0 < 0 :=
      hx0s j (Finset.mem_filter.1 (hIsub hjI)).1
    have h2 := hyI j hj
    have hlam1 : lam < 1 := by
      rw [hlam, div_lt_one hden]; linarith
    rw [hz, bis_line]
    nlinarith
  -- move it near the exit point
  set O' : Set Space := O ∩ ⋂ j ∈ I.erase i, {x | bis u0 j x < 0} with hO'
  have hO'open : IsOpen O' :=
    hOopen.inter (isOpen_biInter_finset fun w _ => isOpen_lt (continuous_bis u0 w) continuous_const)
  have hpsA : ps ∈ affineSpan ℝ F := hFA hpt
  have hact_line : ∀ w ∈ Act, ∀ e : ℝ, bis u0 w (ps + e • (z - ps)) = e * bis u0 w z := by
    intro w hw e
    rw [bis_line, (Finset.mem_filter.1 hw).2]; ring
  obtain ⟨c, hcA, hci, hcO'⟩ : ∃ c ∈ affineSpan ℝ F, bis u0 i c = 0 ∧ c ∈ O' := by
    have hcont : Continuous fun e : ℝ => ps + e • (z - ps) := by fun_prop
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hOopen.preimage hcont) 0
      (by simpa using hpsO)
    have he : ε / 2 ∈ ball (0 : ℝ) ε := by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith
    refine ⟨ps + (ε / 2) • (z - ps), line_mem_affineSpan hpsA hzA _, ?_, hball he, ?_⟩
    · rw [hact_line i hiAct, hzi, mul_zero]
    · simp only [mem_iInter]
      intro j hj
      show bis u0 j _ < 0
      rw [hact_line j (hIsub (Finset.mem_erase.1 hj).2)]
      exact mul_neg_of_pos_of_neg (by positivity) (hzj j hj)
  obtain ⟨r, hr, hrball⟩ := Metric.isOpen_iff.1 hO'open c hcO'
  have hsub' := hsub
  have hG : ∀ x ∈ affineSpan ℝ F, bis u0 i x = 0 → x ∈ ball c r →
      x ∈ voronoiList V (u0 :: tl ++ [i]) := by
    intro x hxA hxi hxr
    rw [mem_voronoiList_append hsub hiV]
    refine ⟨?_, hxi⟩
    have hxO' := hrball hxr
    refine hcharO x hxA hxO'.1 (hIprop x hxA fun j hj => ?_)
    by_cases hji : j = i
    · rw [hji, hxi]
    · have := hxO'.2
      simp only [mem_iInter] at this
      exact (this j (Finset.mem_erase.2 ⟨hji, hj⟩)).le
  have hcG : c ∈ voronoiList V (u0 :: tl ++ [i]) := hG c hcA hci (mem_ball_self hr)
  have hpsG : ps ∈ voronoiList V (u0 :: tl ++ [i]) :=
    (mem_voronoiList_append hsub hiV ps).2 ⟨hpt, hips⟩
  refine ⟨i, hiV, ⟨c, hcG⟩, ?_, ps, hpsG, hseg⟩
  -- the dimension
  set G := voronoiList V (u0 :: tl ++ [i]) with hGdef
  have hGF : G ⊆ F := fun x hx => ((mem_voronoiList_append hsub hiV x).1 hx).1
  have hGi : ∀ x ∈ G, bis u0 i x = 0 := fun x hx => ((mem_voronoiList_append hsub hiV x).1 hx).2
  set D := vectorSpan ℝ F with hD
  set φ : D →ₗ[ℝ] ℝ := (innerₛₗ ℝ (i - u0)).comp D.subtype with hφ
  have hφapp : ∀ d : D, φ d = inner ℝ (i - u0) (d : Space) := fun d => rfl
  have hdiff : ∀ a b : Space, bis u0 i a - bis u0 i b = 2 * inner ℝ (i - u0) (a - b) := by
    intro a b
    simp only [bis, inner_sub_right]; ring
  have hsurj : Function.Surjective φ := by
    set d0 : D := ⟨x0 - ps, vsub_mem_vectorSpan ℝ hx0 hpt⟩ with hd0
    have hne : φ d0 ≠ 0 := by
      rw [hφapp]
      have := hdiff x0 ps
      rw [hips] at this
      show inner ℝ (i - u0) (x0 - ps) ≠ 0
      intro h0
      rw [h0] at this
      linarith
    intro r'
    exact ⟨(r' / φ d0) • d0, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne]⟩
  have hker : Module.finrank ℝ (LinearMap.ker φ) + 1 = Module.finrank ℝ D := by
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self] at h1
    omega
  have hspan : vectorSpan ℝ G = (LinearMap.ker φ).map D.subtype := by
    apply le_antisymm
    · rw [vectorSpan_def]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨a, ha, b, hb, rfl⟩
      refine ⟨⟨a - b, vsub_mem_vectorSpan ℝ (hGF ha) (hGF hb)⟩, ?_, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, hφapp]
      have := hdiff a b
      rw [hGi a ha, hGi b hb] at this
      show inner ℝ (i - u0) (a - b) = 0
      linarith
    · rintro _ ⟨d, hdk, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, hφapp] at hdk
      show (d : Space) ∈ vectorSpan ℝ G
      by_cases hd0 : (d : Space) = 0
      · rw [hd0]; exact Submodule.zero_mem _
      · have hn : 0 < ‖(d : Space)‖ := norm_pos_iff.2 hd0
        set δ := r / (2 * ‖(d : Space)‖) with hδ
        have hδ0 : 0 < δ := by positivity
        have hmemA : c + δ • (d : Space) ∈ affineSpan ℝ F := by
          have hdir : δ • (d : Space) ∈ (affineSpan ℝ F).direction := by
            rw [direction_affineSpan]; exact Submodule.smul_mem _ _ d.2
          have := AffineSubspace.vadd_mem_of_mem_direction hdir hcA
          rwa [vadd_eq_add, add_comm] at this
        have hin : c + δ • (d : Space) ∈ G := by
          refine hG _ hmemA ?_ ?_
          · rw [bis_add, hci, inner_smul_right, hdk]; ring
          · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
              abs_of_pos hδ0, hδ]
            field_simp
            linarith
        have h1 : (c + δ • (d : Space)) - c ∈ vectorSpan ℝ G := vsub_mem_vectorSpan ℝ hin hcG
        rw [add_sub_cancel_left] at h1
        exact (Submodule.smul_mem_iff _ hδ0.ne').1 h1
  rw [hspan, ← hker]
  congr 1
  exact (LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective D.subtype D.injective_subtype (LinearMap.ker φ))).symm

end Kepler.Sample
