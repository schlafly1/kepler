/-
The first half of the main statement, stage 14: the Rogers simplices of the rearrangements of a
list with a small circumradius (`packing/WQPRRDY.hl`, `packing/KSOQKWL.hl`).

A rearrangement `left_action_list p ul` of a list is here a list `vl` with `vl.Perm ul`.

* `exit_face`: a point of the convex hull of a finite set is on a segment from a given point of
  the hull to a point of a facet;
* `WQPRRDY`: the convex hull of a list of `barV V k` with `hl ul < √2` is the union of the
  Rogers simplices of its rearrangements;
* `rogers_inj`: two lists of `barV V k` with circumradii less than `√2` and the same Rogers
  simplex are equal;
* `KSOQKWL`: a rearrangement with the same Rogers simplex is the list itself.
The proofs are not Flyspeck's.
-/
import KeplerSample.Yifvqdv

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

/-! ### Leaving a simplex -/

theorem exit_face (s : Finset Space) {c x : Space} (hc : c ∈ convexHull ℝ (s : Set Space))
    (hx : x ∈ convexHull ℝ (s : Set Space)) :
    ∃ u ∈ s, x ∈ convexHull ℝ (insert c ((s : Set Space) \ {u})) := by
  classical
  rw [Finset.mem_convexHull'] at hc hx
  obtain ⟨γ, hγ0, hγ1, hγc⟩ := hc
  obtain ⟨l, hl0, hl1, hlx⟩ := hx
  obtain ⟨i0, hi0, hpos0⟩ : ∃ i ∈ s, 0 < γ i := by
    by_contra h
    push Not at h
    have : ∑ y ∈ s, γ y ≤ 0 := Finset.sum_nonpos h
    linarith
  obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image (s.filter fun i => 0 < γ i)
    (fun i => l i / γ i) ⟨i0, Finset.mem_filter.2 ⟨hi0, hpos0⟩⟩
  obtain ⟨hus, hγu⟩ := Finset.mem_filter.1 hu
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = l u / γ u := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := by rw [hθ]; exact div_nonneg (hl0 u hus) hγu.le
  obtain ⟨μ, hμ⟩ : ∃ μ : Space → ℝ, ∀ i, μ i = l i - θ * γ i := ⟨_, fun _ => rfl⟩
  have hμ0 : ∀ i ∈ s, 0 ≤ μ i := by
    intro i hi
    rw [hμ]
    rcases (hγ0 i hi).eq_or_lt with h | h
    · rw [← h, mul_zero, sub_zero]; exact hl0 i hi
    · have h1 := hmin i (Finset.mem_filter.2 ⟨hi, h⟩)
      rw [← hθ] at h1
      have := (le_div_iff₀ h).1 h1
      linarith
  have hμu : μ u = 0 := by rw [hμ, hθ, div_mul_cancel₀ _ hγu.ne', sub_self]
  have hsum : ∑ i ∈ s, μ i = 1 - θ := by
    simp only [hμ, Finset.sum_sub_distrib, ← Finset.mul_sum, hl1, hγ1, mul_one]
  have hvec : ∑ i ∈ s, μ i • i = x - θ • c := by
    calc ∑ i ∈ s, μ i • i = ∑ i ∈ s, (l i • i - θ • (γ i • i)) :=
          Finset.sum_congr rfl (fun i _ => by rw [hμ, sub_smul, mul_smul])
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hlx, hγc]
  have hθ1 : 0 ≤ 1 - θ := by rw [← hsum]; exact Finset.sum_nonneg hμ0
  refine ⟨u, hus, ?_⟩
  have hcT : c ∈ convexHull ℝ (insert c ((s : Set Space) \ {u})) :=
    subset_convexHull ℝ _ (mem_insert _ _)
  rcases hθ1.eq_or_lt with h1 | h1
  · have hz : ∀ i ∈ s, μ i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hμ0).1 (by rw [hsum, ← h1])
    have h0 : ∑ i ∈ s, μ i • i = 0 := Finset.sum_eq_zero fun i hi => by rw [hz i hi, zero_smul]
    rw [h0] at hvec
    have hθe : θ = 1 := by linarith
    rw [hθe, one_smul] at hvec
    rw [sub_eq_zero.1 hvec.symm]
    exact hcT
  · have hne : (1 : ℝ) - θ ≠ 0 := h1.ne'
    have hy : ∑ i ∈ s.erase u, (μ i / (1 - θ)) • i ∈ convexHull ℝ ((s : Set Space) \ {u}) := by
      refine (convex_convexHull ℝ _).sum_mem
        (fun i hi => div_nonneg (hμ0 i (Finset.mem_of_mem_erase hi)) h1.le) ?_
        (fun i hi => subset_convexHull ℝ _
          ⟨Finset.mem_coe.2 (Finset.mem_of_mem_erase hi), Finset.ne_of_mem_erase hi⟩)
      rw [← Finset.sum_div, Finset.sum_erase _ hμu, hsum, div_self hne]
    have hxe : x = θ • c + (1 - θ) • ∑ i ∈ s.erase u, (μ i / (1 - θ)) • i := by
      rw [Finset.smul_sum]
      have h3 : ∑ i ∈ s.erase u, (1 - θ) • (μ i / (1 - θ)) • i = ∑ i ∈ s.erase u, μ i • i :=
        Finset.sum_congr rfl fun i _ => by
          rw [smul_smul]
          congr 1
          field_simp
      rw [h3, Finset.sum_erase _ (by rw [hμu, zero_smul]), hvec]
      abel
    rw [hxe]
    exact (convex_convexHull ℝ _) hcT (convexHull_mono (subset_insert _ _) hy) hθ0 h1.le
      (by ring)

/-! ### The circumcenters of the initial parts -/

theorem omega_cc {V : Set Space} (hP : Packing V) {k : ℕ} {l : List Space} (hb : BarV V k l)
    (hh : hl l < √2) {m : ℕ} (hm : m ≤ k) :
    ∃ c R, IsCC {v | v ∈ l.take (m + 1)} c R ∧ 0 ≤ R ∧ R ^ 2 < 2 ∧ omegaListN V l m = c ∧
      c ∈ voronoiList V (l.take (m + 1)) := by
  obtain ⟨c, R, hc⟩ := isCC_take hb hm
  obtain ⟨h0, h2⟩ := small hb hh hm hc
  have hne : l.take (m + 1) ≠ [] := by
    intro h
    have := take_length hb hm
    rw [h] at this
    simp at this
  exact ⟨c, R, hc, h0, h2, omegaListN_eq hP hb hh m hm c R hc,
    (voronoi_span hP hne (fun v hv => hb.subset (List.mem_of_mem_take hv)) hc h0 h2).1⟩

/-! ### The union of the Rogers simplices -/

theorem rogers_cover {V : Set Space} (hP : Packing V) :
    ∀ (k : ℕ) (ul : List Space), BarV V k ul → hl ul < √2 →
      ∀ x ∈ convexHull ℝ {v | v ∈ ul}, ∃ vl : List Space, vl.Perm ul ∧ x ∈ rogers V vl := by
  classical
  intro k
  induction k with
  | zero =>
    intro ul hb hh x hx
    obtain ⟨u0, rfl⟩ : ∃ u0, ul = [u0] := List.length_eq_one_iff.1 hb.1
    refine ⟨[u0], List.Perm.refl _, ?_⟩
    have e : {v : Space | v ∈ [u0]} = {u0} := by ext v; simp
    rw [e, convexHull_singleton] at hx
    rw [mem_singleton_iff.1 hx]
    exact head_mem_rogers V (by simp)
  | succ k ih =>
    intro ul hb hh x hx
    obtain ⟨c, R, hc, h0, h2⟩ := hb.isCC hh
    have hcm : c ∈ convexHull ℝ {v | v ∈ ul} :=
      isCC_mem_convexHull hP hb.subset (List.finite_toSet ul) hc h2
    have ecoe : (↑ul.toFinset : Set Space) = {v | v ∈ ul} := List.coe_toFinset ul
    rw [← ecoe] at hcm hx
    obtain ⟨u, hu, hxu⟩ := exit_face ul.toFinset hcm hx
    rw [List.mem_toFinset] at hu
    have hnd := hb.nodup hP hh
    have hwlen : (ul.erase u).length = k + 1 := by
      have := List.length_erase_of_mem hu
      rw [hb.1] at this
      omega
    obtain ⟨hbw, hhw⟩ := barV_of_sub hP hb hh hwlen (fun v hv => List.mem_of_mem_erase hv)
      (hnd.erase u)
    have eset : (↑ul.toFinset : Set Space) \ {u} = {v | v ∈ ul.erase u} := by
      ext v
      constructor
      · rintro ⟨hv, hvu⟩
        exact hnd.mem_erase_iff.2 ⟨hvu, List.mem_toFinset.1 (Finset.mem_coe.1 hv)⟩
      · intro hv
        obtain ⟨hvu, hvl⟩ := hnd.mem_erase_iff.1 hv
        exact ⟨Finset.mem_coe.2 (List.mem_toFinset.2 hvl), hvu⟩
    obtain ⟨w0, hw0⟩ := List.exists_mem_of_ne_nil _ hbw.ne_nil
    rw [eset, convexHull_insert ⟨w0, hw0⟩, mem_convexJoin] at hxu
    obtain ⟨c', hc', y, hy, hseg⟩ := hxu
    rw [mem_singleton_iff.1 hc'] at hseg
    obtain ⟨vl', hperm', hyr⟩ := ih (ul.erase u) hbw hhw y hy
    have hpv : (vl' ++ [u]).Perm ul :=
      ((List.perm_append_singleton u vl').trans (hperm'.cons u)).trans
        (List.perm_cons_erase hu).symm
    refine ⟨vl' ++ [u], hpv, ?_⟩
    obtain ⟨hbv, hhv, -⟩ := YIFVQDV hP hb hh hpv
    have hhv' : hl (vl' ++ [u]) < √2 := by rw [hhv]; exact hh
    obtain ⟨hbv', hhv'eq, -⟩ := YIFVQDV hP hbw hhw hperm'
    have hhv'' : hl vl' < √2 := by rw [hhv'eq]; exact hhw
    have hlow : ∀ j, j ≤ k → omegaListN V (vl' ++ [u]) j = omegaListN V vl' j := by
      intro j hj
      obtain ⟨cj, Rj, hcj, -, -, ej, -⟩ := omega_cc hP hbv' hhv'' hj
      have ht : (vl' ++ [u]).take (j + 1) = vl'.take (j + 1) :=
        List.take_append_of_le_length (by rw [hbv'.1]; omega)
      have := omegaListN_eq hP hbv hhv' j (by omega) cj Rj (by rw [ht]; exact hcj)
      rw [this, ej]
    have hsetv : {v : Space | v ∈ vl' ++ [u]} = {v | v ∈ ul} := by
      ext v; exact hpv.mem_iff
    have htop : omegaListN V (vl' ++ [u]) (k + 1) = c :=
      omegaListN_eq hP hbv hhv' (k + 1) le_rfl c R (by rw [take_full hbv, hsetv]; exact hc)
    have hcr : c ∈ rogers V (vl' ++ [u]) :=
      subset_convexHull ℝ _ ⟨k + 1, by show k + 1 < (vl' ++ [u]).length; rw [hbv.1]; omega,
        htop⟩
    have hyr' : y ∈ rogers V (vl' ++ [u]) := by
      unfold rogers at hyr ⊢
      refine convexHull_min ?_ (convex_convexHull ℝ _) hyr
      rintro _ ⟨j, hj, rfl⟩
      have hj' : j < vl'.length := hj
      rw [hbv'.1] at hj'
      exact subset_convexHull ℝ _
        ⟨j, by show j < (vl' ++ [u]).length; rw [hbv.1]; omega, hlow j (by omega)⟩
    exact (convex_convexHull ℝ _).segment_subset hcr hyr' hseg

/-- Lemma [WQPRRDY]. -/
theorem WQPRRDY {V : Set Space} (hP : Packing V) {k : ℕ} {ul : List Space} (hb : BarV V k ul)
    (hh : hl ul < √2) :
    convexHull ℝ {v | v ∈ ul} = ⋃ vl ∈ {vl : List Space | vl.Perm ul}, rogers V vl := by
  ext x
  simp only [mem_iUnion, mem_setOf_eq, exists_prop]
  constructor
  · exact rogers_cover hP k ul hb hh x
  · rintro ⟨vl, hp, hx⟩
    obtain ⟨hbv, hhv, -⟩ := YIFVQDV hP hb hh hp
    have hset : {v : Space | v ∈ vl} = {v | v ∈ ul} := by ext v; exact hp.mem_iff
    rw [← hset]
    unfold rogers at hx
    refine convexHull_min ?_ (convex_convexHull ℝ _) hx
    rintro _ ⟨j, hj, rfl⟩
    have hj' : j < vl.length := hj
    rw [hbv.1] at hj'
    exact convexHull_mono (fun v hv => List.mem_of_mem_take hv)
      (omegaListN_mem_convexHull hP hbv (by rw [hhv]; exact hh) (j := j) (by omega)).1

/-! ### The list of a Rogers simplex -/

theorem convex_bis_le (u w : Space) : Convex ℝ {x | bis u w x ≤ 0} := by
  intro a ha b hb α β hα hβ hαβ
  have hα' : α = 1 - β := by linarith
  have e : α • a + β • b = a + β • (b - a) := by
    rw [hα', sub_smul, one_smul, smul_sub]; abel
  rw [mem_setOf_eq] at ha hb ⊢
  rw [e, bis_line]
  nlinarith [mul_nonneg hβ (neg_nonneg.2 hb), mul_nonneg hα (neg_nonneg.2 ha)]

theorem convex_bis_lt (u w : Space) : Convex ℝ {x | bis u w x < 0} := by
  intro a ha b hb α β hα hβ hαβ
  have hα' : α = 1 - β := by linarith
  have e : α • a + β • b = a + β • (b - a) := by
    rw [hα', sub_smul, one_smul, smul_sub]; abel
  rw [mem_setOf_eq] at ha hb ⊢
  rw [e, bis_line]
  rcases hα.eq_or_lt with h | h
  · have hβ1 : β = 1 := by linarith
    rw [hβ1]; linarith
  · nlinarith [mul_nonneg hβ (neg_nonneg.2 hb.le), mul_pos h (neg_pos.2 ha)]

/-- A point of a convex hull where an affine function, negative on a part of the points and
at most `0` on the others, vanishes, is in the convex hull of the others. -/
theorem face_of_bis {A B : Set Space} {u w x : Space} (hA : ∀ a ∈ A, bis u w a < 0)
    (hB : ∀ b ∈ B, bis u w b ≤ 0) (hBne : B.Nonempty) (hx : x ∈ convexHull ℝ (A ∪ B))
    (h0 : bis u w x = 0) : x ∈ convexHull ℝ B := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · rwa [empty_union] at hx
  rw [convexHull_union hAne hBne, mem_convexJoin] at hx
  obtain ⟨a, ha, b, hb, hseg⟩ := hx
  have ga : bis u w a < 0 := convexHull_min (s := A) (t := {x | bis u w x < 0}) hA (convex_bis_lt u w) ha
  have gb : bis u w b ≤ 0 := convexHull_min (s := B) (t := {x | bis u w x ≤ 0}) hB (convex_bis_le u w) hb
  rw [segment_eq_image'] at hseg
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hseg
  have h0' : bis u w (a + t • (b - a)) = 0 := h0
  rw [bis_line] at h0'
  have ht : t = 1 := by
    by_contra hne
    have h1 : 0 < 1 - t := by
      rcases ht1.eq_or_lt with h | h
      · exact absurd h hne
      · linarith
    nlinarith [mul_pos h1 (neg_pos.2 ga), mul_nonneg ht0 (neg_nonneg.2 gb)]
  rw [ht]
  show a + (1 : ℝ) • (b - a) ∈ _
  rw [one_smul, show a + (b - a) = b by abel]
  exact hb

theorem headI_mem_take {l : List Space} (h : l ≠ []) (m : ℕ) : l.headI ∈ l.take (m + 1) := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => simp

set_option maxHeartbeats 1000000 in
theorem rogers_take_eq {V : Set Space} (hP : Packing V) {k : ℕ} {ul vl : List Space}
    (hb : BarV V k ul) (hh : hl ul < √2) (hb' : BarV V k vl) (hh' : hl vl < √2)
    (hr : rogers V ul = rogers V vl) : ∀ i, i ≤ k → ul.take (i + 1) = vl.take (i + 1) := by
  have hndu := hb.nodup hP hh
  have hndv := hb'.nodup hP hh'
  intro i
  induction i with
  | zero =>
    intro _
    obtain ⟨a, tu, rfl⟩ := List.exists_cons_of_ne_nil hb.ne_nil
    obtain ⟨b, tv, rfl⟩ := List.exists_cons_of_ne_nil hb'.ne_nil
    have h1 : b ∈ rogers V (a :: tu) := by rw [hr]; exact head_mem_rogers V (by simp)
    have h2 : rogers V (a :: tu) ⊆ voronoiClosed V a := by
      refine convexHull_min ?_ (convex_voronoiClosed V _)
      rintro _ ⟨j, hj, rfl⟩
      have hj' : j < (a :: tu).length := hj
      rw [hb.1] at hj'
      obtain ⟨c, R, -, -, -, e, hv⟩ := omega_cc hP hb hh (m := j) (by omega)
      rw [e]
      intro w hw
      exact mem_voronoiList'.1 hv a (by simp) w hw
    have h3 := h2 h1 b (hb'.subset (by simp))
    rw [dist_self] at h3
    have hab : b = a := dist_le_zero.1 h3
    rw [hab]
    simp
  | succ i ih =>
    intro hi
    have hpre := ih (by omega)
    have hiu : i + 1 < ul.length := by rw [hb.1]; omega
    have hiv : i + 1 < vl.length := by rw [hb'.1]; omega
    obtain ⟨U, tU⟩ : ∃ U, ul.take (i + 1 + 1) = ul.take (i + 1) ++ [U] :=
      ⟨_, List.take_succ_eq_append_getElem hiu⟩
    obtain ⟨W, tV⟩ : ∃ W, vl.take (i + 1 + 1) = vl.take (i + 1) ++ [W] :=
      ⟨_, List.take_succ_eq_append_getElem hiv⟩
    rw [tU, tV, hpre]
    suffices h : U = W by rw [h]
    have hWnot : W ∉ ul.take (i + 1) := by
      rw [hpre]
      intro hmem
      have hn : (vl.take (i + 1 + 1)).Nodup := hndv.sublist (List.take_sublist _ _)
      rw [tV] at hn
      exact List.disjoint_of_nodup_append hn hmem (List.mem_singleton_self W)
    have hUnot : U ∉ ul.take (i + 1) := by
      intro hmem
      have hn : (ul.take (i + 1 + 1)).Nodup := hndu.sublist (List.take_sublist _ _)
      rw [tU] at hn
      exact List.disjoint_of_nodup_append hn hmem (List.mem_singleton_self U)
    have hWV : W ∈ V := hb'.subset (List.mem_of_mem_take (by rw [tV]; simp : W ∈ vl.take (i + 1 + 1)))
    have hUV : U ∈ V := hb.subset (List.mem_of_mem_take (by rw [tU]; simp : U ∈ ul.take (i + 1 + 1)))
    have hu0 : ∀ m, ul.headI ∈ ul.take (m + 1) := headI_mem_take hb.ne_nil
    obtain ⟨c', R', hc', h0', h2', ex, -⟩ := omega_cc hP hb' hh' (m := i + 1) hi
    have hxr : c' ∈ rogers V ul := by
      rw [hr, ← ex]
      exact subset_convexHull ℝ _ ⟨i + 1, hiv, rfl⟩
    have hu0v : ul.headI ∈ vl.take (i + 1 + 1) := by
      rw [tV, ← hpre]
      exact List.mem_append_left _ (hu0 i)
    have hWv : W ∈ vl.take (i + 1 + 1) := by rw [tV]; simp
    have g0 : bis ul.headI W c' = 0 :=
      (bis_eq_zero_iff _ _ _).2 (by rw [hc'.2 _ hu0v, hc'.2 _ hWv])
    have hAB : omegaListN V ul '' {j | j < ul.length} =
        omegaListN V ul '' {m | m ≤ i} ∪ omegaListN V ul '' {m | i < m ∧ m ≤ k} := by
      rw [← image_union]
      congr 1
      ext m
      simp only [mem_setOf_eq, mem_union, hb.1]
      omega
    unfold rogers at hxr
    rw [hAB] at hxr
    have hxB := face_of_bis (A := omegaListN V ul '' {m | m ≤ i})
      (B := omegaListN V ul '' {m | i < m ∧ m ≤ k}) (u := ul.headI) (w := W) (by
        rintro _ ⟨m, hm, rfl⟩
        have hm' : m ≤ i := hm
        obtain ⟨cm, Rm, hcm, hm0, hm2, em, hvm⟩ := omega_cc hP hb hh (m := m) (by omega)
        rw [em]
        have hnot : W ∉ {v | v ∈ ul.take (m + 1)} := fun h => hWnot (take_subset_take hm' h)
        have hfar := far_of_not_mem hP (S := {v | v ∈ ul.take (m + 1)})
          (fun v hv => hb.subset (List.mem_of_mem_take hv)) (take_finite m) hcm hm2 hWV hnot
        rw [bis_eq, hcm.2 _ (hu0 m), dist_comm cm W]
        linarith) (by
        rintro _ ⟨m, hm, rfl⟩
        obtain ⟨cm, Rm, hcm, hm0, hm2, em, hvm⟩ := omega_cc hP hb hh (m := m) hm.2
        rw [em]
        exact (bis_le_iff _ _ _).2 (mem_voronoiList'.1 hvm _ (hu0 m) W hWV))
      ⟨_, ⟨i + 1, ⟨by omega, hi⟩, rfl⟩⟩ hxr g0
    have gU : bis ul.headI U c' = 0 := by
      refine bis_affineSpan (s := omegaListN V ul '' {m | i < m ∧ m ≤ k}) ?_
        (convexHull_subset_affineSpan _ hxB)
      rintro _ ⟨m, hm, rfl⟩
      obtain ⟨cm, Rm, hcm, hm0, hm2, em, hvm⟩ := omega_cc hP hb hh (m := m) hm.2
      rw [em]
      have hUm : U ∈ ul.take (m + 1) :=
        take_subset_take (i := i + 1) (j := m) hm.1 (by
          show U ∈ ul.take (i + 1 + 1)
          rw [tU]; simp)
      exact (bis_eq_zero_iff _ _ _).2 (by rw [hcm.2 _ (hu0 m), hcm.2 _ hUm])
    have hdU : dist c' U = R' := by
      rw [← (bis_eq_zero_iff _ _ _).1 gU, hc'.2 _ hu0v]
    have hUmem : U ∈ vl.take (i + 1 + 1) := by
      by_contra hnot
      have hfar := far_of_not_mem hP (S := {v | v ∈ vl.take (i + 1 + 1)})
        (fun v hv => hb'.subset (List.mem_of_mem_take hv)) (take_finite (i + 1)) hc' h2' hUV hnot
      rw [dist_comm, hdU] at hfar
      linarith
    rw [tV] at hUmem
    rcases List.mem_append.1 hUmem with h | h
    · exact absurd (by rw [hpre]; exact h) hUnot
    · exact List.mem_singleton.1 h

/-- Two lists with circumradii less than `√2` and the same Rogers simplex are equal. -/
theorem rogers_inj {V : Set Space} (hP : Packing V) {k : ℕ} {ul vl : List Space}
    (hb : BarV V k ul) (hh : hl ul < √2) (hb' : BarV V k vl) (hh' : hl vl < √2)
    (hr : rogers V ul = rogers V vl) : ul = vl := by
  have := rogers_take_eq hP hb hh hb' hh' hr k le_rfl
  rwa [take_full hb, take_full hb'] at this

/-- Lemma [KSOQKWL]. -/
theorem KSOQKWL {V : Set Space} (hP : Packing V) {k : ℕ} {ul vl : List Space}
    (hb : BarV V k ul) (hh : hl ul < √2) (hp : vl.Perm ul)
    (hr : rogers V ul = rogers V vl) : vl = ul := by
  obtain ⟨hb', hhv, -⟩ := YIFVQDV hP hb hh hp
  exact (rogers_inj hP hb hh hb' (by rw [hhv]; exact hh) hr).symm

end Kepler.Sample
