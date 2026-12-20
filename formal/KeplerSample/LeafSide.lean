/-
The first half of the main statement, stage 30: the cells on the two sides of a leaf (for
`OXLZLEZ`; Flyspeck `cc_uh`, `cc_cell`, `K4_CHI_MSB_POS`, `MXI_BETWEEN`, `CC_CELL_NOT_NULLSET`
in `packing/leaf_cell.hl`, with other proofs).

A leaf `[u, v, w]` has on each side of its plane a 3-cell or a 4-cell
`mcell k V [u, v, w, d]` of positive volume (`leaf_side`): the Voronoi cell of the list
`[u, v, w]` is a segment across the plane of the leaf through the circumcenter, and the
point where it ends on the given side belongs to a fourth point `d` (`exists_facet`).
-/
import KeplerSample.EdgeWedge

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

local macro "tr" : tactic =>
  `(tactic| (simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, PiLp.neg_apply, smul_eq_mul]; ring))

/-- A set that is a wedge near the middle of the axis has positive volume. -/
theorem localWedge_not_null {X : Set Space} {u v A B : Space} (h : LocalWedge X u v A B) :
    ¬ NullSet X := by
  obtain ⟨hD, ε, hε, heq⟩ := h
  obtain ⟨y, hyd⟩ : ∃ y, y = (A - u) + (B - u) := ⟨_, rfl⟩
  have hy : y ∈ wedgeO (v - u) (A - u) (B - u) := by
    have e1 : triple (v - u) (A - u) y = triple (v - u) (A - u) (B - u) := by rw [hyd]; tr
    have e2 : triple (v - u) y (B - u) = triple (v - u) (A - u) (B - u) := by rw [hyd]; tr
    show 0 < triple (v - u) (A - u) (B - u) * triple (v - u) (A - u) y ∧
      0 < triple (v - u) (A - u) (B - u) * triple (v - u) y (B - u)
    rw [e1, e2]
    exact ⟨mul_self_pos.2 hD, mul_self_pos.2 hD⟩
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 (isOpen_wedgeO (v - u) (A - u) (B - u)) y hy
  have hny := norm_nonneg y
  obtain ⟨s, hsd⟩ : ∃ s, s = ε / (2 * (‖y‖ + δ + 1)) := ⟨_, rfl⟩
  have hden : 0 < 2 * (‖y‖ + δ + 1) := by linarith
  have hs : 0 < s := by rw [hsd]; exact div_pos hε hden
  have hs1 : s * (2 * (‖y‖ + δ + 1)) = ε := by rw [hsd]; field_simp
  have hball : ball (u + (1 / 2 : ℝ) • (v - u) + s • y) (s * δ) ⊆ X := by
    intro x hx
    obtain ⟨y', hxe, hd⟩ := dir_of_ball hs hx
    have hy'U := hsub (mem_ball.2 hd)
    have hn' : ‖y'‖ ≤ ‖y‖ + δ := by
      have := norm_sub_norm_le y' y
      rw [dist_eq_norm] at hd
      linarith
    have hsy : s * ‖y'‖ < ε := by
      have h1 : s * ‖y'‖ ≤ s * (‖y‖ + δ) := mul_le_mul_of_nonneg_left hn' hs.le
      have h3 : 0 < s * (‖y‖ + δ + 2) := mul_pos hs (by linarith)
      nlinarith
    rw [hxe]
    exact (local_mem_iff hD heq hs hsy).2 (wedgeO_subset_wedgeC hy'U)
  intro hnull
  exact (measure_ball_pos volume _ (mul_pos hs hδ)).ne' (measure_mono_null hball hnull)

/-- The cross product of two sides of a triangle is orthogonal to the triangle. -/
theorem cross_mem_orth (u v w : Space) :
    cross (v - u) (w - u) ∈ (vectorSpan ℝ ({u, v, w} : Set Space))ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro x hx
  rw [vectorSpan_def] at hx
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    simp only [mem_insert_iff, mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      (simp only [vsub_eq_sub]; tr)
  | zero => exact inner_zero_left _
  | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul a x _ hx => rw [real_inner_smul_left, hx, mul_zero]

/-- Three different points on a sphere are not on a line. -/
theorem cross_ne_zero_of_cc {u v w c : Space} {R : ℝ} (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w)
    (h1 : dist c u = R) (h2 : dist c v = R) (h3 : dist c w = R) :
    cross (v - u) (w - u) ≠ 0 := by
  intro h0
  obtain ⟨e, he⟩ : ∃ e, e = v - u := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = w - u := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = c - u := ⟨_, rfl⟩
  rw [← he, ← hk] at h0
  have hL : inner ℝ e e * inner ℝ k k = inner ℝ e k ^ 2 := by
    by_contra h
    exact cross_ne_zero_of h h0
  have hee : 0 < inner ℝ e e := by
    rw [real_inner_self_eq_norm_sq]
    have : e ≠ 0 := by rw [he]; exact sub_ne_zero.2 huv.symm
    positivity
  have q1 : 2 * inner ℝ a e = inner ℝ e e := by
    have : ‖a - e‖ ^ 2 = ‖a‖ ^ 2 := by
      have x1 : a - e = c - v := by rw [ha, he]; abel
      rw [x1, ha, ← dist_eq_norm, ← dist_eq_norm, h1, h2]
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq e] at this
    linarith
  have q2 : 2 * inner ℝ a k = inner ℝ k k := by
    have : ‖a - k‖ ^ 2 = ‖a‖ ^ 2 := by
      have x1 : a - k = c - w := by rw [ha, hk]; abel
      rw [x1, ha, ← dist_eq_norm, ← dist_eq_norm, h1, h3]
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq k] at this
    linarith
  have hz : inner ℝ (inner ℝ e e • k - inner ℝ e k • e) (inner ℝ e e • k - inner ℝ e k • e) =
      0 := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm e k]
    linear_combination (inner ℝ e e) * hL
  have hv : inner ℝ e e • k = inner ℝ e k • e := sub_eq_zero.1 (inner_self_eq_zero.1 hz)
  have r1 : inner ℝ e e * inner ℝ a k = inner ℝ e k * inner ℝ a e := by
    have := congrArg (fun x => inner ℝ a x) hv
    simpa only [real_inner_smul_right] using this
  have r2 : inner ℝ k k = inner ℝ e k :=
    mul_left_cancel₀ hee.ne'
      (by linear_combination 2 * r1 - inner ℝ e e * q2 + inner ℝ e k * q1)
  have r3 : inner ℝ (k - e) (k - e) = inner ℝ e e - inner ℝ k k := by
    simp only [inner_sub_left, inner_sub_right, real_inner_comm e k]
    linarith
  have r4 : inner ℝ k k * (inner ℝ e e - inner ℝ k k) = 0 := by
    rw [← r2] at hL; nlinarith
  have r5 : inner ℝ (k - e) (k - e) = 0 := by
    rcases mul_eq_zero.1 r4 with h | h
    · exfalso
      have : k = 0 := inner_self_eq_zero.1 h
      rw [hk] at this
      exact huw (sub_eq_zero.1 this).symm
    · rw [r3]; exact h
  have : k = e := sub_eq_zero.1 (inner_self_eq_zero.1 r5)
  rw [hk, he] at this
  exact hvw (sub_left_injective this).symm

set_option maxHeartbeats 3200000 in
/-- A leaf has a cell of positive volume on each side: `σ = 1` or `σ = -1` is the side. -/
theorem leaf_side {V : Set Space} (hP : Packing V) (hS : Saturated V) {u v w : Space}
    (hleaf : Leaf V [u, v, w]) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ (k : ℕ) (d : Space), (k = 3 ∨ k = 4) ∧ BarV V 3 [u, v, w, d] ∧
      ¬ NullSet (mcell k V [u, v, w, d]) ∧ cellA V k [u, v, w, d] = w ∧
      0 < σ * triple (v - u) (w - u) (cellB V k [u, v, w, d] - u) := by
  obtain ⟨hb, hh⟩ := hleaf
  have hsubl : ∀ x ∈ [u, v, w], x ∈ V := fun x hx => hb.subset hx
  have hsub : {x | x ∈ u :: [v, w]} ⊆ V := fun x hx => hsubl x hx
  obtain ⟨c, R, hc, hR0, hR2⟩ := hb.isCC hh
  obtain ⟨hcF, hspan⟩ := voronoi_span hP (by simp) hsubl hc hR0 hR2
  have hnd := hb.nodup hP hh
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hnd
  obtain ⟨⟨huv, huw⟩, hvw⟩ := hnd
  have hset : ({x | x ∈ [u, v, w]} : Set Space) = {u, v, w} := by
    ext x
    simp only [mem_setOf_eq, List.mem_cons, List.not_mem_nil, or_false, mem_insert_iff,
      mem_singleton_iff]
  have hR : R < √2 := (Real.lt_sqrt hR0).2 hR2
  obtain ⟨N, hNd⟩ : ∃ N, N = cross (v - u) (w - u) := ⟨_, rfl⟩
  have hN0 : N ≠ 0 := by
    rw [hNd]
    exact cross_ne_zero_of_cc huv huw hvw (hc.2 u (by simp)) (hc.2 v (by simp)) (hc.2 w (by simp))
  have hNo : N ∈ (vectorSpan ℝ {x | x ∈ [u, v, w]})ᗮ := by
    rw [hset, hNd]; exact cross_mem_orth u v w
  have hNpos : 0 < ‖N‖ := norm_pos_iff.2 hN0
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨n, hnd'⟩ : ∃ n, n = σ • N := ⟨_, rfl⟩
  have hno : n ∈ (vectorSpan ℝ {x | x ∈ [u, v, w]})ᗮ := by
    rw [hnd']; exact Submodule.smul_mem _ _ hNo
  have hnn : ‖n‖ = ‖N‖ := by rw [hnd', norm_smul, Real.norm_eq_abs, hσabs, one_mul]
  have hn0 : n ≠ 0 := by
    intro h; rw [h, norm_zero] at hnn; exact hNpos.ne' hnn.symm
  have hNn : inner ℝ N n = σ * ‖N‖ ^ 2 := by
    rw [hnd', real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hNc : inner ℝ N (c - u) = 0 := by
    have h1 := hc.sub_mem (subset_affineSpan ℝ _ (show u ∈ {x | x ∈ [u, v, w]} by simp))
    have := (Submodule.mem_orthogonal _ _).1 hNo _ h1
    rw [real_inner_comm] at this
    exact this
  obtain ⟨δ, hδd⟩ : ∃ δ, δ = (√2 - R) / 2 / ‖N‖ := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδd]; exact div_pos (by linarith) hNpos
  have hδN : δ * ‖N‖ = (√2 - R) / 2 := by rw [hδd]; field_simp
  obtain ⟨F, hFd⟩ : ∃ F, F = voronoiList V (u :: [v, w]) := ⟨_, rfl⟩
  have hnear : ∀ t : ℝ, |t| = δ → c + t • n ∈ F := fun t ht => by
    rw [hFd]
    refine near_cc hP hsubl hc hR2 (Submodule.smul_mem _ _ hno) ?_
    rw [norm_smul, Real.norm_eq_abs, ht, hnn, hδN]
  have hpF : c + δ • n ∈ F := hnear δ (abs_of_pos hδ)
  have hqF : c + (-δ) • n ∈ F := hnear (-δ) (by rw [abs_neg, abs_of_pos hδ])
  have hnonF : (voronoiList V [u, v, w]).Nonempty := ⟨c, hcF⟩
  have hfin1 : Module.finrank ℝ (vectorSpan ℝ F) = 1 := by
    have h1 := (hb.2 [u, v, w] List.prefix_rfl (by simp)).2.2
    rw [affDim_of_nonempty hnonF] at h1
    rw [hFd]
    have h2 : ((Module.finrank ℝ (vectorSpan ℝ (voronoiList V [u, v, w])) : ℕ) : ℤ) + 3 = 4 := by
      exact_mod_cast h1
    have h3 : Module.finrank ℝ (vectorSpan ℝ (voronoiList V [u, v, w])) + 3 = 4 := by
      exact_mod_cast h2
    show Module.finrank ℝ (vectorSpan ℝ (voronoiList V [u, v, w])) = 1
    omega
  rw [hFd] at hpF hqF hfin1
  obtain ⟨d, hdV, hne, hfr, p', hp'F', hseg⟩ :=
    exists_facet hP hS hsub (by rw [hfin1]) hqF hpF
  have hfr0 : Module.finrank ℝ (vectorSpan ℝ (voronoiList V [u, v, w, d])) = 0 := by
    have hfr' : Module.finrank ℝ (vectorSpan ℝ (voronoiList V [u, v, w, d])) + 1 =
        Module.finrank ℝ (vectorSpan ℝ (voronoiList V [u, v, w])) := hfr
    rw [hfin1] at hfr'
    omega
  have hsub4 : {x | x ∈ [u, v, w, d]} ⊆ V := by
    intro x hx
    have hx' : x ∈ [u, v, w, d] := hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
    rcases hx' with rfl | rfl | rfl | rfl
    · exact hsubl _ (by simp)
    · exact hsubl _ (by simp)
    · exact hsubl _ (by simp)
    · exact hdV
  have hnd4 : VoronoiNondg V [u, v, w, d] := nondg_of hsub4 hne (by rw [hfr0]; rfl)
  have hb4 : BarV V 3 [u, v, w, d] := by
    refine ⟨rfl, fun vl hvl hpos => ?_⟩
    have hle : vl.length ≤ 4 := hvl.length_le
    have he := List.prefix_iff_eq_take.1 hvl
    obtain ⟨m, hm⟩ : ∃ m, m = vl.length := ⟨_, rfl⟩
    rw [← hm] at he hle
    have h4 : m ≤ 3 ∨ m = 4 := by omega
    rcases h4 with h3 | rfl
    · refine hb.2 vl ?_ hpos
      rw [he]
      interval_cases m
      · exact ⟨[u, v, w], rfl⟩
      · exact ⟨[v, w], rfl⟩
      · exact ⟨[w], rfl⟩
      · exact ⟨[], rfl⟩
    · rw [he]
      exact hnd4
  -- the end of the segment
  obtain ⟨a, b, ha, hb0, hab, hpe⟩ := hseg
  have hbe : b • (p' - (c + (-δ) • n)) = (2 * δ) • n := by
    have ha' : a = 1 - b := by linarith
    have : b • p' = c + δ • n - a • (c + (-δ) • n) := by rw [← hpe]; abel
    rw [smul_sub, this, ha']
    module
  have hbpos : 0 < b := by
    rcases hb0.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, zero_smul] at hbe
      rcases smul_eq_zero.1 hbe.symm with h' | h'
      · linarith
      · exact hn0 h'
  have hb1 : b ≤ 1 := by linarith
  have hom3 : om3 V u v w d = p' :=
    eq_of_finrank_zero hfr0 (closestPoint_mem (isClosed_voronoiList V _) hne _).1 hp'F'
  have hom2 : om2 V u v w = c := by
    rw [← (omega_explicit3 V u v w).2]
    exact omegaListN_eq hP hb hh 2 le_rfl c R hc
  have hm3 : ∀ l : List Space, mcell 3 V l = mcell3 V l := fun l => by simp [mcell]
  have htr : ∀ x : Space, triple (v - u) (w - u) (x - u) = inner ℝ N (x - c) := fun x => by
    rw [triple_inner_left, ← hNd]
    have : x - u = (x - c) + (c - u) := by abel
    rw [this, inner_add_right, hNc, add_zero]
  by_cases h3 : hl [u, v, w, d] < √2
  · -- a 4-cell
    have hdn : 0 < inner ℝ (d - u) n := by
      have hq0 : bis u d (c + (-δ) • n) ≤ 0 :=
        ((mem_voronoiList_iff hsub _).1 hqF).2 d hdV
      have hp0 : bis u d p' = 0 := ((mem_voronoiList_append hsub hdV p').1 hp'F').2
      have hs := bis_sub u d p' (c + (-δ) • n)
      have hmul : b * inner ℝ (d - u) (p' - (c + (-δ) • n)) = 2 * δ * inner ℝ (d - u) n := by
        rw [← real_inner_smul_right, hbe, real_inner_smul_right]
      rcases (show 0 ≤ inner ℝ (d - u) n by
        have : 0 ≤ b * inner ℝ (d - u) (p' - (c + (-δ) • n)) :=
          mul_nonneg hb0 (by linarith)
        rw [hmul] at this
        have h2 : 0 < 2 * δ := by linarith
        exact nonneg_of_mul_nonneg_right this h2).lt_or_eq with h | h
      · exact h
      · exfalso
        rw [← h, mul_zero] at hmul
        have hi : inner ℝ (d - u) (p' - (c + (-δ) • n)) = 0 := by
          rcases mul_eq_zero.1 hmul with h' | h'
          · linarith
          · exact h'
        have hq1 : bis u d (c + (-δ) • n) = 0 := by linarith
        have hqF' : c + (-δ) • n ∈ voronoiList V (u :: [v, w] ++ [d]) :=
          (mem_voronoiList_append hsub hdV _).2 ⟨hqF, hq1⟩
        have heq := eq_of_finrank_zero hfr0 hp'F' hqF'
        rw [heq, sub_self, smul_zero] at hbe
        rcases smul_eq_zero.1 hbe.symm with h' | h'
        · linarith
        · exact hn0 h'
    have eA : cellA V 4 [u, v, w, d] = w := by rw [cellA, if_neg (by norm_num)]; rfl
    have eB : cellB V 4 [u, v, w, d] = d := by
      rw [cellB, if_neg (by norm_num), if_neg (by norm_num)]; rfl
    have hsgn : 0 < σ * triple (v - u) (w - u) (d - u) := by
      rw [triple_inner_left, ← hNd, ← real_inner_smul_left, ← hnd', real_inner_comm]
      exact hdn
    have hD : triple (v - u) (w - u) (d - u) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hsgn; exact lt_irrefl _ hsgn
    have hset4 : ({x | x ∈ [u, v, w, d]} : Set Space) = {u, v, w, d} := by
      ext x
      simp only [mem_setOf_eq, List.mem_cons, List.not_mem_nil, or_false, mem_insert_iff,
        mem_singleton_iff]
    refine ⟨4, d, Or.inr rfl, hb4, ?_, eA, by rw [eB]; exact hsgn⟩
    rw [mcell_ge_four le_rfl V _]
    unfold mcell4
    rw [if_pos h3, hset4]
    exact localWedge_not_null ⟨hD, hull_eq_wedge_near hD⟩
  · -- a 3-cell
    rw [not_lt] at h3
    obtain ⟨-, -, -, hmseg, hmne⟩ := mxi_facts hP hb4 hh h3
    rw [hom2, hom3] at hmseg
    rw [hom2] at hmne
    obtain ⟨a', b', ha', hb', hab', hme⟩ := hmseg
    have hb'pos : 0 < b' := by
      rcases hb'.lt_or_eq with h | h
      · exact h
      · exfalso
        apply hmne
        have : a' = 1 := by linarith
        rw [← hme, ← h, this, one_smul, zero_smul, add_zero]
    have hmc : b • (mxi V [u, v, w, d] - c) = (b' * (2 - b) * δ) • n := by
      have h1 : mxi V [u, v, w, d] - c = b' • (p' - c) := by
        have : a' = 1 - b' := by linarith
        rw [← hme, this]; module
      have h2 : b • (p' - c) = ((2 - b) * δ) • n := by
        have : p' - c = (p' - (c + (-δ) • n)) + (-δ) • n := by abel
        rw [this, smul_add, hbe]; module
      rw [h1, smul_comm, h2, smul_smul]
      congr 1; ring
    have hsgn : 0 < σ * triple (v - u) (w - u) (mxi V [u, v, w, d] - u) := by
      rw [htr]
      have h1 : b * inner ℝ N (mxi V [u, v, w, d] - c) = b' * (2 - b) * δ * (σ * ‖N‖ ^ 2) := by
        rw [← real_inner_smul_right, hmc, real_inner_smul_right, hNn]
      have h2 : b * (σ * inner ℝ N (mxi V [u, v, w, d] - c)) = b' * (2 - b) * δ * ‖N‖ ^ 2 := by
        calc b * (σ * inner ℝ N (mxi V [u, v, w, d] - c))
            = σ * (b * inner ℝ N (mxi V [u, v, w, d] - c)) := by ring
          _ = b' * (2 - b) * δ * (σ * σ) * ‖N‖ ^ 2 := by rw [h1]; ring
          _ = b' * (2 - b) * δ * ‖N‖ ^ 2 := by rw [hσ2, mul_one]
      have h3' : 0 < b' * (2 - b) * δ * ‖N‖ ^ 2 := by
        have : 0 < 2 - b := by linarith
        positivity
      rw [← h2] at h3'
      exact (mul_pos_iff_of_pos_left hbpos).1 h3'
    have hD : triple (v - u) (w - u) (mxi V [u, v, w, d] - u) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hsgn; exact lt_irrefl _ hsgn
    have eA : cellA V 3 [u, v, w, d] = w := by rw [cellA, if_neg (by norm_num)]; rfl
    have eB : cellB V 3 [u, v, w, d] = mxi V [u, v, w, d] := by
      rw [cellB, if_neg (by norm_num), if_pos rfl]
    have hset3 : ({x | x ∈ [u, v, w]} ∪ {mxi V [u, v, w, d]} : Set Space) =
        {u, v, w, mxi V [u, v, w, d]} := by
      ext x
      simp only [mem_union, mem_setOf_eq, List.mem_cons, List.mem_nil_iff, or_false,
        mem_singleton_iff, mem_insert_iff]
      tauto
    refine ⟨3, d, Or.inl rfl, hb4, ?_, eA, by rw [eB]; exact hsgn⟩
    rw [hm3, mcell3_explicit, if_pos ⟨hh, h3⟩, hset3]
    exact localWedge_not_null ⟨hD, hull_eq_wedge_near hD⟩

end Kepler.Sample
