/-
The first half of the main statement, stage 18: `KIZHLTL4` (`packing/KIZHLTL.hl`).

* `pairFun_spec`: `pairFun t {u, v} = t u v` for a symmetric `t`;
* `tX V X u v`: the term of the edge `{u, v}` in `edgeSum V X lmfun`; `tX_symm`;
* `edgeSum_eq`: `edgeSum V X lmfun` is half the sum of `tX V X u v` over the ordered pairs;
* `tX_sum_le`: the sum of `tX V X u v` over different cells is at most `2 π lmfun (hl [u, v])`;
* `edgeSum_sum_le`: the sum of `edgeSum` over the cells in a ball is at most `π` times the sum
  of `nbrSum` over the points of the packing in the ball;
* `KIZHLTL4`: `KIZHLTL4_concl`, with the constant `0`;
* `kepler_conjecture_of_three`: the Kepler conjecture from the statements that are left.
The proofs are not Flyspeck's.
-/
import KeplerSample.Kizhltl4a

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

theorem pairFun_spec {t : Space → Space → ℝ} (hsymm : ∀ u v, t u v = t v u) (u v : Space) :
    pairFun t {u, v} = t u v := by
  classical
  have hex : ∃ f : Set Space → ℝ, ∀ u v, f {u, v} = t u v := by
    refine ⟨fun e => if h : ∃ p : Space × Space, e = {p.1, p.2} then t h.choose.1 h.choose.2
      else 0, fun u v => ?_⟩
    have h : ∃ p : Space × Space, ({u, v} : Set Space) = {p.1, p.2} := ⟨(u, v), rfl⟩
    show (if h : ∃ p : Space × Space, ({u, v} : Set Space) = {p.1, p.2} then
      t h.choose.1 h.choose.2 else 0) = t u v
    rw [dif_pos h]
    have hs := h.choose_spec
    rcases Set.pair_eq_pair_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]
    · rw [← h1, ← h2]
      exact hsymm v u
  exact Classical.epsilon_spec hex u v

theorem mem_edgeX_iff {V X : Set Space} {u v : Space} :
    ({u, v} : Set Space) ∈ edgeX V X ↔ u ∈ VX V X ∧ v ∈ VX V X ∧ u ≠ v := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, he⟩
    rcases Set.pair_eq_pair_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact ⟨ha, hb, hab⟩
    · rw [h1, h2]; exact ⟨hb, ha, hab.symm⟩
  · rintro ⟨hu, hv, huv⟩
    exact ⟨u, v, hu, hv, huv, rfl⟩

theorem VX_sub {V : Set Space} (hP : Packing V) {X : Set Space} (hX : X ∈ mcellSet V) :
    VX V X ⊆ V ∩ X := by
  by_cases hn : NullSet X
  · intro w hw
    unfold VX at hw
    rw [if_pos hn] at hw
    exact hw.elim
  · rw [VX_eq hP hX hn]

theorem not_null_of_VX {V X : Set Space} {w : Space} (hw : w ∈ VX V X) : ¬ NullSet X := by
  intro hn
  unfold VX at hw
  rw [if_pos hn] at hw
  exact hw

open Classical in
/-- The term of the edge `{u, v}` in `edgeSum V X lmfun`. -/
noncomputable def tX (V X : Set Space) (u v : Space) : ℝ :=
  if ({u, v} : Set Space) ∈ edgeX V X then dihX V X u v * lmfun (hl [u, v]) else 0

theorem tX_symm {V : Set Space} (hP : Packing V) {X : Set Space} (hX : X ∈ mcellSet V)
    (u v : Space) : tX V X u v = tX V X v u := by
  unfold tX
  by_cases h : ({u, v} : Set Space) ∈ edgeX V X
  · have h' : ({v, u} : Set Space) ∈ edgeX V X := by rw [pair_comm]; exact h
    rw [if_pos h, if_pos h']
    obtain ⟨hu, hv, huv⟩ := mem_edgeX_iff.1 h
    have hn := not_null_of_VX hu
    obtain ⟨huV, huX⟩ := VX_sub hP hX hu
    obtain ⟨hvV, hvX⟩ := VX_sub hP hX hv
    rw [dihX_symm hP hX hn huV hvV huX hvX huv,
      hl_congr (l := [u, v]) (l' := [v, u]) (fun w => by simp [or_comm])]
  · have h' : ({v, u} : Set Space) ∉ edgeX V X := by rw [pair_comm]; exact h
    rw [if_neg h, if_neg h']

theorem edgeSum_def (V X : Set Space) :
    edgeSum V X lmfun = ∑ᶠ e ∈ edgeX V X, pairFun (tX V X) e := by
  unfold edgeSum tX
  rfl

set_option maxHeartbeats 1600000 in
/-- `edgeSum` as a sum over the ordered pairs. -/
theorem edgeSum_eq {V : Set Space} (hP : Packing V) {X : Set Space} (hX : X ∈ mcellSet V)
    (A : Finset Space) (hA : VX V X ⊆ ↑A) :
    edgeSum V X lmfun = 1 / 2 * ∑ u ∈ A, ∑ v ∈ A, tX V X u v := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset Space, S = A.filter (fun w => w ∈ VX V X) := ⟨_, rfl⟩
  have hSm : ∀ w, w ∈ S ↔ w ∈ VX V X := fun w => by
    rw [hS, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hA h, h⟩⟩
  have hE : edgeX V X =
      ↑(S.offDiag.image fun p : Space × Space => ({p.1, p.2} : Set Space)) := by
    ext e
    simp only [Finset.coe_image, mem_image, Finset.mem_coe, Finset.mem_offDiag, Prod.exists]
    constructor
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      exact ⟨a, b, ⟨(hSm a).2 ha, (hSm b).2 hb, hab⟩, rfl⟩
    · rintro ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩
      exact ⟨a, b, (hSm a).1 ha, (hSm b).1 hb, hab, rfl⟩
  have hsym := tX_symm hP hX
  have h1 : edgeSum V X lmfun =
      ∑ e ∈ S.offDiag.image (fun p : Space × Space => ({p.1, p.2} : Set Space)),
        pairFun (tX V X) e := by
    rw [← finsum_mem_coe_finset, ← hE, edgeSum_def]
  have h2 : ∀ e ∈ S.offDiag.image (fun p : Space × Space => ({p.1, p.2} : Set Space)),
      ∑ p ∈ S.offDiag.filter (fun p : Space × Space => ({p.1, p.2} : Set Space) = e),
        tX V X p.1 p.2 = 2 * pairFun (tX V X) e := by
    intro e he
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.1 hab
    have hfil : S.offDiag.filter
        (fun p : Space × Space => ({p.1, p.2} : Set Space) = {a, b}) = {(a, b), (b, a)} := by
      ext ⟨c, d⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨-, h⟩
        exact Set.pair_eq_pair_iff.1 h
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨ha, hb, hne⟩, rfl⟩
        · exact ⟨⟨hb, ha, hne.symm⟩, pair_comm _ _⟩
    have hne' : ((a, b) : Space × Space) ≠ (b, a) := fun h => hne (Prod.mk.inj h).1
    show ∑ p ∈ S.offDiag.filter (fun p : Space × Space => ({p.1, p.2} : Set Space) = {a, b}),
      tX V X p.1 p.2 = 2 * pairFun (tX V X) {a, b}
    rw [hfil, Finset.sum_pair hne']
    show tX V X a b + tX V X b a = 2 * pairFun (tX V X) {a, b}
    rw [pairFun_spec hsym, hsym b a]
    ring
  have h3 := Finset.sum_fiberwise_of_maps_to (s := S.offDiag)
    (t := S.offDiag.image fun p : Space × Space => ({p.1, p.2} : Set Space))
    (g := fun p : Space × Space => ({p.1, p.2} : Set Space))
    (fun p hp => Finset.mem_image_of_mem _ hp) (fun p => tX V X p.1 p.2)
  have h5 : ∑ p ∈ S.offDiag, tX V X p.1 p.2 =
      ∑ e ∈ S.offDiag.image (fun p : Space × Space => ({p.1, p.2} : Set Space)),
        2 * pairFun (tX V X) e := h3.symm.trans (Finset.sum_congr rfl h2)
  have h4 : ∑ p ∈ S.offDiag, tX V X p.1 p.2 = ∑ u ∈ A, ∑ v ∈ A, tX V X u v := by
    rw [← Finset.sum_product']
    refine Finset.sum_subset ?_ ?_
    · intro p hp
      obtain ⟨k1, k2, -⟩ := Finset.mem_offDiag.1 hp
      rw [hS] at k1 k2
      exact Finset.mem_product.2 ⟨(Finset.mem_filter.1 k1).1, (Finset.mem_filter.1 k2).1⟩
    · rintro ⟨c, d⟩ - hnot
      show tX V X c d = 0
      unfold tX
      rw [if_neg]
      intro h
      obtain ⟨hc, hd, hcd⟩ := mem_edgeX_iff.1 h
      exact hnot (Finset.mem_offDiag.2 ⟨(hSm c).2 hc, (hSm d).2 hd, hcd⟩)
  rw [h1, ← h4, h5, ← Finset.mul_sum]
  ring

theorem lmfun_eq_zero {h : ℝ} (hh : h0 < h) : lmfun h = 0 := by
  unfold lmfun
  rw [if_neg (not_le.2 hh)]

open Classical in
theorem tX_sum_le {V : Set Space} (hP : Packing V) {u v : Space} (hu : u ∈ V) (hv : v ∈ V)
    (Fs : Finset (Set Space)) (hFs : ∀ X ∈ Fs, X ∈ mcellSet V) :
    ∑ X ∈ Fs, tX V X u v ≤
      if u ≠ v ∧ dist u v ≤ 2 * h0 then 2 * π * lmfun (hl [u, v]) else 0 := by
  have hlm := lmfun_nonneg (hl [u, v])
  by_cases huv : u = v
  · rw [if_neg (fun h => h.1 huv), Finset.sum_eq_zero]
    intro X _
    unfold tX
    rw [if_neg]
    intro h
    exact (mem_edgeX_iff.1 h).2.2 huv
  · unfold tX
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    have hsum : ∑ X ∈ Fs.filter (fun X => ({u, v} : Set Space) ∈ edgeX V X), dihX V X u v ≤
        2 * π := dihX_sum_le hP hu hv huv _ (fun X hX => by
      obtain ⟨hXF, he⟩ := Finset.mem_filter.1 hX
      obtain ⟨k1, k2, -⟩ := mem_edgeX_iff.1 he
      have hm := hFs X hXF
      exact ⟨hm, not_null_of_VX k1, (VX_sub hP hm k1).2, (VX_sub hP hm k2).2⟩)
    by_cases hd : dist u v ≤ 2 * h0
    · rw [if_pos ⟨huv, hd⟩]
      exact mul_le_mul_of_nonneg_right hsum hlm
    · push Not at hd
      rw [if_neg (fun h => absurd h.2 (not_le.2 hd)),
        lmfun_eq_zero (by rw [hl_pair]; linarith), mul_zero]

set_option maxHeartbeats 1600000 in
/-- The sum of `edgeSum` over the cells in a ball. -/
theorem edgeSum_sum_le {V : Set Space} (hP : Packing V) (hS : Saturated V) (r : ℝ) :
    ∑ᶠ X ∈ cellsIn V r, edgeSum V X lmfun ≤ π * ∑ᶠ u ∈ V ∩ ball 0 r, nbrSum V u := by
  classical
  have hF : (cellsIn V r).Finite := finiteMcellSet V r hP hS
  have hA : (V ∩ ball 0 r).Finite := KIUMVTC 0 r hP
  have hmem : ∀ X ∈ hF.toFinset, X ⊆ ball 0 r ∧ X ∈ mcellSet V := fun X hX =>
    hF.mem_toFinset.1 hX
  rw [finsum_mem_eq_finite_toFinset_sum _ hF, finsum_mem_eq_finite_toFinset_sum _ hA]
  have h1 : ∀ X ∈ hF.toFinset, edgeSum V X lmfun =
      1 / 2 * ∑ u ∈ hA.toFinset, ∑ v ∈ hA.toFinset, tX V X u v := by
    intro X hX
    obtain ⟨hXb, hXm⟩ := hmem X hX
    refine edgeSum_eq hP hXm _ fun w hw => ?_
    obtain ⟨hwV, hwX⟩ := VX_sub hP hXm hw
    exact Finset.mem_coe.2 (hA.mem_toFinset.2 ⟨hwV, hXb hwX⟩)
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_comm]
  have h03 : 2 * h0 < 3 := by unfold h0; norm_num
  have h2 : ∀ u ∈ hA.toFinset,
      ∑ X ∈ hF.toFinset, ∑ v ∈ hA.toFinset, tX V X u v ≤ 2 * π * nbrSum V u := by
    intro u hu
    have huV := (hA.mem_toFinset.1 hu).1
    rw [Finset.sum_comm]
    have hN : {v | v ∈ V ∧ u ≠ v ∧ dist u v ≤ 2 * h0}.Finite :=
      (KIUMVTC u 3 hP).subset fun v hv => ⟨hv.1, by
        rw [mem_ball, dist_comm]
        have := hv.2.2
        linarith⟩
    calc ∑ v ∈ hA.toFinset, ∑ X ∈ hF.toFinset, tX V X u v
        ≤ ∑ v ∈ hA.toFinset,
            (if u ≠ v ∧ dist u v ≤ 2 * h0 then 2 * π * lmfun (hl [u, v]) else 0) :=
          Finset.sum_le_sum fun v hv =>
            tX_sum_le hP huV (hA.mem_toFinset.1 hv).1 _ (fun X hX => (hmem X hX).2)
      _ = ∑ v ∈ hA.toFinset.filter (fun v => u ≠ v ∧ dist u v ≤ 2 * h0),
            2 * π * lmfun (hl [u, v]) := (Finset.sum_filter _ _).symm
      _ ≤ ∑ v ∈ hN.toFinset, 2 * π * lmfun (hl [u, v]) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => by
            obtain ⟨hvA, h⟩ := Finset.mem_filter.1 hv
            exact hN.mem_toFinset.2 ⟨(hA.mem_toFinset.1 hvA).1, h⟩)
            (fun v _ _ => mul_nonneg (by positivity) (lmfun_nonneg _))
      _ = 2 * π * nbrSum V u := by
          unfold nbrSum
          rw [finsum_mem_eq_finite_toFinset_sum _ hN, Finset.mul_sum]
  calc 1 / 2 * ∑ u ∈ hA.toFinset, ∑ X ∈ hF.toFinset, ∑ v ∈ hA.toFinset, tX V X u v
      ≤ 1 / 2 * ∑ u ∈ hA.toFinset, 2 * π * nbrSum V u :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum h2) (by norm_num)
    _ = π * ∑ u ∈ hA.toFinset, nbrSum V u := by
        rw [← Finset.mul_sum]; ring

/-- `KIZHLTL4`: the angles of the cells at the edges against the sums of `lmfun` at the points
of the packing. -/
theorem KIZHLTL4 : KIZHLTL4_concl := by
  intro V
  refine ⟨0, fun r hS hP _ => ?_⟩
  obtain ⟨hm2, -⟩ := mm_facts
  have hpi := Real.pi_pos
  have h := edgeSum_sum_le hP hS r
  have h1 := mul_le_mul_of_nonneg_left h
    (div_nonneg (mul_nonneg (by norm_num) hm2) hpi.le : 0 ≤ 8 * Flyspeck.mm2 / π)
  have e : ∀ S : ℝ, 8 * Flyspeck.mm2 / π * (π * S) = 8 * Flyspeck.mm2 * S := fun S => by
    field_simp
  rw [e] at h1
  rw [zero_mul, add_zero]
  exact h1

/-- The Kepler conjecture, from the nonlinear inequalities, the classification of tame graphs,
and the three statements of the packing chapter that are proved in later files. -/
theorem kepler_conjecture_of_three (h : Flyspeck.TheNonlinearInequalities)
    (hclass : Tame.TameClassification) (sg : SumGammaX_concl) (ox : OXLZLEZ_concl)
    (ts : TSKAJXY_concl) : KeplerConjecture :=
  kepler_conjecture_of_four h hclass KIZHLTL4 sg ox ts

end Kepler.Sample
