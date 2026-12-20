/-
The first half of the main statement, stage 18: the angles `dihX` of the cells at an edge
(towards `KIZHLTL4` of `packing/KIZHLTL.hl`).

* `dihX_vol`: for a cell `X` that is not null and two points `u ≠ v` of the packing in `X`, the
  volume of `X` in a small ball of radius `ε` at the middle of `u` and `v` is
  `2 / 3 * dihX V X u v * ε ^ 3` (so that `dihX` does not depend on the choice of
  `cell_params_d`);
* `dihX_symm`: `dihX V X u v = dihX V X v u`;
* `dihX_nonneg`;
* `dihX_sum_le`: the angles `dihX V X u v` of different cells with `u` and `v` add up to at
  most `2 π`.
The proofs are not Flyspeck's.
-/
import KeplerSample.Wedge2
import KeplerSample.HexTerminal
import KeplerSample.Kizhltl2

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

theorem two_le_of_mem_take {V : Set Space} {ul : List Space} (hb : BarV V 3 ul) {k : ℕ}
    {u v : Space} (hu : u ∈ ul.take k) (hv : v ∈ ul.take k) (huv : u ≠ v) : 2 ≤ k := by
  by_contra hk
  obtain ⟨a, b, c, d, rfl⟩ := Marchal1.BARV_3_EXPLICIT V ul hb
  have hk' : k = 0 ∨ k = 1 := by omega
  rcases hk' with rfl | rfl
  · simp at hu
  · have e1 : u = a := by simpa using hu
    have e2 : v = a := by simpa using hv
    exact huv (e1.trans e2.symm)

set_option maxHeartbeats 1600000 in
/-- The angle `dihX` as a volume. -/
theorem dihX_vol {V : Set Space} (hP : Packing V) {X : Set Space} (hX : X ∈ mcellSet V)
    (hn : ¬ NullSet X) {u v : Space} (hu : u ∈ V) (hv : v ∈ V) (huX : u ∈ X) (hvX : v ∈ X)
    (huv : u ≠ v) :
    ∃ ε0 > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε0 →
      (volume (X ∩ ball (u + (1 / 2 : ℝ) • (v - u)) ε)).toReal =
        2 / 3 * dihX V X u v * ε ^ 3 := by
  classical
  obtain ⟨k0, ul0, hXe0, hb0⟩ := hX
  obtain ⟨k, hk, hXe⟩ : ∃ k, k ≤ 4 ∧ X = mcell k V ul0 := by
    rcases le_total k0 4 with h | h
    · exact ⟨k0, h, hXe0⟩
    · exact ⟨4, le_rfl, by rw [hXe0, mcell_ge_four h, mcell_ge_four le_rfl]⟩
  have hne : (mcell k V ul0).Nonempty := ⟨u, hXe ▸ huX⟩
  obtain ⟨-, hut⟩ := mem_V_mcell hP hb0 hk hu (hXe ▸ huX)
  obtain ⟨-, hvt⟩ := mem_V_mcell hP hb0 hk hv (hXe ▸ hvX)
  have hk2 := two_le_of_mem_take hb0 hut hvt huv
  -- a list of the cell that begins with `u`, `v`
  have hex : ∃ p : ℕ × List Space,
      p.1 ≤ 4 ∧ BarV V 3 p.2 ∧ X = mcell p.1 V p.2 ∧ [u, v] <+: p.2 := by
    have hh := hl_take_of_nonempty hb0 hk2 hk hne
    have hlen : (ul0.take k).length = k := by rw [List.length_take, hb0.1]; omega
    have hvt' : v ∈ (ul0.take k).erase u := (List.mem_erase_of_ne huv.symm).2 hvt
    obtain ⟨vl, hvl⟩ : ∃ vl, vl = (u :: v :: ((ul0.take k).erase u).erase v) ++ ul0.drop k :=
      ⟨_, rfl⟩
    have hlen2 : (u :: v :: ((ul0.take k).erase u).erase v).length = k := by
      rw [List.length_cons, List.length_cons, List.length_erase_of_mem hvt',
        List.length_erase_of_mem hut, hlen]
      omega
    have hp : (vl.take k).Perm (ul0.take k) := by
      rw [hvl, List.take_left' hlen2]
      exact ((List.perm_cons_erase hvt').symm.cons u).trans (List.perm_cons_erase hut).symm
    have hd : vl.drop k = ul0.drop k := by rw [hvl, List.drop_left' hlen2]
    have hbv := barV_rearr hP hb0 (by omega) hh hp hd
    have e := RVFXZBU hP hb0 hp hd
    exact ⟨(k, vl), hk, hbv, by rw [hXe, e], ⟨_, hvl.symm⟩⟩
  have hspec := Classical.epsilon_spec hex
  obtain ⟨q, hq⟩ : ∃ q, q = cellParamsD V X [u, v] := ⟨_, rfl⟩
  have hspec' : q.1 ≤ 4 ∧ BarV V 3 q.2 ∧ X = mcell q.1 V q.2 ∧ [u, v] <+: q.2 := by
    rw [hq]; exact hspec
  obtain ⟨h4, hbq, hXq, hpre⟩ := hspec'
  obtain ⟨-, hut'⟩ := mem_V_mcell hP hbq h4 hu (hXq ▸ huX)
  obtain ⟨-, hvt'⟩ := mem_V_mcell hP hbq h4 hv (hXq ▸ hvX)
  have hq2' := two_le_of_mem_take hbq hut' hvt' huv
  have hθ : dihX V X u v = (if q.1 = 2 then dihu2 V q.2 else if q.1 = 3 then dihu3 V q.2
      else dihu4 q.2) := by
    unfold dihX
    rw [if_neg hn, ← hq]
    by_cases h2 : q.1 = 2
    · rw [if_pos h2, if_pos h2]
    · rw [if_neg h2, if_neg h2]
      by_cases h3 : q.1 = 3
      · rw [if_pos h3, if_pos h3]
      · rw [if_neg h3, if_neg h3, if_pos (by omega)]
  obtain ⟨a, b, c, d, hq2⟩ := Marchal1.BARV_3_EXPLICIT V q.2 hbq
  rw [hq2] at hpre
  obtain ⟨t, ht⟩ := hpre
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at ht
  obtain ⟨ha, hb', -⟩ := ht
  rw [← ha, ← hb'] at hq2
  rw [hθ, hXq, hq2]
  rw [hXq, hq2] at hn
  rw [hq2] at hbq
  exact mcell_wedge_vol hP hbq hq2' h4 hn

theorem dihX_symm {V : Set Space} (hP : Packing V) {X : Set Space} (hX : X ∈ mcellSet V)
    (hn : ¬ NullSet X) {u v : Space} (hu : u ∈ V) (hv : v ∈ V) (huX : u ∈ X) (hvX : v ∈ X)
    (huv : u ≠ v) : dihX V X u v = dihX V X v u := by
  obtain ⟨ε1, h1, e1⟩ := dihX_vol hP hX hn hu hv huX hvX huv
  obtain ⟨ε2, h2, e2⟩ := dihX_vol hP hX hn hv hu hvX huX huv.symm
  have hε : 0 < min ε1 ε2 := lt_min h1 h2
  have a1 := e1 _ hε (min_le_left _ _)
  have a2 := e2 _ hε (min_le_right _ _)
  have hp : u + (1 / 2 : ℝ) • (v - u) = v + (1 / 2 : ℝ) • (u - v) := by module
  rw [hp, a2] at a1
  have h3 : 0 < min ε1 ε2 ^ 3 := pow_pos hε 3
  have := mul_right_cancel₀ h3.ne' a1
  linarith

theorem dihX_nonneg (V : Set Space) (X : Set Space) (u v : Space) : 0 ≤ dihX V X u v := by
  unfold dihX
  split_ifs
  · exact le_rfl
  · exact dihV_nonneg _ _ _ _
  · exact dihV_nonneg _ _ _ _
  · exact dihV_nonneg _ _ _ _
  · exact le_rfl

/-- The angles of the cells at an edge add up to at most `2 π`. -/
theorem dihX_sum_le {V : Set Space} (hP : Packing V) {u v : Space} (hu : u ∈ V) (hv : v ∈ V)
    (huv : u ≠ v) (Fs : Finset (Set Space))
    (hFs : ∀ X ∈ Fs, X ∈ mcellSet V ∧ ¬ NullSet X ∧ u ∈ X ∧ v ∈ X) :
    ∑ X ∈ Fs, dihX V X u v ≤ 2 * π := by
  classical
  obtain ⟨ε, hε, -, hvol⟩ := exists_common_radius Fs
    (fun X ε' => (volume (X ∩ ball (u + (1 / 2 : ℝ) • (v - u)) ε')).toReal =
      2 / 3 * dihX V X u v * ε' ^ 3)
    (fun X hX => by
      obtain ⟨hXm, hn, huX, hvX⟩ := hFs X hX
      exact dihX_vol hP hXm hn hu hv huX hvX huv)
  have hvol' := hvol ε hε le_rfl
  have htop : ∀ X ∈ Fs, volume (X ∩ ball (u + (1 / 2 : ℝ) • (v - u)) ε) ≠ ⊤ := fun X _ =>
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  have hU : volume (⋃ X ∈ Fs, X ∩ ball (u + (1 / 2 : ℝ) • (v - u)) ε) =
      ∑ X ∈ Fs, volume (X ∩ ball (u + (1 / 2 : ℝ) • (v - u)) ε) := by
    refine measure_biUnion_finset₀
      (f := fun X : Set Space => X ∩ ball (u + (1 / 2 : ℝ) • (v - u)) ε) ?_ ?_
    · intro X hX Y hY hne
      show volume ((X ∩ ball (u + (1 / 2 : ℝ) • (v - u)) ε) ∩
        (Y ∩ ball (u + (1 / 2 : ℝ) • (v - u)) ε)) = 0
      have hsub : (X ∩ ball (u + (1 / 2 : ℝ) • (v - u)) ε) ∩
          (Y ∩ ball (u + (1 / 2 : ℝ) • (v - u)) ε) ⊆ X ∩ Y := fun x hx => ⟨hx.1.1, hx.2.1⟩
      exact measure_mono_null hsub (mcell_aedisjoint hP (hFs X hX).1 (hFs Y hY).1 hne)
    · intro X hX
      obtain ⟨i, ul, rfl, -⟩ := (hFs X hX).1
      exact (nullMeasurableSet_mcell i V ul).inter measurableSet_ball.nullMeasurableSet
  have hbt : volume (ball (u + (1 / 2 : ℝ) • (v - u)) ε) ≠ ⊤ := measure_ball_lt_top.ne
  have hle : volume (⋃ X ∈ Fs, X ∩ ball (u + (1 / 2 : ℝ) • (v - u)) ε) ≤
      volume (ball (u + (1 / 2 : ℝ) • (v - u)) ε) := by
    refine measure_mono fun x hx => ?_
    simp only [mem_iUnion, exists_prop] at hx
    obtain ⟨X, -, hxX⟩ := hx
    exact hxX.2
  have h1 := ENNReal.toReal_mono hbt hle
  rw [hU, ENNReal.toReal_sum htop, Finset.sum_congr rfl hvol'] at h1
  have hb : (volume (ball (u + (1 / 2 : ℝ) • (v - u)) ε)).toReal = ε ^ 3 * (π * 4 / 3) :=
    vol_ball _ hε.le
  rw [hb] at h1
  have e : ∑ X ∈ Fs, 2 / 3 * dihX V X u v * ε ^ 3 = 2 / 3 * ε ^ 3 * ∑ X ∈ Fs, dihX V X u v := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun X _ => by ring
  rw [e] at h1
  have h3 : 0 < ε ^ 3 := pow_pos hε 3
  have : ε ^ 3 * (∑ X ∈ Fs, dihX V X u v) ≤ ε ^ 3 * (2 * π) := by nlinarith
  exact le_of_mul_le_mul_left this h3

end Kepler.Sample
