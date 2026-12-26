/-
The first half of the main statement, stage 23: `TSKAJXY` for the 3-cells
(`packing/TSKAJXY2.hl`, the case `i = 3`).

* `gammaX_three_nonneg`: `0 ≤ gammaX V X lmfun` for a 3-cell `X` that is not null. No condition
  on the critical edges is needed;
* `TSKAJXY_2`: the statement for the 2-cells, proved in a later file;
* `TSKAJXY_of_2`: `TSKAJXY_concl` from the 2-cells.
-/
import KeplerSample.Tskajxy3
import KeplerSample.Gamma3A

namespace Kepler.Sample
open Metric Set MeasureTheory Real

/-- `TSKAJXY` for a 3-cell. -/
theorem gammaX_three_nonneg (H : Flyspeck.P_pack_nonlinear_non_ox3q1h) {V : Set Space}
    (hP : Packing V) {ul : List Space} (hb : BarV V 3 ul) (hn : ¬ NullSet (mcell 3 V ul)) :
    0 ≤ gammaX V (mcell 3 V ul) lmfun := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := Marchal1.BARV_3_EXPLICIT V ul hb
  obtain ⟨hg, -, -, hΔ, h02, h10, h21⟩ := gammaX_three_cell hP hb hn
  rw [hg, lmfun_fly]
  have hV : ∀ w ∈ [u0, u1, u2, u3], w ∈ V := fun w hw => hb.subset hw
  have hD : 0 < D3 (dist u1 u2) (dist u0 u2) (dist u0 u1) := hΔ
  have hD2 : 0 < D3 (dist u0 u2) (dist u0 u1) (dist u1 u2) := by
    rw [← D3_cyc (dist u1 u2)]; exact hD
  have hD3 : 0 < D3 (dist u0 u1) (dist u1 u2) (dist u0 u2) := by
    rw [← D3_cyc (dist u0 u2)]; exact hD2
  have bd : ∀ {a b c : ℝ}, 2 ≤ a → 0 < b → 0 < c → 0 < D3 a b c →
      2 ≤ a ∧ a ≤ Flyspeck.sqrt8 := by
    intro a b c ha pb pc h
    refine ⟨ha, ?_⟩
    have h8 := D3_lt8 pb pc h
    by_contra h'
    push_neg at h'
    have := mul_self_lt_mul_self Flyspeck.Derive.sqrt8_nonneg h'
    rw [Flyspeck.Derive.sqrt8_mul_self] at this
    linarith
  have e12 : 2 ≤ dist u1 u2 := hP u1 (hV u1 (by simp)) u2 (hV u2 (by simp)) h21.symm
  have e02 : 2 ≤ dist u0 u2 := hP u0 (hV u0 (by simp)) u2 (hV u2 (by simp)) h02
  have e01 : 2 ≤ dist u0 u1 := hP u0 (hV u0 (by simp)) u1 (hV u1 (by simp)) h10.symm
  exact gamma3_nonneg H (bd e12 (by linarith) (by linarith) hD)
    (bd e02 (by linarith) (by linarith) hD2)
    (bd e01 (by linarith) (by linarith) hD3) hD

/-- `TSKAJXY` for the cells `mcell 2 V ul` that are not null.  Proved in a later file. -/
def TSKAJXY_2 : Prop :=
  ∀ (V : Set Space) (ul : List Space), Saturated V → Packing V → BarV V 3 ul →
    ¬ NullSet (mcell 2 V ul) → criticalEdgeX V (mcell 2 V ul) = ∅ →
    0 ≤ gammaX V (mcell 2 V ul) lmfun

/-- `TSKAJXY_concl`, from the 2-cells. -/
theorem TSKAJXY_of_2 (h : Flyspeck.P_pack_nonlinear_non_ox3q1h → TSKAJXY_2) :
    TSKAJXY_concl := by
  refine TSKAJXY_of_23 ?_
  intro H V ul k hS hP hb h2 h3 hn hcrit
  rcases Nat.lt_or_ge k 3 with h4 | h4
  · obtain rfl : k = 2 := by omega
    exact h H V ul hS hP hb hn hcrit
  · obtain rfl : k = 3 := by omega
    exact gammaX_three_nonneg H hP hb hn

end Kepler.Sample
