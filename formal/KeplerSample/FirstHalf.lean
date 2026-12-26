/-
The first half of the main statement, stage 1 (`general/the_main_statement.hl`:
`kc_imp_the_kc`, and the first lines of `kepler_conjecture_with_assumptions`;
`packing/flyspeck_devol.hl`: `FLYSPECK_DEVOLUTION`, `CPNKNXN`).

* `keplerConjectureVol`: the conjecture as the packing chapter proves it
  (`Pack_defs.kepler_conjecture`): for a saturated packing, the part of the ball of radius `r`
  that the balls of the packing cover has volume at most `π / √18 + c / r` of the ball;
* `devolution` (`FLYSPECK_DEVOLUTION`): the form with volumes gives the form that counts points,
  for saturated packings;
* `exists_saturated` (`CPNKNXN`): every packing is part of a saturated packing;
* `kc_imp_the_kc`: `keplerConjectureVol → KeplerConjecture`;
* `PackingChapterMainConclusion` (`Oxlzlez.PACKING_CHAPTER_MAIN_CONCLUSION`) and
  `FCDJDOT_concl` (`Fnjlbxs.FCDJDOT`): the two statements of the first half that are **not
  proved** yet;
* `kepler_conjecture_of_parts`: the Kepler conjecture from the nonlinear inequalities, the
  classification of tame graphs and these two statements.

In place of `local_annulus_inequality V` the statements have `scriptL V ≤ 12`
(`Fnjlbxs.local_annulus_inequality_scriptL`: the two are the same, as `hl [0; v] = ‖v‖ / 2`).
-/
import KeplerSample.NoContraveningFinal

namespace Kepler.Sample
open Metric Set MeasureTheory Real

/-- The volume of a set, as a real number (HOL Light `vol`, for measurable sets). -/
noncomputable def vol (s : Set Space) : ℝ := (volume s).toReal

/-- Flyspeck `Pack_defs.kepler_conjecture`. -/
def keplerConjectureVol : Prop :=
  ∀ V : Set Space, Packing V → Saturated V →
    ∃ c : ℝ, ∀ r : ℝ, 1 ≤ r →
      vol ((⋃ v ∈ V, ball v 1) ∩ ball 0 r) / vol (ball 0 r) ≤ π / √18 + c / r

theorem vol_ball (x : Space) {r : ℝ} (hr : 0 ≤ r) : vol (ball x r) = r ^ 3 * (π * 4 / 3) := by
  have hp : (0 : ℝ) ≤ π * 4 / 3 := by positivity
  rw [vol, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal hp]

/-- The balls of radius 1 at the points of a finite part of a packing: their union has the
volume of that many balls. -/
theorem vol_balls {V : Set Space} (hV : Packing V) (F : Finset Space) (hF : ↑F ⊆ V) :
    vol (⋃ v ∈ F, ball v 1) = F.card * (π * 4 / 3) := by
  have hd : (F : Set Space).PairwiseDisjoint fun v => ball v (1 : ℝ) := by
    intro u hu v hv huv
    exact ball_disjoint_ball (by have := hV u (hF hu) v (hF hv) huv; linarith)
  have h := measure_biUnion_finset (μ := (volume : Measure Space)) hd
    (fun b _ => measurableSet_ball)
  have hp : (0 : ℝ) ≤ π * 4 / 3 := by positivity
  rw [vol, h, ENNReal.toReal_sum (fun v _ => by
    rw [EuclideanSpace.volume_ball_fin_three]; exact ENNReal.mul_ne_top (by simp) (by simp))]
  have : ∀ v ∈ F, (volume (ball v (1 : ℝ))).toReal = π * 4 / 3 := by
    intro v _
    have := vol_ball v (r := 1) (by norm_num)
    rw [vol] at this
    rw [this]; ring
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]

/-- `FLYSPECK_DEVOLUTION`, for one packing. -/
theorem devolution {V : Set Space} (hV : Packing V) {c : ℝ}
    (h : ∀ r : ℝ, 1 ≤ r →
      vol ((⋃ v ∈ V, ball v 1) ∩ ball 0 r) / vol (ball 0 r) ≤ π / √18 + c / r) :
    ∃ c' : ℝ, ∀ r : ℝ, 1 ≤ r →
      ((V ∩ ball (0 : Space) r).ncard : ℝ) ≤ π * r ^ 3 / √18 + c' * r ^ 2 := by
  refine ⟨π / √18 * 7 + |c| * 4, fun r hr => ?_⟩
  have hfin := KIUMVTC 0 r hV
  set F := hfin.toFinset with hFdef
  have hFV : (↑F : Set Space) ⊆ V := by
    intro v hv
    have : v ∈ V ∩ ball 0 r := by simpa [hFdef] using hv
    exact this.1
  have hcard : (V ∩ ball (0 : Space) r).ncard = F.card := by
    rw [hFdef, Set.ncard_eq_toFinset_card _ hfin]
  have hr1 : (0 : ℝ) < r + 1 := by linarith
  have hk : (0 : ℝ) < π * 4 / 3 := by positivity
  -- the balls at the points of `F` are in the covered part of the ball of radius `r + 1`
  have hsub : (⋃ v ∈ F, ball v (1 : ℝ)) ⊆ (⋃ v ∈ V, ball v 1) ∩ ball 0 (r + 1) := by
    intro x hx
    simp only [mem_iUnion, exists_prop] at hx
    obtain ⟨v, hv, hxv⟩ := hx
    have hv' : v ∈ V ∩ ball 0 r := by simpa [hFdef] using hv
    refine ⟨mem_iUnion₂.2 ⟨v, hv'.1, hxv⟩, ?_⟩
    have h1 : dist x v < 1 := hxv
    have h2 : dist v 0 < r := hv'.2
    have := dist_triangle x v 0
    exact mem_ball.2 (by linarith)
  have hle : vol (⋃ v ∈ F, ball v (1 : ℝ)) ≤ vol ((⋃ v ∈ V, ball v 1) ∩ ball 0 (r + 1)) := by
    have hb : volume (ball (0 : Space) (r + 1)) ≠ ⊤ := by
      rw [EuclideanSpace.volume_ball_fin_three]
      exact ENNReal.mul_ne_top (by simp) (by simp)
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top hb (measure_mono inter_subset_right))
      (measure_mono hsub)
  rw [vol_balls hV F hFV] at hle
  have hb := h (r + 1) (by linarith)
  rw [vol_ball 0 hr1.le, div_le_iff₀ (by positivity)] at hb
  have hN : (F.card : ℝ) * (π * 4 / 3) ≤ (π / √18 + c / (r + 1)) * ((r + 1) ^ 3 * (π * 4 / 3)) :=
    hle.trans hb
  have hN' : (F.card : ℝ) ≤ (π / √18 + c / (r + 1)) * (r + 1) ^ 3 := by
    have : (F.card : ℝ) * (π * 4 / 3) ≤ ((π / √18 + c / (r + 1)) * (r + 1) ^ 3) * (π * 4 / 3) := by
      rw [mul_assoc]; exact hN
    exact le_of_mul_le_mul_right this hk
  have hexp : (π / √18 + c / (r + 1)) * (r + 1) ^ 3 = π / √18 * (r + 1) ^ 3 + c * (r + 1) ^ 2 := by
    field_simp
  rw [hcard]
  have hs : (0 : ℝ) ≤ π / √18 := by positivity
  have h3 : (r + 1) ^ 3 ≤ r ^ 3 + 7 * r ^ 2 := by nlinarith [sq_nonneg (r - 1)]
  have h2 : (r + 1) ^ 2 ≤ 4 * r ^ 2 := by nlinarith
  have hc : c * (r + 1) ^ 2 ≤ |c| * (4 * r ^ 2) := by
    calc c * (r + 1) ^ 2 ≤ |c| * (r + 1) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
      _ ≤ |c| * (4 * r ^ 2) := mul_le_mul_of_nonneg_left h2 (abs_nonneg c)
  have h3' : π / √18 * (r + 1) ^ 3 ≤ π / √18 * (r ^ 3 + 7 * r ^ 2) :=
    mul_le_mul_of_nonneg_left h3 hs
  calc (F.card : ℝ) ≤ π / √18 * (r + 1) ^ 3 + c * (r + 1) ^ 2 := hN'.trans_eq hexp
    _ ≤ π / √18 * (r ^ 3 + 7 * r ^ 2) + |c| * (4 * r ^ 2) := add_le_add h3' hc
    _ = π * r ^ 3 / √18 + (π / √18 * 7 + |c| * 4) * r ^ 2 := by ring

/-- `CPNKNXN`: every packing is part of a saturated packing. -/
theorem exists_saturated {V : Set Space} (hV : Packing V) :
    ∃ V', Packing V' ∧ Saturated V' ∧ V ⊆ V' := by
  obtain ⟨M, hVM, hM⟩ := zorn_subset_nonempty {W : Set Space | Packing W ∧ V ⊆ W}
    (by
      intro c hc hchain hne
      refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => subset_sUnion_of_mem hs⟩
      · intro u hu v hv huv
        obtain ⟨s, hs, hus⟩ := hu
        obtain ⟨t, ht, hvt⟩ := hv
        rcases hchain.total hs ht with hst | hts
        · exact (hc ht).1 u (hst hus) v hvt huv
        · exact (hc hs).1 u hus v (hts hvt) huv
      · obtain ⟨s, hs⟩ := hne
        exact (hc hs).2.trans (subset_sUnion_of_mem hs))
    V ⟨hV, Subset.rfl⟩
  refine ⟨M, hM.prop.1, ?_, hVM⟩
  intro x
  by_contra hx
  replace hx : ∀ y ∈ M, 2 ≤ dist x y := fun y hy => not_lt.1 fun hlt => hx ⟨y, hy, hlt⟩
  have hP : Packing (insert x M) := by
    intro u hu v hv huv
    rcases hu with rfl | hu <;> rcases hv with rfl | hv
    · exact absurd rfl huv
    · exact hx v hv
    · rw [dist_comm]; exact hx u hu
    · exact hM.prop.1 u hu v hv huv
  have heq := hM.eq_of_subset (t := insert x M) ⟨hP, hM.prop.2.trans (subset_insert x M)⟩
    (subset_insert x M)
  have hxM : x ∈ M := by rw [heq]; exact mem_insert x M
  have := hx x hxM
  rw [dist_self] at this
  linarith

/-- `kc_imp_the_kc`: the conjecture with volumes, for saturated packings, gives the Kepler
conjecture. -/
theorem kc_imp_the_kc (h : keplerConjectureVol) : KeplerConjecture := by
  intro V hV
  obtain ⟨V', hP, hS, hVV'⟩ := exists_saturated hV
  obtain ⟨c, hc⟩ := h V' hP hS
  obtain ⟨c', hc'⟩ := devolution hP hc
  refine ⟨c', fun r hr => le_trans ?_ (hc' r hr)⟩
  exact_mod_cast Set.ncard_le_ncard (inter_subset_inter_left _ hVV') (KIUMVTC 0 r hP)

/-- `Oxlzlez.PACKING_CHAPTER_MAIN_CONCLUSION`, the conclusion of the packing chapter: if the
conjecture fails, some packing in the annulus violates the local annulus inequality.
Proved in a later file. -/
def PackingChapterMainConclusion : Prop :=
  ¬ keplerConjectureVol → Flyspeck.P_pack_nonlinear_non_ox3q1h → Flyspeck.P_ox3q1h →
    ∃ V : Set Space, Packing V ∧ V ⊆ ballAnnulus ∧ 12 < scriptL V

/-- `Fnjlbxs.FCDJDOT`: a packing in the annulus that violates the local annulus inequality
gives a contravening packing.  Proved in `CellProof.lean` (`fcdjdot`). -/
def FCDJDOT_concl : Prop :=
  Flyspeck.P_pack_ineq_def_a →
    (∃ W : Set Space, Packing W ∧ W ⊆ ballAnnulus ∧ 12 < scriptL W) →
    ∃ V : Set Space, contravening V

/-- `kepler_conjecture_with_assumptions`: the Kepler conjecture, from the nonlinear
inequalities, the classification of tame graphs, and the two statements of the first half.
The second is proved (`fcdjdot`, and `kepler_conjecture_of_packing` in `CellProof.lean`); the
first is proved in later files. -/
theorem kepler_conjecture_of_parts (h : Flyspeck.TheNonlinearInequalities)
    (hclass : Tame.TameClassification) (hpack : PackingChapterMainConclusion)
    (hfcd : FCDJDOT_concl) : KeplerConjecture := by
  apply kc_imp_the_kc
  by_contra hk
  obtain ⟨V, hV⟩ := hfcd h.pack_ineq_def_a (hpack hk h.pack_nonlinear_non_ox3q1h h.ox3q1h)
  exact no_contravening_of_nonlinear h hclass V hV

end Kepler.Sample
