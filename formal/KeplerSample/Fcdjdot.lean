/-
The first half of the main statement, stage 2: `FCDJDOT` from its parts
(`tame/ssreflect/FNJLBXS.vhl`, section `FCDJDOT`).

A packing in the annulus with `scriptL > 12` gives a contravening packing: take a packing `W1`
at which `scriptL` is largest, and move its points, without changing their norms, until every
node is isolated or surrounded.

* `bij_scriptL`: `scriptL` is the same for two sets in a bijection that keeps the norms;
* `ECTC_sub_ESTD`;
* `not_surrounded_node_norm_ECTC`: at a packing with the largest `scriptL`, a node that is not
  surrounded in the contact graph has norm `2` (from the two statements on `ECTC` below);
* `FCDJDOT_of_parts`: `FCDJDOT_concl` from the six statements below.

The six statements, proved in later files:

* `ScriptLMax` (`scriptL_attains_max_in_ball_annulus`);
* `FNJLBXS_concl` (`FNJLBXS`);
* `NotSurroundedECTC` (`not_surrounded_ECTC`), `IsolatedNodeNormECTC`
  (`isolated_node_norm_ECTC`);
* `DLWCHEM_concl`, `XULJEPR_concl` (`packing/counting_spheres.hl`), with `scriptL V ≤ 12` in
  place of `local_annulus_inequality V`.
-/
import KeplerSample.FirstHalf

namespace Kepler.Sample
open Metric Set Real

/-- `bij_scriptL`. -/
theorem bij_scriptL {f : Space → Space} {V W : Set Space} (hf : BijOn f V W)
    (hn : ∀ v ∈ V, ‖v‖ = ‖f v‖) : scriptL W = scriptL V := by
  unfold scriptL
  rw [← hf.image_eq, finsum_mem_image hf.injOn]
  exact finsum_mem_congr rfl fun v hv => by rw [hn v hv]

/-- `ECTC_sub_ESTD`. -/
theorem ECTC_sub_ESTD (V : Set Space) : ECTC V ⊆ ESTD V := by
  rintro e ⟨v, w, hv, hw, hvw, hd, rfl⟩
  exact ⟨v, w, hv, hw, hvw, by rw [hd, h0_eq]; norm_num, rfl⟩

/-- `scriptL_attains_max_in_ball_annulus`.  Proved in a later file. -/
def ScriptLMax : Prop :=
  ∃ W : Set Space, Packing W ∧ W ⊆ ballAnnulus ∧
    ∀ V : Set Space, Packing V ∧ V ⊆ ballAnnulus → scriptL V ≤ scriptL W

/-- `FNJLBXS`: the points of a packing in the annulus can be moved, with the same norms, so
that every node is isolated or surrounded in the standard fan.  Proved in a later file. -/
def FNJLBXS_concl : Prop :=
  ∀ V : Set Space, Packing V → V ⊆ ballAnnulus →
    ∃ (W : Set Space) (φ : Space → Space), BijOn φ V W ∧ Packing W ∧ W ⊆ ballAnnulus ∧
      (∀ v ∈ V, ‖v‖ = ‖φ v‖) ∧
      ∀ w ∈ W, setOfEdge w W (ESTD W) = ∅ ∨ surroundedNode W (ESTD W) w

/-- `not_surrounded_ECTC`.  Proved in a later file. -/
def NotSurroundedECTC : Prop :=
  ∀ (V : Set Space) (v : Space), Packing V → V ⊆ ballAnnulus → v ∈ V →
    ¬ surroundedNode V (ECTC V) v →
    ∃ (W : Set Space) (f : Space → Space), BijOn f V W ∧ Packing W ∧ W ⊆ ballAnnulus ∧
      (∀ u ∈ V, ‖u‖ = ‖f u‖) ∧ setOfEdge (f v) W (ECTC W) = ∅

/-- `isolated_node_norm_ECTC`.  Proved in a later file. -/
def IsolatedNodeNormECTC : Prop :=
  ∀ (V : Set Space) (v : Space), Packing V → V ⊆ ballAnnulus →
    (∀ W : Set Space, Packing W ∧ W ⊆ ballAnnulus → scriptL W ≤ scriptL V) →
    v ∈ V → setOfEdge v V (ECTC V) = ∅ → ‖v‖ = 2

/-- `Counting_spheres.DLWCHEM`.  Proved in a later file. -/
def DLWCHEM_concl : Prop :=
  ∀ V : Set Space, Packing V → Flyspeck.P_pack_ineq_def_a → V ⊆ ballAnnulus →
    12 < scriptL V → V.ncard = 13 ∨ V.ncard = 14 ∨ V.ncard = 15

/-- `Counting_spheres.XULJEPR`.  Proved in a later file. -/
def XULJEPR_concl : Prop :=
  ∀ V : Set Space, Packing V → V ⊆ ballAnnulus → Flyspeck.P_pack_ineq_def_a →
    (∃ v ∈ V, ‖v‖ = 2 ∧ ∀ u ∈ V, u ≠ v → 2 * h0 ≤ dist u v) → scriptL V ≤ 12

/-- `not_surrounded_node_norm_ECTC`. -/
theorem not_surrounded_node_norm_ECTC (hns : NotSurroundedECTC) (hiso : IsolatedNodeNormECTC)
    {V : Set Space} {v : Space} (hP : Packing V) (hV : V ⊆ ballAnnulus)
    (hmax : ∀ W : Set Space, Packing W ∧ W ⊆ ballAnnulus → scriptL W ≤ scriptL V)
    (hv : v ∈ V) (h : ¬ surroundedNode V (ECTC V) v) : ‖v‖ = 2 := by
  obtain ⟨W, f, hf, hPW, hW, hn, hW0⟩ := hns V v hP hV hv h
  have hmaxW : ∀ U : Set Space, Packing U ∧ U ⊆ ballAnnulus → scriptL U ≤ scriptL W := by
    intro U hU
    rw [bij_scriptL hf hn]
    exact hmax U hU
  rw [hn v hv]
  exact hiso W (f v) hPW hW hmaxW (hf.mapsTo hv) hW0

/-- `FCDJDOT`, from its parts. -/
theorem FCDJDOT_of_parts (hmax : ScriptLMax) (hfn : FNJLBXS_concl) (hns : NotSurroundedECTC)
    (hiso : IsolatedNodeNormECTC) (hdl : DLWCHEM_concl) (hxu : XULJEPR_concl) :
    FCDJDOT_concl := by
  rintro ineqs ⟨W0, hP0, hW0, hL0⟩
  obtain ⟨W1, hP1, hW1, hmax1⟩ := hmax
  have hL1 : 12 < scriptL W1 := lt_of_lt_of_le hL0 (hmax1 W0 ⟨hP0, hW0⟩)
  obtain ⟨V, f, hf, hPV, hV, hn, hE⟩ := hfn W1 hP1 hW1
  have hLV : scriptL V = scriptL W1 := bij_scriptL hf hn
  have hmaxV : ∀ W : Set Space, Packing W ∧ W ⊆ ballAnnulus → scriptL W ≤ scriptL V := by
    intro W hW
    rw [hLV]
    exact hmax1 W hW
  have hL : 12 < scriptL V := by rw [hLV]; exact hL1
  refine ⟨V, hPV, hV, hL, hmaxV, hdl V hPV ineqs hV hL, ?_, ?_⟩
  · intro v hv
    rcases hE v hv with h0' | h
    · exfalso
      have hC : setOfEdge v V (ECTC V) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro w hw
        have : w ∈ setOfEdge v V (ESTD V) := ⟨ECTC_sub_ESTD V hw.1, hw.2⟩
        rw [h0'] at this
        exact this
      have hnv : ‖v‖ = 2 := hiso V v hPV hV hmaxV hv hC
      have hfar : ∀ u ∈ V, u ≠ v → 2 * h0 ≤ dist u v := by
        intro u hu huv
        by_contra hlt
        have : u ∈ setOfEdge v V (ESTD V) :=
          ⟨⟨v, u, hv, hu, huv.symm, by rw [dist_comm]; exact (not_le.1 hlt).le, rfl⟩, hu⟩
        rw [h0'] at this
        exact this
      exact absurd (hxu V hPV hV ineqs ⟨v, hv, hnv, hfar⟩) (not_le.2 hL)
    · exact h
  · intro v hv
    by_cases h : surroundedNode V (ECTC V) v
    · exact Or.inl h
    · exact Or.inr (not_surrounded_node_norm_ECTC hns hiso hPV hV hmaxV hv h)

end Kepler.Sample
