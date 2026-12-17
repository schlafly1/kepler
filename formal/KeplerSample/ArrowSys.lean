/-
Sample port: the stable constraint systems of the reductions are systems (`is_scs_v39`;
`local/OCBICBY.hl`, `is_scs_examples`, and the lemmas `SCS_..._IS_SCS` of `local/hexagons.hl`,
...), and the first reduction.

* `scs_is`, `bb_bash`: the tactics that check the bounds of a system, index by index.
* `BKOSSGE : scsArrow {scs_3M1} {scs_3T1, scs_3T5}` (`local/BKOSSGE.hl`): the edge of the
  triangle from `2 h0` to `3.01` is at most `√8` or at least `√8`.
-/
import KeplerSample.ArrowBase

namespace Kepler.Sample
open Set Function Real

local notation "s8" => Flyspeck.sqrt8

/-- The numbers of the systems. -/
theorem scs_consts : (2 : ℝ) * h0 = 63 / 25 ∧ (63 / 25 : ℝ) ≤ Flyspeck.sqrt8 ∧
    Flyspeck.sqrt8 ≤ 3.01 ∧ cstab = 301 / 100 :=
  ⟨two_h0_eq', sqrt8_lo, sqrt8_bounds.2, cstab_eq⟩

/-- A numerical goal about the bounds of a system. -/
macro "scs_num" : tactic => `(tactic|
  first
  | (simp [funlist, psort, assocD, csAdj, stabB]; done)
  | (simp [funlist, psort, assocD, csAdj, stabB]; linarith)
  | (simp [funlist, psort, assocD, csAdj, stabB]; constructor <;> linarith))

/-- The checks of `isScs_mk` for a system given by `funlist` or `csAdj`. -/
macro "scs_is" F:term : tactic => `(tactic|
  (obtain ⟨hh, h8, h8', hc⟩ := scs_consts
   refine isScs_mk (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ $F ?_ (by decide)
   · first
     | (norm_num; done)
     | (unfold dTame; norm_num)
   · first
     | exact periodic2_funlist _ _ _
     | exact periodic2_csAdj _ _ _
   · first
     | exact periodic2_funlist _ _ _
     | exact periodic2_csAdj _ _ _
     | exact periodic2_stab (periodic2_funlist _ _ _) _ _
     | exact periodic2_stab (periodic2_csAdj _ _ _) _ _
   · first
     | exact funlist_symm _ _ _
     | exact csAdj_symm _ _ _
   · first
     | exact funlist_symm _ _ _
     | exact csAdj_symm _ _ _
     | exact stab_symm (funlist_symm _ _ _) _ _
     | exact stab_symm (csAdj_symm _ _ _) _ _
   · intro i hi j hj
     interval_cases i <;> interval_cases j <;> scs_num
   · intro i hi
     interval_cases i <;> scs_num
   · intro i hi j hj hne
     interval_cases i <;> interval_cases j <;> first | exact absurd rfl hne | scs_num
   · intro h3 i hi
     first
     | (exfalso; omega)
     | (interval_cases i <;> scs_num)
   · intro h3 i hi
     first
     | (exfalso; omega)
     | (interval_cases i <;> scs_num)
   · intro i hi h
     interval_cases i <;> first
       | (simp; done)
       | (exfalso
          rcases h with h | h <;> simp [funlist, psort, assocD, csAdj, stabB] at h <;>
            linarith)))

/-- The bounds of a system, from the bounds `H` of another system and the facts at hand. -/
macro "bb_bash" H:ident : tactic => `(tactic|
  (obtain ⟨hh, h8, h8', hc⟩ := scs_consts
   intro i hi j hj
   have Hij := $H i j
   interval_cases i <;> interval_cases j <;>
     simp [funlist, psort, assocD, csAdj, stabB] at Hij ⊢ <;>
     first
     | done
     | linarith
     | (constructor <;> linarith)))

theorem isScs_3M1 : scs_3M1.IsScs := by
  unfold scs_3M1
  scs_is {0}

theorem isScs_3T1 : scs_3T1.IsScs := by
  unfold scs_3T1
  scs_is {0}

theorem isScs_3T5 : scs_3T5.IsScs := by
  unfold scs_3T5
  scs_is {0}

/-- `BKOSSGE`. -/
theorem BKOSSGE : scsArrow {scs_3M1} {scs_3T1, scs_3T5} := by
  refine arrow_of_cfg ?_ ?_ ?_
  · intro t ht
    simp only [mem_insert_iff, mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    exacts [isScs_3T1, isScs_3T5]
  · intro t ht
    simp only [mem_insert_iff, mem_singleton_iff] at ht
    rcases ht with rfl | rfl <;> exact Scs.basic_mk _ _ _ _
  · intro vv hvv hneg
    unfold scs_3M1 at hvv hneg
    rw [taustar_mk] at hneg
    have H := BBs_dist hvv
    have hd := dist_comm (vv 1) (vv 0)
    by_cases h : dist (vv 0) (vv 1) ≤ s8
    · refine ⟨scs_3T5, Or.inr rfl, vv, ?_, ?_⟩
      · exact BBs_bounds (by norm_num) hvv (periodic2_funlist _ _ _) (periodic2_funlist _ _ _)
          (by bb_bash H)
      · unfold scs_3T5
        rw [taustar_mk]
        linarith
    · have h' := le_of_lt (not_le.1 h)
      refine ⟨scs_3T1, Or.inl rfl, vv, ?_, ?_⟩
      · exact BBs_bounds (by norm_num) hvv (periodic2_funlist _ _ _) (periodic2_funlist _ _ _)
          (by bb_bash H)
      · unfold scs_3T1
        rw [taustar_mk]
        linarith

end Kepler.Sample
