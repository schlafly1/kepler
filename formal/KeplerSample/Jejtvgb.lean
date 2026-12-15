/-
Sample port: `JEJTVGB` (`local/JEJTVGB.hl`), the case breakdown of the main estimate.

`JEJTVGB_case_breakdown`: no initial system has a minimizer, given

* `ScsArrows`: the 23 reductions of one system to others (the lemmas named in the fields);
* `ScsTerminals` (`OCBICBY`): the 14 terminal systems have no minimizer;
* `LFLACKU`: the initial triangle `scs_3I1` has no minimizer.

`lpMainEstimate_of_breakdown`: with `EAPGLE_concl` (if no initial system has a minimizer, the
main estimate holds; `local/AYQJTMD.hl`), the main estimate `lpMainEstimate` follows.

None of the four hypotheses is proved here.  In Flyspeck each is proved from the record
`main_nonlinear_terminal_v11` of the nonlinear inequalities, except `EAPGLE`, which needs none.
-/
import KeplerSample.Scs

namespace Kepler.Sample
open Set Function

/-- `scs_arrow_sing_empty`. -/
theorem scsArrow_sing_empty (s : Scs) : scsArrow {s} ∅ ↔ s.MMs = ∅ := by
  unfold scsArrow
  simp

/-- `SCS_ARROW_TRANS_SING`. -/
theorem scsArrow_trans_sing {a : Scs} {S : Set Scs} (h : scsArrow {a} S)
    (hS : ∀ x ∈ S, scsArrow {x} ∅) : scsArrow {a} ∅ := by
  rw [scsArrow_sing_empty]
  rcases h.2 with h1 | ⟨x, hx, hne⟩
  · exact h1 a rfl
  · exact absurd ((scsArrow_sing_empty x).1 (hS x hx)) hne

/-- The reductions of the proof of `JEJTVGB`, each with the name of its lemma in Flyspeck. -/
structure ScsArrows : Prop where
  OEHDBEN : scsArrow {scs_6I1} {scs_6T1, scs_5M1, scs_4M2, scs_3M1}
  OTMTOTJ1 : scsArrow {scs_5I1} {scsStabDiag scs_5I1 0 2, scs_5M2}
  OTMTOTJ2 : scsArrow {scs_5I2} {scsStabDiag scs_5I2 0 2, scs_5M2}
  OTMTOTJ3 : scsArrow {scs_5I3}
    {scsStabDiag scs_5M1 0 2, scsStabDiag scs_5M1 0 3, scsStabDiag scs_5M1 2 4, scs_5M2}
  OTMTOTJ4 : scsArrow {scs_5M1}
    {scsStabDiag scs_5M1 0 2, scsStabDiag scs_5M1 0 3, scsStabDiag scs_5M1 2 4, scs_5M2}
  HIJQAHA : scsArrow {scs_5M2}
    {scs_5T1, scsStabDiag scs_5I2 0 2, scsStabDiag scs_5M1 0 2, scsStabDiag scs_5M1 0 3,
      scsStabDiag scs_5M1 2 4, scs_4M6, scs_4M7, scs_4M8, scs_3T1, scs_3T4}
  CNICGSF1 : scsArrow {scsStabDiag scs_5I1 0 2} {scs_3M1, scs_4M2}
  CNICGSF2 : scsArrow {scsStabDiag scs_5I2 0 2} {scs_3T1, scs_4M3}
  CNICGSF3 : scsArrow {scsStabDiag scs_5M1 0 2} {scs_3T4, scs_4M2}
  CNICGSF4 : scsArrow {scsStabDiag scs_5M1 0 3} {scs_4M4, scs_3M1}
  CNICGSF5 : scsArrow {scsStabDiag scs_5M1 2 4} {scs_3M1, scs_4M5}
  FYSSVEV : scsArrow {scs_4I1} {scs_4I2, scsStabDiag scs_4I1 0 2}
  ARDBZYE : scsArrow {scs_4I2} {scs_4T1, scs_4T2}
  AUEAHEH : scsArrow {scsStabDiag scs_4I1 0 2} {scs_3M1}
  VQFYMZY : scsArrow {scs_4I3} {scs_4M6, scs_4T4}
  BNAWVNH : scsArrow {scs_4M2} {scs_4M6, scs_3M1, scs_3T4}
  RAWZDIB : scsArrow {scs_4M3} {scs_4M6, scs_3T1, scs_3T6}
  MFKLVDK : scsArrow {scs_4M4} {scs_4M7, scs_3T3, scs_3M1, scs_3T4}
  RYPDIXT : scsArrow {scs_4M5} {scs_4M8, scs_3T4}
  NWDGKXH : scsArrow {scs_4M6} {scs_4T3, scs_4T5}
  YOBIMPP : scsArrow {scs_4M7} {scs_4M6, scs_3T3, scs_3M1, scs_3T4}
  MIQMCSN : scsArrow {scs_4M8} {scs_4M6, scs_3T7, scs_3T4}
  BKOSSGE : scsArrow {scs_3M1} {scs_3T1, scs_3T5}

/-- The conclusion of `OCBICBY`: the terminal systems have no minimizer. -/
structure ScsTerminals : Prop where
  t6T1 : scsArrow {scs_6T1} ∅
  t5T1 : scsArrow {scs_5T1} ∅
  t4T1 : scsArrow {scs_4T1} ∅
  t4T2 : scsArrow {scs_4T2} ∅
  t4T3 : scsArrow {scs_4T3} ∅
  t4T4 : scsArrow {scs_4T4} ∅
  t4T5 : scsArrow {scs_4T5} ∅
  t3T1 : scsArrow {scs_3T1} ∅
  t3T2 : scsArrow {scs_3T2} ∅
  t3T3 : scsArrow {scs_3T3} ∅
  t3T4 : scsArrow {scs_3T4} ∅
  t3T5 : scsArrow {scs_3T5} ∅
  t3T6 : scsArrow {scs_3T6} ∅
  t3T7 : scsArrow {scs_3T7} ∅

/-- The conclusion of `LFLACKU`. -/
def LFLACKU_concl : Prop := scsArrow {scs_3I1} ∅

/-- `EAPGLE_concl`. -/
def EAPGLE_concl : Prop := (∀ s ∈ sInitList, s.MMs = ∅) → lpMainEstimate

/-- Every system of a finite set that is written out is one that has no minimizer. -/
local macro "arrow_cases" : tactic =>
  `(tactic| (intro x hx
             simp only [mem_insert_iff, mem_singleton_iff] at hx
             (try casesm* _ ∨ _) <;> subst_vars <;> assumption))

/-- `JEJTVGB_case_breakdown`: no initial system has a minimizer. -/
theorem JEJTVGB_case_breakdown (A : ScsArrows) (T : ScsTerminals) (h3 : LFLACKU_concl) :
    ∀ s ∈ sInitList, s.MMs = ∅ := by
  obtain ⟨t6T1, t5T1, t4T1, t4T2, t4T3, t4T4, t4T5, t3T1, t3T2, t3T3, t3T4, t3T5, t3T6, t3T7⟩ := T
  have h3M1 : scsArrow {scs_3M1} ∅ := scsArrow_trans_sing A.BKOSSGE (by arrow_cases)
  have h4M6 : scsArrow {scs_4M6} ∅ := scsArrow_trans_sing A.NWDGKXH (by arrow_cases)
  have h4M7 : scsArrow {scs_4M7} ∅ := scsArrow_trans_sing A.YOBIMPP (by arrow_cases)
  have h4M8 : scsArrow {scs_4M8} ∅ := scsArrow_trans_sing A.MIQMCSN (by arrow_cases)
  have h4M5 : scsArrow {scs_4M5} ∅ := scsArrow_trans_sing A.RYPDIXT (by arrow_cases)
  have h4M4 : scsArrow {scs_4M4} ∅ := scsArrow_trans_sing A.MFKLVDK (by arrow_cases)
  have h4M3 : scsArrow {scs_4M3} ∅ := scsArrow_trans_sing A.RAWZDIB (by arrow_cases)
  have h4M2 : scsArrow {scs_4M2} ∅ := scsArrow_trans_sing A.BNAWVNH (by arrow_cases)
  have h4I3 : scsArrow {scs_4I3} ∅ := scsArrow_trans_sing A.VQFYMZY (by arrow_cases)
  have h4I1d : scsArrow {scsStabDiag scs_4I1 0 2} ∅ :=
    scsArrow_trans_sing A.AUEAHEH (by arrow_cases)
  have h4I2 : scsArrow {scs_4I2} ∅ := scsArrow_trans_sing A.ARDBZYE (by arrow_cases)
  have h4I1 : scsArrow {scs_4I1} ∅ := scsArrow_trans_sing A.FYSSVEV (by arrow_cases)
  have h5M1c : scsArrow {scsStabDiag scs_5M1 2 4} ∅ :=
    scsArrow_trans_sing A.CNICGSF5 (by arrow_cases)
  have h5M1b : scsArrow {scsStabDiag scs_5M1 0 3} ∅ :=
    scsArrow_trans_sing A.CNICGSF4 (by arrow_cases)
  have h5M1a : scsArrow {scsStabDiag scs_5M1 0 2} ∅ :=
    scsArrow_trans_sing A.CNICGSF3 (by arrow_cases)
  have h5I2d : scsArrow {scsStabDiag scs_5I2 0 2} ∅ :=
    scsArrow_trans_sing A.CNICGSF2 (by arrow_cases)
  have h5I1d : scsArrow {scsStabDiag scs_5I1 0 2} ∅ :=
    scsArrow_trans_sing A.CNICGSF1 (by arrow_cases)
  have h5M2 : scsArrow {scs_5M2} ∅ := scsArrow_trans_sing A.HIJQAHA (by arrow_cases)
  have h5M1 : scsArrow {scs_5M1} ∅ := scsArrow_trans_sing A.OTMTOTJ4 (by arrow_cases)
  have h5I3 : scsArrow {scs_5I3} ∅ := scsArrow_trans_sing A.OTMTOTJ3 (by arrow_cases)
  have h5I2 : scsArrow {scs_5I2} ∅ := scsArrow_trans_sing A.OTMTOTJ2 (by arrow_cases)
  have h5I1 : scsArrow {scs_5I1} ∅ := scsArrow_trans_sing A.OTMTOTJ1 (by arrow_cases)
  have h6I1 : scsArrow {scs_6I1} ∅ := scsArrow_trans_sing A.OEHDBEN (by arrow_cases)
  have h3I1 : scsArrow {scs_3I1} ∅ := h3
  intro s hs
  rw [← scsArrow_sing_empty]
  simp only [sInitList, List.mem_cons, List.not_mem_nil, or_false] at hs
  casesm* _ ∨ _ <;> subst_vars <;> assumption

/-- The main estimate, from the case breakdown. -/
theorem lpMainEstimate_of_breakdown (hE : EAPGLE_concl) (A : ScsArrows) (T : ScsTerminals)
    (h3 : LFLACKU_concl) : lpMainEstimate :=
  hE (JEJTVGB_case_breakdown A T h3)

end Kepler.Sample
