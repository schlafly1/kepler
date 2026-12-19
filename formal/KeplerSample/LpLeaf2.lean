/-
Sample port, stage 37 of `linear_programming_results`: a case of the linear programs that passes
the check `Tame.caseCheck2` is impossible.  The diagonals of the hypotheses are variables.

* `false_of_leafCheckV`: the check for any list of variables with their bounds;
* `diagVars_box`: the bounds of a diagonal;
* `allRows2_hold`, `false_of_caseCheck2`.
-/
import KeplerSample.LpBodyData
import KeplerSample.LpBody2
import KeplerSample.LpRealfp
import KeplerTame.LpLeaf2

namespace Kepler.Sample
open Set Function Real RealFP.LP.F

/-- Rows that hold at values inside the bounds cannot pass the check. -/
theorem false_of_leafCheckV {vs : List Tame.Var} {val : Tame.Var → ℝ}
    (hbox : ∀ v ∈ vs, ((Tame.varBox v).1 : ℝ) ≤ val v ∧ val v ≤ ((Tame.varBox v).2 : ℝ))
    {rs : List Tame.SRow} (hrs : ∀ r ∈ rs, SRow.Holds r val) {m : Std.HashMap Tame.Var ℕ}
    {y : FloatArray} (hy : Tame.leafCheckV vs m rs y = true) : False := by
  unfold Tame.leafCheckV at hy
  rw [Bool.and_eq_true] at hy
  obtain ⟨hok, hchk⟩ := hy
  have hok := rowsOK_spec hok
  unfold Tame.mkLPv at hchk
  refine IntLP.false_of_checkInf_ofRows hchk (lpPoint vs val) ?_ ?_
  · intro j hj
    have hv := hbox _ (List.getElem_mem hj)
    have e : lpPoint vs val j = val vs[j] := by
      unfold lpPoint
      rw [List.getElem?_eq_getElem hj]
    rw [e]
    simpa [hj] using hv
  · intro r hr
    rw [List.mem_toArray, List.mem_map] at hr
    obtain ⟨r, hr, rfl⟩ := hr
    exact toIRow_holds (hok r hr) (hrs r hr)

variable {L : List (List ℕ)} {g : ℕ × ℕ → Space × Space} {h : ℕ → Space} {V : Set Space}
  {E : Set (Set Space)}

/-- The distance of two nodes is between `2` and `5.04`. -/
theorem diagVars_box (hc : lpCond L g h V E) {c : Tame.Case} :
    ∀ v ∈ Tame.diagVars L c, ((Tame.varBox v).1 : ℝ) ≤ lpVal g h V E v ∧
      lpVal g h V E v ≤ ((Tame.varBox v).2 : ℝ) := by
  intro v hv
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
  rw [List.mem_filter] at hp
  have hp := hp.2
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem] at hp
  obtain ⟨⟨⟨hne, h1⟩, h2⟩, -⟩ := hp
  have hsub := hc.1.2.2.2.1
  have v1 := lpCond_elem hc h1
  have v2 := lpCond_elem hc h2
  rw [elemList_eq] at h1 h2
  have hne' : h p.1 ≠ h p.2 := fun e => hne (hc.2.2.2.2.1.injOn h1 h2 e)
  have e : lpVal g h V E (.ye p.1 p.2) = dist (h p.1) (h p.2) := by
    show yeFan (g (p.1, p.2)) = _
    rw [hc.2.2.2.2.2.1]
    rfl
  have l1 : 2 ≤ dist (h p.1) (h p.2) := hc.1.2.2.2.2 _ v1 _ v2 hne'
  have u1 : dist (h p.1) (h p.2) ≤ ynFan (h p.1) + ynFan (h p.2) := dist_le_norm_add_norm _ _
  have u2 := yn_hi hsub v1
  have u3 := yn_hi hsub v2
  rw [e]
  simp only [Tame.varBox]
  push_cast
  constructor <;> linarith

/-- The rows of a case hold when its hypotheses do. -/
theorem allRows2_hold (hc : lpCond L g h V E) (ht : lpTau V E) (cV : contravening V)
    (hmain : lpMainEstimate) (P : Flyspeck.P_lp_ineqs) (K : Flyspeck.P_kcblrqc_ineq_def)
    {c : Tame.Case} (hstd : c.std = true → E = ESTD V)
    (hF : ∀ f ∈ c.hyps, HypHolds (lpVal g h V E) f) :
    ∀ r ∈ Tame.allRows2 L c, SRow.Holds r (lpVal g h V E) := by
  intro r hr
  rcases List.mem_append.1 hr with hr | hr
  · exact headRowsAll_hold hc ht cV r hr
  · rcases List.mem_append.1 hr with hr | hr
    · exact caseRows3_hold hc cV hmain P.i6170936724 P.i5691615370 P.i1085358243 P.i8673686234_a
        P.i8673686234_b P.i8673686234_c hstd hF r hr
    · rcases List.mem_append.1 hr with hr | hr
      · exact rowsBody_hold hc ht (c := Tame.closeCase L c) hstd (closeCase_hold hc cV hF)
          (bodyIneqs_hold P) r hr
      · exact rowsSpecial_hold hc ht hmain P K (c := Tame.closeCase L c) hstd
          (closeCase_hold hc cV hF) r hr

/-- The hypotheses of a case that passes the check cannot all hold at a contravening packing. -/
theorem false_of_caseCheck2 (hc : lpCond L g h V E) (ht : lpTau V E) (cV : contravening V)
    (hmain : lpMainEstimate) (P : Flyspeck.P_lp_ineqs) (K : Flyspeck.P_kcblrqc_ineq_def)
    {c : Tame.Case} (hstd : c.std = true → E = ESTD V)
    (hF : ∀ f ∈ c.hyps, HypHolds (lpVal g h V E) f) {y : FloatArray}
    (hy : Tame.caseCheck2 L c y = true) : False := by
  refine false_of_leafCheckV (vs := Tame.caseVars L c) (val := lpVal g h V E) ?_
    (allRows2_hold hc ht cV hmain P K hstd hF) hy
  intro v hv
  rcases List.mem_append.1 hv with hv | hv
  · exact varBox_holds hc ht cV v hv
  · exact diagVars_box hc v hv

end Kepler.Sample
