/-
Sample port, stage 37 of `linear_programming_results`: the rows `crossdiag` and `yapex_sup_flat`
(`formal_lp/hypermap/ineqs/lp_ineqs_proofs2.vhl`: `crossdiag_list`, `yapex_sup_flat_list`).

* `holds_leI`: a row `Σ a x ≤ β` with `β` in an interval;
* `lpCond_edgeMap`: the edge map of the fan at a dart of the list;
* `rowsCross_hold`, `rowsYapex_hold`, `caseRows3_hold`.
-/
import KeplerSample.LpCase2
import KeplerSample.LpYapex
import KeplerSample.LpCrossdiag
import KeplerTame.LpCase3

namespace Kepler.Sample
open Set Function Real

/-- A row `Σ a x ≤ β`, `lo ≤ β ≤ hi`, holds. -/
theorem holds_leI {a : List (Tame.Var × ℚ)} {lo hi : ℚ} {x : Tame.Var → ℝ} (β : ℝ)
    (h1 : (lo : ℝ) ≤ β) (h2 : β ≤ (hi : ℝ)) (h : linR a x ≤ β) :
    SRow.Holds (Tame.SRow.leI a lo hi) x := by
  refine ⟨_, β, (pt_aux a x).1, h1, h2, ?_⟩
  simp only [Tame.SRow.leI, Bool.false_eq_true, ↓reduceIte]
  rw [(pt_aux a x).2]
  exact h

theorem findEdge_spec {L : List (List ℕ)} {p : ℕ × ℕ} {q : List ℕ × ℕ}
    (hq : q ∈ Tame.findEdge L p) : q.1 ∈ L ∧ Tame.edgeAt q.1 q.2 = p := by
  obtain ⟨l2, hl2, hq⟩ := List.mem_flatMap.1 hq
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hq
  rw [List.mem_filter] at hk
  exact ⟨hl2, beq_iff_eq.1 hk.2⟩

theorem edgeAt_add3 {l : List ℕ} (hlen : l.length = 3) (k : ℕ) :
    Tame.edgeAt l (k + 3) = Tame.edgeAt l k := by
  have e1 : (k + 3) % 3 = k % 3 := by omega
  have e2 : (k + 3 + 1) % 3 = (k + 1) % 3 := by omega
  unfold Tame.edgeAt Tame.ix
  rw [hlen, e1, e2]

variable {L : List (List ℕ)} {g : ℕ × ℕ → Space × Space} {h : ℕ → Space} {V : Set Space}
  {E : Set (Set Space)}

/-- The edge map of the fan at a dart of the list. -/
theorem lpCond_edgeMap (hc : lpCond L g h V E) {x : ℕ × ℕ} (hx : x ∈ Tame.dartList L) :
    (hypermapOfFan V E).edgeMap (g x) = g (x.2, x.1) := by
  rw [dartList_eq] at hx
  have hx' : x ∈ dartsOfList L := hx
  have h1 : x ∈ (hypermapOfList L).dart := by
    rw [(good_elms hc.2.1).1]
    exact hx'
  have h2 := (hc.2.2.2.1.2 x h1).1
  rw [(good_elms hc.2.1).2.1, res_mem hx'] at h2
  exact h2

theorem lpVal_azim (p : ℕ × ℕ) : lpVal g h V E (.azim p.1 p.2) = azimDart V E (g p) := rfl

theorem lpVal_yn (i : ℕ) : lpVal g h V E (.yn i) = ynFan (h i) := rfl

section rows
variable (hc : lpCond L g h V E) {c : Tame.Case} (hstd : c.std = true → E = ESTD V)
  (hF : ∀ f ∈ c.hyps, HypHolds (lpVal g h V E) f) {l : List ℕ} (hl : l ∈ L)
include hc hstd hF hl

/-- `crossdiag`. -/
theorem rowsCross_hold (i : Flyspeck.r_1085358243) :
    ∀ r ∈ Tame.rowsCross L c l, SRow.Holds r (lpVal g h V E) := by
  intro r hr
  have hG := hc.2.2.2.2.2.1
  have s := s8_bounds
  obtain ⟨m, -, hr⟩ := List.mem_flatMap.1 hr
  split at hr
  · rename_i hb1
    simp only [Bool.and_eq_true] at hb1
    obtain ⟨⟨a1, a2⟩, a3⟩ := hb1
    obtain ⟨q, hq, hr⟩ := List.mem_flatMap.1 hr
    obtain ⟨hl2, hq⟩ := findEdge_spec hq
    split at hr
    · rename_i hb2
      simp only [Bool.and_eq_true] at hb2
      obtain ⟨a4, a5⟩ := hb2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr
      have hd := lpCond_dartB hc (lpCond_edgeAt hc hl (m + 1)).1
      have hd2 : g (Tame.edgeAt q.1 (q.2 + 1)) =
          fFan V E ((hypermapOfFan V E).edgeMap (g (Tame.edgeAt l (m + 1)))) := by
        rw [lpCond_edgeMap hc (lpCond_edgeAt hc hl (m + 1)).1, ← hq,
          (lpCond_edgeAt hc hl2 q.2).2.1]
      have hd' : g (Tame.edgeAt l m) = fInvFan V E (g (Tame.edgeAt l (m + 1))) :=
        ((lpCond_edgeAt hc hl m).2.2.1).symm
      have hdiag : yeFan (g (Tame.edgeAt l (m + 1))) ≤
          yeFan ((g (Tame.edgeAt l m)).1, (g (Tame.edgeAt q.1 (q.2 + 1))).2) := by
        have k := yeLeYeB_sound (lpVal_ye_symm hc) hF a4
        rw [lpVal_ye] at k
        have e : lpVal g h V E (.ye (Tame.edgeAt l m).1 (Tame.edgeAt q.1 (q.2 + 1)).2) =
            yeFan ((g (Tame.edgeAt l m)).1, (g (Tame.edgeAt q.1 (q.2 + 1))).2) := by
          show yeFan (g ((Tame.edgeAt l m).1, (Tame.edgeAt q.1 (q.2 + 1)).2)) = _
          rw [hG, hG (Tame.edgeAt l m), hG (Tame.edgeAt q.1 (q.2 + 1))]
        rw [e] at k
        exact k
      have lo : Flyspeck.sqrt8 ≤ yeFan (g (Tame.edgeAt l (m + 1))) := by
        have k := yeGeS8B_sound (lpVal_ye_symm hc) hF a1
        rwa [lpVal_ye] at k
      have hi : yeFan (g (Tame.edgeAt l (m + 1))) ≤ 3 := by
        have k := yeLeB_sound (lpVal_ye_symm hc) hF a2
        rw [lpVal_ye] at k
        push_cast at k
        exact k
      have b5 : y5Fan V E (g (Tame.edgeAt l (m + 1))) ≤ 252 / 100 := by
        show yeFan (fInvFan V E (g (Tame.edgeAt l (m + 1)))) ≤ 252 / 100
        rw [← hd']
        exact eLe252_sound hc hstd hF hl a3
      have b6 : y6Fan (g (Tame.edgeAt q.1 (q.2 + 1))) ≤ 252 / 100 :=
        eLe252_sound hc hstd hF hl2 a5
      have key := crossdiag_fan i hc.1 hd hd2 hd' hdiag lo hi b5 b6
      have t1 : y1Fan (g (Tame.edgeAt l (m + 1))) = ynFan (h (Tame.edgeAt l (m + 1)).1) := by
        rw [hG (Tame.edgeAt l (m + 1))]
        rfl
      have t2 : y2Fan (g (Tame.edgeAt q.1 (q.2 + 1))) =
          ynFan (h (Tame.edgeAt q.1 (q.2 + 1)).2) := by
        rw [hG (Tame.edgeAt q.1 (q.2 + 1))]
        rfl
      have t3 : y3Fan V E (g (Tame.edgeAt l (m + 1))) = ynFan (h (Tame.edgeAt l m).1) := by
        show ‖(fInvFan V E (g (Tame.edgeAt l (m + 1)))).1‖ = _
        rw [← hd', hG (Tame.edgeAt l m)]
        rfl
      have t5 : y5Fan V E (g (Tame.edgeAt l (m + 1))) = yeFan (g (Tame.edgeAt l m)) := by
        show yeFan (fInvFan V E (g (Tame.edgeAt l (m + 1)))) = _
        rw [← hd']
      have t4 : y4Fan V E (g (Tame.edgeAt l m)) = yeFan (g (Tame.edgeAt l (m + 1))) := by
        show yeFan (fFan V E (g (Tame.edgeAt l m))) = _
        rw [(lpCond_edgeAt hc hl m).2.1]
      have t6 : y6Fan (g (Tame.edgeAt q.1 (q.2 + 1))) = yeFan (g (Tame.edgeAt q.1 (q.2 + 1))) :=
        rfl
      rw [t1, t2, t3, t5, t4, t6] at key
      apply holds_leI (((Tame.crossK : ℚ) : ℝ) + Flyspeck.sqrt8)
      · push_cast
        linarith
      · push_cast
        linarith
      · simp only [linR_cons, linR_nil, lpVal_ye, lpVal_azim, lpVal_yn]
        unfold Tame.crossK
        push_cast
        linarith
    · simp at hr
  · simp at hr

/-- `yapex_sup_flat`. -/
theorem rowsYapex_hold (i1 : Flyspeck.r_6170936724) (ia : Flyspeck.r_8673686234_a)
    (ib : Flyspeck.r_8673686234_b) (ic : Flyspeck.r_8673686234_c) :
    ∀ r ∈ Tame.rowsYapex L c l, SRow.Holds r (lpVal g h V E) := by
  intro r hr
  have hG := hc.2.2.2.2.2.1
  have s := s8_bounds
  unfold Tame.rowsYapex at hr
  split at hr
  · rename_i hlen
    obtain ⟨m, -, hr⟩ := List.mem_flatMap.1 hr
    split at hr
    · rename_i hb1
      simp only [Bool.and_eq_true] at hb1
      obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := hb1
      obtain ⟨q, hq, hr⟩ := List.mem_flatMap.1 hr
      obtain ⟨hl2, hq⟩ := findEdge_spec hq
      split at hr
      · rename_i hb2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb2
        obtain ⟨⟨⟨hlen2, a5⟩, a6⟩, a7⟩ := hb2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        subst hr
        have hd := lpCond_dartB hc (lpCond_edgeAt hc hl (m + 1)).1
        have f1 : fFan V E (g (Tame.edgeAt l (m + 1))) = g (Tame.edgeAt l (m + 2)) :=
          (lpCond_edgeAt hc hl (m + 1)).2.1
        have j1 : fInvFan V E (g (Tame.edgeAt l (m + 1))) = g (Tame.edgeAt l m) :=
          (lpCond_edgeAt hc hl m).2.2.1
        have j2 : fInvFan V E (g (Tame.edgeAt q.1 (q.2 + 3))) = g (Tame.edgeAt q.1 (q.2 + 2)) :=
          (lpCond_edgeAt hc hl2 (q.2 + 2)).2.2.1
        have j3 : fInvFan V E (g (Tame.edgeAt q.1 (q.2 + 2))) = g (Tame.edgeAt q.1 (q.2 + 1)) :=
          (lpCond_edgeAt hc hl2 (q.2 + 1)).2.2.1
        have hd2 : g (Tame.edgeAt q.1 (q.2 + 2)) = fInvFan V E
            ((hypermapOfFan V E).edgeMap (fFan V E (g (Tame.edgeAt l (m + 1))))) := by
          rw [f1, lpCond_edgeMap hc (lpCond_edgeAt hc hl (m + 2)).1, ← hq,
            ← edgeAt_add3 hlen2 q.2, j2]
        have h3 := (lpCond_edgeAt hc hl (m + 1)).2.2.2.trans hlen
        have h3' := (lpCond_edgeAt hc hl2 (q.2 + 2)).2.2.2.trans hlen2
        have b6 : y6Fan (g (Tame.edgeAt l (m + 1))) ≤ 252 / 100 :=
          eLe252_sound hc hstd hF hl a4
        have b5 : y5Fan V E (g (Tame.edgeAt l (m + 1))) ≤ 252 / 100 := by
          show yeFan (fInvFan V E (g (Tame.edgeAt l (m + 1)))) ≤ 252 / 100
          rw [j1]
          exact eLe252_sound hc hstd hF hl a3
        have c6 : y6Fan (g (Tame.edgeAt q.1 (q.2 + 2))) ≤ 252 / 100 :=
          eLe252_sound hc hstd hF hl2 a6
        have c5 : y5Fan V E (g (Tame.edgeAt q.1 (q.2 + 2))) ≤ 252 / 100 := by
          show yeFan (fInvFan V E (g (Tame.edgeAt q.1 (q.2 + 2)))) ≤ 252 / 100
          rw [j3]
          exact eLe252_sound hc hstd hF hl2 a5
        have t4 : y4Fan V E (g (Tame.edgeAt l (m + 1))) = yeFan (g (Tame.edgeAt l (m + 2))) := by
          show yeFan (fFan V E (g (Tame.edgeAt l (m + 1)))) = _
          rw [f1]
        have hdiag : y4Fan V E (g (Tame.edgeAt l (m + 1))) ≤
            yeFan ((g (Tame.edgeAt l (m + 1))).1, (g (Tame.edgeAt q.1 (q.2 + 2))).1) := by
          have k := yeLeYeB_sound (lpVal_ye_symm hc) hF a7
          rw [lpVal_ye] at k
          have e : lpVal g h V E
              (.ye (Tame.edgeAt l (m + 1)).1 (Tame.edgeAt q.1 (q.2 + 2)).1) =
              yeFan ((g (Tame.edgeAt l (m + 1))).1, (g (Tame.edgeAt q.1 (q.2 + 2))).1) := by
            show yeFan (g ((Tame.edgeAt l (m + 1)).1, (Tame.edgeAt q.1 (q.2 + 2)).1)) = _
            rw [hG, hG (Tame.edgeAt l (m + 1)), hG (Tame.edgeAt q.1 (q.2 + 2))]
          rw [e] at k
          rw [t4]
          exact k
        have lo : Flyspeck.sqrt8 ≤ y4Fan V E (g (Tame.edgeAt l (m + 1))) := by
          have k := yeGeS8B_sound (lpVal_ye_symm hc) hF a1
          rw [lpVal_ye] at k
          rwa [t4]
        have hi : y4Fan V E (g (Tame.edgeAt l (m + 1))) ≤ 3 := by
          have k := yeLeB_sound (lpVal_ye_symm hc) hF a2
          rw [lpVal_ye] at k
          push_cast at k
          rwa [t4]
        have key := yapex_sup_flat_fan i1 ia ib ic hc.1 hd hd2 h3 h3' b6 b5 c6 c5 hdiag lo hi
        have t5 : y5Fan V E (g (Tame.edgeAt l (m + 1))) = yeFan (g (Tame.edgeAt l m)) := by
          show yeFan (fInvFan V E (g (Tame.edgeAt l (m + 1)))) = _
          rw [j1]
        have t6 : y6Fan (g (Tame.edgeAt l (m + 1))) = yeFan (g (Tame.edgeAt l (m + 1))) := rfl
        have u5 : y5Fan V E (g (Tame.edgeAt q.1 (q.2 + 2))) =
            yeFan (g (Tame.edgeAt q.1 (q.2 + 1))) := by
          show yeFan (fInvFan V E (g (Tame.edgeAt q.1 (q.2 + 2)))) = _
          rw [j3]
        have u6 : y6Fan (g (Tame.edgeAt q.1 (q.2 + 2))) =
            yeFan (g (Tame.edgeAt q.1 (q.2 + 2))) := rfl
        rw [t4, t5, t6, u5, u6] at key
        apply holds_leI (-(799 / 100) + 11 / 4 * Flyspeck.sqrt8)
        · push_cast
          linarith
        · push_cast
          linarith
        · simp only [linR_cons, linR_nil, lpVal_ye]
          push_cast
          linarith
      · simp at hr
    · simp at hr
  · simp at hr

end rows

/-- All the rows that depend on the case hold when its hypotheses do. -/
theorem caseRows3_hold (hc : lpCond L g h V E) (cV : contravening V) (hmain : lpMainEstimate)
    (i2 : Flyspeck.r_6170936724) (i3 : Flyspeck.r_5691615370) (ix : Flyspeck.r_1085358243)
    (ia : Flyspeck.r_8673686234_a) (ib : Flyspeck.r_8673686234_b)
    (ic : Flyspeck.r_8673686234_c) {c : Tame.Case} (hstd : c.std = true → E = ESTD V)
    (hF : ∀ f ∈ c.hyps, HypHolds (lpVal g h V E) f) :
    ∀ r ∈ Tame.caseRows3 L c, SRow.Holds r (lpVal g h V E) := by
  intro r hr
  have hF' := closeCase_hold hc cV hF
  rcases List.mem_append.1 hr with hr | hr
  · exact caseRows2_hold hc cV hmain i2 i3 hstd hF r hr
  · obtain ⟨l, hl, hr⟩ := List.mem_flatMap.1 hr
    rcases List.mem_append.1 hr with hr | hr
    · exact rowsCross_hold hc (c := Tame.closeCase L c) hstd hF' hl ix r hr
    · exact rowsYapex_hold hc (c := Tame.closeCase L c) hstd hF' hl i2 ia ib ic r hr

end Kepler.Sample
