/-
Sample port, stage 39 of `linear_programming_results`: the special body inequalities
(`formal_lp/hypermap/ineqs/lp_body_ineqs.hl`: `special_list`).

* `apexRow_hold`: a row at a dart from an inequality of the fan;
* `rowsApex_hold`: `ineq71` ... `ineq74`, `ineq104`, `ineq105`, `ineq106`;
* `rowsQuad_hold`: `ineq118`, `ineq119`, `ineq120`;
* `rowsSpecial_hold`.
-/
import KeplerSample.LpBody
import KeplerSample.LpApex
import KeplerSample.LpIneq104
import KeplerSample.LpMain
import KeplerSample.LpMain3
import KeplerSample.QuadA
import KeplerSample.QuadRev
import KeplerTame.LpBody2

namespace Kepler.Sample
open Set Function Real

variable {L : List (List ℕ)} {g : ℕ × ℕ → Space × Space} {h : ℕ → Space} {V : Set Space}
  {E : Set (Set Space)}

/-- The lengths at the dart `edgeAt l (m + 1)`. -/
theorem apex_ys (hc : lpCond L g h V E) {l : List ℕ} (hl : l ∈ L) (m : ℕ) :
    y1Fan (g (Tame.edgeAt l (m + 1))) = lpVal g h V E (.yn (Tame.ix l (m + 1))) ∧
      y2Fan (g (Tame.edgeAt l (m + 1))) = lpVal g h V E (.yn (Tame.ix l (m + 2))) ∧
      y3Fan V E (g (Tame.edgeAt l (m + 1))) = lpVal g h V E (.yn (Tame.ix l m)) ∧
      y5Fan V E (g (Tame.edgeAt l (m + 1))) = yeFan (g (Tame.edgeAt l m)) ∧
      y6Fan (g (Tame.edgeAt l (m + 1))) = yeFan (g (Tame.edgeAt l (m + 1))) := by
  have hG := hc.2.2.2.2.2.1
  have j1 : fInvFan V E (g (Tame.edgeAt l (m + 1))) = g (Tame.edgeAt l m) :=
    (lpCond_edgeAt hc hl m).2.2.1
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · rw [hG (Tame.edgeAt l (m + 1))]
    rfl
  · rw [hG (Tame.edgeAt l (m + 1))]
    rfl
  · show ‖(fInvFan V E (g (Tame.edgeAt l (m + 1)))).1‖ = _
    rw [j1, hG (Tame.edgeAt l m)]
    rfl
  · show yeFan (fInvFan V E (g (Tame.edgeAt l (m + 1)))) = _
    rw [j1]

/-- A row at a dart from an inequality of the fan. -/
theorem apexRow_hold (hc : lpCond L g h V E) {l : List ℕ} (hl : l ∈ L) (m : ℕ)
    {c1 c2 c3 c5 c6 k0 k1 : ℚ}
    (key : (k0 : ℝ) + (k1 : ℝ) * Flyspeck.sqrt8 ≤ azimDart V E (g (Tame.edgeAt l (m + 1))) +
      (c1 : ℝ) * y1Fan (g (Tame.edgeAt l (m + 1))) + (c2 : ℝ) * y2Fan (g (Tame.edgeAt l (m + 1))) +
      (c3 : ℝ) * y3Fan V E (g (Tame.edgeAt l (m + 1))) +
      (c5 : ℝ) * y5Fan V E (g (Tame.edgeAt l (m + 1))) +
      (c6 : ℝ) * y6Fan (g (Tame.edgeAt l (m + 1)))) :
    SRow.Holds (Tame.apexRow l m c1 c2 c3 c5 c6 k0 k1) (lpVal g h V E) := by
  obtain ⟨t1, t2, t3, t5, t6⟩ := apex_ys hc hl m
  rw [t1, t2, t3, t5, t6] at key
  have s := s8_scale k1
  unfold Tame.apexRow
  apply holds_leI (-(k0 : ℝ) - (k1 : ℝ) * Flyspeck.sqrt8)
  · rw [Rat.cast_sub, Rat.cast_neg]
    linarith [s.2]
  · rw [Rat.cast_sub, Rat.cast_neg]
    linarith [s.1]
  · simp only [linR_cons, linR_nil, lpVal_ye, lpVal_azim]
    push_cast
    linarith

section rows
variable (hc : lpCond L g h V E) {c : Tame.Case} (hstd : c.std = true → E = ESTD V)
  (hF : ∀ f ∈ c.hyps, HypHolds (lpVal g h V E) f) {l : List ℕ} (hl : l ∈ L)
include hc hstd hF hl

/-- `ineq71` ... `ineq74`, `ineq104`, `ineq105`, `ineq106`. -/
theorem rowsApex_hold (P : Flyspeck.P_lp_ineqs) :
    ∀ r ∈ Tame.rowsApex c l, SRow.Holds r (lpVal g h V E) := by
  intro r hr
  obtain ⟨m, -, hr⟩ := List.mem_flatMap.1 hr
  have hfan := hc.1
  have hd := lpCond_dartB hc (lpCond_edgeAt hc hl (m + 1)).1
  have hn := (lpCond_edgeAt hc hl (m + 1)).2.2.2
  obtain ⟨-, -, -, t5, t6⟩ := apex_ys hc hl m
  have t4 := y4'_edgeAt hc hl m
  simp only [List.mem_append] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr
  · split at hr
    · rename_i hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      obtain ⟨⟨a1, a2⟩, a3⟩ := hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr
      refine apexRow_hold hc hl m ?_
      have key := ineq71 P.i181212899_5 hfan hd (by rw [hn]; exact a1)
        (by rw [t5]; exact eMid_sound hc hF a2) (by rw [t6]; exact eLe252_sound hc hstd hF hl a3)
      unfold Tame.k71
      push_cast
      linarith
    · simp at hr
  · split at hr
    · rename_i hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      obtain ⟨⟨a1, a2⟩, a3⟩ := hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr
      refine apexRow_hold hc hl m ?_
      have key := ineq72 P.i181212899_4 hfan hd (by rw [hn]; exact a1)
        (by rw [t6]; exact eMid_sound hc hF a3) (by rw [t5]; exact eLe252_sound hc hstd hF hl a2)
      unfold Tame.k71
      push_cast
      linarith
    · simp at hr
  · split at hr
    · rename_i hb
      simp only [Bool.and_eq_true] at hb
      obtain ⟨⟨a1, a2⟩, a3⟩ := hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr
      refine apexRow_hold hc hl m ?_
      have key := ineq73 P.i181212899_3 hfan hd (by rw [t4]; exact dGeS8_sound hc hF a1)
        (by rw [t5]; exact eMid_sound hc hF a2) (by rw [t6]; exact eLe252_sound hc hstd hF hl a3)
      unfold Tame.k71
      push_cast
      linarith
    · simp at hr
  · split at hr
    · rename_i hb
      simp only [Bool.and_eq_true] at hb
      obtain ⟨⟨a1, a2⟩, a3⟩ := hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr
      refine apexRow_hold hc hl m ?_
      have key := ineq74 P.i181212899_2 hfan hd (by rw [t4]; exact dGeS8_sound hc hF a1)
        (by rw [t6]; exact eMid_sound hc hF a3) (by rw [t5]; exact eLe252_sound hc hstd hF hl a2)
      unfold Tame.k71
      push_cast
      linarith
    · simp at hr
  · split at hr
    · rename_i hb
      simp only [Bool.and_eq_true] at hb
      obtain ⟨⟨a1, a2⟩, a3⟩ := hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr
      refine apexRow_hold hc hl m ?_
      have key := ineq104 P.i9995621667 hfan hd (by rw [t4]; exact dGe3_sound hc hF a1)
        (by rw [t5]; exact eLe252_sound hc hstd hF hl a2)
        (by rw [t6]; exact eLe252_sound hc hstd hF hl a3)
      push_cast
      linarith
    · simp at hr
  · split at hr
    · rename_i hb
      simp only [Bool.and_eq_true] at hb
      obtain ⟨⟨a1, a2⟩, a3⟩ := hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr
      refine apexRow_hold hc hl m ?_
      have key := ineq105 P.i9414951439 hfan hd (by rw [t4]; exact dGeS8_sound hc hF a1)
        (by rw [t5]; exact eLe252_sound hc hstd hF hl a2)
        (by rw [t6]; exact eLe252_sound hc hstd hF hl a3)
      push_cast
      linarith
    · simp at hr
  · split at hr
    · rename_i hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      obtain ⟨⟨a1, a2⟩, a3⟩ := hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr
      refine apexRow_hold hc hl m ?_
      have key := ineq106 P.i3020140039 hfan hd (by rw [hn]; exact a1)
        (by rw [t5]; exact eLe252_sound hc hstd hF hl a2)
        (by rw [t6]; exact eLe252_sound hc hstd hF hl a3)
      push_cast
      linarith
    · simp at hr

/-- `ineq118`, `ineq119`, `ineq120`. -/
theorem rowsQuad_hold (ht : lpTau V E) (hmain : lpMainEstimate) (P : Flyspeck.P_lp_ineqs)
    (K : Flyspeck.P_kcblrqc_ineq_def) :
    ∀ r ∈ Tame.rowsQuad c l, SRow.Holds r (lpVal g h V E) := by
  intro r hr
  unfold Tame.rowsQuad at hr
  split at hr
  · rename_i hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨⟨⟨⟨hlen, e2⟩, e3⟩, e4⟩, e5⟩ := hb
    have hfan := hc.1
    have e6 : Tame.edgeAt l 6 = Tame.edgeAt l 2 := by
      unfold Tame.edgeAt Tame.ix
      rw [hlen]
    have e7 : Tame.edgeAt l 7 = Tame.edgeAt l 3 := by
      unfold Tame.edgeAt Tame.ix
      rw [hlen]
    have e8 : Tame.edgeAt l 8 = Tame.edgeAt l 4 := by
      unfold Tame.edgeAt Tame.ix
      rw [hlen]
    have e9 : Tame.edgeAt l 9 = Tame.edgeAt l 5 := by
      unfold Tame.edgeAt Tame.ix
      rw [hlen]
    -- the four edges at the dart `edgeAt l (m + 4)`
    have hb : ∀ m, m < 4 → y5Fan V E (g (Tame.edgeAt l (m + 4))) ≤ 252 / 100 ∧
        y6Fan (g (Tame.edgeAt l (m + 4))) ≤ 252 / 100 ∧
        y8Fan V E (g (Tame.edgeAt l (m + 4))) ≤ 252 / 100 ∧
        y9Fan V E (g (Tame.edgeAt l (m + 4))) ≤ 252 / 100 := by
      intro m hm
      have j1 : fInvFan V E (g (Tame.edgeAt l (m + 4))) = g (Tame.edgeAt l (m + 3)) :=
        (lpCond_edgeAt hc hl (m + 3)).2.2.1
      have j2 : fInvFan V E (g (Tame.edgeAt l (m + 3))) = g (Tame.edgeAt l (m + 2)) :=
        (lpCond_edgeAt hc hl (m + 2)).2.2.1
      have f1 : fFan V E (g (Tame.edgeAt l (m + 4))) = g (Tame.edgeAt l (m + 5)) :=
        (lpCond_edgeAt hc hl (m + 4)).2.1
      have q2 := eLe252_sound hc hstd hF hl e2
      have q3 := eLe252_sound hc hstd hF hl e3
      have q4 := eLe252_sound hc hstd hF hl e4
      have q5 := eLe252_sound hc hstd hF hl e5
      have a : ∀ k, k < 8 → yeFan (g (Tame.edgeAt l (k + 2))) ≤ 252 / 100 := by
        intro k hk
        interval_cases k
        · exact q2
        · exact q3
        · exact q4
        · exact q5
        · rw [e6]; exact q2
        · rw [e7]; exact q3
        · rw [e8]; exact q4
        · rw [e9]; exact q5
      refine ⟨?_, ?_, ?_, ?_⟩
      · show yeFan (fInvFan V E (g (Tame.edgeAt l (m + 4)))) ≤ 252 / 100
        rw [j1]
        exact a (m + 1) (by omega)
      · exact a (m + 2) (by omega)
      · show yeFan (fInvFan V E (fInvFan V E (g (Tame.edgeAt l (m + 4))))) ≤ 252 / 100
        rw [j1, j2]
        exact a m (by omega)
      · show yeFan (fFan V E (g (Tame.edgeAt l (m + 4)))) ≤ 252 / 100
        rw [f1]
        exact a (m + 3) (by omega)
    rcases List.mem_append.1 hr with hr | hr
    · split at hr
      · rename_i hdg
        rw [Bool.and_eq_true] at hdg
        obtain ⟨b5, b6, b8, b9⟩ := hb 0 (by norm_num)
        have hd := lpCond_dartB hc (lpCond_edgeAt hc hl 4).1
        have h4 := (lpCond_edgeAt hc hl 4).2.2.2.trans hlen
        have f1 : fFan V E (g (Tame.edgeAt l 4)) = g (Tame.edgeAt l 5) :=
          (lpCond_edgeAt hc hl 4).2.1
        have c1 : 3 ≤ y4'Fan V E (g (Tame.edgeAt l 4)) := by
          rw [y4'_edgeAt hc hl 3]
          exact dGe3_sound hc hF hdg.1
        have c2 : 3 ≤ y4'Fan V E (fFan V E (g (Tame.edgeAt l 4))) := by
          rw [f1, y4'_edgeAt hc hl 4]
          exact dGe3_sound hc hF hdg.2
        have key := ineq_tau4_diag3 hmain.2.2.2.2.2 hfan hd h4 b5 b6 b8 b9 c1 c2
        exact tauRow_hold hc hl (m := 4) (by push_cast; linarith) r hr
      · simp at hr
    · obtain ⟨m, hm, hr⟩ := List.mem_flatMap.1 hr
      rw [List.mem_range] at hm
      obtain ⟨b5, b6, b8, b9⟩ := hb m hm
      have hd := lpCond_dartB hc (lpCond_edgeAt hc hl (m + 4)).1
      have h4 := (lpCond_edgeAt hc hl (m + 4)).2.2.2.trans hlen
      have hface : (hypermapOfFan V E).face (g (Tame.edgeAt l 0)) =
          (hypermapOfFan V E).face (g (Tame.edgeAt l (m + 4))) := by
        match l, hl, hlen with
        | a :: b :: t, hl, _ =>
          rw [lpCond_face_edgeAt hc hl 0, lpCond_face_edgeAt hc hl (m + 4)]
      have k119 := ineq119 (quad_3862621143_revised K) P.i3862621143_side hmain.1 hfan ht hd h4
        b5 b6 b8 b9
      have k120 := ineq120 (quad_4240815464_a K) P.i3287695934 hmain.1 hfan ht hd h4
        b5 b6 b8 b9
      rw [← hface] at k119 k120
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · apply holds_le
        simp only [linR_cons, linR_nil, lpVal_azim]
        show _ ≤ _
        simp only [lpVal]
        push_cast
        linarith
      · apply holds_le
        simp only [linR_cons, linR_nil, lpVal_azim]
        simp only [lpVal]
        push_cast
        linarith
  · simp at hr

end rows

/-- The rows of the special body inequalities hold. -/
theorem rowsSpecial_hold (hc : lpCond L g h V E) (ht : lpTau V E) (hmain : lpMainEstimate)
    (P : Flyspeck.P_lp_ineqs) (K : Flyspeck.P_kcblrqc_ineq_def) {c : Tame.Case}
    (hstd : c.std = true → E = ESTD V) (hF : ∀ f ∈ c.hyps, HypHolds (lpVal g h V E) f) :
    ∀ r ∈ Tame.rowsSpecial L c, SRow.Holds r (lpVal g h V E) := by
  intro r hr
  obtain ⟨l, hl, hr⟩ := List.mem_flatMap.1 hr
  rcases List.mem_append.1 hr with hr | hr
  · exact rowsApex_hold hc hstd hF hl P r hr
  · exact rowsQuad_hold hc hstd hF hl ht hmain P K r hr

end Kepler.Sample
