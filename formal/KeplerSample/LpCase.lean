/-
Sample port, stage 36 of `linear_programming_results`: the cases of the linear programs and the
rows that depend on the case (`formal_lp/hypermap/ineqs/lp_head_ineqs.hl`, `prove_flyspeck_lp.hl`).

* `s8_bounds`, `rho218_bounds`: rational enclosures of `sqrt8` and `rho218`;
* `HypHolds val f`: the hypothesis `f` of a case holds at the values `val`;
* `hyp_or_neg`: a hypothesis or its opposite holds (the node and edge splits);
* `hyp_row_holds`: the row of a hypothesis that holds;
* `ynLeB_sound`, `ynGeB_sound`, `yeLeB_sound`: the bounds read from the hypotheses;
* `rowsStd_hold`, `rowsRHB218_hold`, `rowTauStd_hold`, `caseRows_hold`: the rows of a case hold.
-/
import KeplerSample.LpConst
import KeplerSample.LpMain2
import KeplerTame.LpCase

namespace Kepler.Sample
open Set Function Real

/-! ### The constants -/

/-- `2.8284271 ≤ sqrt8 ≤ 2.8284272`. -/
theorem s8_bounds : ((Tame.s8Lo : ℚ) : ℝ) ≤ Flyspeck.sqrt8 ∧
    Flyspeck.sqrt8 ≤ ((Tame.s8Hi : ℚ) : ℝ) := by
  unfold Flyspeck.sqrt8 Flyspeck.hsqrt Tame.s8Lo Tame.s8Hi
  simp only [show (0 : ℝ) ≤ 8 by norm_num, ↓reduceIte]
  push_cast
  exact ⟨(Real.le_sqrt' (by norm_num)).2 (by norm_num),
    Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩⟩

theorem rho218_eq : rho218 = 1 + 9 / 26 * (sol0 / π) := by
  unfold rho218
  ring

/-- The enclosure of `rho218`. -/
theorem rho218_bounds : ((Tame.r218Lo : ℚ) : ℝ) ≤ rho218 ∧ rho218 ≤ ((Tame.r218Hi : ℚ) : ℝ) := by
  have c := c1_bounds
  rw [rho218_eq]
  unfold Tame.r218Lo Tame.r218Hi
  push_cast
  constructor <;> linarith

theorem dTame_cast {n : ℕ} (h4 : 4 ≤ n) (h6 : n ≤ 6) : dTame n = ((Tame.dTameQ n : ℚ) : ℝ) := by
  interval_cases n <;> simp [dTame, Tame.dTameQ] <;> norm_num

/-! ### Hypotheses -/

/-- The hypothesis `f` holds at the values `val`. -/
def HypHolds (val : Tame.Var → ℝ) : Tame.Hyp → Prop
  | .ynLe i q => val (.yn i) ≤ (q : ℝ)
  | .ynGe i q => (q : ℝ) ≤ val (.yn i)
  | .yeLe a b q => val (.ye a b) ≤ (q : ℝ)
  | .yeGe a b q => (q : ℝ) ≤ val (.ye a b)
  | .yeLeS8 a b => val (.ye a b) ≤ Flyspeck.sqrt8
  | .yeGeS8 a b => Flyspeck.sqrt8 ≤ val (.ye a b)
  | .perLe a b c q => val (.ye a b) + val (.ye b c) + val (.ye c a) ≤ (q : ℝ)
  | .perGe a b c q => (q : ℝ) ≤ val (.ye a b) + val (.ye b c) + val (.ye c a)
  | .yeLeYe a b c d => val (.ye a b) ≤ val (.ye c d)

/-- A hypothesis or its opposite holds. -/
theorem hyp_or_neg (val : Tame.Var → ℝ) (f : Tame.Hyp) :
    HypHolds val f ∨ HypHolds val f.neg := by
  cases f <;> exact le_total _ _

/-- The row of a hypothesis that holds. -/
theorem hyp_row_holds {val : Tame.Var → ℝ} {f : Tame.Hyp} (hf : HypHolds val f) :
    SRow.Holds f.row val := by
  have s := s8_bounds
  cases f <;> simp only [HypHolds] at hf <;> apply holds_le <;>
    simp only [linR_cons, linR_nil] <;> push_cast <;> linarith

theorem ynLeB_sound {val : Tame.Var → ℝ} {F : List Tame.Hyp} (hF : ∀ f ∈ F, HypHolds val f)
    {i : ℕ} {q : ℚ} (hb : Tame.ynLeB F i q = true) : val (.yn i) ≤ (q : ℝ) := by
  unfold Tame.ynLeB at hb
  obtain ⟨f, hf, hb⟩ := List.any_eq_true.1 hb
  have h1 := hF f hf
  cases f <;> simp at hb
  obtain ⟨rfl, hq⟩ := hb
  have hq' : ((_ : ℚ) : ℝ) ≤ (q : ℝ) := Rat.cast_le.2 hq
  exact le_trans h1 hq'

theorem ynGeB_sound {val : Tame.Var → ℝ} {F : List Tame.Hyp} (hF : ∀ f ∈ F, HypHolds val f)
    {i : ℕ} {q : ℚ} (hb : Tame.ynGeB F i q = true) : (q : ℝ) ≤ val (.yn i) := by
  unfold Tame.ynGeB at hb
  obtain ⟨f, hf, hb⟩ := List.any_eq_true.1 hb
  have h1 := hF f hf
  cases f <;> simp at hb
  obtain ⟨rfl, hq⟩ := hb
  have hq' : (q : ℝ) ≤ ((_ : ℚ) : ℝ) := Rat.cast_le.2 hq
  exact le_trans hq' h1

theorem sameEdge_spec {a b a' b' : ℕ} (h : Tame.sameEdge a b a' b' = true) :
    (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a) := by
  simpa [Tame.sameEdge] using h

theorem yeLeB_sound {val : Tame.Var → ℝ} (hsym : ∀ a b, val (.ye a b) = val (.ye b a))
    {F : List Tame.Hyp} (hF : ∀ f ∈ F, HypHolds val f) {a b : ℕ} {q : ℚ}
    (hb : Tame.yeLeB F a b q = true) : val (.ye a b) ≤ (q : ℝ) := by
  have s := s8_bounds
  unfold Tame.yeLeB at hb
  obtain ⟨f, hf, hb⟩ := List.any_eq_true.1 hb
  have h1 := hF f hf
  cases f with
  | yeLe a' b' q' =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    have hq' : (q' : ℝ) ≤ (q : ℝ) := Rat.cast_le.2 hb.2
    have h1 : val (.ye a' b') ≤ (q' : ℝ) := h1
    rcases sameEdge_spec hb.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_trans h1 hq'
    · rw [hsym]
      exact le_trans h1 hq'
  | yeLeS8 a' b' =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    have hq' : ((Tame.s8Hi : ℚ) : ℝ) ≤ (q : ℝ) := Rat.cast_le.2 hb.2
    have h1 : val (.ye a' b') ≤ Flyspeck.sqrt8 := h1
    rcases sameEdge_spec hb.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · linarith
    · rw [hsym]
      linarith
  | _ => simp at hb

/-! ### The rows of a case -/

variable {L : List (List ℕ)} {g : ℕ × ℕ → Space × Space} {h : ℕ → Space} {V : Set Space}
  {E : Set (Set Space)}

theorem lpVal_ye_symm (hc : lpCond L g h V E) (a b : ℕ) :
    lpVal g h V E (.ye a b) = lpVal g h V E (.ye b a) := by
  show yeFan (g (a, b)) = yeFan (g (b, a))
  rw [hc.2.2.2.2.2.1, hc.2.2.2.2.2.1]
  exact dist_comm _ _

/-- The face of the fan at the first dart of a face of the list. -/
theorem lpCond_face_eq (hc : lpCond L g h V E) {a b : ℕ} {t : List ℕ} (hl : a :: b :: t ∈ L) :
    (hypermapOfFan V E).face (g (a, b)) = g '' {d | d ∈ Tame.facePairs (a :: b :: t)} := by
  have hg := hc.2.1
  have hd : (a, b) ∈ dartsOfList L := by
    rw [← pr_zero_cons a b t]
    exact pr_mem hg hl 0
  have hdH : (a, b) ∈ (hypermapOfList L).dart := by
    rw [(good_elms hg).1]
    exact hd
  have hiso : (hypermapOfList L).IsoMap (hypermapOfFan V E) g := hc.2.2.2.1
  have hface : (hypermapOfList L).face (a, b) = faceDarts (a :: b :: t) := by
    rw [← pr_zero_cons a b t]
    exact face_orbit hg hl 0
  rw [Hypermap.face_iso hiso hdH, hface, facePairs_eq]
  rfl

theorem facePairs_dart {l : List ℕ} (hl : l ∈ L) {d : ℕ × ℕ} (hd : d ∈ Tame.facePairs l) :
    d ∈ Tame.dartList L := by
  unfold Tame.dartList
  exact List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨l, hl, rfl⟩, hd⟩

/-- `ye_hi`, `yy10` for the standard fan. -/
theorem rowsStd_hold (hc : lpCond L g h V E) {c : Tame.Case} (hstd : c.std = true → E = ESTD V) :
    ∀ r ∈ Tame.rowsStd L c, SRow.Holds r (lpVal g h V E) := by
  intro r hr
  unfold Tame.rowsStd at hr
  split at hr
  · rename_i hs
    have e := hstd hs
    subst e
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hr
    have h1 := ye_hi_std hc.1 (lpCond_dartB hc hd)
    apply holds_le
    simp only [linR_cons, linR_nil, lpVal]
    push_cast
    linarith
  · simp at hr

/-- A dart of the graph is at most `2.52` long when the case says so. -/
theorem edgeLe252_sound (hc : lpCond L g h V E) {c : Tame.Case}
    (hstd : c.std = true → E = ESTD V) (hF : ∀ f ∈ c.hyps, HypHolds (lpVal g h V E) f)
    {d : ℕ × ℕ} (hd : d ∈ Tame.dartList L) (hb : Tame.edgeLe252 c d = true) :
    yeFan (g d) ≤ 252 / 100 := by
  unfold Tame.edgeLe252 at hb
  rcases Bool.or_eq_true_iff.1 hb with hs | hb
  · have e := hstd hs
    subst e
    exact ye_hi_std hc.1 (lpCond_dartB hc hd)
  · have h1 := yeLeB_sound (lpVal_ye_symm hc) hF hb
    have h2 : lpVal g h V E (.ye d.1 d.2) = yeFan (g d) := rfl
    rw [h2] at h1
    push_cast at h1
    exact h1

/-- `RHBLO`, `RHBHI`. -/
theorem rowsRHB218_hold (hc : lpCond L g h V E) {c : Tame.Case}
    (hF : ∀ f ∈ c.hyps, HypHolds (lpVal g h V E) f) :
    ∀ r ∈ Tame.rowsRHB218 L c, SRow.Holds r (lpVal g h V E) := by
  intro r hr
  obtain ⟨d, hd, hr⟩ := List.mem_flatMap.1 hr
  have hD := lpCond_dartB hc hd
  have hlp := hc.1
  have e1 : (g d).1 = h d.1 := by
    rw [hc.2.2.2.2.2.1]
  have b := rho218_bounds
  rcases List.mem_append.1 hr with hr | hr
  · split at hr
    · rename_i hb
      have h1 : ynFan (h d.1) ≤ ((218 / 100 : ℚ) : ℝ) := ynLeB_sound hF hb
      push_cast at h1
      rw [← e1] at h1
      have h2 := RHBLO hlp hD h1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr
      refine holds_of [(Tame.Var.rhazim d.1 d.2, 1), (Tame.Var.azim d.1 d.2, -rho218)] 0
        (enclC_cons (by norm_num) (by norm_num) (enclC_cons ?_ ?_ enclC_nil)) ?_ ?_ ?_
      · push_cast
        linarith
      · push_cast
        linarith
      · show ((0 : ℚ) : ℝ) ≤ 0
        norm_num
      · show (0 : ℝ) ≤ ((0 : ℚ) : ℝ)
        norm_num
      · simp only [Bool.false_eq_true, ↓reduceIte, linC_cons, linC_nil, lpVal]
        linarith
    · simp at hr
  · split at hr
    · rename_i hb
      have h1 : ((218 / 100 : ℚ) : ℝ) ≤ ynFan (h d.1) := ynGeB_sound hF hb
      push_cast at h1
      rw [← e1] at h1
      have h2 := RHBHI hlp hD h1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr
      refine holds_of [(Tame.Var.azim d.1 d.2, rho218), (Tame.Var.rhazim d.1 d.2, -1)] 0
        (enclC_cons b.1 b.2 (enclC_cons (by norm_num) (by norm_num) enclC_nil)) ?_ ?_ ?_
      · show ((0 : ℚ) : ℝ) ≤ 0
        norm_num
      · show (0 : ℝ) ≤ ((0 : ℚ) : ℝ)
        norm_num
      · simp only [Bool.false_eq_true, ↓reduceIte, linC_cons, linC_nil, lpVal]
        linarith
    · simp at hr

/-- `tau4`, `tau5`, `tau6`. -/
theorem rowTauStd_hold (hc : lpCond L g h V E) (hmain : lpMainEstimate) {c : Tame.Case}
    (hstd : c.std = true → E = ESTD V) (hF : ∀ f ∈ c.hyps, HypHolds (lpVal g h V E) f)
    {l : List ℕ} (hl : l ∈ L) :
    ∀ r ∈ Tame.rowTauStd c l, SRow.Holds r (lpVal g h V E) := by
  intro r hr
  match l, hl, hr with
  | [], _, hr => simp [Tame.rowTauStd] at hr
  | [_], _, hr => simp [Tame.rowTauStd] at hr
  | a :: b :: t, hl, hr =>
    simp only [Tame.rowTauStd] at hr
    split at hr
    · rename_i hb
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hb
      obtain ⟨⟨h4, h6⟩, hall⟩ := hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr
      obtain ⟨hd, -, hcard, -⟩ := lpCond_face_sum hc hl (azimDart V E)
      have hD := lpCond_dart hc hd
      have hedge : ∀ p ∈ (hypermapOfFan V E).face (g (a, b)), yeFan p ≤ 252 / 100 := by
        intro p hp
        rw [lpCond_face_eq hc hl] at hp
        obtain ⟨d, hd', rfl⟩ := hp
        exact edgeLe252_sound hc hstd hF (facePairs_dart hl hd') (hall d hd')
      have key := ineq_tau_std hmain.1 hc.1 hD (by rw [hcard]; exact h4) (by rw [hcard]; exact h6)
        hedge
      rw [hcard, dTame_cast h4 h6] at key
      have h1 : tauVEF V E ((hypermapOfFan V E).face (g (a, b))) ≤
          tauFan V E ((hypermapOfFan V E).face (g (a, b))) := le_abs_self _
      apply holds_le
      simp only [linR_cons, linR_nil, lpVal]
      push_cast
      linarith
    · simp at hr

/-- The rows of a case hold when its hypotheses do. -/
theorem caseRows_hold (hc : lpCond L g h V E) (hmain : lpMainEstimate) {c : Tame.Case}
    (hstd : c.std = true → E = ESTD V) (hF : ∀ f ∈ c.hyps, HypHolds (lpVal g h V E) f) :
    ∀ r ∈ Tame.caseRows L c, SRow.Holds r (lpVal g h V E) := by
  intro r hr
  simp only [Tame.caseRows, List.mem_append] at hr
  rcases hr with ((hr | hr) | hr) | hr
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hr
    exact hyp_row_holds (hF f hf)
  · exact rowsStd_hold hc hstd r hr
  · exact rowsRHB218_hold hc hF r hr
  · obtain ⟨l, hl, hr⟩ := List.mem_flatMap.1 hr
    exact rowTauStd_hold hc hmain hstd hF hl r hr

end Kepler.Sample
