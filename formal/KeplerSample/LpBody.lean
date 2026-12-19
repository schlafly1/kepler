/-
Sample port, stage 38 of `linear_programming_results`: the body inequalities at the darts of a
triangle (`formal_lp/hypermap/ineqs/lp_body_ineqs.hl`: `gen_body_ineq_ths`).

* `BHolds b`: the inequality `b` of real numbers;
* `BHolds.sym`: the exchange of `y2`, `y3` and of `y5`, `y6`;
* `rowB_hold`, `rowsBody_hold`: the rows hold at the packing.
-/
import KeplerSample.LpCase3
import KeplerSample.LpTri
import KeplerSample.LpQuad
import KeplerSample.LpQuadTau
import KeplerTame.LpBody

namespace Kepler.Sample
open Set Function Real

/-- The value of a bound. -/
noncomputable def bdV : Tame.Bd → ℝ
  | .q r => (r : ℝ)
  | .s8 => Flyspeck.sqrt8

/-- The value of a function. -/
noncomputable def fnV : Tame.Fn → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
  | .dih, y1, y2, y3, y4, y5, y6 => Flyspeck.dih_y y1 y2 y3 y4 y5 y6
  | .dih2, y1, y2, y3, y4, y5, y6 => Flyspeck.dih2_y y1 y2 y3 y4 y5 y6
  | .dih3, y1, y2, y3, y4, y5, y6 => Flyspeck.dih3_y y1 y2 y3 y4 y5 y6
  | .rhz, y1, y2, y3, y4, y5, y6 => Flyspeck.rhazim y1 y2 y3 y4 y5 y6
  | .rhz2, y1, y2, y3, y4, y5, y6 => Flyspeck.rhazim2 y1 y2 y3 y4 y5 y6
  | .rhz3, y1, y2, y3, y4, y5, y6 => Flyspeck.rhazim3 y1 y2 y3 y4 y5 y6
  | .sol, y1, y2, y3, y4, y5, y6 => Flyspeck.sol_y y1 y2 y3 y4 y5 y6
  | .tau, y1, y2, y3, y4, y5, y6 => Flyspeck.taum y1 y2 y3 y4 y5 y6

/-- The sum of the functions. -/
noncomputable def fnSum : List (Tame.Fn × ℚ) → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
  | [], _, _, _, _, _, _ => 0
  | p :: t, y1, y2, y3, y4, y5, y6 =>
    (p.2 : ℝ) * fnV p.1 y1 y2 y3 y4 y5 y6 + fnSum t y1 y2 y3 y4 y5 y6

/-- The condition on the perimeter. -/
def perC : Option ℚ → ℝ → Prop
  | none, _ => True
  | some q, s => (q : ℝ) ≤ s

/-- The inequality `b` of real numbers. -/
def BHolds (b : Tame.BIneq) : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, bdV b.l1 ≤ y1 → y1 ≤ bdV b.h1 → bdV b.l2 ≤ y2 → y2 ≤ bdV b.h2 →
    bdV b.l3 ≤ y3 → y3 ≤ bdV b.h3 → bdV b.l4 ≤ y4 → y4 ≤ bdV b.h4 → bdV b.l5 ≤ y5 →
    y5 ≤ bdV b.h5 → bdV b.l6 ≤ y6 → y6 ≤ bdV b.h6 → perC b.per (y4 + y5 + y6) →
    (b.k0 : ℝ) + (b.k1 : ℝ) * Flyspeck.sqrt8 ≤ fnSum b.fs y1 y2 y3 y4 y5 y6 +
      (b.a1 : ℝ) * y1 + (b.a2 : ℝ) * y2 + (b.a3 : ℝ) * y3 + (b.a4 : ℝ) * y4 + (b.a5 : ℝ) * y5 +
      (b.a6 : ℝ) * y6

theorem all_nil {p : Tame.BIneq → Prop} : ∀ b ∈ ([] : List Tame.BIneq), p b :=
  fun _ hb => nomatch hb

theorem all_cons {p : Tame.BIneq → Prop} {a : Tame.BIneq} {l : List Tame.BIneq} (h1 : p a)
    (h2 : ∀ b ∈ l, p b) : ∀ b ∈ a :: l, p b :=
  List.forall_mem_cons.2 ⟨h1, h2⟩

theorem fnV_sym (f : Tame.Fn) (y1 y2 y3 y4 y5 y6 : ℝ) :
    fnV f.sym y1 y2 y3 y4 y5 y6 = fnV f y1 y3 y2 y4 y6 y5 := by
  cases f
  · exact (dih_y_sym y1 y2 y3 y4 y5 y6).symm
  · rfl
  · rfl
  · show Flyspeck.rho y1 * Flyspeck.dih_y y1 y2 y3 y4 y5 y6 =
      Flyspeck.rho y1 * Flyspeck.dih_y y1 y3 y2 y4 y6 y5
    rw [dih_y_sym]
  · show Flyspeck.rho y3 * Flyspeck.dih_y y3 y1 y2 y6 y4 y5 =
      Flyspeck.rho y3 * Flyspeck.dih_y y3 y2 y1 y6 y5 y4
    rw [dih_y_sym]
  · show Flyspeck.rho y2 * Flyspeck.dih_y y2 y3 y1 y5 y6 y4 =
      Flyspeck.rho y2 * Flyspeck.dih_y y2 y1 y3 y5 y4 y6
    rw [dih_y_sym]
  · exact sol_y_sym_reflect y1 y2 y3 y4 y5 y6
  · exact taum_sym_reflect y1 y2 y3 y4 y5 y6

theorem fnSum_sym (fs : List (Tame.Fn × ℚ)) (y1 y2 y3 y4 y5 y6 : ℝ) :
    fnSum (fs.map fun p => (p.1.sym, p.2)) y1 y2 y3 y4 y5 y6 = fnSum fs y1 y3 y2 y4 y6 y5 := by
  induction fs with
  | nil => rfl
  | cons p t ih =>
    simp only [List.map_cons, fnSum]
    rw [ih, fnV_sym]

/-- The exchange of `y2`, `y3` and of `y5`, `y6`. -/
theorem BHolds.sym {b : Tame.BIneq} (hb : BHolds b) : BHolds b.sym := by
  intro y1 y2 y3 y4 y5 y6 l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 hp
  have hp' : perC b.per (y4 + y6 + y5) := by
    rw [show y4 + y6 + y5 = y4 + y5 + y6 by ring]
    exact hp
  have k := hb y1 y3 y2 y4 y6 y5 l1 h1 l3 h3 l2 h2 l4 h4 l6 h6 l5 h5 hp'
  show (b.k0 : ℝ) + (b.k1 : ℝ) * Flyspeck.sqrt8 ≤
    fnSum (b.fs.map fun p => (p.1.sym, p.2)) y1 y2 y3 y4 y5 y6 +
      (b.a1 : ℝ) * y1 + (b.a3 : ℝ) * y2 + (b.a2 : ℝ) * y3 + (b.a4 : ℝ) * y4 + (b.a6 : ℝ) * y5 +
      (b.a5 : ℝ) * y6
  rw [fnSum_sym]
  linarith

/-- `k * sqrt 8` between the two bounds. -/
theorem s8_scale (k : ℚ) : ((min (k * Tame.s8Lo) (k * Tame.s8Hi) : ℚ) : ℝ) ≤
    (k : ℝ) * Flyspeck.sqrt8 ∧
    (k : ℝ) * Flyspeck.sqrt8 ≤ ((max (k * Tame.s8Lo) (k * Tame.s8Hi) : ℚ) : ℝ) := by
  have s := s8_bounds
  rw [Rat.cast_min, Rat.cast_max]
  push_cast
  rcases le_total 0 (k : ℝ) with hk | hk
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left s.1 hk),
      (mul_le_mul_of_nonneg_left s.2 hk).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left s.2 hk),
      (mul_le_mul_of_nonpos_left s.1 hk).trans (le_max_left _ _)⟩

/-- The functions in the linear form of a row. -/
theorem linR_fs {val : Tame.Var → ℝ} {l : List ℕ} {m : ℕ} {y1 y2 y3 y4 y5 y6 : ℝ}
    (hfn : ∀ f, val (Tame.fnVar l m f) = fnV f y1 y2 y3 y4 y5 y6) (fs : List (Tame.Fn × ℚ)) :
    linR (fs.map fun p => (Tame.fnVar l m p.1, -p.2)) val = -fnSum fs y1 y2 y3 y4 y5 y6 := by
  induction fs with
  | nil => simp [linR, fnSum]
  | cons p t ih =>
    simp only [List.map_cons, linR_cons, fnSum, hfn]
    rw [ih]
    push_cast
    ring

variable {L : List (List ℕ)} {g : ℕ × ℕ → Space × Space} {h : ℕ → Space} {V : Set Space}
  {E : Set (Set Space)}

section bounds
variable {val : Tame.Var → ℝ} {F : List Tame.Hyp}

theorem ynLoB_sound (hF : ∀ f ∈ F, HypHolds val f) {i : ℕ} (h2 : 2 ≤ val (.yn i)) {b : Tame.Bd}
    (hb : Tame.ynLoB F i b = true) : bdV b ≤ val (.yn i) := by
  cases b with
  | q r =>
    simp only [Tame.ynLoB, Bool.or_eq_true, decide_eq_true_eq] at hb
    rcases hb with hb | hb
    · have : (r : ℝ) ≤ ((2 : ℚ) : ℝ) := Rat.cast_le.2 hb
      push_cast at this
      exact this.trans h2
    · exact ynGeB_sound hF hb
  | s8 => simp [Tame.ynLoB] at hb

theorem ynHiB_sound (hF : ∀ f ∈ F, HypHolds val f) {i : ℕ} (h2 : val (.yn i) ≤ 252 / 100)
    {b : Tame.Bd} (hb : Tame.ynHiB F i b = true) : val (.yn i) ≤ bdV b := by
  cases b with
  | q r =>
    simp only [Tame.ynHiB, Bool.or_eq_true, decide_eq_true_eq] at hb
    rcases hb with hb | hb
    · have : ((252 / 100 : ℚ) : ℝ) ≤ (r : ℝ) := Rat.cast_le.2 hb
      push_cast at this
      exact h2.trans this
    · exact ynLeB_sound hF hb
  | s8 =>
    have s := s8_bounds
    unfold Tame.s8Lo at s
    show _ ≤ Flyspeck.sqrt8
    push_cast at s
    linarith

theorem yeLoB_sound (hsym : ∀ a b, val (.ye a b) = val (.ye b a)) (hF : ∀ f ∈ F, HypHolds val f)
    {p : ℕ × ℕ} (h2 : 2 ≤ val (.ye p.1 p.2)) {b : Tame.Bd} (hb : Tame.yeLoB F p b = true) :
    bdV b ≤ val (.ye p.1 p.2) := by
  cases b with
  | q r =>
    simp only [Tame.yeLoB, Bool.or_eq_true, decide_eq_true_eq] at hb
    rcases hb with hb | hb
    · have : (r : ℝ) ≤ ((2 : ℚ) : ℝ) := Rat.cast_le.2 hb
      push_cast at this
      exact this.trans h2
    · exact yeGeB_sound hsym hF hb
  | s8 => exact yeGeS8B_sound hsym hF hb

end bounds

theorem yeHiB_sound (hc : lpCond L g h V E) {c : Tame.Case} (hstd : c.std = true → E = ESTD V)
    (hF : ∀ f ∈ c.hyps, HypHolds (lpVal g h V E) f) {l : List ℕ} (hl : l ∈ L) {m : ℕ}
    {b : Tame.Bd} (hb : Tame.yeHiB c l m b = true) : yeFan (g (Tame.edgeAt l m)) ≤ bdV b := by
  cases b with
  | q r =>
    simp only [Tame.yeHiB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb
    rcases hb with hb | hb
    · have : ((252 / 100 : ℚ) : ℝ) ≤ (r : ℝ) := Rat.cast_le.2 hb.1
      push_cast at this
      exact (eLe252_sound hc hstd hF hl hb.2).trans this
    · have k := yeLeB_sound (lpVal_ye_symm hc) hF hb
      rwa [lpVal_ye] at k
  | s8 =>
    simp only [Tame.yeHiB, Bool.or_eq_true] at hb
    rcases hb with hb | hb
    · have s := s8_bounds
      unfold Tame.s8Lo at s
      have k := eLe252_sound hc hstd hF hl hb
      show _ ≤ Flyspeck.sqrt8
      push_cast at s
      linarith
    · have k := yeLeS8B_sound (lpVal_ye_symm hc) hF hb
      rwa [lpVal_ye] at k

/-- The row of a body inequality at a dart of a triangle holds. -/
theorem rowB_hold (hc : lpCond L g h V E) (ht : lpTau V E) {c : Tame.Case}
    (hstd : c.std = true → E = ESTD V) (hF : ∀ f ∈ c.hyps, HypHolds (lpVal g h V E) f)
    {l : List ℕ} (hl : l ∈ L) (hlen : l.length = 3) (m : ℕ) {b : Tame.BIneq} (hb : BHolds b) :
    ∀ r ∈ Tame.rowB c l m b, SRow.Holds r (lpVal g h V E) := by
  intro r hr
  have hG := hc.2.2.2.2.2.1
  unfold Tame.rowB at hr
  split at hr
  · rename_i hdom
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    simp only [Tame.domB, Bool.and_eq_true] at hdom
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨d1, d2⟩, d3⟩, d4⟩, d5⟩, d6⟩, d7⟩, d8⟩, d9⟩, d10⟩, d11⟩, d12⟩, d13⟩ := hdom
    have hfan := hc.1
    have m0 := (lpCond_edgeAt hc hl m).1
    have m1 := (lpCond_edgeAt hc hl (m + 1)).1
    have m2 := (lpCond_edgeAt hc hl (m + 2)).1
    have hd := lpCond_dartB hc m0
    have hd1 := lpCond_dartB hc m1
    have hd2 := lpCond_dartB hc m2
    have h3 : ((hypermapOfFan V E).face (g (Tame.edgeAt l m))).ncard = 3 :=
      (lpCond_edgeAt hc hl m).2.2.2.trans hlen
    have f1 : fFan V E (g (Tame.edgeAt l m)) = g (Tame.edgeAt l (m + 1)) :=
      (lpCond_edgeAt hc hl m).2.1
    have j1 : fInvFan V E (g (Tame.edgeAt l m)) = g (Tame.edgeAt l (m + 2)) := by
      have k := (lpCond_edgeAt hc hl (m + 2)).2.2.1
      rwa [edgeAt_add3 hlen] at k
    -- the lengths
    have t1 : y1Fan (g (Tame.edgeAt l m)) = lpVal g h V E (.yn (Tame.ix l m)) := by
      rw [hG (Tame.edgeAt l m)]
      rfl
    have t2 : y2Fan (g (Tame.edgeAt l m)) = lpVal g h V E (.yn (Tame.ix l (m + 1))) := by
      rw [hG (Tame.edgeAt l m)]
      rfl
    have t3 : y3Fan V E (g (Tame.edgeAt l m)) = lpVal g h V E (.yn (Tame.ix l (m + 2))) := by
      show ‖(fInvFan V E (g (Tame.edgeAt l m))).1‖ = _
      rw [j1, hG (Tame.edgeAt l (m + 2))]
      rfl
    have t4 : y4Fan V E (g (Tame.edgeAt l m)) = yeFan (g (Tame.edgeAt l (m + 1))) := by
      show yeFan (fFan V E (g (Tame.edgeAt l m))) = _
      rw [f1]
    have t5 : y5Fan V E (g (Tame.edgeAt l m)) = yeFan (g (Tame.edgeAt l (m + 2))) := by
      show yeFan (fInvFan V E (g (Tame.edgeAt l m))) = _
      rw [j1]
    have t6 : y6Fan (g (Tame.edgeAt l m)) = yeFan (g (Tame.edgeAt l m)) := rfl
    -- the bounds
    have q1 := y1_lo hfan hd
    have q1' := y1_hi hfan hd
    have q2 := y2_lo hfan hd
    have q2' := y2_hi hfan hd
    have q3 := y3_lo hfan hd
    have q3' := y3_hi hfan hd
    have q4 := y4_lo hfan hd
    have q5 := y5_lo hfan hd
    have q6 := y6_lo hfan hd
    rw [t1] at q1 q1'
    rw [t2] at q2 q2'
    rw [t3] at q3 q3'
    rw [t4] at q4
    rw [t5] at q5
    rw [t6] at q6
    have c1 := ynLoB_sound hF q1 d1
    have c1' := ynHiB_sound hF q1' d2
    have c2 := ynLoB_sound hF q2 d3
    have c2' := ynHiB_sound hF q2' d4
    have c3 := ynLoB_sound hF q3 d5
    have c3' := ynHiB_sound hF q3' d6
    have c4 := yeLoB_sound (lpVal_ye_symm hc) hF (p := Tame.edgeAt l (m + 1)) q4 d7
    have c4' := yeHiB_sound hc hstd hF hl d8
    have c5 := yeLoB_sound (lpVal_ye_symm hc) hF (p := Tame.edgeAt l (m + 2)) q5 d9
    have c5' := yeHiB_sound hc hstd hF hl d10
    have c6 := yeLoB_sound (lpVal_ye_symm hc) hF (p := Tame.edgeAt l m) q6 d11
    have c6' := yeHiB_sound hc hstd hF hl d12
    rw [lpVal_ye] at c4 c5 c6
    rw [← t1] at c1 c1'
    rw [← t2] at c2 c2'
    rw [← t3] at c3 c3'
    rw [← t4] at c4 c4'
    rw [← t5] at c5 c5'
    have cp : perC b.per (y4Fan V E (g (Tame.edgeAt l m)) + y5Fan V E (g (Tame.edgeAt l m)) +
        y6Fan (g (Tame.edgeAt l m))) := by
      cases hp : b.per with
      | none => trivial
      | some q =>
        rw [hp] at d13
        have k := perGeB_sound hF d13
        have e3 : Tame.ix l (m + 3) = Tame.ix l m := congrArg Prod.fst (edgeAt_add3 hlen m)
        have e : (Tame.ix l (m + 2), Tame.ix l m) = Tame.edgeAt l (m + 2) := by
          unfold Tame.edgeAt
          rw [show m + 2 + 1 = m + 3 from rfl, e3]
        change (q : ℝ) ≤ yeFan (g (Tame.edgeAt l m)) + yeFan (g (Tame.edgeAt l (m + 1))) +
          yeFan (g (Tame.ix l (m + 2), Tame.ix l m)) at k
        rw [e] at k
        show (q : ℝ) ≤ _
        rw [t4, t5, t6]
        linarith
    have key := hb _ _ _ _ _ _ c1 c1' c2 c2' c3 c3' c4 c4' c5 c5' c6 c6' cp
    -- the functions
    have hface : (hypermapOfFan V E).face (g (Tame.edgeAt l 0)) =
        (hypermapOfFan V E).face (g (Tame.edgeAt l m)) := by
      obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 hlen
      rw [lpCond_face_edgeAt hc hl 0, lpCond_face_edgeAt hc hl m]
    have hfn : ∀ f, lpVal g h V E (Tame.fnVar l m f) = fnV f (y1Fan (g (Tame.edgeAt l m)))
        (y2Fan (g (Tame.edgeAt l m))) (y3Fan V E (g (Tame.edgeAt l m)))
        (y4Fan V E (g (Tame.edgeAt l m))) (y5Fan V E (g (Tame.edgeAt l m)))
        (y6Fan (g (Tame.edgeAt l m))) := by
      intro f
      cases f
      · exact dart3_azim_fan_eq_dih_y hfan hd h3
      · show azimDart V E (g (Tame.edgeAt l (m + 1))) = _
        rw [← f1]
        exact dart3_azim2_fan_eq_dih2_y hfan hd h3
      · show azimDart V E (g (Tame.edgeAt l (m + 2))) = _
        rw [← j1]
        exact dart3_azim3_fan_eq_dih3_y hfan hd h3
      · exact dart3_rhazim_fan_eq_rhazim hfan hd h3
      · show rhazimFan V E (g (Tame.edgeAt l (m + 1))) = _
        rw [← f1]
        exact dart3_rhazim2_fan_eq_rhazim2 hfan hd h3
      · show rhazimFan V E (g (Tame.edgeAt l (m + 2))) = _
        rw [← j1]
        exact dart3_rhazim3_fan_eq_rhazim3 hfan hd h3
      · show solFan V E ((hypermapOfFan V E).face (g (Tame.edgeAt l 0))) = _
        rw [hface]
        exact dart3_sol_fan_eq_sol hfan hd h3
      · show tauFan V E ((hypermapOfFan V E).face (g (Tame.edgeAt l 0))) = _
        rw [hface]
        exact dart3_tau_fan_eq_taum hfan ht hd h3
    have s := s8_scale b.k1
    apply holds_leI (-(b.k0 : ℝ) - (b.k1 : ℝ) * Flyspeck.sqrt8)
    · rw [Rat.cast_sub, Rat.cast_neg]
      linarith [s.2]
    · rw [Rat.cast_sub, Rat.cast_neg]
      linarith [s.1]
    · unfold Tame.formB
      rw [linR_append, linR_fs hfn]
      simp only [linR_cons, linR_nil, lpVal_ye, ← t1, ← t2, ← t3, ← t4, ← t5, t6]
      push_cast
      linarith
  · simp at hr

/-- The rows of the body inequalities hold. -/
theorem rowsBody_hold (hc : lpCond L g h V E) (ht : lpTau V E) {c : Tame.Case}
    (hstd : c.std = true → E = ESTD V) (hF : ∀ f ∈ c.hyps, HypHolds (lpVal g h V E) f)
    {bs : List Tame.BIneq} (hbs : ∀ b ∈ bs, BHolds b) :
    ∀ r ∈ Tame.rowsBody bs L c, SRow.Holds r (lpVal g h V E) := by
  intro r hr
  obtain ⟨l, hl, hr⟩ := List.mem_flatMap.1 hr
  split at hr
  · rename_i hlen
    obtain ⟨m, -, hr⟩ := List.mem_flatMap.1 hr
    obtain ⟨b, hb, hr⟩ := List.mem_flatMap.1 hr
    exact rowB_hold hc ht hstd hF hl hlen m (hbs b hb) r hr
  · simp at hr

end Kepler.Sample
