/-
Sample port, stage 40 of `linear_programming_results`: the face splits
(`formal_lp/hypermap/main/prove_flyspeck_lp.hl`: `verify_split4`, `verify_split5`,
`verify_split6`).

* `splitHyp_eq`: the computable split of a graph is `splitListHyp`;
* `Inv L c g h V E`: the invariant of a case: `lpCond`, `lpTau`, the standard fan if the case
  says so, and the hypotheses of the case;
* `cutAt_inv`, `cutAt2_inv`: the invariant after a split;
* `tau4_list`, `tau5_one_list`, `tau5_two_list`, `tau6_list`: `lpTau` for the fan with the
  diagonal;
* `split4_sound`, `split5_sound`, `split6_sound`: one of the cases of a split holds.
-/
import KeplerSample.LpBody2
import KeplerSample.LpCondTrans
import KeplerSample.LpEntry
import KeplerTame.LpSplit

namespace Kepler.Sample
open Set Function Real

/-! ### The computable split -/

theorem rotL_eq (l : List ℕ) (n : ℕ) : Tame.rotL l n = l.rotate n := by
  unfold Tame.rotL
  rw [List.rotate_eq_drop_append_take_mod]

theorem splitFaceL_eq (f : List ℕ) : Tame.splitFaceL f = splitListFace f := rfl

theorem idxOf_inst (i1 i2 : BEq (ℕ × ℕ)) [@LawfulBEq _ i1] [@LawfulBEq _ i2] (l : List (ℕ × ℕ))
    (d : ℕ × ℕ) : @List.idxOf _ i1 d l = @List.idxOf _ i2 d l := by
  have e : i1 = i2 := by
    cases i1 with
    | mk b1 =>
      cases i2 with
      | mk b2 =>
        congr
        funext a b
        rw [Bool.eq_iff_iff]
        exact (@beq_iff_eq _ ⟨b1⟩ _ a b).trans (@beq_iff_eq _ ⟨b2⟩ _ a b).symm
  subst e
  rfl

theorem splitHyp_eq (L : List (List ℕ)) (d : ℕ × ℕ) : Tame.splitHyp L d = splitListHyp L d := by
  induction L with
  | nil => rfl
  | cons f t ih =>
    unfold Tame.splitHyp splitListHyp
    rw [facePairs_eq]
    by_cases hd : d ∈ listPairs f
    · have hd' : (listPairs f).contains d = true := List.contains_iff_mem.2 hd
      simp only [hd', hd, ↓reduceIte]
      rw [rotL_eq, rotL_eq, splitFaceL_eq]
      refine congrArg (fun n => splitListFace ((f.rotate n).rotate (f.length - 1)) ++ t) ?_
      apply idxOf_inst
    · have hd' : ¬ (listPairs f).contains d = true := fun k => hd (List.contains_iff_mem.1 k)
      simp only [hd', hd, ↓reduceIte, Bool.false_eq_true]
      rw [ih]

variable {L : List (List ℕ)} {g : ℕ × ℕ → Space × Space} {h : ℕ → Space} {V : Set Space}
  {E : Set (Set Space)}

/-! ### The invariant of a case -/

/-- The invariant of a case. -/
def Inv (L : List (List ℕ)) (c : Tame.Case) (g : ℕ × ℕ → Space × Space) (h : ℕ → Space)
    (V : Set Space) (E : Set (Set Space)) : Prop :=
  lpCond L g h V E ∧ lpTau V E ∧ (c.std = true → E = ESTD V) ∧
    ∀ f ∈ c.hyps, HypHolds (lpVal g h V E) f

/-- The hypotheses do not depend on the edges of the fan. -/
theorem hyp_E (E E' : Set (Set Space)) {f : Tame.Hyp} (hf : HypHolds (lpVal g h V E) f) :
    HypHolds (lpVal g h V E') f := by
  cases f <;> exact hf

theorem hLeS8_iff (p : ℕ × ℕ) :
    HypHolds (lpVal g h V E) (Tame.hLeS8 p) ↔ yeFan (g p) ≤ Flyspeck.sqrt8 := Iff.rfl

theorem hGeS8_iff (p : ℕ × ℕ) :
    HypHolds (lpVal g h V E) (Tame.hGeS8 p) ↔ Flyspeck.sqrt8 ≤ yeFan (g p) := Iff.rfl

theorem hLe_iff (p : ℕ × ℕ) (q : ℚ) :
    HypHolds (lpVal g h V E) (Tame.hLe p q) ↔ yeFan (g p) ≤ (q : ℝ) := Iff.rfl

theorem hGe_iff (p : ℕ × ℕ) (q : ℚ) :
    HypHolds (lpVal g h V E) (Tame.hGe p q) ↔ (q : ℝ) ≤ yeFan (g p) := Iff.rfl

theorem hLeYe_iff (p p' : ℕ × ℕ) :
    HypHolds (lpVal g h V E) (Tame.hLeYe p p') ↔ yeFan (g p) ≤ yeFan (g p') := Iff.rfl

/-- The hypotheses of the case without the standard fan hold. -/
theorem unstd_hold {c : Tame.Case} (hinv : Inv L c g h V E) :
    ∀ f ∈ (Tame.unstd L c).hyps, HypHolds (lpVal g h V E) f := by
  obtain ⟨hc, -, hstd, hF⟩ := hinv
  unfold Tame.unstd
  split
  · rename_i hs
    intro f hf
    rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hf
      have k := edgeLe252_sound hc hstd hF hd (by unfold Tame.edgeLe252; rw [hs]; rfl)
      show yeFan (g d) ≤ ((252 / 100 : ℚ) : ℝ)
      push_cast
      exact k
    · exact hF f hf
  · exact hF

/-- More hypotheses. -/
theorem addHyps_inv {c : Tame.Case} (hinv : Inv L c g h V E) {hs : List Tame.Hyp}
    (hhs : ∀ f ∈ hs, HypHolds (lpVal g h V E) f) :
    Inv (Tame.addHyps L c hs).1 (Tame.addHyps L c hs).2 g h V E := by
  obtain ⟨hc, ht, hstd, hF⟩ := hinv
  refine ⟨hc, ht, hstd, ?_⟩
  intro f hf
  rcases List.mem_append.1 hf with hf | hf
  · exact hhs f hf
  · exact hF f hf

theorem edgeAt_mod (l : List ℕ) (k : ℕ) : Tame.edgeAt l k = Tame.edgeAt l (k % l.length) := by
  unfold Tame.edgeAt Tame.ix
  rw [Nat.mod_mod, Nat.add_mod k 1, Nat.add_mod (k % l.length) 1, Nat.mod_mod]

/-- The edges of the face are at most `2.52` long. -/
theorem allE_sound {c : Tame.Case} (hinv : Inv L c g h V E) {l : List ℕ} (hl : l ∈ L)
    (hb : Tame.allE c l = true) (k : ℕ) : yeFan (g (Tame.edgeAt l k)) ≤ 252 / 100 := by
  obtain ⟨hc, -, hstd, hF⟩ := hinv
  have hne : l ≠ [] := hc.2.1.2.1 l hl
  have hpos : 0 < l.length := List.length_pos_iff.2 hne
  unfold Tame.allE at hb
  rw [List.all_eq_true] at hb
  have k1 := hb (k % l.length) (List.mem_range.2 (Nat.mod_lt _ hpos))
  have k2 := eLe252_sound hc hstd hF hl k1
  rw [edgeAt_mod l k]
  exact k2

/-- A diagonal of a face with more than three darts is at least `2.52` long. -/
theorem diag_lo (hc : lpCond L g h V E) {l : List ℕ} (hl : l ∈ L) (h3 : 3 < l.length) (k : ℕ) :
    252 / 100 ≤ yeFan (g (Tame.diagAt l k)) := by
  rw [← y4'_edgeAt hc hl k]
  have hd := lpCond_dartB hc (lpCond_edgeAt hc hl (k + 1)).1
  refine y4'_lo_2h0 hc.1 hd ?_
  rw [(lpCond_edgeAt hc hl (k + 1)).2.2.2]
  exact h3

/-- The invariant after a split. -/
theorem cutAt_inv {c : Tame.Case} (hinv : Inv L c g h V E) {l : List ℕ} (hl : l ∈ L)
    (h3 : 3 < l.length) (m : ℕ)
    (htau : lpTau V (addDiag V E (g (Tame.edgeAt l (m + 2))))) {hs : List Tame.Hyp}
    (hhs : ∀ f ∈ hs, HypHolds (lpVal g h V E) f) :
    Inv (Tame.cutAt L c l m hs).1 (Tame.cutAt L c l m hs).2 g h V
      (addDiag V E (g (Tame.edgeAt l (m + 2)))) := by
  have hu := unstd_hold hinv
  obtain ⟨hc, -, -, -⟩ := hinv
  refine ⟨?_, htau, fun k => absurd k Bool.false_ne_true, ?_⟩
  · show lpCond (Tame.splitHyp L (Tame.edgeAt l (m + 2))) g h V _
    rw [splitHyp_eq]
    exact lp_cond_trans1 hc _
  · intro f hf
    apply hyp_E E
    rcases List.mem_append.1 hf with hf | hf
    · exact hhs f hf
    · rcases List.mem_cons.1 hf with rfl | hf
      · rw [hGe_iff]
        push_cast
        exact diag_lo hc hl h3 (m + 1)
      · exact hu f hf

/-- The invariant after two splits. -/
theorem cutAt2_inv {c : Tame.Case} (hinv : Inv L c g h V E) {l : List ℕ} (hl : l ∈ L)
    (h3 : 3 < l.length) (m : ℕ)
    (htau : lpTau V (addDiag V (addDiag V E (g (Tame.edgeAt l (m + 2))))
      (g (Tame.edgeAt l (m + 4))))) {hs : List Tame.Hyp}
    (hhs : ∀ f ∈ hs, HypHolds (lpVal g h V E) f) :
    Inv (Tame.cutAt2 L c l m hs).1 (Tame.cutAt2 L c l m hs).2 g h V
      (addDiag V (addDiag V E (g (Tame.edgeAt l (m + 2)))) (g (Tame.edgeAt l (m + 4)))) := by
  have hu := unstd_hold hinv
  obtain ⟨hc, -, -, -⟩ := hinv
  refine ⟨?_, htau, fun k => absurd k Bool.false_ne_true, ?_⟩
  · show lpCond (Tame.splitHyp (Tame.splitHyp L (Tame.edgeAt l (m + 2)))
      (Tame.edgeAt l (m + 4))) g h V _
    rw [splitHyp_eq, splitHyp_eq]
    exact lp_cond_trans1 (lp_cond_trans1 hc _) _
  · intro f hf
    apply hyp_E E
    rcases List.mem_append.1 hf with hf | hf
    · exact hhs f hf
    · rcases List.mem_cons.1 hf with rfl | hf
      · rw [hGe_iff]
        push_cast
        exact diag_lo hc hl h3 (m + 1)
      · rcases List.mem_cons.1 hf with rfl | hf
        · rw [hGe_iff]
          push_cast
          exact diag_lo hc hl h3 (m + 3)
        · exact hu f hf

/-! ### `lpTau` for the fan with the diagonal -/

section tau
variable {c : Tame.Case} (hinv : Inv L c g h V E) {l : List ℕ} (hl : l ∈ L)
  (hb : Tame.allE c l = true) (m : ℕ)
include hinv hl hb

/-- The edges at the dart `edgeAt l (m + 2)`. -/
theorem split_edges :
    g (Tame.edgeAt l (m + 2)) ∈ dartsOfHyp E V ∧
      ((hypermapOfFan V E).face (g (Tame.edgeAt l (m + 2)))).ncard = l.length ∧
      y5Fan V E (g (Tame.edgeAt l (m + 2))) ≤ 252 / 100 ∧
      y6Fan (g (Tame.edgeAt l (m + 2))) ≤ 252 / 100 ∧
      y8Fan V E (g (Tame.edgeAt l (m + 2))) ≤ 252 / 100 ∧
      y9Fan V E (g (Tame.edgeAt l (m + 2))) ≤ 252 / 100 ∧
      (fFan V E)^[2] (g (Tame.edgeAt l (m + 2))) = g (Tame.edgeAt l (m + 4)) ∧
      (fFan V E)^[3] (g (Tame.edgeAt l (m + 2))) = g (Tame.edgeAt l (m + 5)) ∧
      y4'Fan V E (g (Tame.edgeAt l (m + 2))) = yeFan (g (Tame.diagAt l (m + 1))) := by
  have hc := hinv.1
  have a := allE_sound hinv hl hb
  have j1 : fInvFan V E (g (Tame.edgeAt l (m + 2))) = g (Tame.edgeAt l (m + 1)) :=
    (lpCond_edgeAt hc hl (m + 1)).2.2.1
  have j2 : fInvFan V E (g (Tame.edgeAt l (m + 1))) = g (Tame.edgeAt l m) :=
    (lpCond_edgeAt hc hl m).2.2.1
  have f1 : fFan V E (g (Tame.edgeAt l (m + 2))) = g (Tame.edgeAt l (m + 3)) :=
    (lpCond_edgeAt hc hl (m + 2)).2.1
  have f2 : fFan V E (g (Tame.edgeAt l (m + 3))) = g (Tame.edgeAt l (m + 4)) :=
    (lpCond_edgeAt hc hl (m + 3)).2.1
  have f3 : fFan V E (g (Tame.edgeAt l (m + 4))) = g (Tame.edgeAt l (m + 5)) :=
    (lpCond_edgeAt hc hl (m + 4)).2.1
  refine ⟨lpCond_dartB hc (lpCond_edgeAt hc hl (m + 2)).1, (lpCond_edgeAt hc hl (m + 2)).2.2.2,
    ?_, a _, ?_, ?_, ?_, ?_, y4'_edgeAt hc hl (m + 1)⟩
  · show yeFan (fInvFan V E (g (Tame.edgeAt l (m + 2)))) ≤ 252 / 100
    rw [j1]
    exact a _
  · show yeFan (fInvFan V E (fInvFan V E (g (Tame.edgeAt l (m + 2))))) ≤ 252 / 100
    rw [j1, j2]
    exact a _
  · show yeFan (fFan V E (g (Tame.edgeAt l (m + 2)))) ≤ 252 / 100
    rw [f1]
    exact a _
  · show fFan V E (fFan V E (g (Tame.edgeAt l (m + 2)))) = _
    rw [f1, f2]
  · show fFan V E (fFan V E (fFan V E (g (Tame.edgeAt l (m + 2))))) = _
    rw [f1, f2, f3]

/-- `lp_tau_split4`. -/
theorem tau4_list (P : Flyspeck.P_lp_ineqs) (hlen : l.length = 4)
    (b4 : yeFan (g (Tame.diagAt l (m + 1))) ≤ 3) :
    lpTau V (addDiag V E (g (Tame.edgeAt l (m + 2)))) := by
  obtain ⟨hd, hn, b5, b6, b8, b9, -, -, e4⟩ := split_edges hinv hl hb m
  rw [← e4] at b4
  exact lp_tau_split4 P.i6988401556 P.i1642527039 hinv.1.1 hinv.2.1 hd (hn.trans hlen)
    b5 b6 b8 b9 b4

/-- `lp_tau_split5_one_diag`. -/
theorem tau5_one_list (hmain : lpMainEstimate) (P : Flyspeck.P_lp_ineqs) (hlen : l.length = 5)
    (b4 : yeFan (g (Tame.diagAt l (m + 1))) ≤ Flyspeck.sqrt8)
    (c2 : Flyspeck.sqrt8 ≤ yeFan (g (Tame.diagAt l (m + 3))))
    (c3 : Flyspeck.sqrt8 ≤ yeFan (g (Tame.diagAt l (m + 4)))) :
    lpTau V (addDiag V E (g (Tame.edgeAt l (m + 2)))) := by
  obtain ⟨hd, hn, b5, b6, b8, b9, i2, i3, e4⟩ := split_edges hinv hl hb m
  have a := allE_sound hinv hl hb
  rw [← e4] at b4
  rw [← y4'_edgeAt hinv.1 hl (m + 3), ← i2] at c2
  rw [← y4'_edgeAt hinv.1 hl (m + 4), ← i3] at c3
  refine lp_tau_split5_one_diag hmain.2.2.2.2.1 P.i6988401556 hinv.1.1 hinv.2.1 hd
    (hn.trans hlen) b5 b6 b8 b9 ?_ b4 c2 c3
  rw [i2]
  exact a _

/-- `lp_tau_split5_two_diags`. -/
theorem tau5_two_list (P : Flyspeck.P_lp_ineqs) (hlen : l.length = 5)
    (b4 : yeFan (g (Tame.diagAt l (m + 1))) ≤ Flyspeck.sqrt8)
    (c2 : yeFan (g (Tame.diagAt l (m + 3))) ≤ Flyspeck.sqrt8) :
    lpTau V (addDiag V (addDiag V E (g (Tame.edgeAt l (m + 2)))) (g (Tame.edgeAt l (m + 4)))) := by
  obtain ⟨hd, hn, b5, b6, b8, b9, i2, i3, e4⟩ := split_edges hinv hl hb m
  have a := allE_sound hinv hl hb
  rw [← e4] at b4
  rw [← y4'_edgeAt hinv.1 hl (m + 3), ← i2] at c2
  have key := lp_tau_split5_two_diags P.i6988401556 P.i8082208587 hinv.1.1 hinv.2.1 hd
    (hn.trans hlen) b5 b6 b8 b9 (by rw [i2]; exact a _) b4 c2
  rw [i2] at key
  exact key

/-- `lp_tau_split6`. -/
theorem tau6_list (hmain : lpMainEstimate) (P : Flyspeck.P_lp_ineqs) (hlen : l.length = 6)
    (b4 : yeFan (g (Tame.diagAt l (m + 1))) ≤ Flyspeck.sqrt8) :
    lpTau V (addDiag V E (g (Tame.edgeAt l (m + 2)))) := by
  obtain ⟨hd, hn, b5, b6, b8, b9, i2, i3, e4⟩ := split_edges hinv hl hb m
  have a := allE_sound hinv hl hb
  rw [← e4] at b4
  exact lp_tau_split6 hmain.2.2.2.1 P.i6988401556 hinv.1.1 hinv.2.1 hd (hn.trans hlen)
    b5 b6 b8 b9 (by rw [i2]; exact a _) (by rw [i3]; exact a _) b4

end tau

/-! ### The cases of a split -/

theorem split5_cases (s a1 a2 a3 a4 a5 : ℝ) :
    (s ≤ a1 ∧ s ≤ a2 ∧ s ≤ a3 ∧ s ≤ a4 ∧ s ≤ a5) ∨ (a1 ≤ s ∧ s ≤ a3 ∧ s ≤ a4) ∨
      (a2 ≤ s ∧ s ≤ a4 ∧ s ≤ a5) ∨ (a3 ≤ s ∧ s ≤ a5 ∧ s ≤ a1) ∨ (a4 ≤ s ∧ s ≤ a1 ∧ s ≤ a2) ∨
      (a5 ≤ s ∧ s ≤ a2 ∧ s ≤ a3) ∨ (a1 ≤ s ∧ a3 ≤ s) ∨ (a2 ≤ s ∧ a4 ≤ s) ∨ (a3 ≤ s ∧ a5 ≤ s) ∨
      (a4 ≤ s ∧ a1 ≤ s) ∨ (a5 ≤ s ∧ a2 ≤ s) := by
  rcases le_total s a1 with h1 | h1 <;> rcases le_total s a2 with h2 | h2 <;>
    rcases le_total s a3 with h3 | h3 <;> rcases le_total s a4 with h4 | h4 <;>
    rcases le_total s a5 with h5 | h5 <;> simp [*]

theorem split6_cases (s a1 a2 a3 a4 a5 a6 : ℝ) :
    (s ≤ a1 ∧ s ≤ a2 ∧ s ≤ a3 ∧ s ≤ a4 ∧ s ≤ a5 ∧ s ≤ a6) ∨ a1 ≤ s ∨ a2 ≤ s ∨ a3 ≤ s ∨ a4 ≤ s ∨
      a5 ≤ s ∨ a6 ≤ s := by
  rcases le_total s a1 with h1 | h1 <;> rcases le_total s a2 with h2 | h2 <;>
    rcases le_total s a3 with h3 | h3 <;> rcases le_total s a4 with h4 | h4 <;>
    rcases le_total s a5 with h5 | h5 <;> rcases le_total s a6 with h6 | h6 <;> simp [*]

section cases
variable (hmain : lpMainEstimate) (P : Flyspeck.P_lp_ineqs) {c : Tame.Case}
  (hinv : Inv L c g h V E) {l : List ℕ} (hl : l ∈ L)

include P hinv hl in
/-- `verify_split4`: one of the cases of the split of a face with four darts holds. -/
theorem split4_sound (hlen : l.length = 4) (hb : Tame.allE c l = true) :
    ∃ p ∈ Tame.split4 L c l, ∃ E', Inv p.1 p.2 g h V E' := by
  have h3 : 3 < l.length := by omega
  have s3 := sqrt8_le_three
  rcases le_total (yeFan (g (Tame.diagAt l 4))) (yeFan (g (Tame.diagAt l 3))) with hab | hab
  · rcases le_total (yeFan (g (Tame.diagAt l 4))) Flyspeck.sqrt8 with h1 | h1
    · refine ⟨Tame.cutAt L c l 3 [Tame.hLeYe (Tame.diagAt l 4) (Tame.diagAt l 3),
        Tame.hLeS8 (Tame.diagAt l 4)], by simp [Tame.split4], _, cutAt_inv hinv hl h3 3
        (tau4_list hinv hl hb 3 P hlen (h1.trans s3)) ?_⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (hLeYe_iff _ _).2 hab
      · exact (hLeS8_iff _).2 h1
    · rcases le_total (yeFan (g (Tame.diagAt l 4))) 3 with h2 | h2
      · refine ⟨Tame.cutAt L c l 3 [Tame.hLeYe (Tame.diagAt l 4) (Tame.diagAt l 3),
          Tame.hGeS8 (Tame.diagAt l 4), Tame.hLe (Tame.diagAt l 4) 3], by simp [Tame.split4], _,
          cutAt_inv hinv hl h3 3 (tau4_list hinv hl hb 3 P hlen h2) ?_⟩
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl
        · exact (hLeYe_iff _ _).2 hab
        · exact (hGeS8_iff _).2 h1
        · exact (hLe_iff _ _).2 (by push_cast; exact h2)
      · refine ⟨Tame.addHyps L c [Tame.hGe (Tame.diagAt l 4) 3, Tame.hGe (Tame.diagAt l 3) 3],
          by simp [Tame.split4], E, addHyps_inv hinv ?_⟩
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · exact (hGe_iff _ _).2 (by push_cast; exact h2)
        · exact (hGe_iff _ _).2 (by push_cast; exact h2.trans hab)
  · rcases le_total (yeFan (g (Tame.diagAt l 3))) Flyspeck.sqrt8 with h1 | h1
    · refine ⟨Tame.cutAt L c l 2 [Tame.hLeYe (Tame.diagAt l 3) (Tame.diagAt l 4),
        Tame.hLeS8 (Tame.diagAt l 3)], by simp [Tame.split4], _, cutAt_inv hinv hl h3 2
        (tau4_list hinv hl hb 2 P hlen (h1.trans s3)) ?_⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (hLeYe_iff _ _).2 hab
      · exact (hLeS8_iff _).2 h1
    · rcases le_total (yeFan (g (Tame.diagAt l 3))) 3 with h2 | h2
      · refine ⟨Tame.cutAt L c l 2 [Tame.hLeYe (Tame.diagAt l 3) (Tame.diagAt l 4),
          Tame.hGeS8 (Tame.diagAt l 3), Tame.hLe (Tame.diagAt l 3) 3], by simp [Tame.split4], _,
          cutAt_inv hinv hl h3 2 (tau4_list hinv hl hb 2 P hlen h2) ?_⟩
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl
        · exact (hLeYe_iff _ _).2 hab
        · exact (hGeS8_iff _).2 h1
        · exact (hLe_iff _ _).2 (by push_cast; exact h2)
      · refine ⟨Tame.addHyps L c [Tame.hGe (Tame.diagAt l 4) 3, Tame.hGe (Tame.diagAt l 3) 3],
          by simp [Tame.split4], E, addHyps_inv hinv ?_⟩
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · exact (hGe_iff _ _).2 (by push_cast; exact h2.trans hab)
        · exact (hGe_iff _ _).2 (by push_cast; exact h2)

include hmain P hinv hl in
theorem split5one_inv (hlen : l.length = 5) (hb : Tame.allE c l = true) (m : ℕ)
    (b4 : yeFan (g (Tame.diagAt l (m + 1))) ≤ Flyspeck.sqrt8)
    (c2 : Flyspeck.sqrt8 ≤ yeFan (g (Tame.diagAt l (m + 3))))
    (c3 : Flyspeck.sqrt8 ≤ yeFan (g (Tame.diagAt l (m + 4)))) :
    ∃ E', Inv (Tame.split5one L c l m).1 (Tame.split5one L c l m).2 g h V E' := by
  refine ⟨_, cutAt_inv hinv hl (by omega) m (tau5_one_list hinv hl hb m hmain P hlen b4 c2 c3) ?_⟩
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact (hLeS8_iff _).2 b4
  · exact (hGeS8_iff _).2 c2
  · exact (hGeS8_iff _).2 c3

include P hinv hl in
theorem split5two_inv (hlen : l.length = 5) (hb : Tame.allE c l = true) (m : ℕ)
    (b4 : yeFan (g (Tame.diagAt l (m + 1))) ≤ Flyspeck.sqrt8)
    (c2 : yeFan (g (Tame.diagAt l (m + 3))) ≤ Flyspeck.sqrt8) :
    ∃ E', Inv (Tame.split5two L c l m).1 (Tame.split5two L c l m).2 g h V E' := by
  refine ⟨_, cutAt2_inv hinv hl (by omega) m (tau5_two_list hinv hl hb m P hlen b4 c2) ?_⟩
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact (hLeS8_iff _).2 b4
  · exact (hLeS8_iff _).2 c2

include hmain P hinv hl in
/-- `verify_split5`: one of the cases of the split of a face with five darts holds. -/
theorem split5_sound (hlen : l.length = 5) (hb : Tame.allE c l = true) :
    ∃ p ∈ Tame.split5 L c l, ∃ E', Inv p.1 p.2 g h V E' := by
  have e6 : Tame.diagAt l 6 = Tame.diagAt l 1 := by
    unfold Tame.diagAt Tame.ix
    rw [hlen]
  have e7 : Tame.diagAt l 7 = Tame.diagAt l 2 := by
    unfold Tame.diagAt Tame.ix
    rw [hlen]
  have e8 : Tame.diagAt l 8 = Tame.diagAt l 3 := by
    unfold Tame.diagAt Tame.ix
    rw [hlen]
  have A6 : yeFan (g (Tame.diagAt l 6)) = yeFan (g (Tame.diagAt l 1)) := by rw [e6]
  have A7 : yeFan (g (Tame.diagAt l 7)) = yeFan (g (Tame.diagAt l 2)) := by rw [e7]
  have A8 : yeFan (g (Tame.diagAt l 8)) = yeFan (g (Tame.diagAt l 3)) := by rw [e8]
  rcases split5_cases Flyspeck.sqrt8 (yeFan (g (Tame.diagAt l 1))) (yeFan (g (Tame.diagAt l 2)))
    (yeFan (g (Tame.diagAt l 3))) (yeFan (g (Tame.diagAt l 4))) (yeFan (g (Tame.diagAt l 5)))
    with k | k | k | k | k | k | k | k | k | k | k
  · obtain ⟨k1, k2, k3, k4, k5⟩ := k
    refine ⟨Tame.addHyps L c [Tame.hGeS8 (Tame.diagAt l 1), Tame.hGeS8 (Tame.diagAt l 2),
      Tame.hGeS8 (Tame.diagAt l 3), Tame.hGeS8 (Tame.diagAt l 4), Tame.hGeS8 (Tame.diagAt l 5)],
      by simp [Tame.split5], E, addHyps_inv hinv ?_⟩
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact (hGeS8_iff _).2 k1
    · exact (hGeS8_iff _).2 k2
    · exact (hGeS8_iff _).2 k3
    · exact (hGeS8_iff _).2 k4
    · exact (hGeS8_iff _).2 k5
  · obtain ⟨q1, q2, q3⟩ := k
    exact ⟨Tame.split5one L c l 0, by simp [Tame.split5],
      split5one_inv hmain P hinv hl hlen hb 0 q1 q2 q3⟩
  · obtain ⟨q1, q2, q3⟩ := k
    exact ⟨Tame.split5one L c l 1, by simp [Tame.split5],
      split5one_inv hmain P hinv hl hlen hb 1 q1 q2 q3⟩
  · obtain ⟨q1, q2, q3⟩ := k
    exact ⟨Tame.split5one L c l 2, by simp [Tame.split5],
      split5one_inv hmain P hinv hl hlen hb 2 q1 q2 (le_of_le_of_eq q3 A6.symm)⟩
  · obtain ⟨q1, q2, q3⟩ := k
    exact ⟨Tame.split5one L c l 3, by simp [Tame.split5],
      split5one_inv hmain P hinv hl hlen hb 3 q1 (le_of_le_of_eq q2 A6.symm) (le_of_le_of_eq q3 A7.symm)⟩
  · obtain ⟨q1, q2, q3⟩ := k
    exact ⟨Tame.split5one L c l 4, by simp [Tame.split5],
      split5one_inv hmain P hinv hl hlen hb 4 q1 (le_of_le_of_eq q2 A7.symm) (le_of_le_of_eq q3 A8.symm)⟩
  · obtain ⟨q1, q2⟩ := k
    exact ⟨Tame.split5two L c l 0, by simp [Tame.split5], split5two_inv P hinv hl hlen hb 0 q1 q2⟩
  · obtain ⟨q1, q2⟩ := k
    exact ⟨Tame.split5two L c l 1, by simp [Tame.split5], split5two_inv P hinv hl hlen hb 1 q1 q2⟩
  · obtain ⟨q1, q2⟩ := k
    exact ⟨Tame.split5two L c l 2, by simp [Tame.split5], split5two_inv P hinv hl hlen hb 2 q1 q2⟩
  · obtain ⟨q1, q2⟩ := k
    exact ⟨Tame.split5two L c l 3, by simp [Tame.split5],
      split5two_inv P hinv hl hlen hb 3 q1 (le_of_eq_of_le A6 q2)⟩
  · obtain ⟨q1, q2⟩ := k
    exact ⟨Tame.split5two L c l 4, by simp [Tame.split5],
      split5two_inv P hinv hl hlen hb 4 q1 (le_of_eq_of_le A7 q2)⟩

include hmain P hinv hl in
/-- `verify_split6`: one of the cases of the split of a face with six darts holds. -/
theorem split6_sound (hlen : l.length = 6) (hb : Tame.allE c l = true) :
    ∃ p ∈ Tame.split6 L c l, ∃ E', Inv p.1 p.2 g h V E' := by
  have h3 : 3 < l.length := by omega
  have hs1 : ∀ {p : ℕ × ℕ}, yeFan (g p) ≤ Flyspeck.sqrt8 →
      ∀ f ∈ [Tame.hLeS8 p], HypHolds (lpVal g h V E) f := by
    intro p hp f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf
    exact (hLeS8_iff _).2 hp
  rcases split6_cases Flyspeck.sqrt8 (yeFan (g (Tame.diagAt l 1))) (yeFan (g (Tame.diagAt l 2)))
    (yeFan (g (Tame.diagAt l 3))) (yeFan (g (Tame.diagAt l 4))) (yeFan (g (Tame.diagAt l 5)))
    (yeFan (g (Tame.diagAt l 6))) with k | k | k | k | k | k | k
  · obtain ⟨k1, k2, k3, k4, k5, k6⟩ := k
    refine ⟨Tame.addHyps L c [Tame.hGeS8 (Tame.diagAt l 1), Tame.hGeS8 (Tame.diagAt l 2),
      Tame.hGeS8 (Tame.diagAt l 3), Tame.hGeS8 (Tame.diagAt l 4), Tame.hGeS8 (Tame.diagAt l 5),
      Tame.hGeS8 (Tame.diagAt l 6)], by simp [Tame.split6], E, addHyps_inv hinv ?_⟩
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hGeS8_iff _).2 k1
    · exact (hGeS8_iff _).2 k2
    · exact (hGeS8_iff _).2 k3
    · exact (hGeS8_iff _).2 k4
    · exact (hGeS8_iff _).2 k5
    · exact (hGeS8_iff _).2 k6
  · exact ⟨_, by simp [Tame.split6], _, cutAt_inv hinv hl h3 0
      (tau6_list hinv hl hb 0 hmain P hlen k) (hs1 k)⟩
  · exact ⟨_, by simp [Tame.split6], _, cutAt_inv hinv hl h3 1
      (tau6_list hinv hl hb 1 hmain P hlen k) (hs1 k)⟩
  · exact ⟨_, by simp [Tame.split6], _, cutAt_inv hinv hl h3 2
      (tau6_list hinv hl hb 2 hmain P hlen k) (hs1 k)⟩
  · exact ⟨_, by simp [Tame.split6], _, cutAt_inv hinv hl h3 3
      (tau6_list hinv hl hb 3 hmain P hlen k) (hs1 k)⟩
  · exact ⟨_, by simp [Tame.split6], _, cutAt_inv hinv hl h3 4
      (tau6_list hinv hl hb 4 hmain P hlen k) (hs1 k)⟩
  · exact ⟨_, by simp [Tame.split6], _, cutAt_inv hinv hl h3 5
      (tau6_list hinv hl hb 5 hmain P hlen k) (hs1 k)⟩

end cases

end Kepler.Sample
