/-
Sample port, stage 37 of `linear_programming_results`: more rows of the linear programs that
depend on the case (`formal_lp/hypermap/ineqs/lp_head_ineqs.hl`, `prove_flyspeck_lp.hl`).

* `yeGeB_sound`, `yeGeS8B_sound`, `yeLeS8B_sound`, `yeLeYeB_sound`, `perLeB_sound`,
  `perGeB_sound`: the bounds read from the hypotheses;
* `smallHyps_hold`, `highHyps_hold`, `midHyps_hold`, `closeCase_hold`: the hypotheses that follow
  from the hypotheses of a case hold;
* `lpCond_edgeAt`, `lpCond_face_edgeAt`, `y4'_edgeAt`: the darts of a face of the list, numbered
  cyclically, in the fan;
* `rowsTauB4_hold`, `rowsTauB5_hold`, `rowsTau5h_hold`, `rowsPerimZ_hold`, `diagRows_hold`,
  `caseRows2_hold`: the rows hold.
-/
import KeplerSample.LpCase
import KeplerSample.LpMain4
import KeplerSample.LpPerimZ
import KeplerTame.LpCase2

namespace Kepler.Sample
open Set Function Real

/-! ### Bounds read from the hypotheses -/

section lookups
variable {val : Tame.Var → ℝ} {F : List Tame.Hyp}

theorem yeGeB_sound (hsym : ∀ a b, val (.ye a b) = val (.ye b a))
    (hF : ∀ f ∈ F, HypHolds val f) {a b : ℕ} {q : ℚ}
    (hb : Tame.yeGeB F a b q = true) : (q : ℝ) ≤ val (.ye a b) := by
  have s := s8_bounds
  unfold Tame.yeGeB at hb
  obtain ⟨f, hf, hb⟩ := List.any_eq_true.1 hb
  have h1 := hF f hf
  cases f with
  | yeGe a' b' q' =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    have hq' : (q : ℝ) ≤ (q' : ℝ) := Rat.cast_le.2 hb.2
    have h1 : (q' : ℝ) ≤ val (.ye a' b') := h1
    rcases sameEdge_spec hb.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_trans hq' h1
    · rw [hsym]
      exact le_trans hq' h1
  | yeGeS8 a' b' =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    have hq' : (q : ℝ) ≤ ((Tame.s8Lo : ℚ) : ℝ) := Rat.cast_le.2 hb.2
    have h1 : Flyspeck.sqrt8 ≤ val (.ye a' b') := h1
    rcases sameEdge_spec hb.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · linarith
    · rw [hsym]
      linarith
  | _ => simp at hb

theorem yeGeS8B_sound (hsym : ∀ a b, val (.ye a b) = val (.ye b a))
    (hF : ∀ f ∈ F, HypHolds val f) {a b : ℕ}
    (hb : Tame.yeGeS8B F a b = true) : Flyspeck.sqrt8 ≤ val (.ye a b) := by
  have s := s8_bounds
  unfold Tame.yeGeS8B at hb
  obtain ⟨f, hf, hb⟩ := List.any_eq_true.1 hb
  have h1 := hF f hf
  cases f with
  | yeGe a' b' q' =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    have hq' : ((Tame.s8Hi : ℚ) : ℝ) ≤ (q' : ℝ) := Rat.cast_le.2 hb.2
    have h1 : (q' : ℝ) ≤ val (.ye a' b') := h1
    rcases sameEdge_spec hb.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · linarith
    · rw [hsym]
      linarith
  | yeGeS8 a' b' =>
    have hb : Tame.sameEdge a b a' b' = true := hb
    have h1 : Flyspeck.sqrt8 ≤ val (.ye a' b') := h1
    rcases sameEdge_spec hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1
    · rw [hsym]
      exact h1
  | _ => simp at hb

theorem yeLeS8B_sound (hsym : ∀ a b, val (.ye a b) = val (.ye b a))
    (hF : ∀ f ∈ F, HypHolds val f) {a b : ℕ}
    (hb : Tame.yeLeS8B F a b = true) : val (.ye a b) ≤ Flyspeck.sqrt8 := by
  have s := s8_bounds
  unfold Tame.yeLeS8B at hb
  obtain ⟨f, hf, hb⟩ := List.any_eq_true.1 hb
  have h1 := hF f hf
  cases f with
  | yeLe a' b' q' =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    have hq' : (q' : ℝ) ≤ ((Tame.s8Lo : ℚ) : ℝ) := Rat.cast_le.2 hb.2
    have h1 : val (.ye a' b') ≤ (q' : ℝ) := h1
    rcases sameEdge_spec hb.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · linarith
    · rw [hsym]
      linarith
  | yeLeS8 a' b' =>
    have hb : Tame.sameEdge a b a' b' = true := hb
    have h1 : val (.ye a' b') ≤ Flyspeck.sqrt8 := h1
    rcases sameEdge_spec hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1
    · rw [hsym]
      exact h1
  | _ => simp at hb

theorem yeLeYeB_sound (hsym : ∀ a b, val (.ye a b) = val (.ye b a))
    (hF : ∀ f ∈ F, HypHolds val f) {a b c d : ℕ}
    (hb : Tame.yeLeYeB F a b c d = true) : val (.ye a b) ≤ val (.ye c d) := by
  unfold Tame.yeLeYeB at hb
  obtain ⟨f, hf, hb⟩ := List.any_eq_true.1 hb
  have h1 := hF f hf
  cases f with
  | yeLeYe a' b' c' d' =>
    simp only [Bool.and_eq_true] at hb
    have h1 : val (.ye a' b') ≤ val (.ye c' d') := h1
    have s1 := hsym a' b'
    have s2 := hsym c' d'
    rcases sameEdge_spec hb.1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
      rcases sameEdge_spec hb.2 with ⟨e3, e4⟩ | ⟨e3, e4⟩ <;>
      (rw [← e1, ← e2, ← e3, ← e4]; linarith)
  | _ => simp at hb

theorem sameTri_spec {a b c a' b' c' : ℕ} (h : Tame.sameTri a b c a' b' c' = true) :
    (a' = a ∧ b' = b ∧ c' = c) ∨ (a' = b ∧ b' = c ∧ c' = a) ∨ (a' = c ∧ b' = a ∧ c' = b) := by
  simpa [Tame.sameTri, and_assoc, or_assoc] using h

theorem perLeB_sound (hF : ∀ f ∈ F, HypHolds val f) {a b c : ℕ} {q : ℚ}
    (hb : Tame.perLeB F a b c q = true) :
    val (.ye a b) + val (.ye b c) + val (.ye c a) ≤ (q : ℝ) := by
  unfold Tame.perLeB at hb
  obtain ⟨f, hf, hb⟩ := List.any_eq_true.1 hb
  have h1 := hF f hf
  cases f with
  | perLe a' b' c' q' =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    have hq' : (q' : ℝ) ≤ (q : ℝ) := Rat.cast_le.2 hb.2
    have h1 : val (.ye a' b') + val (.ye b' c') + val (.ye c' a') ≤ (q' : ℝ) := h1
    rcases sameTri_spec hb.1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> linarith
  | _ => simp at hb

theorem perGeB_sound (hF : ∀ f ∈ F, HypHolds val f) {a b c : ℕ} {q : ℚ}
    (hb : Tame.perGeB F a b c q = true) :
    (q : ℝ) ≤ val (.ye a b) + val (.ye b c) + val (.ye c a) := by
  unfold Tame.perGeB at hb
  obtain ⟨f, hf, hb⟩ := List.any_eq_true.1 hb
  have h1 := hF f hf
  cases f with
  | perGe a' b' c' q' =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    have hq' : (q : ℝ) ≤ (q' : ℝ) := Rat.cast_le.2 hb.2
    have h1 : (q' : ℝ) ≤ val (.ye a' b') + val (.ye b' c') + val (.ye c' a') := h1
    rcases sameTri_spec hb.1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> linarith
  | _ => simp at hb

end lookups

variable {L : List (List ℕ)} {g : ℕ × ℕ → Space × Space} {h : ℕ → Space} {V : Set Space}
  {E : Set (Set Space)}

/-! ### Hypotheses that follow from the hypotheses -/

/-- `extra_ineqs_std3_small`. -/
theorem smallHyps_hold (hc : lpCond L g h V E) {F : List Tame.Hyp}
    (hF : ∀ f ∈ F, HypHolds (lpVal g h V E) f) :
    ∀ f ∈ Tame.smallHyps L F, HypHolds (lpVal g h V E) f := by
  intro f hf
  obtain ⟨l, hl, hf⟩ := List.mem_flatMap.1 hf
  match l, hl, hf with
  | [a, b, c], hl, hf =>
    have hf : f ∈ (if Tame.perLeB F a b c (625 / 100) = true then
        [Tame.Hyp.yeLe a b (225 / 100), Tame.Hyp.yeLe b c (225 / 100),
          Tame.Hyp.yeLe c a (225 / 100)] else []) := hf
    split at hf
    · rename_i hb
      have hp := perLeB_sound hF hb
      push_cast at hp
      have e : Tame.facePairs [a, b, c] = [(a, b), (b, c), (c, a)] := rfl
      have d1 : (a, b) ∈ Tame.dartList L := facePairs_dart hl (by rw [e]; simp)
      have d2 : (b, c) ∈ Tame.dartList L := facePairs_dart hl (by rw [e]; simp)
      have d3 : (c, a) ∈ Tame.dartList L := facePairs_dart hl (by rw [e]; simp)
      have l1 : 2 ≤ lpVal g h V E (.ye a b) := ye_lo hc.1 (lpCond_dartB hc d1)
      have l2 : 2 ≤ lpVal g h V E (.ye b c) := ye_lo hc.1 (lpCond_dartB hc d2)
      have l3 : 2 ≤ lpVal g h V E (.ye c a) := ye_lo hc.1 (lpCond_dartB hc d3)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · show lpVal g h V E (.ye a b) ≤ ((225 / 100 : ℚ) : ℝ)
        push_cast
        linarith
      · show lpVal g h V E (.ye b c) ≤ ((225 / 100 : ℚ) : ℝ)
        push_cast
        linarith
      · show lpVal g h V E (.ye c a) ≤ ((225 / 100 : ℚ) : ℝ)
        push_cast
        linarith
    · simp at hf
  | [], _, hf => simp at hf
  | [_], _, hf => simp at hf
  | [_, _], _, hf => simp at hf
  | _ :: _ :: _ :: _ :: _, _, hf => simp at hf

/-- `high` (`lnsum13_high`). -/
theorem highHyps_hold (hc : lpCond L g h V E) (cV : contravening V) {F : List Tame.Hyp}
    (hF : ∀ f ∈ F, HypHolds (lpVal g h V E) f) :
    ∀ f ∈ Tame.highHyps L F, HypHolds (lpVal g h V E) f := by
  intro f hf
  unfold Tame.highHyps at hf
  split at hf
  · rename_i h13
    rw [elemList_eq] at h13 hf
    obtain ⟨i, hi, hf⟩ := List.mem_flatMap.1 hf
    split at hf
    · rename_i hb
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hf
      rw [List.mem_filter] at hj
      have hji : j ≠ i := by simpa using hj.2
      have h236 : ((236 / 100 : ℚ) : ℝ) ≤ ynList h i := ynGeB_sound hF hb
      push_cast at h236
      have key := lnsum13_high_strict cV hc.2.2.2.2.1 h13 hi h236 hj.1 hji
      show ynList h j ≤ ((218 / 100 : ℚ) : ℝ)
      push_cast
      exact key.le
    · simp at hf
  · simp at hf

/-- `mid` (`lnsum13_mid`). -/
theorem midHyps_hold (hc : lpCond L g h V E) (cV : contravening V) {F : List Tame.Hyp}
    (hF : ∀ f ∈ F, HypHolds (lpVal g h V E) f) :
    ∀ f ∈ Tame.midHyps L F, HypHolds (lpVal g h V E) f := by
  intro f hf
  unfold Tame.midHyps at hf
  split at hf
  · rename_i h13
    rw [elemList_eq] at h13 hf
    obtain ⟨i, hi, hf⟩ := List.mem_flatMap.1 hf
    obtain ⟨j, hj, hf⟩ := List.mem_flatMap.1 hf
    split at hf
    · rename_i hb
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hb
      obtain ⟨⟨hij, hbi⟩, hbj⟩ := hb
      have b1 : ((218 / 100 : ℚ) : ℝ) ≤ ynList h i := ynGeB_sound hF hbi
      have b2 : ((218 / 100 : ℚ) : ℝ) ≤ ynList h j := ynGeB_sound hF hbj
      push_cast at b1 b2
      obtain ⟨k1, k2, k3⟩ := lnsum13_mid cV hc.2.2.2.2.1 h13 hi hj hij b1 b2
      simp only [List.mem_cons, List.mem_map, List.mem_filter] at hf
      rcases hf with rfl | rfl | ⟨k, ⟨hk, hne⟩, rfl⟩
      · show ynList h i ≤ ((236 / 100 : ℚ) : ℝ)
        push_cast
        exact k2
      · show ynList h j ≤ ((236 / 100 : ℚ) : ℝ)
        push_cast
        exact k3
      · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hne
        show ynList h k ≤ ((218 / 100 : ℚ) : ℝ)
        push_cast
        exact k1 k hk hne.1 hne.2
    · simp at hf
  · simp at hf

/-- The hypotheses of the closed case hold. -/
theorem closeCase_hold (hc : lpCond L g h V E) (cV : contravening V) {c : Tame.Case}
    (hF : ∀ f ∈ c.hyps, HypHolds (lpVal g h V E) f) :
    ∀ f ∈ (Tame.closeCase L c).hyps, HypHolds (lpVal g h V E) f := by
  intro f hf
  have hf : f ∈ c.hyps ++ (Tame.smallHyps L c.hyps ++
      (Tame.highHyps L c.hyps ++ Tame.midHyps L c.hyps)) := hf
  simp only [List.mem_append] at hf
  rcases hf with hf | hf | hf | hf
  · exact hF f hf
  · exact smallHyps_hold hc hF f hf
  · exact highHyps_hold hc cV hF f hf
  · exact midHyps_hold hc cV hF f hf

/-! ### The darts of a face, numbered cyclically -/

theorem cyc_ix {l : List ℕ} (hl : l ≠ []) (m : ℕ) : cyc l (m : ℤ) = Tame.ix l m := by
  have hpos : 0 < l.length := List.length_pos_iff.2 hl
  exact cyc_idx (k := m % l.length) (q := ((m / l.length : ℕ) : ℤ)) (Nat.mod_lt _ hpos)
    (by exact_mod_cast (Nat.mod_add_div m l.length).symm)

theorem pr_edgeAt {l : List ℕ} (hl : l ≠ []) (m : ℕ) : pr l (m : ℤ) = Tame.edgeAt l m := by
  have e : ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) := by push_cast; rfl
  unfold pr Tame.edgeAt
  rw [e, cyc_ix hl, cyc_ix hl]

/-- The darts of a face of the list in the fan. -/
theorem lpCond_edgeAt (hc : lpCond L g h V E) {l : List ℕ} (hl : l ∈ L) (m : ℕ) :
    Tame.edgeAt l m ∈ Tame.dartList L ∧
      fFan V E (g (Tame.edgeAt l m)) = g (Tame.edgeAt l (m + 1)) ∧
      fInvFan V E (g (Tame.edgeAt l (m + 1))) = g (Tame.edgeAt l m) ∧
      ((hypermapOfFan V E).face (g (Tame.edgeAt l m))).ncard = l.length := by
  have hg := hc.2.1
  have hne := hg.2.1 l hl
  have hx : pr l (m : ℤ) ∈ dartsOfList L := pr_mem hg hl m
  have e : ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) := by push_cast; rfl
  have hf : fFan V E (g (Tame.edgeAt l m)) = g (Tame.edgeAt l (m + 1)) := by
    rw [← pr_edgeAt hne, ← pr_edgeAt hne, lpCond_face hc hx, fList_pr hg hl, e]
  refine ⟨?_, hf, fInv_of_fFan hf, ?_⟩
  · rw [← pr_edgeAt hne, dartList_eq]
    exact hx
  · rw [← pr_edgeAt hne, lpCond_card hc hx, findFace_pr hg hl, listPairs_length]

/-- The darts of a face of the list are in the same face of the fan. -/
theorem lpCond_face_edgeAt (hc : lpCond L g h V E) {a b : ℕ} {t : List ℕ}
    (hl : a :: b :: t ∈ L) (m : ℕ) :
    (hypermapOfFan V E).face (g (Tame.edgeAt (a :: b :: t) m)) =
      (hypermapOfFan V E).face (g (a, b)) := by
  have hg := hc.2.1
  have hne := hg.2.1 _ hl
  have hiso : (hypermapOfList L).IsoMap (hypermapOfFan V E) g := hc.2.2.2.1
  have hx : pr (a :: b :: t) (m : ℤ) ∈ (hypermapOfList L).dart := by
    rw [(good_elms hg).1]
    exact pr_mem hg hl m
  have h0 : pr (a :: b :: t) 0 ∈ (hypermapOfList L).dart := by
    rw [(good_elms hg).1]
    exact pr_mem hg hl 0
  rw [← pr_edgeAt hne, ← pr_zero_cons a b t, Hypermap.face_iso hiso hx, Hypermap.face_iso hiso h0,
    face_orbit hg hl, face_orbit hg hl]

/-- The diagonal at a dart of a face. -/
theorem y4'_edgeAt (hc : lpCond L g h V E) {l : List ℕ} (hl : l ∈ L) (m : ℕ) :
    y4'Fan V E (g (Tame.edgeAt l (m + 1))) = yeFan (g (Tame.diagAt l m)) := by
  unfold y4'Fan
  rw [(lpCond_edgeAt hc hl m).2.2.1, hc.2.2.2.2.2.1 (Tame.edgeAt l (m + 1)),
    hc.2.2.2.2.2.1 (Tame.edgeAt l m), hc.2.2.2.2.2.1 (Tame.diagAt l m)]
  rfl

theorem lpVal_ye (p : ℕ × ℕ) : lpVal g h V E (.ye p.1 p.2) = yeFan (g p) := rfl

section bounds
variable {c : Tame.Case} {l : List ℕ}

theorem eLe252_sound (hc : lpCond L g h V E) (hstd : c.std = true → E = ESTD V)
    (hF : ∀ f ∈ c.hyps, HypHolds (lpVal g h V E) f) (hl : l ∈ L) {m : ℕ} (hb : Tame.eLe252 c l m = true) :
    yeFan (g (Tame.edgeAt l m)) ≤ 252 / 100 :=
  edgeLe252_sound hc hstd hF (lpCond_edgeAt hc hl m).1 hb

theorem eMid_sound (hc : lpCond L g h V E)
    (hF : ∀ f ∈ c.hyps, HypHolds (lpVal g h V E) f) {m : ℕ} (hb : Tame.eMid c l m = true) :
    252 / 100 ≤ yeFan (g (Tame.edgeAt l m)) ∧ yeFan (g (Tame.edgeAt l m)) ≤ Flyspeck.sqrt8 := by
  unfold Tame.eMid at hb
  rw [Bool.and_eq_true] at hb
  have h1 := yeGeB_sound (lpVal_ye_symm hc) hF hb.1
  have h2 := yeLeS8B_sound (lpVal_ye_symm hc) hF hb.2
  rw [lpVal_ye] at h1 h2
  push_cast at h1
  exact ⟨h1, h2⟩

theorem dGeS8_sound (hc : lpCond L g h V E)
    (hF : ∀ f ∈ c.hyps, HypHolds (lpVal g h V E) f) {m : ℕ} (hb : Tame.dGeS8 c l m = true) :
    Flyspeck.sqrt8 ≤ yeFan (g (Tame.diagAt l m)) := by
  have h1 := yeGeS8B_sound (lpVal_ye_symm hc) hF hb
  rwa [lpVal_ye] at h1

theorem dGe3_sound (hc : lpCond L g h V E)
    (hF : ∀ f ∈ c.hyps, HypHolds (lpVal g h V E) f) {m : ℕ} (hb : Tame.dGe3 c l m = true) :
    3 ≤ yeFan (g (Tame.diagAt l m)) := by
  have h1 := yeGeB_sound (lpVal_ye_symm hc) hF hb
  rw [lpVal_ye] at h1
  push_cast at h1
  exact h1

end bounds

/-! ### The rows -/

/-- A lower bound of `tau` at a dart of the face gives the row of the face. -/
theorem tauRow_hold (hc : lpCond L g h V E) {l : List ℕ} (hl : l ∈ L) {q : ℚ} {m : ℕ}
    (key : (q : ℝ) ≤ tauFan V E ((hypermapOfFan V E).face (g (Tame.edgeAt l m)))) :
    ∀ r ∈ Tame.tauRow l q, SRow.Holds r (lpVal g h V E) := by
  intro r hr
  match l, hl, key, hr with
  | [], _, _, hr => simp [Tame.tauRow] at hr
  | [_], _, _, hr => simp [Tame.tauRow] at hr
  | a :: b :: t, hl, key, hr =>
    rw [lpCond_face_edgeAt hc hl] at key
    simp only [Tame.tauRow, List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    apply holds_le
    simp only [linR_cons, linR_nil, lpVal]
    push_cast
    linarith

section rows
variable (hc : lpCond L g h V E) (hmain : lpMainEstimate) {c : Tame.Case}
  (hstd : c.std = true → E = ESTD V) (hF : ∀ f ∈ c.hyps, HypHolds (lpVal g h V E) f)
  {l : List ℕ} (hl : l ∈ L)
include hc hmain hstd hF hl

/-- `tauB4h`. -/
theorem rowsTauB4_hold : ∀ r ∈ Tame.rowsTauB4 c l, SRow.Holds r (lpVal g h V E) := by
  intro r hr
  unfold Tame.rowsTauB4 at hr
  split at hr
  · rename_i hlen
    obtain ⟨j, -, hr⟩ := List.mem_flatMap.1 hr
    split at hr
    · rename_i hb
      simp only [Bool.and_eq_true] at hb
      obtain ⟨⟨⟨⟨⟨e2, e3⟩, e4⟩, e5⟩, d3⟩, d4⟩ := hb
      have hd := lpCond_dartB hc (lpCond_edgeAt hc hl (j + 4)).1
      have h4 := (lpCond_edgeAt hc hl (j + 4)).2.2.2.trans hlen
      have i1 : fInvFan V E (g (Tame.edgeAt l (j + 4))) = g (Tame.edgeAt l (j + 3)) :=
        (lpCond_edgeAt hc hl (j + 3)).2.2.1
      have i2 : fInvFan V E (g (Tame.edgeAt l (j + 3))) = g (Tame.edgeAt l (j + 2)) :=
        (lpCond_edgeAt hc hl (j + 2)).2.2.1
      have f1 : fFan V E (g (Tame.edgeAt l (j + 4))) = g (Tame.edgeAt l (j + 5)) :=
        (lpCond_edgeAt hc hl (j + 4)).2.1
      have b6 : y6Fan (g (Tame.edgeAt l (j + 4))) ≤ 252 / 100 := eLe252_sound hc hstd hF hl e4
      have b5 : y5Fan V E (g (Tame.edgeAt l (j + 4))) ≤ 252 / 100 := by
        show yeFan (fInvFan V E (g (Tame.edgeAt l (j + 4)))) ≤ 252 / 100
        rw [i1]
        exact eLe252_sound hc hstd hF hl e3
      have b8 : y8Fan V E (g (Tame.edgeAt l (j + 4))) ≤ 252 / 100 := by
        show yeFan (fInvFan V E (fInvFan V E (g (Tame.edgeAt l (j + 4))))) ≤ 252 / 100
        rw [i1, i2]
        exact eLe252_sound hc hstd hF hl e2
      have b9 : 252 / 100 ≤ y9Fan V E (g (Tame.edgeAt l (j + 4))) ∧
          y9Fan V E (g (Tame.edgeAt l (j + 4))) ≤ Flyspeck.sqrt8 := by
        show 252 / 100 ≤ yeFan (fFan V E (g (Tame.edgeAt l (j + 4)))) ∧
          yeFan (fFan V E (g (Tame.edgeAt l (j + 4)))) ≤ Flyspeck.sqrt8
        rw [f1]
        exact eMid_sound hc hF e5
      have c1 : Flyspeck.sqrt8 ≤ y4'Fan V E (g (Tame.edgeAt l (j + 4))) := by
        rw [y4'_edgeAt hc hl (j + 3)]
        exact dGeS8_sound hc hF d3
      have c2 : Flyspeck.sqrt8 ≤ y4'Fan V E (fFan V E (g (Tame.edgeAt l (j + 4)))) := by
        rw [f1, y4'_edgeAt hc hl (j + 4)]
        exact dGeS8_sound hc hF d4
      have key := ineq_tau4_pro hmain.2.2.2.2.1 hc.1 hd h4 b5 b6 b8 b9 c1 c2
      exact tauRow_hold hc hl (m := j + 4) (by push_cast; linarith) r hr
    · simp at hr
  · simp at hr

/-- `tauB5h`. -/
theorem rowsTauB5_hold : ∀ r ∈ Tame.rowsTauB5 c l, SRow.Holds r (lpVal g h V E) := by
  intro r hr
  unfold Tame.rowsTauB5 at hr
  split at hr
  · rename_i hlen
    obtain ⟨j, -, hr⟩ := List.mem_flatMap.1 hr
    split at hr
    · rename_i hb
      simp only [Bool.and_eq_true] at hb
      obtain ⟨⟨⟨⟨e3, e4⟩, e5⟩, e6⟩, e7⟩ := hb
      have hd := lpCond_dartB hc (lpCond_edgeAt hc hl (j + 5)).1
      have h5 := (lpCond_edgeAt hc hl (j + 5)).2.2.2.trans hlen
      have i1 : fInvFan V E (g (Tame.edgeAt l (j + 5))) = g (Tame.edgeAt l (j + 4)) :=
        (lpCond_edgeAt hc hl (j + 4)).2.2.1
      have i2 : fInvFan V E (g (Tame.edgeAt l (j + 4))) = g (Tame.edgeAt l (j + 3)) :=
        (lpCond_edgeAt hc hl (j + 3)).2.2.1
      have f1 : fFan V E (g (Tame.edgeAt l (j + 5))) = g (Tame.edgeAt l (j + 6)) :=
        (lpCond_edgeAt hc hl (j + 5)).2.1
      have f2 : fFan V E (g (Tame.edgeAt l (j + 6))) = g (Tame.edgeAt l (j + 7)) :=
        (lpCond_edgeAt hc hl (j + 6)).2.1
      have b6 : y6Fan (g (Tame.edgeAt l (j + 5))) ≤ 252 / 100 := eLe252_sound hc hstd hF hl e5
      have b5 : y5Fan V E (g (Tame.edgeAt l (j + 5))) ≤ 252 / 100 := by
        show yeFan (fInvFan V E (g (Tame.edgeAt l (j + 5)))) ≤ 252 / 100
        rw [i1]
        exact eLe252_sound hc hstd hF hl e4
      have b8 : y8Fan V E (g (Tame.edgeAt l (j + 5))) ≤ 252 / 100 := by
        show yeFan (fInvFan V E (fInvFan V E (g (Tame.edgeAt l (j + 5))))) ≤ 252 / 100
        rw [i1, i2]
        exact eLe252_sound hc hstd hF hl e3
      have b2 : yeFan ((fFan V E)^[2] (g (Tame.edgeAt l (j + 5)))) ≤ 252 / 100 := by
        show yeFan (fFan V E (fFan V E (g (Tame.edgeAt l (j + 5))))) ≤ 252 / 100
        rw [f1, f2]
        exact eLe252_sound hc hstd hF hl e7
      have b9 : 252 / 100 ≤ y9Fan V E (g (Tame.edgeAt l (j + 5))) ∧
          y9Fan V E (g (Tame.edgeAt l (j + 5))) ≤ Flyspeck.sqrt8 := by
        show 252 / 100 ≤ yeFan (fFan V E (g (Tame.edgeAt l (j + 5)))) ∧
          yeFan (fFan V E (g (Tame.edgeAt l (j + 5)))) ≤ Flyspeck.sqrt8
        rw [f1]
        exact eMid_sound hc hF e6
      have key := ineq_tau5_pro hmain.2.2.2.1 hc.1 hd h5 b5 b6 b8 b2 b9
      exact tauRow_hold hc hl (m := j + 5) (by push_cast; linarith) r hr
    · simp at hr
  · simp at hr

/-- `tau5h`. -/
theorem rowsTau5h_hold : ∀ r ∈ Tame.rowsTau5h c l, SRow.Holds r (lpVal g h V E) := by
  intro r hr
  unfold Tame.rowsTau5h at hr
  split at hr
  · rename_i hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlen, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩, d3⟩, d4⟩, d5⟩, d6⟩, d7⟩ := hb
    have hd := lpCond_dartB hc (lpCond_edgeAt hc hl 5).1
    have h5 := (lpCond_edgeAt hc hl 5).2.2.2.trans hlen
    have i1 : fInvFan V E (g (Tame.edgeAt l 5)) = g (Tame.edgeAt l 4) :=
      (lpCond_edgeAt hc hl 4).2.2.1
    have i2 : fInvFan V E (g (Tame.edgeAt l 4)) = g (Tame.edgeAt l 3) :=
      (lpCond_edgeAt hc hl 3).2.2.1
    have f1 : fFan V E (g (Tame.edgeAt l 5)) = g (Tame.edgeAt l 6) := (lpCond_edgeAt hc hl 5).2.1
    have f2 : fFan V E (g (Tame.edgeAt l 6)) = g (Tame.edgeAt l 7) := (lpCond_edgeAt hc hl 6).2.1
    have f3 : fFan V E (g (Tame.edgeAt l 7)) = g (Tame.edgeAt l 8) := (lpCond_edgeAt hc hl 7).2.1
    have b6 : y6Fan (g (Tame.edgeAt l 5)) ≤ 252 / 100 := eLe252_sound hc hstd hF hl e5
    have b5 : y5Fan V E (g (Tame.edgeAt l 5)) ≤ 252 / 100 := by
      show yeFan (fInvFan V E (g (Tame.edgeAt l 5))) ≤ 252 / 100
      rw [i1]
      exact eLe252_sound hc hstd hF hl e4
    have b8 : y8Fan V E (g (Tame.edgeAt l 5)) ≤ 252 / 100 := by
      show yeFan (fInvFan V E (fInvFan V E (g (Tame.edgeAt l 5)))) ≤ 252 / 100
      rw [i1, i2]
      exact eLe252_sound hc hstd hF hl e3
    have b9 : y9Fan V E (g (Tame.edgeAt l 5)) ≤ 252 / 100 := by
      show yeFan (fFan V E (g (Tame.edgeAt l 5))) ≤ 252 / 100
      rw [f1]
      exact eLe252_sound hc hstd hF hl e6
    have b2 : yeFan ((fFan V E)^[2] (g (Tame.edgeAt l 5))) ≤ 252 / 100 := by
      show yeFan (fFan V E (fFan V E (g (Tame.edgeAt l 5)))) ≤ 252 / 100
      rw [f1, f2]
      exact eLe252_sound hc hstd hF hl e7
    have c0 : Flyspeck.sqrt8 ≤ y4'Fan V E (g (Tame.edgeAt l 5)) := by
      rw [y4'_edgeAt hc hl 4]
      exact dGeS8_sound hc hF d4
    have c1 : Flyspeck.sqrt8 ≤ y4'Fan V E (fFan V E (g (Tame.edgeAt l 5))) := by
      rw [f1, y4'_edgeAt hc hl 5]
      exact dGeS8_sound hc hF d5
    have c2 : Flyspeck.sqrt8 ≤ y4'Fan V E ((fFan V E)^[2] (g (Tame.edgeAt l 5))) := by
      show Flyspeck.sqrt8 ≤ y4'Fan V E (fFan V E (fFan V E (g (Tame.edgeAt l 5))))
      rw [f1, f2, y4'_edgeAt hc hl 6]
      exact dGeS8_sound hc hF d6
    have c3 : Flyspeck.sqrt8 ≤ y4'Fan V E ((fFan V E)^[3] (g (Tame.edgeAt l 5))) := by
      show Flyspeck.sqrt8 ≤ y4'Fan V E (fFan V E (fFan V E (fFan V E (g (Tame.edgeAt l 5)))))
      rw [f1, f2, f3, y4'_edgeAt hc hl 7]
      exact dGeS8_sound hc hF d7
    have c4 : Flyspeck.sqrt8 ≤ y4'Fan V E (fInvFan V E (g (Tame.edgeAt l 5))) := by
      rw [i1, y4'_edgeAt hc hl 3]
      exact dGeS8_sound hc hF d3
    have key := ineq_tau5_diags hmain.2.2.1 hc.1 hd h5 b5 b6 b8 b9 b2 c0 c1 c2 c3 c4
    exact tauRow_hold hc hl (m := 5) (by push_cast; linarith) r hr
  · simp at hr

omit hmain in
/-- `perimZ`. -/
theorem rowsPerimZ_hold (i2 : Flyspeck.r_6170936724) (i3 : Flyspeck.r_5691615370) :
    ∀ r ∈ Tame.rowsPerimZ c l, SRow.Holds r (lpVal g h V E) := by
  intro r hr
  unfold Tame.rowsPerimZ at hr
  split at hr
  · rename_i hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨⟨⟨⟨⟨⟨hlen, e2⟩, e3⟩, e4⟩, e5⟩, d3⟩, d4⟩ := hb
    have hd := lpCond_dartB hc (lpCond_edgeAt hc hl 4).1
    have h4 := (lpCond_edgeAt hc hl 4).2.2.2.trans hlen
    have j1 : fInvFan V E (g (Tame.edgeAt l 4)) = g (Tame.edgeAt l 3) :=
      (lpCond_edgeAt hc hl 3).2.2.1
    have j2 : fInvFan V E (g (Tame.edgeAt l 3)) = g (Tame.edgeAt l 2) :=
      (lpCond_edgeAt hc hl 2).2.2.1
    have f1 : fFan V E (g (Tame.edgeAt l 4)) = g (Tame.edgeAt l 5) := (lpCond_edgeAt hc hl 4).2.1
    have b6 : y6Fan (g (Tame.edgeAt l 4)) ≤ 252 / 100 := eLe252_sound hc hstd hF hl e4
    have b5 : y5Fan V E (g (Tame.edgeAt l 4)) ≤ 252 / 100 := by
      show yeFan (fInvFan V E (g (Tame.edgeAt l 4))) ≤ 252 / 100
      rw [j1]
      exact eLe252_sound hc hstd hF hl e3
    have b8 : y8Fan V E (g (Tame.edgeAt l 4)) ≤ 252 / 100 := by
      show yeFan (fInvFan V E (fInvFan V E (g (Tame.edgeAt l 4)))) ≤ 252 / 100
      rw [j1, j2]
      exact eLe252_sound hc hstd hF hl e2
    have b9 : y9Fan V E (g (Tame.edgeAt l 4)) ≤ 252 / 100 := by
      show yeFan (fFan V E (g (Tame.edgeAt l 4))) ≤ 252 / 100
      rw [f1]
      exact eLe252_sound hc hstd hF hl e5
    have c1 : 3 ≤ y4'Fan V E (g (Tame.edgeAt l 4)) := by
      rw [y4'_edgeAt hc hl 3]
      exact dGe3_sound hc hF d3
    have c2 : 3 ≤ y4'Fan V E (fFan V E (g (Tame.edgeAt l 4))) := by
      rw [f1, y4'_edgeAt hc hl 4]
      exact dGe3_sound hc hF d4
    have key := perimZ i2 i3 hc.1 hd h4 c1 c2 b5 b6 b8 b9
    have k2 : (1059 / 125 : ℝ) ≤ yeFan (g (Tame.edgeAt l 2)) + yeFan (g (Tame.edgeAt l 3)) +
        yeFan (g (Tame.edgeAt l 4)) + yeFan (g (Tame.edgeAt l 5)) := by
      have k : (1059 / 125 : ℝ) ≤
          yeFan (fInvFan V E (fInvFan V E (g (Tame.edgeAt l 4)))) +
            yeFan (fInvFan V E (g (Tame.edgeAt l 4))) +
            yeFan (fInvFan V E (fFan V E (g (Tame.edgeAt l 4)))) +
            yeFan (fFan V E (g (Tame.edgeAt l 4))) := key
      rw [fInv_fFan, j1, j2, f1] at k
      exact k
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    apply holds_le
    simp only [linR_cons, linR_nil]
    rw [lpVal_ye, lpVal_ye, lpVal_ye, lpVal_ye]
    push_cast
    linarith
  · simp at hr

end rows

/-- The rows with conditions on the diagonals hold. -/
theorem diagRows_hold (hc : lpCond L g h V E) (hmain : lpMainEstimate)
    (i2 : Flyspeck.r_6170936724) (i3 : Flyspeck.r_5691615370) {c : Tame.Case}
    (hstd : c.std = true → E = ESTD V) (hF : ∀ f ∈ c.hyps, HypHolds (lpVal g h V E) f) :
    ∀ r ∈ Tame.diagRows L c, SRow.Holds r (lpVal g h V E) := by
  intro r hr
  obtain ⟨l, hl, hr⟩ := List.mem_flatMap.1 hr
  simp only [List.mem_append] at hr
  rcases hr with hr | hr | hr | hr
  · exact rowsTauB4_hold hc hmain hstd hF hl r hr
  · exact rowsTauB5_hold hc hmain hstd hF hl r hr
  · exact rowsTau5h_hold hc hmain hstd hF hl r hr
  · exact rowsPerimZ_hold hc hstd hF hl i2 i3 r hr

/-- The rows of a case hold when its hypotheses do. -/
theorem caseRows2_hold (hc : lpCond L g h V E) (cV : contravening V) (hmain : lpMainEstimate)
    (i2 : Flyspeck.r_6170936724) (i3 : Flyspeck.r_5691615370) {c : Tame.Case}
    (hstd : c.std = true → E = ESTD V) (hF : ∀ f ∈ c.hyps, HypHolds (lpVal g h V E) f) :
    ∀ r ∈ Tame.caseRows2 L c, SRow.Holds r (lpVal g h V E) := by
  intro r hr
  have hF' := closeCase_hold hc cV hF
  rcases List.mem_append.1 hr with hr | hr
  · exact caseRows_hold hc hmain (c := Tame.closeCase L c) hstd hF' r hr
  · exact diagRows_hold hc hmain i2 i3 (c := Tame.closeCase L c) hstd hF' r hr

end Kepler.Sample
