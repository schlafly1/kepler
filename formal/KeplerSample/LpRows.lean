/-
Sample port, stage 33 of `linear_programming_results`: the variables of the linear programs
for lists (`formal_lp/hypermap/ineqs/lp_ineqs_defs.hl`: `list_defs`) and the first rows of the
generated linear programs (`formal_lp/hypermap/ineqs/lp_head_ineqs.hl`).

* `lpVal g h V E`: the value of a variable `Tame.Var` at a packing (`yn_list`, `ln_list`,
  `rho_list`, `ye_list`, `azim_list`, `rhazim_list`, `sol_list`, `tau_list`);
* `SRow.Holds r x`: the values `x` satisfy a real row inside the intervals of `r` (as
  `IRow.Holds` of realfp); `holds_le`, `holds_eqI`, `holds_eqn` for rows with rational
  coefficients;
* `lpCond_node_sum`, `lpCond_face_sum`: a sum over a node or a face of the fan is the sum over
  the darts of the list (`sum_node_list_all`, `sum_face_list_all` of `lp_gen_theory.vhl`);
* `rowsNode_hold`, `rowsDart_hold`, `rowsAzimSum_hold`, `rowsSolSum_hold`, `rowMain_hold`,
  `headRows_hold`: the generated rows hold.
-/
import KeplerSample.LpEntry
import KeplerTame.LpRows

namespace Kepler.Sample
open Set Function Real

/-- The value of a variable of the linear programs. -/
noncomputable def lpVal (g : ℕ × ℕ → Space × Space) (h : ℕ → Space) (V : Set Space)
    (E : Set (Set Space)) : Tame.Var → ℝ
  | .yn i => ynFan (h i)
  | .ln i => lnFan (h i)
  | .rho i => rhoFan (h i)
  | .ye a b => yeFan (g (a, b))
  | .azim a b => azimDart V E (g (a, b))
  | .rhazim a b => rhazimFan V E (g (a, b))
  | .sol a b => solFan V E ((hypermapOfFan V E).face (g (a, b)))
  | .tau a b => tauFan V E ((hypermapOfFan V E).face (g (a, b)))

/-- The values `x` satisfy a real row whose coefficients and right side are in the intervals
of `r`. -/
def SRow.Holds (r : Tame.SRow) (x : Tame.Var → ℝ) : Prop :=
  ∃ (c : List ℝ) (β : ℝ),
    List.Forall₂ (fun (p : Tame.Var × ℚ × ℚ) (ck : ℝ) => (p.2.1 : ℝ) ≤ ck ∧ ck ≤ (p.2.2 : ℝ))
      r.es c ∧ (r.lo : ℝ) ≤ β ∧ β ≤ (r.hi : ℝ) ∧
    if r.eq then (List.zipWith (fun p ck => ck * x p.1) r.es c).sum = β
    else (List.zipWith (fun p ck => ck * x p.1) r.es c).sum ≤ β

/-- `Σ a x` for rational coefficients. -/
noncomputable def linR (a : List (Tame.Var × ℚ)) (x : Tame.Var → ℝ) : ℝ :=
  (a.map fun p => (p.2 : ℝ) * x p.1).sum

theorem linR_nil (x : Tame.Var → ℝ) : linR [] x = 0 := rfl

theorem linR_cons (p : Tame.Var × ℚ) (a : List (Tame.Var × ℚ)) (x : Tame.Var → ℝ) :
    linR (p :: a) x = (p.2 : ℝ) * x p.1 + linR a x := by
  simp [linR]

theorem linR_append (a b : List (Tame.Var × ℚ)) (x : Tame.Var → ℝ) :
    linR (a ++ b) x = linR a x + linR b x := by
  simp [linR]

theorem linR_map_one {γ : Type*} (l : List γ) (v : γ → Tame.Var) (x : Tame.Var → ℝ) :
    linR (l.map fun d => (v d, (1 : ℚ))) x = (l.map fun d => x (v d)).sum := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    rw [List.map_cons, linR_cons, ih, List.map_cons, List.sum_cons]
    push_cast
    ring

theorem linR_map_neg_one {γ : Type*} (l : List γ) (v : γ → Tame.Var) (x : Tame.Var → ℝ) :
    linR (l.map fun d => (v d, (-1 : ℚ))) x = -(l.map fun d => x (v d)).sum := by
  induction l with
  | nil => simp [linR]
  | cons d l ih =>
    rw [List.map_cons, linR_cons, ih, List.map_cons, List.sum_cons]
    push_cast
    ring

theorem pt_aux (a : List (Tame.Var × ℚ)) (x : Tame.Var → ℝ) :
    List.Forall₂ (fun (p : Tame.Var × ℚ × ℚ) (ck : ℝ) => (p.2.1 : ℝ) ≤ ck ∧ ck ≤ (p.2.2 : ℝ))
        (a.map fun p => (p.1, p.2, p.2)) (a.map fun p => (p.2 : ℝ)) ∧
      (List.zipWith (fun (p : Tame.Var × ℚ × ℚ) (ck : ℝ) => ck * x p.1)
        (a.map fun p => (p.1, p.2, p.2)) (a.map fun p => (p.2 : ℝ))).sum = linR a x := by
  induction a with
  | nil => exact ⟨List.Forall₂.nil, rfl⟩
  | cons p a ih =>
    refine ⟨List.Forall₂.cons ⟨le_rfl, le_rfl⟩ ih.1, ?_⟩
    rw [List.map_cons, List.map_cons, List.zipWith_cons_cons, List.sum_cons, ih.2, linR_cons]

/-- A row `Σ a x ≤ t` holds. -/
theorem holds_le {a : List (Tame.Var × ℚ)} {t : ℚ} {x : Tame.Var → ℝ} (h : linR a x ≤ t) :
    SRow.Holds (Tame.SRow.le a t) x := by
  refine ⟨_, (t : ℝ), (pt_aux a x).1, le_rfl, le_rfl, ?_⟩
  simp only [Tame.SRow.le, Bool.false_eq_true, ↓reduceIte]
  rw [(pt_aux a x).2]
  exact h

/-- A row `Σ a x = β`, `lo ≤ β ≤ hi`, holds. -/
theorem holds_eqI {a : List (Tame.Var × ℚ)} {lo hi : ℚ} {x : Tame.Var → ℝ}
    (h1 : (lo : ℝ) ≤ linR a x) (h2 : linR a x ≤ (hi : ℝ)) :
    SRow.Holds (Tame.SRow.eqI a lo hi) x := by
  refine ⟨_, linR a x, (pt_aux a x).1, h1, h2, ?_⟩
  simp only [Tame.SRow.eqI, ↓reduceIte]
  exact (pt_aux a x).2

/-- A row `Σ a x = t` holds. -/
theorem holds_eqn {a : List (Tame.Var × ℚ)} {t : ℚ} {x : Tame.Var → ℝ} (h : linR a x = t) :
    SRow.Holds (Tame.SRow.eqn a t) x :=
  holds_eqI (le_of_eq h.symm) (le_of_eq h)

/-! ### The lists of the generator -/

theorem dedupB_eq (l : List ℕ) :
    Tame.dedupB l = @List.dedup ℕ (fun a b => Classical.propDecidable (a = b)) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold Tame.dedupB
    by_cases ha : a ∈ l
    · simp only [ha, ↓reduceIte]
      rw [ih]
      exact (@List.dedup_cons_of_mem ℕ (fun a b => Classical.propDecidable (a = b)) a l ha).symm
    · simp only [ha, ↓reduceIte]
      rw [ih]
      exact (@List.dedup_cons_of_notMem ℕ (fun a b => Classical.propDecidable (a = b)) a l ha).symm

theorem elemList_eq (L : List (List ℕ)) : Tame.elemList L = listOfElements L :=
  dedupB_eq _

theorem piLo_lt : ((Tame.piLo : ℚ) : ℝ) < π := by
  have := pi_gt_d6
  unfold Tame.piLo
  push_cast
  norm_num at this ⊢
  exact this

theorem piHi_gt : π < ((Tame.piHi : ℚ) : ℝ) := by
  have := pi_lt_d6
  unfold Tame.piHi
  push_cast
  norm_num at this ⊢
  exact this

variable {L : List (List ℕ)} {g : ℕ × ℕ → Space × Space} {h : ℕ → Space} {V : Set Space}
  {E : Set (Set Space)}

theorem lpCond_elem (hc : lpCond L g h V E) {i : ℕ} (hi : i ∈ Tame.elemList L) : h i ∈ V := by
  rw [elemList_eq] at hi
  exact hc.2.2.2.2.1.mapsTo hi

theorem lpCond_dartB (hc : lpCond L g h V E) {d : ℕ × ℕ} (hd : d ∈ Tame.dartList L) :
    g d ∈ dartsOfHyp E V := by
  rw [dartList_eq] at hd
  exact lpCond_dart hc hd

/-- The darts of the list at a node. -/
theorem nodeDarts_eq (L : List (List ℕ)) (i : ℕ) :
    {d | d ∈ Tame.nodeDarts L i} = {d | d ∈ dartsOfList L ∧ d.1 = i} := by
  ext d
  simp [Tame.nodeDarts, dartList_eq, dartsOfList]

/-- A sum over a node of the fan is the sum over the darts of the list at the node. -/
theorem lpCond_node_sum (hc : lpCond L g h V E) {i : ℕ} (hi : i ∈ Tame.elemList L)
    (w : Space × Space → ℝ) :
    ∃ d ∈ dartsOfList L, d.1 = i ∧
      ∑ᶠ x ∈ (hypermapOfFan V E).node (g d), w x =
        ((Tame.nodeDarts L i).map fun d => w (g d)).sum := by
  have hg := hc.2.1
  rw [elemList_eq] at hi
  obtain ⟨d, hd, rfl⟩ := elem_dart hg hi
  refine ⟨d, hd, rfl, ?_⟩
  have hdH : d ∈ (hypermapOfList L).dart := by
    rw [(good_elms hg).1]
    exact hd
  have hiso : (hypermapOfList L).IsoMap (hypermapOfFan V E) g := hc.2.2.2.1
  rw [Hypermap.node_iso hiso hdH,
    finsum_mem_image (hiso.1.injOn.mono ((hypermapOfList L).node_subset hdH)),
    list_node_eq hg hc.2.2.1 hd, ← nodeDarts_eq]
  have hnd : (Tame.nodeDarts L d.1).Nodup := by
    unfold Tame.nodeDarts
    rw [dartList_eq]
    exact hg.1.filter _
  exact finsum_list hnd fun d => w (g d)

theorem pr_zero_cons (a b : ℕ) (t : List ℕ) : pr (a :: b :: t) 0 = (a, b) := by
  apply Prod.ext
  · show cyc (a :: b :: t) 0 = a
    rw [cyc_at 0 (by simp) (by simp)]
    rfl
  · show cyc (a :: b :: t) (0 + 1) = b
    rw [cyc_at 1 (by simp) (by simp)]
    rfl

/-- A sum over a face of the fan is the sum over the darts of the face of the list. -/
theorem lpCond_face_sum (hc : lpCond L g h V E) {a b : ℕ} {t : List ℕ}
    (hl : a :: b :: t ∈ L) (w : Space × Space → ℝ) :
    (a, b) ∈ dartsOfList L ∧
      (hypermapOfFan V E).face (g (a, b)) ∈ (hypermapOfFan V E).faceSet ∧
      ((hypermapOfFan V E).face (g (a, b))).ncard = (a :: b :: t).length ∧
      ∑ᶠ x ∈ (hypermapOfFan V E).face (g (a, b)), w x =
        ((Tame.facePairs (a :: b :: t)).map fun d => w (g d)).sum := by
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
  refine ⟨hd, ⟨g (a, b), hiso.1.mapsTo hdH, rfl⟩, ?_, ?_⟩
  · rw [Hypermap.face_card hiso hdH, hface, faceDarts_ncard hg hl]
  · rw [Hypermap.face_iso hiso hdH,
      finsum_mem_image (hiso.1.injOn.mono ((hypermapOfList L).face_sub hdH)), hface,
      facePairs_eq]
    exact finsum_list (pairs_nodup hg hl) fun d => w (g d)

/-! ### The rows hold -/

/-- `yn_lo`, `yn_hi`, `ln_def`. -/
theorem rowsNode_hold (hc : lpCond L g h V E) :
    ∀ r ∈ Tame.rowsNode L, SRow.Holds r (lpVal g h V E) := by
  intro r hr
  obtain ⟨i, hi, hr⟩ := List.mem_flatMap.1 hr
  have hv := lpCond_elem hc hi
  have hsub := hc.1.2.2.2.1
  have h1 := yn_lo hsub hv
  have h2 := yn_hi hsub hv
  have h3 := ln_def hsub hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · apply holds_le
    simp only [linR_cons, linR_nil, lpVal]
    push_cast
    linarith
  · apply holds_le
    simp only [linR_cons, linR_nil, lpVal]
    push_cast
    linarith
  · apply holds_eqn
    simp only [linR_cons, linR_nil, lpVal]
    rw [h3]
    push_cast
    ring

/-- `ye_lo`, `edge_sym`, `azim_lo`, `azim_hi`, `RHA`. -/
theorem rowsDart_hold (hc : lpCond L g h V E) :
    ∀ r ∈ Tame.rowsDart L, SRow.Holds r (lpVal g h V E) := by
  intro r hr
  obtain ⟨d, hd, hr⟩ := List.mem_flatMap.1 hr
  have hD := lpCond_dartB hc hd
  have hlp := hc.1
  have h1 := ye_lo hlp hD
  have h2 := azim_lo hlp hD
  have h3 := azim_hi hlp hD
  have h4 := RHA hlp hD
  have h5 := piHi_gt
  have hsym : yeFan (g (d.1, d.2)) = yeFan (g (d.2, d.1)) := by
    rw [hc.2.2.2.2.2.1, hc.2.2.2.2.2.1]
    exact dist_comm _ _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · apply holds_le
    simp only [linR_cons, linR_nil, lpVal]
    push_cast
    linarith
  · apply holds_eqn
    simp only [linR_cons, linR_nil, lpVal]
    rw [hsym]
    push_cast
    ring
  · apply holds_le
    simp only [linR_cons, linR_nil, lpVal]
    push_cast
    linarith
  · apply holds_le
    simp only [linR_cons, linR_nil, lpVal]
    push_cast
    linarith
  · apply holds_le
    simp only [linR_cons, linR_nil, lpVal]
    push_cast
    linarith

/-- `azim_sum`. -/
theorem rowsAzimSum_hold (hc : lpCond L g h V E) :
    ∀ r ∈ Tame.rowsAzimSum L, SRow.Holds r (lpVal g h V E) := by
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
  obtain ⟨d, hd, -, hs⟩ := lpCond_node_sum hc hi (azimDart V E)
  have hD : ((g d).1, (g d).2) ∈ dartsOfHyp E V := lpCond_dart hc hd
  have h1 : ∑ᶠ x ∈ (hypermapOfFan V E).node (g d), azimDart V E x = 2 * π := azim_sum hc.1 hD
  have e : linR ((Tame.nodeDarts L i).map fun d => (Tame.Var.azim d.1 d.2, (1 : ℚ)))
      (lpVal g h V E) = 2 * π := by
    rw [linR_map_one, ← h1, hs]
    rfl
  have h2 := piLo_lt
  have h3 := piHi_gt
  apply holds_eqI
  · rw [e]
    push_cast
    linarith
  · rw [e]
    push_cast
    linarith

/-- `sol_sum`. -/
theorem rowsSolSum_hold (hc : lpCond L g h V E) :
    ∀ r ∈ Tame.rowsSolSum L, SRow.Holds r (lpVal g h V E) := by
  intro r hr
  obtain ⟨l, hl, hr⟩ := List.mem_flatMap.1 hr
  match l, hl, hr with
  | [], _, hr => simp [Tame.rowSolSum] at hr
  | [_], _, hr => simp [Tame.rowSolSum] at hr
  | a :: b :: t, hl, hr =>
    simp only [Tame.rowSolSum, List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    obtain ⟨-, hf, hcard, hs⟩ := lpCond_face_sum hc hl (azimDart V E)
    have h1 := sol_sum hc.1 hf
    rw [hcard, hs] at h1
    have e : linR (((Tame.facePairs (a :: b :: t)).map fun d =>
        (Tame.Var.azim d.1 d.2, (1 : ℚ))) ++ [(Tame.Var.sol a b, -1)]) (lpVal g h V E) =
        (((a :: b :: t).length - 2 : ℕ) : ℝ) * π := by
      rw [linR_append, linR_map_one, linR_cons, linR_nil]
      have e1 : ((Tame.facePairs (a :: b :: t)).map fun d =>
          lpVal g h V E (Tame.Var.azim d.1 d.2)) =
          (Tame.facePairs (a :: b :: t)).map fun d => azimDart V E (g d) := rfl
      rw [e1, h1]
      simp only [lpVal, List.length_cons]
      push_cast
      ring
    have h2 := piLo_lt
    have h3 := piHi_gt
    have h4 : (0 : ℝ) ≤ (((a :: b :: t).length - 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    apply holds_eqI
    · rw [e]
      push_cast
      exact mul_le_mul_of_nonneg_left h2.le h4
    · rw [e]
      push_cast
      exact mul_le_mul_of_nonneg_left h3.le h4

/-- `main`. -/
theorem rowMain_hold (hc : lpCond L g h V E) (cV : contravening V) :
    SRow.Holds (Tame.rowMain L) (lpVal g h V E) := by
  have h1 := lnsum_ineq cV hc.2.2.2.2.1
  apply holds_le
  rw [linR_map_neg_one, elemList_eq]
  have e : ((listOfElements L).map fun i => lpVal g h V E (Tame.Var.ln i)) =
      (listOfElements L).map (lnList h) := rfl
  rw [e]
  push_cast
  linarith

/-- The rows of every case hold at a contravening packing. -/
theorem headRows_hold (hc : lpCond L g h V E) (cV : contravening V) :
    ∀ r ∈ Tame.headRows L, SRow.Holds r (lpVal g h V E) := by
  intro r hr
  simp only [Tame.headRows, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (((hr | hr) | hr) | hr) | rfl
  · exact rowsNode_hold hc r hr
  · exact rowsDart_hold hc r hr
  · exact rowsAzimSum_hold hc r hr
  · exact rowsSolSum_hold hc r hr
  · exact rowMain_hold hc cV

end Kepler.Sample
