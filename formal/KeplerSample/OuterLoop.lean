/-
Sample port, stage 7 of `restricted_hypermaps_are_planegraphs_v4`: `AUQTZYZ_list`
(`tame/AUQTZYZ_list.hl`): a face of the list has a loop on its other side, and the two make a
normal family whose quotient is the face and its reverse.

Not Flyspeck's proof (which goes through `AUQTZYZ` for hypermaps).  The loop is the orbit of the
map `outerStep`: at a dart `x` whose opposite is in the face take the face map, otherwise take
the face map of the opposite dart (the inverse of the node map).  It starts at a dart of the
node of the last entry of the face.

* `FaceCtx`: a face `l` of a good list with a restricted hypermap;
* `outerStep`, `OuterSet`, `outerLoop`;
* `cover`: the loop has all the darts at the nodes of the face that are not in the face;
* `outer_normal`: the family is normal;
* `outer_core`: the core of the loop is the reversed face;
* `auqtzyz_list`.
-/
import KeplerSample.OrbitList

namespace Kepler.Sample
open Set Function

/-- A face of a good list with a restricted hypermap. -/
structure FaceCtx (L : List (List ℕ)) (l : List ℕ) : Prop where
  hg : GoodList L
  hn : GoodListNodes L
  hr : (hypermapOfList L).IsRestricted
  hl : l ∈ L

/-- The step of the loop on the other side of the face `l`. -/
noncomputable def outerStep (L : List (List ℕ)) (l : List ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  if eList x ∈ listPairs l then fList L x else fList L (eList x)

/-- The darts at the nodes of the face that are not in the face. -/
def OuterSet (L : List (List ℕ)) (l : List ℕ) : Set (ℕ × ℕ) :=
  {x | x ∈ dartsOfList L ∧ x ∉ listPairs l ∧ x.1 ∈ l}

/-- The loop on the other side of the face `l`. -/
noncomputable def outerLoop (L : List (List ℕ)) (l : List ℕ) : List (ℕ × ℕ) :=
  orbList (outerStep L l) (fList L (eList (pr l (-1))))

section
variable {L : List (List ℕ)} {l : List ℕ}

theorem outerStep_pos {x : ℕ × ℕ} (h : eList x ∈ listPairs l) :
    outerStep L l x = fList L x := by
  unfold outerStep
  simp [h]

theorem outerStep_neg {x : ℕ × ℕ} (h : eList x ∉ listPairs l) :
    outerStep L l x = fList L (eList x) := by
  unfold outerStep
  simp [h]

namespace FaceCtx

theorem l_ne (c : FaceCtx L l) : l ≠ [] := c.hg.2.1 l c.hl

theorem l_nd (c : FaceCtx L l) : l.Nodup :=
  (simple_hypermap_uniq c.hg c.hn).1 c.hr.2.2.2.2.1 l c.hl

theorem hend (c : FaceCtx L l) : (hypermapOfList L).IsEdgeNondegenerate := c.hr.2.2.2.2.2.2.1

theorem hnn (c : FaceCtx L l) : (hypermapOfList L).IsNodeNondegenerate :=
  c.hr.2.2.2.2.2.2.2.1

theorem F_pr (c : FaceCtx L l) (j : ℤ) : pr l j ∈ listPairs l :=
  (mem_listPairs c.l_ne).2 ⟨j, rfl⟩

theorem F_darts (c : FaceCtx L l) {d : ℕ × ℕ} (hd : d ∈ listPairs l) : d ∈ dartsOfList L := by
  obtain ⟨j, rfl⟩ := (mem_listPairs c.l_ne).1 hd
  exact pr_mem c.hg c.hl j

theorem F_fst_mem (c : FaceCtx L l) {d : ℕ × ℕ} (hd : d ∈ listPairs l) : d.1 ∈ l := by
  obtain ⟨j, rfl⟩ := (mem_listPairs c.l_ne).1 hd
  exact cyc_mem c.l_ne j

theorem F_snd_mem (c : FaceCtx L l) {d : ℕ × ℕ} (hd : d ∈ listPairs l) : d.2 ∈ l := by
  obtain ⟨j, rfl⟩ := (mem_listPairs c.l_ne).1 hd
  exact cyc_mem c.l_ne (j + 1)

theorem F_fst (c : FaceCtx L l) {d d' : ℕ × ℕ} (hd : d ∈ listPairs l) (hd' : d' ∈ listPairs l)
    (h : d.1 = d'.1) : d = d' := by
  obtain ⟨j, rfl⟩ := (mem_listPairs c.l_ne).1 hd
  obtain ⟨j', rfl⟩ := (mem_listPairs c.l_ne).1 hd'
  exact pr_eq_of_cyc c.l_ne c.l_nd h

theorem F_f (c : FaceCtx L l) {d : ℕ × ℕ} (hd : d ∈ listPairs l) : fList L d ∈ listPairs l := by
  obtain ⟨j, rfl⟩ := (mem_listPairs c.l_ne).1 hd
  rw [fList_pr c.hg c.hl]
  exact c.F_pr _

theorem F_f_inv (c : FaceCtx L l) {x : ℕ × ℕ} (hx : x ∈ dartsOfList L)
    (h : fList L x ∈ listPairs l) : x ∈ listPairs l := by
  obtain ⟨j, hj⟩ := (mem_listPairs c.l_ne).1 h
  have e : fList L x = fList L (pr l (j - 1)) := by
    rw [fList_pr c.hg c.hl, sub_add_cancel]
    exact hj
  rw [fList_inj c.hg hx (pr_mem c.hg c.hl _) e]
  exact c.F_pr _

theorem F_snd (c : FaceCtx L l) {d d' : ℕ × ℕ} (hd : d ∈ listPairs l)
    (hd' : d' ∈ listPairs l) (h : d.2 = d'.2) : d = d' := by
  refine fList_inj c.hg (c.F_darts hd) (c.F_darts hd') (c.F_fst (c.F_f hd) (c.F_f hd') ?_)
  rw [fList_fst c.hg (c.F_darts hd), fList_fst c.hg (c.F_darts hd'), h]

theorem m_mem (c : FaceCtx L l) {x : ℕ × ℕ} (hx : x ∈ dartsOfList L) :
    fList L (eList x) ∈ dartsOfList L := fList_mem c.hg (eList_mem c.hg hx)

theorem m_inj (c : FaceCtx L l) {x y : ℕ × ℕ} (hx : x ∈ dartsOfList L)
    (hy : y ∈ dartsOfList L) (h : fList L (eList x) = fList L (eList y)) : x = y := by
  have := fList_inj c.hg (eList_mem c.hg hx) (eList_mem c.hg hy) h
  exact congrArg eList this

theorem node_m (c : FaceCtx L l) {y : ℕ × ℕ} (hy : y ∈ dartsOfList L) :
    (hypermapOfList L).nodeMap (fList L (eList y)) = y := by
  rw [node_fList c.hg (eList_mem c.hg hy)]
  rfl

theorem dart_mem (c : FaceCtx L l) {y : ℕ × ℕ} (hy : y ∈ dartsOfList L) :
    y ∈ (hypermapOfList L).dart := by
  rw [(good_elms c.hg).1]
  exact hy

/-- The next dart at the node of a dart of the face is not in the face. -/
theorem F_m_notin (c : FaceCtx L l) {d : ℕ × ℕ} (hd : d ∈ listPairs l) :
    fList L (eList d) ∉ listPairs l := by
  intro h
  have e : fList L (eList d) = d := c.F_fst h hd (nfun_fst c.hg (c.F_darts hd))
  have := c.node_m (c.F_darts hd)
  rw [e] at this
  exact c.hnn d (c.dart_mem (c.F_darts hd)) this

/-- The opposite of a dart of the face is not in the face. -/
theorem F_e_notin (c : FaceCtx L l) {d : ℕ × ℕ} (hd : d ∈ listPairs l) :
    eList d ∉ listPairs l := by
  intro h
  have e : eList d = fList L d := c.F_fst h (c.F_f hd) (by
    rw [fList_fst c.hg (c.F_darts hd)]
    rfl)
  have := node_fList c.hg (c.F_darts hd)
  rw [e] at this
  exact c.hnn (fList L d) (c.dart_mem (fList_mem c.hg (c.F_darts hd))) this

/-! ### The step -/

theorem step_mem (c : FaceCtx L l) {x : ℕ × ℕ} (hx : x ∈ OuterSet L l) :
    outerStep L l x ∈ OuterSet L l := by
  obtain ⟨hD, hF, h1⟩ := hx
  by_cases h : eList x ∈ listPairs l
  · rw [outerStep_pos h]
    refine ⟨fList_mem c.hg hD, fun hf => hF (c.F_f_inv hD hf), ?_⟩
    rw [fList_fst c.hg hD]
    exact c.F_fst_mem h
  · rw [outerStep_neg h]
    refine ⟨c.m_mem hD, fun hf => h (c.F_f_inv (eList_mem c.hg hD) hf), ?_⟩
    have := nfun_fst c.hg hD
    rw [comp_apply] at this
    rw [this]
    exact h1

theorem step_inj (c : FaceCtx L l) {x y : ℕ × ℕ} (hx : x ∈ OuterSet L l)
    (hy : y ∈ OuterSet L l) (h : outerStep L l x = outerStep L l y) : x = y := by
  obtain ⟨hxD, hxF, -⟩ := hx
  obtain ⟨hyD, hyF, -⟩ := hy
  by_cases h1 : eList x ∈ listPairs l <;> by_cases h2 : eList y ∈ listPairs l
  · rw [outerStep_pos h1, outerStep_pos h2] at h
    exact fList_inj c.hg hxD hyD h
  · rw [outerStep_pos h1, outerStep_neg h2] at h
    have e := fList_inj c.hg hxD (eList_mem c.hg hyD) h
    rw [e] at h1
    exact absurd h1 hyF
  · rw [outerStep_neg h1, outerStep_pos h2] at h
    have e := fList_inj c.hg (eList_mem c.hg hxD) hyD h
    rw [← e] at h2
    exact absurd h2 hxF
  · rw [outerStep_neg h1, outerStep_neg h2] at h
    exact c.m_inj hxD hyD h

theorem step_one (L : List (List ℕ)) (l : List ℕ) (x : ℕ × ℕ) :
    OneStepList L x (outerStep L l x) := by
  by_cases h : eList x ∈ listPairs l
  · rw [outerStep_pos h]
    exact Or.inl rfl
  · rw [outerStep_neg h]
    exact Or.inr rfl

theorem x0_mem (c : FaceCtx L l) : fList L (eList (pr l (-1))) ∈ OuterSet L l := by
  refine ⟨c.m_mem (pr_mem c.hg c.hl _), c.F_m_notin (c.F_pr _), ?_⟩
  have := nfun_fst c.hg (pr_mem c.hg c.hl (-1))
  rw [comp_apply] at this
  rw [this]
  exact cyc_mem c.l_ne _

theorem periodic (c : FaceCtx L l) :
    fList L (eList (pr l (-1))) ∈ periodicPts (outerStep L l) := by
  obtain ⟨K, hK, h⟩ := exists_period_inj (listOfDarts L) (S := OuterSet L l)
    (fun x hx => hx.1) (fun x hx => c.step_mem hx) (fun x hx y hy h => c.step_inj hx hy h)
    c.x0_mem
  exact mk_mem_periodicPts hK h

theorem loop_sub (c : FaceCtx L l) {y : ℕ × ℕ} (hy : y ∈ outerLoop L l) :
    y ∈ OuterSet L l := by
  obtain ⟨k, rfl⟩ := ((orbList_facts c.periodic).2.2.2.2 y).1 hy
  exact iterate_mem (fun x hx => c.step_mem hx) c.x0_mem k

/-! ### The darts at a node -/

theorem iter_fst (c : FaceCtx L l) {d : ℕ × ℕ} (hd : d ∈ dartsOfList L) (k : ℕ) :
    ((fList L ∘ eList)^[k] d).1 = d.1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', nfun_fst c.hg (iterate_mem (σ := fList L ∘ eList) (fun x hx => c.m_mem hx) hd k), ih]

/-- A dart at the node of `d` is reached from `d` by the inverse of the node map. -/
theorem node_iter (c : FaceCtx L l) {d y : ℕ × ℕ} (hd : d ∈ dartsOfList L)
    (hy : y ∈ dartsOfList L) (h1 : y.1 = d.1) : ∃ j, (fList L ∘ eList)^[j] d = y := by
  have hmap : ∀ x ∈ dartsOfList L, (fList L ∘ eList) x ∈ dartsOfList L := fun x hx => c.m_mem hx
  have hinj : ∀ x ∈ dartsOfList L, ∀ z ∈ dartsOfList L,
      (fList L ∘ eList) x = (fList L ∘ eList) z → x = z := fun x hx z hz h => c.m_inj hx hz h
  have hyn : y ∈ (hypermapOfList L).node d := by
    rw [list_node_eq c.hg c.hn hd]
    exact ⟨hy, h1⟩
  obtain ⟨k, -, e⟩ := hyn
  have hM : ∀ z ∈ dartsOfList L, (hypermapOfList L).faceMap ((hypermapOfList L).edgeMap z) =
      (fList L ∘ eList) z := by
    intro z hz
    rw [edge_dart c.hg hz, (good_elms c.hg).2.2.2, res_mem (eList_mem c.hg hz)]
    rfl
  have hMk : ∀ k : ℕ, ∀ z ∈ dartsOfList L,
      (fun z => (hypermapOfList L).faceMap ((hypermapOfList L).edgeMap z))^[k] z =
        (fList L ∘ eList)^[k] z := by
    intro k
    induction k with
    | zero => intro z _; rfl
    | succ k ih =>
      intro z hz
      rw [iterate_succ_apply, iterate_succ_apply, hM z hz]
      exact ih _ (hmap z hz)
  have hli : LeftInverse (fun z => (hypermapOfList L).faceMap ((hypermapOfList L).edgeMap z))
      (hypermapOfList L).nodeMap := fun z => (hypermapOfList L).face_edge_node z
  have h2 : (fList L ∘ eList)^[k] y = d := by
    rw [← hMk k y hy, e]
    exact (hli.iterate k) d
  obtain ⟨K, hK, hper⟩ := exists_period_inj (listOfDarts L) (S := dartsOfList L)
    (fun x hx => hx) hmap hinj hd
  have hle : k ≤ K * k := Nat.le_mul_of_pos_left k hK
  have h3 : (fList L ∘ eList)^[k] ((fList L ∘ eList)^[K * k - k] d) =
      (fList L ∘ eList)^[k] y := by
    rw [← iterate_add_apply, Nat.add_sub_cancel' hle, h2, iterate_mul]
    exact iterate_fixed hper k
  exact ⟨K * k - k, iterate_inj hmap hinj k _ (iterate_mem hmap hd _) _ hy h3⟩

/-! ### The loop has all the darts -/

theorem loop_step (c : FaceCtx L l) {y : ℕ × ℕ} (hy : y ∈ outerLoop L l) :
    outerStep L l y ∈ outerLoop L l := ((orbList_facts c.periodic).2.2.2.1 y hy).1

theorem cover_node (c : FaceCtx L l) {d y : ℕ × ℕ} (hd : d ∈ listPairs l)
    (hmd : fList L (eList d) ∈ outerLoop L l) (hy : y ∈ OuterSet L l) (h1 : y.1 = d.1) :
    y ∈ outerLoop L l := by
  classical
  have hdD := c.F_darts hd
  have hex := c.node_iter hdD hy.1 h1
  have hj0 := Nat.find_spec hex
  have hmin := fun j (h : j < Nat.find hex) => Nat.find_min hex h
  have hpos : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0] at hj0
    exact hy.2.1 (hj0 ▸ hd)
  have claim : ∀ j', 1 ≤ j' → j' ≤ Nat.find hex →
      (fList L ∘ eList)^[j'] d ∈ outerLoop L l := by
    intro j' h1'
    induction j', h1' using Nat.le_induction with
    | base => intro _; exact hmd
    | succ j' _ ih =>
      intro hle
      have hx := ih (by omega)
      have hne : eList ((fList L ∘ eList)^[j'] d) ∉ listPairs l := by
        intro he
        have hF : (fList L ∘ eList)^[j' + 1] d ∈ listPairs l := by
          rw [iterate_succ_apply']
          exact c.F_f he
        have e := c.F_fst hF hd (c.iter_fst hdD _)
        have e2 : (fList L ∘ eList)^[Nat.find hex - (j' + 1) + (j' + 1)] d = y := by
          rw [Nat.sub_add_cancel hle]
          exact hj0
        rw [iterate_add_apply, e] at e2
        exact hmin _ (by omega) e2
      have := c.loop_step hx
      rw [outerStep_neg hne] at this
      rw [iterate_succ_apply']
      exact this
  have := claim _ (by omega) (Nat.le_refl _)
  rwa [hj0] at this

theorem cover_prev (c : FaceCtx L l) (i : ℤ)
    (h : fList L (eList (pr l i)) ∈ outerLoop L l) :
    fList L (eList (pr l (i - 1))) ∈ outerLoop L l := by
  have hyS : eList (pr l (i - 1)) ∈ OuterSet L l :=
    ⟨eList_mem c.hg (pr_mem c.hg c.hl _), c.F_e_notin (c.F_pr _), cyc_mem c.l_ne _⟩
  have h1 : (eList (pr l (i - 1))).1 = (pr l i).1 := by
    show cyc l (i - 1 + 1) = cyc l i
    rw [sub_add_cancel]
  have hy := c.cover_node (c.F_pr i) h hyS h1
  have := c.loop_step hy
  rwa [outerStep_pos (c.F_pr (i - 1))] at this

theorem cover_F (c : FaceCtx L l) {d : ℕ × ℕ} (hd : d ∈ listPairs l) :
    fList L (eList d) ∈ outerLoop L l := by
  have h0 : fList L (eList (pr l (-1))) ∈ outerLoop L l :=
    List.mem_of_mem_head? (orbList_facts c.periodic).2.2.1
  have hall : ∀ t : ℕ, fList L (eList (pr l (-1 - (t : ℤ)))) ∈ outerLoop L l := by
    intro t
    induction t with
    | zero => simpa using h0
    | succ t ih =>
      have := c.cover_prev _ ih
      rwa [show (-1 : ℤ) - (t : ℤ) - 1 = -1 - ((t + 1 : ℕ) : ℤ) by push_cast; ring] at this
  obtain ⟨j, rfl⟩ := (mem_listPairs c.l_ne).1 hd
  obtain ⟨k, q, -, hq⟩ := idx_exists (List.length_pos_iff.2 c.l_ne) (-1 - j)
  have e : pr l (-1 - (k : ℤ)) = pr l j :=
    pr_congr ⟨-q, by linear_combination (-1 : ℤ) * hq⟩
  rw [← e]
  exact hall k

theorem cover (c : FaceCtx L l) {y : ℕ × ℕ} (hy : y ∈ OuterSet L l) : y ∈ outerLoop L l := by
  obtain ⟨j, hj⟩ := exists_cyc hy.2.2
  exact c.cover_node (c.F_pr j) (c.cover_F (c.F_pr j)) hy hj.symm

/-! ### The family is normal -/

theorem getLastD_mem {s : List (ℕ × ℕ)} (hs : s ≠ []) : s.getLastD default ∈ s :=
  (lasts_sublist id s).subset (lasts_last id s hs)

theorem loop_next (c : FaceCtx L l) {y : ℕ × ℕ} (hy : y ∈ outerLoop L l) :
    nextEl (outerLoop L l) y = outerStep L l y := ((orbList_facts c.periodic).2.2.2.1 y hy).2

/-- `AUQTZYZ_list`, the family is normal. -/
theorem outer_normal (c : FaceCtx L l) : NormalList L [listPairs l, outerLoop L l] := by
  have hrn : (outerLoop L l).Nodup := (orbList_facts c.periodic).1
  have hrne : outerLoop L l ≠ [] := (orbList_facts c.periodic).2.1
  have hhead : (outerLoop L l).head? = some (fList L (eList (pr l (-1)))) :=
    (orbList_facts c.periodic).2.2.1
  have hF := finalList_face c.hg c.hl
  have hFne : listPairs l ≠ [] := by
    intro e
    apply c.l_ne
    apply List.eq_nil_of_length_eq_zero
    rw [← listPairs_length, e]
    rfl
  have hflat : [listPairs l, outerLoop L l].flatten = listPairs l ++ outerLoop L l := by simp
  have hcases : ∀ s ∈ [listPairs l, outerLoop L l], s = listPairs l ∨ s = outerLoop L l := by
    intro s hs
    simpa using hs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hflat]
    exact (pairs_nodup c.hg c.hl).append hrn fun a h1 h2 => (c.loop_sub h2).2.1 h1
  · intro s hs
    rcases hcases s hs with rfl | rfl
    · exact hFne
    · exact hrne
  · intro s hs
    rcases hcases s hs with rfl | rfl
    · exact (hF _ (getLastD_mem hFne)).symm
    · have hy := getLastD_mem hrne
      show nextEl (outerLoop L l) ((outerLoop L l).getLastD default) = _
      have hnext := nextEl_last hrn hrne (default : ℕ × ℕ)
      have hhd : (outerLoop L l).headD default = fList L (eList (pr l (-1))) := by
        rw [List.headD_eq_head?_getD]
        show ((outerLoop L l).head?).getD default = _
        rw [hhead]
        rfl
      rw [c.loop_next hy, hhd] at hnext
      rw [c.loop_next hy]
      by_cases he : eList ((outerLoop L l).getLastD default) ∈ listPairs l
      · exact outerStep_pos he
      · rw [outerStep_neg he] at hnext
        have := c.m_inj (c.loop_sub hy).1 (pr_mem c.hg c.hl _) hnext
        exact absurd (this ▸ c.F_pr (-1)) (c.loop_sub hy).2.1
  · intro s hs
    rcases hcases s hs with rfl | rfl
    · intro x hx
      exact ⟨c.F_darts hx, Or.inl (hF x hx).symm⟩
    · intro x hx
      refine ⟨(c.loop_sub hx).1, ?_⟩
      rw [c.loop_next hx]
      exact step_one L l x
  · intro d hd y hy
    rw [hflat] at hd ⊢
    have hdD : d ∈ dartsOfList L ∧ d.1 ∈ l := by
      rcases List.mem_append.1 hd with h | h
      · exact ⟨c.F_darts h, c.F_fst_mem h⟩
      · exact ⟨(c.loop_sub h).1, (c.loop_sub h).2.2⟩
    rw [list_node_eq c.hg c.hn hdD.1] at hy
    obtain ⟨hyD, hy1⟩ := hy
    show y ∈ listPairs l ++ outerLoop L l
    by_cases hyF : y ∈ listPairs l
    · exact List.mem_append_left _ hyF
    · exact List.mem_append_right _ (c.cover ⟨hyD, hyF, hy1 ▸ hdD.2⟩)

/-! ### The core of the loop -/

theorem mem_rev_iff (c : FaceCtx L l) {d : ℕ × ℕ} :
    d ∈ listPairs l.reverse ↔ eList d ∈ listPairs l := by
  constructor
  · exact mem_listPairs_reverse c.l_ne
  · intro h
    exact mem_listPairs_reverse (u := l.reverse) (by simpa using c.l_ne) (d := eList d)
      (by rw [List.reverse_reverse]; exact h)

/-- `AUQTZYZ_list`, the core of the loop is the reversed face. -/
theorem outer_core (c : FaceCtx L l) : core L (outerLoop L l) = l.reverse := by
  have hnorm := c.outer_normal
  have hrn : (outerLoop L l).Nodup := (orbList_facts c.periodic).1
  have hrne : outerLoop L l ≠ [] := (orbList_facts c.periodic).2.1
  have hhead : (outerLoop L l).head? = some (fList L (eList (pr l (-1)))) :=
    (orbList_facts c.periodic).2.2.1
  have hrN : outerLoop L l ∈ [listPairs l, outerLoop L l] := by simp
  have hcore := core_eq_lasts c.hg hnorm hrN
  have hlast : ∀ x, x ∈ lastsA (fList L ∘ eList) (outerLoop L l) ↔
      x ∈ outerLoop L l ∧ eList x ∈ listPairs l := by
    intro x
    rw [lasts_eq_filter c.hg c.hend hnorm hrN, List.mem_filter, decide_eq_true_eq]
    refine and_congr_right fun hx => ?_
    rw [c.loop_next hx]
    constructor
    · intro h
      by_contra he
      rw [outerStep_neg he] at h
      have hxD := (c.loop_sub hx).1
      exact eList_ne c.hg c.hend hxD (fList_inj c.hg (eList_mem c.hg hxD) hxD h)
    · exact outerStep_pos
  have hpairs : ∀ d, d ∈ listPairs (core L (outerLoop L l)) ↔ d ∈ listPairs l.reverse := by
    intro d
    rw [core_pairs c.hg hnorm hrN, hlast, c.mem_rev_iff]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨c.cover ⟨?_, ?_, ?_⟩, h⟩
      · exact eList_mem c.hg (c.F_darts h)
      · exact c.F_e_notin h
      · exact c.F_snd_mem h
  have hnd : (core L (outerLoop L l)).Nodup := by
    rw [hcore]
    refine ((lasts_sublist _ _).nodup hrn).map_on fun x hx x' hx' h => ?_
    have := c.F_snd ((hlast x).1 hx).2 ((hlast x').1 hx').2 h
    exact congrArg eList this
  obtain ⟨t, ht⟩ : ∃ t, outerLoop L l = fList L (eList (pr l (-1))) :: t := by
    cases hr : outerLoop L l with
    | nil => exact absurd hr hrne
    | cons a t =>
      rw [hr, List.head?_cons] at hhead
      exact ⟨t, by rw [Option.some.inj hhead]⟩
  obtain ⟨hs, hhs⟩ := headsA_cons (fList L ∘ eList) (fList L (eList (pr l (-1)))) t
  have hc0 : core L (outerLoop L l) = (fList L (eList (pr l (-1)))).1 :: hs.map Prod.fst := by
    rw [core_eq, ht, hhs]
    rfl
  have hx01 : (fList L (eList (pr l (-1)))).1 = cyc l (-1) := by
    have := nfun_fst c.hg (pr_mem c.hg c.hl (-1))
    rw [comp_apply] at this
    rw [this]
    rfl
  refine pairs_unique (by rw [hc0]; exact List.cons_ne_nil _ _) (by simpa using c.l_ne) hnd
    (List.nodup_reverse.2 c.l_nd) hpairs ?_
  rw [cyc_reverse c.l_ne, sub_zero, ← hx01, hc0]
  exact cyc_nat (i := 0) (by simp)

end FaceCtx

/-- `AUQTZYZ_list`. -/
theorem auqtzyz_list : AuqtzyzList := by
  intro L l hg hn hr hl
  have c : FaceCtx L l := ⟨hg, hn, hr, hl⟩
  have hnorm := c.outer_normal
  have hFN : listPairs l ∈ [listPairs l, outerLoop L l] := by simp
  have hcF : core L (listPairs l) = l := by
    rw [core_eq_lasts hg hnorm hFN,
      lasts_final hg c.hend hnorm hFN (finalList_face hg hl), map_fst_listPairs]
  refine ⟨outerLoop L l, hnorm, l, c.l_nd, ?_⟩
  show [core L (listPairs l), core L (outerLoop L l)] = [l, l.reverse]
  rw [hcF, c.outer_core]

end

end Kepler.Sample
