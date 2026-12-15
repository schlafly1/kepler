/-
Sample port: the faces and the nodes of the hypermap of a good list of faces, for
`tame/WMLNYMD.hl`.

For a good list `L` whose nodes are good (`GoodListNodes`):

* `face_orbit`: the face of a dart of the list `l` is the set `faceDarts l` of the darts of `l`;
* `list_faceSet_eq`: the faces are the sets `faceDarts l`, and `l ↦ faceDarts l` is injective;
* `list_node_eq`: the node of a dart is the set of the darts with the same first entry;
* `meet_eq`: the faces at a node, whose number of darts satisfies `c`, are the `faceDarts l` for
  the lists `l` that contain the vertex and whose length satisfies `c` (`set_of_n_meeting_node`);
* `node_ncard`: the node has as many darts as there are faces at it;
* `numberOfNodes_eq`: there are as many nodes as vertices.
-/
import KeplerSample.ListGood
import KeplerSample.Oxaxucs

namespace Kepler.Sample
open Set Function

/-- The set of the darts of a face. -/
def faceDarts (l : List ℕ) : Set (ℕ × ℕ) := {d | d ∈ listPairs l}

theorem ncard_list {γ : Type*} {M : List γ} (h : M.Nodup) : {x | x ∈ M}.ncard = M.length := by
  classical
  have : {x | x ∈ M} = ↑M.toFinset := by ext; simp
  rw [this, ncard_coe_finset, List.toFinset_card_of_nodup h]

theorem finsum_list {γ : Type*} {M : List γ} (h : M.Nodup) (f : γ → ℝ) :
    ∑ᶠ x ∈ {x | x ∈ M}, f x = (M.map f).sum := by
  classical
  have : {x | x ∈ M} = ↑M.toFinset := by ext; simp
  rw [this, finsum_mem_coe_finset, List.sum_toFinset f h]

theorem listPairs_inj {l l' : List ℕ} (h : listPairs l = listPairs l') : l = l' := by
  have e : ∀ l : List ℕ, (listPairs l).map Prod.fst = l := fun l => by
    unfold listPairs
    apply List.map_fst_zip
    simp
  rw [← e l, h, e l']

theorem exists_cyc {l : List ℕ} {v : ℕ} (hv : v ∈ l) : ∃ j : ℤ, cyc l j = v := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
  exact ⟨k, by rw [cyc_idx (q := 0) hk (by simp), getD_lt hk]⟩

theorem pr_eq_of_cyc {l : List ℕ} (hne : l ≠ []) (hu : l.Nodup) {i j : ℤ}
    (h : cyc l i = cyc l j) : pr l i = pr l j := by
  have hpos := List.length_pos_iff.2 hne
  obtain ⟨k, q, hk, hi⟩ := idx_exists hpos i
  obtain ⟨k', q', hk', hj⟩ := idx_exists hpos j
  rw [cyc_idx hk hi, cyc_idx hk' hj, getD_lt hk, getD_lt hk'] at h
  have : k = k' := hu.getElem_inj_iff.1 h
  subst this
  exact pr_congr ⟨q' - q, by rw [hi, hj]; ring⟩

theorem mem_elements {L : List (List ℕ)} {v : ℕ} : v ∈ elementsOfList L ↔ ∃ l ∈ L, v ∈ l := by
  unfold elementsOfList listOfElements
  simp only [mem_setOf_eq]
  rw [@List.mem_dedup ℕ (fun a b => Classical.propDecidable (a = b))]
  simp

section good
variable {L : List (List ℕ)}

theorem iterate_face (hg : GoodList L) {l : List ℕ} (hl : l ∈ L) (j : ℤ) (n : ℕ) :
    (hypermapOfList L).faceMap^[n] (pr l j) = pr l (j + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih, face_pr hg hl]
    congr 1
    push_cast
    ring

/-- The face of a dart of the list `l`. -/
theorem face_orbit (hg : GoodList L) {l : List ℕ} (hl : l ∈ L) (j : ℤ) :
    (hypermapOfList L).face (pr l j) = faceDarts l := by
  have hne := hg.2.1 l hl
  ext d
  constructor
  · rintro ⟨n, -, rfl⟩
    rw [iterate_face hg hl]
    exact (mem_listPairs hne).2 ⟨_, rfl⟩
  · intro hd
    obtain ⟨i, rfl⟩ := (mem_listPairs hne).1 hd
    have hm : (0 : ℤ) < l.length := by exact_mod_cast List.length_pos_iff.2 hne
    refine ⟨((i - j) % (l.length : ℤ)).toNat, Nat.zero_le _, ?_⟩
    rw [iterate_face hg hl, Int.toNat_of_nonneg (Int.emod_nonneg _ hm.ne')]
    exact pr_congr ⟨-((i - j) / (l.length : ℤ)), by
      have := Int.emod_add_mul_ediv (i - j) (l.length : ℤ)
      linarith⟩

theorem faceDarts_ncard (hg : GoodList L) {l : List ℕ} (hl : l ∈ L) :
    (faceDarts l).ncard = l.length := by
  unfold faceDarts
  rw [ncard_list (pairs_nodup hg hl), listPairs_length]

theorem faceDarts_injOn (hg : GoodList L) : InjOn faceDarts {l | l ∈ L} := by
  intro l hl l' hl' h
  have hne := hg.2.1 l hl
  have : pr l 0 ∈ faceDarts l' := by
    rw [← h]
    exact (mem_listPairs hne).2 ⟨0, rfl⟩
  obtain ⟨i, hi⟩ := (mem_listPairs (hg.2.1 l' hl')).1 this
  apply listPairs_inj
  rw [← findFace_pr hg hl 0, hi, findFace_pr hg hl']

theorem list_nodup (hg : GoodList L) : L.Nodup := by
  have h : ((L.map listPairs).flatten).Nodup := hg.1
  have hp := (List.nodup_flatten.1 h).2
  have : (L.map listPairs).Nodup := by
    refine List.Pairwise.imp_of_mem (fun {a b} ha _ hab e => ?_) hp
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha
    have hm : pr l 0 ∈ listPairs l := (mem_listPairs (hg.2.1 l hl)).2 ⟨0, rfl⟩
    exact hab hm (e ▸ hm)
  exact List.Nodup.of_map _ this

theorem image_ncard (hg : GoodList L) {M : List (List ℕ)} (hM : M.Nodup)
    (hsub : ∀ l ∈ M, l ∈ L) : (faceDarts '' {l | l ∈ M}).ncard = M.length := by
  rw [((faceDarts_injOn hg).mono (fun l hl => hsub l hl)).ncard_image, ncard_list hM]

theorem image_sum (hg : GoodList L) {M : List (List ℕ)} (hM : M.Nodup)
    (hsub : ∀ l ∈ M, l ∈ L) (w : Set (ℕ × ℕ) → ℝ) :
    ∑ᶠ F ∈ faceDarts '' {l | l ∈ M}, w F = (M.map fun l => w (faceDarts l)).sum := by
  rw [finsum_mem_image ((faceDarts_injOn hg).mono (fun l hl => hsub l hl)), finsum_list hM]

/-- The faces of the hypermap of a good list. -/
theorem list_faceSet_eq (hg : GoodList L) :
    (hypermapOfList L).faceSet = faceDarts '' {l | l ∈ L} := by
  ext F
  unfold Hypermap.faceSet setOfOrbits
  rw [(good_elms hg).1]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨l, hl, j, rfl⟩ := (mem_darts hg).1 hx
    exact ⟨l, hl, (face_orbit hg hl j).symm⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨pr l 0, pr_mem hg hl 0, (face_orbit hg hl 0).symm⟩

/-- The node of a dart: the darts with the same first entry. -/
theorem list_node_eq (hg : GoodList L) (hn : GoodListNodes L) {x : ℕ × ℕ} (hx : x ∈ dartsOfList L) :
    (hypermapOfList L).node x = {d | d ∈ dartsOfList L ∧ d.1 = x.1} := by
  have h1 : (hypermapOfList L).node x ∈ (hypermapOfList L).nodeSet :=
    ⟨x, by rw [(good_elms hg).1]; exact hx, rfl⟩
  rw [hn] at h1
  have hx' : x ∈ (hypermapOfList L).node x := ⟨0, le_rfl, rfl⟩
  simp only [nodesOfList, listOfNodes, mem_setOf_eq, List.mem_map, exists_exists_and_eq_and]
    at h1
  obtain ⟨el, -, he⟩ := h1
  rw [← he] at hx' ⊢
  simp only [mem_setOf_eq, List.mem_filter, decide_eq_true_eq] at hx'
  ext d
  simp only [mem_setOf_eq, List.mem_filter, decide_eq_true_eq, dartsOfList, hx'.2]

/-- `set_of_n_meeting_node`. -/
theorem meet_eq (hg : GoodList L) (hn : GoodListNodes L) (c : ℕ → Prop) {x : ℕ × ℕ}
    (hx : x ∈ dartsOfList L) :
    (hypermapOfList L).meet c x = faceDarts '' {l | l ∈ L ∧ x.1 ∈ l ∧ c l.length} := by
  have hD := (good_elms hg).1
  ext F
  constructor
  · rintro ⟨y, ⟨hy, hc, hyn⟩, rfl⟩
    rw [hD] at hy
    rw [list_node_eq hg hn hx] at hyn
    obtain ⟨l, hl, j, rfl⟩ := (mem_darts hg).1 hy
    rw [face_orbit hg hl, faceDarts_ncard hg hl] at hc
    refine ⟨l, ⟨hl, ?_, hc⟩, (face_orbit hg hl j).symm⟩
    rw [← hyn.2]
    exact cyc_mem (hg.2.1 l hl) j
  · rintro ⟨l, ⟨hl, hv, hc⟩, rfl⟩
    obtain ⟨j, hj⟩ := exists_cyc hv
    refine ⟨pr l j, ⟨by rw [hD]; exact pr_mem hg hl j, ?_, ?_⟩, (face_orbit hg hl j).symm⟩
    · rwa [face_orbit hg hl, faceDarts_ncard hg hl]
    · rw [list_node_eq hg hn hx]
      exact ⟨pr_mem hg hl j, hj⟩

/-- A node has as many darts as there are faces at it. -/
theorem node_ncard (hg : GoodList L) (hn : GoodListNodes L) (hu : ∀ l ∈ L, l.Nodup)
    {x : ℕ × ℕ} (hx : x ∈ dartsOfList L) :
    ((hypermapOfList L).node x).ncard = ((hypermapOfList L).meet (fun _ => True) x).ncard := by
  have hD := (good_elms hg).1
  have hsub : (hypermapOfList L).node x ⊆ dartsOfList L := by
    rw [list_node_eq hg hn hx]
    exact fun d hd => hd.1
  have e : (hypermapOfList L).meet (fun _ => True) x =
      (hypermapOfList L).face '' (hypermapOfList L).node x := by
    ext F
    constructor
    · rintro ⟨y, ⟨-, -, hyn⟩, rfl⟩
      exact ⟨y, hyn, rfl⟩
    · rintro ⟨y, hyn, rfl⟩
      exact ⟨y, ⟨by rw [hD]; exact hsub hyn, trivial, hyn⟩, rfl⟩
  have inj : InjOn (hypermapOfList L).face ((hypermapOfList L).node x) := by
    intro y hy y' hy' hF
    rw [list_node_eq hg hn hx] at hy hy'
    obtain ⟨l, hl, j, rfl⟩ := (mem_darts hg).1 hy.1
    obtain ⟨l', hl', j', rfl⟩ := (mem_darts hg).1 hy'.1
    rw [face_orbit hg hl, face_orbit hg hl'] at hF
    have := faceDarts_injOn hg hl hl' hF
    subst this
    exact pr_eq_of_cyc (hg.2.1 l hl) (hu l hl) (hy.2.trans hy'.2.symm)
  rw [e, inj.ncard_image]

/-- There are as many nodes as vertices. -/
theorem numberOfNodes_eq (hg : GoodList L) (hn : GoodListNodes L) :
    (hypermapOfList L).numberOfNodes = (elementsOfList L).ncard := by
  unfold Hypermap.numberOfNodes
  rw [hn]
  have e : {s | s ∈ nodesOfList L} =
      (fun el => {d | d ∈ dartsOfList L ∧ d.1 = el}) '' elementsOfList L := by
    ext s
    simp only [nodesOfList, listOfNodes, mem_setOf_eq, List.mem_map, exists_exists_and_eq_and,
      mem_image, elementsOfList, dartsOfList, List.mem_filter, decide_eq_true_eq]
  rw [e]
  apply InjOn.ncard_image
  intro a ha b _ hab
  obtain ⟨l, hl, hv⟩ := mem_elements.1 ha
  obtain ⟨j, hj⟩ := exists_cyc hv
  have : pr l j ∈ {d | d ∈ dartsOfList L ∧ d.1 = a} := ⟨pr_mem hg hl j, hj⟩
  have hab' : {d | d ∈ dartsOfList L ∧ d.1 = a} = {d | d ∈ dartsOfList L ∧ d.1 = b} := hab
  rw [hab'] at this
  exact hj.symm.trans this.2

end good

end Kepler.Sample
