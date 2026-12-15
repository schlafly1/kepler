/-
Sample port: `JCAJYDU` (`tame/JCAJYDU.hl`), the reduction of a restricted hypermap to the
hypermap of a list of faces.

* the definitions of `formal_lp/hypermap/ssreflect/list_hypermap-compiled.hl` and
  `tame/tame_defs2.hl`: `listPairs`, `listOfDarts`, `findFace`, `nextEl`, `prevEl`, `eList`,
  `nList`, `fList`, `hypermapOfList`, `GoodList`, `GoodListNodes`;
* `RXOKSKC`: a restricted hypermap is isomorphic to the hypermap of a good list of lists of
  natural numbers (`RXOKSKC` with `JXBJOAB`);
* `JCAJYDU`: if every restricted hypermap of a good list of lists of natural numbers is
  isomorphic to the hypermap of a graph with a given property, then so is every restricted
  hypermap.

Not Flyspeck's proof, which has 1,100 lines for `RXOKSKC` and uses the lemmas on hypermaps of
lists of `tame_list.hl`.  Here the list is made at once with natural numbers: a number for each
node, and for each face the list of the numbers of its nodes.  The dart `x` goes to the pair of
the numbers of the nodes of `x` and of `face_map x`; this is injective because the hypermap has
no double joins.  The maps of the list commute with it, so they are permutations, and the
conditions on the list follow.

In `JCAJYDU` Flyspeck has `PlaneGraphs g /\ good_graph_v4 g` and `fgraph g`; here they are any
property `P g` and any function `fgraph`, because the proof does not use them.
-/
import KeplerSample.HypIso

namespace Kepler.Sample
open Set Function

/-! ### Definitions -/

section defs
variable {β : Type*}

/-- `list_pairs`. -/
def listPairs (l : List β) : List (β × β) := l.zip (l.rotate 1)

/-- `list_of_darts`. -/
def listOfDarts (L : List (List β)) : List (β × β) := (L.map listPairs).flatten

/-- `darts_of_list`. -/
def dartsOfList (L : List (List β)) : Set (β × β) := {d | d ∈ listOfDarts L}

/-- `list_of_faces`. -/
def listOfFaces (L : List (List β)) : List (List (β × β)) := L.map listPairs

open Classical in
/-- `list_of_elements`. -/
noncomputable def listOfElements (L : List (List β)) : List β := L.flatten.dedup

/-- `elements_of_list`. -/
def elementsOfList (L : List (List β)) : Set β := {x | x ∈ listOfElements L}

open Classical in
/-- `list_of_nodes`. -/
noncomputable def listOfNodes (L : List (List β)) : List (List (β × β)) :=
  (listOfElements L).map fun x => (listOfDarts L).filter fun d => decide (d.1 = x)

/-- `nodes_of_list`. -/
noncomputable def nodesOfList (L : List (List β)) : List (Set (β × β)) :=
  (listOfNodes L).map fun l => {d | d ∈ l}

open Classical in
/-- `find_list`. -/
noncomputable def findList : List (List β) → β → List β
  | [], _ => []
  | h :: t, x => if x ∈ h then h else findList t x

/-- `find_face`. -/
noncomputable def findFace (L : List (List β)) (d : β × β) : List (β × β) :=
  findList (listOfFaces L) d

open Classical in
/-- `next_el`. -/
noncomputable def nextEl (s : List β) (x : β) : β :=
  if s.idxOf x = s.length - 1 then s.headD x else s.getD (s.idxOf x + 1) x

open Classical in
/-- `prev_el`. -/
noncomputable def prevEl (s : List β) (x : β) : β :=
  if x ∉ s then x else if s.idxOf x = 0 then s.getLastD x else s.getD (s.idxOf x - 1) x

/-- `f_list`. -/
noncomputable def fList (L : List (List β)) (d : β × β) : β × β := nextEl (findFace L d) d

/-- `e_list`. -/
def eList (d : β × β) : β × β := (d.2, d.1)

/-- `n_list`. -/
noncomputable def nList (L : List (List β)) (d : β × β) : β × β :=
  eList (prevEl (findFace L d) d)

/-- `hypermap_of_list`. -/
noncomputable def hypermapOfList (L : List (List β)) : Hypermap (β × β) :=
  hypermapOf (dartsOfList L, res eList (dartsOfList L), res (nList L) (dartsOfList L),
    res (fList L) (dartsOfList L))

/-- `good_list`. -/
def GoodList (L : List (List β)) : Prop :=
  (listOfDarts L).Nodup ∧ (∀ l ∈ L, l ≠ []) ∧ ∀ d ∈ listOfDarts L, (d.2, d.1) ∈ listOfDarts L

/-- `good_list_nodes`. -/
def GoodListNodes (L : List (List β)) : Prop :=
  (hypermapOfList L).nodeSet = {s | s ∈ nodesOfList L}

end defs

/-! ### Lists -/

section lists
variable {α : Type*} {γ : Type*}

theorem res_mem {f : γ → γ} {s : Set γ} {x : γ} (h : x ∈ s) : res f s x = f x := by
  unfold res
  rw [if_pos h]

theorem res_not_mem {f : γ → γ} {s : Set γ} {x : γ} (h : x ∉ s) : res f s x = x := by
  unfold res
  rw [if_neg h]

theorem nextEl_of {s : List γ} (hs : s.Nodup) {i : ℕ} (hi : i < s.length) {x y : γ}
    (hx : s[i]? = some x) (hy : s[(i + 1) % s.length]? = some y) : nextEl s x = y := by
  classical
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  have ix : s.idxOf s[i] = i := hs.idxOf_getElem i hi
  unfold nextEl
  rw [ix]
  by_cases h : i = s.length - 1
  · rw [if_pos h]
    have e : (i + 1) % s.length = 0 := by
      have : i + 1 = s.length := by omega
      rw [this, Nat.mod_self]
    rw [e] at hy
    rw [List.headD_eq_head?_getD, List.head?_eq_getElem?, hy]
    rfl
  · rw [if_neg h]
    have e : (i + 1) % s.length = i + 1 := Nat.mod_eq_of_lt (by omega)
    rw [e] at hy
    rw [List.getD_eq_getElem?_getD, hy]
    rfl

theorem prevEl_of {s : List γ} (hs : s.Nodup) {i : ℕ} (hi : i < s.length) {x y : γ}
    (hx : s[i]? = some x) (hy : s[(i + s.length - 1) % s.length]? = some y) :
    prevEl s x = y := by
  classical
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  have ix : s.idxOf s[i] = i := hs.idxOf_getElem i hi
  unfold prevEl
  rw [if_neg (not_not.2 (List.getElem_mem hi)), ix]
  by_cases h : i = 0
  · rw [if_pos h]
    have e : (i + s.length - 1) % s.length = s.length - 1 := by
      rw [h, Nat.zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    rw [e] at hy
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, hy]
    rfl
  · rw [if_neg h]
    have e : (i + s.length - 1) % s.length = i - 1 := by
      rw [show i + s.length - 1 = (i - 1) + s.length by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [e] at hy
    rw [List.getD_eq_getElem?_getD, hy]
    rfl

theorem findList_eq {Ls : List (List γ)} (hn : Ls.flatten.Nodup) {l : List γ} (hl : l ∈ Ls)
    {x : γ} (hx : x ∈ l) : findList Ls x = l := by
  classical
  induction Ls with
  | nil => simp at hl
  | cons h t ih =>
    rw [List.flatten_cons] at hn
    have hd := List.disjoint_of_nodup_append hn
    simp only [findList]
    by_cases hxh : x ∈ h
    · rw [if_pos hxh]
      rcases List.mem_cons.1 hl with rfl | hlt
      · rfl
      · exact absurd (List.mem_flatten.2 ⟨l, hlt, hx⟩) (fun h' => hd hxh h')
    · rw [if_neg hxh]
      rcases List.mem_cons.1 hl with rfl | hlt
      · exact absurd hx hxh
      · exact ih hn.of_append_right hlt

theorem listPairs_map_range (F : ℕ → γ) (k : ℕ) :
    listPairs ((List.range k).map F) = (List.range k).map fun i => (F i, F ((i + 1) % k)) := by
  apply List.ext_getElem
  · simp [listPairs]
  · intro i h1 h2
    simp [listPairs, List.getElem_rotate]

/-- A map that is conjugate to a permutation is a permutation. -/
theorem conj_permutes {p : α → α} {D : Set α} {φ : α → γ} {q : γ → γ} (hp : Permutes p D)
    (hφ : InjOn φ D) (c : ∀ x ∈ D, q (φ x) = φ (p x)) :
    Permutes (res q (φ '' D)) (φ '' D) := by
  refine ⟨fun y hy => res_not_mem hy, ?_, ?_⟩
  · intro a b hab
    by_cases ha : a ∈ φ '' D <;> by_cases hb : b ∈ φ '' D
    · obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨y, hy, rfl⟩ := hb
      rw [res_mem (mem_image_of_mem φ hx), res_mem (mem_image_of_mem φ hy), c x hx, c y hy] at hab
      rw [hp.2.1 (hφ (hp.mem hx) (hp.mem hy) hab)]
    · obtain ⟨x, hx, rfl⟩ := ha
      rw [res_mem (mem_image_of_mem φ hx), res_not_mem hb, c x hx] at hab
      exact absurd ⟨_, hp.mem hx, hab⟩ hb
    · obtain ⟨y, hy, rfl⟩ := hb
      rw [res_not_mem ha, res_mem (mem_image_of_mem φ hy), c y hy] at hab
      exact absurd ⟨_, hp.mem hy, hab.symm⟩ ha
    · rw [res_not_mem ha, res_not_mem hb] at hab
      exact hab
  · intro b
    by_cases hb : b ∈ φ '' D
    · obtain ⟨y, hy, rfl⟩ := hb
      obtain ⟨x, rfl⟩ := hp.2.2 y
      have hx : x ∈ D := by
        by_contra hx
        rw [hp.1 x hx] at hy
        exact hx hy
      exact ⟨φ x, by rw [res_mem (mem_image_of_mem φ hx), c x hx]⟩
    · exact ⟨b, res_not_mem hb⟩

end lists

/-! ### The hypermap of a list whose maps are conjugate to the maps of a hypermap -/

section conj
variable {α : Type*} {β : Type*}

theorem list_elms (H : Hypermap α) (L : List (List β)) (φ : α → β × β) (hφ : InjOn φ H.dart)
    (hd : dartsOfList L = φ '' H.dart)
    (ce : ∀ x ∈ H.dart, eList (φ x) = φ (H.edgeMap x))
    (cn : ∀ x ∈ H.dart, nList L (φ x) = φ (H.nodeMap x))
    (cf : ∀ x ∈ H.dart, fList L (φ x) = φ (H.faceMap x)) :
    (hypermapOfList L).dart = φ '' H.dart ∧
      (hypermapOfList L).edgeMap = res eList (φ '' H.dart) ∧
      (hypermapOfList L).nodeMap = res (nList L) (φ '' H.dart) ∧
      (hypermapOfList L).faceMap = res (fList L) (φ '' H.dart) := by
  have key : (φ '' H.dart).Finite ∧ Permutes (res eList (φ '' H.dart)) (φ '' H.dart) ∧
      Permutes (res (nList L) (φ '' H.dart)) (φ '' H.dart) ∧
      Permutes (res (fList L) (φ '' H.dart)) (φ '' H.dart) ∧
      res eList (φ '' H.dart) ∘ res (nList L) (φ '' H.dart) ∘ res (fList L) (φ '' H.dart) =
        id := by
    refine ⟨H.finite_dart.image _, conj_permutes H.edge_permutes hφ ce,
      conj_permutes H.node_permutes hφ cn, conj_permutes H.face_permutes hφ cf, ?_⟩
    funext d
    simp only [comp_apply, id]
    by_cases hdm : d ∈ φ '' H.dart
    · obtain ⟨x, hx, rfl⟩ := hdm
      have h1 := H.face_permutes.mem hx
      have h2 := H.node_permutes.mem h1
      rw [res_mem (mem_image_of_mem φ hx), cf x hx, res_mem (mem_image_of_mem φ h1), cn _ h1, res_mem (mem_image_of_mem φ h2),
        ce _ h2]
      exact congrArg φ (congrFun H.comp_eq x)
    · rw [res_not_mem hdm, res_not_mem hdm, res_not_mem hdm]
  have hH : hypermapOfList L = ⟨φ '' H.dart, res eList (φ '' H.dart),
      res (nList L) (φ '' H.dart), res (fList L) (φ '' H.dart), key.1, key.2.1, key.2.2.1,
      key.2.2.2.1, key.2.2.2.2⟩ := by
    unfold hypermapOfList
    rw [hd]
    unfold hypermapOf
    exact dif_pos key
  rw [hH]
  exact ⟨rfl, rfl, rfl, rfl⟩

end conj

/-! ### The list of a restricted hypermap -/

/-- `RXOKSKC`, with `JXBJOAB`: a restricted hypermap is isomorphic to the hypermap of a good
list of lists of natural numbers. -/
theorem RXOKSKC {α : Type*} (H : Hypermap α) (hr : H.IsRestricted) :
    ∃ L : List (List ℕ), GoodList L ∧ GoodListNodes L ∧ (∀ l ∈ L, l.Nodup) ∧
      H.Iso (hypermapOfList L) := by
  classical
  obtain ⟨hne, -, hplain, -, hsimple, hdj, -, -, -⟩ := hr
  obtain ⟨x0, hx0⟩ := nonempty_iff_ne_empty.2 hne
  haveI : Nonempty α := ⟨x0⟩
  have hD := H.finite_dart
  have he := H.edge_permutes
  have hn := H.node_permutes
  have hf := H.face_permutes
  -- a number for each node
  obtain ⟨j, hj⟩ := Set.countable_iff_exists_injOn.1 (finite_setOfOrbits hD H.nodeMap).countable
  obtain ⟨ν, hν⟩ : ∃ ν : α → ℕ, ∀ x, ν x = j (H.node x) := ⟨_, fun _ => rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : α → ℕ × ℕ, ∀ x, φ x = (ν x, ν (H.faceMap x)) := ⟨_, fun _ => rfl⟩
  have self_node : ∀ x, x ∈ H.node x := fun x => ⟨0, le_rfl, rfl⟩
  have node_eq : ∀ {x y}, x ∈ H.dart → y ∈ H.node x → H.node y = H.node x := fun hx hy =>
    orbitMap_eq_of_mem hD hn hx hy
  have ν_inj : ∀ {x y}, x ∈ H.dart → y ∈ H.dart → ν x = ν y → H.node x = H.node y := by
    intro x y hx hy h
    rw [hν, hν] at h
    exact hj ⟨_, hx, rfl⟩ ⟨_, hy, rfl⟩ h
  have enf : ∀ z, H.edgeMap (H.nodeMap (H.faceMap z)) = z := fun z => congrFun H.comp_eq z
  have ee : ∀ z, H.edgeMap (H.edgeMap z) = z := fun z => congrFun hplain z
  have nf : ∀ z, H.nodeMap (H.faceMap z) = H.edgeMap z := fun z => by
    have := congrArg H.edgeMap (enf z)
    rw [ee] at this
    exact this
  have node_e : ∀ x ∈ H.dart, H.node (H.edgeMap x) = H.node (H.faceMap x) := fun x hx => by
    rw [← nf x]
    exact node_eq (hf.mem hx) ⟨1, Nat.zero_le _, rfl⟩
  have node_fe : ∀ x ∈ H.dart, H.node (H.faceMap (H.edgeMap x)) = H.node x := fun x hx => by
    have h1 : H.nodeMap (H.faceMap (H.edgeMap x)) = x := by
      apply he.2.1
      rw [enf]
    have : x ∈ H.node (H.faceMap (H.edgeMap x)) := ⟨1, Nat.zero_le _, h1.symm⟩
    exact (node_eq (hf.mem (he.mem hx)) this).symm
  have φe : ∀ x ∈ H.dart, eList (φ x) = φ (H.edgeMap x) := fun x hx => by
    rw [hφ, hφ, hν, hν, hν, hν, node_e x hx, node_fe x hx]
    rfl
  have φinj : InjOn φ H.dart := by
    intro x hx y hy h
    rw [hφ, hφ] at h
    have h1 : H.node x = H.node y := ν_inj hx hy (congrArg Prod.fst h)
    have h2 : H.node (H.faceMap x) = H.node (H.faceMap y) :=
      ν_inj (hf.mem hx) (hf.mem hy) (congrArg Prod.snd h)
    apply hdj x y
    refine ⟨hx, ?_, ?_⟩
    · rw [h1]
      exact self_node y
    · rw [node_e x hx, h2, ← node_e y hy]
      exact self_node _
  -- the list of the darts of a face
  have kpos : ∀ x ∈ H.dart, 0 < minimalPeriod H.faceMap x := fun x hx => by
    obtain ⟨m, hm, hper⟩ := exists_period hD hf hx
    exact minimalPeriod_pos_of_mem_periodicPts (mk_mem_periodicPts hm hper)
  have kper : ∀ x, H.faceMap^[minimalPeriod H.faceMap x] x = x := fun x =>
    iterate_minimalPeriod
  obtain ⟨fl, hfl⟩ : ∃ fl : α → List α, ∀ x, fl x =
      (List.range (minimalPeriod H.faceMap x)).map fun i => H.faceMap^[i] x := ⟨_, fun _ => rfl⟩
  have fl_len : ∀ x, (fl x).length = minimalPeriod H.faceMap x := fun x => by simp [hfl]
  have fl_get : ∀ x i, i < minimalPeriod H.faceMap x →
      (fl x)[i]? = some (H.faceMap^[i] x) := by
    intro x i hi
    simp [hfl, hi]
  have fl_mem : ∀ x ∈ H.dart, ∀ y, y ∈ fl x ↔ y ∈ H.face x := by
    intro x hx y
    rw [hfl]
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, -, rfl⟩
      exact ⟨i, Nat.zero_le _, rfl⟩
    · rintro ⟨n, -, rfl⟩
      exact ⟨n % minimalPeriod H.faceMap x, Nat.mod_lt _ (kpos x hx),
        iterate_mod_minimalPeriod_eq⟩
  have fl_idx : ∀ x ∈ H.dart, ∀ y ∈ H.face x,
      ∃ i, i < minimalPeriod H.faceMap x ∧ H.faceMap^[i] x = y := by
    intro x hx y hy
    have := (fl_mem x hx y).2 hy
    rw [hfl] at this
    obtain ⟨i, hi, e⟩ := List.mem_map.1 this
    exact ⟨i, List.mem_range.1 hi, e⟩
  have fl_nodup : ∀ x, (fl x).Nodup := fun x => by
    rw [hfl]
    exact List.nodup_range.map_on fun a ha b hb h =>
      iterate_injOn_Iio_minimalPeriod (List.mem_range.1 ha) (List.mem_range.1 hb) h
  -- a dart for each face
  have hFfin := finite_setOfOrbits hD H.faceMap
  have hc : ∀ o ∈ setOfOrbits H.dart H.faceMap, ∃ x, x ∈ H.dart ∧ o = orbitMap H.faceMap x :=
    fun o ho => ho
  choose! c hc1 hc2 using hc
  obtain ⟨T, hT, hTnd⟩ : ∃ T : List (Set α),
      (∀ o, o ∈ T ↔ o ∈ setOfOrbits H.dart H.faceMap) ∧ T.Nodup :=
    ⟨hFfin.toFinset.toList, fun o => by simp, Finset.nodup_toList _⟩
  have hRd : ∀ o ∈ T, c o ∈ H.dart := fun o ho => hc1 o ((hT o).1 ho)
  have hRcov : ∀ x ∈ H.dart, ∃ o ∈ T, x ∈ H.face (c o) := by
    intro x hx
    have ho : orbitMap H.faceMap x ∈ setOfOrbits H.dart H.faceMap := ⟨x, hx, rfl⟩
    refine ⟨_, (hT _).2 ho, ?_⟩
    show x ∈ orbitMap H.faceMap (c (orbitMap H.faceMap x))
    rw [← hc2 _ ho]
    exact ⟨0, le_rfl, rfl⟩
  -- the list of all darts
  obtain ⟨A, hAdef⟩ : ∃ A : List α, A = (T.map fun o => fl (c o)).flatten := ⟨_, rfl⟩
  have hA : ∀ y, y ∈ A ↔ y ∈ H.dart := by
    intro y
    rw [hAdef]
    simp only [List.mem_flatten, List.mem_map]
    constructor
    · rintro ⟨l, ⟨o, ho, rfl⟩, hy⟩
      exact orbit_subset hf (hRd o ho) ((fl_mem _ (hRd o ho) y).1 hy)
    · intro hy
      obtain ⟨o, ho, hyo⟩ := hRcov y hy
      exact ⟨_, ⟨o, ho, rfl⟩, (fl_mem _ (hRd o ho) y).2 hyo⟩
  have hAnd : A.Nodup := by
    rw [hAdef, List.nodup_flatten]
    refine ⟨?_, ?_⟩
    · intro l hl
      obtain ⟨o, -, rfl⟩ := List.mem_map.1 hl
      exact fl_nodup _
    · rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ hTnd
      intro a b ha hb hab y hya hyb
      have ha' := (hT a).1 ha
      have hb' := (hT b).1 hb
      have h1 := orbitMap_eq_of_mem hD hf (hc1 a ha') ((fl_mem _ (hc1 a ha') y).1 hya)
      have h2 := orbitMap_eq_of_mem hD hf (hc1 b hb') ((fl_mem _ (hc1 b hb') y).1 hyb)
      exact hab ((hc2 a ha').trans ((h1.symm.trans h2).trans (hc2 b hb').symm))
  -- the list
  obtain ⟨L, hLdef⟩ : ∃ L : List (List ℕ), L = T.map fun o => (fl (c o)).map ν := ⟨_, rfl⟩
  have lp : ∀ x, listPairs ((fl x).map ν) = (fl x).map φ := by
    intro x
    rw [hfl, List.map_map, List.map_map, listPairs_map_range]
    apply List.map_congr_left
    intro i _
    simp only [comp_apply]
    rw [hφ, iterate_mod_minimalPeriod_eq, iterate_succ_apply']
  have hfaces : listOfFaces L = T.map fun o => (fl (c o)).map φ := by
    unfold listOfFaces
    rw [hLdef, List.map_map]
    apply List.map_congr_left
    intro o _
    exact lp _
  have hLD : listOfDarts L = A.map φ := by
    have : listOfDarts L = (listOfFaces L).flatten := rfl
    rw [this, hfaces, hAdef, List.map_flatten, List.map_map]
    rfl
  have hLDnd : (listOfDarts L).Nodup := by
    rw [hLD]
    exact hAnd.map_on fun a ha b hb h => φinj ((hA a).1 ha) ((hA b).1 hb) h
  have hd : dartsOfList L = φ '' H.dart := by
    ext d
    unfold dartsOfList
    rw [mem_setOf_eq, hLD, List.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, (hA a).1 ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, (hA a).2 ha, rfl⟩
  -- the face of a dart in the list
  have hface : ∀ o ∈ T, ∀ i, i < minimalPeriod H.faceMap (c o) →
      findFace L (φ (H.faceMap^[i] (c o))) = (fl (c o)).map φ := by
    intro o ho i hi
    unfold findFace
    refine findList_eq (Ls := listOfFaces L) hLDnd ?_ ?_
    · rw [hfaces]
      exact List.mem_map.2 ⟨o, ho, rfl⟩
    · exact List.mem_map.2 ⟨_, List.mem_of_getElem? (fl_get _ i hi), rfl⟩
  have snd : ∀ o ∈ T, ((fl (c o)).map φ).Nodup := fun o ho =>
    (fl_nodup _).map_on fun a ha b hb h =>
      φinj (orbit_subset hf (hRd o ho) ((fl_mem _ (hRd o ho) a).1 ha))
        (orbit_subset hf (hRd o ho) ((fl_mem _ (hRd o ho) b).1 hb)) h
  have sget : ∀ x i, i < minimalPeriod H.faceMap x →
      ((fl x).map φ)[i]? = some (φ (H.faceMap^[i] x)) := by
    intro x i hi
    rw [List.getElem?_map, fl_get x i hi]
    rfl
  have slen : ∀ x, ((fl x).map φ).length = minimalPeriod H.faceMap x := fun x => by
    rw [List.length_map, fl_len]
  have cf : ∀ x ∈ H.dart, fList L (φ x) = φ (H.faceMap x) := by
    intro x hx
    obtain ⟨o, ho, hxo⟩ := hRcov x hx
    obtain ⟨i, hi, rfl⟩ := fl_idx _ (hRd o ho) x hxo
    have kp := kpos _ (hRd o ho)
    unfold fList
    rw [hface o ho i hi]
    refine nextEl_of (snd o ho) (by rw [slen]; exact hi) (sget _ i hi) ?_
    rw [slen, sget _ _ (Nat.mod_lt _ kp), iterate_mod_minimalPeriod_eq, iterate_succ_apply']
  have cn : ∀ x ∈ H.dart, nList L (φ x) = φ (H.nodeMap x) := by
    intro x hx
    obtain ⟨o, ho, hxo⟩ := hRcov x hx
    obtain ⟨i, hi, rfl⟩ := fl_idx _ (hRd o ho) x hxo
    have kp := kpos _ (hRd o ho)
    have hprev : prevEl ((fl (c o)).map φ) (φ (H.faceMap^[i] (c o))) =
        φ (H.faceMap^[i + minimalPeriod H.faceMap (c o) - 1] (c o)) := by
      refine prevEl_of (snd o ho) (by rw [slen]; exact hi) (sget _ i hi) ?_
      rw [slen, sget _ _ (Nat.mod_lt _ kp), iterate_mod_minimalPeriod_eq]
    have hy : H.faceMap (H.faceMap^[i + minimalPeriod H.faceMap (c o) - 1] (c o)) =
        H.faceMap^[i] (c o) := by
      have e : i + minimalPeriod H.faceMap (c o) - 1 + 1 = i + minimalPeriod H.faceMap (c o) := by
        omega
      calc H.faceMap (H.faceMap^[i + minimalPeriod H.faceMap (c o) - 1] (c o))
          = H.faceMap^[i + minimalPeriod H.faceMap (c o) - 1 + 1] (c o) :=
            (iterate_succ_apply' _ _ _).symm
        _ = H.faceMap^[i + minimalPeriod H.faceMap (c o)] (c o) := by rw [e]
        _ = H.faceMap^[i] (H.faceMap^[minimalPeriod H.faceMap (c o)] (c o)) :=
            iterate_add_apply _ _ _ _
        _ = H.faceMap^[i] (c o) := by rw [kper]
    have hyd : H.faceMap^[i + minimalPeriod H.faceMap (c o) - 1] (c o) ∈ H.dart :=
      iterate_orbit hf _ (hRd o ho)
    unfold nList
    rw [hface o ho i hi, hprev, φe _ hyd, ← nf, hy]
  obtain ⟨Hd, He, Hn, Hf⟩ := list_elms H L φ φinj hd φe cn cf
  have hbij : BijOn φ H.dart (hypermapOfList L).dart := by
    rw [Hd]
    exact φinj.bijOn_image
  have ciso : ∀ x ∈ H.dart, (hypermapOfList L).edgeMap (φ x) = φ (H.edgeMap x) ∧
      (hypermapOfList L).nodeMap (φ x) = φ (H.nodeMap x) ∧
      (hypermapOfList L).faceMap (φ x) = φ (H.faceMap x) := by
    intro x hx
    rw [He, Hn, Hf, res_mem (mem_image_of_mem φ hx), res_mem (mem_image_of_mem φ hx), res_mem (mem_image_of_mem φ hx)]
    exact ⟨φe x hx, cn x hx, cf x hx⟩
  -- the elements of the list
  have hel : ∀ a, a ∈ listOfElements L ↔ ∃ x ∈ H.dart, ν x = a := by
    intro a
    unfold listOfElements
    rw [@List.mem_dedup ℕ (fun a b => Classical.propDecidable (a = b)), hLdef]
    simp only [List.mem_flatten, List.mem_map]
    constructor
    · rintro ⟨_, ⟨o, ho, rfl⟩, hy⟩
      obtain ⟨y, hy', rfl⟩ := List.mem_map.1 hy
      exact ⟨y, orbit_subset hf (hRd o ho) ((fl_mem _ (hRd o ho) y).1 hy'), rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨o, ho, hxo⟩ := hRcov x hx
      exact ⟨_, ⟨o, ho, rfl⟩, List.mem_map.2 ⟨x, (fl_mem _ (hRd o ho) x).2 hxo, rfl⟩⟩
  have hset : ∀ x ∈ H.dart,
      {d | d ∈ (listOfDarts L).filter fun d =>
        @decide (d.1 = ν x) (Classical.propDecidable _)} = φ '' H.node x := by
    intro x hx
    ext d
    simp only [mem_setOf_eq, List.mem_filter, decide_eq_true_eq]
    rw [hLD]
    constructor
    · rintro ⟨hdm, h1⟩
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hdm
      have hzD := (hA z).1 hz
      rw [hφ] at h1
      have := ν_inj hzD hx h1
      refine ⟨z, ?_, rfl⟩
      rw [← this]
      exact self_node z
    · rintro ⟨z, hz, rfl⟩
      have hzD := orbit_subset hn hx hz
      refine ⟨List.mem_map.2 ⟨z, (hA z).2 hzD, rfl⟩, ?_⟩
      rw [hφ]
      show ν z = ν x
      rw [hν, hν, node_eq hx hz]
  refine ⟨L, ⟨hLDnd, ?_, ?_⟩, ?_, ?_, φ, hbij, ciso⟩
  · intro l hl
    rw [hLdef] at hl
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hl
    intro h0
    have := congrArg List.length h0
    rw [List.length_map, fl_len] at this
    exact absurd this (kpos _ (hRd o ho)).ne'
  · intro d hdm
    rw [hLD] at hdm ⊢
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hdm
    have hxD := (hA x).1 hx
    have := φe x hxD
    unfold eList at this
    rw [this]
    exact List.mem_map.2 ⟨_, (hA _).2 (he.mem hxD), rfl⟩
  · unfold GoodListNodes Hypermap.nodeSet
    rw [setOfOrbits_image hn (fun x hx => (ciso x hx).2.1) hbij]
    ext s
    simp only [nodesOfList, listOfNodes, mem_image, mem_setOf_eq, List.mem_map]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, ⟨ν x, (hel _).2 ⟨x, hx, rfl⟩, rfl⟩, hset x hx⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      obtain ⟨x, hx, rfl⟩ := (hel a).1 ha
      exact ⟨_, ⟨x, hx, rfl⟩, (hset x hx).symm⟩
  · intro l hl
    rw [hLdef] at hl
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hl
    refine (fl_nodup _).map_on fun a ha b hb h => ?_
    have haf := (fl_mem _ (hRd o ho) a).1 ha
    have hbf := (fl_mem _ (hRd o ho) b).1 hb
    have haD := orbit_subset hf (hRd o ho) haf
    have hbD := orbit_subset hf (hRd o ho) hbf
    have h1 : H.node a = H.node b := ν_inj haD hbD h
    have h2 : H.face a = H.face (c o) := orbitMap_eq_of_mem hD hf (hRd o ho) haf
    have hb2 : b ∈ H.node a ∩ H.face a := ⟨by rw [h1]; exact self_node b, by rw [h2]; exact hbf⟩
    rw [hsimple a haD] at hb2
    exact hb2.symm

/-- `JCAJYDU`. -/
theorem JCAJYDU {G : Type*} (P : G → Prop) (fgraph : G → List (List ℕ))
    (hyp : ∀ Ln : List (List ℕ),
      GoodList Ln ∧ GoodListNodes Ln ∧ (hypermapOfList Ln).IsRestricted →
        ∃ g, P g ∧ (hypermapOfList Ln).Iso (hypermapOfList (fgraph g)))
    {α : Type*} (H : Hypermap α) (hr : H.IsRestricted) :
    ∃ g, P g ∧ H.Iso (hypermapOfList (fgraph g)) := by
  obtain ⟨L, h1, h2, -, hi⟩ := RXOKSKC H hr
  obtain ⟨g, hg, hi2⟩ := hyp L ⟨h1, h2, Hypermap.iso_restricted hr hi⟩
  exact ⟨g, hg, hi.trans hi2⟩

/-- The hypermap of a contravening packing is isomorphic to the hypermap of a graph with the
property `P`, if every restricted hypermap of a good list is. -/
theorem contravening_iso_list (ineqs : Flyspeck.P_kcblrqc_ineq_def) (hmain : lpMainEstimate)
    {G : Type*} (P : G → Prop) (fgraph : G → List (List ℕ))
    (hyp : ∀ Ln : List (List ℕ),
      GoodList Ln ∧ GoodListNodes Ln ∧ (hypermapOfList Ln).IsRestricted →
        ∃ g, P g ∧ (hypermapOfList Ln).Iso (hypermapOfList (fgraph g)))
    {V : Set Space} (h : contravening V) :
    ∃ g, P g ∧ (hypermapOfFan V (ESTD V)).Iso (hypermapOfList (fgraph g)) :=
  JCAJYDU P fgraph hyp _ (contravening_restricted ineqs hmain h)

end Kepler.Sample
