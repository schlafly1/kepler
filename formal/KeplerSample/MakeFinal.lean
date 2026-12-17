/-
Sample port, stage 5 of `restricted_hypermaps_are_planegraphs_v4`:
`mem_makeFaceFinal_planeGraphP_etc` (`tame/reduction1.hl`, with `makeFaceFinal_planegraphP`,
`facesAt_filter_makeFaceFinal`, `fgraph_makeFaceFinal`, `final_list_rot`,
`is_restricted_size_face`).

* `Tame.makeFaceFinal_mem_generatePolygon`: for a face `f` without repetition and with at least
  three vertices, `makeFaceFinal f g` is in `generatePolygon |f| v f g`: the list of indices
  `0, 1, ..., |f| - 1` is in the enumeration, has no duplicate edge, and gives all the vertices
  of `f`;
* `Tame.fgraph_makeFaceFinal`, `goodFaces_makeFaceFinal`;
* `final_loop_face`: a final loop has the darts of a face of the list;
* `mem_makeFaceFinal`: when the loop of `loop_choice2` is final, making the smallest nonfinal
  face final gives a graph of `nextPlane` that still matches the family.

Not Flyspeck's proofs.
-/
import KeplerSample.NewVertex
import KeplerSample.GenPolyMono

namespace Tame

/-! ### `makeFaceFinal` -/

theorem map_vertices_replace (f : Face) : ∀ l : List Face,
    (replace f [f.setFinal] l).map (fun x => x.vertices) = l.map fun x => x.vertices := by
  intro l
  induction l with
  | nil => rfl
  | cons z zs ih =>
    by_cases hz : z = f
    · subst hz
      simp [replace, Face.setFinal]
    · simp [replace, hz, ih]

/-- `fgraph_makeFaceFinal`. -/
theorem fgraph_makeFaceFinal (f : Face) (g : Graph) : fgraph (makeFaceFinal f g) = fgraph g :=
  map_vertices_replace f g.faces

/-! ### The list of all the vertices of the face -/

theorem hideDupsRec_nodup : ∀ (l : List Nat) (a : Nat), (a :: l).Nodup →
    hideDupsRec a l = l.map some := by
  intro l
  induction l with
  | nil => intro _ _; rfl
  | cons b t ih =>
    intro a h
    have hab : a ≠ b := fun e => (List.nodup_cons.1 h).1 (e ▸ List.mem_cons_self)
    simp only [hideDupsRec, hab, ite_false, List.map_cons]
    rw [ih b (List.nodup_cons.1 h).2]

/-- Each entry is the next vertex of the face after the one before. -/
def NextChain (f : Face) : Nat → List Nat → Prop
  | _, [] => True
  | u, b :: t => nextVertex f u = b ∧ NextChain f b t

theorem subdiv_chain (g : Graph) (f : Face) : ∀ (l : List Nat) (u : Nat), NextChain f u l →
    subdivFace' g f u 0 (l.map some) = makeFaceFinal f g := by
  intro l
  induction l with
  | nil => intro _ _; rfl
  | cons b t ih =>
    intro u h
    simp [subdivFace', h.1, ih b h.2]

theorem chain_of_rot {f : Face} (hn : f.vertices.Nodup) : ∀ (t : List Nat) (u : Nat)
    (pre : List Nat), Rot f.vertices (u :: t ++ pre) → NextChain f u t := by
  intro t
  induction t with
  | nil => intro _ _ _; exact True.intro
  | cons b t ih =>
    intro u pre h
    refine ⟨nextVertex_of_rot hn (by simpa using h), ih b (pre ++ [u]) ?_⟩
    have := h.rotate1
    simpa using this

/-! ### The enumeration -/

theorem enumIter_mem (nmax : Nat) : ∀ k, k + 1 ≤ nmax →
    List.range' 1 (k + 1) ∈ iter (enumAppend nmax) k (enumBase nmax) := by
  intro k
  induction k with
  | zero =>
    intro h
    simp only [iter, enumBase]
    exact List.mem_map.2 ⟨1, List.mem_range.2 (by omega), rfl⟩
  | succ k ih =>
    intro h
    simp only [iter, enumAppend, List.mem_flatMap, List.mem_map]
    have e : List.range' 1 (k + 1) = List.range' 1 k ++ [k + 1] := by
      rw [List.range'_1_concat (s := 1) (n := k), Nat.add_comm 1 k]
    refine ⟨List.range' 1 (k + 1), ih (by omega), k + 2, ?_, ?_⟩
    · rw [e]
      simp only [upt, List.getLastD_concat, List.mem_range'_1]
      omega
    · rw [List.range'_1_concat (s := 1) (n := k + 1), Nat.add_comm 1 (k + 1)]

theorem enum_mem (m : Nat) : List.range' 0 (m + 3) ∈ enumerator (m + 3) (m + 3) := by
  unfold enumerator
  have e1 : m + 3 - 2 = m + 1 := by omega
  have e2 : m + 3 - 3 = m := by omega
  have e3 : m + 3 - 1 = m + 2 := by omega
  simp only [e1, e2, e3]
  refine List.mem_map.2 ⟨List.range' 1 (m + 1), enumIter_mem (m + 1) m (Nat.le_refl _), ?_⟩
  have e4 : List.range' 0 (m + 3) = 0 :: List.range' 1 (m + 2) := rfl
  rw [e4, List.range'_1_concat (s := 1) (n := m + 1), Nat.add_comm 1 (m + 1)]
  rfl

/-! ### No duplicate edge -/

theorem cue_snd (N : Nat → Nat → Bool) : ∀ (m a v : Nat),
    (∀ i, a ≤ i → i + 1 < a + m → N i (i + 1) = false) →
    containsUnacceptableEdgeSnd N v (List.range' a m) = false := by
  intro m
  induction m with
  | zero => intro _ _ _; rfl
  | succ m ih =>
    intro a v h
    cases m with
    | zero => rfl
    | succ m =>
      have e := ih (a + 1) a fun i h1 h2 => h i (by omega) (by omega)
      have hN := h a (Nat.le_refl a) (by omega)
      show containsUnacceptableEdgeSnd N v (a :: (a + 1) :: List.range' (a + 1 + 1) m) = false
      rw [containsUnacceptableEdgeSnd]
      simp only [hN, Bool.false_eq_true, and_false, ite_false]
      exact e

theorem cue (N : Nat → Nat → Bool) (n : Nat) (h : ∀ i, i + 1 < n → N i (i + 1) = false) :
    containsUnacceptableEdge N (List.range' 0 n) = false := by
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ n =>
      have e := cue_snd N (n + 1) 1 0 fun i _ h2 => h i (by omega)
      have hN := h 0 (by omega)
      show containsUnacceptableEdge N (0 :: 1 :: List.range' 2 n) = false
      rw [containsUnacceptableEdge]
      simp only [hN, Bool.false_eq_true, and_false, ite_false]
      exact e

theorem duplicateEdge_false (g : Graph) {f : Face} {a b : Nat}
    (hb : between f.vertices a b = []) : duplicateEdge g f a b = false := by
  unfold duplicateEdge directedLength
  rw [hb]
  by_cases hc : a = b <;> simp [hc]

/-- `makeFaceFinal_planegraphP`: making a face final is one of the generated polygons. -/
theorem makeFaceFinal_mem_generatePolygon (g : Graph) {f : Face} {v : Nat}
    (hn : f.vertices.Nodup) (h3 : 3 ≤ f.vertices.length) (hv : v ∈ f.vertices) :
    makeFaceFinal f g ∈ generatePolygon f.vertices.length v f g := by
  obtain ⟨r', hr⟩ := rot_of_mem hv
  have hL : (v :: r').length = f.vertices.length := hr.length_eq.symm
  have hrn : (v :: r').Nodup := hr.nodup hn
  have hnv : ∀ k, k < (v :: r').length → nextVertices f k v = (v :: r').getD k 0 :=
    fun k hk => nextVertices_eq hn hr k hk
  obtain ⟨m, hm⟩ : ∃ m, f.vertices.length = m + 3 := ⟨f.vertices.length - 3, by omega⟩
  have emap : (List.range' 0 (m + 3)).map (fun k => nextVertices f k v) = v :: r' := by
    have hL' : r'.length + 1 = f.vertices.length := hL
    refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul]
    rw [hnv i h2, getD_eq h2]
  have hdup : containsDuplicateEdge g f v (List.range' 0 (m + 3)) = false := by
    refine cue _ _ fun i hi => ?_
    have hi' : i + 1 < (v :: r').length := by omega
    rw [hnv i (by omega), hnv (i + 1) hi']
    have hd := decomp2 (v :: r') i hi'
    have hrot : Rot f.vertices ((v :: r').getD i 0 :: [] ++ (v :: r').getD (i + 1) 0 ::
        ((v :: r').drop (i + 2) ++ (v :: r').take i)) := by
      refine hr.trans ?_
      have := rot_append ((v :: r').take i)
        ((v :: r').getD i 0 :: (v :: r').getD (i + 1) 0 :: (v :: r').drop (i + 2))
      rw [← hd] at this
      simpa using this
    have hb := between_of_rot hn hrot
    exact duplicateEdge_false g hb
  have e1 : indexToVertexList f v (List.range' 0 (m + 3)) = some v :: r'.map some := by
    unfold indexToVertexList
    rw [emap]
    simp only [hideDups]
    rw [hideDupsRec_nodup r' v hrn]
  have e2 : subdivFace g f (some v :: r'.map some) = makeFaceFinal f g := by
    have : subdivFace g f (some v :: r'.map some) = subdivFace' g f v 0 (r'.map some) := by
      simp [subdivFace]
    rw [this]
    exact subdiv_chain g f r' v (chain_of_rot hn r' v [] (by simpa using hr))
  unfold generatePolygon
  rw [hm]
  refine List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, List.mem_filter.2 ⟨enum_mem m, ?_⟩, rfl⟩, ?_⟩
  · simp [hdup]
  · rw [e1, e2]

end Tame

namespace Kepler.Sample
open Set Function

/-- `facesAt_filter_makeFaceFinal`. -/
theorem goodFaces_makeFaceFinal {g : Tame.Graph} {f : Tame.Face} (hf : f ∈ g.faces)
    (h : goodFaces g) : goodFaces (Tame.makeFaceFinal f g) := by
  intro v hv
  have hF : (g.faces.filter fun x => decide (v ∈ x.vertices)).Perm (g.facesAt v) := h v hv
  have e1 : facesAtV2 (Tame.makeFaceFinal f g) v =
      (Tame.replace f [f.setFinal] g.faces).filter fun x => decide (v ∈ x.vertices) := rfl
  have e2 : (Tame.makeFaceFinal f g).facesAt v = Tame.replace f [f.setFinal] (g.facesAt v) := by
    unfold Tame.Graph.facesAt Tame.makeFaceFinal Tame.makeFaceFinalFaceList
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases g.faceListAt[v]? <;> rfl
  rw [e1, e2]
  by_cases hP : v ∈ f.vertices
  · have hP1 : (fun x : Tame.Face => decide (v ∈ x.vertices)) f = true := decide_eq_true hP
    have e3 : ([f.setFinal].filter fun x : Tame.Face => decide (v ∈ x.vertices)) =
        [f.setFinal] := by
      have : v ∈ f.setFinal.vertices := hP
      simp [this]
    refine (Tame.filter_replace_perm _ [f.setFinal] hf).trans ?_
    rw [e3]
    exact (Tame.replace_filter_perm hP1 hf hF.symm [f.setFinal]).symm
  · have hP1 : (fun x : Tame.Face => decide (v ∈ x.vertices)) f = false := decide_eq_false hP
    have e3 : ([f.setFinal].filter fun x : Tame.Face => decide (v ∈ x.vertices)) = [] := by
      have : v ∉ f.setFinal.vertices := hP
      simp [this]
    refine (Tame.filter_replace_perm _ [f.setFinal] hf).trans ?_
    rw [e3]
    exact (Tame.replace_filter_perm_neg hP1 hF.symm [f.setFinal]).symm

/-! ### A final loop -/

/-- A property that holds at a place of a list without repetition and goes over to the next
place holds at every place. -/
theorem closed_all {s : List (ℕ × ℕ)} (hs : s.Nodup) {P : ℕ × ℕ → Prop} {x0 : ℕ × ℕ}
    (hx0 : x0 ∈ s) (h0 : P x0) (hstep : ∀ x ∈ s, P x → P (nextEl s x)) : ∀ y ∈ s, P y := by
  obtain ⟨i0, hi0, rfl⟩ := List.getElem_of_mem hx0
  have hpos : 0 < s.length := by omega
  have key : ∀ k : ℕ, ∀ x, s[(i0 + k) % s.length]? = some x → P x := by
    intro k
    induction k with
    | zero =>
      intro x hx
      rw [Nat.add_zero, Nat.mod_eq_of_lt hi0, List.getElem?_eq_getElem hi0] at hx
      rw [← Option.some.inj hx]
      exact h0
    | succ k ih =>
      intro x hx
      have hj : (i0 + k) % s.length < s.length := Nat.mod_lt _ hpos
      have hPj := ih _ (List.getElem?_eq_getElem hj)
      have e : ((i0 + k) % s.length + 1) % s.length = (i0 + (k + 1)) % s.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      rw [← e] at hx
      rw [← nextEl_of hs hj (List.getElem?_eq_getElem hj) hx]
      exact hstep _ (List.getElem_mem hj) hPj
  intro y hy
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  refine key (j + s.length - i0) _ ?_
  have e : (i0 + (j + s.length - i0)) % s.length = j := by
    have : i0 + (j + s.length - i0) = j + s.length := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  rw [e]
  exact List.getElem?_eq_getElem hj

/-- `final_list_rot`, for the lengths: a final loop has the darts of a face of the list. -/
theorem final_loop_face {L : List (List ℕ)} (hg : GoodList L) {r : List (ℕ × ℕ)}
    (hrn : r.Nodup) (hf : FinalList L r) {l : List ℕ} (hl : l ∈ L) {j : ℤ} (hd : pr l j ∈ r) :
    r.length = l.length := by
  have hne := hg.2.1 l hl
  have hpn := pairs_nodup hg hl
  have h1 : ∀ y ∈ r, y ∈ listPairs l := by
    refine closed_all hrn hd ((mem_listPairs hne).2 ⟨j, rfl⟩) fun x hx hP => ?_
    rw [← hf x hx]
    obtain ⟨i, rfl⟩ := (mem_listPairs hne).1 hP
    rw [fList_pr hg hl]
    exact (mem_listPairs hne).2 ⟨_, rfl⟩
  have h2 : ∀ y ∈ listPairs l, y ∈ r := by
    refine closed_all hpn ((mem_listPairs hne).2 ⟨j, rfl⟩) hd fun x hx hP => ?_
    obtain ⟨i, rfl⟩ := (mem_listPairs hne).1 hx
    have e : fList L (pr l i) = nextEl (listPairs l) (pr l i) := by
      unfold fList
      rw [findFace_pr hg hl]
    rw [← e, hf _ hP]
    exact nextEl_mem hrn hP
  have hperm : r.Perm (listPairs l) :=
    (List.perm_ext_iff_of_nodup hrn hpn).2 fun a => ⟨h1 a, h2 a⟩
  rw [hperm.length_eq, listPairs_length]

theorem foldr_max_le : ∀ (L : List (List ℕ)) (l : List ℕ), l ∈ L →
    l.length ≤ (L.map List.length).foldr max 0 := by
  intro L
  induction L with
  | nil => intro l hl; cases hl
  | cons a t ih =>
    intro l hl
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.1 hl with rfl | hl
    · exact le_max_left _ _
    · exact le_trans (ih l hl) (le_max_right _ _)

/-! ### `mem_makeFaceFinal_planeGraphP_etc` -/

section
variable {L : List (List ℕ)} {N : List (List (ℕ × ℕ))}

theorem mem_makeFaceFinal_aux {g : Tame.Graph} {p : ℕ} (f : Tame.Face)
    (hfe : f = Tame.minimalFace g.nonFinals) (hnf : g.final ≠ true) (hg : GoodList L)
    (hnorm : NormalList L N) (hp : (L.map List.length).foldr max 0 - 3 = p)
    (hmatch : MatchQuotientList g L N) (hr : (hypermapOfList L).IsRestricted)
    (hu : ∀ l ∈ quotientList L N, l.Nodup) (hfin : FinalList L (loopChoice2 g L N).1)
    (hvert : {v | v ∈ g.vertices} = elementsOfList (Tame.fgraph g)) (hgf : goodFaces g) :
    MatchQuotientList (Tame.makeFaceFinal f g) L N ∧
      Tame.makeFaceFinal f g ∈ Tame.nextPlane p g ∧
      {v | v ∈ (Tame.makeFaceFinal f g).vertices} =
        elementsOfList (Tame.fgraph (Tame.makeFaceFinal f g)) ∧
      goodFaces (Tame.makeFaceFinal f g) ∧
      g.finals.length < (Tame.makeFaceFinal f g).finals.length := by
  have hend : (hypermapOfList L).IsEdgeNondegenerate := hr.2.2.2.2.2.2.1
  obtain ⟨-, -, -, -, r0, hr0, hdr, e⟩ := loopChoice_eq hg hnorm hend hnf hmatch hu
  have hfin0 : FinalList L r0 := by
    rw [e] at hfin
    exact hfin
  have hne : g.nonFinals ≠ [] := by
    intro h
    apply hnf
    simp [Tame.Graph.final, h]
  have hfm : f ∈ g.nonFinals := hfe ▸ Tame.minimalFace_mem hne
  have hf : f ∈ g.faces := Tame.nonFinals_mem hfm
  have hffin : f.final = false := Tame.nonFinals_final hfm
  have hfQ : f.vertices ∈ quotientList L N := by
    rw [← hmatch.2]
    exact List.mem_map_of_mem hf
  have hgQ := good_list_quotient hnorm hend hg
  have hfne := hgQ.2.1 _ hfQ
  have hfn := hu _ hfQ
  have hv : Tame.minimalVertex g f ∈ f.vertices := Tame.minimalVertex_mem hfne
  obtain ⟨j, hj⟩ := exists_cyc hv
  have hd : choiceDart g = pr f.vertices (j - 1) := by
    unfold choiceDart pr
    rw [← hfe, ← hj, prevEl_cyc hfne hfn, sub_add_cancel]
  -- the loop of the face
  obtain ⟨s, hs, hcs⟩ := List.mem_map.1 hfQ
  have hpairs : listPairs f.vertices = lastsA (fList L ∘ eList) s := by
    rw [← hcs]
    exact core_pairs hg hnorm hs
  have hds : choiceDart g ∈ s := by
    refine (lasts_sublist (fList L ∘ eList) s).subset ?_
    rw [← hpairs, hd]
    exact (mem_listPairs hfne).2 ⟨_, rfl⟩
  have hsr : s = r0 := loop_unique hnorm.1 hs hr0 hds hdr
  rw [hsr] at hpairs
  have hpr : listPairs f.vertices = r0 := by
    rw [hpairs, lasts_eq_filter hg hend hnorm hr0]
    exact List.filter_eq_self.2 fun x hx => decide_eq_true (hfin0 x hx).symm
  -- the size of the face
  obtain ⟨hrd, hrn, -, -, -⟩ := loop_facts hnorm hr0
  obtain ⟨l, hl, i, hi⟩ := (mem_darts hg).1 (hrd _ hdr)
  have hlen : f.vertices.length = l.length := by
    rw [← listPairs_length, hpr]
    exact final_loop_face hg hrn hfin0 hl (hi ▸ hdr)
  have h3 : 3 ≤ l.length := by
    have := hr.2.2.2.2.2.2.2.2 (pr l i) (by rw [(good_elms hg).1]; exact pr_mem hg hl i)
    rwa [face_orbit hg hl, faceDarts_ncard hg hl] at this
  have hle := foldr_max_le L l hl
  have hgen := Tame.makeFaceFinal_mem_generatePolygon g hfn (by omega) hv
  have hnext : Tame.makeFaceFinal f g ∈ Tame.nextPlane p g := by
    have hemp : g.nonFinals.isEmpty = false := by
      cases h : g.nonFinals with
      | nil => exact absurd h hne
      | cons a t => rfl
    simp only [Tame.nextPlane, hemp, Bool.false_eq_true, ite_false]
    rw [← hfe]
    refine List.mem_flatMap.2 ⟨f.vertices.length, ?_, hgen⟩
    simp only [Tame.upt, Tame.maxGon, List.mem_range'_1]
    omega
  refine ⟨⟨?_, ?_⟩, hnext, ?_, goodFaces_makeFaceFinal hf hgf, Tame.makeFaceFinal_mono hf hffin⟩
  · intro f' hf'
    obtain ⟨hm, hfin'⟩ := List.mem_filter.1 hf'
    have hm' : f' ∈ Tame.replace f [f.setFinal] g.faces := hm
    rcases Tame.mem_replace hm' with h | h
    · rw [List.mem_singleton.1 h]
      show listPairs f.vertices ∈ N ∧ FinalList L (listPairs f.vertices)
      rw [hpr]
      exact ⟨hr0, hfin0⟩
    · exact hmatch.1 f' (List.mem_filter.2 ⟨h, hfin'⟩)
  · rw [Tame.fgraph_makeFaceFinal]
    exact hmatch.2
  · rw [Tame.fgraph_makeFaceFinal]
    exact hvert

/-- `mem_makeFaceFinal_planeGraphP_etc`, with the step of `nextPlane` in place of
`planegraphP`. -/
theorem mem_makeFaceFinal {g : Tame.Graph} {p : ℕ} (hnf : g.final ≠ true) (hg : GoodList L)
    (hnorm : NormalList L N) (hp : (L.map List.length).foldr max 0 - 3 = p)
    (hmatch : MatchQuotientList g L N) (hr : (hypermapOfList L).IsRestricted)
    (hu : ∀ l ∈ quotientList L N, l.Nodup) (hfin : FinalList L (loopChoice2 g L N).1)
    (hvert : {v | v ∈ g.vertices} = elementsOfList (Tame.fgraph g)) (hgf : goodFaces g) :
    ∃ g', MatchQuotientList g' L N ∧ g' ∈ Tame.nextPlane p g ∧
      {v | v ∈ g'.vertices} = elementsOfList (Tame.fgraph g') ∧ goodFaces g' ∧
      g.finals.length < g'.finals.length :=
  ⟨_, mem_makeFaceFinal_aux _ rfl hnf hg hnorm hp hmatch hr hu hfin hvert hgf⟩

end

end Kepler.Sample
