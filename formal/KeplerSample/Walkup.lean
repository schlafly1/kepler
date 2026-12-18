/-
Sample port, stage 43 of `restricted_hypermaps_are_planegraphs_v4`: the edge walkup of a
hypermap and the numbers of its nodes, faces and edges (`hypermap/hypermap.hl`, `edge_walkup`,
`lemma_walkup_nodes`, `lemma_walkup_faces`, `lemma_walkup_edges`, `lemma_edge_split`,
`lemma_edge_merge`, `lemma_walkup_count_nodes`, `lemma_walkup_count_faces`,
`lemma_splitting_case_count_edges`, `lemma_merge_case_count_edges`).

The edge walkup of `H` at `x` has the darts of `H` without `x`, the node map and the face map
that skip `x`, and the edge map that is the inverse of their composition.  If `x` is
degenerate, the composition is the map `n ∘ f` that skips `x`; if not, it is that map, composed
with the transposition of `e x` and `e (n x)`.

* `orbitMap_inv`, `orbits_inv`: the orbits of the inverse of a permutation;
* `Hypermap.enf`, `Hypermap.nfe`, `Hypermap.fen`;
* `invOf`, `invOf_left`, `perm_invOf`, `perm_skipAt'`;
* `Hypermap.edgeWalkup`: `edge_walkup`;
* `walkup_comp_degen`, `walkup_comp_nondeg`: the inverse of the edge map of the walkup;
* `walkup_nodes_fix`, `walkup_nodes_move`, `walkup_faces_fix`, `walkup_faces_move`;
* `Hypermap.edges_eq`, `walkup_edges_fix`, `walkup_edges_degen`, `walkup_split_iff`,
  `walkup_edges_aux`, `walkup_edges_split`, `walkup_edges_merge`.
-/
import KeplerSample.OrbitCount

namespace Kepler.Sample
open Function Set

variable {α : Type*}

/-- The orbits of the inverse of a permutation. -/
theorem orbitMap_inv {p q : α → α} (hp : PerPerm p) (hqp : ∀ y, q (p y) = y) (y : α) :
    orbitMap q y = orbitMap p y := by
  have hpq : ∀ z, p (q z) = z := by
    intro z
    obtain ⟨m, hm, e⟩ := hp.2 z
    have h1 : p^[m - 1 + 1] z = p (p^[m - 1] z) := iterate_succ_apply' _ _ _
    rw [show m - 1 + 1 = m by omega, e] at h1
    rw [h1, hqp]
  have h1 : ∀ n z, q^[n] (p^[n] z) = z := by
    intro n
    induction n with
    | zero => exact fun z => rfl
    | succ n ih =>
      intro z
      rw [iterate_succ_apply' p, iterate_succ_apply, hqp, ih]
  have h2 : ∀ n z, p^[n] (q^[n] z) = z := by
    intro n
    induction n with
    | zero => exact fun z => rfl
    | succ n ih =>
      intro z
      rw [iterate_succ_apply' q, iterate_succ_apply, hpq, ih]
  ext z
  constructor
  · intro hz
    obtain ⟨n, rfl⟩ := mem_orbitMap.1 hz
    exact orbitMap_symm hp (mem_orbitMap.2 ⟨n, h2 n y⟩)
  · intro hz
    obtain ⟨n, hn⟩ := mem_orbitMap.1 (orbitMap_symm hp hz)
    exact mem_orbitMap.2 ⟨n, by rw [← hn, h1]⟩

theorem orbits_inv {p q : α → α} (hp : PerPerm p) (hqp : ∀ y, q (p y) = y) (D : Set α) :
    setOfOrbits D q = setOfOrbits D p := by
  ext o
  simp only [setOfOrbits, mem_ofPred_eq, orbitMap_inv hp hqp]

theorem Hypermap.enf (H : Hypermap α) (y : α) : H.edgeMap (H.nodeMap (H.faceMap y)) = y :=
  congrFun H.comp_eq y

theorem Hypermap.nfe (H : Hypermap α) (y : α) : H.nodeMap (H.faceMap (H.edgeMap y)) = y :=
  H.edge_permutes.2.1 (H.enf (H.edgeMap y))

theorem Hypermap.fen (H : Hypermap α) (y : α) : H.faceMap (H.edgeMap (H.nodeMap y)) = y :=
  H.node_permutes.2.1 (H.nfe (H.nodeMap y))

/-- The inverse of a map of a type with the point `x`. -/
noncomputable def invOf (x : α) (g : α → α) : α → α := @invFun _ _ ⟨x⟩ g

theorem invOf_left (x : α) {g : α → α} (hg : Injective g) (y : α) : invOf x g (g y) = y :=
  @leftInverse_invFun _ _ ⟨x⟩ g hg y

theorem perm_invOf (x : α) {g : α → α} {D : Set α} (hg : Permutes g D) :
    Permutes (invOf x g) D := by
  have hr : ∀ z, g (invOf x g z) = z := fun z => @rightInverse_invFun _ _ ⟨x⟩ g hg.2.2 z
  refine ⟨fun y hy => ?_, fun u v huv => ?_, fun y => ⟨g y, invOf_left x hg.2.1 y⟩⟩
  · have h := invOf_left x hg.2.1 y
    rw [hg.1 y hy] at h
    exact h
  · exact (hr u).symm.trans ((congrArg g huv).trans (hr v))

theorem perm_skipAt' {p : α → α} {D : Set α} (hp : Permutes p D) (x : α) :
    Permutes (skipAt p x) (D \ {x}) := by
  by_cases hx : x ∈ D
  · exact perm_skipAt hp hx
  · rw [skipAt_fix hp.2.1 (hp.1 x hx), Set.sdiff_singleton_eq_self hx]
    exact hp

/-- `edge_walkup`. -/
noncomputable def Hypermap.edgeWalkup (H : Hypermap α) (x : α) : Hypermap α where
  dart := H.dart \ {x}
  edgeMap := invOf x (skipAt H.nodeMap x ∘ skipAt H.faceMap x)
  nodeMap := skipAt H.nodeMap x
  faceMap := skipAt H.faceMap x
  finite_dart := H.finite_dart.subset sdiff_subset
  edge_permutes := perm_invOf x
    (perm_comp (perm_skipAt' H.node_permutes x) (perm_skipAt' H.face_permutes x))
  node_permutes := perm_skipAt' H.node_permutes x
  face_permutes := perm_skipAt' H.face_permutes x
  comp_eq := funext fun y => invOf_left x
    ((perm_skipAt' H.node_permutes x).2.1.comp (perm_skipAt' H.face_permutes x).2.1) y

/-- The inverse of the edge map of the walkup at a degenerate dart. -/
theorem walkup_comp_degen (H : Hypermap α) {x : α}
    (h : H.edgeMap x = x ∨ H.nodeMap x = x ∨ H.faceMap x = x) :
    skipAt H.nodeMap x ∘ skipAt H.faceMap x = skipAt (H.nodeMap ∘ H.faceMap) x := by
  have hni := H.node_permutes.2.1
  have hfi := H.face_permutes.2.1
  have hgx_of_e : H.edgeMap x = x → H.nodeMap (H.faceMap x) = x := fun e => by
    have h1 := H.nfe x
    rw [e] at h1
    exact h1
  funext y
  rw [comp_apply]
  by_cases hy : y = x
  · rw [hy, skipAt_self, skipAt_self, skipAt_self]
  by_cases hfy : H.faceMap y = x
  · have hfx : H.faceMap x ≠ x := fun e => hy (hfi (hfy.trans e.symm))
    rw [skipAt_of_eq hy hfy]
    by_cases hgx : H.nodeMap (H.faceMap x) = x
    · rw [skipAt_of_eq hfx hgx]
      by_cases hnx : H.nodeMap x = x
      · have hgy : (H.nodeMap ∘ H.faceMap) y = x := by rw [comp_apply, hfy, hnx]
        rw [skipAt_of_eq hy hgy, comp_apply, hgx, hnx]
      · have hgy : (H.nodeMap ∘ H.faceMap) y ≠ x := by
          rw [comp_apply, hfy]
          exact hnx
        rw [skipAt_of_ne hy hgy, comp_apply, hfy]
    · rw [skipAt_of_ne hfx hgx]
      have hnx : H.nodeMap x = x := by
        rcases h with h | h | h
        · exact absurd (hgx_of_e h) hgx
        · exact h
        · exact absurd h hfx
      have hgy : (H.nodeMap ∘ H.faceMap) y = x := by rw [comp_apply, hfy, hnx]
      exact (skipAt_of_eq (p := H.nodeMap ∘ H.faceMap) hy hgy).symm
  · rw [skipAt_of_ne hy hfy]
    by_cases hgy : H.nodeMap (H.faceMap y) = x
    · rw [skipAt_of_eq hfy hgy]
      have hfx : H.faceMap x = x := by
        rcases h with h | h | h
        · exact absurd (hfi (hni (hgy.trans (hgx_of_e h).symm))) hy
        · exact absurd (hni (hgy.trans h.symm)) hfy
        · exact h
      have hgy' : (H.nodeMap ∘ H.faceMap) y = x := hgy
      rw [skipAt_of_eq hy hgy', comp_apply, hfx]
    · rw [skipAt_of_ne hfy hgy]
      exact (skipAt_of_ne (p := H.nodeMap ∘ H.faceMap) hy hgy).symm

/-- The inverse of the edge map of the walkup at a nondegenerate dart. -/
theorem walkup_comp_nondeg (H : Hypermap α) {x : α} (he : H.edgeMap x ≠ x)
    (hn : H.nodeMap x ≠ x) (hf : H.faceMap x ≠ x) :
    skipAt H.nodeMap x ∘ skipAt H.faceMap x =
      skipAt (H.nodeMap ∘ H.faceMap) x ∘ swp (H.edgeMap x) (H.edgeMap (H.nodeMap x)) := by
  have hni := H.node_permutes.2.1
  have hfi := H.face_permutes.2.1
  have hfa : H.faceMap (H.edgeMap (H.nodeMap x)) = x := H.fen x
  have hgb : H.nodeMap (H.faceMap (H.edgeMap x)) = x := H.nfe x
  have hax : H.edgeMap (H.nodeMap x) ≠ x := fun e => hf (by
    have h1 := hfa
    rw [e] at h1
    exact h1)
  have hgx : H.nodeMap (H.faceMap x) ≠ x := fun e => he (by
    have h1 := H.enf x
    rw [e] at h1
    exact h1)
  have hfb : H.faceMap (H.edgeMap x) ≠ x := fun e => hn (by
    have h1 := hgb
    rw [e] at h1
    exact h1)
  funext y
  rw [comp_apply, comp_apply]
  by_cases hy : y = x
  · rw [hy, skipAt_self, skipAt_self, swp_of_ne (Ne.symm he) (Ne.symm hax), skipAt_self]
  by_cases hyb : y = H.edgeMap x
  · have hga : (H.nodeMap ∘ H.faceMap) (H.edgeMap (H.nodeMap x)) ≠ x := by
      rw [comp_apply, hfa]
      exact hn
    rw [hyb, swp_left, skipAt_of_ne he hfb, skipAt_of_eq hfb hgb]
    exact ((skipAt_of_ne (p := H.nodeMap ∘ H.faceMap) hax hga).trans
      (congrArg H.nodeMap hfa)).symm
  by_cases hya : y = H.edgeMap (H.nodeMap x)
  · have hgb' : (H.nodeMap ∘ H.faceMap) (H.edgeMap x) = x := hgb
    rw [hya, swp_right, skipAt_of_eq hax hfa, skipAt_of_ne hf hgx]
    exact (skipAt_of_eq (p := H.nodeMap ∘ H.faceMap) he hgb').symm
  · have hfy : H.faceMap y ≠ x := fun e => hya (hfi (e.trans hfa.symm))
    have hgy : H.nodeMap (H.faceMap y) ≠ x := fun e => hyb (hfi (hni (e.trans hgb.symm)))
    rw [swp_of_ne hyb hya, skipAt_of_ne hy hfy, skipAt_of_ne hfy hgy]
    exact (skipAt_of_ne (p := H.nodeMap ∘ H.faceMap) hy hgy).symm

/-! ### Nodes and faces of the walkup -/

theorem walkup_nodes_fix (H : Hypermap α) {x : α} (hx : x ∈ H.dart) (h : H.nodeMap x = x) :
    (H.edgeWalkup x).numberOfNodes + 1 = H.numberOfNodes :=
  count_skipAt_fix H.finite_dart H.node_permutes hx h

theorem walkup_nodes_move (H : Hypermap α) {x : α} (h : H.nodeMap x ≠ x) :
    (H.edgeWalkup x).numberOfNodes = H.numberOfNodes :=
  count_skipAt_move H.finite_dart H.node_permutes h

theorem walkup_faces_fix (H : Hypermap α) {x : α} (hx : x ∈ H.dart) (h : H.faceMap x = x) :
    (H.edgeWalkup x).numberOfFaces + 1 = H.numberOfFaces :=
  count_skipAt_fix H.finite_dart H.face_permutes hx h

theorem walkup_faces_move (H : Hypermap α) {x : α} (h : H.faceMap x ≠ x) :
    (H.edgeWalkup x).numberOfFaces = H.numberOfFaces :=
  count_skipAt_move H.finite_dart H.face_permutes h

/-! ### Edges of the walkup -/

/-- The edges are the orbits of the composition of the node map and of the face map. -/
theorem Hypermap.edges_eq (H : Hypermap α) :
    H.numberOfEdges = numberOfOrbits H.dart (H.nodeMap ∘ H.faceMap) := by
  have hpp := perm_perPerm H.finite_dart (perm_comp H.node_permutes H.face_permutes)
  show (setOfOrbits H.dart H.edgeMap).ncard = _
  rw [orbits_inv (q := H.edgeMap) hpp H.enf]
  rfl

theorem walkup_edges_fix (H : Hypermap α) {x : α} (hx : x ∈ H.dart) (he : H.edgeMap x = x) :
    (H.edgeWalkup x).numberOfEdges + 1 = H.numberOfEdges := by
  have e1 : (H.edgeWalkup x).numberOfEdges = numberOfOrbits (H.dart \ {x})
      (skipAt H.nodeMap x ∘ skipAt H.faceMap x) := (H.edgeWalkup x).edges_eq
  have hgx : (H.nodeMap ∘ H.faceMap) x = x := by
    have h1 := H.nfe x
    rw [he] at h1
    exact h1
  rw [e1, walkup_comp_degen H (Or.inl he), H.edges_eq]
  exact count_skipAt_fix H.finite_dart (perm_comp H.node_permutes H.face_permutes) hx hgx

theorem walkup_edges_degen (H : Hypermap α) {x : α} (he : H.edgeMap x ≠ x)
    (h : H.nodeMap x = x ∨ H.faceMap x = x) :
    (H.edgeWalkup x).numberOfEdges = H.numberOfEdges := by
  have e1 : (H.edgeWalkup x).numberOfEdges = numberOfOrbits (H.dart \ {x})
      (skipAt H.nodeMap x ∘ skipAt H.faceMap x) := (H.edgeWalkup x).edges_eq
  have hgx : (H.nodeMap ∘ H.faceMap) x ≠ x := fun e => he (by
    have h1 := H.enf x
    rw [show H.nodeMap (H.faceMap x) = x from e] at h1
    exact h1)
  rw [e1, walkup_comp_degen H (Or.inr h), H.edges_eq]
  exact count_skipAt_move H.finite_dart (perm_comp H.node_permutes H.face_permutes) hgx

/-- The two darts of the transposition are in an orbit if and only if `n x` is in the edge of
`x` (`is_edge_split`). -/
theorem walkup_split_iff (H : Hypermap α) {x : α} (he : H.edgeMap x ≠ x)
    (hf : H.faceMap x ≠ x) :
    H.edgeMap (H.nodeMap x) ∈ orbitMap (skipAt (H.nodeMap ∘ H.faceMap) x) (H.edgeMap x) ↔
      H.nodeMap x ∈ H.edge x := by
  have hg := perm_comp H.node_permutes H.face_permutes
  have hgp := perm_perPerm H.finite_dart hg
  have hep := perm_perPerm H.finite_dart H.edge_permutes
  have hax : H.edgeMap (H.nodeMap x) ≠ x := fun e => hf (by
    have h1 := H.fen x
    rw [e] at h1
    exact h1)
  have e1 : orbitMap (H.edgeMap) (H.edgeMap x) = orbitMap H.edgeMap x :=
    orbitMap_eq hep (orbitMap_step _ (orbitMap_self _ x))
  have e2 : orbitMap (H.edgeMap) (H.edgeMap (H.nodeMap x)) = orbitMap H.edgeMap (H.nodeMap x) :=
    orbitMap_eq hep (orbitMap_step _ (orbitMap_self _ _))
  rw [skipAt_orbit hg.2.1 he, ← orbitMap_inv (q := H.edgeMap) hgp H.enf, e1]
  constructor
  · rintro ⟨h1, -⟩
    have h2 := orbitMap_eq hep h1
    rw [e2] at h2
    show H.nodeMap x ∈ orbitMap H.edgeMap x
    rw [← h2]
    exact orbitMap_self _ _
  · intro h1
    exact ⟨orbitMap_step _ h1, fun e => hax e⟩

theorem walkup_edges_aux (H : Hypermap α) {x : α} (hx : x ∈ H.dart) (he : H.edgeMap x ≠ x)
    (hn : H.nodeMap x ≠ x) (hf : H.faceMap x ≠ x) :
    Permutes (skipAt (H.nodeMap ∘ H.faceMap) x) (H.dart \ {x}) ∧
      H.edgeMap x ∈ H.dart \ {x} ∧ H.edgeMap (H.nodeMap x) ∈ H.dart \ {x} ∧
      H.edgeMap x ≠ H.edgeMap (H.nodeMap x) ∧
      numberOfOrbits (H.dart \ {x}) (skipAt (H.nodeMap ∘ H.faceMap) x) = H.numberOfEdges ∧
      (H.edgeWalkup x).numberOfEdges = numberOfOrbits (H.dart \ {x})
        (skipAt (H.nodeMap ∘ H.faceMap) x ∘ swp (H.edgeMap x) (H.edgeMap (H.nodeMap x))) := by
  have hg := perm_comp H.node_permutes H.face_permutes
  have hax : H.edgeMap (H.nodeMap x) ≠ x := fun e => hf (by
    have h1 := H.fen x
    rw [e] at h1
    exact h1)
  have hgx : (H.nodeMap ∘ H.faceMap) x ≠ x := fun e => he (by
    have h1 := H.enf x
    rw [show H.nodeMap (H.faceMap x) = x from e] at h1
    exact h1)
  have hnx : H.nodeMap x ∈ H.dart := iterate_orbit H.node_permutes 1 hx
  refine ⟨perm_skipAt hg hx, ⟨iterate_orbit H.edge_permutes 1 hx, fun e => he e⟩,
    ⟨iterate_orbit H.edge_permutes 1 hnx, fun e => hax e⟩,
    fun e => hn (H.edge_permutes.2.1 e).symm, ?_, ?_⟩
  · rw [H.edges_eq]
    exact count_skipAt_move H.finite_dart hg hgx
  · have e1 : (H.edgeWalkup x).numberOfEdges = numberOfOrbits (H.dart \ {x})
        (skipAt H.nodeMap x ∘ skipAt H.faceMap x) := (H.edgeWalkup x).edges_eq
    rw [e1, walkup_comp_nondeg H he hn hf]

/-- `lemma_splitting_case_count_edges`. -/
theorem walkup_edges_split (H : Hypermap α) {x : α} (hx : x ∈ H.dart) (he : H.edgeMap x ≠ x)
    (hn : H.nodeMap x ≠ x) (hf : H.faceMap x ≠ x) (hs : H.nodeMap x ∈ H.edge x) :
    (H.edgeWalkup x).numberOfEdges = H.numberOfEdges + 1 := by
  obtain ⟨hp, hb, ha, hba, e1, e2⟩ := walkup_edges_aux H hx he hn hf
  rw [e2, ← e1]
  exact swp_split (H.finite_dart.subset sdiff_subset) hp hb ha hba
    ((walkup_split_iff H he hf).2 hs)

/-- `lemma_merge_case_count_edges`. -/
theorem walkup_edges_merge (H : Hypermap α) {x : α} (hx : x ∈ H.dart) (he : H.edgeMap x ≠ x)
    (hn : H.nodeMap x ≠ x) (hf : H.faceMap x ≠ x) (hs : H.nodeMap x ∉ H.edge x) :
    (H.edgeWalkup x).numberOfEdges + 1 = H.numberOfEdges := by
  obtain ⟨hp, hb, ha, -, e1, e2⟩ := walkup_edges_aux H hx he hn hf
  rw [e2, ← e1]
  exact swp_merge (H.finite_dart.subset sdiff_subset) hp hb ha
    (fun h => hs ((walkup_split_iff H he hf).1 h))

end Kepler.Sample
