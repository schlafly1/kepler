/-
Sample port, stage 44 of `restricted_hypermaps_are_planegraphs_v4`: the planar index of the
edge walkup of a hypermap (`hypermap/hypermap.hl`, `planar_index`, `lemma_planar_hypermap`,
`lemma_card_walkup_dart`, `lemma_desc_planar_index`, `lemmaBISHKQW`, `lemmaFOAGLPA`).

The planar index of the edge walkup at a dart is at least the planar index of the hypermap.
So the planar index of a hypermap is at most `0`, and the edge walkup of a planar hypermap at
a dart is planar.

* `Hypermap.planarIndex`, `Hypermap.planar_iff`;
* `walkup_darts`, `walkup_index`;
* `Hypermap.empty_counts`, `Hypermap.index_nonpos`, `Hypermap.planarIndex_nonpos`;
* `planar_walkup`.
-/
import KeplerSample.WalkupComp

namespace Kepler.Sample
open Function Set

variable {α : Type*}

/-- `planar_index`. -/
noncomputable def Hypermap.planarIndex (H : Hypermap α) : ℤ :=
  (H.numberOfEdges : ℤ) + H.numberOfNodes + H.numberOfFaces - H.dart.ncard -
    2 * H.numberOfComponents

/-- `lemma_planar_hypermap`. -/
theorem Hypermap.planar_iff (H : Hypermap α) : H.Planar ↔ H.planarIndex = 0 := by
  unfold Hypermap.Planar Hypermap.planarIndex
  omega

/-- `lemma_card_walkup_dart`. -/
theorem walkup_darts (H : Hypermap α) {x : α} (hx : x ∈ H.dart) :
    (H.edgeWalkup x).dart.ncard + 1 = H.dart.ncard :=
  Set.ncard_sdiff_singleton_add_one hx H.finite_dart

/-- `lemma_desc_planar_index`, the first part of `lemmaBISHKQW`: the planar index of the walkup
at a dart. -/
theorem walkup_index (H : Hypermap α) {x : α} (hx : x ∈ H.dart) :
    H.planarIndex ≤ (H.edgeWalkup x).planarIndex := by
  have hd := walkup_darts H hx
  unfold Hypermap.planarIndex
  by_cases he : H.edgeMap x = x
  · by_cases hn : H.nodeMap x = x
    · have hf : H.faceMap x = x := by
        have h1 := H.nfe x
        rw [he] at h1
        exact H.node_permutes.2.1 (h1.trans hn.symm)
      have h1 := walkup_edges_fix H hx he
      have h2 := walkup_nodes_fix H hx hn
      have h3 := walkup_faces_fix H hx hf
      have h4 := walkup_comps_isolated H hx hn hf
      omega
    · have hf : H.faceMap x ≠ x := by
        intro hf
        apply hn
        have h1 := H.nfe x
        rw [he, hf] at h1
        exact h1
      have h1 := walkup_edges_fix H hx he
      have h2 := walkup_nodes_move H hn
      have h3 := walkup_faces_move H hf
      have h4 := walkup_comps_degen H hx (Or.inl he)
      omega
  · by_cases hn : H.nodeMap x = x
    · have hf : H.faceMap x ≠ x := fun hf => he (by
        have h1 := H.enf x
        rw [hf, hn] at h1
        exact h1)
      have h1 := walkup_edges_degen H he (Or.inl hn)
      have h2 := walkup_nodes_fix H hx hn
      have h3 := walkup_faces_move H hf
      have h4 := walkup_comps_degen H hx (Or.inr (Or.inl hn))
      omega
    · by_cases hf : H.faceMap x = x
      · have h1 := walkup_edges_degen H he (Or.inr hf)
        have h2 := walkup_nodes_move H hn
        have h3 := walkup_faces_fix H hx hf
        have h4 := walkup_comps_degen H hx (Or.inr (Or.inr hf))
        omega
      · have h2 := walkup_nodes_move H hn
        have h3 := walkup_faces_move H hf
        by_cases hs : H.nodeMap x ∈ H.edge x
        · have h1 := walkup_edges_split H hx he hn hf hs
          have h4 := walkup_comps_split H hx
          omega
        · have h1 := walkup_edges_merge H hx he hn hf hs
          have h4 := walkup_comps_merge H hx he hn hf hs
          omega

theorem Hypermap.empty_counts (H : Hypermap α) (h : H.dart = ∅) :
    H.numberOfEdges = 0 ∧ H.numberOfNodes = 0 ∧ H.numberOfFaces = 0 ∧
      H.numberOfComponents = 0 := by
  have ho : ∀ f : α → α, setOfOrbits (∅ : Set α) f = ∅ := by
    intro f
    ext o
    simp [setOfOrbits]
  have hc : H.setPartComponents (∅ : Set α) = ∅ := by
    ext c
    simp [Hypermap.setPartComponents]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (setOfOrbits H.dart H.edgeMap).ncard = 0
    rw [h, ho, Set.ncard_empty]
  · show (setOfOrbits H.dart H.nodeMap).ncard = 0
    rw [h, ho, Set.ncard_empty]
  · show (setOfOrbits H.dart H.faceMap).ncard = 0
    rw [h, ho, Set.ncard_empty]
  · show (H.setPartComponents H.dart).ncard = 0
    rw [h, hc, Set.ncard_empty]

theorem Hypermap.index_nonpos : ∀ (n : ℕ) (H : Hypermap α), H.dart.ncard = n →
    H.planarIndex ≤ 0 := by
  intro n
  induction n with
  | zero =>
    intro H hn
    have h := (Set.ncard_eq_zero H.finite_dart).1 hn
    obtain ⟨h1, h2, h3, h4⟩ := H.empty_counts h
    unfold Hypermap.planarIndex
    rw [h1, h2, h3, h4, hn]
    simp
  | succ n ih =>
    intro H hn
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (s := H.dart) (by omega)
    have hd := walkup_darts H hx
    exact (walkup_index H hx).trans (ih (H.edgeWalkup x) (by omega))

/-- `lemmaFOAGLPA`: the planar index of a hypermap is at most `0`. -/
theorem Hypermap.planarIndex_nonpos (H : Hypermap α) : H.planarIndex ≤ 0 :=
  Hypermap.index_nonpos _ H rfl

/-- The edge walkup of a planar hypermap at a dart is planar. -/
theorem planar_walkup (H : Hypermap α) {x : α} (hx : x ∈ H.dart) (hp : H.Planar) :
    (H.edgeWalkup x).Planar := by
  rw [Hypermap.planar_iff] at hp ⊢
  have h1 := walkup_index H hx
  have h2 := (H.edgeWalkup x).planarIndex_nonpos
  omega

end Kepler.Sample
