/-
Sample port, stage 45 of `restricted_hypermaps_are_planegraphs_v4`: the node walkup and the face
walkup of a hypermap (`hypermap/hypermap.hl`, `shift`, `shift_lemma`, `node_walkup`,
`face_walkup`, `lemma_planar_invariant_shift`, `lemmaBISHKQW`, `dart_node_walkup`,
`node_map_node_walkup`, `face_map_node_walkup`, `dart_face_walkup`, `face_map_face_walkup`,
`node_map_face_walkup`).

The shift of a hypermap has the maps `n, f, e`; it has the same planar index.  The node walkup
and the face walkup are the edge walkups of the shifts, so that the node walkup and the face
walkup of a planar hypermap at a dart are planar.

* `Hypermap.shift`, `shift_step`, `shift_path`, `shift_comb`, `shift_comps`, `shift_index`,
  `shift_planar`;
* `walkup_edge_inv`, `walkup_edge_self`, `walkup_edge_node`, `walkup_edge_pre`,
  `walkup_edge_other`: the edge map of the edge walkup;
* `Hypermap.nodeWalkup`, `planar_nodeWalkup`, `nodeWalkup_dart`, `nodeWalkup_edge`,
  `nodeWalkup_face`, `nodeWalkup_node_self`, `nodeWalkup_node_face`, `nodeWalkup_node_pre`,
  `nodeWalkup_node_other`;
* `Hypermap.faceWalkup`, `planar_faceWalkup`, `faceWalkup_dart`, `faceWalkup_edge`,
  `faceWalkup_node`, `faceWalkup_face_self`, `faceWalkup_face_edge`, `faceWalkup_face_pre`,
  `faceWalkup_face_other`.
-/
import KeplerSample.PlanarIndex

namespace Kepler.Sample
open Function Set

variable {α : Type*}

/-- `shift`. -/
def Hypermap.shift (H : Hypermap α) : Hypermap α where
  dart := H.dart
  edgeMap := H.nodeMap
  nodeMap := H.faceMap
  faceMap := H.edgeMap
  finite_dart := H.finite_dart
  edge_permutes := H.node_permutes
  node_permutes := H.face_permutes
  face_permutes := H.edge_permutes
  comp_eq := funext H.nfe

theorem shift_step (H : Hypermap α) (a b : α) : H.shift.goOneStep a b ↔ H.goOneStep a b := by
  show (b = H.nodeMap a ∨ b = H.faceMap a ∨ b = H.edgeMap a) ↔
    (b = H.edgeMap a ∨ b = H.nodeMap a ∨ b = H.faceMap a)
  tauto

theorem shift_path (H : Hypermap α) (p : ℕ → α) : ∀ n, H.shift.isPath p n ↔ H.isPath p n := by
  intro n
  induction n with
  | zero => simp only [Hypermap.isPath]
  | succ n ih => simp only [Hypermap.isPath, ih, shift_step]

theorem shift_comb (H : Hypermap α) (x : α) : H.shift.combComponent x = H.combComponent x := by
  ext y
  show (∃ p n, p 0 = x ∧ p n = y ∧ H.shift.isPath p n) ↔
    (∃ p n, p 0 = x ∧ p n = y ∧ H.isPath p n)
  simp only [shift_path]

theorem shift_comps (H : Hypermap α) : H.shift.numberOfComponents = H.numberOfComponents := by
  show (H.shift.setPartComponents H.dart).ncard = (H.setPartComponents H.dart).ncard
  congr 1
  ext c
  show (∃ x ∈ H.dart, c = H.shift.combComponent x) ↔ (∃ x ∈ H.dart, c = H.combComponent x)
  simp only [shift_comb]

/-- `lemma_planar_invariant_shift`. -/
theorem shift_index (H : Hypermap α) : H.shift.planarIndex = H.planarIndex := by
  have e1 : H.shift.numberOfEdges = H.numberOfNodes := rfl
  have e2 : H.shift.numberOfNodes = H.numberOfFaces := rfl
  have e3 : H.shift.numberOfFaces = H.numberOfEdges := rfl
  have e4 : H.shift.dart = H.dart := rfl
  unfold Hypermap.planarIndex
  rw [shift_comps, e1, e2, e3, e4]
  ring

theorem shift_planar (H : Hypermap α) : H.shift.Planar ↔ H.Planar := by
  rw [Hypermap.planar_iff, Hypermap.planar_iff, shift_index]

/-! ### The edge map of the edge walkup -/

theorem walkup_edge_inv (H : Hypermap α) (x z : α) :
    (H.edgeWalkup x).edgeMap (skipAt H.nodeMap x (skipAt H.faceMap x z)) = z :=
  (H.edgeWalkup x).enf z

theorem walkup_edge_self (H : Hypermap α) (x : α) : (H.edgeWalkup x).edgeMap x = x := by
  have h := walkup_edge_inv H x x
  rw [skipAt_self, skipAt_self] at h
  exact h

theorem walkup_edge_node (H : Hypermap α) {x : α} (he : H.edgeMap x ≠ x)
    (hn : H.nodeMap x ≠ x) : (H.edgeWalkup x).edgeMap (H.nodeMap x) = H.edgeMap x := by
  have hgb : H.nodeMap (H.faceMap (H.edgeMap x)) = x := H.nfe x
  have hfb : H.faceMap (H.edgeMap x) ≠ x := fun e => hn (by
    have h1 := hgb
    rw [e] at h1
    exact h1)
  have h := walkup_edge_inv H x (H.edgeMap x)
  rw [skipAt_of_ne he hfb, skipAt_of_eq hfb hgb] at h
  exact h

theorem walkup_edge_pre (H : Hypermap α) {x y : α} (hy : H.faceMap y = x) (hyx : y ≠ x)
    (hg : H.nodeMap (H.faceMap x) ≠ x) :
    (H.edgeWalkup x).edgeMap (H.nodeMap (H.faceMap x)) = y := by
  have hfx : H.faceMap x ≠ x := fun e => hyx (H.face_permutes.2.1 (hy.trans e.symm))
  have h := walkup_edge_inv H x y
  rw [skipAt_of_eq hyx hy, skipAt_of_ne hfx hg] at h
  exact h

theorem walkup_edge_other (H : Hypermap α) {x y : α} (hy : y ≠ x) (h1 : H.edgeMap y ≠ x)
    (h2 : H.faceMap (H.edgeMap y) ≠ x) : (H.edgeWalkup x).edgeMap y = H.edgeMap y := by
  have h3 : H.nodeMap (H.faceMap (H.edgeMap y)) ≠ x := by
    rw [H.nfe]
    exact hy
  have h := walkup_edge_inv H x (H.edgeMap y)
  rw [skipAt_of_ne h1 h2, skipAt_of_ne h2 h3, H.nfe] at h
  exact h

/-! ### The node walkup -/

/-- `node_walkup`. -/
noncomputable def Hypermap.nodeWalkup (H : Hypermap α) (x : α) : Hypermap α :=
  ((H.shift.edgeWalkup x).shift).shift

/-- The node walkup of a planar hypermap at a dart is planar (`lemmaBISHKQW`). -/
theorem planar_nodeWalkup (H : Hypermap α) {x : α} (hx : x ∈ H.dart) (hp : H.Planar) :
    (H.nodeWalkup x).Planar := by
  unfold Hypermap.nodeWalkup
  rw [shift_planar, shift_planar]
  exact planar_walkup H.shift hx ((shift_planar H).2 hp)

/-- `dart_node_walkup`. -/
theorem nodeWalkup_dart (H : Hypermap α) (x : α) : (H.nodeWalkup x).dart = H.dart \ {x} := rfl

theorem nodeWalkup_edge (H : Hypermap α) (x : α) :
    (H.nodeWalkup x).edgeMap = skipAt H.edgeMap x := rfl

/-- `face_map_node_walkup`. -/
theorem nodeWalkup_face (H : Hypermap α) (x : α) :
    (H.nodeWalkup x).faceMap = skipAt H.faceMap x := rfl

/-- `node_map_node_walkup`, first part. -/
theorem nodeWalkup_node_self (H : Hypermap α) (x : α) : (H.nodeWalkup x).nodeMap x = x :=
  walkup_edge_self H.shift x

/-- `node_map_node_walkup`, second part. -/
theorem nodeWalkup_node_face (H : Hypermap α) {x : α} (hn : H.nodeMap x ≠ x)
    (hf : H.faceMap x ≠ x) : (H.nodeWalkup x).nodeMap (H.faceMap x) = H.nodeMap x :=
  walkup_edge_node H.shift hn hf

/-- `node_map_node_walkup`, third part: `y` is the image of `x` by the inverse of the edge map,
and `f (e x)` is its image by the inverse of the node map. -/
theorem nodeWalkup_node_pre (H : Hypermap α) {x y : α} (hy : H.edgeMap y = x) (hyx : y ≠ x)
    (hg : H.faceMap (H.edgeMap x) ≠ x) :
    (H.nodeWalkup x).nodeMap (H.faceMap (H.edgeMap x)) = y :=
  walkup_edge_pre H.shift hy hyx hg

/-- `node_map_node_walkup`, fourth part. -/
theorem nodeWalkup_node_other (H : Hypermap α) {x y : α} (hy : y ≠ x)
    (h1 : H.nodeMap y ≠ x) (h2 : H.edgeMap (H.nodeMap y) ≠ x) :
    (H.nodeWalkup x).nodeMap y = H.nodeMap y :=
  walkup_edge_other H.shift hy h1 h2

/-! ### The face walkup -/

/-- `face_walkup`. -/
noncomputable def Hypermap.faceWalkup (H : Hypermap α) (x : α) : Hypermap α :=
  (H.shift.shift.edgeWalkup x).shift

/-- The face walkup of a planar hypermap at a dart is planar (`lemmaBISHKQW`). -/
theorem planar_faceWalkup (H : Hypermap α) {x : α} (hx : x ∈ H.dart) (hp : H.Planar) :
    (H.faceWalkup x).Planar := by
  unfold Hypermap.faceWalkup
  rw [shift_planar]
  exact planar_walkup H.shift.shift hx ((shift_planar H.shift).2 ((shift_planar H).2 hp))

/-- `dart_face_walkup`. -/
theorem faceWalkup_dart (H : Hypermap α) (x : α) : (H.faceWalkup x).dart = H.dart \ {x} := rfl

theorem faceWalkup_edge (H : Hypermap α) (x : α) :
    (H.faceWalkup x).edgeMap = skipAt H.edgeMap x := rfl

/-- `node_map_face_walkup`. -/
theorem faceWalkup_node (H : Hypermap α) (x : α) :
    (H.faceWalkup x).nodeMap = skipAt H.nodeMap x := rfl

/-- `face_map_face_walkup`, first part. -/
theorem faceWalkup_face_self (H : Hypermap α) (x : α) : (H.faceWalkup x).faceMap x = x :=
  walkup_edge_self H.shift.shift x

/-- `face_map_face_walkup`, second part. -/
theorem faceWalkup_face_edge (H : Hypermap α) {x : α} (hf : H.faceMap x ≠ x)
    (he : H.edgeMap x ≠ x) : (H.faceWalkup x).faceMap (H.edgeMap x) = H.faceMap x :=
  walkup_edge_node H.shift.shift hf he

/-- `face_map_face_walkup`, third part: `y` is the image of `x` by the inverse of the node map,
and `e (n x)` is its image by the inverse of the face map. -/
theorem faceWalkup_face_pre (H : Hypermap α) {x y : α} (hy : H.nodeMap y = x) (hyx : y ≠ x)
    (hg : H.edgeMap (H.nodeMap x) ≠ x) :
    (H.faceWalkup x).faceMap (H.edgeMap (H.nodeMap x)) = y :=
  walkup_edge_pre H.shift.shift hy hyx hg

/-- `face_map_face_walkup`, fourth part. -/
theorem faceWalkup_face_other (H : Hypermap α) {x y : α} (hy : y ≠ x)
    (h1 : H.faceMap y ≠ x) (h2 : H.nodeMap (H.faceMap y) ≠ x) :
    (H.faceWalkup x).faceMap y = H.faceMap y :=
  walkup_edge_other H.shift.shift hy h1 h2

end Kepler.Sample
