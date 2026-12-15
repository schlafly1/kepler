/-
Sample port: `OXAXUCS` (`tame/OXAXUCS.hl`): the six conditions of tameness that the
classification uses pass to an isomorphic hypermap.

* `tame9a_iso`, `tame10_iso`, `tame11a_iso`, `tame11b_iso`, `tame12o_iso`, `tame13a_iso`.

`Hypermap.meet c x` is the set of the faces that meet the node of `x` and whose number of darts
satisfies `c`; the sets of triangles, quadrilaterals, exceptional faces and faces at a node are
of this form.  `meet_iso` is `BIJ_face_iso`.  The weight on the faces of the second hypermap is
the weight of the preimage (`pullW`), where Flyspeck composes with the image under an inverse.
-/
import KeplerSample.HypIso

namespace Kepler.Sample
open Set Function

variable {α : Type*} {β : Type*}

theorem orbitMap_fixed {q : α → α} {y : α} (h : q y = y) : orbitMap q y = {y} := by
  ext z
  constructor
  · rintro ⟨n, -, rfl⟩
    exact iterate_fixed h n
  · intro hz
    rw [mem_singleton_iff.1 hz]
    exact ⟨0, le_rfl, rfl⟩

namespace Hypermap

/-- `hyp_iso f (H,K)`. -/
def IsoMap (H : Hypermap α) (K : Hypermap β) (f : α → β) : Prop :=
  BijOn f H.dart K.dart ∧ ∀ x ∈ H.dart, K.edgeMap (f x) = f (H.edgeMap x) ∧
    K.nodeMap (f x) = f (H.nodeMap x) ∧ K.faceMap (f x) = f (H.faceMap x)

/-- The faces that meet the node of `x` and whose number of darts satisfies `c`. -/
def meet (H : Hypermap α) (c : ℕ → Prop) (x : α) : Set (Set α) :=
  {F | ∃ y, (y ∈ H.dart ∧ c (H.face y).ncard ∧ y ∈ H.node x) ∧ F = H.face y}

theorem tri_eq_meet (H : Hypermap α) (x : α) :
    H.setOfTrianglesMeetingNode x = H.meet (fun n => n = 3) x := rfl

theorem quad_eq_meet (H : Hypermap α) (x : α) :
    H.setOfQuadrilateralsMeetingNode x = H.meet (fun n => n = 4) x := rfl

theorem exc_eq_meet (H : Hypermap α) (x : α) :
    H.setOfExceptionalMeetingNode x = H.meet (fun n => n ≥ 5) x := rfl

theorem face_eq_meet (H : Hypermap α) (x : α) :
    H.setOfFaceMeetingNode x = H.meet (fun _ => True) x := by
  ext F
  simp [meet, setOfFaceMeetingNode]

section iso
variable {H : Hypermap α} {K : Hypermap β} {f : α → β}

theorem face_sub (H : Hypermap α) {x : α} (hx : x ∈ H.dart) : H.face x ⊆ H.dart :=
  orbit_subset H.face_permutes hx

theorem node_sub (H : Hypermap α) {x : α} (hx : x ∈ H.dart) : H.node x ⊆ H.dart :=
  orbit_subset H.node_permutes hx

theorem face_iso (h : H.IsoMap K f) {x : α} (hx : x ∈ H.dart) : K.face (f x) = f '' H.face x :=
  orbit_image H.face_permutes (fun x hx => (h.2 x hx).2.2) hx

theorem node_iso (h : H.IsoMap K f) {x : α} (hx : x ∈ H.dart) : K.node (f x) = f '' H.node x :=
  orbit_image H.node_permutes (fun x hx => (h.2 x hx).2.1) hx

theorem face_card (h : H.IsoMap K f) {x : α} (hx : x ∈ H.dart) :
    (K.face (f x)).ncard = (H.face x).ncard := by
  rw [face_iso h hx]
  exact (h.1.injOn.mono (H.face_sub hx)).ncard_image

theorem node_card (h : H.IsoMap K f) {x : α} (hx : x ∈ H.dart) :
    (K.node (f x)).ncard = (H.node x).ncard := by
  rw [node_iso h hx]
  exact (h.1.injOn.mono (H.node_sub hx)).ncard_image

theorem mem_node_iso (h : H.IsoMap K f) {x y : α} (hx : x ∈ H.dart) (hy : y ∈ H.dart) :
    f y ∈ K.node (f x) ↔ y ∈ H.node x := by
  rw [node_iso h hx]
  constructor
  · rintro ⟨z, hz, e⟩
    rwa [← h.1.injOn (H.node_sub hx hz) hy e]
  · intro hy'
    exact mem_image_of_mem f hy'

theorem meet_sub (H : Hypermap α) (c : ℕ → Prop) (x : α) : ∀ s ∈ H.meet c x, s ⊆ H.dart := by
  rintro s ⟨y, ⟨hy, -, -⟩, rfl⟩
  exact H.face_sub hy

/-- `BIJ_face_iso`. -/
theorem meet_iso (h : H.IsoMap K f) (c : ℕ → Prop) {x : α} (hx : x ∈ H.dart) :
    K.meet c (f x) = (fun s => f '' s) '' H.meet c x := by
  ext F
  constructor
  · rintro ⟨y', ⟨hy', hc, hn⟩, rfl⟩
    obtain ⟨y, hy, rfl⟩ := h.1.surjOn hy'
    rw [face_card h hy] at hc
    exact ⟨H.face y, ⟨y, ⟨hy, hc, (mem_node_iso h hx hy).1 hn⟩, rfl⟩, (face_iso h hy).symm⟩
  · rintro ⟨_, ⟨y, ⟨hy, hc, hn⟩, rfl⟩, rfl⟩
    exact ⟨f y, ⟨h.1.mapsTo hy, by rwa [face_card h hy], (mem_node_iso h hx hy).2 hn⟩,
      (face_iso h hy).symm⟩

/-- `CARD_face_iso`. -/
theorem meet_card (h : H.IsoMap K f) (c : ℕ → Prop) {x : α} (hx : x ∈ H.dart) :
    (K.meet c (f x)).ncard = (H.meet c x).ncard := by
  rw [meet_iso h c hx]
  exact ncard_image_sets h.1.injOn (H.meet_sub c x)

/-- `type_of_node_iso`. -/
theorem type_iso (h : H.IsoMap K f) {x : α} (hx : x ∈ H.dart) :
    K.typeOfNode (f x) = H.typeOfNode x := by
  unfold typeOfNode
  rw [tri_eq_meet, quad_eq_meet, exc_eq_meet, tri_eq_meet, quad_eq_meet, exc_eq_meet,
    meet_card h _ hx, meet_card h _ hx, meet_card h _ hx]

/-- The weight of the preimage. -/
def pullW (H : Hypermap α) (f : α → β) (w : Set α → ℝ) (F : Set β) : ℝ :=
  w (f ⁻¹' F ∩ H.dart)

theorem pullW_image (h : H.IsoMap K f) (w : Set α → ℝ) {s : Set α} (hs : s ⊆ H.dart) :
    H.pullW f w (f '' s) = w s := by
  unfold pullW
  congr 1
  ext z
  constructor
  · rintro ⟨⟨y, hy, e⟩, hz⟩
    rwa [← h.1.injOn (hs hy) hz e]
  · intro hz
    exact ⟨mem_image_of_mem f hz, hs hz⟩

theorem sum_image_sets (h : H.IsoMap K f) (w : Set α → ℝ) {S : Set (Set α)}
    (hS : ∀ s ∈ S, s ⊆ H.dart) :
    ∑ᶠ F ∈ (fun s => f '' s) '' S, H.pullW f w F = ∑ᶠ s ∈ S, w s := by
  rw [finsum_mem_image fun s hs t ht e => (h.1.injOn.image_eq_image_iff (hS s hs) (hS t ht)).1 e]
  exact finsum_mem_congr rfl fun s hs => pullW_image h w (hS s hs)

/-! ### The six conditions -/

/-- `tame9a_iso`. -/
theorem tame9a_iso (ht : H.Tame9a) (hi : H.Iso K) : K.Tame9a := by
  obtain ⟨f, h⟩ := hi
  intro y hy
  obtain ⟨x, hx, rfl⟩ := h.1.surjOn hy
  rw [face_card h hx]
  exact ht x hx

/-- `tame10_iso`. -/
theorem tame10_iso (ht : H.Tame10) (hi : H.Iso K) : K.Tame10 := by
  obtain ⟨f, h⟩ := hi
  have : K.numberOfNodes = H.numberOfNodes := by
    unfold numberOfNodes nodeSet
    rw [setOfOrbits_image H.node_permutes (fun x hx => (h.2 x hx).2.1) h.1]
    exact ncard_image_sets h.1.injOn (by rintro s ⟨x, hx, rfl⟩; exact H.node_sub hx)
  unfold Tame10
  rw [this]
  exact ht

/-- `tame11a_iso`. -/
theorem tame11a_iso (ht : H.Tame11a) (hi : H.Iso K) : K.Tame11a := by
  obtain ⟨f, h⟩ := hi
  intro y hy
  obtain ⟨x, hx, rfl⟩ := h.1.surjOn hy
  rw [node_card h hx]
  exact ht x hx

/-- `tame11b_iso`. -/
theorem tame11b_iso (ht : H.Tame11b) (hi : H.Iso K) : K.Tame11b := by
  obtain ⟨f, h⟩ := hi
  intro y hy
  obtain ⟨x, hx, rfl⟩ := h.1.surjOn hy
  rw [node_card h hx]
  exact ht x hx

/-- `tame12o_iso`. -/
theorem tame12o_iso (ht : H.Tame12o) (hi : H.Iso K) : K.Tame12o := by
  obtain ⟨f, h⟩ := hi
  intro y
  by_cases hy : y ∈ K.dart
  · obtain ⟨x, hx, rfl⟩ := h.1.surjOn hy
    obtain ⟨t1, t2⟩ := ht x
    simp only [nodeTypeExceptionalFace, nodeExceptionalFace, exceptionalFace] at t1 t2 ⊢
    rw [face_card h hx, node_card h hx, type_iso h hx]
    exact ⟨t1, t2⟩
  · have e : K.face y = {y} := orbitMap_fixed (K.face_permutes.1 y hy)
    have ne : ¬ K.exceptionalFace y := by
      unfold exceptionalFace
      rw [e, ncard_singleton]
      norm_num
    exact ⟨fun h' => absurd h'.1 ne, fun h' => absurd h' ne⟩

/-- `tame13a_iso`. -/
theorem tame13a_iso (ht : H.Tame13a) (hi : H.Iso K) : K.Tame13a := by
  obtain ⟨f, h⟩ := hi
  obtain ⟨w, ⟨a1, a2, a3⟩, htot⟩ := ht
  refine ⟨H.pullW f w, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := h.1.surjOn hy
    rw [face_card h hx, face_iso h hx, pullW_image h w (H.face_sub hx)]
    exact a1 x hx
  · rintro y ⟨hy, h0⟩
    obtain ⟨x, hx, rfl⟩ := h.1.surjOn hy
    have := a2 x ⟨hx, by
      rw [exc_eq_meet] at h0 ⊢
      rwa [meet_card h _ hx] at h0⟩
    rw [face_eq_meet, tri_eq_meet, quad_eq_meet] at this ⊢
    rw [meet_card h _ hx, meet_card h _ hx, meet_iso h _ hx,
      sum_image_sets h w (H.meet_sub _ x)]
    exact this
  · rintro y ⟨hy, h0⟩
    obtain ⟨x, hx, rfl⟩ := h.1.surjOn hy
    have := a3 x ⟨hx, by rwa [type_iso h hx] at h0⟩
    rw [tri_eq_meet] at this ⊢
    rw [meet_iso h _ hx, sum_image_sets h w (H.meet_sub _ x)]
    exact this
  · unfold totalWeight faceSet at htot ⊢
    rw [setOfOrbits_image H.face_permutes (fun x hx => (h.2 x hx).2.2) h.1,
      sum_image_sets h w (by rintro s ⟨x, hx, rfl⟩; exact H.face_sub hx)]
    exact htot

end iso

end Hypermap

end Kepler.Sample
