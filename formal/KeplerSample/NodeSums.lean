/-
Sample port: the sums at a node of the start of Flyspeck's `KCBLRQC`
(`tame/ssreflect/KCBLRQC-compiled.hl`), with `NODE_TYPE_lemma` of `tame/tame_general.hl`.

* `Hypermap.nodeDarts`: the darts of a node whose faces have a given number of darts;
* `Hypermap.face_injOn_node`: in a simple hypermap, the darts of a node are in different faces
  (`SIMPLE_HYPERMAP_IMP_FACE_INJ`);
* `Hypermap.meet_eq`, `Hypermap.card_meet`: the faces that meet a node (`NODE_TYPE_lemma`);
* `aAzim`, `aTau`: the averages `a_azim` and `a_tau`;
* `anglesum`: `p a3 + q a4 + r a5 = 2 π` for a node of type `(p, q, r)`;
* `tausum_eq`: `p t3 + q t4 + r t5` is the sum of `tauVEF` over the faces that meet the node.
-/
import KeplerSample.Adm1

namespace Kepler.Sample
open Set Function Real

/-- `a_sum_mul`. -/
theorem ncard_mul_div {α : Type*} {s : Set α} (hs : s.Finite) (g : α → ℝ) :
    (s.ncard : ℝ) * ((∑ᶠ y ∈ s, g y) / s.ncard) = ∑ᶠ y ∈ s, g y := by
  by_cases h0 : s.ncard = 0
  · have : s = ∅ := (ncard_eq_zero hs).1 h0
    subst this
    simp
  · have : (s.ncard : ℝ) ≠ 0 := by exact_mod_cast h0
    field_simp

namespace Hypermap
variable {α : Type*} (H : Hypermap α) {x : α}

/-- The darts of a node whose faces have a number of darts with the property `P`. -/
def nodeDarts (P : ℕ → Prop) (x : α) : Set α := {y | y ∈ H.node x ∧ P (H.face y).ncard}

theorem node_subset (hx : x ∈ H.dart) : H.node x ⊆ H.dart := orbit_subset H.node_permutes hx

theorem node_finite (hx : x ∈ H.dart) : (H.node x).Finite :=
  H.finite_dart.subset (H.node_subset hx)

theorem nodeDarts_finite (hx : x ∈ H.dart) (P : ℕ → Prop) : (H.nodeDarts P x).Finite :=
  (H.node_finite hx).subset fun _ hy => hy.1

/-- `SIMPLE_HYPERMAP_IMP_FACE_INJ`. -/
theorem face_injOn_node (hS : H.Simple) (hx : x ∈ H.dart) : InjOn H.face (H.node x) := by
  intro y hy z hz hyz
  have hyD := H.node_subset hx hy
  have h1 : z ∈ H.node y := by
    unfold node at hy hz ⊢
    rw [orbitMap_eq_of_mem H.finite_dart H.node_permutes hx hy]; exact hz
  have h2 : z ∈ H.face y := by
    have hyz' : H.face y = H.face z := hyz
    rw [hyz']; exact ⟨0, le_rfl, rfl⟩
  have hz' : z ∈ H.node y ∩ H.face y := ⟨h1, h2⟩
  rw [hS y hyD] at hz'
  exact (mem_singleton_iff.1 hz').symm

/-- The faces at a node with the property `P`, as an image (`NODE_TYPE_lemma`). -/
theorem meet_eq (P : ℕ → Prop) (hx : x ∈ H.dart) :
    {f | ∃ y, (y ∈ H.dart ∧ P (H.face y).ncard ∧ y ∈ H.node x) ∧ f = H.face y} =
      H.face '' H.nodeDarts P x := by
  ext f
  constructor
  · rintro ⟨y, ⟨-, hP, hy⟩, rfl⟩; exact ⟨y, ⟨hy, hP⟩, rfl⟩
  · rintro ⟨y, ⟨hy, hP⟩, rfl⟩; exact ⟨y, ⟨H.node_subset hx hy, hP, hy⟩, rfl⟩

theorem faceMeet_eq (hx : x ∈ H.dart) : H.setOfFaceMeetingNode x = H.face '' H.node x := by
  ext f
  constructor
  · rintro ⟨y, ⟨-, hy⟩, rfl⟩; exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨y, ⟨H.node_subset hx hy, hy⟩, rfl⟩

theorem card_meet (hS : H.Simple) (hx : x ∈ H.dart) (P : ℕ → Prop) :
    (H.face '' H.nodeDarts P x).ncard = (H.nodeDarts P x).ncard :=
  ((H.face_injOn_node hS hx).mono (show H.nodeDarts P x ⊆ H.node x from fun _ hy => hy.1)).ncard_image

/-- A sum over the darts of a node, split by the number of darts of the face. -/
theorem sum_split (hx : x ∈ H.dart) (h3 : ∀ y ∈ H.node x, 3 ≤ (H.face y).ncard) (g : α → ℝ) :
    ∑ᶠ y ∈ H.node x, g y = ∑ᶠ y ∈ H.nodeDarts (fun n => n = 3) x, g y +
      ∑ᶠ y ∈ H.nodeDarts (fun n => n = 4) x, g y + ∑ᶠ y ∈ H.nodeDarts (fun n => n ≥ 5) x, g y := by
  have f3 := H.nodeDarts_finite hx (fun n => n = 3)
  have f4 := H.nodeDarts_finite hx (fun n => n = 4)
  have f5 := H.nodeDarts_finite hx (fun n => n ≥ 5)
  have hU : H.node x = (H.nodeDarts (fun n => n = 3) x ∪ H.nodeDarts (fun n => n = 4) x) ∪
      H.nodeDarts (fun n => n ≥ 5) x := by
    ext y
    constructor
    · intro hy
      have := h3 y hy
      by_cases a : (H.face y).ncard = 3
      · exact Or.inl (Or.inl ⟨hy, a⟩)
      by_cases b : (H.face y).ncard = 4
      · exact Or.inl (Or.inr ⟨hy, b⟩)
      exact Or.inr ⟨hy, show (H.face y).ncard ≥ 5 by omega⟩
    · rintro ((hy | hy) | hy) <;> exact hy.1
  have d1 : Disjoint (H.nodeDarts (fun n => n = 3) x ∪ H.nodeDarts (fun n => n = 4) x)
      (H.nodeDarts (fun n => n ≥ 5) x) := by
    rw [Set.disjoint_left]
    rintro y (hy | hy) hz
    · have a : (H.face y).ncard = 3 := hy.2
      have b : (H.face y).ncard ≥ 5 := hz.2
      omega
    · have a : (H.face y).ncard = 4 := hy.2
      have b : (H.face y).ncard ≥ 5 := hz.2
      omega
  have d2 : Disjoint (H.nodeDarts (fun n => n = 3) x) (H.nodeDarts (fun n => n = 4) x) := by
    rw [Set.disjoint_left]
    intro y hy hz
    have a : (H.face y).ncard = 3 := hy.2
    have b : (H.face y).ncard = 4 := hz.2
    omega
  conv_lhs => rw [hU]
  rw [finsum_mem_union d1 (f3.union f4) f5, finsum_mem_union d2 f3 f4]

end Hypermap

/-! ### The averages at a node -/

variable {V : Set Space}

/-- `a_azim f_test V d`. -/
noncomputable def aAzim (P : ℕ → Prop) (V : Set Space) (d : Space × Space) : ℝ :=
  (∑ᶠ y ∈ (hypermapOfFan V (ESTD V)).nodeDarts P d, azimDart V (ESTD V) y) /
    ((hypermapOfFan V (ESTD V)).nodeDarts P d).ncard

/-- `a_tau f_test V d`. -/
noncomputable def aTau (P : ℕ → Prop) (V : Set Space) (d : Space × Space) : ℝ :=
  (∑ᶠ y ∈ (hypermapOfFan V (ESTD V)).nodeDarts P d,
    tauVEF V (ESTD V) ((hypermapOfFan V (ESTD V)).face y)) /
    ((hypermapOfFan V (ESTD V)).nodeDarts P d).ncard

/-- The numbers of the type of a node, as numbers of darts. -/
theorem type_card (h : contravening V) {d : Space × Space}
    (hd : d ∈ (hypermapOfFan V (ESTD V)).dart) :
    ((hypermapOfFan V (ESTD V)).setOfTrianglesMeetingNode d).ncard =
        ((hypermapOfFan V (ESTD V)).nodeDarts (fun n => n = 3) d).ncard ∧
      ((hypermapOfFan V (ESTD V)).setOfQuadrilateralsMeetingNode d).ncard =
        ((hypermapOfFan V (ESTD V)).nodeDarts (fun n => n = 4) d).ncard ∧
      ((hypermapOfFan V (ESTD V)).setOfExceptionalMeetingNode d).ncard =
        ((hypermapOfFan V (ESTD V)).nodeDarts (fun n => n ≥ 5) d).ncard := by
  have hS := JGTDEBU4 h
  refine ⟨?_, ?_, ?_⟩
  · rw [← Hypermap.card_meet _ hS hd, ← Hypermap.meet_eq _ _ hd]; rfl
  · rw [← Hypermap.card_meet _ hS hd, ← Hypermap.meet_eq _ _ hd]; rfl
  · rw [← Hypermap.card_meet _ hS hd, ← Hypermap.meet_eq _ _ hd]; rfl

theorem node_face_ge (h : contravening V) {d : Space × Space}
    (hd : d ∈ (hypermapOfFan V (ESTD V)).dart) :
    ∀ y ∈ (hypermapOfFan V (ESTD V)).node d, 3 ≤ ((hypermapOfFan V (ESTD V)).face y).ncard :=
  fun y hy => (CRTTXAT h y (Hypermap.node_subset _ hd hy)).1

/-- `anglesum`. -/
theorem anglesum (h : contravening V) {d : Space × Space}
    (hd : d ∈ (hypermapOfFan V (ESTD V)).dart) :
    ((hypermapOfFan V (ESTD V)).setOfTrianglesMeetingNode d).ncard * aAzim (fun n => n = 3) V d +
      ((hypermapOfFan V (ESTD V)).setOfQuadrilateralsMeetingNode d).ncard *
        aAzim (fun n => n = 4) V d +
      ((hypermapOfFan V (ESTD V)).setOfExceptionalMeetingNode d).ncard *
        aAzim (fun n => n ≥ 5) V d = 2 * π := by
  obtain ⟨e3, e4, e5⟩ := type_card h hd
  rw [e3, e4, e5]
  unfold aAzim
  rw [ncard_mul_div (Hypermap.nodeDarts_finite _ hd _),
    ncard_mul_div (Hypermap.nodeDarts_finite _ hd _),
    ncard_mul_div (Hypermap.nodeDarts_finite _ hd _),
    ← Hypermap.sum_split _ hd (node_face_ge h hd)]
  exact node_azim_sum (CONTRAVENING_FAN h) (CONTRAVENING_IMP_FULLY_SURROUNDED h) ⟨d, hd, rfl⟩

/-- `tausum_eq`. -/
theorem tausum_eq (h : contravening V) {d : Space × Space}
    (hd : d ∈ (hypermapOfFan V (ESTD V)).dart) :
    ((hypermapOfFan V (ESTD V)).setOfTrianglesMeetingNode d).ncard * aTau (fun n => n = 3) V d +
      ((hypermapOfFan V (ESTD V)).setOfQuadrilateralsMeetingNode d).ncard *
        aTau (fun n => n = 4) V d +
      ((hypermapOfFan V (ESTD V)).setOfExceptionalMeetingNode d).ncard *
        aTau (fun n => n ≥ 5) V d =
      ∑ᶠ f ∈ (hypermapOfFan V (ESTD V)).setOfFaceMeetingNode d, tauVEF V (ESTD V) f := by
  obtain ⟨e3, e4, e5⟩ := type_card h hd
  rw [e3, e4, e5]
  unfold aTau
  rw [ncard_mul_div (Hypermap.nodeDarts_finite _ hd _),
    ncard_mul_div (Hypermap.nodeDarts_finite _ hd _),
    ncard_mul_div (Hypermap.nodeDarts_finite _ hd _),
    ← Hypermap.sum_split _ hd (node_face_ge h hd), Hypermap.faceMeet_eq _ hd,
    finsum_mem_image (Hypermap.face_injOn_node _ (JGTDEBU4 h) hd)]

end Kepler.Sample
