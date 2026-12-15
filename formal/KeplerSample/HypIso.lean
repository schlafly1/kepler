/-
Sample port: isomorphisms of hypermaps (`hypermap/hypermap.hl`, `tame/tame_list.hl`), towards
`JCAJYDU`.

* `Hypermap.Iso`: `iso`; `Hypermap.Iso.trans`: `iso_trans`;
* `orbit_image`, `Hypermap.comp_image`: an isomorphism maps orbits to orbits and combinatorial
  components to combinatorial components;
* `Hypermap.iso_restricted`: `DAKEFCC` (`iso_restricted`), a hypermap that is isomorphic to a
  restricted hypermap is restricted.

Flyspeck's `iso` is symmetric because the types of HOL Light are not empty.  Symmetry is not
used here.
-/
import KeplerSample.Restricted

namespace Kepler.Sample
open Set Function

variable {α : Type*} {β : Type*} {γ : Type*}

theorem Permutes.mem {p : α → α} {D : Set α} (hp : Permutes p D) {x : α} (hx : x ∈ D) :
    p x ∈ D := by
  simpa using iterate_orbit hp 1 hx

/-- A map that commutes with two permutations maps orbits to orbits. -/
theorem orbit_image {p : α → α} {q : β → β} {D : Set α} {f : α → β} (hp : Permutes p D)
    (c : ∀ x ∈ D, q (f x) = f (p x)) {x : α} (hx : x ∈ D) :
    orbitMap q (f x) = f '' orbitMap p x := by
  have it : ∀ n, q^[n] (f x) = f (p^[n] x) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ih, c _ (iterate_orbit hp n hx)]
  ext z
  constructor
  · rintro ⟨n, -, rfl⟩
    exact ⟨_, ⟨n, Nat.zero_le _, rfl⟩, (it n).symm⟩
  · rintro ⟨_, ⟨n, -, rfl⟩, rfl⟩
    exact ⟨n, Nat.zero_le _, (it n).symm⟩

theorem setOfOrbits_image {p : α → α} {q : β → β} {D : Set α} {D' : Set β} {f : α → β}
    (hp : Permutes p D) (c : ∀ x ∈ D, q (f x) = f (p x)) (hf : BijOn f D D') :
    setOfOrbits D' q = (fun s => f '' s) '' setOfOrbits D p := by
  ext o
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hf.surjOn hy
    exact ⟨_, ⟨x, hx, rfl⟩, (orbit_image hp c hx).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨f x, hf.mapsTo hx, (orbit_image hp c hx).symm⟩

theorem ncard_image_sets {f : α → β} {D : Set α} (hf : InjOn f D) {S : Set (Set α)}
    (hS : ∀ s ∈ S, s ⊆ D) : ((fun s => f '' s) '' S).ncard = S.ncard :=
  InjOn.ncard_image fun s hs t ht h => (hf.image_eq_image_iff (hS s hs) (hS t ht)).1 h

namespace Hypermap

/-- `H iso K`. -/
def Iso (H : Hypermap α) (K : Hypermap β) : Prop :=
  ∃ f : α → β, BijOn f H.dart K.dart ∧ ∀ x ∈ H.dart, K.edgeMap (f x) = f (H.edgeMap x) ∧
    K.nodeMap (f x) = f (H.nodeMap x) ∧ K.faceMap (f x) = f (H.faceMap x)

/-- `iso_trans`. -/
theorem Iso.trans {H : Hypermap α} {K : Hypermap β} {M : Hypermap γ} (h1 : H.Iso K)
    (h2 : K.Iso M) : H.Iso M := by
  obtain ⟨f, hf, cf⟩ := h1
  obtain ⟨g, hg, cg⟩ := h2
  refine ⟨g ∘ f, hg.comp hf, fun x hx => ?_⟩
  obtain ⟨a1, a2, a3⟩ := cf x hx
  obtain ⟨b1, b2, b3⟩ := cg (f x) (hf.mapsTo hx)
  simp only [comp_apply]
  exact ⟨by rw [b1, a1], by rw [b2, a2], by rw [b3, a3]⟩

theorem comp_subset {H : Hypermap α} {x : α} (hx : x ∈ H.dart) : H.combComponent x ⊆ H.dart := by
  rintro y ⟨p, n, h0, rfl, hp⟩
  suffices h : ∀ m, H.isPath p m → p m ∈ H.dart from h n hp
  intro m
  induction m with
  | zero => intro _; rw [h0]; exact hx
  | succ m ih =>
    intro hp'
    simp only [isPath] at hp'
    rcases hp'.2 with e | e | e <;> rw [e]
    · exact H.edge_permutes.mem (ih hp'.1)
    · exact H.node_permutes.mem (ih hp'.1)
    · exact H.face_permutes.mem (ih hp'.1)

/-- An isomorphism maps combinatorial components to combinatorial components. -/
theorem comp_image {H : Hypermap α} {K : Hypermap β} {f : α → β}
    (c : ∀ x ∈ H.dart, K.edgeMap (f x) = f (H.edgeMap x) ∧
      K.nodeMap (f x) = f (H.nodeMap x) ∧ K.faceMap (f x) = f (H.faceMap x))
    {x : α} (hx : x ∈ H.dart) : K.combComponent (f x) = f '' H.combComponent x := by
  have fwd : ∀ n (p : ℕ → α), p 0 = x → H.isPath p n →
      p n ∈ H.dart ∧ K.isInComponent (f x) (f (p n)) := by
    intro n p h0
    induction n with
    | zero =>
      intro _
      rw [h0]
      exact ⟨hx, fun _ => f x, 0, rfl, rfl, by simp [isPath]⟩
    | succ n ih =>
      intro hp
      simp only [isPath] at hp
      obtain ⟨hd, hc⟩ := ih hp.1
      rcases hp.2 with e | e | e <;> rw [e]
      · exact ⟨H.edge_permutes.mem hd, K.inComponent_step hc (Or.inl (c _ hd).1.symm)⟩
      · exact ⟨H.node_permutes.mem hd, K.inComponent_step hc (Or.inr (Or.inl (c _ hd).2.1.symm))⟩
      · exact ⟨H.face_permutes.mem hd, K.inComponent_step hc (Or.inr (Or.inr (c _ hd).2.2.symm))⟩
  have bwd : ∀ n (q : ℕ → β), q 0 = f x → K.isPath q n →
      ∃ y, H.isInComponent x y ∧ y ∈ H.dart ∧ q n = f y := by
    intro n q h0
    induction n with
    | zero =>
      intro _
      exact ⟨x, ⟨fun _ => x, 0, rfl, rfl, by simp [isPath]⟩, hx, h0⟩
    | succ n ih =>
      intro hq
      simp only [isPath] at hq
      obtain ⟨y, hc, hd, e0⟩ := ih hq.1
      rcases hq.2 with e | e | e
      · exact ⟨_, H.inComponent_step hc (Or.inl rfl), H.edge_permutes.mem hd, by
          rw [e, e0, (c y hd).1]⟩
      · exact ⟨_, H.inComponent_step hc (Or.inr (Or.inl rfl)), H.node_permutes.mem hd, by
          rw [e, e0, (c y hd).2.1]⟩
      · exact ⟨_, H.inComponent_step hc (Or.inr (Or.inr rfl)), H.face_permutes.mem hd, by
          rw [e, e0, (c y hd).2.2]⟩
  ext z
  constructor
  · rintro ⟨q, n, h0, hn, hq⟩
    obtain ⟨y, hy, -, e⟩ := bwd n q h0 hq
    exact ⟨y, hy, e.symm.trans hn⟩
  · rintro ⟨y, ⟨p, n, h0, hn, hp⟩, rfl⟩
    have := (fwd n p h0 hp).2
    rw [hn] at this
    exact this

/-- `DAKEFCC` (`iso_restricted`). -/
theorem iso_restricted {H : Hypermap α} {K : Hypermap β} (hr : H.IsRestricted) (hi : H.Iso K) :
    K.IsRestricted := by
  obtain ⟨f, hf, c⟩ := hi
  obtain ⟨hne, hplanar, hplain, hconn, hsimple, hdj, hen, hnn, h3⟩ := hr
  have ce : ∀ x ∈ H.dart, K.edgeMap (f x) = f (H.edgeMap x) := fun x hx => (c x hx).1
  have cn : ∀ x ∈ H.dart, K.nodeMap (f x) = f (H.nodeMap x) := fun x hx => (c x hx).2.1
  have cf : ∀ x ∈ H.dart, K.faceMap (f x) = f (H.faceMap x) := fun x hx => (c x hx).2.2
  have hon : ∀ x ∈ H.dart, K.node (f x) = f '' H.node x := fun x hx =>
    orbit_image H.node_permutes cn hx
  have hof : ∀ x ∈ H.dart, K.face (f x) = f '' H.face x := fun x hx =>
    orbit_image H.face_permutes cf hx
  have sub_n : ∀ x ∈ H.dart, H.node x ⊆ H.dart := fun x hx => orbit_subset H.node_permutes hx
  have sub_f : ∀ x ∈ H.dart, H.face x ⊆ H.dart := fun x hx => orbit_subset H.face_permutes hx
  have Ne : K.numberOfEdges = H.numberOfEdges := by
    unfold numberOfEdges edgeSet
    rw [setOfOrbits_image H.edge_permutes ce hf]
    exact ncard_image_sets hf.injOn
      (by rintro s ⟨x, hx, rfl⟩; exact orbit_subset H.edge_permutes hx)
  have Nn : K.numberOfNodes = H.numberOfNodes := by
    unfold numberOfNodes nodeSet
    rw [setOfOrbits_image H.node_permutes cn hf]
    exact ncard_image_sets hf.injOn
      (by rintro s ⟨x, hx, rfl⟩; exact orbit_subset H.node_permutes hx)
  have Nf : K.numberOfFaces = H.numberOfFaces := by
    unfold numberOfFaces faceSet
    rw [setOfOrbits_image H.face_permutes cf hf]
    exact ncard_image_sets hf.injOn
      (by rintro s ⟨x, hx, rfl⟩; exact orbit_subset H.face_permutes hx)
  have Nd : K.dart.ncard = H.dart.ncard := by
    rw [← hf.image_eq]
    exact hf.injOn.ncard_image
  have Nc : K.numberOfComponents = H.numberOfComponents := by
    unfold numberOfComponents setOfComponents setPartComponents
    have : {o | ∃ y ∈ K.dart, o = K.combComponent y} =
        (fun s => f '' s) '' {o | ∃ x ∈ H.dart, o = H.combComponent x} := by
      ext o
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨x, hx, rfl⟩ := hf.surjOn hy
        exact ⟨_, ⟨x, hx, rfl⟩, (comp_image c hx).symm⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨f x, hf.mapsTo hx, (comp_image c hx).symm⟩
    rw [this]
    exact ncard_image_sets hf.injOn (by rintro s ⟨x, hx, rfl⟩; exact comp_subset hx)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hne
    exact nonempty_iff_ne_empty.1 ⟨f x, hf.mapsTo hx⟩
  · unfold Planar
    rw [Nn, Ne, Nf, Nd, Nc]
    exact hplanar
  · funext y
    by_cases hy : y ∈ K.dart
    · obtain ⟨x, hx, rfl⟩ := hf.surjOn hy
      have := congrFun hplain x
      simp only [comp_apply, id] at this ⊢
      rw [ce x hx, ce _ (H.edge_permutes.mem hx), this]
    · simp only [comp_apply, id]
      rw [K.edge_permutes.1 y hy, K.edge_permutes.1 y hy]
  · unfold Connected
    rw [Nc]
    exact hconn
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hf.surjOn hy
    rw [hon x hx, hof x hx, ← hf.injOn.image_inter (sub_n x hx) (sub_f x hx), hsimple x hx,
      image_singleton]
  · rintro y z ⟨hy, hz, hez⟩
    obtain ⟨x, hx, rfl⟩ := hf.surjOn hy
    rw [hon x hx] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    have hwd := sub_n x hx hw
    rw [ce x hx, ce w hwd, hon _ (H.edge_permutes.mem hx)] at hez
    obtain ⟨u, hu, hue⟩ := hez
    have hu' : u = H.edgeMap w :=
      hf.injOn (sub_n _ (H.edge_permutes.mem hx) hu) (H.edge_permutes.mem hwd) hue
    rw [hu'] at hu
    rw [hdj x w ⟨hx, hw, hu⟩]
  · intro y hy h
    obtain ⟨x, hx, rfl⟩ := hf.surjOn hy
    rw [ce x hx] at h
    exact hen x hx (hf.injOn (H.edge_permutes.mem hx) hx h)
  · intro y hy h
    obtain ⟨x, hx, rfl⟩ := hf.surjOn hy
    rw [cn x hx] at h
    exact hnn x hx (hf.injOn (H.node_permutes.mem hx) hx h)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hf.surjOn hy
    rw [hof x hx, (hf.injOn.mono (sub_f x hx)).ncard_image]
    exact h3 x hx

end Hypermap

end Kepler.Sample
