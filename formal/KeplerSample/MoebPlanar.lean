/-
Sample port, stage 47 of `restricted_hypermaps_are_planegraphs_v4`: a planar hypermap has no
Moebius contour (`hypermap/hypermap.hl`, `lemma_minimum_Moebius_hypermap`, `lemmaLIPYTUI`).

By induction on the number of darts.  A dart is removed by a walkup (`MoebElim.lean`), and the
walkup is planar, until the contour is `p0, q, pk` with `n p0 = q` and `n q = pk` and there is
no other dart.  Then the node map and the face map are the cycle `p0, q, pk`, the composition
`n ∘ f` has one orbit, and there is one component: the hypermap is not planar.

* `adjL_closed`, `moeb_darts`: the darts of a Moebius contour are darts of the hypermap;
* `one_orbit`;
* `moeb_min`: `lemma_minimum_Moebius_hypermap`;
* `planar_no_moeb_aux`, `planar_no_moeb`: `lemmaLIPYTUI`.
-/
import KeplerSample.MoebElim

namespace Kepler.Sample
open Function Set

theorem adjL_closed {γ : Type} {R : γ → γ → Prop} {S : Set γ}
    (hR : ∀ a b, R a b → a ∈ S → b ∈ S) : ∀ l : List γ, AdjL R l →
    (∀ a, l.head? = some a → a ∈ S) → ∀ v ∈ l, v ∈ S := by
  intro l
  induction l with
  | nil =>
    intro _ _ v hv
    cases hv
  | cons a t ih =>
    intro hs hh v hv
    have ha : a ∈ S := hh a rfl
    rcases List.mem_cons.1 hv with h | h
    · rw [h]
      exact ha
    · refine ih (adjL_right (Y := [a]) hs) (fun b hb => ?_) v h
      cases t with
      | nil => cases hb
      | cons b' t' =>
        have e : b' = b := Option.some.inj hb
        rw [← e]
        exact hR a b' (hs 0 a b' rfl rfl) ha

variable {α : Type}

/-- The darts of a Moebius contour are darts of the hypermap. -/
theorem moeb_darts (H : Hypermap α) {p0 q pk : α} {A B : List α} (h : H.Moeb p0 A q B pk) :
    ∀ v ∈ p0 :: (A ++ q :: (B ++ [pk])), v ∈ H.dart := by
  obtain ⟨hnd, hadj, hmem, -⟩ := h
  refine adjL_closed (S := H.dart) ?_ _ hadj ?_
  · rintro a b (hab | hab) ha
    · rw [hab]
      exact iterate_orbit H.face_permutes 1 ha
    · by_contra hb
      have e := H.node_permutes.1 b hb
      rw [e] at hab
      exact hb (by rw [← hab]; exact ha)
  · intro a ha
    have e0 : p0 = a := Option.some.inj ha
    rw [← e0]
    by_contra h0
    have e := H.node_permutes.1 p0 h0
    rw [e] at hmem
    exact (List.nodup_cons.1 hnd).1 (mem_tail_big hmem)

theorem one_orbit {p : α → α} {D : Set α} (hD : D.Finite) (hp : Permutes p D) {x0 : α}
    (hx0 : x0 ∈ D) (h : ∀ y ∈ D, y ∈ orbitMap p x0) : numberOfOrbits D p = 1 := by
  have hpp := perm_perPerm hD hp
  have e : setOfOrbits D p = {orbitMap p x0} := by
    ext o
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact orbitMap_eq hpp (h y hy)
    · intro ho
      exact ⟨x0, hx0, ho⟩
  unfold numberOfOrbits
  rw [e, Set.ncard_singleton]

/-- `lemma_minimum_Moebius_hypermap`: a hypermap with a Moebius contour `p0, q, pk` such that
`n p0 = q` and `n q = pk`, and without other darts, is not planar. -/
theorem moeb_min (H : Hypermap α) {p0 q pk : α} (h : H.Moeb p0 [] q [] pk)
    (hD : ∀ y ∈ H.dart, y ∈ [p0, q, pk]) : ¬ H.Planar := by
  have hdarts := moeb_darts H h
  obtain ⟨hnd, hadj, hmem, hq⟩ := h
  have hnd' : [p0, q, pk].Nodup := hnd
  have hadj' : AdjL H.cStep [p0, q, pk] := hadj
  have h0q : p0 ≠ q := fun e => (List.nodup_cons.1 hnd').1 (by rw [e]; simp)
  have h0k : p0 ≠ pk := fun e => (List.nodup_cons.1 hnd').1 (by rw [e]; simp)
  have hqk : q ≠ pk := fun e => (List.nodup_cons.1 (List.nodup_cons.1 hnd').2).1 (by
    rw [e]
    simp)
  have hp0 : p0 ∈ H.dart := hdarts p0 (by simp)
  have hqD : q ∈ H.dart := hdarts q (by simp)
  have hkD : pk ∈ H.dart := hdarts pk (by simp)
  have heq : H.nodeMap p0 = q := by simpa using hmem
  have hni := H.node_permutes.2.1
  have hfi := H.face_permutes.2.1
  have cases3 : ∀ y ∈ H.dart, y = p0 ∨ y = q ∨ y = pk := fun y hy => by simpa using hD y hy
  have hnkD : H.nodeMap pk ∈ H.dart := iterate_orbit H.node_permutes 1 hkD
  have hfkD : H.faceMap pk ∈ H.dart := iterate_orbit H.face_permutes 1 hkD
  have hnk : H.nodeMap pk = p0 := by
    rcases cases3 _ hnkD with h | h | h
    · exact h
    · exact absurd (hni (h.trans heq.symm)) (Ne.symm h0k)
    · exact absurd (hni (h.trans hq.symm)) (Ne.symm hqk)
  have hf0 : H.faceMap p0 = q := by
    rcases hadj' 0 p0 q rfl rfl with h | h
    · exact h.symm
    · exact absurd (h.trans hq) h0k
  have hf1 : H.faceMap q = pk := by
    rcases hadj' 1 q pk rfl rfl with h | h
    · exact h.symm
    · exact absurd (h.trans hnk) (Ne.symm h0q)
  have hfk : H.faceMap pk = p0 := by
    rcases cases3 _ hfkD with h | h | h
    · exact h
    · exact absurd (hfi (h.trans hf0.symm)) (Ne.symm h0k)
    · exact absurd (hfi (h.trans hf1.symm)) (Ne.symm hqk)
  have horb : ∀ y ∈ H.dart, y ∈ orbitMap H.nodeMap p0 := by
    intro y hy
    rcases cases3 y hy with h | h | h
    · rw [h]
      exact orbitMap_self _ _
    · rw [h]
      exact mem_orbitMap.2 ⟨1, heq⟩
    · rw [h]
      exact mem_orbitMap.2 ⟨2, by
        show H.nodeMap (H.nodeMap p0) = pk
        rw [heq, hq]⟩
  have hn1 : H.numberOfNodes = 1 := one_orbit H.finite_dart H.node_permutes hp0 horb
  have hf1' : H.numberOfFaces = 1 := one_orbit H.finite_dart H.face_permutes hp0 (by
    intro y hy
    rcases cases3 y hy with h | h | h
    · rw [h]
      exact orbitMap_self _ _
    · rw [h]
      exact mem_orbitMap.2 ⟨1, hf0⟩
    · rw [h]
      exact mem_orbitMap.2 ⟨2, by
        show H.faceMap (H.faceMap p0) = pk
        rw [hf0, hf1]⟩)
  have he1 : H.numberOfEdges = 1 := by
    rw [H.edges_eq]
    refine one_orbit H.finite_dart (perm_comp H.node_permutes H.face_permutes) hp0 ?_
    intro y hy
    rcases cases3 y hy with h | h | h
    · rw [h]
      exact orbitMap_self _ _
    · rw [h]
      exact mem_orbitMap.2 ⟨2, by
        show H.nodeMap (H.faceMap (H.nodeMap (H.faceMap p0))) = q
        rw [hf0, hq, hfk, heq]⟩
    · rw [h]
      exact mem_orbitMap.2 ⟨1, by
        show H.nodeMap (H.faceMap p0) = pk
        rw [hf0, hq]⟩
  have hc1 : H.numberOfComponents = 1 := by
    have e : H.setOfComponents = {H.combComponent p0} := by
      ext c
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact H.comb_eq_of (orbit_eqv (S := H.nfStep) (q := H.nodeMap)
          (fun z => Relation.EqvGen.rel _ _ (Or.inl rfl)) (horb y hy))
      · intro hc
        exact ⟨p0, hp0, hc⟩
    show H.setOfComponents.ncard = 1
    rw [e, Set.ncard_singleton]
  have hd : 1 < H.dart.ncard := (Set.one_lt_ncard_iff H.finite_dart).2 ⟨p0, q, hp0, hqD, h0q⟩
  intro hpl
  unfold Hypermap.Planar at hpl
  omega

theorem planar_no_moeb_aux : ∀ (n : ℕ) (H : Hypermap α), H.dart.ncard = n → H.Planar →
    ∀ (p0 : α) (A : List α) (q : α) (B : List α) (pk : α), ¬ H.Moeb p0 A q B pk := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro H hn hp p0 A q B pk h
    have hdarts := moeb_darts H h
    have step : ∀ (W : Hypermap α) (x : α), x ∈ H.dart → W.dart = H.dart \ {x} → W.Planar →
        ∀ (p0' : α) (A' : List α) (q' : α) (B' : List α) (pk' : α),
          ¬ W.Moeb p0' A' q' B' pk' := by
      intro W x hx hW hWp
      have hc := Set.ncard_sdiff_singleton_add_one hx H.finite_dart
      exact ih W.dart.ncard (by rw [hW]; omega) W rfl hWp
    by_cases hall : ∀ y ∈ H.dart, y ∈ p0 :: (A ++ q :: (B ++ [pk]))
    swap
    · obtain ⟨x, hx, hxl⟩ : ∃ x, x ∈ H.dart ∧ x ∉ p0 :: (A ++ q :: (B ++ [pk])) := by
        by_contra hc
        exact hall fun y hy => by
          by_contra hy'
          exact hc ⟨y, hy, hy'⟩
      exact step _ x hx rfl (planar_walkup H hx hp) _ _ _ _ _ (moeb_off H h hxl)
    cases A with
    | cons a1 A' =>
      have ha1 : a1 ∈ H.dart := hdarts a1 (by simp)
      have hp0 : p0 ∈ H.dart := hdarts p0 (by simp)
      have hadj : AdjL H.cStep (p0 :: a1 :: (A' ++ q :: (B ++ [pk]))) := h.2.1
      rcases hadj 0 p0 a1 rfl rfl with hF | hN
      · rcases moeb_drop_second H h hF with h' | h'
        · exact step _ a1 ha1 rfl (planar_walkup H ha1 hp) _ _ _ _ _ h'
        · exact step _ a1 ha1 rfl (planar_faceWalkup H ha1 hp) _ _ _ _ _ h'
      · exact step _ p0 hp0 rfl (planar_walkup H hp0 hp) _ _ _ _ _ (moeb_drop_head H h hN)
    | nil =>
      by_cases heq : H.nodeMap p0 = q
      · cases B with
        | nil => exact moeb_min H h hall hp
        | cons b1 B' =>
          have hb : b1 ∈ H.dart := hdarts b1 (by simp)
          rcases moeb_drop_b H h heq with h' | h'
          · exact step _ b1 hb rfl (planar_nodeWalkup H hb hp) _ _ _ _ _ h'
          · exact step _ b1 hb rfl (planar_faceWalkup H hb hp) _ _ _ _ _ h'
      · cases B with
        | nil => exact heq (by simpa using h.2.2.1)
        | cons b1 B' =>
          have hqD : q ∈ H.dart := hdarts q (by simp)
          rcases moeb_drop_q H h heq with h' | h'
          · exact step _ q hqD rfl (planar_nodeWalkup H hqD hp) _ _ _ _ _ h'
          · exact step _ q hqD rfl (planar_faceWalkup H hqD hp) _ _ _ _ _ h'

/-- `lemmaLIPYTUI`: a planar hypermap has no Moebius contour. -/
theorem planar_no_moeb (H : Hypermap α) (hp : H.Planar) (p0 : α) (A : List α) (q : α)
    (B : List α) (pk : α) : ¬ H.Moeb p0 A q B pk :=
  planar_no_moeb_aux _ H rfl hp p0 A q B pk

end Kepler.Sample
