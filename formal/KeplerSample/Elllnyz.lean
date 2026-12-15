/-
Sample port: `ELLLNYZ` (`tame/ELLLNYZ.hl`).

If two good lists of faces are isomorphic (`iso_fgraph`, which is `Tame.Iso` of
`KeplerTame/Iso.lean` by `Tame.isoFgraph_iff` of `TameProofs/IsoEquiv.lean`), then the hypermap of
the first list, or its opposite, is isomorphic to the hypermap of the second list.

* `cyc_rotate`, `cyc_map`, `cyc_reverse`: the entries of a rotated list, of the image of a list,
  and of the reversed list;
* `iso_proper`: a proper isomorphism of the lists gives an isomorphism of the hypermaps; the dart
  `(a, b)` goes to `(φ a, φ b)`;
* `iso_improper`: a proper isomorphism to the list of the reversed faces gives an isomorphism of
  the opposite hypermap; the dart `d` goes to the image of `node_map d`;
* `ELLLNYZ`.

Not Flyspeck's proof.  Flyspeck's statement has lists of any two types; here the lists are lists
of natural numbers, as in the classification of tame graphs.
-/
import KeplerSample.ListGood
import KeplerTame.Iso

namespace Kepler.Sample
open Set Function

section cyc
variable {β : Type*} {γ : Type*} [Inhabited β] [Inhabited γ]

theorem rotateLeft_eq_rotate (l : List β) (m : ℕ) : l.rotateLeft m = l.rotate m := by
  by_cases h : l.length ≤ 1
  · rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
    · simp
    · simp [List.rotateLeft]
    · simp at h
  · simp [List.rotateLeft, h, List.rotate_eq_drop_append_take_mod]

theorem cyc_rotate {l : List β} (hl : l ≠ []) (m : ℕ) (j : ℤ) :
    cyc (l.rotate m) j = cyc l (j + m) := by
  have hpos := List.length_pos_iff.2 hl
  obtain ⟨k, q, hk, hj⟩ := idx_exists hpos j
  have hmod : (((k + m) % l.length : ℕ) : ℤ) + l.length * (((k + m) / l.length : ℕ) : ℤ) =
      k + m := by exact_mod_cast Nat.mod_add_div (k + m) l.length
  rw [cyc_idx (l := l.rotate m) (k := k) (q := q) (by rw [List.length_rotate]; exact hk)
      (by rw [List.length_rotate]; exact hj),
    cyc_idx (l := l) (j := j + m) (k := (k + m) % l.length)
      (q := q + ((k + m) / l.length : ℕ)) (Nat.mod_lt _ hpos)
      (by rw [hj]; linear_combination (-1 : ℤ) * hmod),
    List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_rotate hk]

theorem cyc_map (φ : β → γ) {l : List β} (hl : l ≠ []) (j : ℤ) :
    cyc (l.map φ) j = φ (cyc l j) := by
  obtain ⟨k, q, hk, hj⟩ := idx_exists (List.length_pos_iff.2 hl) j
  rw [cyc_idx (l := l.map φ) (k := k) (q := q) (by rw [List.length_map]; exact hk)
      (by rw [List.length_map]; exact hj), cyc_idx hk hj]
  simp [List.getD_eq_getElem?_getD, hk]

theorem cyc_reverse {l : List β} (hl : l ≠ []) (j : ℤ) :
    cyc l.reverse j = cyc l (-1 - j) := by
  obtain ⟨k, q, hk, hj⟩ := idx_exists (List.length_pos_iff.2 hl) j
  have h3 : ((l.length - 1 - k : ℕ) : ℤ) = l.length - 1 - k := by omega
  rw [cyc_idx (l := l.reverse) (k := k) (q := q) (by rw [List.length_reverse]; exact hk)
      (by rw [List.length_reverse]; exact hj),
    cyc_idx (l := l) (j := -1 - j) (k := l.length - 1 - k) (q := -q - 1) (by omega)
      (by rw [hj, h3]; ring),
    List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse hk]

end cyc

/-! ### Rotations of faces -/

theorem cong_pr (φ : ℕ → ℕ) {F F' : List ℕ} (hF : F ≠ []) (h : Tame.Cong (F.map φ) F') :
    ∃ m : ℤ, ∀ j, pr F' j = Prod.map φ φ (pr F (j + m)) := by
  obtain ⟨m, -, rfl⟩ := h
  have hm : F.map φ ≠ [] := by simpa using hF
  refine ⟨m, fun j => ?_⟩
  unfold pr
  rw [rotateLeft_eq_rotate, cyc_rotate hm, cyc_rotate hm, cyc_map φ hF, cyc_map φ hF,
    show j + 1 + (m : ℤ) = j + m + 1 by ring]
  rfl

theorem cong_rev_pr (φ : ℕ → ℕ) {F F' : List ℕ} (hF : F ≠ [])
    (h : Tame.Cong (F.map φ) F'.reverse) :
    ∃ m : ℤ, ∀ k, pr F' k = Prod.map φ φ (eList (pr F (m - k))) := by
  obtain ⟨m0, -, e⟩ := h
  rw [rotateLeft_eq_rotate] at e
  have hm : F.map φ ≠ [] := by simpa using hF
  have hF' : F'.reverse ≠ [] := by
    rw [e]
    intro h0
    exact hm (List.rotate_eq_nil_iff.1 h0)
  have key : ∀ k, cyc F' k = φ (cyc F (-1 - k + m0)) := by
    intro k
    have := cyc_reverse hF' k
    rw [List.reverse_reverse] at this
    rw [this, e, cyc_rotate hm, cyc_map φ hF]
  refine ⟨m0 - 2, fun k => ?_⟩
  unfold pr eList
  rw [key, key, show -1 - k + (m0 : ℤ) = m0 - 2 - k + 1 by ring,
    show -1 - (k + 1) + (m0 : ℤ) = m0 - 2 - k by ring]
  rfl

theorem phi_injOn {φ : ℕ → ℕ} {x : List (List ℕ)} (hx : GoodList x)
    (hinj : Tame.InjOnList φ x.flatten) : InjOn (Prod.map φ φ) (dartsOfList x) := by
  have m1 : ∀ F ∈ x, ∀ j, cyc F j ∈ x.flatten := fun F hF j =>
    List.mem_flatten.2 ⟨F, hF, cyc_mem (hx.2.1 F hF) j⟩
  intro d hd d' hd' h
  obtain ⟨F, hF, j, rfl⟩ := (mem_darts hx).1 hd
  obtain ⟨G, hG, i, rfl⟩ := (mem_darts hx).1 hd'
  exact Prod.ext (hinj _ (m1 F hF _) _ (m1 G hG _) (congrArg Prod.fst h))
    (hinj _ (m1 F hF _) _ (m1 G hG _) (congrArg Prod.snd h))

/-! ### The two cases -/

theorem iso_proper {φ : ℕ → ℕ} {x y : List (List ℕ)} (hx : GoodList x) (hy : GoodList y)
    (h : Tame.PrIso φ x y) : (hypermapOfList x).Iso (hypermapOfList y) := by
  obtain ⟨⟨a1, a2⟩, hinj⟩ := h
  obtain ⟨dx, -, -, -⟩ := good_elms hx
  obtain ⟨dy, -, -, -⟩ := good_elms hy
  have k1 : ∀ F ∈ x, ∃ F' ∈ y, ∃ m : ℤ, ∀ j, pr F' j = Prod.map φ φ (pr F (j + m)) := by
    intro F hF
    obtain ⟨F', hF', hc⟩ := a1 F hF
    exact ⟨F', hF', cong_pr φ (hx.2.1 F hF) hc⟩
  have k2 : ∀ F' ∈ y, ∃ F ∈ x, ∃ m : ℤ, ∀ j, pr F' j = Prod.map φ φ (pr F (j + m)) := by
    intro F' hF'
    obtain ⟨F, hF, hc⟩ := a2 F' hF'
    exact ⟨F, hF, cong_pr φ (hx.2.1 F hF) hc⟩
  have hmaps : ∀ d ∈ dartsOfList x, Prod.map φ φ d ∈ dartsOfList y := by
    intro d hd
    obtain ⟨F, hF, i, rfl⟩ := (mem_darts hx).1 hd
    obtain ⟨F', hF', m, hm⟩ := k1 F hF
    refine (mem_darts hy).2 ⟨F', hF', i - m, ?_⟩
    rw [hm, sub_add_cancel]
  have hb : BijOn (Prod.map φ φ) (hypermapOfList x).dart (hypermapOfList y).dart := by
    rw [dx, dy]
    refine ⟨hmaps, phi_injOn hx hinj, ?_⟩
    intro d hd
    obtain ⟨F', hF', j, rfl⟩ := (mem_darts hy).1 hd
    obtain ⟨F, hF, m, hm⟩ := k2 F' hF'
    exact ⟨pr F (j + m), pr_mem hx hF _, (hm j).symm⟩
  refine Hypermap.Iso.of_edge_face hb ?_ ?_
  · intro d hd
    rw [dx] at hd
    rw [edge_dart hx hd, edge_dart hy (hmaps d hd)]
    rfl
  · intro d hd
    rw [dx] at hd
    obtain ⟨F, hF, i, rfl⟩ := (mem_darts hx).1 hd
    obtain ⟨F', hF', m, hm⟩ := k1 F hF
    have e1 : Prod.map φ φ (pr F i) = pr F' (i - m) := by rw [hm, sub_add_cancel]
    rw [face_pr hx hF, e1, face_pr hy hF', hm, show i - m + 1 + m = i + 1 by ring]

theorem iso_improper {φ : ℕ → ℕ} {x y : List (List ℕ)} (hx : GoodList x) (hy : GoodList y)
    (h : Tame.PrIso φ x (y.map List.reverse)) :
    (hypermapOfList x).opposite.Iso (hypermapOfList y) := by
  obtain ⟨⟨a1, a2⟩, hinj⟩ := h
  obtain ⟨dx, -, -, -⟩ := good_elms hx
  obtain ⟨dy, -, -, -⟩ := good_elms hy
  obtain ⟨od, oe, -, of'⟩ := (hypermapOfList x).opposite_elms
  have k1 : ∀ F ∈ x, ∃ F' ∈ y, ∃ m : ℤ, ∀ k,
      pr F' k = Prod.map φ φ (eList (pr F (m - k))) := by
    intro F hF
    obtain ⟨F'', hF'', hc⟩ := a1 F hF
    obtain ⟨F', hF', rfl⟩ := List.mem_map.1 hF''
    exact ⟨F', hF', cong_rev_pr φ (hx.2.1 F hF) hc⟩
  have k2 : ∀ F' ∈ y, ∃ F ∈ x, ∃ m : ℤ, ∀ k,
      pr F' k = Prod.map φ φ (eList (pr F (m - k))) := by
    intro F' hF'
    obtain ⟨F, hF, hc⟩ := a2 F'.reverse (List.mem_map.2 ⟨F', hF', rfl⟩)
    exact ⟨F, hF, cong_rev_pr φ (hx.2.1 F hF) hc⟩
  have hnd : ∀ d ∈ dartsOfList x, (hypermapOfList x).nodeMap d ∈ dartsOfList x := by
    intro d hd
    have := (hypermapOfList x).node_permutes.mem (show d ∈ (hypermapOfList x).dart by
      rw [dx]; exact hd)
    rwa [dx] at this
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℕ × ℕ → ℕ × ℕ,
      ∀ d, θ d = Prod.map φ φ ((hypermapOfList x).nodeMap d) := ⟨_, fun _ => rfl⟩
  have hθ : ∀ F ∈ x, ∀ i, θ (pr F i) = Prod.map φ φ (eList (pr F (i - 1))) := by
    intro F hF i
    rw [hθdef, node_pr hx hF]
  have hmaps : ∀ d ∈ dartsOfList x, θ d ∈ dartsOfList y := by
    intro d hd
    obtain ⟨F, hF, i, rfl⟩ := (mem_darts hx).1 hd
    obtain ⟨F', hF', m, hm⟩ := k1 F hF
    refine (mem_darts hy).2 ⟨F', hF', m - (i - 1), ?_⟩
    rw [hθ F hF, hm, sub_sub_cancel]
  have hb : BijOn θ (hypermapOfList x).opposite.dart (hypermapOfList y).dart := by
    rw [od, dx, dy]
    refine ⟨hmaps, ?_, ?_⟩
    · intro d hd d' hd' h
      rw [hθdef, hθdef] at h
      exact (hypermapOfList x).node_permutes.2.1
        (phi_injOn hx hinj (hnd d hd) (hnd d' hd') h)
    · intro d hd
      obtain ⟨F', hF', k, rfl⟩ := (mem_darts hy).1 hd
      obtain ⟨F, hF, m, hm⟩ := k2 F' hF'
      refine ⟨pr F (m - k + 1), pr_mem hx hF _, ?_⟩
      rw [hθ F hF, add_sub_cancel_right]
      exact (hm k).symm
  have nf : ∀ w, (hypermapOfList x).nodeMap ((hypermapOfList x).faceMap w) =
      (hypermapOfList x).edgeMap w := by
    intro w
    have := congrArg (hypermapOfList x).edgeMap (congrFun (hypermapOfList x).comp_eq w)
    simp only [comp_apply, id] at this
    rw [edge_edge hx] at this
    exact this
  refine Hypermap.Iso.of_edge_face hb ?_ ?_
  · intro d hd
    rw [od, dx] at hd
    rw [oe, comp_apply, hθdef, hθdef, nf, edge_dart hx (hnd d hd), edge_dart hy]
    · rfl
    · have := hmaps d hd
      rwa [hθdef] at this
  · intro d hd
    rw [od, dx] at hd
    obtain ⟨F, hF, i, rfl⟩ := (mem_darts hx).1 hd
    obtain ⟨F', hF', m, hm⟩ := k1 F hF
    have hinv := leftInverse_invFun (hypermapOfList x).face_permutes.2.1 (pr F (i - 1))
    rw [face_pr hx hF, sub_add_cancel] at hinv
    have e1 : Prod.map φ φ (eList (pr F (i - 1))) = pr F' (m - (i - 1)) := by
      rw [hm, sub_sub_cancel]
    rw [of', hinv, hθ F hF, hθ F hF, e1, face_pr hy hF', hm,
      show m - (m - (i - 1) + 1) = i - 1 - 1 by ring]

/-- `ELLLNYZ`. -/
theorem ELLLNYZ {x y : List (List ℕ)} (hx : GoodList x) (hy : GoodList y) (h : Tame.Iso x y) :
    (hypermapOfList x).Iso (hypermapOfList y) ∨
      (hypermapOfList x).opposite.Iso (hypermapOfList y) := by
  obtain ⟨φ, h1 | h2⟩ := h
  · exact Or.inl (iso_proper hx hy h1)
  · exact Or.inr (iso_improper hx hy h2)

end Kepler.Sample
