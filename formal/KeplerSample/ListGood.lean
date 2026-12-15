/-
Sample port: the hypermap of a good list (`formal_lp/hypermap/ssreflect/list_hypermap-compiled.hl`,
`tame/tame_defs.hl`), towards `ELLLNYZ`.

* `cyc l i`, `pr l i`: the entry of a list at an integer index taken modulo the length, and the
  pair of two consecutive entries; the darts of a face `l` are the pairs `pr l i`;
* `good_elms`: the darts and the maps of the hypermap of a good list (`components_hypermap_of_list`);
* `face_pr`, `node_pr`: the face map takes `pr l i` to `pr l (i + 1)`, and the node map takes it
  to the reverse of `pr l (i - 1)`;
* `Hypermap.opposite`: `opposite_hypermap`, with its darts and maps (`opposite_elms`);
* `Hypermap.Iso.of_edge_face`: a bijection of the darts that commutes with the edge maps and the
  face maps is an isomorphism.
-/
import KeplerSample.ListHyp

namespace Kepler.Sample
open Set Function

theorem emod_eq_of_dvd_sub {n a b : ℤ} (h : n ∣ b - a) : a % n = b % n := Int.modEq_iff_dvd.2 h

theorem idx_exists {n : ℕ} (hn : 0 < n) (j : ℤ) : ∃ (k : ℕ) (q : ℤ), k < n ∧ j = k + n * q := by
  have hn' : (n : ℤ) ≠ 0 := by omega
  have h0 : 0 ≤ j % (n : ℤ) := Int.emod_nonneg _ hn'
  have h1 : j % (n : ℤ) < n := Int.emod_lt_of_pos _ (by omega)
  refine ⟨(j % (n : ℤ)).toNat, j / n, ?_, ?_⟩
  · have := Int.toNat_of_nonneg h0
    omega
  · rw [Int.toNat_of_nonneg h0]
    exact (Int.emod_add_mul_ediv j n).symm

/-! ### The entries of a list at integer indices -/

section cyc
variable {β : Type*} [Inhabited β]

/-- The entry of a list at an integer index, taken modulo the length. -/
def cyc (l : List β) (i : ℤ) : β := l.getD (i % (l.length : ℤ)).toNat default

/-- The pair of two consecutive entries. -/
def pr (l : List β) (i : ℤ) : β × β := (cyc l i, cyc l (i + 1))

theorem getD_lt {l : List β} {k : ℕ} (hk : k < l.length) : l.getD k default = l[k] := by
  simp [List.getD_eq_getElem?_getD, hk]

theorem cyc_idx {l : List β} {j : ℤ} {k : ℕ} {q : ℤ} (hk : k < l.length)
    (hj : j = k + l.length * q) : cyc l j = l.getD k default := by
  unfold cyc
  rw [hj, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]

theorem cyc_congr {l : List β} {a b : ℤ} (h : (l.length : ℤ) ∣ b - a) : cyc l a = cyc l b := by
  unfold cyc
  rw [emod_eq_of_dvd_sub h]

theorem pr_congr {l : List β} {a b : ℤ} (h : (l.length : ℤ) ∣ b - a) : pr l a = pr l b := by
  unfold pr
  rw [cyc_congr h, cyc_congr (a := a + 1) (b := b + 1) (by rwa [add_sub_add_right_eq_sub])]

theorem cyc_mem {l : List β} (hl : l ≠ []) (j : ℤ) : cyc l j ∈ l := by
  obtain ⟨k, q, hk, hj⟩ := idx_exists (List.length_pos_iff.2 hl) j
  rw [cyc_idx hk hj, getD_lt hk]
  exact List.getElem_mem hk

theorem listPairs_eq (l : List β) :
    listPairs l = (List.range l.length).map fun k : ℕ => pr l (k : ℤ) := by
  have h1 : l = (List.range l.length).map fun k => l.getD k default := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp [List.getD_eq_getElem?_getD, h1]
  have h2 := listPairs_map_range (fun k => l.getD k default) l.length
  rw [← h1] at h2
  rw [h2]
  apply List.map_congr_left
  intro k hk
  have hk' := List.mem_range.1 hk
  have hmod : (((k + 1) % l.length : ℕ) : ℤ) + l.length * (((k + 1) / l.length : ℕ) : ℤ) =
      k + 1 := by exact_mod_cast Nat.mod_add_div (k + 1) l.length
  unfold pr
  rw [cyc_idx (k := k) (q := 0) hk' (by simp),
    cyc_idx (j := (k : ℤ) + 1) (k := (k + 1) % l.length) (q := ((k + 1) / l.length : ℕ))
      (Nat.mod_lt _ (by omega)) hmod.symm]

theorem listPairs_length (l : List β) : (listPairs l).length = l.length := by
  rw [listPairs_eq]
  simp

theorem listPairs_get {l : List β} {k : ℕ} (hk : k < l.length) :
    (listPairs l)[k]? = some (pr l (k : ℤ)) := by
  rw [listPairs_eq, List.getElem?_map, List.getElem?_range hk]
  rfl

theorem mem_listPairs {l : List β} (hl : l ≠ []) {d : β × β} :
    d ∈ listPairs l ↔ ∃ j : ℤ, d = pr l j := by
  rw [listPairs_eq, List.mem_map]
  constructor
  · rintro ⟨k, -, rfl⟩
    exact ⟨k, rfl⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨k, q, hk, hj⟩ := idx_exists (List.length_pos_iff.2 hl) j
    exact ⟨k, List.mem_range.2 hk, pr_congr ⟨q, by rw [hj]; ring⟩⟩

theorem nextEl_pr {l : List β} (hl : l ≠ []) (hn : (listPairs l).Nodup) (j : ℤ) :
    nextEl (listPairs l) (pr l j) = pr l (j + 1) := by
  have hpos := List.length_pos_iff.2 hl
  obtain ⟨k, q, hk, hj⟩ := idx_exists hpos j
  have e1 : pr l j = pr l (k : ℤ) := pr_congr ⟨-q, by rw [hj]; ring⟩
  have hmod : (((k + 1) % l.length : ℕ) : ℤ) + l.length * (((k + 1) / l.length : ℕ) : ℤ) =
      k + 1 := by exact_mod_cast Nat.mod_add_div (k + 1) l.length
  have e2 : pr l (j + 1) = pr l (((k + 1) % l.length : ℕ) : ℤ) :=
    pr_congr ⟨-q - ((k + 1) / l.length : ℕ), by rw [hj]; linear_combination hmod⟩
  rw [e1, e2]
  refine nextEl_of hn (by rw [listPairs_length]; exact hk) (listPairs_get hk) ?_
  rw [listPairs_length]
  exact listPairs_get (Nat.mod_lt _ hpos)

theorem prevEl_pr {l : List β} (hl : l ≠ []) (hn : (listPairs l).Nodup) (j : ℤ) :
    prevEl (listPairs l) (pr l j) = pr l (j - 1) := by
  have hpos := List.length_pos_iff.2 hl
  obtain ⟨k, q, hk, hj⟩ := idx_exists hpos j
  have e1 : pr l j = pr l (k : ℤ) := pr_congr ⟨-q, by rw [hj]; ring⟩
  have h3 : ((k + l.length - 1 : ℕ) : ℤ) = k + l.length - 1 := by omega
  have hmod : (((k + l.length - 1) % l.length : ℕ) : ℤ) +
      l.length * (((k + l.length - 1) / l.length : ℕ) : ℤ) = k + l.length - 1 := by
    rw [← h3]
    exact_mod_cast Nat.mod_add_div (k + l.length - 1) l.length
  have e2 : pr l (j - 1) = pr l (((k + l.length - 1) % l.length : ℕ) : ℤ) :=
    pr_congr ⟨1 - q - ((k + l.length - 1) / l.length : ℕ), by
      rw [hj]; linear_combination hmod⟩
  rw [e1, e2]
  refine prevEl_of hn (by rw [listPairs_length]; exact hk) (listPairs_get hk) ?_
  rw [listPairs_length]
  exact listPairs_get (Nat.mod_lt _ hpos)

end cyc

/-! ### The hypermap of a good list -/

section good
variable {γ : Type*}

theorem permutes_of_inv {D : Set γ} {f g : γ → γ} (hf : ∀ x ∈ D, f x ∈ D)
    (hg : ∀ x ∈ D, g x ∈ D) (h1 : ∀ x ∈ D, g (f x) = x) (h2 : ∀ x ∈ D, f (g x) = x) :
    Permutes (res f D) D := by
  refine ⟨fun x hx => res_not_mem hx, bijective_iff_has_inverse.2 ⟨res g D, fun x => ?_,
    fun x => ?_⟩⟩
  · by_cases hx : x ∈ D
    · rw [res_mem hx, res_mem (hf x hx), h1 x hx]
    · rw [res_not_mem hx, res_not_mem hx]
  · by_cases hx : x ∈ D
    · rw [res_mem hx, res_mem (hg x hx), h2 x hx]
    · rw [res_not_mem hx, res_not_mem hx]

theorem hypermapOf_elms {D : Set γ} {e n f : γ → γ}
    (key : D.Finite ∧ Permutes e D ∧ Permutes n D ∧ Permutes f D ∧ e ∘ n ∘ f = id) :
    (hypermapOf (D, e, n, f)).dart = D ∧ (hypermapOf (D, e, n, f)).edgeMap = e ∧
      (hypermapOf (D, e, n, f)).nodeMap = n ∧ (hypermapOf (D, e, n, f)).faceMap = f := by
  have hH : hypermapOf (D, e, n, f) = ⟨D, e, n, f, key.1, key.2.1, key.2.2.1, key.2.2.2.1,
      key.2.2.2.2⟩ := by
    unfold hypermapOf
    exact dif_pos key
  rw [hH]
  exact ⟨rfl, rfl, rfl, rfl⟩

variable {β : Type*} [Inhabited β] {L : List (List β)}

/-- The inverse of `f_list`. -/
noncomputable def gList (L : List (List β)) (d : β × β) : β × β := prevEl (findFace L d) d

theorem pairs_nodup (hg : GoodList L) {l : List β} (hl : l ∈ L) : (listPairs l).Nodup := by
  have h : ((L.map listPairs).flatten).Nodup := hg.1
  exact (List.nodup_flatten.1 h).1 _ (List.mem_map.2 ⟨l, hl, rfl⟩)

theorem findFace_pr (hg : GoodList L) {l : List β} (hl : l ∈ L) (j : ℤ) :
    findFace L (pr l j) = listPairs l := by
  unfold findFace
  exact findList_eq (Ls := listOfFaces L) hg.1 (List.mem_map.2 ⟨l, hl, rfl⟩)
    ((mem_listPairs (hg.2.1 l hl)).2 ⟨j, rfl⟩)

theorem fList_pr (hg : GoodList L) {l : List β} (hl : l ∈ L) (j : ℤ) :
    fList L (pr l j) = pr l (j + 1) := by
  unfold fList
  rw [findFace_pr hg hl]
  exact nextEl_pr (hg.2.1 l hl) (pairs_nodup hg hl) j

theorem gList_pr (hg : GoodList L) {l : List β} (hl : l ∈ L) (j : ℤ) :
    gList L (pr l j) = pr l (j - 1) := by
  unfold gList
  rw [findFace_pr hg hl]
  exact prevEl_pr (hg.2.1 l hl) (pairs_nodup hg hl) j

/-- The darts of a good list. -/
theorem mem_darts (hg : GoodList L) {d : β × β} :
    d ∈ dartsOfList L ↔ ∃ l ∈ L, ∃ j : ℤ, d = pr l j := by
  unfold dartsOfList listOfDarts
  simp only [mem_setOf_eq, List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, hd⟩
    exact ⟨l, hl, (mem_listPairs (hg.2.1 l hl)).1 hd⟩
  · rintro ⟨l, hl, j, rfl⟩
    exact ⟨_, ⟨l, hl, rfl⟩, (mem_listPairs (hg.2.1 l hl)).2 ⟨j, rfl⟩⟩

theorem pr_mem (hg : GoodList L) {l : List β} (hl : l ∈ L) (j : ℤ) : pr l j ∈ dartsOfList L :=
  (mem_darts hg).2 ⟨l, hl, j, rfl⟩

theorem eList_eList (d : β × β) : eList (eList d) = d := rfl

/-- The darts and the maps of the hypermap of a good list. -/
theorem good_elms (hg : GoodList L) :
    (hypermapOfList L).dart = dartsOfList L ∧
      (hypermapOfList L).edgeMap = res eList (dartsOfList L) ∧
      (hypermapOfList L).nodeMap = res (nList L) (dartsOfList L) ∧
      (hypermapOfList L).faceMap = res (fList L) (dartsOfList L) := by
  have hf1 : ∀ x ∈ dartsOfList L, fList L x ∈ dartsOfList L := by
    intro x hx
    obtain ⟨l, hl, j, rfl⟩ := (mem_darts hg).1 hx
    rw [fList_pr hg hl]
    exact pr_mem hg hl _
  have hg1 : ∀ x ∈ dartsOfList L, gList L x ∈ dartsOfList L := by
    intro x hx
    obtain ⟨l, hl, j, rfl⟩ := (mem_darts hg).1 hx
    rw [gList_pr hg hl]
    exact pr_mem hg hl _
  have h1 : ∀ x ∈ dartsOfList L, gList L (fList L x) = x := by
    intro x hx
    obtain ⟨l, hl, j, rfl⟩ := (mem_darts hg).1 hx
    rw [fList_pr hg hl, gList_pr hg hl, add_sub_cancel_right]
  have h2 : ∀ x ∈ dartsOfList L, fList L (gList L x) = x := by
    intro x hx
    obtain ⟨l, hl, j, rfl⟩ := (mem_darts hg).1 hx
    rw [gList_pr hg hl, fList_pr hg hl, sub_add_cancel]
  have he1 : ∀ x ∈ dartsOfList L, eList x ∈ dartsOfList L := fun x hx => hg.2.2 x hx
  have hn : ∀ y, nList L y = eList (gList L y) := fun _ => rfl
  have key : (dartsOfList L).Finite ∧ Permutes (res eList (dartsOfList L)) (dartsOfList L) ∧
      Permutes (res (nList L) (dartsOfList L)) (dartsOfList L) ∧
      Permutes (res (fList L) (dartsOfList L)) (dartsOfList L) ∧
      res eList (dartsOfList L) ∘ res (nList L) (dartsOfList L) ∘
        res (fList L) (dartsOfList L) = id := by
    refine ⟨List.finite_toSet (listOfDarts L),
      permutes_of_inv he1 he1 (fun x _ => eList_eList x) (fun x _ => eList_eList x),
      permutes_of_inv (g := fun d => fList L (eList d)) (fun x hx => ?_) (fun x hx => ?_)
        (fun x hx => ?_) (fun x hx => ?_),
      permutes_of_inv hf1 hg1 h1 h2, ?_⟩
    · rw [hn]
      exact he1 _ (hg1 x hx)
    · exact hf1 _ (he1 x hx)
    · show fList L (eList (nList L x)) = x
      rw [hn, eList_eList]
      exact h2 x hx
    · show nList L (fList L (eList x)) = x
      rw [hn, h1 _ (he1 x hx)]
      exact eList_eList x
    · funext d
      simp only [comp_apply, id]
      by_cases hd : d ∈ dartsOfList L
      · rw [res_mem hd, res_mem (hf1 d hd), hn, h1 d hd, res_mem (he1 d hd)]
        exact eList_eList d
      · rw [res_not_mem hd, res_not_mem hd, res_not_mem hd]
  exact hypermapOf_elms key

theorem face_pr (hg : GoodList L) {l : List β} (hl : l ∈ L) (j : ℤ) :
    (hypermapOfList L).faceMap (pr l j) = pr l (j + 1) := by
  rw [(good_elms hg).2.2.2, res_mem (pr_mem hg hl j), fList_pr hg hl]

theorem node_pr (hg : GoodList L) {l : List β} (hl : l ∈ L) (j : ℤ) :
    (hypermapOfList L).nodeMap (pr l j) = eList (pr l (j - 1)) := by
  rw [(good_elms hg).2.2.1, res_mem (pr_mem hg hl j)]
  show eList (gList L (pr l j)) = _
  rw [gList_pr hg hl]

theorem edge_dart (hg : GoodList L) {d : β × β} (hd : d ∈ dartsOfList L) :
    (hypermapOfList L).edgeMap d = eList d := by
  rw [(good_elms hg).2.1, res_mem hd]

theorem edge_edge (hg : GoodList L) (d : β × β) :
    (hypermapOfList L).edgeMap ((hypermapOfList L).edgeMap d) = d := by
  rw [(good_elms hg).2.1]
  by_cases hd : d ∈ dartsOfList L
  · rw [res_mem hd, res_mem (hg.2.2 d hd)]
    exact eList_eList d
  · rw [res_not_mem hd, res_not_mem hd]

end good

/-! ### The opposite hypermap -/

namespace Hypermap
variable {α : Type*} {β : Type*}

/-- `opposite_hypermap H`. -/
noncomputable def opposite [Nonempty α] (H : Hypermap α) : Hypermap α :=
  hypermapOf (H.dart, H.faceMap ∘ H.nodeMap, invFun H.nodeMap, invFun H.faceMap)

theorem permutes_invFun [Nonempty α] {p : α → α} {D : Set α} (hp : Permutes p D) :
    Permutes (invFun p) D := by
  refine ⟨fun x hx => ?_, bijective_iff_has_inverse.2 ⟨p, rightInverse_invFun hp.2.2,
    leftInverse_invFun hp.2.1⟩⟩
  have := leftInverse_invFun hp.2.1 x
  rw [hp.1 x hx] at this
  exact this

theorem opposite_elms [Nonempty α] (H : Hypermap α) :
    H.opposite.dart = H.dart ∧ H.opposite.edgeMap = H.faceMap ∘ H.nodeMap ∧
      H.opposite.nodeMap = invFun H.nodeMap ∧ H.opposite.faceMap = invFun H.faceMap := by
  refine hypermapOf_elms ⟨H.finite_dart, ⟨fun x hx => ?_, ?_⟩, permutes_invFun H.node_permutes,
    permutes_invFun H.face_permutes, ?_⟩
  · rw [comp_apply, H.node_permutes.1 x hx, H.face_permutes.1 x hx]
  · exact H.face_permutes.2.comp H.node_permutes.2
  · funext x
    simp only [comp_apply, id]
    rw [rightInverse_invFun H.node_permutes.2.2, rightInverse_invFun H.face_permutes.2.2]

/-- A bijection of the darts that commutes with the edge maps and the face maps is an
isomorphism. -/
theorem Iso.of_edge_face {H : Hypermap α} {K : Hypermap β} {θ : α → β}
    (hb : BijOn θ H.dart K.dart) (ce : ∀ x ∈ H.dart, K.edgeMap (θ x) = θ (H.edgeMap x))
    (cf : ∀ x ∈ H.dart, K.faceMap (θ x) = θ (H.faceMap x)) : H.Iso K := by
  refine ⟨θ, hb, fun x hx => ⟨ce x hx, ?_, cf x hx⟩⟩
  obtain ⟨d, rfl⟩ := H.face_permutes.2.2 x
  have hd : d ∈ H.dart := by
    by_contra hd
    rw [H.face_permutes.1 d hd] at hx
    exact hd hx
  apply K.edge_permutes.2.1
  rw [ce _ (H.node_permutes.mem hx), ← cf d hd]
  have h1 := congrFun K.comp_eq (θ d)
  have h2 := congrFun H.comp_eq d
  simp only [comp_apply, id] at h1 h2
  rw [h1, h2]

end Hypermap

end Kepler.Sample
