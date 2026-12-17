/-
Sample port, stage 10 of `restricted_hypermaps_are_planegraphs_v4`: `generatePolygon_criteria`
(`tame/reduction1.hl`), the conditions under which `subdivFace g f vs` is one of the graphs of
`generatePolygon`.

The list `vs` of vertices (with gaps `none` for the new vertices) goes once around the face `f`
from `v` to the vertex before `v`; its vertices are met in the order of the face; and two
vertices that follow each other in `vs` without a gap are not joined by an edge of the graph
outside `f`.

* `Tame.idxs`: the list of indices that the enumerator has to produce for `vs`;
* `Tame.hide_idxs`, `Tame.enumIter_mem'`, `Tame.cue_top`: it gives `vs` back, it is in the
  enumeration, and it has no duplicate edge;
* `Tame.criteria_core`, and `generatePolygon_criteria` in the form of Flyspeck.

Not Flyspeck's proof (`enumeration_vertex_list` and the lemmas before it).
-/
import KeplerSample.GenPolyExplicit

namespace Tame

/-- The indices, in the face rotated to `W`, of the last vertex met so far. -/
def idxs (W : List Nat) : Nat → List (Option Nat) → List Nat
  | _, [] => []
  | c, none :: t => c :: idxs W c t
  | _, some a :: t => W.idxOf a :: idxs W (W.idxOf a) t

/-- The vertices of the list are in `W`, at increasing places after the place `c`. -/
def Inc (W : List Nat) : Nat → List (Option Nat) → Prop
  | _, [] => True
  | c, none :: t => Inc W c t
  | c, some a :: t => a ∈ W ∧ c < W.idxOf a ∧ Inc W (W.idxOf a) t

/-- Two vertices that follow each other without a gap are in the relation `R`. -/
def Safe (R : Nat → Nat → Prop) : Option Nat → List (Option Nat) → Prop
  | _, [] => True
  | _, none :: t => Safe R none t
  | o, some a :: t => (∀ b, o = some b → R b a) ∧ Safe R (some a) t

/-- Each entry is less than the next. -/
def StrictInc (l : List Nat) : Prop := ∀ i x y, l[i]? = some x → l[i + 1]? = some y → x < y

theorem snoc_of_ne {α : Type} : ∀ l : List α, l ≠ [] → ∃ l' x, l = l' ++ [x] := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons a t ih =>
    intro _
    by_cases ht : t = []
    · exact ⟨[], a, by rw [ht]; rfl⟩
    · obtain ⟨l', x, e⟩ := ih ht
      exact ⟨a :: l', x, by rw [e]; rfl⟩

theorem idxs_length (W : List Nat) : ∀ (t : List (Option Nat)) (c : Nat),
    (idxs W c t).length = t.length := by
  intro t
  induction t with
  | nil => intro c; rfl
  | cons o t ih =>
    intro c
    cases o <;> simp [idxs, ih]

theorem idx_get {W : List Nat} {a : Nat} (ha : a ∈ W) :
    W.idxOf a < W.length ∧ W.getD (W.idxOf a) 0 = a := by
  have h : W.idxOf a < W.length := List.idxOf_lt_length_iff.2 ha
  refine ⟨h, ?_⟩
  rw [getD_eq h]
  exact List.getElem_idxOf h

theorem hide_idxs {W : List Nat} (hW : W.Nodup) {nv : Nat → Nat}
    (hnv : ∀ k, k < W.length → nv k = W.getD k 0) :
    ∀ (t : List (Option Nat)) (c : Nat), c < W.length → Inc W c t →
      hideDupsRec (W.getD c 0) ((idxs W c t).map nv) = t := by
  intro t
  induction t with
  | nil => intro c _ _; rfl
  | cons o t ih =>
    intro c hc hinc
    cases o with
    | none =>
      have hinc' : Inc W c t := hinc
      show hideDupsRec (W.getD c 0) (nv c :: (idxs W c t).map nv) = none :: t
      rw [hnv c hc, hideDupsRec]
      simp only [↓reduceIte]
      rw [ih c hc hinc']
    | some a =>
      have hinc' : a ∈ W ∧ c < W.idxOf a ∧ Inc W (W.idxOf a) t := hinc
      obtain ⟨ha, hlt, hi⟩ := hinc'
      obtain ⟨h1, h2⟩ := idx_get ha
      have hne : W.getD c 0 ≠ a := by
        intro e
        have : W.idxOf (W.getD c 0) = c := by
          rw [getD_eq hc]
          exact hW.idxOf_getElem c hc
        rw [e] at this
        omega
      have := ih _ h1 hi
      rw [h2] at this
      show hideDupsRec (W.getD c 0) (nv (W.idxOf a) :: (idxs W (W.idxOf a) t).map nv) =
        some a :: t
      rw [hnv _ h1, h2, hideDupsRec]
      simp only [hne, ↓reduceIte]
      rw [this]

theorem idxs_sorted (W : List Nat) : ∀ (t : List (Option Nat)) (c : Nat), Inc W c t →
    (∀ y ∈ idxs W c t, c ≤ y) ∧ (idxs W c t).Pairwise (· ≤ ·) := by
  intro t
  induction t with
  | nil => intro c _; exact ⟨fun y hy => (by cases hy), List.Pairwise.nil⟩
  | cons o t ih =>
    intro c hinc
    cases o with
    | none =>
      have hinc' : Inc W c t := hinc
      obtain ⟨h1, h2⟩ := ih c hinc'
      show (∀ y ∈ c :: idxs W c t, c ≤ y) ∧ (c :: idxs W c t).Pairwise (· ≤ ·)
      refine ⟨fun y hy => ?_, List.pairwise_cons.2 ⟨h1, h2⟩⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact Nat.le_refl _
      · exact h1 y hy
    | some a =>
      have hinc' : a ∈ W ∧ c < W.idxOf a ∧ Inc W (W.idxOf a) t := hinc
      obtain ⟨h1, h2⟩ := ih _ hinc'.2.2
      show (∀ y ∈ W.idxOf a :: idxs W (W.idxOf a) t, c ≤ y) ∧
        (W.idxOf a :: idxs W (W.idxOf a) t).Pairwise (· ≤ ·)
      refine ⟨fun y hy => ?_, List.pairwise_cons.2 ⟨h1, h2⟩⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact Nat.le_of_lt hinc'.2.1
      · exact Nat.le_trans (Nat.le_of_lt hinc'.2.1) (h1 y hy)

theorem idxs_snoc (W : List Nat) (a : Nat) : ∀ (t : List (Option Nat)) (c : Nat),
    Inc W c (t ++ [some a]) →
    idxs W c (t ++ [some a]) = idxs W c t ++ [W.idxOf a] ∧
      (∀ y ∈ idxs W c t, y < W.idxOf a) ∧ c < W.idxOf a ∧ Inc W c t := by
  intro t
  induction t with
  | nil =>
    intro c h
    have h' : a ∈ W ∧ c < W.idxOf a ∧ True := h
    exact ⟨rfl, fun y hy => (by cases hy), h'.2.1, True.intro⟩
  | cons o t ih =>
    intro c h
    cases o with
    | none =>
      have h' : Inc W c (t ++ [some a]) := h
      obtain ⟨e, h1, h2, h3⟩ := ih c h'
      refine ⟨?_, ?_, h2, h3⟩
      · show c :: idxs W c (t ++ [some a]) = c :: idxs W c t ++ [W.idxOf a]
        rw [e]
        rfl
      · intro y hy
        have hy' : y ∈ c :: idxs W c t := hy
        rcases List.mem_cons.1 hy' with rfl | hy'
        · exact h2
        · exact h1 y hy'
    | some b =>
      have h' : b ∈ W ∧ c < W.idxOf b ∧ Inc W (W.idxOf b) (t ++ [some a]) := h
      obtain ⟨e, h1, h2, h3⟩ := ih _ h'.2.2
      refine ⟨?_, ?_, Nat.lt_trans h'.2.1 h2, (⟨h'.1, h'.2.1, h3⟩ : b ∈ W ∧ _ ∧ _)⟩
      · show W.idxOf b :: idxs W (W.idxOf b) (t ++ [some a]) =
          W.idxOf b :: idxs W (W.idxOf b) t ++ [W.idxOf a]
        rw [e]
        rfl
      · intro y hy
        have hy' : y ∈ W.idxOf b :: idxs W (W.idxOf b) t := hy
        rcases List.mem_cons.1 hy' with rfl | hy'
        · exact h2
        · exact h1 y hy'

theorem inc_of (W : List Nat) : ∀ (t : List (Option Nat)) (c : Nat),
    (∀ a, some a ∈ t → a ∈ W) → StrictInc (c :: (t.filterMap id).map W.idxOf) → Inc W c t := by
  intro t
  induction t with
  | nil => intro _ _ _; exact True.intro
  | cons o t ih =>
    intro c hm hs
    cases o with
    | none =>
      show Inc W c t
      exact ih c (fun a ha => hm a (List.mem_cons_of_mem _ ha)) (by simpa using hs)
    | some a =>
      have e : (c :: ((some a :: t).filterMap id).map W.idxOf) =
          c :: W.idxOf a :: (t.filterMap id).map W.idxOf := by simp
      rw [e] at hs
      show a ∈ W ∧ c < W.idxOf a ∧ Inc W (W.idxOf a) t
      refine ⟨hm a List.mem_cons_self, hs 0 _ _ rfl rfl,
        ih _ (fun b hb => hm b (List.mem_cons_of_mem _ hb)) fun i x y hx hy => ?_⟩
      exact hs (i + 1) x y hx hy

theorem safe_of (R : Nat → Nat → Prop) : ∀ (t : List (Option Nat)) (o : Option Nat),
    (∀ i b a, (o :: t)[i]? = some (some b) → (o :: t)[i + 1]? = some (some a) → R b a) →
    Safe R o t := by
  intro t
  induction t with
  | nil => intro _ _; exact True.intro
  | cons o' t ih =>
    intro o h
    cases o' with
    | none =>
      show Safe R none t
      exact ih none fun i b a hb ha => h (i + 1) b a hb ha
    | some a =>
      show (∀ b, o = some b → R b a) ∧ Safe R (some a) t
      refine ⟨fun b hb => h 0 b a (by rw [hb]; rfl) rfl, ih _ fun i b a' hb ha => ?_⟩
      exact h (i + 1) b a' hb ha

/-! ### The enumeration -/

theorem enumIter_mem' (nmax : Nat) : ∀ (k : Nat) (l : List Nat), l.length = k + 1 →
    l.Pairwise (· ≤ ·) → (∀ x ∈ l, x ≤ nmax) → l ∈ iter (enumAppend nmax) k (enumBase nmax) := by
  intro k
  induction k with
  | zero =>
    intro l hl _ hb
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hl
    simp only [iter, enumBase]
    exact List.mem_map.2 ⟨x, List.mem_range.2 (Nat.lt_succ_of_le (hb x (by simp))), rfl⟩
  | succ k ih =>
    intro l hl hp hb
    have hne : l ≠ [] := by
      intro e
      rw [e] at hl
      simp at hl
    obtain ⟨l', x, rfl⟩ := snoc_of_ne l hne
    have hl' : l'.length = k + 1 := by simpa using hl
    obtain ⟨hp1, -, hp3⟩ := List.pairwise_append.1 hp
    have hne' : l' ≠ [] := by
      intro e
      rw [e] at hl'
      simp at hl'
    obtain ⟨l'', z, rfl⟩ := snoc_of_ne l' hne'
    have hzx : z ≤ x := hp3 z (by simp) x (by simp)
    have hx := hb x (by simp)
    simp only [iter, enumAppend, List.mem_flatMap, List.mem_map]
    refine ⟨l'' ++ [z], ih _ hl' hp1 (fun y hy => hb y (List.mem_append_left _ hy)), x, ?_, rfl⟩
    simp only [upt, List.getLastD_concat, List.mem_range'_1]
    omega

/-! ### No duplicate edge -/

section cue
variable {W : List Nat} {N : Nat → Nat → Bool} {R : Nat → Nat → Prop}

theorem cue_idxs (hNR : ∀ c a, c < W.length → a ∈ W → R (W.getD c 0) a → N c (W.idxOf a) = false) :
    ∀ (t : List (Option Nat)) (c p : Nat) (o : Option Nat), c < W.length → Inc W c t →
      Safe R o t → (p < c → o = some (W.getD c 0)) →
      containsUnacceptableEdgeSnd N p (c :: idxs W c t) = false := by
  intro t
  induction t with
  | nil => intro c p o _ _ _ _; rfl
  | cons o' t ih =>
    intro c p o hc hinc hsafe hp
    cases o' with
    | none =>
      have hinc' : Inc W c t := hinc
      have hsafe' : Safe R none t := hsafe
      show containsUnacceptableEdgeSnd N p (c :: c :: idxs W c t) = false
      rw [containsUnacceptableEdgeSnd]
      simp only [Nat.lt_irrefl, false_and, and_false, ite_false]
      exact ih c c none hc hinc' hsafe' fun h => absurd h (Nat.lt_irrefl c)
    | some a =>
      have hinc' : a ∈ W ∧ c < W.idxOf a ∧ Inc W (W.idxOf a) t := hinc
      have hsafe' : (∀ b, o = some b → R b a) ∧ Safe R (some a) t := hsafe
      have hN : ¬ (p < c ∧ c < W.idxOf a ∧ N c (W.idxOf a) = true) := by
        rintro ⟨h1, -, h3⟩
        rw [hNR c a hc hinc'.1 (hsafe'.1 _ (hp h1))] at h3
        cases h3
      show containsUnacceptableEdgeSnd N p (c :: W.idxOf a :: idxs W (W.idxOf a) t) = false
      rw [containsUnacceptableEdgeSnd]
      simp only [hN, ite_false]
      exact ih _ c (some a) (idx_get hinc'.1).1 hinc'.2.2 hsafe'.2
        fun _ => by rw [(idx_get hinc'.1).2]

theorem cue_top {v : Nat} {T : List Nat} {N : Nat → Nat → Bool} {R : Nat → Nat → Prop}
    (hNR : ∀ c a, c < (v :: T).length → a ∈ v :: T → R ((v :: T).getD c 0) a →
      N c ((v :: T).idxOf a) = false) :
    ∀ t : List (Option Nat), Inc (v :: T) 0 t → Safe R (some v) t →
      containsUnacceptableEdge N (0 :: idxs (v :: T) 0 t) = false := by
  intro t hinc hsafe
  have h0 : 0 < (v :: T).length := by simp
  cases t with
  | nil => rfl
  | cons o' t =>
    cases o' with
    | none =>
      have hinc' : Inc (v :: T) 0 t := hinc
      have hsafe' : Safe R none t := hsafe
      show containsUnacceptableEdge N (0 :: 0 :: idxs (v :: T) 0 t) = false
      rw [containsUnacceptableEdge]
      simp only [Nat.lt_irrefl, false_and, ite_false]
      exact cue_idxs hNR t 0 0 none h0 hinc' hsafe' fun h => absurd h (Nat.lt_irrefl 0)
    | some a =>
      have hinc' : a ∈ v :: T ∧ 0 < (v :: T).idxOf a ∧ Inc (v :: T) ((v :: T).idxOf a) t := hinc
      have hsafe' : (∀ b, some v = some b → R b a) ∧ Safe R (some a) t := hsafe
      have hN : ¬ (0 < (v :: T).idxOf a ∧ N 0 ((v :: T).idxOf a) = true) := by
        rintro ⟨-, h3⟩
        rw [hNR 0 a h0 hinc'.1 (hsafe'.1 v rfl)] at h3
        cases h3
      show containsUnacceptableEdge N
        (0 :: (v :: T).idxOf a :: idxs (v :: T) ((v :: T).idxOf a) t) = false
      rw [containsUnacceptableEdge]
      simp only [hN, ite_false]
      exact cue_idxs hNR t _ 0 (some a) (idx_get hinc'.1).1 hinc'.2.2 hsafe'.2
        fun _ => by rw [(idx_get hinc'.1).2]

end cue

/-- `generatePolygon_criteria`, for a face rotated to start at `v`. -/
theorem criteria_core {g : Graph} {f : Face} {v a : Nat} {T : List Nat}
    {t' : List (Option Nat)} (hn : f.vertices.Nodup) (hr : Rot f.vertices (v :: T))
    (ha : (v :: T).idxOf a = (v :: T).length - 1) (ht : 1 ≤ t'.length)
    (hinc : Inc (v :: T) 0 (t' ++ [some a]))
    (hsafe : Safe (fun b a => duplicateEdge g f b a = false) (some v) (t' ++ [some a])) :
    subdivFace g f (some v :: (t' ++ [some a])) ∈ generatePolygon (t'.length + 2) v f g := by
  have hWn : (v :: T).Nodup := hr.nodup hn
  have hlen : f.vertices.length = (v :: T).length := hr.length_eq
  have hnv : ∀ k, k < (v :: T).length → nextVertices f k v = (v :: T).getD k 0 :=
    fun k hk => nextVertices_eq hn hr k hk
  obtain ⟨e, hlt, -, hinc'⟩ := idxs_snoc (v :: T) a t' 0 hinc
  obtain ⟨-, hsort⟩ := idxs_sorted (v :: T) t' 0 hinc'
  have hmem : idxs (v :: T) 0 t' ∈ iter (enumAppend (f.vertices.length - 2))
      (t'.length + 2 - 3) (enumBase (f.vertices.length - 2)) := by
    obtain ⟨k, hk⟩ : ∃ k, t'.length = k + 1 := ⟨t'.length - 1, by omega⟩
    have e3 : t'.length + 2 - 3 = k := by omega
    rw [e3]
    refine enumIter_mem' _ k _ (by rw [idxs_length, hk]) hsort fun y hy => ?_
    have := hlt y hy
    rw [ha] at this
    omega
  have hdup : containsDuplicateEdge g f v (0 :: idxs (v :: T) 0 (t' ++ [some a])) = false := by
    unfold containsDuplicateEdge
    refine cue_top (R := fun b a => duplicateEdge g f b a = false) (fun c a' hc ha' hR => ?_)
      _ hinc hsafe
    show duplicateEdge g f (nextVertices f c v) (nextVertices f ((v :: T).idxOf a') v) = false
    rw [hnv c hc, hnv _ (idx_get ha').1, (idx_get ha').2]
    exact hR
  have e1 : indexToVertexList f v (0 :: idxs (v :: T) 0 (t' ++ [some a])) =
      some v :: (t' ++ [some a]) := by
    unfold indexToVertexList
    simp only [List.map_cons, hideDups]
    have h0 : nextVertices f 0 v = v := rfl
    have := hide_idxs hWn hnv (t' ++ [some a]) 0 (by simp) hinc
    rw [show (v :: T).getD 0 0 = v from rfl] at this
    rw [h0, this]
  unfold generatePolygon
  refine List.mem_map.2 ⟨_, List.mem_map.2 ⟨0 :: idxs (v :: T) 0 (t' ++ [some a]),
    List.mem_filter.2 ⟨?_, by simp [hdup]⟩, e1⟩, rfl⟩
  unfold enumerator
  refine List.mem_map.2 ⟨idxs (v :: T) 0 t', hmem, ?_⟩
  simp [e, ha, hlen]

end Tame

namespace Kepler.Sample
open Set Function

theorem mem_listPairs_next {s : List ℕ} (hs : s.Nodup) {b a : ℕ} :
    (b, a) ∈ listPairs s ↔ b ∈ s ∧ nextEl s b = a := by
  constructor
  · intro h
    unfold listPairs at h
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem h
    have hi' : i < s.length := by simpa using hi
    rw [List.getElem_zip, List.getElem_rotate] at e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨List.getElem_mem _, nextEl_of hs hi' (List.getElem?_eq_getElem hi')
      (List.getElem?_eq_getElem _)⟩
  · rintro ⟨hb, rfl⟩
    obtain ⟨i, hi, rfl, e⟩ := nextEl_spec hs hb
    rw [e]
    unfold listPairs
    refine List.mem_iff_getElem.2 ⟨i, by simpa using hi, ?_⟩
    simp [List.getElem_zip, List.getElem_rotate]

theorem nextVertex_eq_nextEl {f : Tame.Face} (hn : f.vertices.Nodup) {b : ℕ}
    (hb : b ∈ f.vertices) : Tame.nextVertex f b = nextEl f.vertices b := by
  obtain ⟨t, hr⟩ := Tame.rot_of_mem hb
  cases t with
  | nil =>
    have e : f.vertices = [b] := List.perm_singleton.1 hr.perm
    unfold Tame.nextVertex
    rw [e, nextEl_single]
    simp [Tame.nextElem]
  | cons a t =>
    rw [Tame.nextVertex_of_rot hn hr, ← nextEl_rot hn hr hb]
    exact (nextEl_head (hr.nodup hn)).symm

theorem between_next {s : List ℕ} (hs : s.Nodup) {b : ℕ} (hb : b ∈ s) (hne : nextEl s b ≠ b) :
    Tame.between s b (nextEl s b) = [] := by
  obtain ⟨t, hr⟩ := Tame.rot_of_mem hb
  cases t with
  | nil =>
    have e : s = [b] := List.perm_singleton.1 hr.perm
    rw [e, nextEl_single] at hne
    exact absurd rfl hne
  | cons a t =>
    have e : nextEl s b = a := by
      rw [← nextEl_rot hs hr hb]
      exact nextEl_head (hr.nodup hs)
    rw [e]
    exact Tame.between_of_rot (l := []) (m := t) hs (by simpa using hr)

/-- Two vertices of `f` that are joined in the graph only by a dart of `f` do not make a
duplicate edge. -/
theorem dup_adjacent_false {g : Tame.Graph} {f : Tame.Face} (hn : f.vertices.Nodup)
    (hgood : goodFaces g) (hvert : {v | v ∈ g.vertices} = elementsOfList (Tame.fgraph g))
    (hf : f.vertices ∈ Tame.fgraph g) (hu : ∀ l ∈ Tame.fgraph g, l.Nodup) {b a : ℕ}
    (hb : b ∈ f.vertices)
    (hd : (b, a) ∈ listOfDarts (Tame.fgraph g) → (b, a) ∈ listPairs f.vertices) :
    Tame.duplicateEdge g f b a = false := by
  by_cases hab : b = a
  · simp [Tame.duplicateEdge, Tame.directedLength, hab]
  by_cases hnb : a ∈ g.neighbors b
  · obtain ⟨f', hf', rfl⟩ := List.mem_map.1 hnb
    have hbv : b ∈ {v | v ∈ g.vertices} := by
      rw [hvert]
      exact mem_elements.2 ⟨f.vertices, hf, hb⟩
    have h2 : f' ∈ facesAtV2 g b := (hgood b hbv).mem_iff.2 hf'
    obtain ⟨h3, h4⟩ := List.mem_filter.1 h2
    have hb' : b ∈ f'.vertices := of_decide_eq_true h4
    have hf'g : f'.vertices ∈ Tame.fgraph g := List.mem_map.2 ⟨f', h3, rfl⟩
    have hn' := hu _ hf'g
    have hdart : (b, Tame.nextVertex f' b) ∈ listOfDarts (Tame.fgraph g) := by
      refine List.mem_flatten.2 ⟨listPairs f'.vertices, List.mem_map.2 ⟨_, hf'g, rfl⟩, ?_⟩
      rw [nextVertex_eq_nextEl hn' hb']
      exact (mem_listPairs_next hn').2 ⟨hb', rfl⟩
    have h5 := ((mem_listPairs_next hn).1 (hd hdart)).2
    refine Tame.duplicateEdge_false g ?_
    rw [← h5]
    exact between_next hn hb (by rw [h5]; exact fun e => hab e.symm)
  · simp [Tame.duplicateEdge, hnb]

theorem indexf_rot {s W : List ℕ} (hs : s.Nodup) {v a : ℕ} (hv : v ∈ s) (ha : a ∈ s)
    (hW : W.Nodup) (hG : ∀ k < s.length, W[k]? = some ((nextEl s)^[k] v)) :
    indexf v a s = W.idxOf a := by
  have hi : s.idxOf v < s.length := List.idxOf_lt_length_iff.2 hv
  have hj : s.idxOf a < s.length := List.idxOf_lt_length_iff.2 ha
  unfold indexf
  simp only [hv, ha, and_self, ↓reduceIte]
  have hk : (s.idxOf a + (s.length - s.idxOf v)) % s.length < s.length := Nat.mod_lt _ (by omega)
  have h1 := nextEl_iter hs hi ((s.idxOf a + (s.length - s.idxOf v)) % s.length)
  have e : (s.idxOf v + (s.idxOf a + (s.length - s.idxOf v)) % s.length) % s.length =
      s.idxOf a := by
    rw [Nat.add_mod_mod, show s.idxOf v + (s.idxOf a + (s.length - s.idxOf v)) =
      s.idxOf a + s.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  rw [e, List.getElem?_eq_getElem hj, List.getElem_idxOf hj, List.getElem_idxOf hi] at h1
  have h2 := hG _ hk
  rw [← h1] at h2
  obtain ⟨h3, e3⟩ := List.getElem?_eq_some_iff.1 h2
  exact ((congrArg (fun z => W.idxOf z) e3).symm.trans (hW.idxOf_getElem _ h3)).symm

theorem prevEl_idx {s : List ℕ} {T : List ℕ} (hs : s.Nodup) {v : ℕ} (hv : v ∈ s)
    (hW : (v :: T).Nodup) (hlen : s.length = (v :: T).length)
    (hG : ∀ k < s.length, (v :: T)[k]? = some ((nextEl s)^[k] v)) :
    (v :: T).idxOf (prevEl s v) = (v :: T).length - 1 := by
  have hpos : 0 < s.length := List.length_pos_of_mem hv
  have hpm : prevEl s v ∈ s := by
    obtain ⟨i, hi, hiv⟩ := List.getElem_of_mem hv
    have hj : (i + s.length - 1) % s.length < s.length := Nat.mod_lt _ hpos
    have e := prevEl_of hs hi (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj)
    rw [hiv] at e
    rw [e]
    exact List.getElem_mem _
  have h1 : (nextEl s)^[s.length - 1 + 1] v = v := by
    rw [show s.length - 1 + 1 = s.length by omega]
    exact nextEl_iter_len hs hv
  rw [iterate_succ_apply'] at h1
  have h2 : prevEl s v = (nextEl s)^[s.length - 1] v :=
    nextEl_inj hs hpm (nextEl_iter_mem hs hv _) ((nextEl_prevEl hs hv).trans h1.symm)
  have h3 := hG (s.length - 1) (by omega)
  rw [← h2] at h3
  obtain ⟨h4, e4⟩ := List.getElem?_eq_some_iff.1 h3
  rw [← e4, hW.idxOf_getElem _ h4, hlen]

/-- `generatePolygon_criteria`. -/
theorem generatePolygon_criteria {g : Tame.Graph} {f : Tame.Face} {v : ℕ}
    {vs : List (Option ℕ)} (h3 : 3 ≤ vs.length) (hhd : vs.head? = some (some v))
    (hlast : vs.getLast? = some (some (prevEl f.vertices v)))
    (hf : f.vertices ∈ Tame.fgraph g) (hu : ∀ l ∈ Tame.fgraph g, l.Nodup) (hgood : goodFaces g)
    (hvert : {v | v ∈ g.vertices} = elementsOfList (Tame.fgraph g))
    (hall : ∀ t ∈ vs.filterMap id, t ∈ f.vertices)
    (hinc : ∀ (i : ℕ) (h : i + 1 < (vs.filterMap id).length),
      indexf v (vs.filterMap id)[i] f.vertices < indexf v (vs.filterMap id)[i + 1] f.vertices)
    (hdart : ∀ (i a b : ℕ), vs[i]? = some (some a) → vs[i + 1]? = some (some b) →
      (a, b) ∈ listOfDarts (Tame.fgraph g) → (a, b) ∈ listPairs f.vertices) :
    Tame.subdivFace g f vs ∈ Tame.generatePolygon vs.length v f g := by
  cases vs with
  | nil => simp at h3
  | cons o tail =>
    have ho : o = some v := by simpa using hhd
    subst ho
    have htl : 2 ≤ tail.length := by
      simp only [List.length_cons] at h3
      omega
    have htne : tail ≠ [] := by
      intro e
      rw [e] at htl
      simp at htl
    obtain ⟨t', lst, rfl⟩ := Tame.snoc_of_ne tail htne
    have hl : lst = some (prevEl f.vertices v) := by
      rw [← List.cons_append, List.getLast?_concat] at hlast
      exact Option.some.inj hlast
    subst hl
    have ht : 1 ≤ t'.length := by
      simp only [List.length_append, List.length_cons, List.length_nil] at htl
      omega
    have hn := hu _ hf
    have hv : v ∈ f.vertices := hall v (by simp)
    obtain ⟨T, hrot, hG⟩ := rotate_form hn hv
    have hWn := hrot.nodup hn
    have hlen := hrot.length_eq
    have hidx : ∀ a ∈ f.vertices, indexf v a f.vertices = (v :: T).idxOf a :=
      fun a ha => indexf_rot hn hv ha hWn hG
    have hprev := prevEl_idx hn hv hWn hlen hG
    have hinc' : Tame.Inc (v :: T) 0 (t' ++ [some (prevEl f.vertices v)]) := by
      refine Tame.inc_of _ _ _ (fun a ha => hrot.mem_iff.1 (hall a
        (List.mem_filterMap.2 ⟨some a, List.mem_cons_of_mem _ ha, rfl⟩))) ?_
      have e0 : (0 :: ((t' ++ [some (prevEl f.vertices v)]).filterMap id).map (v :: T).idxOf) =
          ((some v :: (t' ++ [some (prevEl f.vertices v)])).filterMap id).map
            (v :: T).idxOf := by simp
      rw [e0]
      intro i x y hx hy
      obtain ⟨h1, e1⟩ := List.getElem?_eq_some_iff.1 hx
      obtain ⟨h2, e2⟩ := List.getElem?_eq_some_iff.1 hy
      simp only [List.getElem_map] at e1 e2
      have h2' : i + 1 < ((some v :: (t' ++ [some (prevEl f.vertices v)])).filterMap id).length := by
        simpa using h2
      rw [← e1, ← e2, ← hidx _ (hall _ (List.getElem_mem _)),
        ← hidx _ (hall _ (List.getElem_mem _))]
      exact hinc i h2'
    have hsafe : Tame.Safe (fun b a => Tame.duplicateEdge g f b a = false) (some v)
        (t' ++ [some (prevEl f.vertices v)]) := by
      refine Tame.safe_of _ _ _ fun i b a hb ha => ?_
      exact dup_adjacent_false hn hgood hvert hf hu
        (hall b (List.mem_filterMap.2 ⟨some b, List.mem_of_getElem? hb, rfl⟩))
        (hdart i b a hb ha)
    have key := Tame.criteria_core hn hrot hprev ht hinc' hsafe
    have e : (some v :: (t' ++ [some (prevEl f.vertices v)])).length = t'.length + 2 := by simp
    rw [e]
    exact key

end Kepler.Sample
