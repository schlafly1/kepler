/-
A step of the enumeration preserves the invariant, and adds one final face.

`subdivFace g f vos` walks around the nonfinal face `f`, cuts off a face at each step and at the
end makes the remaining face final.  The remaining face has the vertex list (up to rotation)

    u :: R ++ C

where `u` is the current vertex, `R` are the vertices of `f` not yet passed and `C` are the
vertices of the new final face found so far.
-/
import TameProofs.Split
import TameProofs.Mono
import TameProofs.Enum

namespace Tame

/-- The targets `vos` are vertices of `R`, in the order of `R`, and the last target is the last
element of `R`. -/
def Targets : List Nat → List (Option Nat) → Prop
  | R, [] => R = []
  | R, none :: vos => vos ≠ [] ∧ Targets R vos
  | R, some w :: vos => ∃ l m, R = l ++ w :: m ∧ Targets m vos

theorem targets_nil : ∀ vos, Targets [] vos → vos = []
  | [], _ => rfl
  | none :: vos, h => absurd (targets_nil vos h.2) h.1
  | some w :: vos, ⟨l, m, h, _⟩ => by simp at h

theorem subdivFace'_some_eq (g : Graph) (f : Face) (u n w : Nat) (vos : List (Option Nat)) :
    subdivFace' g f u n (some w :: vos) =
      if nextVertex f u = w ∧ n = 0 then subdivFace' g f w 0 vos
      else subdivFace' (splitFace g u w f (upt g.countVertices (g.countVertices + n))).2.2
        (splitFace g u w f (upt g.countVertices (g.countVertices + n))).2.1 w 0 vos := by
  simp only [subdivFace']

theorem length_upt (a n : Nat) : (upt a (a + n)).length = n := by simp [upt]

theorem subdivFace'_spec : ∀ (vos : List (Option Nat)) (g : Graph) (f : Face) (u n : Nat)
    (R C : List Nat), Inv g → f ∈ g.faces → f.final = false → Rot f.vertices (u :: R ++ C) →
    Targets R vos → (vos = [] → n = 0) → 3 ≤ C.length + 1 + n + vos.length →
    Inv (subdivFace' g f u n vos) ∧
      listSum (subdivFace' g f u n vos).finals (fun f => squanderFace f.vertices.length) =
        listSum g.finals (fun f => squanderFace f.vertices.length) +
          squanderFace (C.length + 1 + n + vos.length) := by
  intro vos
  induction vos with
  | nil =>
    intro g f u n R C hi hf hfin hr hT hn0 _
    have hR : R = [] := hT
    subst hR
    have hn : n = 0 := hn0 rfl
    subst hn
    have hlen : f.vertices.length = C.length + 1 := by
      rw [hr.length_eq]; simp
    have := makeFaceFinal_spec hi hf hfin
    rw [hlen] at this
    simpa [subdivFace'] using this
  | cons vo vos ih =>
    intro g f u n R C hi hf hfin hr hT hn0 htot
    obtain ⟨_, hn⟩ := hi.faces_ok f hf
    cases vo with
    | none =>
      have e : C.length + 1 + n + (none :: vos).length = C.length + 1 + (n + 1) + vos.length := by
        simp only [List.length_cons]; omega
      rw [e]
      exact ih g f u (n + 1) R C hi hf hfin hr hT.2 (fun h => absurd h hT.1) (by rw [← e]; exact htot)
    | some w =>
      obtain ⟨l, m, hR, hT'⟩ := hT
      subst hR
      have hK : (u :: (l ++ w :: m) ++ C).Nodup := hr.nodup hn
      rw [subdivFace'_some_eq]
      by_cases hc : nextVertex f u = w ∧ n = 0
      · rw [if_pos hc]
        obtain ⟨hnv, hn0'⟩ := hc
        subst hn0'
        have hl : l = [] := by
          cases l with
          | nil => rfl
          | cons x l' =>
            exfalso
            have hx : nextVertex f u = x := nextVertex_of_rot hn (t := l' ++ w :: m ++ C)
              (by simpa using hr)
            rw [hnv] at hx
            subst hx
            list_tac
        subst hl
        have hrot : Rot f.vertices (w :: m ++ (C ++ [u])) := by
          have := hr.rotate1
          simpa using this
        have e : C.length + 1 + 0 + (some w :: vos).length =
            (C ++ [u]).length + 1 + 0 + vos.length := by
          simp only [List.length_cons, List.length_append, List.length_nil]; omega
        rw [e]
        exact ih g f w 0 m (C ++ [u]) hi hf hfin hrot hT' (fun _ => rfl) (by rw [← e]; exact htot)
      · rw [if_neg hc]
        have h1 : l ≠ [] ∨ 0 < n := by
          by_cases hl : l = []
          · subst hl
            have hx : nextVertex f u = w := nextVertex_of_rot hn (t := m ++ C) (by simpa using hr)
            right
            by_cases hn0' : n = 0
            · exact absurd ⟨hx, hn0'⟩ hc
            · omega
          · exact Or.inl hl
        have h2 : m ++ C ≠ [] ∨ 0 < n := by
          by_cases hm : m = []
          · subst hm
            have := targets_nil vos hT'
            subst this
            by_cases hC : C = []
            · subst hC
              right
              simp at htot
              omega
            · left; simpa using hC
          · left; simp [hm]
        have hr' : Rot f.vertices (u :: l ++ w :: (m ++ C)) := by simpa using hr
        obtain ⟨f₁, f₂, g', hsp, hv2, hfin2, hm2, hi', hfinals⟩ :=
          splitFace_spec hi hf hfin hr' n h1 h2
        rw [hsp]
        dsimp only
        have hrot : Rot f₂.vertices
            (w :: m ++ (C ++ u :: upt g.countVertices (g.countVertices + n))) := by
          rw [hv2]
          simpa using Rot.refl (w :: (m ++ C) ++ u :: upt g.countVertices (g.countVertices + n))
        have e : C.length + 1 + n + (some w :: vos).length =
            (C ++ u :: upt g.countVertices (g.countVertices + n)).length + 1 + 0 + vos.length := by
          simp only [List.length_cons, List.length_append, length_upt]; omega
        rw [e, ← hfinals]
        exact ih g' f₂ w 0 m _ hi' hm2 hfin2 hrot hT' (fun _ => rfl) (by rw [← e]; exact htot)

/-! ### The index lists of the enumerator -/

theorem le_getLastD_of_pairwise {l : List Nat} (h : l.Pairwise (· ≤ ·)) :
    ∀ a ∈ l, a ≤ l.getLastD 0 := by
  rcases snoc_cases l with rfl | ⟨l0, y, rfl⟩
  · intro a ha; cases ha
  · intro a ha
    have e : (l0 ++ [y]).getLastD 0 = y := by simp
    rw [e]
    rcases List.mem_append.1 ha with h1 | h1
    · exact (List.pairwise_append.1 h).2.2 a h1 y (by simp)
    · simp at h1; omega

theorem enumIter_spec (nmax : Nat) : ∀ (k : Nat) (is : List Nat),
    is ∈ iter (enumAppend nmax) k (enumBase nmax) →
    is.length = k + 1 ∧ is.Pairwise (· ≤ ·) ∧ ∀ x ∈ is, x ≤ nmax := by
  intro k
  induction k with
  | zero =>
    intro is h
    simp only [iter, enumBase, List.mem_map, List.mem_range] at h
    obtain ⟨i, hi, rfl⟩ := h
    refine ⟨rfl, by simp, fun x hx => ?_⟩
    simp at hx
    omega
  | succ k ih =>
    intro is h
    simp only [iter, enumAppend, List.mem_flatMap, List.mem_map] at h
    obtain ⟨is0, h0, n, hn, rfl⟩ := h
    obtain ⟨hl, hp, hb⟩ := ih is0 h0
    have hlast := le_getLastD_of_pairwise hp
    have hne : is0 ≠ [] := by intro e; rw [e] at hl; simp at hl
    have hlb : is0.getLastD 0 ≤ nmax := by
      rcases snoc_cases is0 with e | ⟨l0, y, rfl⟩
      · exact absurd e hne
      · have e : (l0 ++ [y]).getLastD 0 = y := by simp
        rw [e]
        exact hb y (by simp)
    simp only [upt, List.mem_range'_1] at hn
    refine ⟨by simp [hl], ?_, ?_⟩
    · refine List.pairwise_append.2 ⟨hp, by simp, fun a ha b hb' => ?_⟩
      simp at hb'
      have := hlast a ha
      omega
    · intro x hx
      rcases List.mem_append.1 hx with h1 | h1
      · exact hb x h1
      · simp at h1; omega

theorem enumerator_spec {inner outer : Nat} {is : List Nat} (h3 : 3 ≤ inner)
    (h : is ∈ enumerator inner outer) :
    ∃ mid, is = 0 :: mid ++ [outer - 1] ∧ mid.length = inner - 2 ∧ mid.Pairwise (· ≤ ·) ∧
      ∀ x ∈ mid, x ≤ outer - 2 := by
  unfold enumerator at h
  obtain ⟨mid, hm, rfl⟩ := List.mem_map.1 h
  obtain ⟨hl, hp, hb⟩ := enumIter_spec _ _ _ hm
  exact ⟨mid, by simp, by omega, hp, hb⟩

/-! ### From indices to vertices -/

theorem getD_eq {r : List Nat} {k : Nat} (h : k < r.length) : r.getD k 0 = r[k] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem decomp2 (r : List Nat) (k : Nat) (h : k + 1 < r.length) :
    r = r.take k ++ r.getD k 0 :: r.getD (k + 1) 0 :: r.drop (k + 2) := by
  have h0 : k < r.length := by omega
  rw [getD_eq h0, getD_eq h, ← List.drop_eq_getElem_cons h, ← List.drop_eq_getElem_cons h0,
    List.take_append_drop]

theorem nextVertices_eq {f : Face} (hn : f.vertices.Nodup) {r : List Nat}
    (hr : Rot f.vertices r) : ∀ k, k < r.length →
    nextVertices f k (r.getD 0 0) = r.getD k 0 := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have e : nextVertices f (k + 1) (r.getD 0 0) = nextVertex f (nextVertices f k (r.getD 0 0)) :=
      rfl
    rw [e, ih (by omega)]
    have hd := decomp2 r k hk
    have hrot : Rot f.vertices (r.getD k 0 :: r.getD (k + 1) 0 :: (r.drop (k + 2) ++ r.take k)) := by
      refine hr.trans ?_
      have := rot_append (r.take k) (r.getD k 0 :: r.getD (k + 1) 0 :: r.drop (k + 2))
      rw [← hd] at this
      simpa using this
    exact nextVertex_of_rot hn hrot

theorem getD_ne {r : List Nat} (hn : r.Nodup) {i j : Nat} (hij : i < j) (hj : j < r.length) :
    r.getD i 0 ≠ r.getD j 0 := by
  rw [getD_eq (by omega), getD_eq hj]
  exact (List.pairwise_iff_getElem.1 hn) i j (by omega) hj hij

theorem drop_split (r : List Nat) {i j : Nat} (hij : i < j) (hj : j < r.length) :
    r.drop (i + 1) = (r.drop (i + 1)).take (j - i - 1) ++ r.getD j 0 :: r.drop (j + 1) := by
  have h := (List.take_append_drop (j - i - 1) (r.drop (i + 1))).symm
  have e : (r.drop (i + 1)).drop (j - i - 1) = r.drop j := by
    rw [List.drop_drop]
    congr 1
    omega
  rw [e, List.drop_eq_getElem_cons hj, ← getD_eq hj] at h
  exact h

theorem targets_hideDups (r : List Nat) (hn : r.Nodup) : ∀ (mid : List Nat) (i : Nat),
    i + 1 < r.length → (i :: mid).Pairwise (· ≤ ·) → (∀ x ∈ mid, x + 1 < r.length) →
    Targets (r.drop (i + 1))
        (hideDupsRec (r.getD i 0) ((mid ++ [r.length - 1]).map (fun k => r.getD k 0))) ∧
      (hideDupsRec (r.getD i 0) ((mid ++ [r.length - 1]).map (fun k => r.getD k 0))).length =
        mid.length + 1 := by
  intro mid
  induction mid with
  | nil =>
    intro i hi _ _
    have hne := getD_ne hn (i := i) (j := r.length - 1) (by omega) (by omega)
    simp only [List.nil_append, List.map_cons, List.map_nil, hideDupsRec, hne, ite_false,
      List.length_cons, List.length_nil, Targets]
    refine ⟨⟨_, _, drop_split r (i := i) (j := r.length - 1) (by omega) (by omega), ?_⟩, trivial⟩
    have : r.length - 1 + 1 = r.length := by omega
    rw [this]
    simp
  | cons j mid ih =>
    intro i hi hp hb
    have hij : i ≤ j := (List.pairwise_cons.1 hp).1 j List.mem_cons_self
    have hp' : (j :: mid).Pairwise (· ≤ ·) := (List.pairwise_cons.1 hp).2
    have hj : j + 1 < r.length := hb j List.mem_cons_self
    have hb' : ∀ x ∈ mid, x + 1 < r.length := fun x hx => hb x (List.mem_cons_of_mem _ hx)
    obtain ⟨hT, hlen⟩ := ih j hj hp' hb'
    simp only [List.cons_append, List.map_cons, hideDupsRec]
    by_cases e : i = j
    · subst e
      simp only [ite_true, Targets, List.length_cons]
      refine ⟨⟨?_, hT⟩, by rw [hlen]⟩
      intro h0
      rw [h0] at hlen
      simp at hlen
    · have hne := getD_ne hn (i := i) (j := j) (by omega) (by omega)
      simp only [hne, ite_false, Targets, List.length_cons]
      exact ⟨⟨_, _, drop_split r (i := i) (j := j) (by omega) (by omega), hT⟩, by rw [hlen]⟩

/-! ### One step -/

theorem generatePolygon_spec {g : Graph} (hi : Inv g) {f : Face} (hf : f ∈ g.faces)
    (hfin : f.final = false) {v : Nat} (hv : v ∈ f.vertices) {n : Nat} (h3 : 3 ≤ n) {g' : Graph}
    (h : g' ∈ generatePolygon n v f g) :
    Inv g' ∧ listSum g'.finals (fun f => squanderFace f.vertices.length) =
      listSum g.finals (fun f => squanderFace f.vertices.length) + squanderFace n := by
  obtain ⟨is, his, _, rfl⟩ := generatePolygon_cases h
  obtain ⟨hlen3, hn⟩ := hi.faces_ok f hf
  obtain ⟨r', hr⟩ := rot_of_mem hv
  have hL : (v :: r').length = f.vertices.length := hr.length_eq.symm
  have hrn : (v :: r').Nodup := hr.nodup hn
  obtain ⟨mid, rfl, hml, hmp, hmb⟩ := enumerator_spec h3 his
  have hnv : ∀ k, k < (v :: r').length → nextVertices f k v = (v :: r').getD k 0 :=
    fun k hk => nextVertices_eq hn hr k hk
  have e1 : indexToVertexList f v (0 :: mid ++ [f.vertices.length - 1]) =
      some v :: hideDupsRec ((v :: r').getD 0 0)
        ((mid ++ [(v :: r').length - 1]).map (fun k => (v :: r').getD k 0)) := by
    unfold indexToVertexList
    have e0 : nextVertices f 0 v = v := rfl
    have em : (mid ++ [f.vertices.length - 1]).map (fun k => nextVertices f k v) =
        (mid ++ [(v :: r').length - 1]).map (fun k => (v :: r').getD k 0) := by
      rw [hL]
      refine List.map_congr_left (fun k hk => hnv k ?_)
      rw [hL]
      rcases List.mem_append.1 hk with h1 | h1
      · have := hmb k h1; omega
      · simp at h1; omega
    simp only [List.cons_append, List.map_cons, e0, em, hideDups]
    rfl
  have hT := targets_hideDups (v :: r') hrn mid 0 (by rw [hL]; omega)
    (List.pairwise_cons.2 ⟨fun x _ => Nat.zero_le x, hmp⟩)
    (fun x hx => by have := hmb x hx; rw [hL]; omega)
  rw [e1]
  have e2 : ∀ X : List (Option Nat), subdivFace g f (some v :: X) = subdivFace' g f v 0 X := by
    intro X; simp [subdivFace]
  rw [e2]
  have key := subdivFace'_spec (hideDupsRec ((v :: r').getD 0 0)
      ((mid ++ [(v :: r').length - 1]).map (fun k => (v :: r').getD k 0))) g f v 0 r' [] hi hf hfin
    (by simpa using hr) hT.1 (fun _ => rfl) (by rw [hT.2]; simp; omega)
  rw [hT.2] at key
  have e3 : ([] : List Nat).length + 1 + 0 + (mid.length + 1) = n := by simp; omega
  rw [e3] at key
  exact key

theorem minimalVertex_mem {g : Graph} {f : Face} (h : f.vertices ≠ []) :
    minimalVertex g f ∈ f.vertices :=
  minimal_mem g.height f.vertices h

theorem nextPlane_spec {p : Nat} {g g' : Graph} (hi : Inv g) (h : g' ∈ nextPlane p g) :
    ∃ i, 3 ≤ i ∧ i ≤ maxGon p ∧ g.nonFinals ≠ [] ∧
      g' ∈ generatePolygon i (minimalVertex g (minimalFace g.nonFinals))
        (minimalFace g.nonFinals) g ∧
      Inv g' ∧ listSum g'.finals (fun f => squanderFace f.vertices.length) =
        listSum g.finals (fun f => squanderFace f.vertices.length) + squanderFace i := by
  obtain ⟨hne, i, h3, hle, hg⟩ := nextPlane_cases h
  have hfm := minimalFace_mem hne
  have hf := nonFinals_mem hfm
  have hv : minimalVertex g (minimalFace g.nonFinals) ∈ (minimalFace g.nonFinals).vertices := by
    apply minimalVertex_mem
    intro e
    have := (hi.faces_ok _ hf).1
    rw [e] at this
    simp at this
  exact ⟨i, h3, hle, hne, hg, generatePolygon_spec hi hf (nonFinals_final hfm) hv h3 hg⟩

/-- `inv_inv_next_plane`. -/
theorem inv_nextPlane {p : Nat} {g g' : Graph} (h : g' ∈ nextPlane p g) (hi : Inv g) : Inv g' := by
  obtain ⟨_, _, _, _, _, hi', _⟩ := nextPlane_spec hi h
  exact hi'

/-- `excess_notame`. -/
theorem excess_notame {p : Nat} {g g' : Graph} (hi : Inv g) (h : g' ∈ nextPlane p g)
    (hn : g' ∉ nextTame0 p g) : notame7 g' := by
  obtain ⟨i, h3, hle, hne, hg, _, hsum⟩ := nextPlane_spec hi h
  have hemp : g.nonFinals.isEmpty = false := by
    cases hx : g.nonFinals with
    | nil => exact absurd hx hne
    | cons _ _ => rfl
  by_cases hp : i ∈ polysizes p g
  · have hnt : g' ∉ generatePolygonTame i (minimalVertex g (minimalFace g.nonFinals))
        (minimalFace g.nonFinals) g := by
      intro hm
      apply hn
      unfold nextTame0
      simp only [hemp]
      exact List.mem_flatMap.2 ⟨i, hp, hm⟩
    rw [genPolyTame_spec] at hnt
    have hno : notame g' = true := by
      cases hx : notame g' with
      | true => rfl
      | false => exact absurd (List.mem_filter.2 ⟨hg, by simp [hx]⟩) hnt
    intro ⟨h10, h11, _⟩
    simp [notame, h10, h11] at hno
  · have hge : squanderTarget ≤ squanderLowerBound g + squanderFace i := by
      have := mt mem_polysizes.2 hp
      simp only [not_and, Nat.not_lt] at this
      exact this ⟨h3, by omega⟩
    intro ⟨_, _, h13⟩
    have hex := (GExt_nextPlane h).ExcessNotAt_le hi.len
    unfold squanderLowerBound faceSquanderLowerBound at h13 hge
    omega

/-! ### The seed -/

theorem reverse_face_edge {fA fB : Face} (hn : fA.vertices.Nodup) (h2 : 2 ≤ fA.vertices.length)
    (hB : fB.vertices = fA.vertices.reverse) (a b : Nat) : fB.Edge a b ↔ fA.Edge b a := by
  match hA : fA.vertices, h2 with
  | x :: K, h2 =>
    have hK : K ≠ [] := by intro e; rw [e] at h2; simp at h2
    have hKr : K.reverse ≠ [] := by simpa using hK
    have hnB : fB.vertices.Nodup := by
      rw [hB]; exact (List.reverse_perm _).nodup_iff.2 hn
    have hrA : Rot fA.vertices (x :: K) := by rw [hA]; exact Rot.refl _
    have hrB : Rot fB.vertices (x :: K.reverse) := by
      rw [hB, hA]
      simpa using rot_append K.reverse [x]
    rw [face_edge_iff hnB hKr hrB, face_edge_iff hn hK hrA]
    have e : x :: K.reverse ++ [x] = (x :: K ++ [x]).reverse := by simp
    rw [e]
    exact pathEdge_reverse

/-- `inv_Seed`. -/
theorem inv_Seed (p : Nat) : Inv (Seed p) := by
  have hfaces : (Seed p).faces =
      [⟨List.range (p + 3), true⟩, ⟨(List.range (p + 3)).reverse, false⟩] := rfl
  have hnr : (List.range (p + 3)).Nodup := List.nodup_range
  have hnr' : (List.range (p + 3)).reverse.Nodup := (List.reverse_perm _).nodup_iff.2 hnr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    rw [hfaces] at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨by simp, hnr⟩
    · exact ⟨by simp, hnr'⟩
  · simp [Seed, graph, maxGon]
  · intro v hv
    have hv' : v < p + 3 := hv
    simp [Seed, graph, maxGon, Graph.facesAt, List.getD_eq_getElem?_getD, hv']
  · intro f hf v hv
    rw [hfaces] at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    show v < p + 3
    rcases hf with rfl | rfl
    · simpa using hv
    · simpa using hv
  · intro a b ⟨f, hf, he⟩
    rw [hfaces] at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    have key := reverse_face_edge (fA := ⟨List.range (p + 3), true⟩)
      (fB := ⟨(List.range (p + 3)).reverse, false⟩) hnr (by simp) rfl
    rcases hf with rfl | rfl
    · exact ⟨_, by rw [hfaces]; simp, (key b a).2 he⟩
    · exact ⟨_, by rw [hfaces]; simp, (key a b).1 he⟩

end Tame
