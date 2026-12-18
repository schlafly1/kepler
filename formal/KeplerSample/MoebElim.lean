/-
Sample port, stage 46 of `restricted_hypermaps_are_planegraphs_v4`: a Moebius contour of a
hypermap gives a Moebius contour of a walkup, with one dart less (`hypermap/hypermap.hl`,
`is_Moebius_contour`, `lemma_eliminate_dart_ouside_Moebius_contour`,
`lemma_face_walkup_eliminate_dart_on_Moebius_contour`,
`lemma_node_walkup_eliminate_dart_on_Moebius_contour`, and the proof of `lemmaLIPYTUI`).

A Moebius contour is written `p0 :: (A ++ q :: (B ++ [pk]))`, with `n p0` in `q :: B` and
`n q = pk`: `q` is the dart of index `i` and `n p0` is the dart of index `j` of
`is_Moebius_contour`.

* a dart that is not on the contour is removed by an edge walkup (`moeb_off`);
* if `A` is not empty, its first dart `a1` or `p0` is removed: `p0` by an edge walkup if
  `p0 = n a1` (`moeb_drop_head`), `a1` by an edge walkup or by a face walkup if `a1 = f p0`
  (`moeb_drop_second`);
* if `A` is empty and `n p0 ≠ q`, the dart `q` is removed by a node walkup or by a face walkup,
  and the next dart takes its place (`moeb_drop_q`);
* if `A` is empty and `n p0 = q`, the first dart of `B` is removed by a node walkup or by a
  face walkup (`moeb_drop_b`).

What is left is a contour `p0, q, pk` with `n p0 = q` and `n q = pk` in a hypermap with three
darts.

* `adjL_mono_mem`, `adjL_cons_mono`, `adjL_remove`: lists;
* `Hypermap.cStep`: `one_step_contour`; `Hypermap.Moeb`;
* `cstep_edge`, `cstep_face`, `cstep_node`: the steps of a contour in the walkups;
* `mem_big`, `mem_tail_big`, `moeb_off`, `moeb_drop_head`, `moeb_drop_second`, `moeb_drop_q`,
  `moeb_drop_b`.
-/
import KeplerSample.ShiftWalkup
import KeplerSample.LoopCross

namespace Kepler.Sample
open Function Set

section lists
variable {γ : Type}

theorem adjL_mono_mem {R R' : γ → γ → Prop} {s : List γ}
    (h : ∀ u v, u ∈ s → v ∈ s → R u v → R' u v) (hs : AdjL R s) : AdjL R' s :=
  fun i a b ha hb => h a b (List.mem_of_getElem? ha) (List.mem_of_getElem? hb) (hs i a b ha hb)

theorem adjL_cons_mono {R R' : γ → γ → Prop} {c : γ} {T : List γ}
    (h : ∀ u v, u ∈ c :: T → v ∈ T → R u v → R' u v) (hs : AdjL R (c :: T)) :
    AdjL R' (c :: T) := by
  intro i a b ha hb
  have hb' : T[i]? = some b := by
    rw [List.getElem?_cons_succ] at hb
    exact hb
  exact h a b (List.mem_of_getElem? ha) (List.mem_of_getElem? hb') (hs i a b ha hb)

/-- A chain without one entry `x`, between `a` and `c`. -/
theorem adjL_remove {R R' : γ → γ → Prop} (Pre : List γ) (a x c : γ) (T : List γ)
    (hs : AdjL R (Pre ++ a :: x :: c :: T)) (hjoin : R' a c)
    (h1 : ∀ u v, u ∈ Pre ++ [a] → v ∈ Pre ++ [a] → R u v → R' u v)
    (h2 : ∀ u v, u ∈ c :: T → v ∈ T → R u v → R' u v) : AdjL R' (Pre ++ a :: c :: T) := by
  have e : Pre ++ a :: x :: c :: T = (Pre ++ [a]) ++ ([x] ++ (c :: T)) := by simp
  rw [e] at hs
  have e2 : Pre ++ a :: c :: T = (Pre ++ [a]) ++ (c :: T) := by simp
  rw [e2]
  refine adjL_append (adjL_mono_mem h1 (adjL_left hs))
    (adjL_cons_mono h2 (adjL_right (adjL_right hs))) ?_
  intro u v hu hv
  rw [List.getLast?_concat] at hu
  have hu' : a = u := Option.some.inj hu
  have hv' : c = v := Option.some.inj hv
  rw [← hu', ← hv']
  exact hjoin

theorem mem_tail_big {v q pk : γ} {A B : List γ} (h : v ∈ q :: B) :
    v ∈ A ++ q :: (B ++ [pk]) := by
  simp only [List.mem_cons, List.mem_append] at h ⊢
  tauto

theorem mem_big {v p0 q pk : γ} {A B : List γ} (h : v ∈ q :: B) :
    v ∈ p0 :: (A ++ q :: (B ++ [pk])) :=
  List.mem_cons_of_mem _ (mem_tail_big h)

end lists

variable {α : Type}

/-- `one_step_contour`: `b = f a` or `b` is the image of `a` by the inverse of the node map. -/
def Hypermap.cStep (H : Hypermap α) (a b : α) : Prop := b = H.faceMap a ∨ a = H.nodeMap b

/-- A Moebius contour (`is_Moebius_contour`): the contour `p0 :: (A ++ q :: (B ++ [pk]))`
without repetition, with `n p0` in `q :: B` and `n q = pk`. -/
@[reducible] def Hypermap.Moeb (H : Hypermap α) (p0 : α) (A : List α) (q : α) (B : List α)
    (pk : α) : Prop :=
  (p0 :: (A ++ q :: (B ++ [pk]))).Nodup ∧ AdjL H.cStep (p0 :: (A ++ q :: (B ++ [pk]))) ∧
    H.nodeMap p0 ∈ q :: B ∧ H.nodeMap q = pk

/-! ### The steps of a contour in the walkups -/

theorem cstep_edge (H : Hypermap α) {x u v : α} (hu : u ≠ x) (hv : v ≠ x)
    (h : H.cStep u v) : (H.edgeWalkup x).cStep u v := by
  rcases h with h | h
  · left
    show v = skipAt H.faceMap x u
    rw [skipAt_of_ne hu (fun e => hv (h.trans e))]
    exact h
  · right
    show u = skipAt H.nodeMap x v
    rw [skipAt_of_ne hv (fun e => hu (h.trans e))]
    exact h

theorem cstep_face (H : Hypermap α) {x u v : α} (hu : u ≠ x) (hv : v ≠ x)
    (hnv : H.nodeMap v ≠ x) (h : H.cStep u v) : (H.faceWalkup x).cStep u v := by
  rcases h with h | h
  · left
    have h1 : H.faceMap u ≠ x := fun e => hv (h.trans e)
    have h2 : H.nodeMap (H.faceMap u) ≠ x := by
      rw [← h]
      exact hnv
    rw [faceWalkup_face_other H hu h1 h2]
    exact h
  · right
    show u = skipAt H.nodeMap x v
    rw [skipAt_of_ne hv hnv]
    exact h

theorem cstep_node (H : Hypermap α) {x u v : α} (hu : u ≠ x) (hv : v ≠ x)
    (hvf : v ≠ H.faceMap x) (h : H.cStep u v) : (H.nodeWalkup x).cStep u v := by
  rcases h with h | h
  · left
    show v = skipAt H.faceMap x u
    rw [skipAt_of_ne hu (fun e => hv (h.trans e))]
    exact h
  · right
    have h1 : H.nodeMap v ≠ x := fun e => hu (h.trans e)
    have h2 : H.edgeMap (H.nodeMap v) ≠ x := by
      intro e
      apply hvf
      have h3 := H.nfe (H.nodeMap v)
      rw [e] at h3
      exact (H.node_permutes.2.1 h3).symm
    rw [nodeWalkup_node_other H hv h1 h2]
    exact h

/-! ### A dart that is not on the contour -/

/-- `lemma_eliminate_dart_ouside_Moebius_contour`. -/
theorem moeb_off (H : Hypermap α) {x p0 q pk : α} {A B : List α} (h : H.Moeb p0 A q B pk)
    (hx : x ∉ p0 :: (A ++ q :: (B ++ [pk]))) : (H.edgeWalkup x).Moeb p0 A q B pk := by
  obtain ⟨hnd, hadj, hmem, hq⟩ := h
  have hne : ∀ v ∈ p0 :: (A ++ q :: (B ++ [pk])), v ≠ x := fun v hv e => hx (by
    rw [← e]
    exact hv)
  have hp0 : p0 ≠ x := hne p0 (by simp)
  have hqx : q ≠ x := hne q (by simp)
  have hkx : pk ≠ x := hne pk (by simp)
  have hnp : H.nodeMap p0 ≠ x := hne _ (mem_big hmem)
  refine ⟨hnd, adjL_mono_mem (fun u v hu hv huv => cstep_edge H (hne u hu) (hne v hv) huv) hadj,
    ?_, ?_⟩
  · show skipAt H.nodeMap x p0 ∈ q :: B
    rw [skipAt_of_ne hp0 hnp]
    exact hmem
  · show skipAt H.nodeMap x q = pk
    rw [skipAt_of_ne hqx (by rw [hq]; exact hkx)]
    exact hq

/-! ### The first darts of the contour -/

/-- If `p0 = n a1`, the dart `p0` is removed by an edge walkup. -/
theorem moeb_drop_head (H : Hypermap α) {p0 a1 q pk : α} {A' B : List α}
    (h : H.Moeb p0 (a1 :: A') q B pk) (hs : p0 = H.nodeMap a1) :
    (H.edgeWalkup p0).Moeb a1 A' q B pk := by
  obtain ⟨hnd, hadj, hmem, hq⟩ := h
  have hnd' : (p0 :: a1 :: (A' ++ q :: (B ++ [pk]))).Nodup := hnd
  have hadj' : AdjL H.cStep ([p0] ++ a1 :: (A' ++ q :: (B ++ [pk]))) := hadj
  obtain ⟨hp0, hnd2⟩ := List.nodup_cons.1 hnd'
  have hne : ∀ v ∈ a1 :: (A' ++ q :: (B ++ [pk])), v ≠ p0 := fun v hv e => hp0 (by
    rw [← e]
    exact hv)
  refine ⟨hnd2, adjL_mono_mem (fun u v hu hv huv => cstep_edge H (hne u hu) (hne v hv) huv)
    (adjL_right hadj'), ?_, ?_⟩
  · show skipAt H.nodeMap p0 a1 ∈ q :: B
    rw [skipAt_of_eq (hne a1 (by simp)) hs.symm]
    exact hmem
  · show skipAt H.nodeMap p0 q = pk
    rw [skipAt_of_ne (hne q (by simp)) (by rw [hq]; exact hne pk (by simp))]
    exact hq

/-- If `a1 = f p0`, the dart `a1` is removed by an edge walkup or by a face walkup. -/
theorem moeb_drop_second (H : Hypermap α) {p0 a1 q pk : α} {A' B : List α}
    (h : H.Moeb p0 (a1 :: A') q B pk) (hs : a1 = H.faceMap p0) :
    (H.edgeWalkup a1).Moeb p0 A' q B pk ∨ (H.faceWalkup a1).Moeb p0 A' q B pk := by
  obtain ⟨hnd, hadj, hmem, hq⟩ := h
  have hni := H.node_permutes.2.1
  have hfi := H.face_permutes.2.1
  obtain ⟨c, T, hS⟩ : ∃ c T, A' ++ q :: (B ++ [pk]) = c :: T := by
    cases A' with
    | nil => exact ⟨q, B ++ [pk], rfl⟩
    | cons a A'' => exact ⟨a, A'' ++ q :: (B ++ [pk]), rfl⟩
  have hqm : q ∈ c :: T := by
    rw [← hS]
    simp
  have hkm : pk ∈ c :: T := by
    rw [← hS]
    simp
  have hnm : H.nodeMap p0 ∈ c :: T := by
    rw [← hS]
    exact mem_tail_big hmem
  have hnd' : (p0 :: a1 :: c :: T).Nodup := by
    rw [← hS]
    exact hnd
  have hadj' : AdjL H.cStep (p0 :: a1 :: c :: T) := by
    rw [← hS]
    exact hadj
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd'
  obtain ⟨⟨h01, h0c, h0T⟩, ⟨h1c, h1T⟩, hcT, hTn⟩ := hnd'
  have hne : ∀ v ∈ c :: T, v ≠ a1 := by
    intro v hv e
    rcases List.mem_cons.1 hv with h | h
    · exact h1c (e.symm.trans h)
    · exact h1T (by rw [← e]; exact h)
  have hTc : ∀ v ∈ T, v ≠ c := fun v hv e => hcT (by rw [← e]; exact hv)
  have hsub : (p0 :: c :: T).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨h0c, h0T⟩, hcT, hTn⟩
  have hcond : ∀ W : Hypermap α, W.nodeMap = skipAt H.nodeMap a1 →
      W.nodeMap p0 ∈ q :: B ∧ W.nodeMap q = pk := by
    intro W hW
    rw [hW, skipAt_of_ne h01 (hne _ hnm),
      skipAt_of_ne (hne q hqm) (by rw [hq]; exact hne pk hkm)]
    exact ⟨hmem, hq⟩
  rcases hadj' 1 a1 c rfl rfl with hF | hN
  · left
    obtain ⟨c1, c2⟩ := hcond (H.edgeWalkup a1) rfl
    refine ⟨by rw [hS]; exact hsub, ?_, c1, c2⟩
    rw [hS]
    refine adjL_remove [] p0 a1 c T hadj' ?_ ?_ ?_
    · left
      show c = skipAt H.faceMap a1 p0
      rw [skipAt_of_eq h01 hs.symm]
      exact hF
    · intro u v hu hv huv
      have hu' : u = p0 := by simpa using hu
      have hv' : v = p0 := by simpa using hv
      rw [hu', hv'] at huv ⊢
      exact cstep_edge H h01 h01 huv
    · intro u v hu hv huv
      exact cstep_edge H (hne u hu) (hne v (List.mem_cons_of_mem _ hv)) huv
  · right
    have e1 : H.edgeMap (H.nodeMap a1) = p0 := hfi ((H.fen a1).trans hs)
    have hnv : ∀ v, v ≠ c → H.nodeMap v ≠ a1 := fun v hv e => hv (hni (e.trans hN))
    obtain ⟨c1, c2⟩ := hcond (H.faceWalkup a1) rfl
    refine ⟨by rw [hS]; exact hsub, ?_, c1, c2⟩
    rw [hS]
    refine adjL_remove [] p0 a1 c T hadj' ?_ ?_ ?_
    · left
      have h1 := faceWalkup_face_pre H (x := a1) (y := c) hN.symm (hne c (by simp))
        (by rw [e1]; exact h01)
      rw [e1] at h1
      exact h1.symm
    · intro u v hu hv huv
      have hu' : u = p0 := by simpa using hu
      have hv' : v = p0 := by simpa using hv
      rw [hu', hv'] at huv ⊢
      exact cstep_face H h01 h01 (hnv p0 h0c) huv
    · intro u v hu hv huv
      exact cstep_face H (hne u hu) (hne v (List.mem_cons_of_mem _ hv)) (hnv v (hTc v hv)) huv

/-! ### The dart `q` -/

/-- If `A` is empty and `n p0 ≠ q`, the dart `q` is removed by a node walkup or by a face
walkup, and the next dart takes its place. -/
theorem moeb_drop_q (H : Hypermap α) {p0 q b1 pk : α} {B' : List α}
    (h : H.Moeb p0 [] q (b1 :: B') pk) (hne0 : H.nodeMap p0 ≠ q) :
    (H.nodeWalkup q).Moeb p0 [] b1 B' pk ∨ (H.faceWalkup q).Moeb p0 [] b1 B' pk := by
  obtain ⟨hnd, hadj, hmem, hq⟩ := h
  have hni := H.node_permutes.2.1
  have hfi := H.face_permutes.2.1
  have hnd' : (p0 :: q :: b1 :: (B' ++ [pk])).Nodup := hnd
  have hadj' : AdjL H.cStep (p0 :: q :: b1 :: (B' ++ [pk])) := hadj
  have hkm : pk ∈ B' ++ [pk] := by simp
  have hmem' : H.nodeMap p0 ∈ b1 :: B' := by
    rcases List.mem_cons.1 hmem with h | h
    · exact absurd h hne0
    · exact h
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd'
  obtain ⟨⟨h0q, h0b, h0T⟩, ⟨hqb, hqT⟩, hbT, hTn⟩ := hnd'
  have hne : ∀ v ∈ b1 :: (B' ++ [pk]), v ≠ q := by
    intro v hv e
    rcases List.mem_cons.1 hv with h | h
    · exact hqb (e.symm.trans h)
    · exact hqT (by rw [← e]; exact h)
  have hTb : ∀ v ∈ B' ++ [pk], v ≠ b1 := fun v hv e => hbT (by rw [← e]; exact hv)
  have hsub : (p0 :: b1 :: (B' ++ [pk])).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨h0b, h0T⟩, hbT, hTn⟩
  have hkq : pk ≠ q := hne pk (List.mem_cons_of_mem _ hkm)
  have hbq : b1 ≠ q := fun e => hqb e.symm
  have hF1 : q = H.faceMap p0 := by
    rcases hadj' 0 p0 q rfl rfl with h | h
    · exact h
    · exfalso
      rw [hq] at h
      exact h0T (by rw [h]; exact hkm)
  rcases hadj' 1 q b1 rfl rfl with hF | hN
  · left
    refine ⟨hsub, ?_, ?_, ?_⟩
    · refine adjL_remove [] p0 q b1 (B' ++ [pk]) hadj' ?_ ?_ ?_
      · left
        show b1 = skipAt H.faceMap q p0
        rw [skipAt_of_eq h0q hF1.symm]
        exact hF
      · intro u v hu hv huv
        have hu' : u = p0 := by simpa using hu
        have hv' : v = p0 := by simpa using hv
        rw [hu', hv'] at huv ⊢
        exact cstep_node H h0q h0q (by rw [← hF]; exact h0b) huv
      · intro u v hu hv huv
        exact cstep_node H (hne u hu) (hne v (List.mem_cons_of_mem _ hv))
          (by rw [← hF]; exact hTb v hv) huv
    · have h3 : H.edgeMap (H.nodeMap p0) ≠ q := by
        intro e
        have h4 := H.fen p0
        rw [e] at h4
        exact h0b (h4.symm.trans hF.symm)
      show (H.nodeWalkup q).nodeMap p0 ∈ b1 :: B'
      rw [nodeWalkup_node_other H h0q hne0 h3]
      exact hmem'
    · show (H.nodeWalkup q).nodeMap b1 = pk
      rw [hF, nodeWalkup_node_face H (by rw [hq]; exact hkq) (by rw [← hF]; exact hbq)]
      exact hq
  · right
    have e1 : H.edgeMap (H.nodeMap q) = p0 := hfi ((H.fen q).trans hF1)
    have hnv : ∀ v, v ≠ b1 → H.nodeMap v ≠ q := fun v hv e => hv (hni (e.trans hN))
    refine ⟨hsub, ?_, ?_, ?_⟩
    · refine adjL_remove [] p0 q b1 (B' ++ [pk]) hadj' ?_ ?_ ?_
      · left
        have h1 := faceWalkup_face_pre H (x := q) (y := b1) hN.symm hbq
          (by rw [e1]; exact h0q)
        rw [e1] at h1
        exact h1.symm
      · intro u v hu hv huv
        have hu' : u = p0 := by simpa using hu
        have hv' : v = p0 := by simpa using hv
        rw [hu', hv'] at huv ⊢
        exact cstep_face H h0q h0q (hnv p0 h0b) huv
      · intro u v hu hv huv
        exact cstep_face H (hne u hu) (hne v (List.mem_cons_of_mem _ hv))
          (hnv v (hTb v hv)) huv
    · show skipAt H.nodeMap q p0 ∈ b1 :: B'
      rw [skipAt_of_ne h0q hne0]
      exact hmem'
    · show skipAt H.nodeMap q b1 = pk
      rw [skipAt_of_eq hbq hN.symm]
      exact hq

/-! ### The darts after `q` -/

/-- If `A` is empty and `n p0 = q`, the first dart of `B` is removed by a node walkup or by a
face walkup. -/
theorem moeb_drop_b (H : Hypermap α) {p0 q b1 pk : α} {B' : List α}
    (h : H.Moeb p0 [] q (b1 :: B') pk) (heq : H.nodeMap p0 = q) :
    (H.nodeWalkup b1).Moeb p0 [] q B' pk ∨ (H.faceWalkup b1).Moeb p0 [] q B' pk := by
  obtain ⟨hnd, hadj, -, hq⟩ := h
  have hni := H.node_permutes.2.1
  have hfi := H.face_permutes.2.1
  obtain ⟨c, T, hS⟩ : ∃ c T, B' ++ [pk] = c :: T := by
    cases B' with
    | nil => exact ⟨pk, [], rfl⟩
    | cons b B'' => exact ⟨b, B'' ++ [pk], rfl⟩
  have hkm : pk ∈ c :: T := by
    rw [← hS]
    simp
  have hnd' : (p0 :: q :: b1 :: c :: T).Nodup := by
    rw [← hS]
    exact hnd
  have hadj' : AdjL H.cStep (p0 :: q :: b1 :: c :: T) := by
    rw [← hS]
    exact hadj
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd'
  obtain ⟨⟨h0q, h0b, h0c, h0T⟩, ⟨hqb, hqc, hqT⟩, ⟨hbc, hbT⟩, hcT, hTn⟩ := hnd'
  have hne : ∀ v ∈ c :: T, v ≠ b1 := by
    intro v hv e
    rcases List.mem_cons.1 hv with h | h
    · exact hbc (e.symm.trans h)
    · exact hbT (by rw [← e]; exact h)
  have hTc : ∀ v ∈ T, v ≠ c := fun v hv e => hcT (by rw [← e]; exact hv)
  have hsub : (p0 :: q :: c :: T).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨h0q, h0c, h0T⟩, ⟨hqc, hqT⟩, hcT, hTn⟩
  have hkb : pk ≠ b1 := hne pk hkm
  have hcb : c ≠ b1 := fun e => hbc e.symm
  have hpre : ∀ u, u ∈ [p0] ++ [q] → u ≠ b1 ∧ u ≠ c := by
    intro u hu
    have hu' : u = p0 ∨ u = q := by simpa using hu
    rcases hu' with h | h
    · rw [h]
      exact ⟨h0b, h0c⟩
    · rw [h]
      exact ⟨hqb, hqc⟩
  have step1 := hadj' 1 q b1 rfl rfl
  rcases hadj' 2 b1 c rfl rfl with hF | hN
  · left
    refine ⟨by rw [hS]; exact hsub, ?_, ?_, ?_⟩
    · rw [hS]
      refine adjL_remove [p0] q b1 c T hadj' ?_ ?_ ?_
      · rcases step1 with h1 | h1
        · left
          show c = skipAt H.faceMap b1 q
          rw [skipAt_of_eq hqb h1.symm]
          exact hF
        · right
          show q = (H.nodeWalkup b1).nodeMap c
          rw [hF, nodeWalkup_node_face H (by rw [← h1]; exact hqb) (by rw [← hF]; exact hcb)]
          exact h1
      · intro u v hu hv huv
        exact cstep_node H (hpre u hu).1 (hpre v hv).1 (by rw [← hF]; exact (hpre v hv).2) huv
      · intro u v hu hv huv
        exact cstep_node H (hne u hu) (hne v (List.mem_cons_of_mem _ hv))
          (by rw [← hF]; exact hTc v hv) huv
    · have h3 : H.edgeMap (H.nodeMap p0) ≠ b1 := by
        rw [heq]
        intro e
        have h4 := H.nfe q
        rw [e, ← hF] at h4
        exact h0c (hni (heq.trans h4.symm))
      show (H.nodeWalkup b1).nodeMap p0 ∈ q :: B'
      rw [nodeWalkup_node_other H h0b (by rw [heq]; exact hqb) h3, heq]
      simp
    · have h3 : H.edgeMap (H.nodeMap q) ≠ b1 := by
        rw [hq]
        intro e
        have h4 := H.nfe pk
        rw [e, ← hF] at h4
        exact hqc (hni (hq.trans h4.symm))
      show (H.nodeWalkup b1).nodeMap q = pk
      rw [nodeWalkup_node_other H hqb (by rw [hq]; exact hkb) h3]
      exact hq
  · right
    have hnv : ∀ v, v ≠ c → H.nodeMap v ≠ b1 := fun v hv e => hv (hni (e.trans hN))
    refine ⟨by rw [hS]; exact hsub, ?_, ?_, ?_⟩
    · rw [hS]
      refine adjL_remove [p0] q b1 c T hadj' ?_ ?_ ?_
      · rcases step1 with h1 | h1
        · left
          have e1 : H.edgeMap (H.nodeMap b1) = q := hfi ((H.fen b1).trans h1)
          have h2 := faceWalkup_face_pre H (x := b1) (y := c) hN.symm hcb
            (by rw [e1]; exact hqb)
          rw [e1] at h2
          exact h2.symm
        · right
          show q = skipAt H.nodeMap b1 c
          rw [skipAt_of_eq hcb hN.symm]
          exact h1
      · intro u v hu hv huv
        exact cstep_face H (hpre u hu).1 (hpre v hv).1 (hnv v (hpre v hv).2) huv
      · intro u v hu hv huv
        exact cstep_face H (hne u hu) (hne v (List.mem_cons_of_mem _ hv))
          (hnv v (hTc v hv)) huv
    · show skipAt H.nodeMap b1 p0 ∈ q :: B'
      rw [skipAt_of_ne h0b (by rw [heq]; exact hqb), heq]
      simp
    · show skipAt H.nodeMap b1 q = pk
      rw [skipAt_of_ne hqb (by rw [hq]; exact hkb)]
      exact hq

end Kepler.Sample
