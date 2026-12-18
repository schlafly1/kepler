/-
Sample port, stage 30 of `restricted_hypermaps_are_planegraphs_v4`: the form of the loop that one
step of the transformation adds to the family (`tame/AQ1.hl`: `next_r_not_eq_f_v0`,
`prev_r_not_eq_f_v0`, `FST_EQ_NEXT_YTRANS_v0`, `FST_EQ_PREV_ZTRANS_v0`).

The darts `l'y` and `l'z` are at different vertices, because they are on one face.  The dart of
the loop `r` after `l'y` is at the vertex of `l'y`, and the dart of `r` before `l'z` is at the
vertex of `l'z`.  So the part of `r` from the dart after `l'y` to the dart before `l'z` has at
least two darts, and the new loop is this part after the darts at the nodes of the new darts.

* `face_fst_inj`: two darts of a face at one vertex are equal;
* `new_loop_form`.
-/
import KeplerSample.LoopStep

namespace Kepler.Sample
open Set Function

section
variable {L : List (List ℕ)}

/-- Two darts of a face at one vertex are equal. -/
theorem face_fst_inj (hg : GoodList L) (hu : ∀ l ∈ L, l.Nodup) {x : ℕ × ℕ}
    (hxd : x ∈ dartsOfList L) {d d' : ℕ × ℕ} (hd : d ∈ findFace L x) (hd' : d' ∈ findFace L x)
    (h : d.1 = d'.1) : d = d' := by
  obtain ⟨l, hl, j, p, q, -, -, -, hff, -⟩ := newvertex_form hg [] hxd
  have hnd : ((findFace L x).map Prod.fst).Nodup := by
    rw [hff, map_fst_listPairs]
    exact hu l hl
  exact List.inj_on_of_nodup_map hnd hd hd' h

/-- The form of one step of the transformation, with the loop that is added to the family. -/
theorem new_loop_form (hg : GoodList L) (hn : GoodListNodes L) {N : List (List (ℕ × ℕ))}
    {r : List (ℕ × ℕ)} {x : ℕ × ℕ} (hm : MarkedList L N r x) (hnf : ¬ FinalList L r)
    (hzr : lZ L N r x ∈ r)
    (hz2 : ∀ i, 1 ≤ i → i ≤ lM L r x + 1 → lZ L N r x ≠ (fList L)^[i] x) :
    ∃ A M l s1 : List (ℕ × ℕ),
      transformList L x (N, r) =
        (Tame.replace r [[lZ L N r x] ++ (A ++ [lY L r x]) ++ l] N ++ [s1],
          [lZ L N r x] ++ (A ++ [lY L r x]) ++ l) ∧
      Tame.Rot r (lZ L N r x :: (A ++ lY L r x ::
        (nextEl r (lY L r x) :: (M ++ [prevEl r (lZ L N r x)])))) ∧
      ([lZ L N r x] ++ (A ++ [lY L r x]) ++ l).Nodup ∧ x ∈ lZ L N r x :: A ∧
      (∀ d ∈ l, d ∉ N.flatten) ∧
      (∀ k < l.length, l[k]? = some ((fList L)^[k + 1] (lY L r x))) ∧
      (fList L)^[l.length + 1] (lY L r x) = lZ L N r x ∧
      s1 = ((l.map fun d => (Tame.upt 1 (L.flatten.count d.1)).map
          fun i => (nList L)^[i] d).flatten).reverse ++
        (nextEl r (lY L r x) :: (M ++ [prevEl r (lZ L N r x)])) ∧
      nextEl r (lY L r x) = fList L (eList (lY L r x)) ∧
      lZ L N r x = fList L (eList (prevEl r (lZ L N r x))) ∧
      (lY L r x).1 ≠ (lZ L N r x).1 ∧
      Tame.between (findFace L x) (lY L r x) (lZ L N r x) = l := by
  obtain ⟨A, B, l, s1, hT, hrot, hG, hrn', hxzA, hl, hlk, hlz, hbet, -⟩ :=
    step_shape hg hm hnf hzr hz2
  obtain ⟨hres, hnorm, hrN, hxr, -, hnext, -, -, -⟩ := hm
  have hu : ∀ l ∈ L, l.Nodup := (simple_hypermap_uniq hg hn).1 hres.2.2.2.2.1
  have hrn : r.Nodup := (List.nodup_flatten.1 hnorm.1).1 r hrN
  have hloop := hnorm.2.2.2.1 r hrN
  obtain ⟨hch, hdep, -⟩ := lM_facts hrn hxr hnext hnf
  have hyx : (nextEl r)^[lM L r x + 1] x = lY L r x := hch _ (Nat.le_refl _)
  have hyn : nextEl r (lY L r x) ≠ fList L (lY L r x) := by
    have e : (nextEl r)^[lM L r x + 2] x = nextEl r ((nextEl r)^[lM L r x + 1] x) :=
      iterate_succ_apply' _ _ _
    rw [e, hyx] at hdep
    exact hdep
  have hyr : lY L r x ∈ r := hrot.mem_iff.2 (by simp)
  have hyd : lY L r x ∈ dartsOfList L := (hloop _ hyr).1
  have hxd : x ∈ dartsOfList L := (hloop x hxr).1
  obtain ⟨hFn, -, hFf, hit⟩ := face_iter hg hxd
  have hyF : lY L r x ∈ findFace L x := (hit (lM L r x + 1)).2
  have hFy : findFace L (lY L r x) = findFace L x := (hFf _ hyF).2
  have hzF : lZ L N r x ∈ findFace L x := by
    have e : lZ L N r x = (fList L)^[l.length + 1 + (lM L r x + 1)] x := by
      rw [iterate_add_apply]
      exact hlz.symm
    rw [e]
    exact (hit _).2
  have hWn := hrot.nodup hrn
  have hzy : lZ L N r x ≠ lY L r x := fun e =>
    (List.nodup_cons.1 hWn).1 (by rw [e]; simp)
  have hfne : (lY L r x).1 ≠ (lZ L N r x).1 := fun h =>
    hzy (face_fst_inj hg hu hxd hyF hzF h).symm
  -- the dart after `l'y`
  have hny : nextEl r (lY L r x) = fList L (eList (lY L r x)) := by
    rcases (hloop _ hyr).2 with h | h
    · exact absurd h hyn
    · exact h
  have hny1 : (nextEl r (lY L r x)).1 = (lY L r x).1 := by
    rw [hny, fList_fst hg (eList_mem hg hyd)]
    rfl
  -- the dart before `l'z`
  have hz1 : nextEl r (prevEl r (lZ L N r x)) = lZ L N r x :=
    nextEl_prevEl' hrn (List.ne_nil_of_mem hxr) _
  have hpr : prevEl r (lZ L N r x) ∈ r := prevEl_mem hrn hzr
  have hpd : prevEl r (lZ L N r x) ∈ dartsOfList L := (hloop _ hpr).1
  have hpz : lZ L N r x = fList L (eList (prevEl r (lZ L N r x))) := by
    have hd := (hloop _ hpr).2
    rw [hz1] at hd
    rcases hd with h | h
    · exfalso
      obtain ⟨-, hpF, hFf', hit'⟩ := face_iter hg hpd
      have hzF' : lZ L N r x ∈ findFace L (prevEl r (lZ L N r x)) := by
        have := (hit' 1).2
        rw [iterate_one, ← h] at this
        exact this
      have hFe : findFace L (prevEl r (lZ L N r x)) = findFace L x :=
        ((hFf' _ hzF').2).symm.trans (hFf _ hzF).2
      rw [hFe] at hpF
      have hwF : (fList L)^[l.length] (lY L r x) ∈ findFace L x := by
        show (fList L)^[l.length] ((fList L)^[lM L r x + 1] x) ∈ findFace L x
        rw [← iterate_add_apply]
        exact (hit _).2
      have e1 : nextEl (findFace L x) (prevEl r (lZ L N r x)) = lZ L N r x :=
        ((hFf _ hpF).1).symm.trans h.symm
      have e2 : nextEl (findFace L x) ((fList L)^[l.length] (lY L r x)) = lZ L N r x :=
        ((hFf _ hwF).1).symm.trans ((iterate_succ_apply' _ _ _).symm.trans hlz)
      have e3 := nextEl_inj hFn hpF hwF (e1.trans e2.symm)
      rcases Nat.eq_zero_or_pos l.length with h0 | h0
      · rw [h0] at e3
        have e4 : prevEl r (lZ L N r x) = lY L r x := e3
        rw [e4] at hz1
        rw [h0] at hlz
        exact hyn (hz1.trans hlz.symm)
      · have e4 : l[l.length - 1]? = some ((fList L)^[l.length] (lY L r x)) := by
          have := hlk (l.length - 1) (by omega)
          rw [show l.length - 1 + 1 = l.length by omega] at this
          exact this
        rw [← e3] at e4
        exact hl _ (List.mem_of_getElem? e4) (List.mem_flatten.2 ⟨r, hrN, hpr⟩)
    · exact h
  have hpz1 : (prevEl r (lZ L N r x)).1 = (lZ L N r x).1 := by
    have := (congrArg Prod.fst hpz).trans (fList_fst hg (eList_mem hg hpd))
    exact this.symm
  -- the new loop
  have hTs := transformList_split (L := L) (N := N) (x := x) hnf
  rw [hFy] at hTs
  have hpair := hTs.symm.trans hT
  have hsp1 : (splitNormalList L r (findFace L x) (lY L r x) (prevEl r (lZ L N r x))).1 = s1 :=
    (List.cons.inj (List.append_inj_right' (congrArg Prod.fst hpair) rfl)).1
  have hs1 := splitNormalList_fst (L := L) r (findFace L x) (lY L r x) (prevEl r (lZ L N r x))
  rw [hsp1, hz1, hbet] at hs1
  -- the part `B` of the loop
  have hn' : r.length = A.length + B.length + 2 := by
    rw [hrot.length_eq]
    simp only [List.length_cons, List.length_append]
    omega
  have hsplit : lZ L N r x :: (A ++ lY L r x :: B) = (lZ L N r x :: (A ++ [lY L r x])) ++ B := by
    simp
  have hPl : (lZ L N r x :: (A ++ [lY L r x])).length = A.length + 2 := by simp
  have hB : ∀ t < B.length, B[t]? = some ((nextEl r)^[A.length + 2 + t] (lZ L N r x)) := by
    intro t ht
    have := hG (A.length + 2 + t) (by omega)
    rw [hsplit, ← hPl, get_app] at this
    rw [hPl] at this
    exact this
  have e2 : (nextEl r)^[A.length + 1] (lZ L N r x) = lY L r x := by
    have := hG (A.length + 1) (by omega)
    have g2 : (lZ L N r x :: (A ++ lY L r x :: B))[A.length + 1]? = some (lY L r x) := by
      rw [hsplit, List.getElem?_append_left (by omega)]
      simp
    rw [g2] at this
    exact (Option.some.inj this).symm
  have ey' : (nextEl r)^[A.length + 2] (lZ L N r x) = nextEl r (lY L r x) := by
    rw [show A.length + 2 = A.length + 1 + 1 from rfl, iterate_succ_apply', e2]
  have ez' : (nextEl r)^[r.length - 1] (lZ L N r x) = prevEl r (lZ L N r x) := by
    refine nextEl_inj hrn (nextEl_iter_mem hrn hzr _) hpr ?_
    rw [hz1]
    have := nextEl_iter_len hrn hzr
    rw [show r.length = r.length - 1 + 1 by omega, iterate_succ_apply'] at this
    exact this
  cases B with
  | nil =>
    exfalso
    have hl0 : r.length = A.length + 2 := by simpa using hn'
    have := nextEl_iter_len hrn hzr
    rw [hl0, ey'] at this
    rw [this] at hny1
    exact hfne hny1.symm
  | cons b B1 =>
    have hb : b = nextEl r (lY L r x) := by
      have := hB 0 (by simp)
      rw [Nat.add_zero, ey'] at this
      exact Option.some.inj this
    rcases Tame.snoc_cases B1 with rfl | ⟨M, c, rfl⟩
    · exfalso
      have hl0 : r.length - 1 = A.length + 2 := by
        have : r.length = A.length + 1 + 2 := by simpa using hn'
        omega
      rw [hl0, ey'] at ez'
      rw [ez'] at hny1
      exact hfne (hny1.symm.trans hpz1)
    · have hc : c = prevEl r (lZ L N r x) := by
        have hlen : (b :: (M ++ [c])).length = M.length + 2 := by simp
        have := hB (M.length + 1) (by omega)
        have g : (b :: (M ++ [c]))[M.length + 1]? = some c := by simp
        rw [g, show A.length + 2 + (M.length + 1) = r.length - 1 by omega, ez'] at this
        exact Option.some.inj this
      subst hb hc
      have e : lZ L N r x :: (A ++ lY L r x ::
          (nextEl r (lY L r x) :: (M ++ [prevEl r (lZ L N r x)]))) =
          (lZ L N r x :: (A ++ [lY L r x])) ++
            (nextEl r (lY L r x) :: (M ++ [prevEl r (lZ L N r x)])) := by simp
      have e' : (nextEl r (lY L r x) :: (M ++ [prevEl r (lZ L N r x)])) ++
          (lZ L N r x :: (A ++ [lY L r x])) =
          nextEl r (lY L r x) :: (M ++ prevEl r (lZ L N r x) ::
            (lZ L N r x :: (A ++ [lY L r x]))) := by simp
      have hrot2 : Tame.Rot r (nextEl r (lY L r x) :: (M ++ prevEl r (lZ L N r x) ::
          (lZ L N r x :: (A ++ [lY L r x])))) := by
        rw [← e']
        have h := hrot
        rw [e] at h
        exact h.trans (Tame.rot_append _ _)
      rw [Tame.between_of_rot hrn hrot2] at hs1
      exact ⟨A, M, l, s1, hT, hrot, hrn', hxzA, hl, hlk, hlz, hs1, hny, hpz, hfne, hbet⟩

end

end Kepler.Sample
