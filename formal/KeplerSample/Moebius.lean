/-
Sample port, stage 41 of `restricted_hypermaps_are_planegraphs_v4`: the second part of
`lemmaILTXRQD` (`hypermap/hypermap.hl`) from the statement that a planar hypermap has no Moebius
contour (`lemmaLIPYTUI`).

An injective contour that leaves a loop at `a` by the face map and that comes back to the loop
at `v` by the inverse of the node map, without other darts of the loop, is joined to the loop:
the loop, from the dart after `a` to `a`, and then the contour without its two ends, is a Moebius
contour.

* `n_nu`: the node map after its inverse;
* `rot_adj`: the consecutive darts of a rotation of a loop;
* `MoebiusList`: `is_Moebius_contour` for the hypermap of a list;
* `NoMoebius`: `lemmaLIPYTUI` for the hypermap of a list.  Not proved here;
* `loopcross`: `LoopCross` from `NoMoebius`;
* `reduction_AG`.
-/
import KeplerSample.LoopCross

namespace Kepler.Sample
open Set Function

variable {L : List (List ℕ)}

/-- The node map after its inverse. -/
theorem n_nu (hg : GoodList L) {d : ℕ × ℕ} (hd : d ∈ dartsOfList L) :
    nList L (fList L (eList d)) = d := by
  have h1 : fList L (eList d) ∈ dartsOfList L := fList_mem hg (eList_mem hg hd)
  have h2 : nList L (fList L (eList d)) ∈ dartsOfList L := (nList_iter hg h1 1).1
  exact nu_inj hg h2 hd (fe_nList hg h1)

/-- The consecutive darts of a rotation of a loop. -/
theorem rot_adj {s s' : List (ℕ × ℕ)} (hs : s.Nodup) (hs' : s'.Nodup) (hl : LoopList L s)
    (hrot : Tame.Rot s s') (hmem : ∀ x ∈ s', x ∈ s) : AdjL (OneStepList L) s' := by
  intro i x y hx hy
  have hi : i + 1 < s'.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hy
    cases hy
  have hxs : x ∈ s := hmem x (List.mem_of_getElem? hx)
  have e : nextEl s' x = y :=
    nextEl_of hs' (i := i) (by omega) hx (by rw [Nat.mod_eq_of_lt hi]; exact hy)
  rw [← e, nextEl_rot hs hrot hxs]
  exact (hl x hxs).2

/-- `is_Moebius_contour` for the hypermap of a list: a contour without repetition, with indices
`0 < i ≤ j` before the last index, such that the dart of index `j` is the image by the node map
of the first dart and the last dart is the image by the node map of the dart of index `i`. -/
def MoebiusList (L : List (List ℕ)) (g : List (ℕ × ℕ)) : Prop :=
  ContourList L g ∧ g.Nodup ∧ ∃ (i j : ℕ) (x y : ℕ × ℕ), 0 < i ∧ i ≤ j ∧ j + 1 < g.length ∧
    g[0]? = some x ∧ g[i]? = some y ∧ g[j]? = some (nList L x) ∧
    g.getLast? = some (nList L y)

/-- `lemmaLIPYTUI` for the hypermap of a list: a planar hypermap has no Moebius contour.  Not
proved here. -/
def NoMoebius (L : List (List ℕ)) : Prop :=
  (hypermapOfList L).Planar → ∀ g : List (ℕ × ℕ), ¬ MoebiusList L g

/-- `LoopCross` from `NoMoebius`. -/
theorem loopcross (hg : GoodList L) (hm : NoMoebius L) : LoopCross L := by
  intro hpl s a K u v hsn hloop hGn hGc has hvs hKs hhead hv
  obtain ⟨P, Q, rfl⟩ := List.append_of_mem has
  obtain ⟨s', hs'⟩ : ∃ s', s' = Q ++ (P ++ [a]) := ⟨_, rfl⟩
  have hrot : Tame.Rot (P ++ a :: Q) s' := ⟨P ++ [a], Q, by simp, hs'⟩
  have hmem : ∀ x, x ∈ s' ↔ x ∈ P ++ a :: Q := by
    intro x
    rw [hs']
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    tauto
  have hs'n : s'.Nodup := by
    have h1 : ((P ++ [a]) ++ Q).Nodup := by
      rw [List.append_assoc]
      exact hsn
    rw [hs']
    exact (List.perm_append_comm.nodup_iff).1 h1
  have hlen : s'.length = Q.length + P.length + 1 := by
    rw [hs']
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have hadj : AdjL (OneStepList L) s' :=
    rot_adj hsn hs'n hloop hrot fun x hx => (hmem x).1 hx
  -- the contour without its ends
  have hGadj := contour_adj hGc
  have hKadj : AdjL (OneStepList L) (K ++ [u]) := by
    have e : a :: (K ++ [u, v]) = [a] ++ ((K ++ [u]) ++ [v]) := by simp
    rw [e] at hGadj
    exact adjL_left (adjL_right hGadj)
  have hKn : (K ++ [u]).Nodup := by
    have e : a :: (K ++ [u, v]) = [a] ++ ((K ++ [u]) ++ [v]) := by simp
    rw [e] at hGn
    exact List.Nodup.of_append_left (List.Nodup.of_append_right hGn)
  have hlast : s'[Q.length + P.length]? = some a := by
    rw [hs', ← List.append_assoc,
      show Q.length + P.length = (Q ++ P).length + 0 by simp, get_app]
    rfl
  obtain ⟨h0, hh0⟩ : ∃ h0, s'[0]? = some h0 :=
    ⟨s'[0]'(by omega), List.getElem?_eq_getElem (by omega)⟩
  have hh0s : h0 ∈ P ++ a :: Q := (hmem h0).1 (List.mem_of_getElem? hh0)
  have hfa : fList L a ∈ K ++ [u] := List.mem_of_mem_head? hhead
  have had : a ∈ dartsOfList L := (hloop a has).1
  have hud : u ∈ dartsOfList L := hGc.1 u (by simp)
  -- the dart after `a` in the loop
  have hnext : nextEl s' a = h0 :=
    nextEl_of hs'n (i := Q.length + P.length) (by omega) hlast (by
      rw [hlen, Nat.mod_self]
      exact hh0)
  have hstep : OneStepList L a h0 := by
    rw [← hnext, nextEl_rot hsn hrot has]
    exact (hloop a has).2
  have hh0a : h0 = fList L (eList a) := by
    rcases hstep with h | h
    · rw [h] at hh0s
      exact absurd hh0s (hKs _ hfa)
    · exact h
  obtain ⟨i, hi, hiv⟩ := List.getElem_of_mem ((hmem v).2 hvs)
  have hi0 : 0 < i := by
    rcases Nat.eq_zero_or_pos i with h | h
    · exfalso
      have e1 : s'[i]? = some v := by
        rw [List.getElem?_eq_getElem hi, hiv]
      rw [h, hh0] at e1
      have e2 : h0 = v := Option.some.inj e1
      have e3 : a = u := nu_inj hg had hud (hh0a.symm.trans (e2.trans hv))
      exact hKs u (by simp) (e3 ▸ has)
    · exact h
  refine hm hpl (s' ++ (K ++ [u])) ⟨adj_contour ?_ (adjL_append hadj hKadj ?_), ?_,
    i, Q.length + P.length, h0, v, hi0, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.1 hx with h | h
    · exact (hloop x ((hmem x).1 h)).1
    · exact hGc.1 x (by
        rcases List.mem_append.1 h with h' | h'
        · simp [h']
        · simp [List.mem_singleton.1 h'])
  · intro x y hx hy
    have hx' : s'.getLast? = some a := by
      rw [hs', ← List.append_assoc, List.getLast?_concat]
    have ex : a = x := Option.some.inj (hx'.symm.trans hx)
    have ey : fList L a = y := Option.some.inj (hhead.symm.trans hy)
    rw [← ex, ← ey]
    exact Or.inl rfl
  · exact List.Nodup.append hs'n hKn fun x hx1 hx2 => hKs x hx2 ((hmem x).1 hx1)
  · rw [List.length_append, List.length_append, hlen]
    simp
  · rw [List.getElem?_append_left (by omega)]
    exact hh0
  · rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi, hiv]
  · rw [List.getElem?_append_left (by omega), hlast, hh0a, n_nu hg had]
  · rw [← List.append_assoc, List.getLast?_concat, hv, n_nu hg hud]

/-- `restricted_hypermaps_are_planegraphs_v4` from `NoMoebius` for good lists. -/
theorem reduction_AG (h : ∀ L : List (List ℕ), GoodList L → GoodListNodes L → NoMoebius L) :
    RestrictedHypermapsArePlanegraphs :=
  reduction_AF fun L hg hn => loopcross hg (h L hg hn)

end Kepler.Sample
