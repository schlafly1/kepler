/-
Sample port, stage 40 of `restricted_hypermaps_are_planegraphs_v4`: `lemmaLoopSeparation` from
the second part of `lemmaILTXRQD` (`hypermap/hypermap.hl`, the proof of `lemmaICJHAOQ`).

A contour that leaves a loop by the face map, that does not meet the loop again, and that ends at
a node of the loop is made into an injective contour (`lemmaQZTPGJV`), cut at its first dart at
that node, and continued around the node up to the first dart of the loop.  The result is an
injective contour that leaves the loop by the face map and that comes back to the loop by the
inverse of the node map, without other darts of the loop.  The statement that there is no such
contour in a planar hypermap is `LoopCross`; it is not proved here.

* `adjL_left`, `adjL_right`, `adjL_join`, `adjL_single`, `adjL_mono`, `adj_nodup`, `first_split`,
  `orb`, `orb_get`, `orb_mem`, `orb_succ`, `orb_adj`, `orb_head`: lists;
* `contour_adj`, `adj_contour`;
* `nu_iter`, `nu_inj`, `nu_iter_inj`, `nu_n`: the inverse of the node map;
* `LoopCross`: the second part of `lemmaILTXRQD` for the hypermap of a list.  Not proved here;
* `loopsep`: `LoopSep` from `LoopCross`;
* `reduction_AF`.
-/
import KeplerSample.ZLoop

namespace Kepler.Sample
open Set Function

section generic
variable {γ : Type}

theorem adjL_left {R : γ → γ → Prop} {Y Z : List γ} (h : AdjL R (Y ++ Z)) : AdjL R Y := by
  intro i a b ha hb
  have hi : i + 1 < Y.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hb
    cases hb
  exact h i a b (by rw [List.getElem?_append_left (by omega)]; exact ha)
    (by rw [List.getElem?_append_left hi]; exact hb)

theorem adjL_right {R : γ → γ → Prop} {Y Z : List γ} (h : AdjL R (Y ++ Z)) : AdjL R Z := by
  intro i a b ha hb
  refine h (Y.length + i) a b ?_ ?_
  · rw [get_app]
    exact ha
  · rw [show Y.length + i + 1 = Y.length + (i + 1) by omega, get_app]
    exact hb

theorem adjL_join {R : γ → γ → Prop} {Y Z : List γ} (h : AdjL R (Y ++ Z)) :
    ∀ a b, Y.getLast? = some a → Z.head? = some b → R a b := by
  intro a b ha hb
  have hne : Y ≠ [] := by
    rintro rfl
    cases ha
  have hpos := List.length_pos_iff.2 hne
  refine h (Y.length - 1) a b ?_ ?_
  · rw [List.getElem?_append_left (by omega), ← List.getLast?_eq_getElem?]
    exact ha
  · rw [show Y.length - 1 + 1 = Y.length + 0 by omega, get_app, ← List.head?_eq_getElem?]
    exact hb

theorem adjL_single (R : γ → γ → Prop) (a : γ) : AdjL R [a] := by
  intro i x y _ hy
  simp at hy

theorem adjL_mono {R R' : γ → γ → Prop} (h : ∀ a b, R a b → R' a b) {s : List γ}
    (hs : AdjL R s) : AdjL R' s :=
  fun i a b ha hb => h a b (hs i a b ha hb)

/-- A chain from `u` to `v` has a chain from `u` to `v` without repetition. -/
theorem adj_nodup {R : γ → γ → Prop} : ∀ (s : List γ) (u v : γ), AdjL R s →
    s.head? = some u → s.getLast? = some v →
    ∃ p, AdjL R p ∧ p.Nodup ∧ p.head? = some u ∧ p.getLast? = some v ∧ ∀ d ∈ p, d ∈ s := by
  intro s
  induction s with
  | nil =>
    intro u v _ h
    cases h
  | cons a t ih =>
    intro u v hadj hh hl
    cases t with
    | nil => exact ⟨[a], adjL_single R a, List.nodup_singleton a, hh, hl, fun d hd => hd⟩
    | cons b t' =>
      have hadj' : AdjL R (b :: t') := adjL_right (Y := [a]) hadj
      rw [List.getLast?_cons_cons] at hl
      obtain ⟨p, hp, hpn, hph, hpl, hpm⟩ := ih b v hadj' rfl hl
      by_cases hap : a ∈ p
      · obtain ⟨A, B, rfl⟩ := List.append_of_mem hap
        refine ⟨a :: B, adjL_right hp, List.Nodup.of_append_right hpn, hh, ?_, fun d hd => ?_⟩
        · rw [← hpl, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        · rcases List.mem_cons.1 hd with rfl | h
          · exact List.mem_cons.2 (Or.inl rfl)
          · exact List.mem_cons_of_mem _
              (hpm d (List.mem_append_right _ (List.mem_cons_of_mem _ h)))
      · obtain ⟨p', rfl⟩ : ∃ p', p = b :: p' := by
          cases p with
          | nil => cases hph
          | cons c p' => exact ⟨p', by rw [Option.some.inj hph]⟩
        refine ⟨a :: b :: p', adjL_append (Y := [a]) (adjL_single R a) hp ?_,
          List.nodup_cons.2 ⟨hap, hpn⟩, hh, ?_, fun d hd => ?_⟩
        · intro x y hx hy
          have hx' : a = x := Option.some.inj hx
          have hy' : b = y := Option.some.inj hy
          rw [← hx', ← hy']
          exact hadj 0 a b rfl rfl
        · rw [List.getLast?_cons_cons]
          exact hpl
        · rcases List.mem_cons.1 hd with rfl | h
          · exact List.mem_cons.2 (Or.inl rfl)
          · exact List.mem_cons_of_mem _ (hpm d h)

/-- The first entry of a list with a property. -/
theorem first_split (P : γ → Prop) : ∀ p : List γ, (∃ d ∈ p, P d) →
    ∃ P1 q P2, p = P1 ++ q :: P2 ∧ P q ∧ ∀ d ∈ P1, ¬ P d := by
  intro p
  induction p with
  | nil =>
    rintro ⟨d, hd, -⟩
    cases hd
  | cons a t ih =>
    rintro ⟨d, hd, hPd⟩
    by_cases ha : P a
    · exact ⟨[], a, t, rfl, ha, fun d hd => by cases hd⟩
    · rcases List.mem_cons.1 hd with rfl | h
      · exact absurd hPd ha
      · obtain ⟨P1, q, P2, e, hq, h1⟩ := ih ⟨d, h, hPd⟩
        refine ⟨a :: P1, q, P2, by rw [e]; rfl, hq, fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | h'
        · exact ha
        · exact h1 x h'

/-- The list `[x, f x, ..., f^[t - 1] x]`. -/
def orb (f : γ → γ) (x : γ) (t : ℕ) : List γ := (List.range t).map fun j => f^[j] x

theorem orb_get (f : γ → γ) (x : γ) (t i : ℕ) (h : i < t) :
    (orb f x t)[i]? = some (f^[i] x) := by
  unfold orb
  rw [List.getElem?_map, List.getElem?_range h]
  rfl

theorem orb_mem {f : γ → γ} {x : γ} {t : ℕ} {d : γ} : d ∈ orb f x t ↔ ∃ j < t, f^[j] x = d := by
  unfold orb
  rw [List.mem_map]
  constructor
  · rintro ⟨j, hj, e⟩
    exact ⟨j, List.mem_range.1 hj, e⟩
  · rintro ⟨j, hj, e⟩
    exact ⟨j, List.mem_range.2 hj, e⟩

theorem orb_succ (f : γ → γ) (x : γ) (t : ℕ) : orb f x (t + 1) = orb f x t ++ [f^[t] x] := by
  unfold orb
  rw [List.range_succ, List.map_append]
  rfl

theorem orb_adj (f : γ → γ) (x : γ) (t : ℕ) : AdjL (fun a b => b = f a) (orb f x t) := by
  intro i a b ha hb
  have hi : i + 1 < t := by
    by_contra hc
    have hlen : (orb f x t).length = t := by simp [orb]
    rw [List.getElem?_eq_none (by omega)] at hb
    cases hb
  rw [orb_get f x t i (by omega)] at ha
  rw [orb_get f x t (i + 1) hi] at hb
  rw [← Option.some.inj ha, ← Option.some.inj hb]
  exact iterate_succ_apply' _ _ _

theorem orb_head (f : γ → γ) (x : γ) (t : ℕ) : (orb f x (t + 1)).head? = some x := by
  rw [List.head?_eq_getElem?, orb_get f x (t + 1) 0 (by omega)]
  rfl

end generic

section
variable {L : List (List ℕ)}

theorem contour_adj {s : List (ℕ × ℕ)} (c : ContourList L s) : AdjL (OneStepList L) s := by
  intro i a b ha hb
  have hi : i + 1 < s.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hb
    cases hb
  have := c.2 i hi
  rw [List.getElem?_eq_getElem (by omega)] at ha
  rw [List.getElem?_eq_getElem hi] at hb
  rw [← Option.some.inj ha, ← Option.some.inj hb]
  exact this

theorem adj_contour {s : List (ℕ × ℕ)} (hd : ∀ x ∈ s, x ∈ listOfDarts L)
    (h : AdjL (OneStepList L) s) : ContourList L s :=
  ⟨hd, fun i hi => h i _ _ (List.getElem?_eq_getElem (Nat.lt_of_succ_lt hi))
    (List.getElem?_eq_getElem hi)⟩

theorem nu_iter (hg : GoodList L) {q : ℕ × ℕ} (hq : q ∈ dartsOfList L) (j : ℕ) :
    (fList L ∘ eList)^[j] q ∈ dartsOfList L ∧ ((fList L ∘ eList)^[j] q).1 = q.1 := by
  induction j with
  | zero => exact ⟨hq, rfl⟩
  | succ j ih =>
    rw [iterate_succ_apply']
    exact ⟨fList_mem hg (eList_mem hg ih.1), (nfun_fst hg ih.1).trans ih.2⟩

theorem nu_inj (hg : GoodList L) {x y : ℕ × ℕ} (hx : x ∈ dartsOfList L)
    (hy : y ∈ dartsOfList L) (h : (fList L ∘ eList) x = (fList L ∘ eList) y) : x = y :=
  congrArg eList (fList_inj hg (eList_mem hg hx) (eList_mem hg hy) h)

theorem nu_iter_inj (hg : GoodList L) : ∀ (i : ℕ) {x y : ℕ × ℕ}, x ∈ dartsOfList L →
    y ∈ dartsOfList L → (fList L ∘ eList)^[i] x = (fList L ∘ eList)^[i] y → x = y := by
  intro i
  induction i with
  | zero => exact fun _ _ h => h
  | succ i ih =>
    intro x y hx hy h
    exact nu_inj hg hx hy
      (ih (fList_mem hg (eList_mem hg hx)) (fList_mem hg (eList_mem hg hy))
        ((iterate_succ_apply _ _ _).symm.trans (h.trans (iterate_succ_apply _ _ _))))

/-- The inverse of the node map. -/
theorem nu_n (hg : GoodList L) : ∀ (k : ℕ) {d : ℕ × ℕ}, d ∈ dartsOfList L →
    (fList L ∘ eList)^[k] ((nList L)^[k] d) = d := by
  intro k
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih =>
    intro d hd
    have e : (fList L ∘ eList)^[k + 1] ((nList L)^[k + 1] d) =
        (fList L ∘ eList) ((fList L ∘ eList)^[k] ((nList L)^[k] (nList L d))) :=
      by rw [iterate_succ_apply' (fList L ∘ eList) k, iterate_succ_apply (nList L) k]
    have hnd : nList L d ∈ dartsOfList L := (nList_iter hg hd 1).1
    rw [e, ih hnd]
    exact fe_nList hg hd

/-- The second part of `lemmaILTXRQD` for the hypermap of a list: in a planar hypermap, there is
no injective contour from a dart `a` of a loop to a dart `v` of the loop, without other darts of
the loop, that leaves the loop by the face map and that comes back by the inverse of the node
map.  Not proved here. -/
def LoopCross (L : List (List ℕ)) : Prop :=
  (hypermapOfList L).Planar → ∀ (s : List (ℕ × ℕ)) (a : ℕ × ℕ) (K : List (ℕ × ℕ))
    (u v : ℕ × ℕ), s.Nodup → LoopList L s → (a :: (K ++ [u, v])).Nodup →
    ContourList L (a :: (K ++ [u, v])) → a ∈ s → v ∈ s → (∀ d ∈ K ++ [u], d ∉ s) →
    (K ++ [u]).head? = some (fList L a) → v = fList L (eList u) → False

/-- `LoopSep` from `LoopCross`. -/
theorem loopsep (hg : GoodList L) (hn : GoodListNodes L) (hc : LoopCross L) : LoopSep L := by
  rintro hpl s a c hsn hloop has hconn hca ⟨d, hds, hdc⟩
  obtain ⟨p0, cp0, -, hh0, hl0, hm0⟩ := hconn
  obtain ⟨p, hpadj, hpn, hph, hpl', hpm⟩ := adj_nodup p0 _ _ (contour_adj cp0) hh0 hl0
  have hpX : ∀ x ∈ p, x ∉ s := fun x hx => hm0 x (hpm x hx)
  have hpd : ∀ x ∈ p, x ∈ dartsOfList L := fun x hx => cp0.1 x (hpm x hx)
  have hcp : c ∈ p := List.mem_of_getLast? hpl'
  obtain ⟨P1, q, P2, rfl, hq, hP1⟩ := first_split (fun x => x.1 = c.1) p ⟨c, hcp, rfl⟩
  have had : a ∈ dartsOfList L := (hloop a has).1
  have hqd : q ∈ dartsOfList L := hpd q (by simp)
  have hqs : q ∉ s := hpX q (by simp)
  have hdd : d ∈ dartsOfList L := (hloop d hds).1
  -- the darts at the node of `q`
  obtain ⟨k, hk⟩ := (node_mem_iff hg hn hdd q).2 ⟨hqd, hq.trans hdc.symm⟩
  have hex : ∃ j, (fList L ∘ eList)^[j] q ∈ s := ⟨k, by rw [← hk, nu_n hg k hdd]; exact hds⟩
  obtain ⟨t, ht, hmin⟩ : ∃ t, (fList L ∘ eList)^[t] q ∈ s ∧
      ∀ m < t, (fList L ∘ eList)^[m] q ∉ s := by
    classical
    exact ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have ht0 : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h] at ht
      exact absurd ht hqs
    · exact h
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  have horbd := nu_iter hg hqd
  -- the contour
  have hFadj : AdjL (OneStepList L) ((a :: P1) ++ (q :: P2)) := by
    have h0 : AdjL (OneStepList L) ([a] ++ (P1 ++ q :: P2)) :=
      adjL_append (adjL_single _ a) hpadj (by
        intro x y hx hy
        have hx' : a = x := Option.some.inj hx
        have hy' : fList L a = y := Option.some.inj (hph.symm.trans hy)
        rw [← hx', ← hy']
        exact Or.inl rfl)
    exact h0
  have hA1 : AdjL (OneStepList L) (a :: P1) := adjL_left hFadj
  have hJ := adjL_join hFadj
  have horb : AdjL (OneStepList L) (orb (fList L ∘ eList) q (t' + 2)) :=
    adjL_mono (fun x y h => Or.inr h) (orb_adj _ _ _)
  have hGadj : AdjL (OneStepList L) ((a :: P1) ++ orb (fList L ∘ eList) q (t' + 2)) :=
    adjL_append hA1 horb (fun x y hx hy => by
      have hyq : q = y := by
        rw [orb_head] at hy
        exact Option.some.inj hy
      exact hJ x y hx (by rw [← hyq]; rfl))
  -- no repetition
  have hPn : (a :: P1).Nodup :=
    List.nodup_cons.2 ⟨fun h => hpX a (List.mem_append_left _ h) has,
      List.Nodup.of_append_left hpn⟩
  have key : ∀ i j, i < j → j < t' + 2 →
      (fList L ∘ eList)^[i] q = (fList L ∘ eList)^[j] q → False := by
    intro i j hij hj e
    have h0 := iterate_add_apply (fList L ∘ eList) i (j - i) q
    rw [show i + (j - i) = j by omega] at h0
    have e2 := nu_iter_inj hg i hqd (horbd (j - i)).1 (e.trans h0)
    have h3 := iterate_add_apply (fList L ∘ eList) (t' + 1 - (j - i)) (j - i) q
    rw [show t' + 1 - (j - i) + (j - i) = t' + 1 by omega, ← e2] at h3
    have ht' := ht
    rw [h3] at ht'
    exact hmin (t' + 1 - (j - i)) (by omega) ht'
  have horbn : (orb (fList L ∘ eList) q (t' + 2)).Nodup := by
    unfold orb
    refine List.Nodup.map_on ?_ List.nodup_range
    intro i hi j hj e
    rw [List.mem_range] at hi hj
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact key i j h hj e
    · exact key j i h hi e.symm
  have hGn : ((a :: P1) ++ orb (fList L ∘ eList) q (t' + 2)).Nodup := by
    refine List.Nodup.append hPn horbn fun x hx1 hx2 => ?_
    obtain ⟨j, -, rfl⟩ := orb_mem.1 hx2
    have hfst := (horbd j).2.trans hq
    rcases List.mem_cons.1 hx1 with h | h
    · exact hca (hfst.symm.trans (congrArg Prod.fst h))
    · exact hP1 _ h hfst
  have eG : (a :: P1) ++ orb (fList L ∘ eList) q (t' + 2) =
      a :: ((P1 ++ orb (fList L ∘ eList) q t') ++
        [(fList L ∘ eList)^[t'] q, (fList L ∘ eList)^[t' + 1] q]) := by
    rw [orb_succ, orb_succ]
    simp
  have hGd : ∀ x ∈ (a :: P1) ++ orb (fList L ∘ eList) q (t' + 2), x ∈ dartsOfList L := by
    intro x hx
    rcases List.mem_append.1 hx with h | h
    · rcases List.mem_cons.1 h with h | h
      · rw [h]
        exact had
      · exact hpd x (List.mem_append_left _ h)
    · obtain ⟨j, -, rfl⟩ := orb_mem.1 h
      exact (horbd j).1
  rw [eG] at hGn hGadj hGd
  refine hc hpl s a (P1 ++ orb (fList L ∘ eList) q t') _ _ hsn hloop hGn
    (adj_contour hGd hGadj) has ht ?_ ?_ (iterate_succ_apply' _ _ _)
  · intro x hx
    rw [List.append_assoc, ← orb_succ] at hx
    rcases List.mem_append.1 hx with h | h
    · exact hpX x (List.mem_append_left _ h)
    · obtain ⟨j, hj, rfl⟩ := orb_mem.1 h
      exact hmin j hj
  · rw [List.append_assoc, ← orb_succ]
    cases P1 with
    | nil =>
      rw [List.nil_append, orb_head]
      exact hph
    | cons b P1' => exact hph

end

/-- `restricted_hypermaps_are_planegraphs_v4` from `LoopCross` for good lists. -/
theorem reduction_AF (h : ∀ L : List (List ℕ), GoodList L → GoodListNodes L → LoopCross L) :
    RestrictedHypermapsArePlanegraphs :=
  reduction_AE fun L hg hn => loopsep hg hn (h L hg hn)

end Kepler.Sample
