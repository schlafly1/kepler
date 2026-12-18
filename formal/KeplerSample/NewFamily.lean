/-
Sample port, stage 33 of `restricted_hypermaps_are_planegraphs_v4`: the statements `AQ1` and
`AQ5` (`tame/AQ1.hl`, `tame/AQ56.hl`).

The darts of the family after one step of the transformation are the darts of the family, the
new darts of the face of `x`, and the other darts at the nodes of the new darts.

* `replace_split`, `fam_perm`: lists;
* `q_mem'`, `mem_q`;
* `new_family_ok`: the darts of the new family are distinct, and the new family has all the
  darts at the node of each of its darts;
* `TransformHard4`: the statements `AQ8`, `AQ9`, `AQ11`, `AQ12`, `AQ13`.  Not proved here;
* `hard3_of_hard4`, `reduction_Y`.
-/
import KeplerSample.NewLoopLoop

namespace Kepler.Sample
open Set Function

section generic
variable {γ : Type} [DecidableEq γ]

theorem replace_split {r : γ} {ys : List γ} : ∀ {N : List γ}, r ∈ N →
    ∃ N1 N2, N = N1 ++ r :: N2 ∧ Tame.replace r ys N = N1 ++ ys ++ N2 := by
  intro N
  induction N with
  | nil =>
    intro h
    cases h
  | cons a t ih =>
    intro h
    by_cases e : a = r
    · subst e
      refine ⟨[], t, rfl, ?_⟩
      show (if a = a then ys ++ t else a :: Tame.replace a ys t) = [] ++ ys ++ t
      simp only [↓reduceIte]
      rfl
    · have hrt : r ∈ t := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm e
        · exact h
      obtain ⟨N1, N2, h1, h2⟩ := ih hrt
      refine ⟨a :: N1, N2, by rw [h1]; rfl, ?_⟩
      show (if a = r then ys ++ t else a :: Tame.replace r ys t) = a :: N1 ++ ys ++ N2
      simp only [e, ↓reduceIte]
      rw [h2]
      rfl

/-- The darts of the family after a loop is cut. -/
theorem fam_perm {N1 N2 : List (List γ)} {r P B l Q : List γ} (hr : r.Perm (P ++ B)) :
    ((N1 ++ [P ++ l] ++ N2 ++ [Q ++ B]).flatten).Perm ((N1 ++ r :: N2).flatten ++ (l ++ Q)) := by
  rw [List.perm_iff_count]
  intro u
  have := hr.count_eq u
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.count_append,
    List.append_nil] at this ⊢
  omega

end generic

section
variable {L : List (List ℕ)}

theorem q_mem' {l : List (ℕ × ℕ)} {x : ℕ × ℕ} (hx : x ∈ QL L l) : ∃ d ∈ l, x ∈ ndL L d := by
  unfold QL at hx
  rw [List.mem_reverse] at hx
  obtain ⟨b, hb, hxb⟩ := List.mem_flatten.1 hx
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hb
  exact ⟨d, hd, hxb⟩

theorem mem_q {l : List (ℕ × ℕ)} {d x : ℕ × ℕ} (hd : d ∈ l) (hx : x ∈ ndL L d) : x ∈ QL L l := by
  unfold QL
  exact List.mem_reverse.2 (List.mem_flatten.2 ⟨ndL L d, List.mem_map_of_mem hd, hx⟩)

/-- The darts of the family after one step of the transformation are distinct, and the family
has all the darts at the node of each of its darts. -/
theorem new_family_ok (hg : GoodList L) (hn : GoodListNodes L) {N : List (List (ℕ × ℕ))}
    {r : List (ℕ × ℕ)} {x : ℕ × ℕ} (hm : MarkedList L N r x) (hnf : ¬ FinalList L r)
    (hzr : lZ L N r x ∈ r)
    (hz2 : ∀ i, 1 ≤ i → i ≤ lM L r x + 1 → lZ L N r x ≠ (fList L)^[i] x) :
    (transformList L x (N, r)).1.flatten.Nodup ∧
      ∀ d ∈ (transformList L x (N, r)).1.flatten,
        (hypermapOfList L).node d ⊆ {u | u ∈ (transformList L x (N, r)).1.flatten} := by
  obtain ⟨A, M, l, s1, hT, hrot, hrn', -, hl, hlk, -, hs1, -, -, -⟩ :=
    new_loop_form hg hn hm hnf hzr hz2
  obtain ⟨hres, hnorm, hrN, -, -, -, -, -, -⟩ := hm
  have hu : ∀ l ∈ L, l.Nodup := (simple_hypermap_uniq hg hn).1 hres.2.2.2.2.1
  have hloop := hnorm.2.2.2.1 r hrN
  have hclos := hnorm.2.2.2.2
  have hyd : lY L r x ∈ dartsOfList L := (hloop _ (hrot.mem_iff.2 (by simp))).1
  have hs1' : s1 = QL L l ++ (nextEl r (lY L r x) :: (M ++ [prevEl r (lZ L N r x)])) := hs1
  obtain ⟨N1, N2, hN, hrep⟩ :=
    replace_split (ys := [[lZ L N r x] ++ (A ++ [lY L r x]) ++ l]) hrN
  rw [hT]
  dsimp only
  rw [hrep, hs1']
  clear hT hrep hs1 hs1'
  generalize nextEl r (lY L r x) = y' at hrot ⊢
  generalize prevEl r (lZ L N r x) = z' at hrot ⊢
  generalize lZ L N r x = z at hrot hrn' ⊢
  generalize lY L r x = y at hrot hrn' hlk hyd ⊢
  -- the darts of the face
  obtain ⟨-, -, -, hit⟩ := face_iter hg hyd
  have hfd : ∀ j, (fList L)^[j] y ∈ dartsOfList L := by
    intro j
    induction j with
    | zero => exact hyd
    | succ j ih =>
      rw [iterate_succ_apply']
      exact fList_mem hg ih
  have hlget : ∀ k (h : k < l.length), l[k] = (fList L)^[k + 1] y := fun k h =>
    Option.some.inj (by rw [← List.getElem?_eq_getElem h]; exact hlk k h)
  have hld : ∀ d ∈ l, d ∈ dartsOfList L := by
    intro d hd
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
    rw [hlget k hk]
    exact hfd _
  have hlF : ∀ d ∈ l, d ∈ findFace L y := by
    intro d hd
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
    rw [hlget k hk]
    exact (hit _).2
  have hln : l.Nodup := List.Nodup.of_append_right hrn'
  have hlfst : (l.map Prod.fst).Nodup :=
    List.Nodup.map_on (fun a ha b hb h => face_fst_inj hg hu hyd (hlF a ha) (hlF b hb) h) hln
  -- the darts of the new family
  have hrP : r.Perm ([z] ++ (A ++ [y]) ++ (y' :: (M ++ [z']))) := by
    have e : z :: (A ++ y :: (y' :: (M ++ [z']))) =
        [z] ++ (A ++ [y]) ++ (y' :: (M ++ [z'])) := by simp
    rw [← e]
    exact hrot.perm
  have hperm := fam_perm (N1 := N1) (N2 := N2) (l := l) (Q := QL L l) hrP
  rw [← hN] at hperm
  generalize (N1 ++ [[z] ++ (A ++ [y]) ++ l] ++ N2 ++
    [QL L l ++ (y' :: (M ++ [z']))]).flatten = F' at hperm ⊢
  have hmemF : ∀ u, u ∈ F' ↔ u ∈ N.flatten ∨ u ∈ l ∨ u ∈ QL L l := by
    intro u
    rw [hperm.mem_iff, List.mem_append, List.mem_append]
  have hndi : ∀ d ∈ l, ∀ u ∈ ndL L d, u ∈ dartsOfList L ∧ u.1 = d.1 := by
    intro d hd u hu
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hu
    exact nList_iter hg (hld d hd) i
  have hQout : ∀ u ∈ QL L l, u ∉ N.flatten := by
    intro u hu huN
    obtain ⟨d, hd, hud⟩ := q_mem' hu
    obtain ⟨h1, h2⟩ := hndi d hd u hud
    have hdn : d ∈ (hypermapOfList L).node u := by
      rw [list_node_eq hg hn h1]
      exact ⟨hld d hd, h2.symm⟩
    exact hl d hd (hclos u huN hdn)
  have hlQ : (l ++ QL L l).Nodup := by
    refine List.Nodup.append hln (q_nodup hg hn hld hlfst) fun u hu1 hu2 => ?_
    obtain ⟨d, hd, hud⟩ := q_mem' hu2
    have e : u = d := face_fst_inj hg hu hyd (hlF u hu1) (hlF d hd) (hndi d hd u hud).2
    rw [e] at hud
    exact (nd_nodup hg hn (hld d hd)).2 hud
  -- the node of a new dart
  have K : ∀ d ∈ l, ∀ v ∈ (hypermapOfList L).node d, v ∈ l ∨ v ∈ QL L l := by
    intro d hd v hv
    have hdd := hld d hd
    rw [list_node_eq hg hn hdd] at hv
    obtain ⟨k, rfl⟩ := (node_mem_iff hg hn hdd v).2 hv
    have e := iterate_mod_minimalPeriod_eq (f := nList L) (n := k) (x := d)
    rw [node_period hg hn hdd] at e
    have hpos := count_pos hg hn hdd
    have hlt := Nat.mod_lt k hpos
    rw [← e]
    rcases Nat.eq_zero_or_pos (k % L.flatten.count d.1) with h0 | h0
    · rw [h0]
      exact Or.inl hd
    · refine Or.inr (mem_q hd (List.mem_map.2 ⟨k % L.flatten.count d.1, ?_, rfl⟩))
      unfold Tame.upt
      exact List.mem_range'_1.2 ⟨by omega, by omega⟩
  constructor
  · rw [hperm.nodup_iff]
    refine List.Nodup.append hnorm.1 hlQ fun u h1 h2 => ?_
    rcases List.mem_append.1 h2 with h | h
    · exact hl u h h1
    · exact hQout u h h1
  · intro d hdF v hv
    show v ∈ F'
    rw [hmemF]
    rcases (hmemF d).1 hdF with h | h | h
    · exact Or.inl (hclos d h hv)
    · exact Or.inr (K d h v hv)
    · obtain ⟨d0, hd0, hud⟩ := q_mem' h
      obtain ⟨h1, h2⟩ := hndi d0 hd0 d hud
      rw [list_node_eq hg hn h1] at hv
      have hv0 : v ∈ (hypermapOfList L).node d0 := by
        rw [list_node_eq hg hn (hld d0 hd0)]
        exact ⟨hv.1, hv.2.trans h2⟩
      exact Or.inr (K d0 hd0 v hv0)

/-- The statements `AQ8`, `AQ9`, `AQ11`, `AQ12`, `AQ13` on one step of the transformation of a
marked list whose loop is not final.  Not proved here. -/
def TransformHard4 (L : List (List ℕ)) : Prop :=
  ∀ (N : List (List (ℕ × ℕ))) (r : List (ℕ × ℕ)) (x : ℕ × ℕ),
    GoodList L ∧ GoodListNodes L ∧ MarkedList L N r x ∧ ¬ FinalList L r →
      SimpleList (quotientList L (transformList L x (N, r)).1) ∧
        FinalList L (findList (transformList L x (N, r)).1 (eList x)) ∧
        (FinalList L (transformList L x (N, r)).2 → FlagList L (transformList L x (N, r)).1) ∧
        (¬ FinalList L (transformList L x (N, r)).2 →
          SFlagList L (transformList L x (N, r)).1 (transformList L x (N, r)).2 x)

/-- `TransformHard3` from `ZInLoop` and `TransformHard4`: the statements `AQ1` and `AQ5`. -/
theorem hard3_of_hard4 (hz : ZInLoop L) (hh : TransformHard4 L) : TransformHard3 L := by
  rintro N r x ⟨hg, hn, hm, hf⟩
  obtain ⟨hzr, hz2⟩ := hz N r x ⟨hg, hn, hm, hf⟩
  obtain ⟨q8, q11, q12, q13⟩ := hh N r x ⟨hg, hn, hm, hf⟩
  obtain ⟨c1, c5⟩ := new_family_ok hg hn hm hf hzr hz2
  exact ⟨c1, c5, q8, q11, q12, q13⟩

end

/-- `restricted_hypermaps_are_planegraphs_v4` from `ZInLoop` and `TransformHard4` for good
lists. -/
theorem reduction_Y
    (h : ∀ L : List (List ℕ), GoodList L → GoodListNodes L → ZInLoop L ∧ TransformHard4 L) :
    RestrictedHypermapsArePlanegraphs :=
  reduction_X fun L hg hn => ⟨(h L hg hn).1, hard3_of_hard4 (h L hg hn).1 (h L hg hn).2⟩

end Kepler.Sample
