/-
Sample port, stage 38 of `restricted_hypermaps_are_planegraphs_v4`: the first condition of
`flag_list` and of `s_flag_list` in the statements `AQ12` and `AQ13` (`tame/AQ12.hl`,
`tame/AQ13.hl`): two darts of the final loops of the family after one step of the transformation
are joined by a contour in the darts of the final loops.

The final loops of the new family are the final loops of the family, and possibly the loop
`rtrans L N r x 1` and the new loop.  The loop `rtrans L N r x 1` is joined to the final loop of
the family with the dart `e_list x`.  The new loop, when it is final, has a dart `d` with
`e_list d` in a final loop of the family or in the loop `rtrans L N r x 1` when this one is
final: otherwise the darts `e_list d` are a face, the face of `x`.

* `iter_ne_self`: lists;
* `Conn`, `conn_refl`, `conn_mono`, `conn_cons`, `conn_trans`: contours;
* `no_inner`;
* `Hub`, `final_conn`;
* `hard8`: `TransformHard8` from `ZInLoop`;
* `reduction_AD`: `restricted_hypermaps_are_planegraphs_v4` from `ZInLoop` for good lists.
-/
import KeplerSample.FlagParts

namespace Kepler.Sample
open Set Function

section generic
variable {γ : Type}

theorem iter_ne_self {s : List γ} (hs : s.Nodup) {x : γ} (hx : x ∈ s) {i : ℕ} (h0 : 0 < i)
    (hi : i < s.length) : (nextEl s)^[i] x ≠ x := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  intro e
  have h1 := nextEl_iter hs hj i
  rw [e] at h1
  have hlt : (j + i) % s.length < s.length := Nat.mod_lt _ (by omega)
  rw [List.getElem?_eq_getElem hlt] at h1
  have h2 : (j + i) % s.length = j := (hs.getElem_inj_iff).1 (Option.some.inj h1)
  by_cases hc : j + i < s.length
  · rw [Nat.mod_eq_of_lt hc] at h2
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2
    omega

end generic

section
variable {L : List (List ℕ)}

/-- Two darts are joined by a contour in the darts with the property `X`. -/
def Conn (L : List (List ℕ)) (X : ℕ × ℕ → Prop) (u v : ℕ × ℕ) : Prop :=
  ∃ s : List (ℕ × ℕ), ContourList L s ∧ s ≠ [] ∧ s.head? = some u ∧ s.getLast? = some v ∧
    ∀ d ∈ s, X d

theorem conn_refl {X : ℕ × ℕ → Prop} {v : ℕ × ℕ} (hv : v ∈ listOfDarts L) (hX : X v) :
    Conn L X v v :=
  ⟨[v], contour_single hv, List.cons_ne_nil _ _, rfl, rfl,
    fun d hd => by rw [List.mem_singleton.1 hd]; exact hX⟩

theorem conn_mono {X Y : ℕ × ℕ → Prop} (h : ∀ d, X d → Y d) {u v : ℕ × ℕ} :
    Conn L X u v → Conn L Y u v := by
  rintro ⟨s, c, hne, hh, hl, hm⟩
  exact ⟨s, c, hne, hh, hl, fun d hd => h d (hm d hd)⟩

theorem conn_cons {X : ℕ × ℕ → Prop} {v w z : ℕ × ℕ} (hv : v ∈ listOfDarts L) (hX : X v)
    (hst : OneStepList L v w) : Conn L X w z → Conn L X v z := by
  rintro ⟨s, c, hne, hh, hl, hm⟩
  obtain ⟨t, rfl⟩ : ∃ t, s = w :: t := by
    cases s with
    | nil => exact absurd rfl hne
    | cons a t =>
      rw [List.head?_cons] at hh
      exact ⟨t, by rw [Option.some.inj hh]⟩
  refine ⟨v :: w :: t, contour_cons hv hst c, List.cons_ne_nil _ _, rfl,
    by rw [List.getLast?_cons_cons]; exact hl, fun d hd => ?_⟩
  rcases List.mem_cons.1 hd with rfl | h
  · exact hX
  · exact hm d h

theorem conn_trans {X : ℕ × ℕ → Prop} {u v z : ℕ × ℕ} (h1 : Conn L X u v)
    (h2 : Conn L X v z) : Conn L X u z := by
  obtain ⟨s, c, hne, hh, hl, hm⟩ := h1
  induction s generalizing u with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    have hau : a = u := Option.some.inj hh
    cases t with
    | nil =>
      have hav : a = v := Option.some.inj hl
      rw [← hau, hav]
      exact h2
    | cons b t' =>
      have cb : ContourList L (b :: t') :=
        ⟨fun x hx => c.1 x (List.mem_cons_of_mem _ hx),
          fun i hi => c.2 (i + 1) (Nat.succ_lt_succ hi)⟩
      have hb := ih cb (List.cons_ne_nil _ _) rfl
        (by rw [List.getLast?_cons_cons] at hl; exact hl)
        (fun d hd => hm d (List.mem_cons_of_mem _ hd))
      rw [← hau]
      exact conn_cons (c.1 a (List.mem_cons.2 (Or.inl rfl)))
        (hm a (List.mem_cons.2 (Or.inl rfl))) (c.2 0 (by simp)) hb

/-- A final loop whose reversed darts are in the face of `x` has the reverse of `x`. -/
theorem no_inner (hg : GoodList L) (hu : ∀ l ∈ L, l.Nodup) {x : ℕ × ℕ}
    (hxd : x ∈ dartsOfList L) {s : List (ℕ × ℕ)} (hsn : s.Nodup) (hne : s ≠ [])
    (hsd : ∀ d ∈ s, d ∈ dartsOfList L) (hf : FinalList L s)
    (hin : ∀ d ∈ s, eList d ∈ findFace L x) : ∃ d ∈ s, eList d = x := by
  obtain ⟨hFn, hxF, hFf, -⟩ := face_iter hg hxd
  have step : ∀ d ∈ s, ∃ d' ∈ s, fList L (eList d) = eList d' := by
    intro d hd
    have hp := prevEl_mem hsn hd
    have e1 : fList L (prevEl s d) = d := (hf _ hp).trans (nextEl_prevEl hsn hd)
    refine ⟨prevEl s d, hp, face_fst_inj hg hu hxd ?_ (hin _ hp) ?_⟩
    · rw [(hFf _ (hin d hd)).1]
      exact nextEl_mem hFn (hin d hd)
    · rw [fList_fst hg (eList_mem hg (hsd d hd))]
      show d.1 = (prevEl s d).2
      rw [← fList_fst hg (hsd _ hp), e1]
  have iter : ∀ k, ∀ d ∈ s, ∃ d' ∈ s, (fList L)^[k] (eList d) = eList d' := by
    intro k
    induction k with
    | zero => exact fun d hd => ⟨d, hd, rfl⟩
    | succ k ih =>
      intro d hd
      obtain ⟨d1, hd1, e1⟩ := ih d hd
      obtain ⟨d2, hd2, e2⟩ := step d1 hd1
      exact ⟨d2, hd2, by rw [iterate_succ_apply', e1, e2]⟩
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hne
  have hed := eList_mem hg (hsd d hd)
  obtain ⟨hFn', hmem', -, hit'⟩ := face_iter hg hed
  have hFe : findFace L (eList d) = findFace L x := (hFf _ (hin d hd)).2
  obtain ⟨k, -, hk⟩ := nextEl_iter_exists hFn' hmem' (by rw [hFe]; exact hxF)
  obtain ⟨d', hd', e⟩ := iter k d hd
  exact ⟨d', hd', by rw [← e, (hit' k).1, hk]⟩

/-- The dart `u` is joined to the dart `h`, and `h` to `u`, by contours in the darts of the
final loops. -/
def Hub (L : List (List ℕ)) (N : List (List (ℕ × ℕ))) (h u : ℕ × ℕ) : Prop :=
  Conn L (fun d => d ∈ finalDartList L N) u h ∧ Conn L (fun d => d ∈ finalDartList L N) h u

/-- Two darts of the final loops of the family after one step of the transformation are joined
by a contour in the darts of the final loops. -/
theorem final_conn (hg : GoodList L) (hn : GoodListNodes L) {N : List (List (ℕ × ℕ))}
    {r : List (ℕ × ℕ)} {x : ℕ × ℕ} (hm : MarkedList L N r x) (hnf : ¬ FinalList L r)
    (hzr : lZ L N r x ∈ r)
    (hz2 : ∀ i, 1 ≤ i → i ≤ lM L r x + 1 → lZ L N r x ≠ (fList L)^[i] x) :
    FinalConnected L (transformList L x (N, r)).1 := by
  obtain ⟨l, hxR, hch, hpe, hdis⟩ := flag_ends hg hn hm hnf hzr hz2
  have hnorm' := normal_new hg hn hm hnf hzr hz2
  obtain ⟨hcase, hkeep, hRN, -, hne2⟩ := fam_cases hg hm hnf hzr hz2
  obtain ⟨hres, hnorm, hrN, hxr, -, hnext, hfin, -, hsf⟩ := id hm
  have hu : ∀ l ∈ L, l.Nodup := (simple_hypermap_uniq hg hn).1 hres.2.2.2.2.1
  have hrn : r.Nodup := (List.nodup_flatten.1 hnorm.1).1 r hrN
  have hxd : x ∈ dartsOfList L := (hnorm.2.2.2.1 r hrN x hxr).1
  generalize (transformList L x (N, r)).2 = R' at hxR hch hRN hdis hcase
  generalize newLoop L N r x = S1 at hcase hne2 hpe hdis
  generalize (transformList L x (N, r)).1 = N' at hnorm' hcase hkeep hRN hpe ⊢
  -- the final loop of the family with the dart `e_list x`
  have hfr : fList L x ∈ r := by
    rw [← hnext]
    exact nextEl_mem hrn hxr
  have hex : eList x ∈ (hypermapOfList L).node (fList L x) := by
    rw [list_node_eq hg hn (fList_mem hg hxd)]
    exact ⟨eList_mem hg hxd, (fList_fst hg hxd).symm⟩
  have hexN : eList x ∈ N.flatten :=
    hnorm.2.2.2.2 _ (List.mem_flatten.2 ⟨r, hrN, hfr⟩) hex
  obtain ⟨s0, hs0, hexs⟩ := List.mem_flatten.1 hexN
  rw [findList_eq hnorm.1 hs0 hexs] at hfin
  have hs0' : s0 ∈ N' := hkeep s0 hs0 (fun e => hnf (e ▸ hfin))
  have hX : ∀ S ∈ N', FinalList L S → ∀ d ∈ S, d ∈ finalDartList L N' :=
    fun S hS hf d hd => mem_finalDartList.2 ⟨S, hS, hf, hd⟩
  have hin : ∀ S ∈ N', FinalList L S → ∀ u ∈ S, ∀ v ∈ S,
      Conn L (fun d => d ∈ finalDartList L N') u v := by
    intro S hS hf u hu' v hv
    obtain ⟨hSd, hSn, -⟩ := loop_facts hnorm' hS
    exact conn_mono (X := fun d => d ∈ S) (fun d hd => hX S hS hf d hd)
      (loop_connected hSn hSd hf hu' hv)
  have hubOld : ∀ G ∈ N, FinalList L G → ∀ u ∈ G, Hub L N' (eList x) u := by
    intro G hG hf u hu'
    have h1 : u ∈ finalDartList L N := mem_finalDartList.2 ⟨G, hG, hf, hu'⟩
    have h0 : eList x ∈ finalDartList L N := mem_finalDartList.2 ⟨s0, hs0, hfin, hexs⟩
    have mono : ∀ d, d ∈ finalDartList L N → d ∈ finalDartList L N' :=
      fun d hd => fin_mono hkeep hnf hd
    exact ⟨conn_mono mono ((hsf hnf).1 u h1 _ h0), conn_mono mono ((hsf hnf).1 _ h0 u h1)⟩
  have bridge : ∀ S ∈ N', FinalList L S → ∀ G ∈ N', FinalList L G →
      (∀ u ∈ G, Hub L N' (eList x) u) → ∀ d0 ∈ S, eList d0 ∈ G →
      ∀ u ∈ S, Hub L N' (eList x) u := by
    intro S hS hfS G hG hfG hubG d0 hd0 hed u hu'
    obtain ⟨hSd, hSn, -⟩ := loop_facts hnorm' hS
    obtain ⟨hGd, hGn, -⟩ := loop_facts hnorm' hG
    have hfe : fList L (eList d0) ∈ G := by
      rw [hfG _ hed]
      exact nextEl_mem hGn hed
    have hfd : fList L d0 ∈ S := by
      rw [hfS _ hd0]
      exact nextEl_mem hSn hd0
    constructor
    · exact conn_trans (hin S hS hfS u hu' d0 hd0)
        (conn_cons (hSd d0 hd0) (hX S hS hfS d0 hd0) (Or.inr rfl) (hubG _ hfe).1)
    · exact conn_trans (hubG _ hed).2
        (conn_cons (hGd _ hed) (hX G hG hfG _ hed) (Or.inr rfl) (hin S hS hfS _ hfd u hu'))
  have hubR : FinalList L R' → ∀ u ∈ R', Hub L N' (eList x) u := fun hf =>
    bridge R' hRN hf s0 hs0' hfin (hubOld s0 hs0 hfin) x hxR hexs
  have hubS : S1 ∈ N' → FinalList L S1 → ∀ u ∈ S1, Hub L N' (eList x) u := by
    intro hS hf
    obtain ⟨hSd, hSn, -⟩ := loop_facts hnorm' hS
    have hRn := (loop_facts hnorm' hRN).2.1
    have hTR : ∀ i, i ≤ lM L r x + 1 + l.length → (fList L)^[i] x ∈ R' := fun i hi => by
      rw [← hch i (by omega)]
      exact nextEl_iter_mem hRn hxR i
    have pe : ∀ d ∈ S1,
        (∃ i, 1 ≤ i ∧ i ≤ lM L r x + 1 + l.length ∧ eList d = (fList L)^[i] x) ∨
        eList d ∈ finalDartList L N := by
      intro d hd
      rcases hpe S1 hS (Or.inr rfl) d hd (hf d hd).symm with ⟨i, -, hi, rfl⟩ | h | h
      · exact absurd hd (hdis _ (hTR i hi))
      · exact Or.inl h
      · exact Or.inr h
    have fromFin : ∀ d0 ∈ S1, eList d0 ∈ finalDartList L N →
        ∀ u ∈ S1, Hub L N' (eList x) u := by
      intro d0 hd0 he
      obtain ⟨G, hG, hfG, heG⟩ := mem_finalDartList.1 he
      exact bridge S1 hS hf G (hkeep G hG (fun e => hnf (e ▸ hfG))) hfG (hubOld G hG hfG)
        d0 hd0 heG
    by_cases hfR : FinalList L R'
    · obtain ⟨d0, hd0⟩ := List.exists_mem_of_ne_nil _ hne2
      rcases pe d0 hd0 with ⟨i, -, hi, e⟩ | h
      · exact bridge S1 hS hf R' hRN hfR (hubR hfR) d0 hd0 (by rw [e]; exact hTR i hi)
      · exact fromFin d0 hd0 h
    · by_cases hex' : ∃ d0 ∈ S1, eList d0 ∈ finalDartList L N
      · obtain ⟨d0, hd0, h⟩ := hex'
        exact fromFin d0 hd0 h
      · exfalso
        have hall : ∀ d ∈ S1,
            ∃ i, 1 ≤ i ∧ i ≤ lM L r x + 1 + l.length ∧ eList d = (fList L)^[i] x :=
          fun d hd => (pe d hd).resolve_right (fun h => hex' ⟨d, hd, h⟩)
        obtain ⟨-, -, -, hit⟩ := face_iter hg hxd
        obtain ⟨d, hd, e⟩ := no_inner hg hu hxd hSn hne2 hSd hf (fun d hd => by
          obtain ⟨i, -, -, e⟩ := hall d hd
          rw [e]
          exact (hit i).2)
        obtain ⟨i, h1, h2, e'⟩ := hall d hd
        rw [e] at e'
        have hge : lM L r x + 1 + l.length ≤ lM L R' x :=
          lM_ge hRn hxR hfR fun k hk => hch k (by omega)
        obtain ⟨-, -, hlen⟩ := lM_facts hRn hxR (hch 1 (by omega)) hfR
        exact iter_ne_self hRn hxR (by omega) (by omega) ((hch i (by omega)).trans e'.symm)
  have hubAll : ∀ u ∈ finalDartList L N', Hub L N' (eList x) u := by
    intro u hu'
    obtain ⟨S, hS, hf, huS⟩ := mem_finalDartList.1 hu'
    rcases hcase S hS with h | h | h
    · rw [h] at hf huS
      exact hubR hf u huS
    · exact hubOld S h hf u huS
    · rw [h] at hS hf huS
      exact hubS hS hf u huS
  intro u hu' v hv
  exact conn_trans (hubAll u hu').1 (hubAll v hv).2

/-- `TransformHard8` from `ZInLoop`. -/
theorem hard8 (hz : ZInLoop L) : TransformHard8 L := by
  rintro N r x ⟨hg, hn, hm, hf⟩
  obtain ⟨hzr, hz2⟩ := hz N r x ⟨hg, hn, hm, hf⟩
  exact final_conn hg hn hm hf hzr hz2

end

/-- `restricted_hypermaps_are_planegraphs_v4` from `ZInLoop` for good lists. -/
theorem reduction_AD (h : ∀ L : List (List ℕ), GoodList L → GoodListNodes L → ZInLoop L) :
    RestrictedHypermapsArePlanegraphs :=
  reduction_AC fun L hg hn => ⟨h L hg hn, hard8 (h L hg hn)⟩

end Kepler.Sample
