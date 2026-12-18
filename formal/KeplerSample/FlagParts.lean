/-
Sample port, stage 37 of `restricted_hypermaps_are_planegraphs_v4`: the conditions on the last
darts of the parts in the statements `AQ12` and `AQ13` (`tame/AQ12.hl`, `tame/AQ13.hl`).

* `part_last`: the last dart of a part of a loop;
* `fin_mono`: the darts of the final loops of the family are darts of the final loops of the new
  family;
* `lM_ge`;
* `flag_parts`: the second conditions of `flag_list` and of `s_flag_list` for the family after
  one step of the transformation;
* `TransformHard8`: two darts of the final loops of the new family are joined by a contour in the
  darts of the final loops.  Not proved here;
* `hard7_of_hard8`, `reduction_AC`.
-/
import KeplerSample.FlagEnds

namespace Kepler.Sample
open Set Function

section
variable {L : List (List ℕ)}

/-- The last dart of a part of a loop: the next dart of the loop is its image by the face
map. -/
theorem part_last {N : List (List (ℕ × ℕ))} (hnorm : NormalList L N) {r' p : List (ℕ × ℕ)}
    {d : ℕ × ℕ} (hr' : r' ∈ N) (hp : p ∈ parts L r') (hl : p.getLast? = some d) :
    d ∈ r' ∧ nextEl r' d = fList L d := by
  have hm : d ∈ lastsA (fList L ∘ eList) r' :=
    List.mem_map.2 ⟨p, hp, by rw [List.getLastD_eq_getLast?, hl]; rfl⟩
  exact ⟨(lasts_sublist _ _).subset hm, lasts_next hnorm hr' hm⟩

theorem fin_mono {N N' : List (List (ℕ × ℕ))} {r : List (ℕ × ℕ)}
    (hkeep : ∀ s ∈ N, s ≠ r → s ∈ N') (hnf : ¬ FinalList L r) {u : ℕ × ℕ}
    (hu : u ∈ finalDartList L N) : u ∈ finalDartList L N' := by
  obtain ⟨R, hR, hf, huR⟩ := mem_finalDartList.1 hu
  exact mem_finalDartList.2 ⟨R, hkeep R hR (fun e => hnf (e ▸ hf)), hf, huR⟩

theorem lM_ge {s : List (ℕ × ℕ)} {x : ℕ × ℕ} (hsn : s.Nodup) (hx : x ∈ s)
    (hnf : ¬ FinalList L s) {K : ℕ}
    (hch : ∀ k ≤ K + 1, (nextEl s)^[k] x = (fList L)^[k] x) : K ≤ lM L s x := by
  have hnext : nextEl s x = fList L x := hch 1 (by omega)
  obtain ⟨-, hdep, -⟩ := lM_facts hsn hx hnext hnf
  by_contra hlt
  apply hdep
  rw [hch (lM L s x + 2) (by omega), hch (lM L s x + 1) (by omega)]
  exact iterate_succ_apply' _ _ _

/-- The second conditions of `flag_list` and of `s_flag_list` for the family after one step of
the transformation. -/
theorem flag_parts (hg : GoodList L) (hn : GoodListNodes L) {N : List (List (ℕ × ℕ))}
    {r : List (ℕ × ℕ)} {x : ℕ × ℕ} (hm : MarkedList L N r x) (hnf : ¬ FinalList L r)
    (hzr : lZ L N r x ∈ r)
    (hz2 : ∀ i, 1 ≤ i → i ≤ lM L r x + 1 → lZ L N r x ≠ (fList L)^[i] x) :
    (FinalList L (transformList L x (N, r)).2 →
      ∀ (r' p : List (ℕ × ℕ)) (y : ℕ × ℕ), p.getLast? = some y → p ∈ parts L r' →
        r' ∈ (transformList L x (N, r)).1 → ¬ FinalList L r' →
        eList y ∈ finalDartList L (transformList L x (N, r)).1) ∧
      (¬ FinalList L (transformList L x (N, r)).2 →
        ∀ (r' p : List (ℕ × ℕ)) (y : ℕ × ℕ), p.getLast? = some y → p ∈ parts L r' →
          r' ∈ (transformList L x (N, r)).1 → ¬ FinalList L r' →
          y ∉ sList L (transformList L x (N, r)).2 x →
          eList y ∈ sList L (transformList L x (N, r)).2 x ++
            finalDartList L (transformList L x (N, r)).1) := by
  obtain ⟨l, hxR, hch, hpe, -⟩ := flag_ends hg hn hm hnf hzr hz2
  have hnorm' := normal_new hg hn hm hnf hzr hz2
  obtain ⟨-, hkeep, hRN, -, -⟩ := fam_cases hg hm hnf hzr hz2
  have hRn : (transformList L x (N, r)).2.Nodup := (loop_facts hnorm' hRN).2.1
  have hTR : ∀ i, i ≤ lM L r x + 1 + l.length →
      (fList L)^[i] x ∈ (transformList L x (N, r)).2 := fun i hi => by
    rw [← hch i (by omega)]
    exact nextEl_iter_mem hRn hxR i
  constructor
  · intro hfin r' p d hl hp hr' hnf'
    obtain ⟨hd, hnx⟩ := part_last hnorm' hr' hp hl
    rcases hpe r' hr' (Or.inl hnf') d hd hnx with ⟨i, -, hi, rfl⟩ | ⟨i, -, hi, e⟩ | h
    · exfalso
      apply hnf'
      rw [loop_unique hnorm'.1 hr' hRN hd (hTR i hi)]
      exact hfin
    · exact mem_finalDartList.2 ⟨_, hRN, hfin, by rw [e]; exact hTR i hi⟩
    · exact fin_mono hkeep hnf h
  · intro hnfR r' p d hl hp hr' hnf' hdS
    have hge : lM L r x + 1 + l.length ≤ lM L (transformList L x (N, r)).2 x :=
      lM_ge hRn hxR hnfR fun k hk => hch k (by omega)
    have hin : ∀ i, 1 ≤ i → i ≤ lM L r x + 1 + l.length →
        (fList L)^[i] x ∈ sList L (transformList L x (N, r)).2 x := fun i h1 h2 => by
      unfold sList
      exact List.mem_map.2 ⟨i, List.mem_range'_1.2 ⟨h1, by omega⟩, rfl⟩
    obtain ⟨hd, hnx⟩ := part_last hnorm' hr' hp hl
    rcases hpe r' hr' (Or.inl hnf') d hd hnx with ⟨i, h1, h2, rfl⟩ | ⟨i, h1, h2, e⟩ | h
    · exact absurd (hin i h1 h2) hdS
    · exact List.mem_append_left _ (by rw [e]; exact hin i h1 h2)
    · exact List.mem_append_right _ (fin_mono hkeep hnf h)

/-- Two darts of the final loops of the family after one step of the transformation of a marked
list whose loop is not final are joined by a contour in the darts of the final loops: the first
condition of `flag_list` and of `s_flag_list` in the statements `AQ12` and `AQ13`.  Not proved
here. -/
def TransformHard8 (L : List (List ℕ)) : Prop :=
  ∀ (N : List (List (ℕ × ℕ))) (r : List (ℕ × ℕ)) (x : ℕ × ℕ),
    GoodList L ∧ GoodListNodes L ∧ MarkedList L N r x ∧ ¬ FinalList L r →
      FinalConnected L (transformList L x (N, r)).1

/-- `TransformHard7` from `ZInLoop` and `TransformHard8`: the conditions on the last darts of the
parts in the statements `AQ12` and `AQ13`. -/
theorem hard7_of_hard8 (hz : ZInLoop L) (hh : TransformHard8 L) : TransformHard7 L := by
  rintro N r x ⟨hg, hn, hm, hf⟩
  obtain ⟨hzr, hz2⟩ := hz N r x ⟨hg, hn, hm, hf⟩
  have fc := hh N r x ⟨hg, hn, hm, hf⟩
  obtain ⟨p12, p13⟩ := flag_parts hg hn hm hf hzr hz2
  exact ⟨fun h => ⟨fc, p12 h⟩, fun h => ⟨fc, p13 h⟩⟩

end

/-- `restricted_hypermaps_are_planegraphs_v4` from `ZInLoop` and `TransformHard8` for good
lists. -/
theorem reduction_AC
    (h : ∀ L : List (List ℕ), GoodList L → GoodListNodes L → ZInLoop L ∧ TransformHard8 L) :
    RestrictedHypermapsArePlanegraphs :=
  reduction_AB fun L hg hn => ⟨(h L hg hn).1, hard7_of_hard8 (h L hg hn).1 (h L hg hn).2⟩

end Kepler.Sample
