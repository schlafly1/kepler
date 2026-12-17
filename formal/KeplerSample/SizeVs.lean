/-
Sample port, stage 12 of `restricted_hypermaps_are_planegraphs_v4`: the length of the list
`dest_triple_full` (`size_vs` of `tame/reduction3.hl`).

* `indexf_iter`, `indexf_spec`, `indexf_self`, `indexf_eq_zero`, `indexf_next`, `indexf_add`,
  `indexf_prev`, `between_length`: `indexf` in a list without repetition (`indexf_refl`,
  `indexf0`, `next_el_indexf`, `indexf_add_left`, `indexf_prev`, `size_betwn` of
  `tame/tame_list.hl`);
* `gap`, `dt_len`, `dt_len_nil`, `gap_tele`: the length of `dest_triple0`;
* `size_vs`: the list `dest_triple_full` is as long as the face.

Not Flyspeck's proofs.
-/
import KeplerSample.SubdivReduction2

namespace Kepler.Sample
open Set Function

section generic
variable {γ : Type} [DecidableEq γ]

theorem indexf_iter {s : List γ} (hs : s.Nodup) {a : γ} (ha : a ∈ s) {k : ℕ}
    (hk : k < s.length) : indexf a ((nextEl s)^[k] a) s = k := by
  have hi : s.idxOf a < s.length := List.idxOf_lt_length_iff.2 ha
  have h1 := nextEl_iter hs hi k
  rw [List.getElem_idxOf hi] at h1
  obtain ⟨h3, e3⟩ := List.getElem?_eq_some_iff.1 h1
  have hm := nextEl_iter_mem hs ha k
  unfold indexf
  simp only [ha, hm, and_self, ↓reduceIte]
  rw [← e3, hs.idxOf_getElem _ h3, Nat.mod_add_mod,
    show s.idxOf a + k + (s.length - s.idxOf a) = k + s.length by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hk]

theorem indexf_spec {s : List γ} (hs : s.Nodup) {a b : γ} (ha : a ∈ s) (hb : b ∈ s) :
    indexf a b s < s.length ∧ (nextEl s)^[indexf a b s] a = b := by
  obtain ⟨k, hk, rfl⟩ := nextEl_iter_exists hs ha hb
  rw [indexf_iter hs ha hk]
  exact ⟨hk, rfl⟩

/-- `indexf_refl`. -/
theorem indexf_self {s : List γ} (hs : s.Nodup) {a : γ} (ha : a ∈ s) : indexf a a s = 0 :=
  indexf_iter hs ha (k := 0) (List.length_pos_of_mem ha)

/-- `indexf0`. -/
theorem indexf_eq_zero {s : List γ} (hs : s.Nodup) {a b : γ} (ha : a ∈ s) (hb : b ∈ s)
    (h : indexf a b s = 0) : a = b := by
  have := (indexf_spec hs ha hb).2
  rw [h] at this
  exact this

theorem length_of_ne {s : List γ} (hs : s.Nodup) {a b : γ} (ha : a ∈ s) (hb : b ∈ s)
    (h : a ≠ b) : 1 < s.length := by
  by_contra hlt
  have := (indexf_spec hs ha hb).1
  exact h (indexf_eq_zero hs ha hb (by omega))

/-- `next_el_indexf`. -/
theorem indexf_next {s : List γ} (hs : s.Nodup) {a : γ} (ha : a ∈ s) (h : 1 < s.length) :
    indexf a (nextEl s a) s = 1 :=
  indexf_iter hs ha (k := 1) h

/-- `indexf_add_left`. -/
theorem indexf_add {s : List γ} (hs : s.Nodup) {a b c : γ} (ha : a ∈ s) (hb : b ∈ s)
    (hc : c ∈ s) (h : indexf a b s ≤ indexf a c s) :
    indexf a b s + indexf b c s = indexf a c s := by
  obtain ⟨-, e1⟩ := indexf_spec hs ha hb
  obtain ⟨h2, e2⟩ := indexf_spec hs ha hc
  have h4 := iterate_add_apply (nextEl s) (indexf a c s - indexf a b s) (indexf a b s) a
  rw [Nat.sub_add_cancel h, e2, e1] at h4
  have := indexf_iter hs hb (k := indexf a c s - indexf a b s) (by omega)
  rw [← h4] at this
  omega

/-- `indexf_prev`. -/
theorem indexf_prev {s : List γ} (hs : s.Nodup) {x : γ} (hx : x ∈ s) :
    indexf (nextEl s x) x s = s.length - 1 := by
  have hpos : 0 < s.length := List.length_pos_of_mem hx
  have e : (nextEl s)^[s.length - 1] (nextEl s x) = x := by
    rw [← iterate_succ_apply, show (s.length - 1).succ = s.length by omega]
    exact nextEl_iter_len hs hx
  have := indexf_iter hs (nextEl_mem hs hx) (k := s.length - 1) (by omega)
  rw [e] at this
  exact this

/-- `size_betwn`. -/
theorem between_length {s : List γ} (hs : s.Nodup) {a b : γ} (ha : a ∈ s) (hb : b ∈ s)
    (hne : a ≠ b) : (Tame.between s a b).length + 1 = indexf a b s := by
  obtain ⟨l, m, hrot, hG⟩ := split_form hs ha hb (Ne.symm hne)
  rw [Tame.between_of_rot hs hrot]
  have hn : s.length = l.length + m.length + 2 := by
    rw [hrot.length_eq]
    simp only [List.length_cons, List.length_append]
    omega
  have h1 := hG (l.length + 1) (by omega)
  have h2 : (a :: (l ++ b :: m))[l.length + 1]? = some b := by simp
  rw [h2] at h1
  have := indexf_iter hs ha (k := l.length + 1) (by omega)
  rw [← Option.some.inj h1] at this
  exact this.symm

end generic

/-! ### The length of `dest_triple0` -/

/-- The number of entries that `dest_triple0` adds after an entry `some w`. -/
def gap (f : List ℕ) : ℕ → List (ℕ × ℕ × ℕ) → ℕ
  | _, [] => 0
  | w, (u, v, n) :: rest => indexf w u f + n + 1 + gap f v rest

theorem dt_len (f : List ℕ) (hs : f.Nodup) : ∀ (uvns : List (ℕ × ℕ × ℕ))
    (sofar : List (Option ℕ)) (w : ℕ), sofar.getLast? = some (some w) → w ∈ f →
    (∀ t ∈ uvns, t.1 ∈ f ∧ t.2.1 ∈ f) →
    (destTriple0 f sofar uvns).length = sofar.length + gap f w uvns := by
  intro uvns
  induction uvns with
  | nil =>
    intro sofar w _ _ _
    have e : destTriple0 f sofar [] = sofar := by simp [destTriple0]
    rw [e]
    rfl
  | cons t rest ih =>
    intro sofar w hl hw ht
    obtain ⟨u, v, n⟩ := t
    have htu := ht (u, v, n) List.mem_cons_self
    have hu : u ∈ f := htu.1
    have hne : ¬ sofar = [] := by
      intro e
      rw [e] at hl
      cases hl
    have hu0 : (sofar.getLastD none).getD 0 = w := by
      rw [List.getLastD_eq_getLast?, hl]
      rfl
    have key : ∃ X : List (Option ℕ), destTriple0 f sofar ((u, v, n) :: rest) =
        destTriple0 f (sofar ++ X ++ [some v]) rest ∧ X.length = indexf w u f + n := by
      by_cases h2 : w = u
      · refine ⟨List.replicate n none, ?_, ?_⟩
        · simp only [destTriple0, hne, hu0, h2, ↓reduceIte, List.append_assoc]
        · rw [h2, indexf_self hs hu, List.length_replicate]
          exact (Nat.zero_add n).symm
      by_cases h3 : nextEl f w = u
      · refine ⟨[some u] ++ List.replicate n none, ?_, ?_⟩
        · simp only [destTriple0, hne, hu0, h2, h3, ↓reduceIte, List.append_assoc]
        · rw [← h3, indexf_next hs hw (length_of_ne hs hw hu h2)]
          simp only [List.length_append, List.length_cons, List.length_nil,
            List.length_replicate]
      · refine ⟨(Tame.between f w u).map some ++ [some u] ++ List.replicate n none, ?_, ?_⟩
        · simp only [destTriple0, hne, hu0, h2, h3, ↓reduceIte, List.append_assoc]
        · have := between_length hs hw hu h2
          simp only [List.length_append, List.length_cons, List.length_nil,
            List.length_replicate, List.length_map]
          omega
    obtain ⟨X, e, hX⟩ := key
    rw [e, ih (sofar ++ X ++ [some v]) v (by rw [List.getLast?_concat]) htu.2
      (fun t' ht' => ht t' (List.mem_cons_of_mem _ ht'))]
    simp only [List.length_append, List.length_cons, List.length_nil, gap]
    omega

theorem dt_len_nil (f : List ℕ) (hs : f.Nodup) (u v n : ℕ) (rest : List (ℕ × ℕ × ℕ))
    (hv : v ∈ f) (ht : ∀ t ∈ rest, t.1 ∈ f ∧ t.2.1 ∈ f) :
    (destTriple0 f [] ((u, v, n) :: rest)).length = n + 2 + gap f v rest := by
  have e : destTriple0 f [] ((u, v, n) :: rest) =
      destTriple0 f ([some u] ++ List.replicate n none ++ [some v]) rest := by
    simp [destTriple0]
  rw [e, dt_len f hs rest _ v (by rw [List.getLast?_concat]) hv ht]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
  omega

theorem gap_tele (f : List ℕ) (U V Nn D : ℕ → ℕ) : ∀ (m a : ℕ),
    (∀ i, a < i → i ≤ a + m →
      D (i - 1) + (indexf (V (i - 1)) (U i) f + Nn i + 1) = D i) →
    gap f (V a) ((List.range' (a + 1) m).map fun i => (U i, V i, Nn i)) + D a = D (a + m) := by
  intro m
  induction m with
  | zero =>
    intro a _
    show 0 + D a = D (a + 0)
    rw [Nat.zero_add, Nat.add_zero]
  | succ m ih =>
    intro a h
    have e : List.range' (a + 1) (m + 1) = (a + 1) :: List.range' (a + 1 + 1) m := rfl
    have h1 := ih (a + 1) (fun i hi hi' => h i (by omega) (by omega))
    have h2 := h (a + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at h2
    rw [e, List.map_cons]
    simp only [gap]
    rw [show a + (m + 1) = a + 1 + m by omega]
    omega

theorem seg_len_init {s : List ℕ} (hs : s.Nodup) {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s) :
    (if a = b then ([] : List (Option ℕ))
      else some a :: (Tame.between s a b).map some).length = indexf a b s := by
  by_cases h : a = b
  · simp only [h, ↓reduceIte, List.length_nil]
    exact (indexf_self hs hb).symm
  · simp only [h, ↓reduceIte, List.length_cons, List.length_map]
    exact between_length hs ha hb h

theorem seg_len_final {s : List ℕ} (hs : s.Nodup) {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s) :
    (if a = b then ([] : List (Option ℕ))
      else (Tame.between s a b).map some ++ [some b]).length = indexf a b s := by
  by_cases h : a = b
  · simp only [h, ↓reduceIte, List.length_nil]
    exact (indexf_self hs hb).symm
  · simp only [h, ↓reduceIte, List.length_append, List.length_cons, List.length_map,
      List.length_nil]
    exact between_length hs ha hb h

theorem dtf_eq (f : List ℕ) (v : ℕ) (uvns : List (ℕ × ℕ × ℕ)) :
    destTripleFull f v uvns =
      (if v = (uvns.headD (0, 0, 0)).1 then []
        else some v :: (Tame.between f v (uvns.headD (0, 0, 0)).1).map some) ++
      destTriple0 f [] uvns ++
      (if (uvns.getLastD (0, 0, 0)).2.1 = prevEl f v then []
        else (Tame.between f (uvns.getLastD (0, 0, 0)).2.1 (prevEl f v)).map some ++
          [some (prevEl f v)]) := rfl

/-- `size_vs`: the list `dest_triple_full` is as long as the face `fx`. -/
theorem size_vs {fx : List (ℕ × ℕ)} {c : List ℕ} {Y Z : ℕ → ℕ × ℕ} {k v : ℕ} {x : ℕ × ℕ}
    (hk : 0 < k) (hfx : fx.Nodup) (hc : c.Nodup) (hx : x ∈ fx) (hv : v ∈ c)
    (hY : ∀ i < k, Y i ∈ fx) (hZ : ∀ i < k, Z i ∈ fx)
    (hYc : ∀ i < k, (Y i).1 ∈ c) (hZc : ∀ i < k, (Z i).1 ∈ c)
    (hne : ∀ i < k, Y i ≠ Z i)
    (m1 : ∀ i, i + 1 < k → indexf (Y 0) (Z i) fx ≤ indexf (Y 0) (Y (i + 1)) fx)
    (m2 : ∀ i, i + 1 < k → indexf (Y 0) (Y (i + 1)) fx ≤ indexf (Y 0) (Z (i + 1)) fx)
    (m3 : indexf (nextEl fx x) (Z (k - 1)) fx ≤ indexf (nextEl fx x) x fx)
    (m4 : indexf (nextEl fx x) (Y 0) fx ≤ indexf (nextEl fx x) (Z (k - 1)) fx)
    (s1 : indexf v (Y 0).1 c = indexf (nextEl fx x) (Y 0) fx)
    (s2 : indexf (Z (k - 1)).1 (prevEl c v) c = indexf (Z (k - 1)) x fx)
    (s3 : ∀ i, i + 1 < k → indexf (Z i).1 (Y (i + 1)).1 c = indexf (Z i) (Y (i + 1)) fx) :
    (destTripleFull c v ((List.range k).map fun i =>
      ((Y i).1, (Z i).1, (Tame.between fx (Y i) (Z i)).length))).length = fx.length := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel] at m3 m4 s2
  have hU1 : ((List.range (k' + 1)).map fun i =>
      ((Y i).1, (Z i).1, (Tame.between fx (Y i) (Z i)).length)) =
      ((Y 0).1, (Z 0).1, (Tame.between fx (Y 0) (Z 0)).length) ::
        (List.range' (0 + 1) k').map fun i =>
          ((Y i).1, (Z i).1, (Tame.between fx (Y i) (Z i)).length) := by
    rw [List.range_eq_range']
    rfl
  have hU2 : ((List.range (k' + 1)).map fun i =>
      ((Y i).1, (Z i).1, (Tame.between fx (Y i) (Z i)).length)) =
      ((List.range k').map fun i =>
          ((Y i).1, (Z i).1, (Tame.between fx (Y i) (Z i)).length)) ++
        [((Y k').1, (Z k').1, (Tame.between fx (Y k') (Z k')).length)] := by
    rw [List.range_succ, List.map_append]
    rfl
  have hhead : (((List.range (k' + 1)).map fun i =>
      ((Y i).1, (Z i).1, (Tame.between fx (Y i) (Z i)).length)).headD (0, 0, 0)).1 =
      (Y 0).1 := by
    rw [hU1]
    rfl
  have hlast : (((List.range (k' + 1)).map fun i =>
      ((Y i).1, (Z i).1, (Tame.between fx (Y i) (Z i)).length)).getLastD (0, 0, 0)).2.1 =
      (Z k').1 := by
    rw [hU2, List.getLastD_concat]
  have hrest : ∀ t ∈ (List.range' (0 + 1) k').map fun i =>
      ((Y i).1, (Z i).1, (Tame.between fx (Y i) (Z i)).length), t.1 ∈ c ∧ t.2.1 ∈ c := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ht
    have := List.mem_range'_1.1 hi
    exact ⟨hYc i (by omega), hZc i (by omega)⟩
  have hgap := gap_tele c (fun i => (Y i).1) (fun i => (Z i).1)
    (fun i => (Tame.between fx (Y i) (Z i)).length) (fun i => indexf (Y 0) (Z i) fx) k' 0
    (by
      intro i hi hi'
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have a1 := indexf_add hfx (hY 0 (by omega)) (hZ j (by omega)) (hY (j + 1) (by omega))
        (m1 j (by omega))
      have a2 := indexf_add hfx (hY 0 (by omega)) (hY (j + 1) (by omega))
        (hZ (j + 1) (by omega)) (m2 j (by omega))
      have a3 := between_length hfx (hY (j + 1) (by omega)) (hZ (j + 1) (by omega))
        (hne (j + 1) (by omega))
      have a4 := s3 j (by omega)
      omega)
  simp only [Nat.zero_add] at hgap
  have hnx := nextEl_mem hfx hx
  have b1 := indexf_add hfx hnx (hY 0 (by omega)) (hZ k' (by omega)) m4
  have b2 := indexf_add hfx hnx (hZ k' (by omega)) hx m3
  have b3 := indexf_prev hfx hx
  have b4 := between_length hfx (hY 0 (by omega)) (hZ 0 (by omega)) (hne 0 (by omega))
  have hpos : 0 < fx.length := List.length_pos_of_mem hx
  have hmid := dt_len_nil c hc (Y 0).1 (Z 0).1 (Tame.between fx (Y 0) (Z 0)).length _
    (hZc 0 (by omega)) hrest
  rw [← hU1] at hmid
  simp only [Nat.zero_add] at hmid
  rw [dtf_eq, hhead, hlast, List.length_append, List.length_append,
    seg_len_init hc hv (hYc 0 (by omega)),
    seg_len_final hc (hZc k' (by omega)) (prevEl_mem hc hv), hmid]
  omega

end Kepler.Sample
