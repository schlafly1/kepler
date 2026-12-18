/-
Sample port, stage 26 of `restricted_hypermaps_are_planegraphs_v4`: the entries of
`dest_triple_full` come in increasing position along the face (for `assumption_setK10`,
`tame/reduction5.hl`).

For a list `c` without repetitions, a vertex `v` of `c` and triples `(u, v', n)` whose vertices
are met in this order on the way from `v` once around `c`, the entries `some a` of
`dest_triple_full c v uvns` have increasing `indexf v a c`.

* `dIdx`: the position from `v`;
* `cgap`: the length of the way along the triples;
* `Blk`: a list of entries with increasing positions in a given range;
* `run_blk`, `arc_init`, `arc_tail`: stretches of `c`;
* `cgap_last`, `dt_blk`: `dest_triple0`;
* `dtf_sorted`.
-/
import KeplerSample.NewCount

namespace Kepler.Sample
open Set Function

/-- The position of `a` in `c` from `v`. -/
def dIdx (c : List ℕ) (v a : ℕ) : ℕ := indexf v a c

/-- The length of the way from `w` along the triples. -/
def cgap (c : List ℕ) : ℕ → List (ℕ × ℕ × ℕ) → ℕ
  | _, [] => 0
  | w, (u, v, _) :: rest => indexf w u c + indexf u v c + cgap c v rest

/-- The entries `some a` of `Y` have increasing positions, all in `[p, q)`. -/
def Blk (c : List ℕ) (v : ℕ) (Y : List (Option ℕ)) (p q : ℕ) : Prop :=
  ((Y.filterMap id).map (dIdx c v)).Pairwise (· < ·) ∧
    ∀ a, some a ∈ Y → p ≤ dIdx c v a ∧ dIdx c v a < q

section
variable {c : List ℕ} {v : ℕ}

theorem mem_fm {Y : List (Option ℕ)} {a : ℕ} : a ∈ Y.filterMap id ↔ some a ∈ Y := by
  simp [List.mem_filterMap]

theorem Blk_append {Y Z : List (Option ℕ)} {p q s : ℕ} (h1 : Blk c v Y p q)
    (h2 : Blk c v Z q s) (hpq : p ≤ q) (hqs : q ≤ s) : Blk c v (Y ++ Z) p s := by
  refine ⟨?_, ?_⟩
  · rw [List.filterMap_append, List.map_append, List.pairwise_append]
    refine ⟨h1.1, h2.1, ?_⟩
    intro a ha b hb
    obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
    obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
    have := (h1.2 a' (mem_fm.1 ha')).2
    have := (h2.2 b' (mem_fm.1 hb')).1
    omega
  · intro a ha
    rcases List.mem_append.1 ha with h | h
    · have := h1.2 a h
      omega
    · have := h2.2 a h
      omega

theorem Blk_empty {Y : List (Option ℕ)} (h : ∀ a, some a ∉ Y) (p : ℕ) : Blk c v Y p p := by
  have e : Y.filterMap id = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro o ho
    cases o with
    | none => rfl
    | some a => exact absurd ho (h a)
  refine ⟨?_, fun a ha => absurd ha (h a)⟩
  rw [e]
  exact List.Pairwise.nil

theorem Blk_single (a : ℕ) : Blk c v [some a] (dIdx c v a) (dIdx c v a + 1) := by
  refine ⟨by simp, ?_⟩
  intro b hb
  have e : b = a := by simpa using hb
  rw [e]
  omega

theorem Blk_mono {Y : List (Option ℕ)} {p q p' q' : ℕ} (h : Blk c v Y p q) (h1 : p' ≤ p)
    (h2 : q ≤ q') : Blk c v Y p' q' :=
  ⟨h.1, fun a ha => by
    have := h.2 a ha
    omega⟩

theorem D_iter (hc : c.Nodup) (hv : v ∈ c) {a : ℕ} (ha : a ∈ c) {t : ℕ}
    (ht : dIdx c v a + t < c.length) :
    dIdx c v ((nextEl c)^[t] a) = dIdx c v a + t := by
  unfold dIdx at *
  have e := (indexf_spec hc hv ha).2
  have h := indexf_iter hc hv (k := t + indexf v a c) (by omega)
  rw [iterate_add_apply, e] at h
  omega

theorem D_add (hc : c.Nodup) (hv : v ∈ c) {a b : ℕ} (ha : a ∈ c) (hb : b ∈ c)
    (h : dIdx c v a + indexf a b c < c.length) :
    dIdx c v b = dIdx c v a + indexf a b c := by
  have := D_iter hc hv ha h
  rw [(indexf_spec hc ha hb).2] at this
  exact this

/-- A run of elements of `c` after `a`. -/
theorem run_blk (hc : c.Nodup) (hv : v ∈ c) {a : ℕ} (ha : a ∈ c) (js : List ℕ)
    (hjs : js.Pairwise (· < ·)) {lo hi : ℕ}
    (hb : ∀ j ∈ js, dIdx c v a + j < c.length ∧ lo ≤ j ∧ j < hi) :
    Blk c v (js.map fun j => some ((nextEl c)^[j] a)) (dIdx c v a + lo) (dIdx c v a + hi) := by
  have e : (js.map fun j => some ((nextEl c)^[j] a)).filterMap id =
      js.map fun j => (nextEl c)^[j] a := by
    clear hjs hb
    induction js with
    | nil => rfl
    | cons j t ih =>
      rw [List.map_cons, List.map_cons, ← ih]
      rfl
  refine ⟨?_, ?_⟩
  · rw [e, List.map_map]
    have e2 : js.map (dIdx c v ∘ fun j => (nextEl c)^[j] a) = js.map fun j => dIdx c v a + j :=
      List.map_congr_left fun j hj => D_iter hc hv ha (hb j hj).1
    rw [e2]
    exact List.Pairwise.map _ (fun x y (h : x < y) => Nat.add_lt_add_left h _) hjs
  · intro b hb'
    obtain ⟨j, hj, e3⟩ := List.mem_map.1 hb'
    have e4 := Option.some.inj e3
    rw [← e4, D_iter hc hv ha (hb j hj).1]
    have := hb j hj
    omega

theorem range_succ_pw (k : ℕ) : ((List.range k).map (· + 1)).Pairwise (· < ·) :=
  List.Pairwise.map _ (fun x y (h : x < y) => Nat.add_lt_add_right h 1) List.pairwise_lt_range

/-- The stretch from `a` up to the vertex before `b`. -/
theorem arc_init (hc : c.Nodup) (hv : v ∈ c) {a b : ℕ} (ha : a ∈ c) (hb : b ∈ c)
    (h : dIdx c v a + indexf a b c < c.length) :
    Blk c v (if a = b then [] else some a :: (Tame.between c a b).map some) (dIdx c v a)
      (dIdx c v a + indexf a b c) := by
  by_cases e : a = b
  · simp only [e, ↓reduceIte]
    rw [indexf_self hc hb, Nat.add_zero]
    exact Blk_empty (by simp) _
  · simp only [e, ↓reduceIte]
    obtain ⟨hm, em⟩ := indexf_spec hc ha hb
    have h1 : 1 ≤ indexf a b c := by
      by_contra hc0
      exact e (indexf_eq_zero hc ha hb (by omega))
    generalize indexf a b c = m at *
    subst em
    rw [between_iter hc ha h1 hm]
    have e2 : (some a :: ((List.range (m - 1)).map fun j => (nextEl c)^[j + 1] a).map some) =
        (0 :: (List.range (m - 1)).map (· + 1)).map fun j => some ((nextEl c)^[j] a) := by
      rw [List.map_cons, List.map_map, List.map_map]
      rfl
    rw [e2]
    refine Blk_mono (run_blk hc hv ha _
      (List.pairwise_cons.2 ⟨fun j hj => ?_, range_succ_pw _⟩) (lo := 0) (hi := m)
      (fun j hj => ?_)) (by omega) (Nat.le_refl _)
    · obtain ⟨j', -, rfl⟩ := List.mem_map.1 hj
      omega
    · rcases List.mem_cons.1 hj with rfl | hj
      · omega
      · obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hj
        have := List.mem_range.1 hj'
        omega

/-- The stretch from the vertex after `a` up to `b`. -/
theorem arc_tail (hc : c.Nodup) (hv : v ∈ c) {a b : ℕ} (ha : a ∈ c) (hb : b ∈ c)
    (h : dIdx c v a + indexf a b c < c.length) :
    Blk c v (if a = b then [] else (Tame.between c a b).map some ++ [some b])
      (dIdx c v a + 1) (dIdx c v a + indexf a b c + 1) := by
  by_cases e : a = b
  · simp only [e, ↓reduceIte]
    rw [indexf_self hc hb, Nat.add_zero]
    exact Blk_empty (by simp) _
  · simp only [e, ↓reduceIte]
    obtain ⟨hm, em⟩ := indexf_spec hc ha hb
    have h1 : 1 ≤ indexf a b c := by
      by_contra hc0
      exact e (indexf_eq_zero hc ha hb (by omega))
    generalize indexf a b c = m at *
    subst em
    rw [between_iter hc ha h1 hm]
    have e2 : (((List.range (m - 1)).map fun j => (nextEl c)^[j + 1] a).map some ++
        [some ((nextEl c)^[m] a)]) =
        ((List.range (m - 1)).map (· + 1) ++ [m]).map fun j => some ((nextEl c)^[j] a) := by
      rw [List.map_append, List.map_map, List.map_map]
      rfl
    rw [e2]
    have hpw : ((List.range (m - 1)).map (· + 1) ++ [m]).Pairwise (· < ·) := by
      rw [List.pairwise_append]
      refine ⟨range_succ_pw _, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
      obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hx
      have := List.mem_range.1 hj'
      rw [List.mem_singleton.1 hy]
      omega
    refine Blk_mono (run_blk hc hv ha _ hpw (lo := 1) (hi := m + 1) (fun j hj => ?_))
      (Nat.le_refl _) (by omega)
    rcases List.mem_append.1 hj with hj | hj
    · obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hj
      have := List.mem_range.1 hj'
      omega
    · rw [List.mem_singleton.1 hj]
      omega

/-- The position of the last vertex of the triples. -/
theorem cgap_last (hc : c.Nodup) (hv : v ∈ c) : ∀ (uvns : List (ℕ × ℕ × ℕ)) (w : ℕ)
    (d : ℕ × ℕ × ℕ), d.2.1 = w → w ∈ c → (∀ t ∈ uvns, t.1 ∈ c ∧ t.2.1 ∈ c ∧ t.1 ≠ t.2.1) →
    dIdx c v w + cgap c w uvns < c.length →
    dIdx c v (uvns.getLastD d).2.1 = dIdx c v w + cgap c w uvns ∧
      (uvns.getLastD d).2.1 ∈ c := by
  intro uvns
  induction uvns with
  | nil =>
    intro w d hd hw _ _
    show dIdx c v d.2.1 = dIdx c v w + 0 ∧ d.2.1 ∈ c
    rw [hd]
    exact ⟨rfl, hw⟩
  | cons t rest ih =>
    intro w d hd hw ht hlt
    obtain ⟨u, v0, n⟩ := t
    obtain ⟨hu, hv0, -⟩ := ht (u, v0, n) List.mem_cons_self
    have hu : u ∈ c := hu
    have hv0 : v0 ∈ c := hv0
    simp only [cgap] at hlt ⊢
    have e1 := D_add hc hv hw hu (by omega)
    have e2 := D_add hc hv hu hv0 (by omega)
    have := ih v0 (u, v0, n) rfl hv0 (fun t' ht' => ht t' (List.mem_cons_of_mem _ ht'))
      (by omega)
    rw [List.getLastD_cons]
    exact ⟨by omega, this.2⟩

/-- `dest_triple0` adds a block of entries with increasing positions. -/
theorem dt_blk (hc : c.Nodup) (hv : v ∈ c) : ∀ (uvns : List (ℕ × ℕ × ℕ))
    (sofar : List (Option ℕ)) (w : ℕ), sofar.getLast? = some (some w) → w ∈ c →
    (∀ t ∈ uvns, t.1 ∈ c ∧ t.2.1 ∈ c ∧ t.1 ≠ t.2.1) →
    dIdx c v w + cgap c w uvns < c.length →
    ∃ Y, destTriple0 c sofar uvns = sofar ++ Y ∧
      Blk c v Y (dIdx c v w + 1) (dIdx c v w + cgap c w uvns + 1) := by
  intro uvns
  induction uvns with
  | nil =>
    intro sofar w _ _ _ _
    refine ⟨[], by simp [destTriple0], ?_⟩
    exact Blk_mono (Blk_empty (by simp) (dIdx c v w + 1)) (Nat.le_refl _) (by simp [cgap])
  | cons t rest ih =>
    intro sofar w hl hw ht hlt
    obtain ⟨u, v0, n⟩ := t
    obtain ⟨hu, hv0, huv⟩ := ht (u, v0, n) List.mem_cons_self
    have hu : u ∈ c := hu
    have hv0 : v0 ∈ c := hv0
    have huv : u ≠ v0 := huv
    simp only [cgap] at hlt ⊢
    have hne : ¬ sofar = [] := by
      intro e
      rw [e] at hl
      cases hl
    have hu0 : (sofar.getLastD none).getD 0 = w := by
      rw [List.getLastD_eq_getLast?, hl]
      rfl
    have e1 := D_add hc hv hw hu (by omega)
    have e2 := D_add hc hv hu hv0 (by omega)
    have h1 : 1 ≤ indexf u v0 c := by
      by_contra h0
      exact huv (indexf_eq_zero hc hu hv0 (by omega))
    have key : ∃ T : List (Option ℕ), destTriple0 c sofar ((u, v0, n) :: rest) =
        destTriple0 c (sofar ++ (T ++ List.replicate n none) ++ [some v0]) rest ∧
        Blk c v T (dIdx c v w + 1) (dIdx c v u + 1) := by
      by_cases h2 : w = u
      · refine ⟨[], ?_, ?_⟩
        · simp only [destTriple0, hne, hu0, h2, ↓reduceIte, List.append_assoc, List.nil_append]
        · rw [h2]
          exact Blk_empty (by simp) _
      by_cases h3 : nextEl c w = u
      · refine ⟨[some u], ?_, ?_⟩
        · simp only [destTriple0, hne, hu0, h2, h3, ↓reduceIte, List.append_assoc]
        · have := indexf_next hc hw (length_of_ne hc hw hu h2)
          rw [h3] at this
          exact Blk_mono (Blk_single u) (by omega) (Nat.le_refl _)
      · refine ⟨(Tame.between c w u).map some ++ [some u], ?_, ?_⟩
        · simp only [destTriple0, hne, hu0, h2, h3, ↓reduceIte, List.append_assoc]
        · have := arc_tail hc hv hw hu (by omega)
          simp only [h2, ↓reduceIte] at this
          exact Blk_mono this (Nat.le_refl _) (by omega)
    obtain ⟨T, e, hT⟩ := key
    obtain ⟨Y', eY, hY⟩ := ih (sofar ++ (T ++ List.replicate n none) ++ [some v0]) v0
      (by rw [List.getLast?_concat]) hv0 (fun t' ht' => ht t' (List.mem_cons_of_mem _ ht'))
      (by omega)
    refine ⟨T ++ List.replicate n none ++ [some v0] ++ Y', ?_, ?_⟩
    · rw [e, eY]
      simp only [List.append_assoc]
    · have b1 := Blk_append hT
        (Blk_empty (c := c) (v := v) (Y := List.replicate n none) (by simp) (dIdx c v u + 1))
        (by omega) (Nat.le_refl _)
      have b2 := Blk_append b1
        (Blk_mono (Blk_single (c := c) (v := v) v0) (by omega : dIdx c v u + 1 ≤ dIdx c v v0)
          (Nat.le_refl _)) (by omega) (by omega)
      have b3 := Blk_append b2 hY (by omega) (by omega)
      exact Blk_mono b3 (Nat.le_refl _) (by omega)

/-- The entries of `dest_triple_full` have increasing positions when the way along the triples
does not go around `c` more than once. -/
theorem dtf_sorted (hc : c.Nodup) (hv : v ∈ c) {u v0 n : ℕ} {rest : List (ℕ × ℕ × ℕ)}
    (hu : u ∈ c) (hv0 : v0 ∈ c) (huv : u ≠ v0)
    (hrest : ∀ t ∈ rest, t.1 ∈ c ∧ t.2.1 ∈ c ∧ t.1 ≠ t.2.1)
    (NW : indexf v u c + indexf u v0 c + cgap c v0 rest +
      indexf (rest.getLastD (u, v0, n)).2.1 (prevEl c v) c < c.length) :
    (((destTripleFull c v ((u, v0, n) :: rest)).filterMap id).map (dIdx c v)).Pairwise
      (· < ·) := by
  have hD0 : dIdx c v v = 0 := indexf_self hc hv
  have e1 : dIdx c v u = indexf v u c := rfl
  have e2 := D_add hc hv hu hv0 (by omega)
  obtain ⟨eL, hLm⟩ := cgap_last hc hv rest v0 (u, v0, n) rfl hv0 hrest (by omega)
  have h1 : 1 ≤ indexf u v0 c := by
    by_contra h0
    exact huv (indexf_eq_zero hc hu hv0 (by omega))
  have e0 : destTriple0 c [] ((u, v0, n) :: rest) =
      destTriple0 c ([some u] ++ List.replicate n none ++ [some v0]) rest := by
    simp [destTriple0]
  obtain ⟨Y', eY, hY⟩ := dt_blk hc hv rest ([some u] ++ List.replicate n none ++ [some v0]) v0
    (by rw [List.getLast?_concat]) hv0 hrest (by omega)
  have bi := Blk_mono (arc_init hc hv hv hu (by omega)) (Nat.le_refl _)
    (by omega : dIdx c v v + indexf v u c ≤ dIdx c v u)
  have bf := arc_tail hc hv hLm (prevEl_mem hc hv) (by omega)
  have b1 := Blk_append bi (Blk_single u) (by omega) (by omega)
  have b2 := Blk_append b1
    (Blk_empty (c := c) (v := v) (Y := List.replicate n none) (by simp) (dIdx c v u + 1))
    (by omega) (Nat.le_refl _)
  have b3 := Blk_append b2
    (Blk_mono (Blk_single (c := c) (v := v) v0) (by omega : dIdx c v u + 1 ≤ dIdx c v v0)
      (Nat.le_refl _)) (by omega) (by omega)
  have b4 := Blk_append b3 hY (by omega) (by omega)
  have b5 := Blk_append b4 (Blk_mono bf (by omega) (Nat.le_refl _)) (by omega) (by omega)
  have hfull : destTripleFull c v ((u, v0, n) :: rest) =
      (if v = u then [] else some v :: (Tame.between c v u).map some) ++ [some u] ++
        List.replicate n none ++ [some v0] ++ Y' ++
      (if (rest.getLastD (u, v0, n)).2.1 = prevEl c v then []
        else (Tame.between c (rest.getLastD (u, v0, n)).2.1 (prevEl c v)).map some ++
          [some (prevEl c v)]) := by
    rw [dtf_eq, e0, eY, List.getLastD_cons]
    simp only [List.append_assoc]
    rfl
  rw [hfull]
  exact b5.1

end

end Kepler.Sample
