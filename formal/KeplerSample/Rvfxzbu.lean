/-
The first half of the main statement, stage 15: a cell does not change when the first points of
its list are rearranged (`packing/RVFXZBU.hl`).

Flyspeck's statement is `mcell i V (left_action_list p ul) = mcell i V ul` for `p` a permutation
of `0..i-1`.  Here the rearranged list is a list `vl` with `(vl.take i).Perm (ul.take i)` and
`vl.drop i = ul.drop i`.

* `hl_congr`, `voronoiList_congr`: `hl` and `voronoi_list` depend on the set of the points only;
* `mxi_explicit`, `mcell2_explicit`, `mcell3_explicit`;
* `om1_swap`, `om2_perm`: the points `ω1`, `ω2` of a rearranged list;
* `equidist_tw2`: the points of the segment from `ω2` to `ω3` are at equal distances from the
  first three points;
* `mcell2_swap`, `mcell3_perm`, `RVFXZBU`.
The proofs are not Flyspeck's.
-/
import KeplerSample.Wqprrdy

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

theorem hl_congr {l l' : List Space} (h : ∀ v, v ∈ l ↔ v ∈ l') : hl l = hl l' := by
  show radV {v | v ∈ l} = radV {v | v ∈ l'}
  rw [show {v : Space | v ∈ l} = {v | v ∈ l'} from Set.ext h]

theorem voronoiList_congr (V : Set Space) {l l' : List Space} (h : ∀ v, v ∈ l ↔ v ∈ l') :
    voronoiList V l = voronoiList V l' := by
  show voronoiSet V {v | v ∈ l} = voronoiSet V {v | v ∈ l'}
  rw [show {v : Space | v ∈ l} = {v | v ∈ l'} from Set.ext h]

theorem mxi_explicit (V : Set Space) (a b c d : Space) :
    mxi V [a, b, c, d] = if hl [a, b, c] ≥ √2 then om2 V a b c
      else Classical.epsilon fun p =>
        p ∈ convexHull ℝ {om2 V a b c, om3 V a b c d} ∧ dist p a = √2 := by
  obtain ⟨-, -, e2, e3⟩ := omega_explicit V a b c d
  have ht : truncateSimplex 2 [a, b, c, d] = [a, b, c] := by
    rw [truncateSimplex_eq_take (by simp)]; rfl
  unfold mxi
  rw [ht, e2, e3]
  rfl

theorem mcell2_explicit (V : Set Space) (a b c d : Space) :
    mcell2 V [a, b, c, d] = if hl [a, b] < √2 ∧ √2 ≤ hl [a, b, c, d] then
      rconeGe a b (hl [a, b] / √2) ∩ rconeGe b a (hl [a, b] / √2) ∩
        affGe {a, b} {mxi V [a, b, c, d], om3 V a b c d} else ∅ := by
  obtain ⟨-, -, -, e3⟩ := omega_explicit V a b c d
  have ht : truncateSimplex 1 [a, b, c, d] = [a, b] := by
    rw [truncateSimplex_eq_take (by simp)]; rfl
  unfold mcell2
  rw [ht, e3]
  rfl

theorem mcell3_explicit (V : Set Space) (a b c d : Space) :
    mcell3 V [a, b, c, d] = if hl [a, b, c] < √2 ∧ √2 ≤ hl [a, b, c, d] then
      convexHull ℝ ({v | v ∈ [a, b, c]} ∪ {mxi V [a, b, c, d]}) else ∅ := by
  have ht : truncateSimplex 2 [a, b, c, d] = [a, b, c] := by
    rw [truncateSimplex_eq_take (by simp)]; rfl
  unfold mcell3
  rw [ht]

/-- The point `ω1` of a list and of the list with the first two points exchanged. -/
theorem om1_swap {V : Set Space} (hP : Packing V) {u0 u1 u2 u3 : Space}
    (hb : BarV V 3 [u0, u1, u2, u3]) (h1 : hl [u0, u1] < √2) : om1 V u1 u0 = om1 V u0 u1 := by
  have hb1 : BarV V 1 [u0, u1] := hb.of_prefix ⟨[u2, u3], rfl⟩ rfl
  have hsw : [u1, u0].Perm [u0, u1] := List.Perm.swap u0 u1 []
  obtain ⟨hb1', hh', -⟩ := YIFVQDV hP hb1 h1 hsw
  obtain ⟨c, R, hc⟩ := isCC_take hb1 (le_refl 1)
  have ea := omegaListN_eq hP hb1 h1 1 le_rfl c R hc
  have hset : {v : Space | v ∈ ([u1, u0] : List Space).take (1 + 1)} =
      {v | v ∈ ([u0, u1] : List Space).take (1 + 1)} := by
    ext v
    show v ∈ [u1, u0] ↔ v ∈ [u0, u1]
    exact hsw.mem_iff
  have eb := omegaListN_eq hP hb1' (by rw [hh']; exact h1) 1 le_rfl c R (by rw [hset]; exact hc)
  rw [← omega_explicit2 V u1 u0, ← omega_explicit2 V u0 u1, ea, eb]

/-- The point `ω2` of a rearrangement of three points. -/
theorem om2_perm {V : Set Space} (hP : Packing V) {u0 u1 u2 u3 v0 v1 v2 : Space}
    (hb : BarV V 3 [u0, u1, u2, u3]) (h2 : hl [u0, u1, u2] < √2)
    (hp : [v0, v1, v2].Perm [u0, u1, u2]) : om2 V v0 v1 v2 = om2 V u0 u1 u2 := by
  have hb2 : BarV V 2 [u0, u1, u2] := hb.of_prefix ⟨[u3], rfl⟩ rfl
  obtain ⟨hb2', hh', -⟩ := YIFVQDV hP hb2 h2 hp
  obtain ⟨c, R, hc⟩ := isCC_take hb2 (le_refl 2)
  have ea := omegaListN_eq hP hb2 h2 2 le_rfl c R hc
  have hset : {v : Space | v ∈ ([v0, v1, v2] : List Space).take (2 + 1)} =
      {v | v ∈ ([u0, u1, u2] : List Space).take (2 + 1)} := by
    ext v
    show v ∈ [v0, v1, v2] ↔ v ∈ [u0, u1, u2]
    exact hp.mem_iff
  have eb := omegaListN_eq hP hb2' (by rw [hh']; exact h2) 2 le_rfl c R (by rw [hset]; exact hc)
  rw [← (omega_explicit3 V v0 v1 v2).2, ← (omega_explicit3 V u0 u1 u2).2, ea, eb]

/-- The points of the segment from `ω2` to `ω3` are at equal distances from the first three
points. -/
theorem equidist_tw2 {V : Set Space} {u0 u1 u2 u3 : Space} (hb : BarV V 3 [u0, u1, u2, u3])
    {p : Space} (hp : p ∈ convexHull ℝ {om2 V u0 u1 u2, om3 V u0 u1 u2 u3}) {w : Space}
    (hw : w ∈ [u0, u1, u2]) : dist p w = dist p u0 := by
  obtain ⟨-, -, -, -, t5, -, -, -, -, -⟩ := tower hb
  have hV : ∀ v ∈ [u0, u1, u2, u3], v ∈ V := fun v h => hb.subset h
  exact equidist_of_mem_voronoiList (V := V) (vl := [u0, u1, u2])
    (fun v hv => hV v (by
      have : v ∈ [u0, u1, u2] := hv
      simp at this ⊢
      tauto)) (t5 hp) (u0 := u0) (by simp) w hw

theorem mcell2_swap {V : Set Space} (hP : Packing V) {u0 u1 u2 u3 : Space}
    (hb : BarV V 3 [u0, u1, u2, u3]) :
    mcell2 V [u1, u0, u2, u3] = mcell2 V [u0, u1, u2, u3] := by
  have hsw : [u1, u0].Perm [u0, u1] := List.Perm.swap u0 u1 []
  have hl2 : hl [u1, u0] = hl [u0, u1] := hl_congr fun v => hsw.mem_iff
  have hl3 : hl [u1, u0, u2] = hl [u0, u1, u2] :=
    hl_congr fun v => (hsw.append_right [u2]).mem_iff
  have hl4 : hl [u1, u0, u2, u3] = hl [u0, u1, u2, u3] :=
    hl_congr fun v => (hsw.append_right [u2, u3]).mem_iff
  rw [mcell2_explicit, mcell2_explicit, hl2, hl4]
  by_cases hc : hl [u0, u1] < √2 ∧ √2 ≤ hl [u0, u1, u2, u3]
  swap
  · rw [if_neg hc, if_neg hc]
  rw [if_pos hc, if_pos hc]
  have e1 := om1_swap hP hb hc.1
  have e2 : om2 V u1 u0 u2 = om2 V u0 u1 u2 := by
    unfold om2
    rw [e1, voronoiList_congr V (l := [u1, u0, u2]) (l' := [u0, u1, u2])
      fun v => (hsw.append_right [u2]).mem_iff]
  have e3 : om3 V u1 u0 u2 u3 = om3 V u0 u1 u2 u3 := by
    unfold om3
    rw [e2, voronoiList_congr V (l := [u1, u0, u2, u3]) (l' := [u0, u1, u2, u3])
      fun v => (hsw.append_right [u2, u3]).mem_iff]
  have em : mxi V [u1, u0, u2, u3] = mxi V [u0, u1, u2, u3] := by
    rw [mxi_explicit, mxi_explicit, hl3, e2, e3]
    by_cases h : hl [u0, u1, u2] ≥ √2
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
      congr 1
      funext p
      exact propext (and_congr_right fun hp => by rw [equidist_tw2 hb hp (w := u1) (by simp)])
  rw [em, e3, inter_comm (rconeGe u1 u0 _) (rconeGe u0 u1 _), pair_comm u1 u0]

theorem mcell3_perm {V : Set Space} (hP : Packing V) {u0 u1 u2 u3 v0 v1 v2 : Space}
    (hb : BarV V 3 [u0, u1, u2, u3]) (hp : [v0, v1, v2].Perm [u0, u1, u2]) :
    mcell3 V [v0, v1, v2, u3] = mcell3 V [u0, u1, u2, u3] := by
  have hl3 : hl [v0, v1, v2] = hl [u0, u1, u2] := hl_congr fun v => hp.mem_iff
  have hl4 : hl [v0, v1, v2, u3] = hl [u0, u1, u2, u3] :=
    hl_congr fun v => (hp.append_right [u3]).mem_iff
  rw [mcell3_explicit, mcell3_explicit, hl3, hl4]
  by_cases hc : hl [u0, u1, u2] < √2 ∧ √2 ≤ hl [u0, u1, u2, u3]
  swap
  · rw [if_neg hc, if_neg hc]
  rw [if_pos hc, if_pos hc]
  have e2 := om2_perm hP hb hc.1 hp
  have e3 : om3 V v0 v1 v2 u3 = om3 V u0 u1 u2 u3 := by
    unfold om3
    rw [e2, voronoiList_congr V (l := [v0, v1, v2, u3]) (l' := [u0, u1, u2, u3])
      fun v => (hp.append_right [u3]).mem_iff]
  have em : mxi V [v0, v1, v2, u3] = mxi V [u0, u1, u2, u3] := by
    rw [mxi_explicit, mxi_explicit, hl3, if_neg (not_le.2 hc.1), if_neg (not_le.2 hc.1), e2, e3]
    congr 1
    funext p
    exact propext (and_congr_right fun hq => by
      rw [equidist_tw2 hb hq (w := v0) (hp.subset (by simp))])
  rw [em, show {v : Space | v ∈ [v0, v1, v2]} = {v | v ∈ [u0, u1, u2]} from
    Set.ext fun v => hp.mem_iff]

/-- Lemma [RVFXZBU]: a cell `mcell i V ul` does not change when the first `i` points of the list
are rearranged. -/
theorem RVFXZBU {V : Set Space} (hP : Packing V) {ul vl : List Space} (hb : BarV V 3 ul)
    {i : ℕ} (hp : (vl.take i).Perm (ul.take i)) (hd : vl.drop i = ul.drop i) :
    mcell i V vl = mcell i V ul := by
  have hpv : vl.Perm ul := by
    have h1 : (vl.take i ++ vl.drop i).Perm (ul.take i ++ ul.drop i) := by
      rw [hd]; exact hp.append_right _
    rwa [List.take_append_drop, List.take_append_drop] at h1
  have hvl : vl = vl.take i ++ ul.drop i := by
    rw [← hd, List.take_append_drop]
  obtain ⟨u0, u1, u2, u3, rfl⟩ := Marchal1.BARV_3_EXPLICIT V ul hb
  rcases i with _ | _ | _ | _ | i
  · have : vl = [u0, u1, u2, u3] := by simpa using hd
    rw [this]
  · have hp' : (vl.take 1).Perm [u0] := hp
    have ht : vl.take 1 = [u0] := List.perm_singleton.1 hp'
    have : vl = [u0, u1, u2, u3] := by rw [hvl, ht]; rfl
    rw [this]
  · have hp' : (vl.take 2).Perm [u0, u1] := hp
    obtain ⟨a, b, hab⟩ := List.length_eq_two.1 (by rw [hp'.length_eq]; rfl :
      (vl.take 2).length = 2)
    rw [hab] at hp'
    have hv : vl = [a, b, u2, u3] := by rw [hvl, hab]; rfl
    have hne := barV_ne hP hb
    have ha : a = u0 ∨ a = u1 := by simpa using hp'.subset (by simp : a ∈ [a, b])
    have hu0 : u0 = a ∨ u0 = b := by simpa using hp'.symm.subset (by simp : u0 ∈ [u0, u1])
    have hu1 : u1 = a ∨ u1 = b := by simpa using hp'.symm.subset (by simp : u1 ∈ [u0, u1])
    have hm2 : ∀ l : List Space, mcell 2 V l = mcell2 V l := fun l => by simp [mcell]
    rw [hv, hm2, hm2]
    rcases ha with ha | ha
    · have hb' : b = u1 := by
        rcases hu1 with h | h
        · exact absurd (ha.symm.trans h.symm) hne
        · exact h.symm
      rw [ha, hb']
    · have hb' : b = u0 := by
        rcases hu0 with h | h
        · exact absurd (h.trans ha) hne
        · exact h.symm
      rw [ha, hb']
      exact mcell2_swap hP hb
  · have hp' : (vl.take 3).Perm [u0, u1, u2] := hp
    obtain ⟨a, b, c, habc⟩ := List.length_eq_three.1 (by rw [hp'.length_eq]; rfl :
      (vl.take 3).length = 3)
    rw [habc] at hp'
    have hv : vl = [a, b, c, u3] := by rw [hvl, habc]; rfl
    have hm3 : ∀ l : List Space, mcell 3 V l = mcell3 V l := fun l => by simp [mcell]
    rw [hv, hm3, hm3]
    exact mcell3_perm hP hb hp'
  · rw [mcell_ge_four (by omega) V _, mcell_ge_four (by omega) V _]
    unfold mcell4
    rw [hl_congr fun v => hpv.mem_iff,
      show {v : Space | v ∈ vl} = {v | v ∈ [u0, u1, u2, u3]} from Set.ext fun v => hpv.mem_iff]

end Kepler.Sample
