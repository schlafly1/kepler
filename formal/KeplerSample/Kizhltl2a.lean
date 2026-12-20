/-
The first half of the main statement, stage 17: the points of the packing in a cell
(towards `KIZHLTL2` of `packing/KIZHLTL.hl`).

* `mcell_sub_voronoi`: a point of `mcell i V ul`, `1 ≤ i ≤ 4`, is in the closed Voronoi cell of
  one of the first `i` points of `ul`;
* `mem_V_mcell`: a point of the packing in `mcell i V ul` is one of the first `i` points;
* `take_mem_mcell`: the first `i` points of `ul` are in `mcell i V ul`, when it is not empty;
* `VX_eq`: `VX V X = V ∩ X` for a cell `X` that is not null (so that the vertices of a cell do
  not depend on the choice of `cell_params`);
* `mcell_diam`: two points of a cell are at a distance less than `8`.
The proofs are not Flyspeck's.
-/
import KeplerSample.Kizhltl1

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

theorem mcell_sub_voronoi {V : Set Space} (hP : Packing V) {ul : List Space}
    (hb : BarV V 3 ul) {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ 4) {x : Space}
    (hx : x ∈ mcell i V ul) : ∃ v ∈ ul.take i, x ∈ voronoiClosed V v := by
  obtain ⟨vl, -, hbv, -, hxr, hpt⟩ := mcell_sub_rogers hP hb hi hx
  refine ⟨vl.headI, ?_, rogers_subset_voronoiClosed hbv hxr⟩
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  exact hpt.mem_iff.1 (headI_mem_take hbv.ne_nil j)

theorem mcell_zero (V : Set Space) (l : List Space) : mcell 0 V l = mcell0 V l := by
  simp [mcell]

theorem mem_V_mcell {V : Set Space} (hP : Packing V) {ul : List Space} (hb : BarV V 3 ul)
    {i : ℕ} (hi : i ≤ 4) {w : Space} (hw : w ∈ V) (hwX : w ∈ mcell i V ul) :
    1 ≤ i ∧ w ∈ ul.take i := by
  have key : ∀ v, w ∈ voronoiClosed V v → w = v := fun v h => by
    have := h w hw
    rw [dist_self] at this
    exact dist_le_zero.1 this
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · exfalso
    rw [mcell_zero] at hwX
    have := key _ (rogers_subset_voronoiClosed hb hwX.1)
    exact hwX.2 (by rw [← this]; exact mem_ball_self (Real.sqrt_pos.2 (by norm_num)))
  · obtain ⟨v, hv, hx⟩ := mcell_sub_voronoi hP hb hpos hi hwX
    exact ⟨hpos, by rw [key v hx]; exact hv⟩

theorem hl_take_of_nonempty {V : Set Space} {ul : List Space} (hb : BarV V 3 ul) {i : ℕ}
    (hi2 : 2 ≤ i) (hi : i ≤ 4) (hne : (mcell i V ul).Nonempty) : hl (ul.take i) < √2 := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := Marchal1.BARV_3_EXPLICIT V ul hb
  obtain ⟨x, hx⟩ := hne
  have hm2 : ∀ l : List Space, mcell 2 V l = mcell2 V l := fun l => by simp [mcell]
  have hm3 : ∀ l : List Space, mcell 3 V l = mcell3 V l := fun l => by simp [mcell]
  interval_cases i
  · show hl [u0, u1] < √2
    rw [hm2, mcell2_explicit] at hx
    by_contra hc
    rw [if_neg (fun h => hc h.1)] at hx
    exact hx
  · show hl [u0, u1, u2] < √2
    rw [hm3, mcell3_explicit] at hx
    by_contra hc
    rw [if_neg (fun h => hc h.1)] at hx
    exact hx
  · show hl [u0, u1, u2, u3] < √2
    rw [mcell_ge_four le_rfl V _] at hx
    unfold mcell4 at hx
    by_contra hc
    rw [if_neg hc] at hx
    exact hx

theorem take_mem_mcell {V : Set Space} (hP : Packing V) {ul : List Space} (hb : BarV V 3 ul)
    {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ 4) (hne : (mcell i V ul).Nonempty) {u : Space}
    (hu : u ∈ ul.take i) : u ∈ mcell i V ul := by
  classical
  by_cases h1 : i = 1
  · subst h1
    have := head_mem_mcell hb one_ne_zero hne
    obtain ⟨u0, u1, u2, u3, rfl⟩ := Marchal1.BARV_3_EXPLICIT V ul hb
    have e : u = u0 := by simpa using hu
    rw [e]
    exact this
  have hh := hl_take_of_nonempty hb (by omega) hi hne
  have hlen : (ul.take i).length = i := by rw [List.length_take, hb.1]; omega
  obtain ⟨vl, hvl⟩ : ∃ vl, vl = (u :: (ul.take i).erase u) ++ ul.drop i := ⟨_, rfl⟩
  have hlen2 : (u :: (ul.take i).erase u).length = i := by
    rw [List.length_cons, List.length_erase_of_mem hu, hlen]; omega
  have hp : (vl.take i).Perm (ul.take i) := by
    rw [hvl, List.take_left' hlen2]
    exact (List.perm_cons_erase hu).symm
  have hd : vl.drop i = ul.drop i := by rw [hvl, List.drop_left' hlen2]
  have hbv := barV_rearr hP hb hi1 hh hp hd
  have e := RVFXZBU hP hb hp hd
  have := head_mem_mcell hbv (i := i) (by omega) (by rw [e]; exact hne)
  rw [e, hvl] at this
  exact this

/-- The vertices of a cell that is not null are the points of the packing in the cell. -/
theorem VX_eq {V : Set Space} (hP : Packing V) {X : Set Space} (hX : X ∈ mcellSet V)
    (hn : ¬ NullSet X) : VX V X = V ∩ X := by
  obtain ⟨k, ul, rfl, hb⟩ := hX
  have hex : ∃ p : ℕ × List Space, p.1 ≤ 4 ∧ BarV V 3 p.2 ∧ mcell k V ul = mcell p.1 V p.2 := by
    rcases le_total k 4 with h | h
    · exact ⟨(k, ul), h, hb, rfl⟩
    · exact ⟨(4, ul), le_rfl, hb, by rw [mcell_ge_four h, mcell_ge_four le_rfl]⟩
  have hspec := Classical.epsilon_spec hex
  obtain ⟨p, hp⟩ : ∃ p, p = cellParams V (mcell k V ul) := ⟨_, rfl⟩
  have hspec' : p.1 ≤ 4 ∧ BarV V 3 p.2 ∧ mcell k V ul = mcell p.1 V p.2 := by
    rw [hp]; exact hspec
  obtain ⟨h4, hbp, hXe⟩ := hspec'
  have hne : (mcell p.1 V p.2).Nonempty := by
    rw [← hXe]
    by_contra h
    exact hn (by rw [NullSet, not_nonempty_iff_eq_empty.1 h]; exact measure_empty)
  unfold VX
  rw [if_neg hn, ← hp]
  by_cases h0 : p.1 = 0
  · rw [if_pos h0]
    symm
    rw [eq_empty_iff_forall_notMem]
    rintro w ⟨hw, hwX⟩
    rw [hXe] at hwX
    have := (mem_V_mcell hP hbp h4 hw hwX).1
    omega
  · rw [if_neg h0, truncateSimplex_eq_take (by rw [hbp.1]; omega)]
    have e : p.1 - 1 + 1 = p.1 := by omega
    rw [e]
    ext w
    constructor
    · intro hw
      exact ⟨hbp.subset (List.mem_of_mem_take hw), by
        rw [hXe]; exact take_mem_mcell hP hbp (by omega) h4 hne hw⟩
    · rintro ⟨hw, hwX⟩
      rw [hXe] at hwX
      exact (mem_V_mcell hP hbp h4 hw hwX).2

theorem mcell_near {V : Set Space} (hP : Packing V) (hS : Saturated V) {ul : List Space}
    (hb : BarV V 3 ul) {i : ℕ} (hi : i ≤ 4) {y : Space} (hy : y ∈ mcell i V ul) :
    ∃ v ∈ ul, dist y v < 2 := by
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · rw [mcell_zero] at hy
    refine ⟨ul.headI, ?_, dist_lt_of_mem_voronoiClosed hS (rogers_subset_voronoiClosed hb hy.1)⟩
    obtain ⟨u0, u1, u2, u3, rfl⟩ := Marchal1.BARV_3_EXPLICIT V ul hb
    simp
  · obtain ⟨v, hv, hx⟩ := mcell_sub_voronoi hP hb hpos hi hy
    exact ⟨v, List.mem_of_mem_take hv, dist_lt_of_mem_voronoiClosed hS hx⟩

/-- Two points of a cell are at a distance less than `8`. -/
theorem mcell_diam {V : Set Space} (hP : Packing V) (hS : Saturated V) {X : Set Space}
    (hX : X ∈ mcellSet V) {x y : Space} (hx : x ∈ X) (hy : y ∈ X) : dist x y < 8 := by
  obtain ⟨k, ul, rfl, hb⟩ := hX
  have red : mcell k V ul = mcell (min k 4) V ul := by
    rcases le_total k 4 with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, mcell_ge_four h V ul, mcell_ge_four le_rfl V ul]
  rw [red] at hx hy
  obtain ⟨v, hv, h1⟩ := mcell_near hP hS hb (min_le_right _ _) hx
  obtain ⟨w, hw, h2⟩ := mcell_near hP hS hb (min_le_right _ _) hy
  have := barV_dist_lt hS hb hv hw
  linarith [dist_triangle x v y, dist_triangle v w y, dist_comm y w]

end Kepler.Sample
