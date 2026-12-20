/-
The first half of the main statement, stage 29: the cells at an edge as wedges (for
`OXLZLEZ`; in Flyspeck this is the content of `BDXKHTW`, `EWYBJUA` and `MCELL_IN_WEDGE`,
`packing/leaf_cell.hl` and `packing/OXLZLEZ3.hl`, with other proofs).

Near the middle of the edge `{u, v}` a cell at that edge is a wedge `aff_ge {u, v} {A, B}`
(`LocalWedge`, `cell_localWedge`), where `A`, `B` are `cellA`, `cellB`.  In terms of the
triple product, with the directions `y` from the axis:

* `wedges_disjoint`, `edge_cells_disjoint`: the open wedges of two different cells do not
  meet;
* `edge_wedge_cover`: every direction is in the closed wedge of a cell at the edge.
-/
import KeplerSample.EdgeForm

namespace Kepler.Sample
open Metric Set MeasureTheory Real Xnhpwab

local macro "tr" : tactic =>
  `(tactic| (simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, PiLp.neg_apply, smul_eq_mul]; ring))

/-! ### Wedges of directions -/

/-- The closed wedge at the axis `e` between the half planes of `a` and `b`, in either
orientation. -/
def wedgeC (e a b : Space) : Set Space :=
  {y | 0 ≤ triple e a b * triple e a y ∧ 0 ≤ triple e a b * triple e y b}

/-- The open wedge. -/
def wedgeO (e a b : Space) : Set Space :=
  {y | 0 < triple e a b * triple e a y ∧ 0 < triple e a b * triple e y b}

theorem wedgeO_subset_wedgeC {e a b : Space} : wedgeO e a b ⊆ wedgeC e a b :=
  fun _ hy => ⟨hy.1.le, hy.2.le⟩

theorem triple_inner_left (e a y : Space) : triple e a y = inner ℝ (cross e a) y := by tr

theorem triple_inner_right (e y b : Space) : triple e y b = inner ℝ (cross b e) y := by tr

theorem wedge_cont (e a b : Space) :
    Continuous (fun y : Space => triple e a b * triple e a y) ∧
      Continuous (fun y : Space => triple e a b * triple e y b) := by
  have h1 : (fun y : Space => triple e a b * triple e a y) =
      fun y => triple e a b * inner ℝ (cross e a) y := by
    funext y; rw [triple_inner_left e a y]
  have h2 : (fun y : Space => triple e a b * triple e y b) =
      fun y => triple e a b * inner ℝ (cross b e) y := by
    funext y; rw [triple_inner_right e y b]
  have c1 : Continuous fun y : Space => triple e a b * inner ℝ (cross e a) y :=
    by fun_prop
  have c2 : Continuous fun y : Space => triple e a b * inner ℝ (cross b e) y :=
    by fun_prop
  rw [h1, h2]
  exact ⟨c1, c2⟩

theorem isClosed_wedgeC (e a b : Space) : IsClosed (wedgeC e a b) := by
  obtain ⟨h1, h2⟩ := wedge_cont e a b
  have : wedgeC e a b = {y | 0 ≤ triple e a b * triple e a y} ∩
      {y | 0 ≤ triple e a b * triple e y b} := rfl
  rw [this]
  exact (isClosed_le continuous_const h1).inter (isClosed_le continuous_const h2)

theorem isOpen_wedgeO (e a b : Space) : IsOpen (wedgeO e a b) := by
  obtain ⟨h1, h2⟩ := wedge_cont e a b
  have : wedgeO e a b = {y | 0 < triple e a b * triple e a y} ∩
      {y | 0 < triple e a b * triple e y b} := rfl
  rw [this]
  exact (isOpen_lt continuous_const h1).inter (isOpen_lt continuous_const h2)

theorem wedgeC_scale {e a b y : Space} {s : ℝ} (hs : 0 < s) (t : ℝ) :
    s • y + t • e ∈ wedgeC e a b ↔ y ∈ wedgeC e a b := by
  have e1 : triple e a b * triple e a (s • y + t • e) = s * (triple e a b * triple e a y) := by
    tr
  have e2 : triple e a b * triple e (s • y + t • e) b = s * (triple e a b * triple e y b) := by
    tr
  show (0 ≤ triple e a b * triple e a (s • y + t • e) ∧
    0 ≤ triple e a b * triple e (s • y + t • e) b) ↔
    (0 ≤ triple e a b * triple e a y ∧ 0 ≤ triple e a b * triple e y b)
  rw [e1, e2, mul_nonneg_iff_of_pos_left hs, mul_nonneg_iff_of_pos_left hs]

theorem mem_affGe_iff_wedgeC {u v a b : Space} (hD : triple (v - u) (a - u) (b - u) ≠ 0)
    (x : Space) :
    x ∈ affGe {u, v} {a, b} ↔ x - u ∈ wedgeC (v - u) (a - u) (b - u) := by
  rcases lt_or_gt_of_ne hD with hneg | hpos
  · have hsw : triple (v - u) (b - u) (a - u) = -triple (v - u) (a - u) (b - u) := by tr
    have hpos' : 0 < triple (v - u) (b - u) (a - u) := by rw [hsw]; linarith
    rw [Set.pair_comm a b, mem_affGe_iff_wedgeT hpos']
    have s1 : triple (v - u) (b - u) (x - u) = -triple (v - u) (x - u) (b - u) := by tr
    have s2 : triple (v - u) (x - u) (a - u) = -triple (v - u) (a - u) (x - u) := by tr
    show (0 ≤ triple (v - u) (b - u) (x - u) ∧ 0 ≤ triple (v - u) (x - u) (a - u)) ↔
      (0 ≤ triple (v - u) (a - u) (b - u) * triple (v - u) (a - u) (x - u) ∧
        0 ≤ triple (v - u) (a - u) (b - u) * triple (v - u) (x - u) (b - u))
    rw [s1, s2]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith, by nlinarith⟩
  · rw [mem_affGe_iff_wedgeT hpos]
    show (0 ≤ triple (v - u) (a - u) (x - u) ∧ 0 ≤ triple (v - u) (x - u) (b - u)) ↔
      (0 ≤ triple (v - u) (a - u) (b - u) * triple (v - u) (a - u) (x - u) ∧
        0 ≤ triple (v - u) (a - u) (b - u) * triple (v - u) (x - u) (b - u))
    rw [mul_nonneg_iff_of_pos_left hpos, mul_nonneg_iff_of_pos_left hpos]

/-! ### Sets that are wedges near the middle of the axis -/

/-- `X` is the wedge `aff_ge {u, v} {A, B}` near the middle of `u`, `v`. -/
def LocalWedge (X : Set Space) (u v A B : Space) : Prop :=
  triple (v - u) (A - u) (B - u) ≠ 0 ∧ ∃ ε > 0,
    X ∩ ball (u + (1 / 2 : ℝ) • (v - u)) ε =
      affGe {u, v} {A, B} ∩ ball (u + (1 / 2 : ℝ) • (v - u)) ε

theorem local_mem_iff {X : Set Space} {u v A B : Space} {ε : ℝ}
    (hD : triple (v - u) (A - u) (B - u) ≠ 0)
    (heq : X ∩ ball (u + (1 / 2 : ℝ) • (v - u)) ε =
      affGe {u, v} {A, B} ∩ ball (u + (1 / 2 : ℝ) • (v - u)) ε)
    {y : Space} {s : ℝ} (hs : 0 < s) (hsy : s * ‖y‖ < ε) :
    u + (1 / 2 : ℝ) • (v - u) + s • y ∈ X ↔ y ∈ wedgeC (v - u) (A - u) (B - u) := by
  have hb : u + (1 / 2 : ℝ) • (v - u) + s • y ∈ ball (u + (1 / 2 : ℝ) • (v - u)) ε := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hs]
    exact hsy
  have hx := Set.ext_iff.1 heq (u + (1 / 2 : ℝ) • (v - u) + s • y)
  have e : u + (1 / 2 : ℝ) • (v - u) + s • y - u = s • y + (1 / 2 : ℝ) • (v - u) := by module
  constructor
  · intro h
    have := (hx.1 ⟨h, hb⟩).1
    rw [mem_affGe_iff_wedgeC hD, e, wedgeC_scale hs] at this
    exact this
  · intro h
    exact (hx.2 ⟨by rw [mem_affGe_iff_wedgeC hD, e, wedgeC_scale hs]; exact h, hb⟩).1

/-- The point of the image of a small ball of directions. -/
theorem dir_of_ball {m y x : Space} {s r : ℝ} (hs : 0 < s) (hx : x ∈ ball (m + s • y) (s * r)) :
    ∃ y', x = m + s • y' ∧ dist y' y < r := by
  refine ⟨(1 / s) • (x - m), ?_, ?_⟩
  · rw [smul_smul, mul_one_div_cancel hs.ne', one_smul]; abel
  · rw [mem_ball, dist_eq_norm] at hx
    have e : x - (m + s • y) = s • ((1 / s) • (x - m) - y) := by
      rw [smul_sub, smul_smul, mul_one_div_cancel hs.ne', one_smul]; abel
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos hs] at hx
    rw [dist_eq_norm]
    exact lt_of_mul_lt_mul_left hx hs.le

/-- The open wedges of two sets that meet in a null set do not meet. -/
theorem wedges_disjoint {X Y : Set Space} {u v A B A' B' : Space} (hXY : volume (X ∩ Y) = 0)
    (hX : LocalWedge X u v A B) (hY : LocalWedge Y u v A' B') :
    Disjoint (wedgeO (v - u) (A - u) (B - u)) (wedgeO (v - u) (A' - u) (B' - u)) := by
  rw [Set.disjoint_left]
  intro y hy1 hy2
  obtain ⟨hD1, ε1, hε1, heq1⟩ := hX
  obtain ⟨hD2, ε2, hε2, heq2⟩ := hY
  have hopen := (isOpen_wedgeO (v - u) (A - u) (B - u)).inter
    (isOpen_wedgeO (v - u) (A' - u) (B' - u))
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hopen y ⟨hy1, hy2⟩
  have hny := norm_nonneg y
  obtain ⟨s, hsd⟩ : ∃ s, s = min ε1 ε2 / (2 * (‖y‖ + δ + 1)) := ⟨_, rfl⟩
  have hden : 0 < 2 * (‖y‖ + δ + 1) := by linarith
  have hmin : 0 < min ε1 ε2 := lt_min hε1 hε2
  have hs : 0 < s := by rw [hsd]; exact div_pos hmin hden
  have hs1 : s * (2 * (‖y‖ + δ + 1)) = min ε1 ε2 := by rw [hsd]; field_simp
  have hball : ball (u + (1 / 2 : ℝ) • (v - u) + s • y) (s * δ) ⊆ X ∩ Y := by
    intro x hx
    obtain ⟨y', hxe, hd⟩ := dir_of_ball hs hx
    have hy'U := hsub (mem_ball.2 hd)
    have hn' : ‖y'‖ ≤ ‖y‖ + δ := by
      have := norm_sub_norm_le y' y
      rw [dist_eq_norm] at hd
      linarith
    have hsy : s * ‖y'‖ < min ε1 ε2 := by
      have h1 : s * ‖y'‖ ≤ s * (‖y‖ + δ) := mul_le_mul_of_nonneg_left hn' hs.le
      have h3 : 0 < s * (‖y‖ + δ + 2) := mul_pos hs (by linarith)
      nlinarith
    rw [hxe]
    exact ⟨(local_mem_iff hD1 heq1 hs (hsy.trans_le (min_le_left _ _))).2
        (wedgeO_subset_wedgeC hy'U.1),
      (local_mem_iff hD2 heq2 hs (hsy.trans_le (min_le_right _ _))).2
        (wedgeO_subset_wedgeC hy'U.2)⟩
  have hpos : 0 < volume (ball (u + (1 / 2 : ℝ) • (v - u) + s • y) (s * δ)) :=
    measure_ball_pos volume _ (mul_pos hs hδ)
  exact hpos.ne' (measure_mono_null hball hXY)

/-! ### The wedge of a cell -/

/-- The first point of the wedge of the cell `mcell k V ul` at its first edge. -/
noncomputable def cellA (V : Set Space) (k : ℕ) (ul : List Space) : Space :=
  if k = 2 then mxi V ul else ul.getD 2 0

/-- The second point of the wedge of the cell `mcell k V ul` at its first edge. -/
noncomputable def cellB (V : Set Space) (k : ℕ) (ul : List Space) : Space :=
  if k = 2 then omegaListN V ul 3 else if k = 3 then mxi V ul else ul.getD 3 0

set_option maxHeartbeats 1600000 in
/-- A cell is a wedge near the middle of its first edge. -/
theorem cell_localWedge {V : Set Space} (hP : Packing V) {u v c d : Space}
    (hb : BarV V 3 [u, v, c, d]) {k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ 4)
    (hn : ¬ NullSet (mcell k V [u, v, c, d])) :
    LocalWedge (mcell k V [u, v, c, d]) u v (cellA V k [u, v, c, d])
      (cellB V k [u, v, c, d]) := by
  have huv := barV_ne hP hb
  have hne := nonempty_of_not_null hn
  have hm2 : ∀ l : List Space, mcell 2 V l = mcell2 V l := fun l => by simp [mcell]
  have hm3 : ∀ l : List Space, mcell 3 V l = mcell3 V l := fun l => by simp [mcell]
  have h2pos : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have key : ∀ {X : Set Space} {A B : Space}, X ⊆ affGe {u, v} {A, B} → ¬ NullSet X →
      (triple (v - u) (A - u) (B - u) ≠ 0 → ∃ ε > 0,
        X ∩ ball (u + (1 / 2 : ℝ) • (v - u)) ε =
          affGe {u, v} {A, B} ∩ ball (u + (1 / 2 : ℝ) • (v - u)) ε) →
      LocalWedge X u v A B := by
    intro X A B hsub hnX hloc
    have hD : triple (v - u) (A - u) (B - u) ≠ 0 := fun h =>
      hnX (measure_mono_null hsub (affGe_null_of_triple huv h))
    exact ⟨hD, hloc hD⟩
  interval_cases k
  · -- `mcell2`
    have eA : cellA V 2 [u, v, c, d] = mxi V [u, v, c, d] := by rw [cellA, if_pos rfl]
    have eB : cellB V 2 [u, v, c, d] = om3 V u v c d := by
      rw [cellB, if_pos rfl, (omega_explicit V u v c d).2.2.2]
    rw [eA, eB, hm2]
    rw [hm2] at hn hne
    have hc : hl [u, v] < √2 ∧ √2 ≤ hl [u, v, c, d] := by
      by_contra hc
      obtain ⟨x, hx⟩ := hne
      rw [mcell2_explicit, if_neg hc] at hx
      exact hx
    rw [mcell2_explicit, if_pos hc] at hn ⊢
    refine key inter_subset_right hn fun _ => ?_
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = hl [u, v] / √2 := ⟨_, rfl⟩
    have ha0 : 0 ≤ a := by rw [ha, hl_pair]; positivity
    have ha1 : a < 1 := by rw [ha, div_lt_one h2pos]; exact hc.1
    have hd : 0 < dist u v := dist_pos.2 huv
    rw [← ha]
    refine ⟨dist u v / 2 * (1 - a) / (1 + a),
      div_pos (mul_pos (by linarith) (by linarith)) (by linarith), ?_⟩
    have hp' : u + (1 / 2 : ℝ) • (v - u) = v + (1 / 2 : ℝ) • (u - v) := by module
    ext x
    constructor
    · rintro ⟨⟨-, k3⟩, hx⟩
      exact ⟨k3, hx⟩
    · rintro ⟨k3, hx⟩
      refine ⟨⟨⟨ball_mid_sub_rconeGe ha0 hx, ?_⟩, k3⟩, hx⟩
      have hx' := hx
      rw [hp', dist_comm u v] at hx'
      exact ball_mid_sub_rconeGe ha0 hx'
  · -- `mcell3`
    have eA : cellA V 3 [u, v, c, d] = c := by rw [cellA, if_neg (by norm_num)]; rfl
    have eB : cellB V 3 [u, v, c, d] = mxi V [u, v, c, d] := by
      rw [cellB, if_neg (by norm_num), if_pos rfl]
    rw [eA, eB, hm3]
    rw [hm3] at hn hne
    have hc : hl [u, v, c] < √2 ∧ √2 ≤ hl [u, v, c, d] := by
      by_contra hc
      obtain ⟨x, hx⟩ := hne
      rw [mcell3_explicit, if_neg hc] at hx
      exact hx
    have hset : ({w | w ∈ [u, v, c]} ∪ {mxi V [u, v, c, d]} : Set Space) =
        {u, v, c, mxi V [u, v, c, d]} := by
      ext w
      simp only [mem_union, mem_setOf_eq, List.mem_cons, List.mem_nil_iff, or_false,
        mem_singleton_iff, mem_insert_iff]
      tauto
    rw [mcell3_explicit, if_pos hc, hset] at hn ⊢
    have hU : ({u, v} : Set Space) ∪ {c, mxi V [u, v, c, d]} = {u, v, c, mxi V [u, v, c, d]} := by
      rw [Set.insert_union, Set.singleton_union]
    have hsub := convexHull_subset_affGe (s := {u, v}) (t := {c, mxi V [u, v, c, d]})
      (Set.toFinite _)
    rw [hU] at hsub
    exact key hsub hn hull_eq_wedge_near
  · -- `mcell4`
    have eA : cellA V 4 [u, v, c, d] = c := by rw [cellA, if_neg (by norm_num)]; rfl
    have eB : cellB V 4 [u, v, c, d] = d := by
      rw [cellB, if_neg (by norm_num), if_neg (by norm_num)]; rfl
    rw [eA, eB]
    rw [mcell_ge_four le_rfl V _] at hn hne ⊢
    unfold mcell4 at hn hne ⊢
    have hh : hl [u, v, c, d] < √2 := by
      by_contra hc
      obtain ⟨x, hx⟩ := hne
      rw [if_neg hc] at hx
      exact hx
    have hset : ({w | w ∈ [u, v, c, d]} : Set Space) = {u, v, c, d} := by
      ext w
      simp only [mem_setOf_eq, List.mem_cons, List.mem_nil_iff, or_false, mem_singleton_iff,
        mem_insert_iff]
    rw [if_pos hh, hset] at hn ⊢
    have hU : ({u, v} : Set Space) ∪ {c, d} = {u, v, c, d} := by
      rw [Set.insert_union, Set.singleton_union]
    have hsub := convexHull_subset_affGe (s := {u, v}) (t := {c, d}) (Set.toFinite _)
    rw [hU] at hsub
    exact key hsub hn hull_eq_wedge_near

/-- The angle of a cell is the angle of its wedge. -/
theorem dihX_wedge {V : Set Space} (hP : Packing V) {u v c d : Space}
    (hb : BarV V 3 [u, v, c, d]) {k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ 4)
    (hn : ¬ NullSet (mcell k V [u, v, c, d])) :
    dihX V (mcell k V [u, v, c, d]) u v =
      dihV u v (cellA V k [u, v, c, d]) (cellB V k [u, v, c, d]) := by
  rw [dihX_form hP hb hk2 hk hn]
  interval_cases k <;> simp [cellA, cellB, dihu2, dihu3, dihu4]

/-- A cell at an edge is a wedge near the middle of the edge. -/
theorem edge_cell_wedge {V : Set Space} (hP : Packing V) {X : Set Space} (hX : X ∈ mcellSet V)
    {u v : Space} (he : ({u, v} : Set Space) ∈ edgeX V X) :
    ∃ A B, LocalWedge X u v A B ∧ dihX V X u v = dihV u v A B := by
  have hn := not_null_of_VX (mem_edgeX_iff.1 he).1
  obtain ⟨k, c, d, hk2, hk, hb, rfl⟩ := edge_cell_form hP hX he
  exact ⟨_, _, cell_localWedge hP hb hk2 hk hn, dihX_wedge hP hb hk2 hk hn⟩

/-- The open wedges of two different cells do not meet. -/
theorem edge_cells_disjoint {V : Set Space} (hP : Packing V) {X Y : Set Space}
    (hX : X ∈ mcellSet V) (hY : Y ∈ mcellSet V) (hne : X ≠ Y) {u v A B A' B' : Space}
    (hwX : LocalWedge X u v A B) (hwY : LocalWedge Y u v A' B') :
    Disjoint (wedgeO (v - u) (A - u) (B - u)) (wedgeO (v - u) (A' - u) (B' - u)) :=
  wedges_disjoint (mcell_aedisjoint hP hX hY hne) hwX hwY

/-! ### The cells cover the directions -/

/-- The cells of volume zero at a point of the packing. -/
theorem null_cells_at {V : Set Space} (hP : Packing V) (hS : Saturated V) {u : Space}
    (hu : u ∈ V) :
    volume (⋃ X ∈ {X | (X ∈ mcellSet V ∧ u ∈ X) ∧ NullSet X}, X) = 0 :=
  (measure_biUnion_null_iff ((cells_at_finite hP hS hu).subset
    (fun X (hX : X ∈ {X | (X ∈ mcellSet V ∧ u ∈ X) ∧ NullSet X}) => hX.1)).countable).2
    fun X hX => hX.2

/-- Near the middle of an edge the cells at the edge cover all but a null set. -/
theorem mid_cover_ae {V : Set Space} (hP : Packing V) (hS : Saturated V) {u v : Space}
    (hu : u ∈ V) (hv : v ∈ V) (huv : u ≠ v) (hlt : dist u v / 2 < √2) :
    ∃ ε > 0, ∀ p ∈ ball (u + (1 / 2 : ℝ) • (v - u)) ε,
      (∃ X, (X ∈ mcellSet V ∧ ({u, v} : Set Space) ∈ edgeX V X) ∧ p ∈ X) ∨
        p ∈ ⋃ X ∈ {X | (X ∈ mcellSet V ∧ u ∈ X) ∧ NullSet X}, X := by
  obtain ⟨ε1, hε1, hcov⟩ := mid_cells hP hS hu hv huv hlt
  refine ⟨ε1, hε1, fun p hp => ?_⟩
  obtain ⟨i, vl, hb, hpi, hui, hvi⟩ := hcov p hp
  have hXm : mcell i V vl ∈ mcellSet V := ⟨i, vl, rfl, hb⟩
  by_cases hn : NullSet (mcell i V vl)
  · right
    exact Set.mem_iUnion₂.2 ⟨_, ⟨⟨hXm, hui⟩, hn⟩, hpi⟩
  · left
    exact ⟨_, (edge_cell_iff hP hu hv huv _).2 ⟨hXm, hn, hui, hvi⟩, hpi⟩

set_option maxHeartbeats 1600000 in
/-- Every direction is in the closed wedge of a cell at the edge. -/
theorem edge_wedge_cover {V : Set Space} (hP : Packing V) (hS : Saturated V) {u v : Space}
    (hu : u ∈ V) (hv : v ∈ V) (huv : u ≠ v) (hlt : dist u v / 2 < √2) (y : Space) :
    ∃ X, X ∈ mcellSet V ∧ ({u, v} : Set Space) ∈ edgeX V X ∧
      ∀ A B, LocalWedge X u v A B → y ∈ wedgeC (v - u) (A - u) (B - u) := by
  classical
  by_contra hcon
  push Not at hcon
  have hSfin := edge_cells_finite hP hS hu hv huv
  have hny := norm_nonneg y
  obtain ⟨r, hr, hr1, hP'⟩ := exists_common_radius hSfin.toFinset
    (fun X r => ∀ y' ∈ ball y r, ∀ s : ℝ, 0 < s → s * (‖y‖ + 1) < r →
      u + (1 / 2 : ℝ) • (v - u) + s • y' ∉ X)
    (fun X hX => by
      obtain ⟨hXm, hXe⟩ := hSfin.mem_toFinset.1 hX
      obtain ⟨A, B, ⟨hD, ε, hε, heq⟩, hy⟩ := hcon X hXm hXe
      obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 (isClosed_wedgeC _ _ _).isOpen_compl y hy
      refine ⟨min (min δ ε) 1, lt_min (lt_min hδ hε) one_pos,
        fun r hr hle y' hy' s hs hsr hmem => ?_⟩
      have hd : dist y' y < r := mem_ball.1 hy'
      have h1 : r ≤ δ := hle.trans ((min_le_left _ _).trans (min_le_left _ _))
      have h2 : r ≤ ε := hle.trans ((min_le_left _ _).trans (min_le_right _ _))
      have h3 : r ≤ 1 := hle.trans (min_le_right _ _)
      have hn' : ‖y'‖ ≤ ‖y‖ + 1 := by
        have := norm_sub_norm_le y' y
        rw [dist_eq_norm] at hd
        linarith
      have hsy : s * ‖y'‖ < ε := by
        have := mul_le_mul_of_nonneg_left hn' hs.le
        linarith
      exact hsub (ball_subset_ball h1 hy') ((local_mem_iff hD heq hs hsy).1 hmem))
  obtain ⟨ε1, hε1, hcov⟩ := mid_cover_ae hP hS hu hv huv hlt
  obtain ⟨s, hsd⟩ : ∃ s, s = min r ε1 / (2 * (‖y‖ + 1)) := ⟨_, rfl⟩
  have hden : 0 < 2 * (‖y‖ + 1) := by linarith
  have hmin : 0 < min r ε1 := lt_min hr hε1
  have hs : 0 < s := by rw [hsd]; exact div_pos hmin hden
  have hs1 : s * (2 * (‖y‖ + 1)) = min r ε1 := by rw [hsd]; field_simp
  have hs2 : 0 < s * (‖y‖ + 1) := mul_pos hs (by linarith)
  have hsr : s * (‖y‖ + 1) < r := by
    have := min_le_left r ε1
    linarith
  have hsε : s * (‖y‖ + 1) < ε1 := by
    have := min_le_right r ε1
    linarith
  have hsub : ball (u + (1 / 2 : ℝ) • (v - u) + s • y) (s * r) ⊆
      ⋃ X ∈ {X | (X ∈ mcellSet V ∧ u ∈ X) ∧ NullSet X}, X := by
    intro x hx
    obtain ⟨y', hxe, hd⟩ := dir_of_ball hs hx
    have hn' : ‖y'‖ ≤ ‖y‖ + 1 := by
      have := norm_sub_norm_le y' y
      rw [dist_eq_norm] at hd
      linarith
    have hxb : x ∈ ball (u + (1 / 2 : ℝ) • (v - u)) ε1 := by
      rw [hxe, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hs]
      have := mul_le_mul_of_nonneg_left hn' hs.le
      linarith
    rcases hcov x hxb with ⟨X, hX, hxX⟩ | hN
    · rw [hxe] at hxX
      exact absurd hxX
        (hP' r hr le_rfl X (hSfin.mem_toFinset.2 hX) y' (mem_ball.2 hd) s hs hsr)
    · exact hN
  exact (measure_ball_pos volume _ (mul_pos hs hr)).ne'
    (measure_mono_null hsub (null_cells_at hP hS hu))

end Kepler.Sample
