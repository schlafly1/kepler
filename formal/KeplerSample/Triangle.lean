/-
Sample port, towards Flyspeck's `PIIJBJK` (`fan/Conforming.hl`), "a fully surrounded fan is
conforming".  First part: triangles that the fan does not enter.

Flyspeck proves `PIIJBJK` by induction over fans, adding diagonals to a face.  The proof here
does not change the fan.  It uses the triple product `triple a b c` (the determinant) throughout:

* `tri_expand`, Cramer's rule, and `plucker`, the Plücker relation for four vectors around an
  axis;
* `extreme_node`: in a fully surrounded fan the neighbours of a node do not all lie in a closed
  half space through the node;
* `tri_empty`: if two sides of a triangle are not crossed by the fan (`Side`) and no edge at
  their common corner points into the triangle, then no edge of the fan meets the open cone
  over the triangle.
-/
import KeplerSample.StandardFan

namespace Kepler.Sample
open Set Function Real

variable {V : Set Space} {E : Set (Set Space)}

local macro "tr" : tactic =>
  `(tactic| (simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]; ring))

/-! ### The triple product -/

theorem triple_rot (a b c : Space) : triple a b c = triple b c a := by tr

theorem triple_swap (a b c : Space) : triple a c b = -triple a b c := by tr

theorem triple_combo (a b x y : Space) (s t : ℝ) :
    triple a b (s • x + t • y) = s * triple a b x + t * triple a b y := by tr

/-- Cramer's rule. -/
theorem tri_expand (a b c y : Space) :
    triple a b c • y = triple b c y • a + triple c a y • b + triple a b y • c := by
  refine ext_inner_right ℝ fun z => ?_
  simp only [triple_coord, inner_coord, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem tri_expand' {a b c : Space} (hD : triple a b c ≠ 0) (y : Space) :
    y = (triple b c y / triple a b c) • a + (triple c a y / triple a b c) • b +
      (triple a b y / triple a b c) • c := by
  calc y = (triple a b c)⁻¹ • (triple a b c • y) := by
        rw [smul_smul, inv_mul_cancel₀ hD, one_smul]
    _ = _ := by
        rw [tri_expand a b c y, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
        simp only [div_eq_inv_mul]

/-- The Plücker relation around the axis `v`. -/
theorem plucker (v a b c d : Space) :
    triple v a c * triple v b d = triple v a b * triple v c d + triple v a d * triple v b c := by
  tr

theorem indep_of_triple {a b c : Space} (h : triple a b c ≠ 0) {s t : ℝ}
    (hq : s • a + t • b = 0) : s = 0 ∧ t = 0 := by
  have e1 : triple (s • a + t • b) b c = s * triple a b c := by tr
  have e2 : triple a (s • a + t • b) c = t * triple a b c := by tr
  rw [hq] at e1 e2
  rw [show triple (0 : Space) b c = 0 by tr] at e1
  rw [show triple a (0 : Space) c = 0 by tr] at e2
  exact ⟨(mul_eq_zero.1 e1.symm).resolve_right h, (mul_eq_zero.1 e2.symm).resolve_right h⟩

/-! ### Nodes and edges of a fan -/

/-- Two nodes on a ray from the origin are equal. -/
theorem node_ray (hfan : FAN 0 V E) {p q : Space} (hp : p ∈ V) (hq : q ∈ V) {t : ℝ}
    (ht : 0 ≤ t) (h : q = t • p) : p = q := by
  by_contra hne
  have h0 : (0 : Space) ∉ V := hfan.2.2.2.1
  have h0p : (0 : Space) ≠ p := fun h => h0 (h ▸ hp)
  have h0q : (0 : Space) ≠ q := fun h => h0 (h ▸ hq)
  have h7 := hfan.2.2.2.2.2 {p} {q} (Or.inr ⟨p, hp, rfl⟩) (Or.inr ⟨q, hq, rfl⟩)
  have hin : ({p} : Set Space) ∩ {q} = ∅ := by
    rw [singleton_inter_eq_empty]; simpa using hne
  rw [hin, affGe_empty] at h7
  have hmem : q ∈ affGe {0} {p} ∩ affGe {0} {q} :=
    ⟨by rw [h]; exact mem_affGe_single h0p ht, self_mem_affGe h0q⟩
  rw [h7] at hmem
  exact h0q (mem_singleton_iff.1 hmem).symm

theorem edge_facts (hfan : FAN 0 V E) {a b : Space} (hab : {a, b} ∈ E) :
    a ∈ V ∧ b ∈ V ∧ (0 : Space) ≠ a ∧ (0 : Space) ≠ b ∧ a ≠ b ∧ ¬ Collinear ℝ {0, a, b} := by
  have h0 : (0 : Space) ∉ V := hfan.2.2.2.1
  have haV : a ∈ V := hfan.1 ⟨{a, b}, hab, by simp⟩
  have hbV : b ∈ V := hfan.1 ⟨{a, b}, hab, by simp⟩
  refine ⟨haV, hbV, fun h => h0 (h ▸ haV), fun h => h0 (h ▸ hbV), graph_pair_ne hfan.2.1 hab, ?_⟩
  have := hfan.2.2.2.2.1 _ hab
  rwa [singleton_union] at this

/-- A point strictly inside the cone over an edge lies in the cone over no other edge. -/
theorem cone_inter_edge (hfan : FAN 0 V E) {a b : Space} (hab : {a, b} ∈ E) {e : Set Space}
    (he : e ∈ E) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hx : s • a + t • b ∈ affGe {0} e) :
    e = {a, b} := by
  obtain ⟨-, -, h0a, h0b, hne, hcol⟩ := edge_facts hfan hab
  have h7 := hfan.2.2.2.2.2 {a, b} e (Or.inl hab) (Or.inl he)
  have hmem : s • a + t • b ∈ affGe {0} (({a, b} : Set Space) ∩ e) := by
    rw [← h7]; exact ⟨(cone_pair_iff h0a h0b).2 ⟨s, t, hs.le, ht.le, rfl⟩, hx⟩
  have hae : a ∈ e := by
    by_contra hae
    have hsub : ({a, b} : Set Space) ∩ e ⊆ {b} := by
      rintro z ⟨hz1, hz2⟩
      rcases hz1 with h | h
      · exact absurd (h ▸ hz2) hae
      · exact h
    have h0nb : (0 : Space) ∉ ({b} : Set Space) := by simpa using h0b
    obtain ⟨s1, s2, -, -, e2⟩ := mem_affGe_1_1 h0b (affGe_mono h0nb hsub hmem)
    rw [smul_zero, zero_add] at e2
    have e3 : s • a + (t - s2) • b = (s • a + t • b) - s2 • b := by module
    rw [e2, sub_self] at e3
    exact hs.ne' (lin_indep_pair hcol e3).1
  have hbe : b ∈ e := by
    by_contra hbe
    have hsub : ({a, b} : Set Space) ∩ e ⊆ {a} := by
      rintro z ⟨hz1, hz2⟩
      rcases hz1 with h | h
      · exact h
      · have h' : z = b := h
        exact absurd (h' ▸ hz2) hbe
    have h0na : (0 : Space) ∉ ({a} : Set Space) := by simpa using h0a
    obtain ⟨s1, s2, -, -, e2⟩ := mem_affGe_1_1 h0a (affGe_mono h0na hsub hmem)
    rw [smul_zero, zero_add] at e2
    have e3 : (s - s2) • a + t • b = (s • a + t • b) - s2 • a := by module
    rw [e2, sub_self] at e3
    exact ht.ne' (lin_indep_pair hcol e3).2
  obtain ⟨a', b', rfl, -⟩ := edge_pair hfan he
  rcases hae with h1 | h1 <;> rcases hbe with h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · have h2' : b = b' := h2
    rw [h1, h2']
  · have h1' : a = b' := h1
    rw [h1', h2]; exact pair_comm _ _
  · have h1' : a = b' := h1
    have h2' : b = b' := h2
    exact absurd (h1'.trans h2'.symm) hne

/-- No node lies strictly inside the cone over an edge. -/
theorem no_node_open (hfan : FAN 0 V E) {a b : Space} (hab : {a, b} ∈ E) {n : Space}
    (hn : n ∈ V) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : n ≠ s • a + t • b := by
  intro h
  obtain ⟨-, -, h0a, h0b, hne, hcol⟩ := edge_facts hfan hab
  by_cases hmem : n ∈ ({a, b} : Set Space)
  · rcases hmem with h1 | h1
    · have e : (s - 1) • a + t • b = (s • a + t • b) - a := by module
      rw [← h, h1, sub_self] at e
      exact ht.ne' (lin_indep_pair hcol e).2
    · have h1' : n = b := h1
      have e : s • a + (t - 1) • b = (s • a + t • b) - b := by module
      rw [← h, h1', sub_self] at e
      exact hs.ne' (lin_indep_pair hcol e).1
  · refine node_notMem_cone hfan hn hab hmem ?_
    rw [h]; exact (cone_pair_iff h0a h0b).2 ⟨s, t, hs.le, ht.le, rfl⟩

/-- In a fully surrounded fan every node has a neighbour. -/
theorem exists_nbr (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {n : Space} (hn : n ∈ V) :
    ∃ u, u ∈ EE n E := by
  by_contra hno
  have hE : EE n E = ∅ := eq_empty_of_forall_notMem fun u hu => hno ⟨u, hu⟩
  have hd : (n, n) ∈ dartsOfHyp E V := Or.inr ⟨rfl, hn, hE⟩
  have h := hfs (n, n) (by rw [dartOfFan_eq hfan]; exact hd)
  unfold azimDart at h
  rw [if_pos rfl] at h
  linarith [pi_pos]

/-! ### The extremal node -/

/-- In a fully surrounded fan, the neighbours of a node are not all in a closed half space whose
boundary plane contains the node. -/
theorem extreme_node (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {n u0 N : Space}
    (hu0 : u0 ∈ EE n E) (hN : N ≠ 0) (hNn : inner ℝ N n = 0)
    (hall : ∀ x ∈ EE n E, inner ℝ N x ≤ 0) : False := by
  have key : ∀ u w : Space, inner ℝ N N * triple n u w =
      inner ℝ (cross N n) u * inner ℝ N w - inner ℝ N u * inner ℝ (cross N n) w := by
    intro u w
    have e : inner ℝ N N * triple n u w - (inner ℝ (cross N n) u * inner ℝ N w -
        inner ℝ N u * inner ℝ (cross N n) w) = inner ℝ N n * triple N u w := by tr
    rw [hNn, zero_mul] at e
    linarith
  have hNN : 0 < inner ℝ N N := real_inner_self_pos.2 hN
  have hfin : (EE n E).Finite := (fan_cyclicAt hfan n).1
  have step : ∀ u ∈ EE n E, ∃ w ∈ EE n E, 0 < triple n u w := by
    intro u hu
    obtain ⟨w, hw, -, hT, -, -⟩ := dart_geom hfan hfs (Or.inl hu : (n, u) ∈ dartsOfHyp E V)
    exact ⟨w, hw ▸ (BIJ_AZIM_CYCLE_EE hfan n).mapsTo hu, hT⟩
  suffices h : ∃ u ∈ EE n E, ∀ x ∈ EE n E,
      inner ℝ (cross N n) u * inner ℝ N x - inner ℝ N u * inner ℝ (cross N n) x ≤ 0 by
    obtain ⟨u, hu, hle⟩ := h
    obtain ⟨w, hw, hT⟩ := step u hu
    have := hle w hw
    rw [← key] at this
    exact absurd (mul_pos hNN hT) (not_lt.2 this)
  by_cases c1 : ∃ u ∈ EE n E, inner ℝ N u = 0 ∧ 0 < inner ℝ (cross N n) u
  · obtain ⟨u, hu, h0, hg⟩ := c1
    refine ⟨u, hu, fun x hx => ?_⟩
    rw [h0, zero_mul, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hg.le (hall x hx)
  push Not at c1
  by_cases c2 : ∃ u ∈ EE n E, inner ℝ N u < 0
  · obtain ⟨u1, hu1, hneg1⟩ := c2
    obtain ⟨u, ⟨hu, hneg⟩, hmax⟩ := Set.exists_max_image {u ∈ EE n E | inner ℝ N u < 0}
      (fun u => inner ℝ (cross N n) u / (-inner ℝ N u)) (hfin.subset (sep_subset _ _))
      ⟨u1, hu1, hneg1⟩
    refine ⟨u, hu, fun x hx => ?_⟩
    rcases (hall x hx).lt_or_eq with hx' | hx'
    · have := hmax x ⟨hx, hx'⟩
      rw [div_le_div_iff₀ (neg_pos.2 hx') (neg_pos.2 hneg)] at this
      linarith
    · rw [hx', mul_zero, zero_sub, neg_nonpos]
      exact mul_nonneg_of_nonpos_of_nonpos hneg.le (c1 x hx hx')
  · push Not at c2
    refine ⟨u0, hu0, fun x hx => ?_⟩
    rw [le_antisymm (hall x hx) (c2 x hx), le_antisymm (hall u0 hu0) (c2 u0 hu0)]
    simp

/-! ### Triangles -/

/-- The open cone over the triangle `a, b, c`, for `0 < triple a b c`. -/
def tri (a b c : Space) : Set Space :=
  {y | 0 < triple b c y ∧ 0 < triple c a y ∧ 0 < triple a b y}

/-- The open cone over `a, b` has no node, and an edge that crosses it lies in its plane. -/
def Side (V : Set Space) (E : Set (Set Space)) (a b : Space) : Prop :=
  (∀ n ∈ V, ∀ s t : ℝ, 0 < s → 0 < t → n ≠ s • a + t • b) ∧
    ∀ p q : Space, {p, q} ∈ E → ∀ α β s t : ℝ, 0 < α → 0 < β → 0 < s → 0 < t →
      α • p + β • q = s • a + t • b → triple a b p = 0 ∧ triple a b q = 0

theorem side_of_edge (hfan : FAN 0 V E) {a b : Space} (hab : {a, b} ∈ E) : Side V E a b := by
  refine ⟨fun n hn s t hs ht => no_node_open hfan hab hn hs ht, ?_⟩
  intro p q hpq α β s t hα hβ hs ht h
  obtain ⟨-, -, h0p, h0q, -, -⟩ := edge_facts hfan hpq
  have hx : s • a + t • b ∈ affGe {0} {p, q} := by
    rw [← h]; exact (cone_pair_iff h0p h0q).2 ⟨α, β, hα.le, hβ.le, rfl⟩
  have he := cone_inter_edge hfan hab hpq hs ht hx
  have hp : p ∈ ({a, b} : Set Space) := he ▸ (by simp : p ∈ ({p, q} : Set Space))
  have hq : q ∈ ({a, b} : Set Space) := he ▸ (by simp : q ∈ ({p, q} : Set Space))
  constructor
  · rcases hp with h1 | h1
    · rw [h1]; tr
    · rw [show p = b from h1]; tr
  · rcases hq with h1 | h1
    · rw [h1]; tr
    · rw [show q = b from h1]; tr

theorem exit_time {A B a b : ℝ} (hA : 0 < A) (hB : 0 < B) (h : a < 0 ∨ b < 0) :
    ∃ τ : ℝ, 0 < τ ∧ 0 ≤ A + τ * a ∧ 0 ≤ B + τ * b ∧ (A + τ * a = 0 ∨ B + τ * b = 0) := by
  have aux : ∀ {A B a b : ℝ}, 0 < A → 0 < B → a < 0 → A / (-a) * (-b) ≤ B →
      ∃ τ : ℝ, 0 < τ ∧ 0 ≤ A + τ * a ∧ 0 ≤ B + τ * b ∧ (A + τ * a = 0 ∨ B + τ * b = 0) := by
    intro A B a b hA hB ha hle
    have e : A / (-a) * a = -A := by
      rw [div_mul_eq_mul_div, div_eq_iff (neg_ne_zero.2 ha.ne)]; ring
    exact ⟨A / (-a), div_pos hA (neg_pos.2 ha), by linarith, by linarith, Or.inl (by linarith)⟩
  have main : ∀ {A B a b : ℝ}, 0 < A → 0 < B → a < 0 →
      ∃ τ : ℝ, 0 < τ ∧ 0 ≤ A + τ * a ∧ 0 ≤ B + τ * b ∧ (A + τ * a = 0 ∨ B + τ * b = 0) := by
    intro A B a b hA hB ha
    by_cases hle : A / (-a) * (-b) ≤ B
    · exact aux hA hB ha hle
    · push Not at hle
      have hb : b < 0 := by
        by_contra hb
        push Not at hb
        have : A / (-a) * (-b) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (div_pos hA (neg_pos.2 ha)).le (by linarith)
        linarith
      rw [div_mul_eq_mul_div, lt_div_iff₀ (neg_pos.2 ha)] at hle
      have hle' : B / (-b) * (-a) ≤ A := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (neg_pos.2 hb)]; exact hle.le
      obtain ⟨τ, h1, h2, h3, h4⟩ := aux hB hA hb hle'
      exact ⟨τ, h1, h3, h2, h4.symm⟩
  rcases h with h | h
  · exact main hA hB h
  · obtain ⟨τ, h1, h2, h3, h4⟩ := main hB hA h
    exact ⟨τ, h1, h3, h2, h4.symm⟩

/-- Following an edge from a point of the triangle towards its end `q`: the end is in the
triangle, when the path cannot leave through the side `c, a`. -/
theorem tri_exit (hfan : FAN 0 V E) {a b c : Space} (hD : 0 < triple a b c) (hbV : b ∈ V)
    (hab : Side V E a b) (hbc : Side V E b c)
    (hB : ∀ e ∈ E, b ∈ e → ∀ y ∈ affGe {0} e, y ∉ tri a b c)
    {p q z : Space} (hpq : {p, q} ∈ E) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hz : z = α • p + β • q) (hzT : z ∈ tri a b c)
    (h1 : 0 ≤ triple b c q → 0 ≤ triple a b q → 0 < triple c a q)
    (h2 : ∀ τ : ℝ, 0 ≤ τ → 0 ≤ triple b c z + τ * triple b c q →
      0 ≤ triple a b z + τ * triple a b q → 0 < triple c a z + τ * triple c a q) :
    q ∈ tri a b c := by
  obtain ⟨z0, z1, z2⟩ := hzT
  have hD' : triple a b c ≠ 0 := hD.ne'
  obtain ⟨hpV, hqV, h0p, h0q, -, -⟩ := edge_facts hfan hpq
  by_cases hA : 0 ≤ triple b c q ∧ 0 ≤ triple a b q
  · obtain ⟨q0, q2⟩ := hA
    have q1 := h1 q0 q2
    have hq := tri_expand' hD' q
    rcases q0.lt_or_eq with q0' | q0'
    · rcases q2.lt_or_eq with q2' | q2'
      · exact ⟨q0', q1, q2'⟩
      · rw [← q2', zero_div, zero_smul, add_zero] at hq
        exact absurd hq (hab.1 q hqV _ _ (div_pos q0' hD) (div_pos q1 hD))
    · rcases q2.lt_or_eq with q2' | q2'
      · rw [← q0', zero_div, zero_smul, zero_add] at hq
        exact absurd hq (hbc.1 q hqV _ _ (div_pos q1 hD) (div_pos q2' hD))
      · rw [← q0', ← q2', zero_div, zero_smul, zero_smul, zero_add, add_zero] at hq
        have hbq : b = q := node_ray hfan hbV hqV (div_pos q1 hD).le hq
        exfalso
        refine hB {p, q} hpq (by rw [← hbq]; simp) z ?_ ⟨z0, z1, z2⟩
        rw [hz]; exact (cone_pair_iff h0p h0q).2 ⟨α, β, hα.le, hβ, rfl⟩
  · have hneg : triple b c q < 0 ∨ triple a b q < 0 := by
      by_contra h
      push Not at h
      exact hA h
    obtain ⟨τ, hτ, e0, e2, hz0⟩ := exit_time z0 z2 hneg
    have e1 := h2 τ hτ.le e0 e2
    have w0 : triple b c (z + τ • q) = triple b c z + τ * triple b c q := by tr
    have w1 : triple c a (z + τ • q) = triple c a z + τ * triple c a q := by tr
    have w2 : triple a b (z + τ • q) = triple a b z + τ * triple a b q := by tr
    have hwx := tri_expand' hD' (z + τ • q)
    rw [w0, w1, w2] at hwx
    have hsec : z + τ • q = α • p + (β + τ) • q := by rw [hz]; module
    have hβτ : 0 < β + τ := by linarith
    have t0 : triple b c z = α * triple b c p + β * triple b c q := by rw [hz]; tr
    have t2 : triple a b z = α * triple a b p + β * triple a b q := by rw [hz]; tr
    exfalso
    by_cases hb0 : triple b c z + τ * triple b c q = 0 ∧ triple a b z + τ * triple a b q = 0
    · rw [hb0.1, hb0.2, zero_div, zero_smul, zero_smul, zero_add, add_zero, hsec] at hwx
      obtain ⟨k, hk, hwx'⟩ : ∃ k : ℝ, 0 < k ∧ α • p + (β + τ) • q = k • b :=
        ⟨_, div_pos e1 hD, hwx⟩
      have hb : b = (k⁻¹ * α) • p + (k⁻¹ * (β + τ)) • q := by
        rw [← smul_smul, ← smul_smul, ← smul_add, hwx', smul_smul, inv_mul_cancel₀ hk.ne',
          one_smul]
      exact no_node_open hfan hpq hbV (mul_pos (inv_pos.2 hk) hα) (mul_pos (inv_pos.2 hk) hβτ) hb
    · rcases hz0 with h0 | h0
      · have h2' : 0 < triple a b z + τ * triple a b q :=
          lt_of_le_of_ne e2 fun h => hb0 ⟨h0, h.symm⟩
        rw [h0, zero_div, zero_smul, zero_add, hsec] at hwx
        obtain ⟨tp, tq⟩ := hbc.2 p q hpq α (β + τ) _ _ hα hβτ (div_pos e1 hD) (div_pos h2' hD) hwx
        rw [tp, tq] at t0
        linarith
      · have h0' : 0 < triple b c z + τ * triple b c q :=
          lt_of_le_of_ne e0 fun h => hb0 ⟨h.symm, h0⟩
        rw [h0, zero_div, zero_smul, add_zero, hsec] at hwx
        obtain ⟨tp, tq⟩ := hab.2 p q hpq α (β + τ) _ _ hα hβτ (div_pos h0' hD) (div_pos e1 hD) hwx
        rw [tp, tq] at t2
        linarith

theorem N_eval (a b c n x : Space) :
    inner ℝ ((triple b c n + triple c a n + triple a b n) • cross c a -
      triple c a n • (cross b c + cross c a + cross a b)) x =
    (triple b c n + triple c a n + triple a b n) * triple c a x -
      triple c a n * (triple b c x + triple c a x + triple a b x) := by tr

/-- No node in the triangle. -/
theorem tri_no_node (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {a b c : Space}
    (hD : 0 < triple a b c) (hbV : b ∈ V) (hab : Side V E a b) (hbc : Side V E b c)
    (hB : ∀ e ∈ E, b ∈ e → ∀ y ∈ affGe {0} e, y ∉ tri a b c) : ∀ n ∈ V, n ∉ tri a b c := by
  intro n0 hn0 hn0T
  have hfin : (V ∩ tri a b c).Finite := hfan.2.2.1.1.subset inter_subset_left
  obtain ⟨n, ⟨hnV, hnT⟩, hmax⟩ := Set.exists_max_image (V ∩ tri a b c)
    (fun y => triple c a y / (triple b c y + triple c a y + triple a b y)) hfin ⟨n0, hn0, hn0T⟩
  obtain ⟨n0', n1, n2⟩ := hnT
  obtain ⟨u0, hu0⟩ := exists_nbr hfan hfs hnV
  have hev := N_eval a b c n
  obtain ⟨N, hNdef⟩ : ∃ N : Space, N = (triple b c n + triple c a n + triple a b n) • cross c a -
      triple c a n • (cross b c + cross c a + cross a b) := ⟨_, rfl⟩
  rw [← hNdef] at hev
  refine extreme_node hfan hfs hu0 (N := N) ?_ ?_ ?_
  · intro h0
    have := hev b
    rw [h0, inner_zero_left, show triple c a b = triple a b c by tr,
      show triple b c b = 0 by tr, show triple a b b = 0 by tr] at this
    nlinarith [mul_pos hD n0', mul_pos hD n2]
  · rw [hev n]; ring
  · intro x hx
    rw [hev x]
    by_contra hpos
    push Not at hpos
    have hxV : x ∈ V := hfan.1 ⟨{n, x}, hx, by simp⟩
    have hxT : x ∈ tri a b c := by
      refine tri_exit hfan hD hbV hab hbc hB (p := n) (q := x) (z := n) hx one_pos le_rfl
        (by rw [one_smul, zero_smul, add_zero]) ⟨n0', n1, n2⟩ ?_ ?_
      · intro x0 x2
        by_contra hle
        push Not at hle
        nlinarith [mul_nonpos_of_nonpos_of_nonneg hle (add_pos n0' n2).le,
          mul_nonneg n1.le (add_nonneg x0 x2)]
      · intro τ hτ e0 e2
        rcases hτ.lt_or_eq with hτ' | hτ'
        · have m1 := mul_pos hτ' hpos
          have m2 := mul_nonneg n1.le (add_nonneg e0 e2)
          by_contra hle
          push Not at hle
          have m3 := mul_nonpos_of_nonneg_of_nonpos (add_pos n0' n2).le hle
          nlinarith
        · rw [← hτ', zero_mul, add_zero]; exact n1
    have hx' := hxT
    obtain ⟨x0, x1, x2⟩ := hx'
    have := hmax x ⟨hxV, hxT⟩
    rw [div_le_div_iff₀ (by linarith) (by linarith)] at this
    linarith

/-- No edge of the fan meets the triangle. -/
theorem tri_empty (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {a b c : Space}
    (hD : 0 < triple a b c) (hbV : b ∈ V) (hab : Side V E a b) (hbc : Side V E b c)
    (hB : ∀ e ∈ E, b ∈ e → ∀ y ∈ affGe {0} e, y ∉ tri a b c) :
    ∀ e ∈ E, ∀ y ∈ affGe {0} e, y ∉ tri a b c := by
  intro e he y hy hyT
  have hnode := tri_no_node hfan hfs hD hbV hab hbc hB
  obtain ⟨p, q, rfl, hpV, hqV, h0p, h0q, hpq, -⟩ := edge_pair hfan he
  obtain ⟨α, β, hα, hβ, rfl⟩ := (affGe_pair_iff h0p h0q hpq).1 hy
  have claim : ∀ (p q : Space) (α β : ℝ), {p, q} ∈ E → 0 ≤ α → 0 < β →
      α • p + β • q ∈ tri a b c → triple c a p ≤ 0 := by
    intro p q α β hpq hα hβ hT
    by_contra hpos
    push Not at hpos
    have hpV : p ∈ V := hfan.1 ⟨{p, q}, hpq, by simp⟩
    have hqp : {q, p} ∈ E := by rw [pair_comm]; exact hpq
    refine hnode p hpV (tri_exit hfan hD hbV hab hbc hB hqp hβ hα (add_comm _ _) hT
      (fun _ _ => hpos) ?_)
    intro τ hτ _ _
    exact add_pos_of_pos_of_nonneg hT.2.1 (mul_nonneg hτ hpos.le)
  have f0 : triple b c (α • p + β • q) = α * triple b c p + β * triple b c q := by tr
  have f1 : triple c a (α • p + β • q) = α * triple c a p + β * triple c a q := by tr
  have f2 : triple a b (α • p + β • q) = α * triple a b p + β * triple a b q := by tr
  have hyT' := hyT
  obtain ⟨y0, y1, y2⟩ := hyT'
  rw [f0] at y0
  rw [f1] at y1
  rw [f2] at y2
  rcases hα.lt_or_eq with hα' | hα'
  · rcases hβ.lt_or_eq with hβ' | hβ'
    · have c1 := claim p q α β he hα hβ' hyT
      have c2 := claim q p β α (by rw [pair_comm]; exact he) hβ hα' (by rw [add_comm]; exact hyT)
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hα c1, mul_nonpos_of_nonneg_of_nonpos hβ c2]
    · rw [← hβ', zero_mul, add_zero] at y0 y1 y2
      exact hnode p hpV ⟨(pos_iff_pos_of_mul_pos y0).1 hα', (pos_iff_pos_of_mul_pos y1).1 hα',
        (pos_iff_pos_of_mul_pos y2).1 hα'⟩
  · rw [← hα', zero_mul, zero_add] at y0 y1 y2
    rcases hβ.lt_or_eq with hβ' | hβ'
    · exact hnode q hqV ⟨(pos_iff_pos_of_mul_pos y0).1 hβ', (pos_iff_pos_of_mul_pos y1).1 hβ',
        (pos_iff_pos_of_mul_pos y2).1 hβ'⟩
    · rw [← hβ', zero_mul] at y0
      exact lt_irrefl _ y0

end Kepler.Sample
