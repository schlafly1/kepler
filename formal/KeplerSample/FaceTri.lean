/-
Sample port, towards Flyspeck's `PIIJBJK`.  Second part: a face of a fully surrounded fan is
triangulated from one of its nodes.

Let `v 0, v 1, ..., v K` be the nodes of a face, in order (`FaceChain`, `exists_chain`).  By
induction on `j`, the triangle `v 0, v j, v (j + 1)` is positively oriented and no edge of the
fan meets the open cone over it, and `v j` lies between `v 1` and `v K` around the axis `v 0`
(`chain_tri`).  The induction step is `step_geom`: the edge from `v j` to `v (j + 1)` cannot
point into the triangle before, by `tri_empty`, and cannot run along the diagonal, which is not
crossed by the fan (`diag_side`, `diag_free`).
-/
import KeplerSample.Triangle

namespace Kepler.Sample
open Set Function Real

variable {V : Set Space} {E : Set (Set Space)}

local macro "tr" : tactic =>
  `(tactic| (simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]; ring))

/-! ### Moving from the boundary of a triangle into it -/

theorem pos_small {P A : ℝ} (hP : 0 ≤ P) (h : P = 0 → 0 < A) :
    ∃ τ0 : ℝ, 0 < τ0 ∧ ∀ τ, 0 < τ → τ ≤ τ0 → 0 < P + τ * A := by
  rcases hP.lt_or_eq with hP' | hP'
  · have hpos : 0 < 2 * (|A| + 1) := by positivity
    refine ⟨P / (2 * (|A| + 1)), div_pos hP' hpos, fun τ hτ hle => ?_⟩
    have hA : -|A| ≤ A := neg_abs_le A
    rw [le_div_iff₀ hpos] at hle
    nlinarith [abs_nonneg A, mul_nonneg hτ.le (abs_nonneg A), mul_le_mul_of_nonneg_left hA hτ.le]
  · exact ⟨1, one_pos, fun τ hτ _ => by rw [← hP', zero_add]; exact mul_pos hτ (h hP'.symm)⟩

theorem tri_push {a b c n x : Space} (h0 : 0 ≤ triple b c n) (h1 : 0 ≤ triple c a n)
    (h2 : 0 ≤ triple a b n) (g0 : triple b c n = 0 → 0 < triple b c x)
    (g1 : triple c a n = 0 → 0 < triple c a x) (g2 : triple a b n = 0 → 0 < triple a b x) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ n + τ • x ∈ tri a b c := by
  obtain ⟨t0, ht0, H0⟩ := pos_small h0 g0
  obtain ⟨t1, ht1, H1⟩ := pos_small h1 g1
  obtain ⟨t2, ht2, H2⟩ := pos_small h2 g2
  obtain ⟨τ, hτ, hτ0, hτ1, hτ2, hτ3⟩ :
      ∃ τ : ℝ, 0 < τ ∧ τ ≤ t0 ∧ τ ≤ t1 ∧ τ ≤ t2 ∧ τ ≤ 1 :=
    ⟨min (min t0 t1) (min t2 1), lt_min (lt_min ht0 ht1) (lt_min ht2 one_pos),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨τ, hτ, hτ3, ?_, ?_, ?_⟩
  · rw [show triple b c (n + τ • x) = triple b c n + τ * triple b c x by tr]
    exact H0 τ hτ hτ0
  · rw [show triple c a (n + τ • x) = triple c a n + τ * triple c a x by tr]
    exact H1 τ hτ hτ1
  · rw [show triple a b (n + τ • x) = triple a b n + τ * triple a b x by tr]
    exact H2 τ hτ hτ2

/-! ### Edges in the plane of a side -/

/-- Two neighbours of `a` in one half plane at the axis `a` are equal. -/
theorem nbr_same_ray (hfan : FAN 0 V E) {a x y : Space} (hax : {a, x} ∈ E) (hay : {a, y} ∈ E)
    {s t : ℝ} (ht : 0 < t) (hy : y = s • a + t • x) : x = y := by
  obtain ⟨-, hxV, -, -, -, -⟩ := edge_facts hfan hax
  obtain ⟨-, hyV, -, -, -, -⟩ := edge_facts hfan hay
  rcases lt_trichotomy s 0 with hs | hs | hs
  · exfalso
    have hx : x = (t⁻¹ * (-s)) • a + t⁻¹ • y := by
      rw [hy, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ht.ne', one_smul, ← add_assoc,
        ← add_smul, show t⁻¹ * -s + t⁻¹ * s = 0 by ring, zero_smul, zero_add]
    exact no_node_open hfan hay hxV (mul_pos (inv_pos.2 ht) (neg_pos.2 hs)) (inv_pos.2 ht) hx
  · rw [hs, zero_smul, zero_add] at hy
    exact node_ray hfan hxV hyV ht.le hy
  · exact absurd hy (no_node_open hfan hax hyV hs ht)

theorem Side.symm {a b : Space} (h : Side V E a b) : Side V E b a := by
  refine ⟨fun n hn s t hs ht => by rw [add_comm]; exact h.1 n hn t s ht hs, ?_⟩
  intro p q hpq α β s t hα hβ hs ht he
  rw [add_comm (s • b)] at he
  obtain ⟨h1, h2⟩ := h.2 p q hpq α β t s hα hβ ht hs he
  exact ⟨by rw [show triple b a p = -triple a b p by tr, h1, neg_zero],
    by rw [show triple b a q = -triple a b q by tr, h2, neg_zero]⟩

/-- No edge at `a` runs along a side at `a` that is not an edge. -/
theorem coplanar_edge (hfan : FAN 0 V E) {a b x : Space} (hside : Side V E a b) (hbV : b ∈ V)
    (hnE : {a, b} ∉ E) (hax : {a, x} ∈ E) {s t : ℝ} (ht : 0 < t) (hx : x = s • a + t • b) :
    False := by
  obtain ⟨-, hxV, -, -, -, -⟩ := edge_facts hfan hax
  rcases lt_trichotomy s 0 with hs | hs | hs
  · have hb : b = (t⁻¹ * (-s)) • a + t⁻¹ • x := by
      rw [hx, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ht.ne', one_smul, ← add_assoc,
        ← add_smul, show t⁻¹ * -s + t⁻¹ * s = 0 by ring, zero_smul, zero_add]
    exact no_node_open hfan hax hbV (mul_pos (inv_pos.2 ht) (neg_pos.2 hs)) (inv_pos.2 ht) hb
  · rw [hs, zero_smul, zero_add] at hx
    have := node_ray hfan hbV hxV ht.le hx
    rw [this] at hnE
    exact hnE hax
  · exact hside.1 x hxV s t hs ht hx

/-- The side of an empty triangle is a side. -/
theorem diag_side (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {a p b : Space}
    (hD : 0 < triple a p b) (hT : ∀ e ∈ E, ∀ y ∈ affGe {0} e, y ∉ tri a p b) : Side V E a b := by
  have push : ∀ (z x : Space) (s t : ℝ), 0 < s → 0 < t → z = s • a + t • b → 0 < triple b a x →
      ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ z + τ • x ∈ tri a p b := by
    intro z x s t hs ht hz hx
    have z0 : triple p b z = s * triple a p b := by rw [hz]; tr
    have z1 : triple b a z = 0 := by rw [hz]; tr
    have z2 : triple a p z = t * triple a p b := by rw [hz]; tr
    refine tri_push (by rw [z0]; exact (mul_pos hs hD).le) (by rw [z1])
      (by rw [z2]; exact (mul_pos ht hD).le) ?_ (fun _ => hx) ?_
    · intro h; rw [z0] at h; exact absurd h (mul_pos hs hD).ne'
    · intro h; rw [z2] at h; exact absurd h (mul_pos ht hD).ne'
  constructor
  · intro n hn s t hs ht hnz
    obtain ⟨u0, hu0⟩ := exists_nbr hfan hfs hn
    have ev : ∀ x, inner ℝ (cross b a) x = triple b a x := fun x => by tr
    refine extreme_node hfan hfs hu0 (N := cross b a) ?_ ?_ ?_
    · intro h0
      have := ev p
      rw [h0, inner_zero_left, show triple b a p = triple a p b by tr] at this
      linarith
    · rw [ev, hnz]; tr
    · intro x hx
      rw [ev]
      by_contra hpos
      push Not at hpos
      obtain ⟨τ, hτ, -, hy⟩ := push n x s t hs ht hnz hpos
      obtain ⟨-, -, h0n, h0x, -, -⟩ := edge_facts hfan hx
      exact hT _ hx _ ((cone_pair_iff h0n h0x).2 ⟨1, τ, zero_le_one, hτ.le, by rw [one_smul]⟩) hy
  · have claim : ∀ (p' q' : Space) (α β s t : ℝ), {p', q'} ∈ E → 0 < α → 0 < β → 0 < s → 0 < t →
        α • p' + β • q' = s • a + t • b → triple a b p' = 0 := by
      intro p' q' α β s t hpq hα hβ hs ht h
      obtain ⟨-, -, h0p, h0q, -, -⟩ := edge_facts hfan hpq
      by_contra hne
      have hba : triple b a p' = -triple a b p' := by tr
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨τ, hτ, -, hy⟩ := push (α • p' + β • q') (α • p') s t hs ht h
          (by rw [show triple b a (α • p') = α * triple b a p' by tr, hba]
              exact mul_pos hα (by linarith))
        exact hT _ hpq _ ((cone_pair_iff h0p h0q).2
          ⟨α + τ * α, β, (add_pos hα (mul_pos hτ hα)).le, hβ.le, by module⟩) hy
      · obtain ⟨τ, hτ, hτ1, hy⟩ := push (α • p' + β • q') ((-α) • p') s t hs ht h
          (by rw [show triple b a ((-α) • p') = α * triple a b p' by tr]; exact mul_pos hα hgt)
        exact hT _ hpq _ ((cone_pair_iff h0p h0q).2
          ⟨α - τ * α, β, by nlinarith [mul_le_mul_of_nonneg_right hτ1 hα.le], hβ.le,
            by module⟩) hy
    intro p' q' hpq α β s t hα hβ hs ht h
    exact ⟨claim p' q' α β s t hpq hα hβ hs ht h,
      claim q' p' β α s t (by rw [pair_comm]; exact hpq) hβ hα hs ht (by rw [add_comm]; exact h)⟩

/-- No edge of the fan meets the open cone over a side that is not an edge. -/
theorem diag_free (hfan : FAN 0 V E) {a p b : Space} (hD : 0 < triple a p b) (haV : a ∈ V)
    (hbV : b ∈ V) (hside : Side V E a b) (hnE : {a, b} ∉ E) :
    ∀ e ∈ E, ∀ y ∈ affGe {0} e, ∀ s t : ℝ, 0 < s → 0 < t → y ≠ s • a + t • b := by
  intro e he y hy s t hs ht hys
  have hab3 : triple a b p ≠ 0 := by
    rw [show triple a b p = -triple a p b by tr]; exact neg_ne_zero.2 hD.ne'
  have hnE' : {b, a} ∉ E := by rw [pair_comm]; exact hnE
  -- the data of an edge through the point
  have data : ∀ (p' q' : Space) (α β : ℝ), {p', q'} ∈ E → 0 < α → 0 < β →
      α • p' + β • q' = s • a + t • b →
      ∃ Pa Pb Qa Qb : ℝ, p' = (Pa / triple a p b) • a + (Pb / triple a p b) • b ∧
        q' = (Qa / triple a p b) • a + (Qb / triple a p b) • b ∧
        α * Pa + β * Qa = s * triple a p b ∧ α * Pb + β * Qb = t * triple a p b := by
    intro p' q' α β hpq hα hβ h
    obtain ⟨tp, tq⟩ := hside.2 p' q' hpq α β s t hα hβ hs ht h
    have coord : ∀ x, triple a b x = 0 →
        x = (triple p b x / triple a p b) • a + (triple a p x / triple a p b) • b := by
      intro x hx
      have h := tri_expand' hD.ne' x
      rw [show triple b a x = -triple a b x by tr, hx, neg_zero, zero_div, zero_smul, add_zero]
        at h
      exact h
    refine ⟨_, _, _, _, coord p' tp, coord q' tq, ?_, ?_⟩
    · have := congrArg (triple p b) h
      rw [triple_combo, triple_combo] at this
      rw [this]; tr
    · have := congrArg (triple a p) h
      rw [triple_combo, triple_combo] at this
      rw [this]; tr
  -- one end in the closed cone over the side
  have caseA : ∀ (p' q' : Space) (α β Pa Pb Qa Qb : ℝ), {p', q'} ∈ E → 0 < α → 0 < β →
      p' = (Pa / triple a p b) • a + (Pb / triple a p b) • b →
      q' = (Qa / triple a p b) • a + (Qb / triple a p b) • b →
      α * Pa + β * Qa = s * triple a p b → α * Pb + β * Qb = t * triple a p b →
      0 ≤ Pa → 0 ≤ Pb → False := by
    intro p' q' α β Pa Pb Qa Qb hpq hα hβ hp hq E1 E2 hPa hPb
    obtain ⟨hpV, hqV, -, -, -, -⟩ := edge_facts hfan hpq
    rcases hPb.lt_or_eq with hPb' | hPb'
    · rcases hPa.lt_or_eq with hPa' | hPa'
      · exact hside.1 p' hpV _ _ (div_pos hPa' hD) (div_pos hPb' hD) hp
      · rw [← hPa', zero_div, zero_smul, zero_add] at hp
        have hbp : b = p' := node_ray hfan hbV hpV (div_pos hPb' hD).le hp
        rw [← hPa', mul_zero, zero_add] at E1
        have hQa : 0 < Qa := (pos_iff_pos_of_mul_pos (by rw [E1]; exact mul_pos hs hD)).1 hβ
        rw [add_comm] at hq
        rw [← hbp] at hpq
        exact coplanar_edge hfan hside.symm haV hnE' hpq (div_pos hQa hD) hq
    · rw [← hPb', zero_div, zero_smul, add_zero] at hp
      have hap : a = p' := node_ray hfan haV hpV (div_nonneg hPa hD.le) hp
      rw [← hPb', mul_zero, zero_add] at E2
      have hQb : 0 < Qb := (pos_iff_pos_of_mul_pos (by rw [E2]; exact mul_pos ht hD)).1 hβ
      rw [← hap] at hpq
      exact coplanar_edge hfan hside hbV hnE hpq (div_pos hQb hD) hq
  -- the cone over the side strictly inside the cone over the edge
  have caseC : ∀ (p' q' : Space) (α β Pa Pb Qa Qb : ℝ), {p', q'} ∈ E → 0 < α → 0 < β →
      p' = (Pa / triple a p b) • a + (Pb / triple a p b) • b →
      q' = (Qa / triple a p b) • a + (Qb / triple a p b) • b →
      α * Pa + β * Qa = s * triple a p b → α * Pb + β * Qb = t * triple a p b →
      Pa < 0 → False := by
    intro p' q' α β Pa Pb Qa Qb hpq hα hβ hp hq E1 E2 hPa
    have hsD := mul_pos hs hD
    have htD := mul_pos ht hD
    have hQa : 0 < Qa := by
      by_contra hle
      push Not at hle
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hα.le hPa.le,
        mul_nonpos_of_nonneg_of_nonpos hβ.le hle]
    by_cases hQb : 0 ≤ Qb
    · exact caseA q' p' β α Qa Qb Pa Pb (by rw [pair_comm]; exact hpq) hβ hα hq hp
        (by linarith) (by linarith) hQa.le hQb
    push Not at hQb
    have hPb : 0 < Pb := by
      by_contra hle
      push Not at hle
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hα.le hle,
        mul_nonpos_of_nonneg_of_nonpos hβ.le hQb.le]
    have hΔ : 0 < Pb * Qa - Pa * Qb := by
      nlinarith [mul_pos hPb hQa, mul_pos_of_neg_of_neg hPa hQb]
    have hDne := hD.ne'
    have hΔne := hΔ.ne'
    have e1 : -Qb * triple a p b / (Pb * Qa - Pa * Qb) * (Pa / triple a p b) +
        Pb * triple a p b / (Pb * Qa - Pa * Qb) * (Qa / triple a p b) = 1 := by
      rw [div_mul_div_comm, div_mul_div_comm, ← add_div,
        div_eq_one_iff_eq (mul_ne_zero hΔne hDne)]
      ring
    have e2 : -Qb * triple a p b / (Pb * Qa - Pa * Qb) * (Pb / triple a p b) +
        Pb * triple a p b / (Pb * Qa - Pa * Qb) * (Qb / triple a p b) = 0 := by
      rw [div_mul_div_comm, div_mul_div_comm, ← add_div, div_eq_zero_iff]
      left
      ring
    have ha : a = (-Qb * triple a p b / (Pb * Qa - Pa * Qb)) • p' +
        (Pb * triple a p b / (Pb * Qa - Pa * Qb)) • q' := by
      obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = -Qb * triple a p b / (Pb * Qa - Pa * Qb) := ⟨_, rfl⟩
      obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = Pb * triple a p b / (Pb * Qa - Pa * Qb) := ⟨_, rfl⟩
      rw [← hσ, ← hρ] at e1 e2 ⊢
      obtain ⟨c1, hc1⟩ : ∃ c : ℝ, c = Pa / triple a p b := ⟨_, rfl⟩
      obtain ⟨c2, hc2⟩ : ∃ c : ℝ, c = Pb / triple a p b := ⟨_, rfl⟩
      obtain ⟨c3, hc3⟩ : ∃ c : ℝ, c = Qa / triple a p b := ⟨_, rfl⟩
      obtain ⟨c4, hc4⟩ : ∃ c : ℝ, c = Qb / triple a p b := ⟨_, rfl⟩
      rw [← hc1, ← hc2] at hp
      rw [← hc3, ← hc4] at hq
      rw [← hc1, ← hc3] at e1
      rw [← hc2, ← hc4] at e2
      have e3 : σ • (c1 • a + c2 • b) + ρ • (c3 • a + c4 • b) =
          (σ * c1 + ρ * c3) • a + (σ * c2 + ρ * c4) • b := by module
      rw [hp, hq, e3, e1, e2, one_smul, zero_smul, add_zero]
    exact no_node_open hfan hpq haV
      (div_pos (mul_pos (neg_pos.2 hQb) hD) hΔ) (div_pos (mul_pos hPb hD) hΔ) ha
  obtain ⟨p', q', rfl, hpV, hqV, h0p, h0q, hpq, -⟩ := edge_pair hfan he
  obtain ⟨α, β, hα, hβ, rfl⟩ := (affGe_pair_iff h0p h0q hpq).1 hy
  have hα' : 0 < α := by
    rcases hα.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, zero_smul, zero_add] at hys
      have hβ' : 0 < β := by
        rcases hβ.lt_or_eq with h' | h'
        · exact h'
        · rw [← h', zero_smul] at hys
          exact absurd (indep_of_triple hab3 hys.symm).1 hs.ne'
      refine hside.1 q' hqV (β⁻¹ * s) (β⁻¹ * t) (mul_pos (inv_pos.2 hβ') hs)
        (mul_pos (inv_pos.2 hβ') ht) ?_
      rw [← smul_smul, ← smul_smul, ← smul_add, ← hys, smul_smul, inv_mul_cancel₀ hβ'.ne',
        one_smul]
  have hβ' : 0 < β := by
    rcases hβ.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, zero_smul, add_zero] at hys
      refine hside.1 p' hpV (α⁻¹ * s) (α⁻¹ * t) (mul_pos (inv_pos.2 hα') hs)
        (mul_pos (inv_pos.2 hα') ht) ?_
      rw [← smul_smul, ← smul_smul, ← smul_add, ← hys, smul_smul, inv_mul_cancel₀ hα'.ne',
        one_smul]
  obtain ⟨Pa, Pb, Qa, Qb, hp, hq, E1, E2⟩ := data p' q' α β he hα' hβ' hys
  have hqp : {q', p'} ∈ E := by rw [pair_comm]; exact he
  by_cases hPa : Pa < 0
  · exact caseC p' q' α β Pa Pb Qa Qb he hα' hβ' hp hq E1 E2 hPa
  push Not at hPa
  by_cases hQa : Qa < 0
  · exact caseC q' p' β α Qa Qb Pa Pb hqp hβ' hα' hq hp (by linarith) (by linarith) hQa
  push Not at hQa
  by_cases hPb : 0 ≤ Pb
  · exact caseA p' q' α β Pa Pb Qa Qb he hα' hβ' hp hq E1 E2 hPa hPb
  push Not at hPb
  have hQb : 0 ≤ Qb := by
    by_contra hle
    push Not at hle
    nlinarith [mul_pos_of_neg_of_neg hPb hle, mul_pos ht hD, mul_neg_of_pos_of_neg hα' hPb,
      mul_neg_of_pos_of_neg hβ' hle]
  exact caseA q' p' β α Qa Qb Pa Pb hqp hβ' hα' hq hp (by linarith) (by linarith) hQa hQb

/-! ### The induction step -/

/-- The first triangle of a face. -/
theorem step_geom1 (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {a b c u : Space}
    (hab : {a, b} ∈ E) (hbc : {b, c} ∈ E) (hconv : 0 < triple b c a)
    (hWb : ∀ r ∈ EE b E, ¬(0 < triple b c r ∧ 0 < triple b r a)) (hu : 0 < triple a b u)
    (hau : {a, u} ∈ E) :
    0 < triple a b c ∧ (∀ e ∈ E, ∀ y ∈ affGe {0} e, y ∉ tri a b c) ∧ 0 ≤ triple a c u := by
  obtain ⟨haV, huV, h0a, h0u, -, -⟩ := edge_facts hfan hau
  obtain ⟨hbV, -, -, -, -, -⟩ := edge_facts hfan hbc
  have hD : 0 < triple a b c := by rw [triple_rot]; exact hconv
  have hB : ∀ e ∈ E, b ∈ e → ∀ y ∈ affGe {0} e, y ∉ tri a b c := by
    rintro e he hbe y hy ⟨y0, -, y2⟩
    refine cone_at_node hfan hWb he hbe hy ⟨y0, ?_⟩
    rw [← triple_rot]; exact y2
  have hT := tri_empty hfan hfs hD hbV (side_of_edge hfan hab) (side_of_edge hfan hbc) hB
  refine ⟨hD, hT, ?_⟩
  by_contra hneg
  push Not at hneg
  obtain ⟨τ, hτ, -, hy⟩ := tri_push (a := a) (b := b) (c := c) (n := a) (x := u)
    (by rw [← triple_rot]; exact hD.le) (by rw [show triple c a a = 0 by tr])
    (by rw [show triple a b a = 0 by tr])
    (fun h => by rw [← triple_rot] at h; exact absurd h hD.ne')
    (fun _ => by rw [show triple c a u = -triple a c u by tr]; linarith) (fun _ => hu)
  exact hT _ hau _ ((cone_pair_iff h0a h0u).2 ⟨1, τ, zero_le_one, hτ.le, by rw [one_smul]⟩) hy

/-- The next triangle of a face. -/
theorem step_geom (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {a w1 p b c u : Space}
    (hDp : 0 < triple a p b) (hTp : ∀ e ∈ E, ∀ y ∈ affGe {0} e, y ∉ tri a p b)
    (hc1 : 0 < triple a w1 b) (hc2 : 0 ≤ triple a b u) (hu : 0 < triple a w1 u)
    (hW0 : ∀ r ∈ EE a E, ¬(0 < triple a w1 r ∧ 0 < triple a r u)) (hau : {a, u} ∈ E)
    (hbc : {b, c} ∈ E) (hconv : 0 < triple b c p)
    (hWb : ∀ r ∈ EE b E, ¬(0 < triple b c r ∧ 0 < triple b r p)) (hnot : ¬(b = u ∧ c = a)) :
    {a, b} ∉ E ∧ 0 < triple a b u ∧ Side V E a b ∧ 0 < triple a b c ∧
      (∀ e ∈ E, ∀ y ∈ affGe {0} e, y ∉ tri a b c) ∧ 0 < triple a w1 c ∧ 0 ≤ triple a c u := by
  obtain ⟨haV, huV, h0a, h0u, -, -⟩ := edge_facts hfan hau
  obtain ⟨hbV, hcV, h0b, h0c, -, -⟩ := edge_facts hfan hbc
  have hside : Side V E a b := diag_side hfan hfs hDp hTp
  have hbap : triple b a p = triple a p b := by tr
  -- the edge from `b` to `c` does not point into the triangle before
  have K1 : 0 ≤ triple b c a := by
    by_contra hneg
    push Not at hneg
    obtain ⟨τ, hτ, -, hy⟩ := tri_push (a := a) (b := p) (c := b) (n := b) (x := c)
      (by rw [show triple p b b = 0 by tr]) (by rw [show triple b a b = 0 by tr]) hDp.le
      (fun _ => by rw [show triple p b c = triple b c p by tr]; exact hconv)
      (fun _ => by rw [show triple b a c = -triple b c a by tr]; linarith)
      (fun h => absurd h hDp.ne')
    exact hTp _ hbc _ ((cone_pair_iff h0b h0c).2 ⟨1, τ, zero_le_one, hτ.le, by rw [one_smul]⟩) hy
  have K2 : triple b c a = 0 → ∃ s t : ℝ, 0 < t ∧ c = s • b + t • a := by
    intro h
    have hx := tri_expand' (a := b) (b := a) (c := p) (by rw [hbap]; exact hDp.ne') c
    rw [show triple b a c = -triple b c a by tr, h, neg_zero, zero_div, zero_smul, add_zero,
      hbap] at hx
    exact ⟨_, _, div_pos (by rw [show triple p b c = triple b c p by tr]; exact hconv) hDp, hx⟩
  have huexp : triple a b u = 0 → ∃ s t : ℝ, 0 < t ∧ u = s • a + t • b := by
    intro h
    have hx := tri_expand' (a := a) (b := w1) (c := b) hc1.ne' u
    rw [show triple b a u = -triple a b u by tr, h, neg_zero, zero_div, zero_smul, add_zero]
      at hx
    exact ⟨_, _, div_pos hu hc1, hx⟩
  have hnE : {a, b} ∉ E := by
    intro hab
    have hba : {b, a} ∈ E := by rw [pair_comm]; exact hab
    have h0 : triple a b u = 0 := by
      by_contra hne
      exact hW0 b hab ⟨hc1, lt_of_le_of_ne hc2 (Ne.symm hne)⟩
    obtain ⟨s, t, ht, hus⟩ := huexp h0
    have hbu : b = u := nbr_same_ray hfan hab hau ht hus
    have h1 : triple b c a = 0 := by
      by_contra hne
      exact hWb a hba ⟨lt_of_le_of_ne K1 (Ne.symm hne), by rw [hbap]; exact hDp⟩
    obtain ⟨s', t', ht', hcs⟩ := K2 h1
    have hac : a = c := nbr_same_ray hfan hba hbc ht' hcs
    exact hnot ⟨hbu, hac.symm⟩
  have hstrict : 0 < triple a b u := by
    refine lt_of_le_of_ne hc2 fun h => ?_
    obtain ⟨s, t, ht, hus⟩ := huexp h.symm
    exact coplanar_edge hfan hside hbV hnE hau ht hus
  have hDm : 0 < triple a b c := by
    rw [triple_rot]
    refine lt_of_le_of_ne K1 fun h => ?_
    obtain ⟨s, t, ht, hcs⟩ := K2 h.symm
    exact coplanar_edge hfan hside.symm haV (by rw [pair_comm]; exact hnE) hbc ht hcs
  have hB : ∀ e ∈ E, b ∈ e → ∀ y ∈ affGe {0} e, y ∉ tri a b c := by
    rintro e he hbe y hy ⟨y0, -, y2⟩
    refine cone_at_node hfan hWb he hbe hy ⟨y0, ?_⟩
    have hid : triple a b c * triple b y p =
        triple b c y * triple b a p + triple a b y * triple b c p := by tr
    have hpos : 0 < triple a b c * triple b y p := by
      rw [hid, hbap]; exact add_pos (mul_pos y0 hDp) (mul_pos y2 hconv)
    exact (pos_iff_pos_of_mul_pos hpos).1 hDm
  have hTm := tri_empty hfan hfs hDm hbV hside (side_of_edge hfan hbc) hB
  have hc2' : 0 ≤ triple a c u := by
    by_contra hneg
    push Not at hneg
    obtain ⟨τ, hτ, -, hy⟩ := tri_push (a := a) (b := b) (c := c) (n := a) (x := u)
      (by rw [← triple_rot]; exact hDm.le) (by rw [show triple c a a = 0 by tr])
      (by rw [show triple a b a = 0 by tr])
      (fun h => by rw [← triple_rot] at h; exact absurd h hDm.ne')
      (fun _ => by rw [show triple c a u = -triple a c u by tr]; linarith) (fun _ => hstrict)
    exact hTm _ hau _ ((cone_pair_iff h0a h0u).2 ⟨1, τ, zero_le_one, hτ.le, by rw [one_smul]⟩) hy
  refine ⟨hnE, hstrict, hside, hDm, hTm, ?_, hc2'⟩
  have hp := plucker a w1 b c u
  have hpos : 0 < triple a w1 c * triple a b u := by
    rw [hp]; exact add_pos_of_nonneg_of_pos (mul_nonneg hc1.le hc2') (mul_pos hu hDm)
  exact (pos_iff_pos_of_mul_pos hpos).2 hstrict

/-! ### The nodes of a face -/

/-- The nodes `v 0, ..., v K` of a face, in order, continued with period `K + 1`. -/
structure FaceChain (V : Set Space) (E : Set (Set Space)) (v : ℕ → Space) (K : ℕ) : Prop where
  dart : ∀ j, {v j, v (j + 1)} ∈ E
  conv : ∀ j, 0 < triple (v (j + 1)) (v (j + 1 + 1)) (v j)
  wedge : ∀ j, ∀ r ∈ EE (v (j + 1)) E,
    ¬(0 < triple (v (j + 1)) (v (j + 1 + 1)) r ∧ 0 < triple (v (j + 1)) r (v j))
  per : ∀ j, v (j + (K + 1)) = v j
  inj : ∀ i j, i ≤ K → j ≤ K → v i = v j → v (i + 1) = v (j + 1) → i = j

/-- The next dart of a face, with the convexity at its node. -/
theorem face_step (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {a b : Space}
    (hd : (a, b) ∈ dartsOfHyp E V) :
    ∃ c, ffOfHyp 0 V E (a, b) = (b, c) ∧ (b, c) ∈ dartsOfHyp E V ∧ 0 < triple b c a ∧
      ∀ r ∈ EE b E, ¬(0 < triple b c r ∧ 0 < triple b r a) := by
  obtain ⟨ho, -⟩ := dart_edge hfan hfs hd
  obtain ⟨t, hff, ht, htv⟩ := ff_dart hfan ho
  have hd' : (b, t) ∈ dartsOfHyp E V := Or.inl ht
  obtain ⟨w, hw, -, hT, -, hmin⟩ := dart_geom hfan hfs hd'
  rw [htv] at hw
  subst hw
  exact ⟨t, hff, hd', hT, hmin⟩

/-- The face of a dart as a chain of nodes. -/
theorem exists_chain (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {d0 : Space × Space}
    (hd0 : d0 ∈ dartsOfHyp E V) :
    ∃ (v : ℕ → Space) (K : ℕ), FaceChain V E v K ∧
      (∀ j, (ffOfHyp 0 V E)^[j] d0 = (v j, v (j + 1))) ∧ (ffOfHyp 0 V E)^[K + 1] d0 = d0 ∧
      ∀ i j, i ≤ K → j ≤ K → (ffOfHyp 0 V E)^[i] d0 = (ffOfHyp 0 V E)^[j] d0 → i = j := by
  classical
  obtain ⟨F, hF⟩ : ∃ F, F = ffOfHyp 0 V E := ⟨_, rfl⟩
  rw [← hF]
  have hstep : ∀ {a b : Space}, (a, b) ∈ dartsOfHyp E V →
      ∃ c, F (a, b) = (b, c) ∧ (b, c) ∈ dartsOfHyp E V ∧ 0 < triple b c a ∧
        ∀ r ∈ EE b E, ¬(0 < triple b c r ∧ 0 < triple b r a) := by
    intro a b hd; rw [hF]; exact face_step hfan hfs hd
  have hmem : ∀ j, F^[j] d0 ∈ dartsOfHyp E V := by
    intro j
    induction j with
    | zero => exact hd0
    | succ j ih =>
      rw [iterate_succ_apply']
      obtain ⟨c, hc, hc', -⟩ := hstep (show ((F^[j] d0).1, (F^[j] d0).2) ∈ dartsOfHyp E V from ih)
      have h2 : F (F^[j] d0) = ((F^[j] d0).2, c) := hc
      rw [h2]; exact hc'
  have hsnd : ∀ j, (F^[j] d0).2 = (F^[j + 1] d0).1 := by
    intro j
    obtain ⟨c, hc, -⟩ := hstep (show ((F^[j] d0).1, (F^[j] d0).2) ∈ dartsOfHyp E V from hmem j)
    have h2 : F (F^[j] d0) = ((F^[j] d0).2, c) := hc
    rw [iterate_succ_apply', h2]
  obtain ⟨v, hv⟩ : ∃ v : ℕ → Space, ∀ j, v j = (F^[j] d0).1 := ⟨_, fun _ => rfl⟩
  have hpair : ∀ j, F^[j] d0 = (v j, v (j + 1)) := fun j => by
    rw [hv, hv]; exact Prod.ext rfl (hsnd j)
  have hdart : ∀ j, (v j, v (j + 1)) ∈ dartsOfHyp E V := fun j => by
    rw [← hpair j]; exact hmem j
  have geom : ∀ j, 0 < triple (v (j + 1)) (v (j + 1 + 1)) (v j) ∧ ∀ r ∈ EE (v (j + 1)) E,
      ¬(0 < triple (v (j + 1)) (v (j + 1 + 1)) r ∧ 0 < triple (v (j + 1)) r (v j)) := by
    intro j
    obtain ⟨c, hc, -, hT, hmin⟩ := hstep (hdart j)
    have e : (v (j + 1), c) = (v (j + 1), v (j + 1 + 1)) := by
      rw [← hc, ← hpair j, ← iterate_succ_apply' F j d0]; exact hpair (j + 1)
    have hcc : c = v (j + 1 + 1) := (Prod.ext_iff.1 e).2
    subst hcc
    exact ⟨hT, hmin⟩
  obtain ⟨hfinD, -, -, hperm, -⟩ := HYP_is_hypermap (x := 0) hfan
  rw [← hF] at hperm
  have hex := exists_period hfinD hperm hd0
  have hk := Nat.find_spec hex
  have hmin : ∀ i, i < Nat.find hex → ¬(0 < i ∧ F^[i] d0 = d0) := fun i hi => Nat.find_min hex hi
  obtain ⟨K, hK⟩ : ∃ K, Nat.find hex = K + 1 := Nat.exists_eq_succ_of_ne_zero hk.1.ne'
  rw [hK] at hk hmin
  have hinj : ∀ i j, i ≤ K → j ≤ K → F^[i] d0 = F^[j] d0 → i = j := by
    have aux : ∀ i j, i < j → j ≤ K → F^[i] d0 ≠ F^[j] d0 := by
      intro i j hij hj h
      have hFinj : Injective F := hperm.2.1
      have h3 : F^[j - i] d0 = d0 := by
        apply hFinj.iterate i
        rw [← iterate_add_apply, Nat.add_sub_cancel' hij.le]; exact h.symm
      exact hmin (j - i) (by omega) ⟨by omega, h3⟩
    intro i j hi hj h
    rcases lt_trichotomy i j with h1 | h1 | h1
    · exact absurd h (aux i j h1 hj)
    · exact h1
    · exact absurd h.symm (aux j i h1 hi)
  refine ⟨v, K, ⟨fun j => (dart_edge hfan hfs (hdart j)).1, fun j => (geom j).1,
    fun j => (geom j).2, ?_, ?_⟩, hpair, hk.2, hinj⟩
  · intro j
    rw [hv, hv, iterate_add_apply, hk.2]
  · intro i j hi hj h1 h2
    exact hinj i j hi hj (by rw [hpair i, hpair j, h1, h2])

/-! ### The triangulation of a face -/

/-- The statement of the induction. -/
def Qm (V : Set Space) (E : Set (Set Space)) (v : ℕ → Space) (K m : ℕ) : Prop :=
  (∀ j, 1 ≤ j → j < m → 0 < triple (v 0) (v j) (v (j + 1)) ∧
      ∀ e ∈ E, ∀ y ∈ affGe {0} e, y ∉ tri (v 0) (v j) (v (j + 1))) ∧
    (∀ j, 2 ≤ j → j ≤ m → 0 < triple (v 0) (v 1) (v j) ∧ 0 ≤ triple (v 0) (v j) (v K)) ∧
    ∀ j, 2 ≤ j → j < m → {v 0, v j} ∉ E ∧ 0 < triple (v 0) (v j) (v K) ∧ Side V E (v 0) (v j)

/-- The wedge at the first node of a chain. -/
theorem chain_base {v : ℕ → Space} {K : ℕ} (hC : FaceChain V E v K) :
    0 < triple (v 0) (v 1) (v K) ∧
      (∀ r ∈ EE (v 0) E, ¬(0 < triple (v 0) (v 1) r ∧ 0 < triple (v 0) r (v K))) ∧
      {v 0, v K} ∈ E := by
  have hv1 : v (K + 1) = v 0 := by have := hC.per 0; rwa [zero_add] at this
  have hv2 : v (K + 1 + 1) = v 1 := by
    have := hC.per 1; rwa [show 1 + (K + 1) = K + 1 + 1 by omega] at this
  have h1 := hC.conv K
  have h2 := hC.wedge K
  have h3 := hC.dart K
  rw [hv1, hv2] at h1 h2
  rw [hv1, pair_comm] at h3
  exact ⟨h1, h2, h3⟩

theorem chain_induction (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {v : ℕ → Space} {K : ℕ}
    (hC : FaceChain V E v K) : ∀ m, 1 ≤ m → m ≤ K → Qm V E v K m := by
  obtain ⟨hu, hW0, hau⟩ := chain_base hC
  have hv1 : v (K + 1) = v 0 := by have := hC.per 0; rwa [zero_add] at this
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro _
    exact ⟨fun j h1 h2 => by omega, fun j h1 h2 => by omega, fun j h1 h2 => by omega⟩
  | succ m hm ih =>
    intro hle
    have hQ := ih (by omega)
    rcases Nat.eq_or_lt_of_le hm with h1 | h1
    · subst h1
      obtain ⟨hD, hT, hc⟩ := step_geom1 hfan hfs (hC.dart 0) (hC.dart 1) (hC.conv 0) (hC.wedge 0)
        hu hau
      refine ⟨fun j h1 h2 => ?_, fun j h1 h2 => ?_, fun j h1 h2 => by omega⟩
      · obtain rfl : j = 1 := by omega
        exact ⟨hD, hT⟩
      · obtain rfl : j = 2 := by omega
        exact ⟨hD, hc⟩
    · obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
      obtain ⟨hDi, hTi⟩ := hQ.1 i (by omega) (by omega)
      obtain ⟨hc1, hc2⟩ := hQ.2.1 (i + 1) (by omega) le_rfl
      have hnot : ¬(v (i + 1) = v K ∧ v (i + 1 + 1) = v 0) := by
        rintro ⟨e1, e2⟩
        have := hC.inj (i + 1) K (by omega) le_rfl e1 (by rw [e2, hv1])
        omega
      obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := step_geom hfan hfs hDi hTi hc1 hc2 hu hW0 hau
        (hC.dart (i + 1)) (hC.conv i) (hC.wedge i) hnot
      refine ⟨fun j h1 h2 => ?_, fun j h1 h2 => ?_, fun j h1 h2 => ?_⟩
      · rcases Nat.lt_or_ge j (i + 1) with h | h
        · exact hQ.1 j h1 h
        · obtain rfl : j = i + 1 := by omega
          exact ⟨g4, g5⟩
      · rcases Nat.lt_or_ge j (i + 1 + 1) with h | h
        · exact hQ.2.1 j h1 (by omega)
        · obtain rfl : j = i + 1 + 1 := by omega
          exact ⟨g6, g7⟩
      · rcases Nat.lt_or_ge j (i + 1) with h | h
        · exact hQ.2.2 j h1 h
        · obtain rfl : j = i + 1 := by omega
          exact ⟨g1, g2, g3⟩

/-- A face is triangulated from its first node: the triangles `v 0, v j, v (j + 1)` are
positively oriented and the fan does not meet them, the nodes `v j` are on the same side of the
first edge, and the diagonals from `v 0` are not edges and are sides. -/
theorem chain_tri (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {v : ℕ → Space} {K : ℕ}
    (hC : FaceChain V E v K) : Qm V E v K K := by
  rcases Nat.eq_zero_or_pos K with h | h
  · subst h
    exact ⟨fun j h1 h2 => by omega, fun j h1 h2 => by omega, fun j h1 h2 => by omega⟩
  · exact chain_induction hfan hfs hC K h le_rfl

end Kepler.Sample
