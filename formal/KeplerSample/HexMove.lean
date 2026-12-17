/-
Sample port: a node of a minimizing hexagon turns about its neighbour (`CUXVZOZ` of
`local/hexagons.hl`), not as in Flyspeck.

* `hmove_raw`: the node `b`, which is not straight, turns about `a` towards `c`; each triple
  product of the hexagon that is zero has a positive derivative or is zero for every position
  of `b`.
* `hmove`: the same, when `c` is not straight or the angle at `b` is obtuse.
-/
import KeplerSample.HexBase

namespace Kepler.Sample
open Set Function Real Filter Topology

local macro "cr" : tactic =>
  `(tactic| (simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, PiLp.neg_apply, smul_eq_mul]; ring))

section
variable {a b c d e f : Space}

theorem hmove_raw (tm : Flyspeck.P_main_nonlinear_terminal_v11)
    (h : HB a b c d e f) (hmin : HLe a b c d e f)
    (hac : 301 / 100 < dist a c) (hbd : 301 / 100 < dist b d) (hbe : 301 / 100 < dist b e)
    (hbf : 301 / 100 < dist f b) (T1 : 0 < triple a b c)
    (k2 : 0 < triple b c d ∨ (triple b c d = 0 ∧ 0 < triple a b (cross c d)))
    (k5 : 0 < triple f a b ∨ (triple f a b = 0 ∧ 0 < triple a b (cross f a)))
    (k3 : (0 < triple a b d ∨ (triple a b d = 0 ∧ 0 < triple a b (cross d a))) ∨
      ∀ r, triple a r d = 0)
    (k3' : 0 < triple a b e ∨ (triple a b e = 0 ∧ 0 < triple a b (cross e a)))
    (k4 : 0 < triple b c e ∨ (triple b c e = 0 ∧ 0 < triple a b (cross c e)))
    (k4' : (0 < triple b c f ∨ (triple b c f = 0 ∧ 0 < triple a b (cross c f))) ∨
      ∀ r, triple r c f = 0)
    (k6 : 0 < triple d e b ∨ (triple d e b = 0 ∧ 0 < triple a b (cross d e)))
    (k6' : 0 < triple e f b ∨ (triple e f b = 0 ∧ 0 < triple a b (cross e f))) :
    dist b c = 2 := by
  by_contra hne
  have hbc : 2 < dist b c := lt_of_le_of_ne h.ebc.1 (Ne.symm hne)
  have ha : a ≠ 0 := ne_zero_of_norm h.na.1
  have tr1 : ∀ r : Space, triple a r c = inner ℝ r (cross c a) := fun r => by cr
  have tr2 : ∀ r : Space, triple r c d = inner ℝ r (cross c d) := fun r => by cr
  have tr5 : ∀ r : Space, triple f a r = inner ℝ r (cross f a) := fun r => by cr
  have tr3 : ∀ r : Space, triple a r d = inner ℝ r (cross d a) := fun r => by cr
  have tr3' : ∀ r : Space, triple a r e = inner ℝ r (cross e a) := fun r => by cr
  have tr4 : ∀ r : Space, triple r c e = inner ℝ r (cross c e) := fun r => by cr
  have tr4' : ∀ r : Space, triple r c f = inner ℝ r (cross c f) := fun r => by cr
  have tr6 : ∀ r : Space, triple d e r = inner ℝ r (cross d e) := fun r => by cr
  have tr6' : ∀ r : Space, triple e f r = inner ℝ r (cross e f) := fun r => by cr
  have hT' : triple a c b ≠ 0 := by rw [triple_swap]; exact neg_ne_zero.2 T1.ne'
  have hd : 0 < FS.delta_x (‖a‖ * ‖a‖) (‖c‖ * ‖c‖) (‖b‖ * ‖b‖) (dist c b * dist c b)
      (dist a b * dist a b) (dist a c * dist a c) := by
    have e := delta_x_triple a c b
    simp only [sq] at e
    rw [e]
    have := mul_self_pos.2 hT'
    linarith
  have cb : dist c b = dist b c := dist_comm _ _
  obtain ⟨ε, hε, Hε⟩ := taum_edge_decr tm h.na h.nc h.nb
    ⟨by rw [cb]; exact h.ebc.1, by rw [cb]; exact h.ebc.2⟩
    ⟨h.eab.1, by linarith [h.eab.2]⟩ (by linarith) hd
  have E1 := rotA_gt ha (w := c) T1
  have E2 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 2 < dist (rotA a b θ) c :=
    ((rotA_dist_tendsto a b c).eventually (lt_mem_nhds hbc)).filter_mono nhdsWithin_le_nhds
  have E3 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 301 / 100 < dist (rotA a b θ) d :=
    ((rotA_dist_tendsto a b d).eventually (lt_mem_nhds hbd)).filter_mono nhdsWithin_le_nhds
  have E3' : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 301 / 100 < dist (rotA a b θ) e :=
    ((rotA_dist_tendsto a b e).eventually (lt_mem_nhds hbe)).filter_mono nhdsWithin_le_nhds
  have E3'' : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 301 / 100 < dist (rotA a b θ) f :=
    ((rotA_dist_tendsto a b f).eventually
      (lt_mem_nhds (by rw [dist_comm]; exact hbf))).filter_mono nhdsWithin_le_nhds
  have E4 := rotA_keep ha (u := b) (w := cross c a) (Or.inl (by rw [← tr1]; exact T1))
  have E5 := rotA_keep ha (u := b) (w := cross c d) (by rw [← tr2]; exact k2)
  have E6 := rotA_keep ha (u := b) (w := cross f a) (by rw [← tr5]; exact k5)
  have E8 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 ≤ triple a (rotA a b θ) d := by
    rcases k3 with k | k
    · filter_upwards [rotA_keep ha (u := b) (w := cross d a) (by rw [← tr3]; exact k)] with θ hθ
      rw [tr3]
      exact hθ.le
    · exact Eventually.of_forall fun θ => (k _).ge
  have E8' := rotA_keep ha (u := b) (w := cross e a) (by rw [← tr3']; exact k3')
  have E9 := rotA_keep ha (u := b) (w := cross c e) (by rw [← tr4]; exact k4)
  have E9' : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 ≤ triple (rotA a b θ) c f := by
    rcases k4' with k | k
    · filter_upwards [rotA_keep ha (u := b) (w := cross c f) (by rw [← tr4']; exact k)] with θ hθ
      rw [tr4']
      exact hθ.le
    · exact Eventually.of_forall fun θ => (k _).ge
  have E10 := rotA_keep ha (u := b) (w := cross d e) (by rw [← tr6]; exact k6)
  have E10' := rotA_keep ha (u := b) (w := cross e f) (by rw [← tr6']; exact k6')
  have E7 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), dist c b - ε < dist (rotA a b θ) c :=
    ((rotA_dist_tendsto a b c).eventually
      (lt_mem_nhds (by rw [cb]; linarith))).filter_mono nhdsWithin_le_nhds
  obtain ⟨θ, e1, e2, e3, e3', e3'', e4, e5, e6, e7, e8, e8', e9, e9', e10, e10'⟩ :=
    (E1.and (E2.and (E3.and (E3'.and (E3''.and (E4.and (E5.and (E6.and (E7.and (E8.and (E8'.and
      (E9.and (E9'.and (E10.and E10')))))))))))))).exists
  have f1 : dist (rotA a b θ) c < dist b c := rotA_dist_lt ha e1
  have nb' : ‖rotA a b θ‖ = ‖b‖ := rotA_norm ha b θ
  have ga : dist a (rotA a b θ) = dist a b := by rw [dist_comm, rotA_dist ha, dist_comm]
  have h' : HB a (rotA a b θ) c d e f :=
    { h with
      nb := by rw [nb']; exact h.nb
      eab := by rw [ga]; exact h.eab
      ebc := ⟨e2.le, by linarith [h.ebc.2]⟩
      dbd := by linarith
      dfb := by rw [dist_comm]; linarith
      dbe := by linarith
      tb := by rw [tr1]; exact e4.le
      tc := by rw [tr2]; exact e5.le
      ta := by rw [tr5]; exact e6.le
      pa := e8
      pb := by rw [tr4]; exact e9.le
      pe := by rw [tr6']; exact e10'.le
      qa := by rw [tr3']; exact e8'.le
      qb := e9'
      qd := by rw [tr6]; exact e10.le }
  have hm := hmin _ _ _ _ _ _ h'
  have hT'' : triple a c (rotA a b θ) ≠ 0 := by
    rw [triple_swap, tr1]
    exact neg_ne_zero.2 e4.ne'
  have x1 : tau3 a b c = Flyspeck.taum ‖a‖ ‖c‖ ‖b‖ (dist c b) (dist a b) (dist a c) := by
    rw [tau3_swap, tau3_eq_taum hT']
  have x2 : tau3 a (rotA a b θ) c =
      Flyspeck.taum ‖a‖ ‖c‖ ‖b‖ (dist c (rotA a b θ)) (dist a b) (dist a c) := by
    rw [tau3_swap, tau3_eq_taum hT'', nb', ga]
  rw [h.slice, h'.slice, x1, x2] at hm
  have hlt := Hε (dist c (rotA a b θ)) (by rw [dist_comm c (rotA a b θ)]; exact e7)
    (by rw [dist_comm c (rotA a b θ), cb]; exact f1)
  linarith

/-- `CUXVZOZ`: the node `b`, which is not straight, turns about `a` towards `c`, when `c` is not
straight or the angle at `b` is obtuse. -/
theorem hmove (tm : Flyspeck.P_main_nonlinear_terminal_v11)
    (h : HB a b c d e f) (hmin : HLe a b c d e f)
    (hac : 301 / 100 < dist a c) (hbd : 301 / 100 < dist b d) (hbe : 301 / 100 < dist b e)
    (hbf : 301 / 100 < dist f b) (T1 : 0 < triple a b c)
    (G : 0 < triple b c d ∨ inner ℝ (cross b a) (cross b c) < 0) : dist b c = 2 := by
  have iab := h.iab
  have ibc := h.rot.iab
  have ide := h.rot.rot.rot.iab
  have ief := h.rot.rot.rot.rot.iab
  have ibd := h.rot.iac
  have ice := h.rot.rot.iac
  have iea := h.rot.rot.rot.rot.iac
  have ifb := h.rot.rot.rot.rot.rot.iac
  have obC : triple b c d = 0 → inner ℝ (cross b a) (cross b c) < 0 := by
    intro h0
    rcases G with g | g
    · linarith
    · exact g
  refine hmove_raw tm h hmin hac hbd hbe hbf T1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  -- the node `c`
  · rcases eq_or_lt_of_le h.tc with e0 | pos
    swap
    · exact Or.inl pos
    refine Or.inr ⟨e0.symm, ?_⟩
    obtain ⟨l, m, hl, hm, hc⟩ := h.rot.cone e0.symm
    have ob := obC e0.symm
    have key := alg_b a b d l m
    rw [← hc] at key
    have k1 := mul_pos hl (neg_pos.2 ob)
    exact (mul_pos_iff_of_pos_left hm).1 (by rw [key]; linarith)
  -- the node `a`
  · rcases eq_or_lt_of_le h.ta with e0 | pos
    swap
    · exact Or.inl pos
    refine Or.inr ⟨e0.symm, ?_⟩
    obtain ⟨l, m, hl, hm, ha⟩ := h.rot.rot.rot.rot.rot.cone e0.symm
    have key := alg_a f b l m
    rw [← ha] at key
    rw [key]
    exact mul_pos (mul_pos hl hm) ifb
  -- the triple `a b d`
  · rcases eq_or_lt_of_le h.pa with e0 | pos
    swap
    · exact Or.inl (Or.inl pos)
    obtain ⟨α, β, hd⟩ := span_of_triple iab e0.symm
    have k1 : triple c (α • a + β • b) a = -(β * triple a b c) := by cr
    have hs := h.qc
    rw [hd, k1] at hs
    have hβ : β ≤ 0 := by
      by_contra hc
      have := mul_pos (not_le.1 hc) T1
      linarith
    rcases eq_or_lt_of_le hβ with hβ0 | hβn
    · right
      intro r
      rw [hd, hβ0]
      cr
    · left
      refine Or.inr ⟨e0.symm, ?_⟩
      have k3 : triple a b (cross (α • a + β • b) a) = -(β * triple a b (cross a b)) := by cr
      rw [hd, k3]
      have := mul_pos (neg_pos.2 hβn) iab
      linarith
  -- the triple `a b e`
  · rcases eq_or_lt_of_le h.qa with e0 | pos
    swap
    · exact Or.inl pos
    refine Or.inr ⟨e0.symm, ?_⟩
    obtain ⟨α, β, he⟩ := span_of_triple iab e0.symm
    have k1 : triple a c (α • a + β • b) = -(β * triple a b c) := by cr
    have hs := h.ace
    rw [he, k1] at hs
    have hβ : β ≤ 0 := by
      by_contra hc
      have := mul_pos (not_le.1 hc) T1
      linarith
    have hβ0 : β ≠ 0 := by
      rintro rfl
      have k2 : triple (α • a + (0 : ℝ) • b) a (cross (α • a + (0 : ℝ) • b) a) = 0 := by cr
      rw [← he] at k2
      linarith
    have k3 : triple a b (cross (α • a + β • b) a) = -(β * triple a b (cross a b)) := by cr
    rw [he, k3]
    have := mul_pos (neg_pos.2 (lt_of_le_of_ne hβ hβ0)) iab
    linarith
  -- the triple `b c e`
  · rcases eq_or_lt_of_le h.pb with e0 | pos
    swap
    · exact Or.inl pos
    refine Or.inr ⟨e0.symm, ?_⟩
    obtain ⟨α, β, he⟩ := span_of_triple ibc e0.symm
    have k1 : triple a c (α • b + β • c) = -(α * triple a b c) := by cr
    have hs := h.ace
    rw [he, k1] at hs
    have hα : α ≤ 0 := by
      by_contra hc
      have := mul_pos (not_le.1 hc) T1
      linarith
    have hα0 : α ≠ 0 := by
      rintro rfl
      have k2 : triple c ((0 : ℝ) • b + β • c) (cross c ((0 : ℝ) • b + β • c)) = 0 := by cr
      rw [← he] at k2
      linarith
    have hαn := lt_of_le_of_ne hα hα0
    have ob : inner ℝ (cross b a) (cross b c) < 0 := by
      rcases G with g | g
      · exfalso
        have k4 : triple c d (α • b + β • c) = α * triple b c d := by cr
        have ht := h.td
        rw [he, k4] at ht
        have := mul_neg_of_neg_of_pos hαn g
        linarith
      · exact g
    have k3 : triple a b (cross c (α • b + β • c)) = α * inner ℝ (cross b a) (cross b c) := by
      cr
    rw [he, k3]
    exact mul_pos_of_neg_of_neg hαn ob
  -- the triple `b c f`
  · rcases eq_or_lt_of_le h.qb with e0 | pos
    swap
    · exact Or.inl (Or.inl pos)
    obtain ⟨α, β, hf⟩ := span_of_triple ibc e0.symm
    have k1 : triple (α • b + β • c) a c = -(α * triple a b c) := by cr
    have hs := h.pf
    rw [hf, k1] at hs
    have hα : α ≤ 0 := by
      by_contra hc
      have := mul_pos (not_le.1 hc) T1
      linarith
    rcases eq_or_lt_of_le hα with hα0 | hαn
    · right
      intro r
      rw [hf, hα0]
      cr
    · left
      refine Or.inr ⟨e0.symm, ?_⟩
      have ob : inner ℝ (cross b a) (cross b c) < 0 := by
        rcases G with g | g
        · exfalso
          have k4 : triple c d (α • b + β • c) = α * triple b c d := by cr
          have ht := h.pc
          rw [hf, k4] at ht
          have := mul_neg_of_neg_of_pos hαn g
          linarith
        · exact g
      have k3 : triple a b (cross c (α • b + β • c)) =
          α * inner ℝ (cross b a) (cross b c) := by cr
      rw [hf, k3]
      exact mul_pos_of_neg_of_neg hαn ob
  -- the triple `d e b`
  · rcases eq_or_lt_of_le h.qd with e0 | pos
    swap
    · exact Or.inl pos
    refine Or.inr ⟨e0.symm, ?_⟩
    obtain ⟨α, β, hb⟩ := span_of_triple ide e0.symm
    rcases eq_or_lt_of_le h.pd with e1 | te
    · obtain ⟨p, q, ha⟩ := span_of_triple ide e1.symm
      have k1 : triple (p • d + q • e) (α • d + β • e) c = (p * β - q * α) * triple c d e := by
        cr
      have T1' := T1
      rw [ha, hb, k1] at T1'
      have hpos : 0 < p * β - q * α := by
        by_contra hc
        have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) h.td
        linarith
      have k3 : triple (p • d + q • e) (α • d + β • e) (cross d e) =
          (p * β - q * α) * triple d e (cross d e) := by cr
      rw [ha, hb, k3]
      exact mul_pos hpos ide
    · have k1 : triple a (α • d + β • e) d = -(β * triple d e a) := by cr
      have hs := h.pa
      rw [hb, k1] at hs
      have hβ : β ≤ 0 := by
        by_contra hc
        have := mul_pos (not_le.1 hc) te
        linarith
      have hβ0 : β ≠ 0 := by
        rintro rfl
        have k2 : triple (α • d + (0 : ℝ) • e) d (cross (α • d + (0 : ℝ) • e) d) = 0 := by cr
        rw [← hb] at k2
        linarith
      have hβn := lt_of_le_of_ne hβ hβ0
      have k4 : triple (α • d + β • e) c d = β * triple c d e := by cr
      have htc := h.tc
      rw [hb, k4] at htc
      have td0 : triple c d e = 0 := by
        refine le_antisymm ?_ h.td
        by_contra hc
        have := mul_neg_of_neg_of_pos hβn (not_le.1 hc)
        linarith
      have tc0 : triple b c d = 0 := by rw [hb, k4, td0, mul_zero]
      have ob := obC tc0
      obtain ⟨l, m, hl, hm, hc⟩ := h.rot.cone tc0
      have k5 : β * m * triple a (α • d + β • e) (cross d e) =
          inner ℝ (cross (α • d + β • e) a)
            (cross (α • d + β • e) (l • (α • d + β • e) + m • d)) := by cr
      rw [← hb, ← hc] at k5
      have bm : β * m < 0 := mul_neg_of_neg_of_pos hβn hm
      by_contra hX
      have := mul_nonneg_of_nonpos_of_nonpos bm.le (not_lt.1 hX)
      linarith
  -- the triple `e f b`
  · rcases eq_or_lt_of_le h.pe with e0 | pos
    swap
    · exact Or.inl pos
    refine Or.inr ⟨e0.symm, ?_⟩
    obtain ⟨α, β, hb⟩ := span_of_triple ief e0.symm
    rcases eq_or_lt_of_le h.tf with e1 | tf
    · obtain ⟨p, q, ha⟩ := span_of_triple ief e1.symm
      have k1 : triple (p • e + q • f) (α • e + β • f) c = (p * β - q * α) * triple e f c := by
        cr
      have T1' := T1
      rw [ha, hb, k1] at T1'
      have hpos : 0 < p * β - q * α := by
        by_contra hc
        have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) h.qe
        linarith
      have k3 : triple (p • e + q • f) (α • e + β • f) (cross e f) =
          (p * β - q * α) * triple e f (cross e f) := by cr
      rw [ha, hb, k3]
      exact mul_pos hpos ief
    · have j1 : triple f a (α • e + β • f) = α * triple e f a := by cr
      have j2 : triple a (α • e + β • f) e = -(β * triple e f a) := by cr
      have j3 : triple (α • e + β • f) c e = β * triple e f c := by cr
      have j4 : triple (α • e + β • f) c f = -(α * triple e f c) := by cr
      have s1 := h.ta
      have s2 := h.qa
      have s3 := h.pb
      have s4 := h.qb
      rw [hb, j1] at s1
      rw [hb, j2] at s2
      rw [hb, j3] at s3
      rw [hb, j4] at s4
      have hα : 0 ≤ α := by
        by_contra hc
        have := mul_neg_of_neg_of_pos (not_le.1 hc) tf
        linarith
      have hβ : β ≤ 0 := by
        by_contra hc
        have := mul_pos (not_le.1 hc) tf
        linarith
      rcases eq_or_lt_of_le h.qe with e2 | qe
      swap
      · exfalso
        have hβ' : 0 ≤ β := by
          by_contra hc
          have := mul_neg_of_neg_of_pos (not_le.1 hc) qe
          linarith
        have hα' : α ≤ 0 := by
          by_contra hc
          have := mul_pos (not_le.1 hc) qe
          linarith
        have hα0 : α = 0 := le_antisymm hα' hα
        have hβ0 : β = 0 := le_antisymm hβ hβ'
        have b0 : b = 0 := by
          rw [hb, hα0, hβ0]
          module
        have nb := h.nb.1
        rw [b0, norm_zero] at nb
        norm_num at nb
      obtain ⟨γ, δ, hc⟩ := span_of_triple ief e2.symm
      have j5 : triple a (α • e + β • f) (γ • e + δ • f) =
          (α * δ - β * γ) * triple e f a := by cr
      have T1' := T1
      rw [hb, hc, j5] at T1'
      have hpos : 0 < α * δ - β * γ := (mul_pos_iff_of_pos_right tf).1 T1'
      have ob : inner ℝ (cross b a) (cross b c) < 0 := by
        rcases G with g | g
        · exfalso
          have j6 : triple (α • e + β • f) (γ • e + δ • f) d =
              (α * δ - β * γ) * triple d e f := by cr
          have g' := g
          rw [hb, hc, j6] at g'
          have te : 0 < triple d e f := (mul_pos_iff_of_pos_left hpos).1 g'
          have j7 : triple d e (α • e + β • f) = β * triple d e f := by cr
          have s5 := h.qd
          rw [hb, j7] at s5
          have hβ' : 0 ≤ β := by
            by_contra hc'
            have := mul_neg_of_neg_of_pos (not_le.1 hc') te
            linarith
          have hβ0 : β = 0 := le_antisymm hβ hβ'
          exact ray_false h.ne h.nb hα (by rw [hb, hβ0]; module)
            (by rw [dist_comm]; linarith [h.dbe])
        · exact g
      have j8 : (α * δ - β * γ) * triple a (α • e + β • f) (cross e f) =
          -inner ℝ (cross (α • e + β • f) a) (cross (α • e + β • f) (γ • e + δ • f)) := by cr
      rw [← hb, ← hc] at j8
      exact (mul_pos_iff_of_pos_left hpos).1 (by rw [j8]; linarith)

end

end Kepler.Sample
