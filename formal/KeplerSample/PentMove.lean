/-
Sample port: a node of a minimizing pentagon turns about its neighbour (`CUXVZOZ` of
`local/CUXVZOZ.hl`), not as in Flyspeck.

* `PB.slice`: the pentagon cut along the diagonal `(a, c)`.
* `pmove_raw`: the edge `(b, c)`, with upper bound at most `2.52`, of a minimizer has its least
  length, when `b` is not straight and the triple products with `b` that are zero have a
  positive derivative as `b` turns about `a`.
* `PB.iab`, `PB.iac`, `PB.cone`: two nodes are not collinear with the origin, and a node whose
  triple product is zero is in the open cone on its neighbours.
* `pmove`: the same, when the next node `c` is not straight or the angle at `b` is obtuse; the
  conditions of `pmove_raw` follow from the convexity of the pentagon.
-/
import KeplerSample.PentBase

namespace Kepler.Sample
open Set Function Real Filter Topology

local macro "cr" : tactic =>
  `(tactic| (simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, PiLp.neg_apply, smul_eq_mul]; ring))

section
variable {l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 : ℝ} {a b c d e : Space}

/-- The pentagon cut along the diagonal `(a, c)`. -/
theorem PB.slice (h : PB l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b c d e)
    (hI : 0 < triple a c (cross a c)) : tauP a b c d e = tau3 a b c + tauQ a c d e := by
  have hz : ¬ Collinear ℝ {0, a, c} := not_collinear_of_triple hI.ne'
  have := pent_slice0 h.poly (by simpa [pent5] using hz)
  simpa [pent5, tauP, tauQ] using this

theorem span_of_triple {x w u : Space} (hI : 0 < triple x w (cross x w))
    (hT : triple x w u = 0) : ∃ α γ : ℝ, u = α • x + γ • w := by
  have E0 := tri_expand' hI.ne' u
  rw [hT, zero_div, zero_smul, add_zero] at E0
  exact ⟨_, _, E0⟩

theorem PB.iab (h : PB l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b c d e) :
    0 < triple a b (cross a b) :=
  diag_indep2 h.na h.nb h.nb.1 (by rw [dist_comm]; linarith [h.eab.2, h.hi.1])
    (by rw [dist_self]; norm_num) (by linarith [h.eab.1, h.lo.1])

theorem PB.iac (h : PB l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b c d e) :
    0 < triple a c (cross a c) := by
  rcases h.sh.2.1 with s | s
  · rw [triple_cc c a]
    exact diag_indep2 h.nc h.na h.nb.1 (by linarith [h.ebc.2, h.hi.2.1])
      (by rw [dist_comm]; linarith [h.eab.2]) (by rw [dist_comm]; linarith [h.dac])
  · exact diag_indep2 h.na h.nc h.nb.1 (by rw [dist_comm]; linarith [h.eab.2, h.hi.1])
      (by linarith [h.ebc.2]) (by linarith [h.dac])

/-- A node whose triple product is zero is in the open cone on its neighbours. -/
theorem PB.cone (h : PB l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b c d e) (hT : triple a b c = 0) :
    ∃ α γ : ℝ, 0 < α ∧ 0 < γ ∧ b = α • a + γ • c := by
  have cba : dist b a = dist a b := dist_comm _ _
  refine straight_cone h.na h.nb h.nc h.iac hT
    ⟨by rw [cba]; linarith [h.eab.1, h.lo.1], by rw [cba]; linarith [h.eab.2, h.hi.1]⟩
    ⟨by linarith [h.ebc.1, h.lo.2.1], by linarith [h.ebc.2, h.hi.2.1]⟩ ?_ (by linarith [h.dac])
  rcases h.sh.2.1 with s | s
  · exact Or.inl (by rw [cba]; linarith [h.eab.2])
  · exact Or.inr (by linarith [h.ebc.2])

/-- `CUXVZOZ`: the node `b` turns about `a` towards `c`. -/
theorem pmove_raw (tm : Flyspeck.P_main_nonlinear_terminal_v11)
    (h : PB l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b c d e)
    (hmin : PLe l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b c d e)
    (hbd : 301 / 100 < dist b d) (hbe : 301 / 100 < dist b e) (H2 : h2 ≤ 63 / 25)
    (hI : 0 < triple a c (cross a c)) (T1 : 0 < triple a b c)
    (k2 : 0 < triple b c d ∨ (triple b c d = 0 ∧ 0 < triple a b (cross c d)))
    (k5 : 0 < triple e a b ∨ (triple e a b = 0 ∧ 0 < triple a b (cross e a)))
    (k3 : 0 < triple a b d ∨ (triple a b d = 0 ∧ 0 < triple a b (cross d a)))
    (k4 : 0 < triple b c e ∨ (triple b c e = 0 ∧ 0 < triple a b (cross c e)))
    (k6 : 0 < triple d e b ∨ (triple d e b = 0 ∧ 0 < triple a b (cross d e))) :
    dist b c = l2 := by
  by_contra hne
  have hbc : l2 < dist b c := lt_of_le_of_ne h.ebc.1 (Ne.symm hne)
  have ha : a ≠ 0 := ne_zero_of_norm h.na.1
  have tr1 : ∀ r : Space, triple a r c = inner ℝ r (cross c a) := fun r => by cr
  have tr2 : ∀ r : Space, triple r c d = inner ℝ r (cross c d) := fun r => by cr
  have tr5 : ∀ r : Space, triple e a r = inner ℝ r (cross e a) := fun r => by cr
  have tr3 : ∀ r : Space, triple a r d = inner ℝ r (cross d a) := fun r => by cr
  have tr4 : ∀ r : Space, triple r c e = inner ℝ r (cross c e) := fun r => by cr
  have tr6 : ∀ r : Space, triple d e r = inner ℝ r (cross d e) := fun r => by cr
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
    ⟨by rw [cb]; linarith [h.ebc.1, h.lo.2.1], by rw [cb]; linarith [h.ebc.2]⟩
    ⟨by linarith [h.eab.1, h.lo.1], by linarith [h.eab.2, h.hi.1]⟩ (by linarith [h.dac]) hd
  have E1 := rotA_gt ha (w := c) T1
  have E2 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), l2 < dist (rotA a b θ) c :=
    ((rotA_dist_tendsto a b c).eventually (lt_mem_nhds hbc)).filter_mono nhdsWithin_le_nhds
  have E3 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 301 / 100 < dist (rotA a b θ) d :=
    ((rotA_dist_tendsto a b d).eventually (lt_mem_nhds hbd)).filter_mono nhdsWithin_le_nhds
  have E3' : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 301 / 100 < dist (rotA a b θ) e :=
    ((rotA_dist_tendsto a b e).eventually (lt_mem_nhds hbe)).filter_mono nhdsWithin_le_nhds
  have E4 := rotA_keep ha (u := b) (w := cross c a) (Or.inl (by rw [← tr1]; exact T1))
  have E5 := rotA_keep ha (u := b) (w := cross c d) (by rw [← tr2]; exact k2)
  have E6 := rotA_keep ha (u := b) (w := cross e a) (by rw [← tr5]; exact k5)
  have E8 := rotA_keep ha (u := b) (w := cross d a) (by rw [← tr3]; exact k3)
  have E9 := rotA_keep ha (u := b) (w := cross c e) (by rw [← tr4]; exact k4)
  have E10 := rotA_keep ha (u := b) (w := cross d e) (by rw [← tr6]; exact k6)
  have E7 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), dist c b - ε < dist (rotA a b θ) c :=
    ((rotA_dist_tendsto a b c).eventually
      (lt_mem_nhds (by rw [cb]; linarith))).filter_mono nhdsWithin_le_nhds
  obtain ⟨θ, e1, e2, e3, e3', e4, e5, e6, e7, e8, e9, e10⟩ :=
    (E1.and (E2.and (E3.and (E3'.and (E4.and (E5.and (E6.and (E7.and (E8.and
      (E9.and E10)))))))))).exists
  have f1 : dist (rotA a b θ) c < dist b c := rotA_dist_lt ha e1
  have nb' : ‖rotA a b θ‖ = ‖b‖ := rotA_norm ha b θ
  have ga : dist a (rotA a b θ) = dist a b := by rw [dist_comm, rotA_dist ha, dist_comm]
  have h' : PB l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a (rotA a b θ) c d e :=
    ⟨h.na, by rw [nb']; exact h.nb, h.nc, h.nd, h.ne, by rw [ga]; exact h.eab,
      ⟨e2.le, by linarith [h.ebc.2]⟩, h.ecd, h.ede, h.eea, h.dac, h.dad, e3.le, e3'.le, h.dce,
      by rw [tr1]; exact e4.le, by rw [tr2]; exact e5.le, h.td, h.te, by rw [tr5]; exact e6.le,
      by rw [tr3]; exact e8.le, by rw [tr4]; exact e9.le, h.scda, by rw [tr6]; exact e10.le,
      h.seac, h.lo, h.hi, h.sh⟩
  have hm := hmin _ _ _ _ _ h'
  have hT'' : triple a c (rotA a b θ) ≠ 0 := by
    rw [triple_swap, tr1]
    exact neg_ne_zero.2 e4.ne'
  have x1 : tau3 a b c = Flyspeck.taum ‖a‖ ‖c‖ ‖b‖ (dist c b) (dist a b) (dist a c) := by
    rw [tau3_swap, tau3_eq_taum hT']
  have x2 : tau3 a (rotA a b θ) c =
      Flyspeck.taum ‖a‖ ‖c‖ ‖b‖ (dist c (rotA a b θ)) (dist a b) (dist a c) := by
    rw [tau3_swap, tau3_eq_taum hT'', nb', ga]
  rw [h.slice hI, h'.slice hI, x1, x2] at hm
  have hlt := Hε (dist c (rotA a b θ)) (by rw [dist_comm c (rotA a b θ)]; exact e7)
    (by rw [dist_comm c (rotA a b θ), cb]; exact f1)
  linarith

/-- `CUXVZOZ`: the node `b`, which is not straight, turns about `a` towards `c`, when `c` is not
straight or the angle at `b` is obtuse. -/
theorem pmove (tm : Flyspeck.P_main_nonlinear_terminal_v11)
    (h : PB l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b c d e)
    (hmin : PLe l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 a b c d e)
    (hbd : 301 / 100 < dist b d) (hbe : 301 / 100 < dist b e) (H2 : h2 ≤ 63 / 25)
    (T1 : 0 < triple a b c)
    (G : 0 < triple b c d ∨ inner ℝ (cross b a) (cross b c) < 0) : dist b c = l2 := by
  have iab := h.iab
  have ibc := h.rot.iab
  have ide := h.rot.rot.rot.iab
  have ibd := h.rot.iac
  have ice := h.rot.rot.iac
  have ida := h.rot.rot.rot.iac
  have ieb := h.rot.rot.rot.rot.iac
  have obC : triple b c d = 0 → inner ℝ (cross b a) (cross b c) < 0 := by
    intro h0
    rcases G with g | g
    · linarith
    · exact g
  refine pmove_raw tm h hmin hbd hbe H2 h.iac T1 ?_ ?_ ?_ ?_ ?_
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
  · rcases eq_or_lt_of_le h.ta with e0 | pos
    swap
    · exact Or.inl pos
    refine Or.inr ⟨e0.symm, ?_⟩
    obtain ⟨l, m, hl, hm, ha⟩ := h.rot.rot.rot.rot.cone e0.symm
    have key := alg_a e b l m
    rw [← ha] at key
    rw [key]
    exact mul_pos (mul_pos hl hm) ieb
  · rcases eq_or_lt_of_le h.sabd with e0 | pos
    swap
    · exact Or.inl pos
    refine Or.inr ⟨e0.symm, ?_⟩
    obtain ⟨α, β, hd⟩ := span_of_triple iab e0.symm
    have k1 : triple c (α • a + β • b) a = -(β * triple a b c) := by cr
    have hs := h.scda
    rw [hd, k1] at hs
    have hβ : β ≤ 0 := by
      by_contra hc
      have := mul_pos (not_le.1 hc) T1
      linarith
    have hβ0 : β ≠ 0 := by
      rintro rfl
      have k2 : triple (α • a + (0 : ℝ) • b) a (cross (α • a + (0 : ℝ) • b) a) = 0 := by cr
      rw [← hd] at k2
      linarith
    have k3 : triple a b (cross (α • a + β • b) a) = -(β * triple a b (cross a b)) := by cr
    rw [hd, k3]
    have := mul_pos (neg_pos.2 (lt_of_le_of_ne hβ hβ0)) iab
    linarith
  · rcases eq_or_lt_of_le h.sbce with e0 | pos
    swap
    · exact Or.inl pos
    refine Or.inr ⟨e0.symm, ?_⟩
    obtain ⟨α, β, he⟩ := span_of_triple ibc e0.symm
    have k1 : triple (α • b + β • c) a c = -(α * triple a b c) := by cr
    have hs := h.seac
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
  · rcases eq_or_lt_of_le h.sdeb with e0 | pos
    swap
    · exact Or.inl pos
    refine Or.inr ⟨e0.symm, ?_⟩
    obtain ⟨α, β, hb⟩ := span_of_triple ide e0.symm
    rcases eq_or_lt_of_le h.te with e1 | te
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
      have hs := h.sabd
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

end

end Kepler.Sample
