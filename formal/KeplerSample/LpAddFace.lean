/-
Sample port, stage 15 of `linear_programming_results`: the face map of a fan with one more
edge, a diagonal of a face (`formal_lp/hypermap/ssreflect/add_triangle.vhl`,
`f_split_fan_face`).

Flyspeck gets the face map from the node map (`n_split_fan_face`, `inv_n_split_fan_face`).
Here the face map of a fully surrounded fan is characterised by the empty wedge at the node
(`ff_unique`), and the wedges of the new fan are compared with the old ones by the Plücker
relation for triple products.

* `pl_pos`, `wedge_excl`: the Plücker relation, and two empty wedges at a node that share a
  point;
* `ff_unique`: the face map at a dart `(a, b)` is `(b, c)` when `c` is a neighbour of `b` on
  the positive side with no neighbour of `b` between `c` and `a`;
* `add_diag_data`: the darts `(t, u)`, `(u, v)`, `(v, w)`, `(w, c)` of the face at a dart
  `(v, w)`, with their triple products and wedges;
* `ff_add_diag`: the face map of the fan with the diagonal `{w, u}`.
-/
import KeplerSample.LpAddDiag

namespace Kepler.Sample
open Set Function Real

variable {V : Set Space} {E : Set (Set Space)}

local macro "tr" : tactic =>
  `(tactic| (simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, PiLp.neg_apply, smul_eq_mul]; ring))

/-- The Plücker relation, with signs. -/
theorem pl_pos {z a b c d : Space} (h1 : 0 < triple z a b) (h2 : 0 < triple z c d)
    (h3 : 0 < triple z a d) (h4 : 0 < triple z b c) : 0 < triple z a c * triple z b d := by
  rw [plucker]
  exact add_pos (mul_pos h1 h2) (mul_pos h3 h4)

/-- Two empty wedges at a node `z`, from `c` to `v` and from `c2` to `a`, that share a point `m`
start at the same neighbour. -/
theorem wedge_excl (hfan : FAN 0 V E) {z c m v c2 a : Space} (hc : {z, c} ∈ E)
    (hc2 : {z, c2} ∈ E) (A1 : 0 < triple z c m) (A2 : 0 < triple z m v)
    (A3 : 0 < triple z c v) (B1 : 0 < triple z c2 m) (B2 : 0 < triple z m a)
    (B3 : 0 < triple z c2 a) (N1 : ¬(0 < triple z c c2 ∧ 0 < triple z c2 v))
    (N3 : ¬(0 < triple z c2 c ∧ 0 < triple z c a)) : c = c2 := by
  rcases lt_trichotomy (triple z c c2) 0 with hs | hs | hs
  · have hs' : 0 < triple z c2 c := by
      rw [show triple z c2 c = -triple z c c2 by tr]
      linarith
    exact absurd ⟨hs', (pos_iff_pos_of_mul_pos (pl_pos hs' B2 B3 A1)).1 B1⟩ N3
  · have hx := tri_expand' (a := z) (b := c) (c := m) A1.ne' c2
    rw [hs, zero_div, zero_smul, add_zero] at hx
    exact nbr_same_ray hfan hc hc2 (div_pos (by
      rw [show triple m z c2 = triple z c2 m by tr]
      exact B1) A1) hx
  · exact absurd ⟨hs, (pos_iff_pos_of_mul_pos (pl_pos hs A2 A3 B1)).1 A1⟩ N1

/-- The face map at a dart `(a, b)` of a fully surrounded fan is `(b, c)` when `c` is a
neighbour of `b` on the positive side with no neighbour of `b` between `c` and `a`. -/
theorem ff_unique (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {a b c : Space}
    (hd : (a, b) ∈ dartsOfHyp E V) (hc : c ∈ EE b E) (hT : 0 < triple b c a)
    (hW : ∀ r ∈ EE b E, ¬(0 < triple b c r ∧ 0 < triple b r a)) :
    ffOfHyp 0 V E (a, b) = (b, c) := by
  obtain ⟨c0, hF, hd0, hT0, hW0⟩ := face_step hfan hfs hd
  have hc0 : c0 ∈ EE b E := (dart_edge hfan hfs hd0).1
  rw [hF]
  rcases lt_trichotomy (triple b c c0) 0 with hs | hs | hs
  · exact absurd ⟨by
      rw [show triple b c0 c = -triple b c c0 by tr]
      linarith, hT⟩ (hW0 c hc)
  · have hx := tri_expand' (a := b) (b := c) (c := a) hT.ne' c0
    rw [hs, zero_div, zero_smul, add_zero] at hx
    have hβ : 0 < triple a b c0 / triple b c a := div_pos (by
      rw [show triple a b c0 = triple b c0 a by tr]
      exact hT0) hT
    rw [nbr_same_ray hfan hc hc0 hβ hx]
  · exact absurd ⟨hs, hT0⟩ (hW c0 hc0)

/-- The darts `(t, u)`, `(u, v)`, `(v, w)`, `(w, c)` of the face at a dart `(v, w)` of a face
with more than three darts, with their triple products and their wedges. -/
theorem add_diag_data (h : lpFan V E) {v w : Space} (hd : (v, w) ∈ dartsOfHyp E V)
    (hk : 3 < ((hypermapOfFan V E).face (v, w)).ncard) :
    ∃ t u c : Space, addDiag V E (v, w) = insert {w, u} E ∧ {u, w} ∉ E ∧
      (t, u) ∈ dartsOfHyp E V ∧ (u, v) ∈ dartsOfHyp E V ∧ (w, c) ∈ dartsOfHyp E V ∧
      ffOfHyp 0 V E (t, u) = (u, v) ∧ ffOfHyp 0 V E (u, v) = (v, w) ∧
      ffOfHyp 0 V E (v, w) = (w, c) ∧
      0 < triple u v t ∧ 0 < triple u v w ∧ 0 < triple w c v ∧ 0 < triple t u w ∧
      0 < triple w c u ∧
      (∀ r ∈ EE u E, ¬(0 < triple u v r ∧ 0 < triple u r t)) ∧
      ∀ r ∈ EE w E, ¬(0 < triple w c r ∧ 0 < triple w r v) := by
  obtain ⟨u, e, hm, -, -, hnE, -, hT, hadd⟩ := add_diag_facts h hd hk
  have hF : fFan V E = ffOfHyp 0 V E := (fan_elms h.1).2.2.2
  obtain ⟨et, hmt, -⟩ := fInvFan_eq h.1 h.2.1 hm
  obtain ⟨t, ht⟩ : ∃ t, t = azimCycle (EE u E) 0 u v := ⟨_, rfl⟩
  rw [← ht] at et hmt
  have f1 : ffOfHyp 0 V E (t, u) = (u, v) := by
    rw [← hF, ← et]
    exact fFan_fInv _
  have f2 : ffOfHyp 0 V E (u, v) = (v, w) := by
    rw [← hF, ← e]
    exact fFan_fInv _
  obtain ⟨c, f3, hdc, hTc, hWc⟩ := face_step h.1 h.2.1 hd
  obtain ⟨c', f1', -, hTu, hWu⟩ := face_step h.1 h.2.1 hmt
  have hc' : c' = v := by
    rw [f1] at f1'
    exact (Prod.mk.inj f1').2.symm
  rw [hc'] at hTu hWu
  have huw : u ≠ w := by
    intro huw
    rw [huw, show triple w v w = 0 by tr] at hT
    exact lt_irrefl _ hT
  have hut : ({u, t} : Set Space) ∈ E := by
    have hE := (dart_edge h.1 h.2.1 hmt).1
    rwa [pair_comm] at hE
  have htw : t ≠ w := by
    intro htw
    rw [htw] at hut
    exact hnE hut
  have o3 : (w, c) ∈ orbitMap (ffOfHyp 0 V E) (t, u) := ⟨3, Nat.zero_le _, by
    show (w, c) = ffOfHyp 0 V E (ffOfHyp 0 V E (ffOfHyp 0 V E (t, u)))
    rw [f1, f2, f3]⟩
  have o1 : (u, v) ∈ orbitMap (ffOfHyp 0 V E) (t, u) := ⟨1, Nat.zero_le _, f1.symm⟩
  have hconv : 0 < triple t u w :=
    face_convex h.1 h.2.1 (p := (t, u)) (q := (w, c)) hmt o3
      (fun hq => htw (Prod.mk.inj hq).1.symm) (fun hq => by
        rw [f1] at hq
        exact huw (Prod.mk.inj hq).1.symm)
  have hcu : 0 < triple w c u :=
    face_convex h.1 h.2.1 (p := (w, c)) (q := (u, v)) hdc (orbit_mem_symm h.1 hmt o3 o1)
      (fun hq => huw (Prod.mk.inj hq).1) (fun hq => by
        have h1 := ff_fst (V := V) (E := E) hdc
        rw [← hq] at h1
        have h1' : u = c := h1
        have hE := (dart_edge h.1 h.2.1 hdc).1
        rw [← h1', pair_comm] at hE
        exact hnE hE)
  exact ⟨t, u, c, hadd, hnE, hmt, hm, hdc, f1, f2, f3, hTu, hT, hTc, hconv, hcu, hWu, hWc⟩

/-- `f_split_fan_face`: the face map of the fan with the diagonal `{w, u}`, where `(t, u)`,
`(u, v)`, `(v, w)`, `(w, c)` are darts of the face in order. -/
theorem ff_add_diag (h : lpFan V E) {v w : Space} (hd : (v, w) ∈ dartsOfHyp E V)
    (hk : 3 < ((hypermapOfFan V E).face (v, w)).ncard) :
    ∃ t u c : Space, addDiag V E (v, w) = insert {w, u} E ∧ {u, w} ∉ E ∧
      (t, u) ∈ dartsOfHyp E V ∧ (u, v) ∈ dartsOfHyp E V ∧ (w, c) ∈ dartsOfHyp E V ∧
      ffOfHyp 0 V E (t, u) = (u, v) ∧ ffOfHyp 0 V E (u, v) = (v, w) ∧
      ffOfHyp 0 V E (v, w) = (w, c) ∧
      ffOfHyp 0 V (addDiag V E (v, w)) (v, w) = (w, u) ∧
      ffOfHyp 0 V (addDiag V E (v, w)) (w, u) = (u, v) ∧
      ffOfHyp 0 V (addDiag V E (v, w)) (u, w) = (w, c) ∧
      ffOfHyp 0 V (addDiag V E (v, w)) (t, u) = (u, w) ∧
      ∀ d ∈ dartsOfHyp E V, d ≠ (v, w) → d ≠ (t, u) →
        ffOfHyp 0 V (addDiag V E (v, w)) d = ffOfHyp 0 V E d := by
  obtain ⟨t, u, c, hadd, hnE, hmt, hm, hdc, f1, f2, f3, hTu, hT, hTc, hconv, hcu, hWu, hWw⟩ :=
    add_diag_data h hd hk
  have hl' := lpFan_add_diag h hd hk
  refine ⟨t, u, c, hadd, hnE, hmt, hm, hdc, f1, f2, f3, ?_⟩
  rw [hadd] at hl' ⊢
  have hfan' := hl'.1
  have hfs' := hl'.2.1
  have hsub : ∀ a, EE a E ⊆ EE a (insert {w, u} E) := fun a y hy => Or.inr hy
  have hEE : ∀ b r, r ∈ EE b (insert {w, u} E) →
      r ∈ EE b E ∨ (b = w ∧ r = u) ∨ (b = u ∧ r = w) := by
    intro b r hr
    rcases hr with hr | hr
    · exact Or.inr (pair_eq_pair_iff.1 hr)
    · exact Or.inl hr
  have hdarts : ∀ d ∈ dartsOfHyp E V, d ∈ dartsOfHyp (insert {w, u} E) V := by
    intro d hdd
    rw [darts_insert h.1 h.2.1]
    exact Or.inl hdd
  have hd_wu : (w, u) ∈ dartsOfHyp (insert {w, u} E) V := by
    rw [darts_insert h.1 h.2.1]
    exact Or.inr (Or.inl rfl)
  have hd_uw : (u, w) ∈ dartsOfHyp (insert {w, u} E) V := by
    rw [darts_insert h.1 h.2.1]
    exact Or.inr (Or.inr rfl)
  have hwu' : u ∈ EE w (insert {w, u} E) := Or.inl rfl
  have huw' : w ∈ EE u (insert {w, u} E) := Or.inl (pair_comm u w)
  have hvE : ({u, v} : Set Space) ∈ E := (dart_edge h.1 h.2.1 hm).1
  have hcE : ({w, c} : Set Space) ∈ E := (dart_edge h.1 h.2.1 hdc).1
  have huw : u ≠ w := by
    intro huw
    rw [huw, show triple w v w = 0 by tr] at hT
    exact lt_irrefl _ hT
  have hTwuv : 0 < triple w u v := by
    rw [show triple w u v = triple u v w by tr]
    exact hT
  have hTuwt : 0 < triple u w t := by
    rw [show triple u w t = triple t u w by tr]
    exact hconv
  obtain ⟨-, -, -, hperm, -⟩ := HYP_is_hypermap (x := 0) h.1
  have hinj := hperm.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ff_unique hfan' hfs' (hdarts _ hd) hwu' hTwuv ?_
    intro r hr hc
    rcases hEE w r hr with hr | ⟨-, hr⟩ | ⟨hb, -⟩
    · exact hWw r hr ⟨(pos_iff_pos_of_mul_pos (pl_pos hcu hc.2 hTc hc.1)).2 hTwuv, hc.2⟩
    · rw [hr, show triple w u u = 0 by tr] at hc
      exact lt_irrefl _ hc.1
    · exact huw hb.symm
  · refine ff_unique hfan' hfs' hd_wu (hsub u hvE) hT ?_
    intro r hr hc
    rcases hEE u r hr with hr | ⟨hb, -⟩ | ⟨-, hr⟩
    · exact hWu r hr ⟨hc.1, (pos_iff_pos_of_mul_pos (pl_pos hc.1 hTuwt hTu hc.2)).1 hT⟩
    · exact huw hb
    · rw [hr, show triple u w w = 0 by tr] at hc
      exact lt_irrefl _ hc.2
  · refine ff_unique hfan' hfs' hd_uw (hsub w hcE) hcu ?_
    intro r hr hc
    rcases hEE w r hr with hr | ⟨-, hr⟩ | ⟨hb, -⟩
    · exact hWw r hr ⟨hc.1, (pos_iff_pos_of_mul_pos (pl_pos hc.1 hTwuv hTc hc.2)).1 hcu⟩
    · rw [hr, show triple w u u = 0 by tr] at hc
      exact lt_irrefl _ hc.2
    · exact huw hb.symm
  · refine ff_unique hfan' hfs' (hdarts _ hmt) huw' hTuwt ?_
    intro r hr hc
    rcases hEE u r hr with hr | ⟨hb, -⟩ | ⟨-, hr⟩
    · exact hWu r hr ⟨(pos_iff_pos_of_mul_pos (pl_pos hT hc.2 hTu hc.1)).2 hTuwt, hc.2⟩
    · exact huw hb
    · rw [hr, show triple u w w = 0 by tr] at hc
      exact lt_irrefl _ hc.1
  · rintro ⟨a, b⟩ hdd h1 h2
    obtain ⟨c2, hF2, hd2, hT2, hW2⟩ := face_step h.1 h.2.1 hdd
    have hc2E : ({b, c2} : Set Space) ∈ E := (dart_edge h.1 h.2.1 hd2).1
    rw [hF2]
    refine ff_unique hfan' hfs' (hdarts _ hdd) (hsub b hc2E) hT2 ?_
    intro r hr hc
    rcases hEE b r hr with hr | ⟨hb, hr⟩ | ⟨hb, hr⟩
    · exact hW2 r hr hc
    · rw [hb, hr] at hc
      rw [hb] at hF2 hT2 hW2 h1 hc2E
      have hcc : c = c2 := wedge_excl h.1 hcE hc2E hcu hTwuv hTc hc.1 hc.2 hT2
        (hWw c2 hc2E) (hW2 c hcE)
      exact h1 (hinj (by rw [hF2, f3, hcc]))
    · rw [hb, hr] at hc
      rw [hb] at hF2 hT2 hW2 h2 hc2E
      have hcc : v = c2 := wedge_excl h.1 hvE hc2E hT hTuwt hTu hc.1 hc.2 hT2
        (hWu c2 hc2E) (hW2 v hvE)
      exact h2 (hinj (by rw [hF2, f1, hcc]))

end Kepler.Sample
