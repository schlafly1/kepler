/-
Sample port, stage 14 of `linear_programming_results`: a fan with one more edge, a diagonal of
a face (`formal_lp/hypermap/ssreflect/add_triangle.vhl`, the first two parts of
`fan_split_fan_face`).

Flyspeck gets these from `STEP3_REDUCE_FAN` and `DART_FANADD_EQ_DART_FAN_ADD_2DART`.  Here they
come from the triangulation of a face, `chain_tri`: the diagonal from the node before a dart to
the node after it is a side of the fan (`Side`) that no edge meets (`diag_free`).

* `fan_insert_side`: a fan with one more edge along a side is a fan;
* `darts_insert`: its darts;
* `chain_card`: the chain of the nodes of a face, with the number of darts of the face;
* `add_diag_facts`: at a dart `(v, w)` of a face with more than three darts, with the dart
  `(u, v)` before it: `{u, w}` is not an edge, it is a side, and `add_diag` adds it;
* `fan_add_diag`, `darts_add_diag`;
* `fs_of_witness`: a fan is fully surrounded when every dart has an edge on its positive side;
* `fs_add_diag`, `lpFan_add_diag`: the fan with the diagonal is fully surrounded, and satisfies
  `lp_fan` (the third part of `fan_split_fan_face`, stage 15).
-/
import KeplerSample.LpMain4

namespace Kepler.Sample
open Set Function Real

variable {V : Set Space} {E : Set (Set Space)}

local macro "tr" : tactic =>
  `(tactic| (simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, PiLp.neg_apply, smul_eq_mul]; ring))

/-- A fan with one more edge, along a side of the fan that is not an edge, is a fan. -/
theorem fan_insert_side (hfan : FAN 0 V E) {a p b : Space} (haV : a ∈ V) (hbV : b ∈ V)
    (hD : 0 < triple a p b) (hside : Side V E a b) (hnE : {a, b} ∉ E) :
    FAN 0 V (insert {a, b} E) := by
  obtain ⟨hU, hg, h1, h2, h6, h7⟩ := id hfan
  have h0 : (0 : Space) ∉ V := h2
  have h0a : (0 : Space) ≠ a := fun h => h0 (h ▸ haV)
  have h0b : (0 : Space) ≠ b := fun h => h0 (h ▸ hbV)
  have hnc : ¬ Collinear ℝ ({0, a, b} : Set Space) :=
    not_collinear_of_triple (c := p) (by
      rw [show triple a b p = -triple a p b by tr]
      exact neg_ne_zero.2 hD.ne')
  have hab : a ≠ b := by
    intro hab
    rw [← hab, show triple a p a = 0 by tr] at hD
    exact lt_irrefl _ hD
  have h0ab : (0 : Space) ∉ ({a, b} : Set Space) := by
    rintro (h | h)
    · exact h0a h
    · exact h0b h
  have hold : ∀ e, e ∈ E ∪ {s | ∃ v ∈ V, s = {v}} → (0 : Space) ∉ e := by
    rintro e (he | ⟨n, hn, rfl⟩) hx
    · exact h0 (hU ⟨e, he, hx⟩)
    · exact h0 (mem_singleton_iff.1 hx ▸ hn)
  have key : ∀ e2, e2 ∈ E ∪ {s | ∃ v ∈ V, s = {v}} →
      affGe {0} {a, b} ∩ affGe {0} e2 ⊆ affGe {0} ({a, b} ∩ e2) := by
    rintro e2 he2 y ⟨hy1, hy2⟩
    obtain ⟨s, t, hs, ht, rfl⟩ := (cone_pair_iff h0a h0b).1 hy1
    have hnz : (0 : Space) ∉ ({a, b} : Set Space) ∩ e2 := fun h => h0ab h.1
    rcases hs.eq_or_lt with rfl | hs'
    · rw [zero_smul, zero_add] at hy2 ⊢
      have hb1 : t • b ∈ affGe {0} {b} := mem_affGe_single h0b ht
      have h7' := h7 {b} e2 (Or.inr ⟨b, hbV, rfl⟩) he2
      have hy : t • b ∈ affGe {0} (({b} : Set Space) ∩ e2) := by
        rw [← h7']
        exact ⟨hb1, hy2⟩
      exact affGe_mono hnz (inter_subset_inter_left _ (singleton_subset_iff.2 (Or.inr rfl))) hy
    rcases ht.eq_or_lt with rfl | ht'
    · rw [zero_smul, add_zero] at hy2 ⊢
      have ha1 : s • a ∈ affGe {0} {a} := mem_affGe_single h0a hs
      have h7' := h7 {a} e2 (Or.inr ⟨a, haV, rfl⟩) he2
      have hy : s • a ∈ affGe {0} (({a} : Set Space) ∩ e2) := by
        rw [← h7']
        exact ⟨ha1, hy2⟩
      exact affGe_mono hnz (inter_subset_inter_left _ (singleton_subset_iff.2 (Or.inl rfl))) hy
    exfalso
    rcases he2 with he2 | ⟨n, hn, rfl⟩
    · exact diag_free hfan hD haV hbV hside hnE e2 he2 _ hy2 s t hs' ht' rfl
    · have h0n : (0 : Space) ≠ n := fun h => h0 (h ▸ hn)
      obtain ⟨r, hr, hy⟩ := (cone_single_iff h0n).1 hy2
      rcases hr.eq_or_lt with rfl | hr'
      · rw [zero_smul] at hy
        have e : triple a p (s • a + t • b) = t * triple a p b := by tr
        rw [hy, show triple a p (0 : Space) = 0 by tr] at e
        exact (mul_pos ht' hD).ne' e.symm
      · have hn' : n = (r⁻¹ * s) • a + (r⁻¹ * t) • b := by
          rw [← smul_smul, ← smul_smul, ← smul_add, hy, smul_smul, inv_mul_cancel₀ hr'.ne',
            one_smul]
        exact hside.1 n hn _ _ (mul_pos (inv_pos.2 hr') hs') (mul_pos (inv_pos.2 hr') ht') hn'
  have eqn : ∀ e2, e2 ∈ E ∪ {s | ∃ v ∈ V, s = {v}} →
      affGe {0} {a, b} ∩ affGe {0} e2 = affGe {0} ({a, b} ∩ e2) := fun e2 he2 =>
    Subset.antisymm (key e2 he2) fun y hy =>
      ⟨affGe_mono h0ab inter_subset_left hy, affGe_mono (hold e2 he2) inter_subset_right hy⟩
  have split : ∀ e, e ∈ insert {a, b} E ∪ {s | ∃ v ∈ V, s = {v}} →
      e = {a, b} ∨ e ∈ E ∪ {s | ∃ v ∈ V, s = {v}} := by
    rintro e ((rfl | he) | he)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr he)
  refine ⟨?_, ?_, h1, h2, ?_, ?_⟩
  · rintro x ⟨e, he, hx⟩
    rcases he with rfl | he
    · rcases hx with rfl | rfl
      · exact haV
      · exact hbV
    · exact hU ⟨e, he, hx⟩
  · rintro e (rfl | he)
    · exact ⟨toFinite _, ncard_pair hab⟩
    · exact hg e he
  · rintro e (rfl | he)
    · rw [singleton_union]
      exact hnc
    · exact h6 e he
  · intro e1 e2 he1 he2
    rcases split e1 he1 with rfl | o1 <;> rcases split e2 he2 with rfl | o2
    · rw [inter_self, inter_self]
    · exact eqn e2 o2
    · rw [inter_comm, inter_comm e1]
      exact eqn e1 o1
    · exact h7 e1 e2 o1 o2

/-- The darts of a fully surrounded fan with one more edge. -/
theorem darts_insert (hfan : FAN 0 V E) (hfs : fullySurrounded V E) (a b : Space) :
    dartsOfHyp (insert {a, b} E) V = dartsOfHyp E V ∪ {(a, b), (b, a)} := by
  ext p
  constructor
  · rintro (hp | hp)
    · rcases hp with hp | hp
      · right
        rcases pair_eq_pair_iff.1 hp with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact Or.inl (Prod.ext e1 e2)
        · exact Or.inr (Prod.ext e1 e2)
      · exact Or.inl (Or.inl hp)
    · exfalso
      obtain ⟨h1, h2, h3⟩ := hp
      have hp' : p ∈ dartsOfHyp E V := Or.inr ⟨h1, h2, by
        apply eq_empty_of_subset_empty
        rw [← h3]
        intro x hx
        exact Or.inr hx⟩
      obtain ⟨pv, pu⟩ := p
      exact (dart_edge hfan hfs hp').2.2.2.2.2 h1
  · rintro (hp | hp)
    · rcases hp with hp | hp
      · exact Or.inl (Or.inr hp)
      · obtain ⟨pv, pu⟩ := p
        exact absurd hp.1 (dart_edge hfan hfs (Or.inr hp)).2.2.2.2.2
    · rcases hp with rfl | rfl
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inl (pair_comm b a))

/-- The chain of the nodes of a face, with the number of darts of the face. -/
theorem chain_card (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {d0 : Space × Space}
    (hd0 : d0 ∈ dartsOfHyp E V) :
    ∃ (n : ℕ → Space) (K : ℕ), FaceChain V E n K ∧
      (∀ j, (ffOfHyp 0 V E)^[j] d0 = (n j, n (j + 1))) ∧
      (orbitMap (ffOfHyp 0 V E) d0).ncard = K + 1 := by
  obtain ⟨n, K, hC, hpair, hper, hinj⟩ := exists_chain hfan hfs hd0
  have hD : FaceData V E d0 (orbitMap (ffOfHyp 0 V E) d0) (nodesOf (orbitMap (ffOfHyp 0 V E) d0))
      (edgesOf (orbitMap (ffOfHyp 0 V E) d0)) := ⟨hfan, hfs, hd0, rfl, rfl, rfl⟩
  obtain ⟨K', hcard, -, hper', hmin⟩ := hD.period
  refine ⟨n, K, hC, hpair, ?_⟩
  rw [hcard]
  rcases lt_trichotomy K' K with hlt | rfl | hlt
  · have := hinj 0 (K' + 1) (by omega) (by omega) (hper' d0 hD.mem0).symm
    omega
  · rfl
  · exact absurd hper (hmin (K + 1) (by omega) (by omega))

/-- The diagonal that `add_diag` adds at a dart `(v, w)` of a face with more than three darts:
with the dart `(u, v)` before it, `{u, w}` is not an edge, it is a side of the fan, the
triangle `u, v, w` is positive, and `add_diag` adds `{w, u}`. -/
theorem add_diag_facts (h : lpFan V E) {v w : Space} (hd : (v, w) ∈ dartsOfHyp E V)
    (hk : 3 < ((hypermapOfFan V E).face (v, w)).ncard) :
    ∃ u, fInvFan V E (v, w) = (u, v) ∧ (u, v) ∈ dartsOfHyp E V ∧ u ∈ V ∧ w ∈ V ∧
      {u, w} ∉ E ∧ Side V E u w ∧ 0 < triple u v w ∧
      addDiag V E (v, w) = insert {w, u} E := by
  have hF : fFan V E = ffOfHyp 0 V E := (fan_elms h.1).2.2.2
  obtain ⟨e, hm, -⟩ := fInvFan_eq h.1 h.2.1 hd
  have hin : ((v, w) : Space × Space) ∈ dart1OfFan E := (dart_edge h.1 h.2.1 hd).1
  have hsig : sigmaFan 0 V E v w = azimCycle (EE v E) 0 v w :=
    sigmaFan_eq h.1 (show w ∈ EE v E from hin)
  obtain ⟨u, hu⟩ : ∃ u, u = azimCycle (EE v E) 0 v w := ⟨_, rfl⟩
  rw [← hu] at e hm hsig
  have hadd : addDiag V E (v, w) = insert {w, u} E := by
    simp only [addDiag, hin, ↓reduceIte, hsig]
  obtain ⟨n, K, hC, hpair, hcard⟩ := chain_card h.1 h.2.1 hm
  have e1 : ffOfHyp 0 V E (u, v) = (v, w) := by
    rw [← hF, ← e]
    exact fFan_fInv _
  have hK : 3 < K + 1 := by
    rw [← hcard, ← hF]
    have hface := face_fFan h (u, v)
    rw [hF, e1] at hface
    rw [hface] at hk
    exact hk
  have h0 : (u, v) = (n 0, n 1) := hpair 0
  have h1 : (v, w) = (n 1, n 2) := by
    rw [← e1]
    exact hpair 1
  obtain ⟨Q1, -, Q3⟩ := chain_tri h.1 h.2.1 hC
  obtain ⟨hT, -⟩ := Q1 1 le_rfl (by omega)
  obtain ⟨hnE, -, hside⟩ := Q3 2 le_rfl (by omega)
  obtain ⟨e0u, e0v⟩ := Prod.mk.inj h0
  obtain ⟨-, e1w⟩ := Prod.mk.inj h1
  have hT' : 0 < triple (n 0) (n 1) (n 2) := hT
  rw [← e0u, ← e0v, ← e1w] at hT'
  rw [← e0u, ← e1w] at hnE hside
  exact ⟨u, e, hm, (dart_V h hm).1, (dart_V h hd).2, hnE, hside, hT', hadd⟩

/-- `fan_split_fan_face`, first part: the fan with the diagonal is a fan. -/
theorem fan_add_diag (h : lpFan V E) {v w : Space} (hd : (v, w) ∈ dartsOfHyp E V)
    (hk : 3 < ((hypermapOfFan V E).face (v, w)).ncard) : FAN 0 V (addDiag V E (v, w)) := by
  obtain ⟨u, -, -, huV, hwV, hnE, hside, hT, hadd⟩ := add_diag_facts h hd hk
  rw [hadd, pair_comm w u]
  exact fan_insert_side h.1 huV hwV hT hside hnE

/-- `fan_split_fan_face`, second part: the darts of the fan with the diagonal. -/
theorem darts_add_diag (h : lpFan V E) {v w : Space} (hd : (v, w) ∈ dartsOfHyp E V)
    (hk : 3 < ((hypermapOfFan V E).face (v, w)).ncard) :
    ∃ u, fInvFan V E (v, w) = (u, v) ∧
      dartsOfHyp (addDiag V E (v, w)) V = dartsOfHyp E V ∪ {(w, u), (u, w)} := by
  obtain ⟨u, e, -, -, -, -, -, -, hadd⟩ := add_diag_facts h hd hk
  exact ⟨u, e, by rw [hadd]; exact darts_insert h.1 h.2.1 w u⟩

/-- A fan is fully surrounded when every dart has an edge at its node on its positive side. -/
theorem fs_of_witness {E' : Set (Set Space)} (hfan : FAN 0 V E')
    (hw : ∀ a x, {a, x} ∈ E' → ∃ y ∈ EE a E', 0 < triple a x y)
    (hne : ∀ a ∈ V, EE a E' ≠ ∅) : fullySurrounded V E' := by
  intro p hp
  rw [dartOfFan_eq hfan] at hp
  obtain ⟨a, x⟩ := p
  rcases hp with hp | hp
  · have hax : a ≠ x := graph_pair_ne hfan.2.1 hp
    obtain ⟨y, hy, hT⟩ := hw a x hp
    have hyx : y ≠ x := by
      intro hyx
      rw [hyx, show triple a x x = 0 by tr] at hT
      exact lt_irrefl _ hT
    have hW := fan_cyclicAt hfan a
    have hx : x ∈ EE a E' := hp
    have hns : ¬ EE a E' ⊆ {x} := fun hs => hyx (hs hy)
    obtain ⟨-, -, hmin⟩ := azimCycle_spec hW hx hns
    have hcard : 1 < (setOfEdge a V E').ncard := by
      rw [setOfEdge_eq hfan]
      exact (one_lt_ncard_iff hW.1).2 ⟨x, y, hx, hy, hyx.symm⟩
    have hval : azimDart V E' (a, x) = azim 0 a x (azimCycle (EE a E') 0 a x) := by
      simp only [azimDart, azimFan, hax, hcard, ↓reduceIte, sigmaFan_eq hfan hx]
    rw [hval]
    exact lt_of_le_of_lt (hmin y hy hyx) (mu_wedge hT).2.2
  · exact absurd hp.2.2 (hne a hp.2.1)

/-- `fan_split_fan_face`, third part: the fan with the diagonal is fully surrounded. -/
theorem fs_add_diag (h : lpFan V E) {v w : Space} (hd : (v, w) ∈ dartsOfHyp E V)
    (hk : 3 < ((hypermapOfFan V E).face (v, w)).ncard) :
    fullySurrounded V (addDiag V E (v, w)) := by
  have hfan' := fan_add_diag h hd hk
  obtain ⟨u, e, hm, huV, hwV, hnE, hside, hT, hadd⟩ := add_diag_facts h hd hk
  rw [hadd] at hfan' ⊢
  have hF : fFan V E = ffOfHyp 0 V E := (fan_elms h.1).2.2.2
  have hsub : ∀ a, EE a E ⊆ EE a (insert {w, u} E) := fun a y hy => Or.inr hy
  have hold : ∀ a x, (a, x) ∈ dartsOfHyp E V → ∃ y ∈ EE a E, 0 < triple a x y := by
    intro a x hax
    obtain ⟨y, hy, -, hTy, -⟩ := dart_geom h.1 h.2.1 hax
    obtain ⟨-, hm', -⟩ := fInvFan_eq h.1 h.2.1 hax
    rw [hy] at hm'
    have hE := (dart_edge h.1 h.2.1 hm').1
    rw [pair_comm] at hE
    exact ⟨y, hE, hTy⟩
  obtain ⟨et, hmt, -⟩ := fInvFan_eq h.1 h.2.1 hm
  obtain ⟨t, ht⟩ : ∃ t, t = azimCycle (EE u E) 0 u v := ⟨_, rfl⟩
  rw [← ht] at et hmt
  have f1 : ffOfHyp 0 V E (t, u) = (u, v) := by
    rw [← hF, ← et]
    exact fFan_fInv _
  have f2 : ffOfHyp 0 V E (u, v) = (v, w) := by
    rw [← hF, ← e]
    exact fFan_fInv _
  obtain ⟨c, f3, -, -, -⟩ := face_step h.1 h.2.1 hd
  have huw : u ≠ w := by
    intro huw
    rw [huw, show triple w v w = 0 by tr] at hT
    exact lt_irrefl _ hT
  have hut : ({u, t} : Set Space) ∈ E := by
    have hE := (dart_edge h.1 h.2.1 hmt).1
    rwa [pair_comm] at hE
  have hwv : ({w, v} : Set Space) ∈ E := by
    have hE := (dart_edge h.1 h.2.1 hd).1
    rwa [pair_comm] at hE
  have htw : t ≠ w := by
    intro htw
    rw [htw] at hut
    exact hnE hut
  have hconv : 0 < triple t u w :=
    face_convex h.1 h.2.1 (p := (t, u)) (q := (w, c)) hmt ⟨3, Nat.zero_le _, by
      show (w, c) = ffOfHyp 0 V E (ffOfHyp 0 V E (ffOfHyp 0 V E (t, u)))
      rw [f1, f2, f3]⟩ (fun hq => htw (Prod.mk.inj hq).1.symm) (fun hq => by
      rw [f1] at hq
      exact huw (Prod.mk.inj hq).1.symm)
  apply fs_of_witness hfan'
  · intro a x hax
    rcases hax with hax | hax
    · rcases pair_eq_pair_iff.1 hax with ⟨ea, ex⟩ | ⟨ea, ex⟩
      · rw [ea, ex]
        exact ⟨v, Or.inr hwv, by
          rw [show triple w u v = triple u v w by tr]
          exact hT⟩
      · rw [ea, ex]
        exact ⟨t, Or.inr hut, by
          rw [show triple u w t = triple t u w by tr]
          exact hconv⟩
    · obtain ⟨y, hy, hTy⟩ := hold a x (Or.inl hax)
      exact ⟨y, hsub a hy, hTy⟩
  · intro a ha hempty
    have hd' : (a, a) ∈ dartsOfHyp E V := Or.inr ⟨rfl, ha, eq_empty_of_subset_empty (by
      rw [← hempty]
      exact hsub a)⟩
    exact (dart_edge h.1 h.2.1 hd').2.2.2.2.2 rfl

/-- The fan with the diagonal satisfies `lp_fan`. -/
theorem lpFan_add_diag (h : lpFan V E) {v w : Space} (hd : (v, w) ∈ dartsOfHyp E V)
    (hk : 3 < ((hypermapOfFan V E).face (v, w)).ncard) : lpFan V (addDiag V E (v, w)) := by
  obtain ⟨u, -, -, -, -, -, -, -, hadd⟩ := add_diag_facts h hd hk
  refine ⟨fan_add_diag h hd hk, fs_add_diag h hd hk, ?_, h.2.2.2.1, h.2.2.2.2⟩
  intro a b ha hb hab hn
  exact h.2.2.1 a b ha hb hab fun hE => hn (by
    rw [hadd]
    exact Or.inr hE)

end Kepler.Sample
