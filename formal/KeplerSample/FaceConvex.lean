/-
Sample port, towards Flyspeck's `PIIJBJK`.  Third part: the component at a face is a convex
cone.

For a fully surrounded fan:

* `face_convex`: a node of a face is on the inner side of every edge of the face that it is
  not on;
* `face_region`: the component that a dart leads into is the intersection `faceCone` of the
  open half spaces at the darts of its face;
* `comp_of_dart`, `face_unique`: every component is led into by a dart, and darts that lead
  into the same component are in the same face;
* `conformingBijection_of`, `conformingHalfSpace_of`, `conformingDiagonal_of`: three of the
  conditions of `conforming`.
-/
import KeplerSample.FaceTri

namespace Kepler.Sample
open Set Function Real

variable {V : Set Space} {E : Set (Set Space)}

local macro "tr" : tactic =>
  `(tactic| (simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]; ring))

/-! ### Small facts -/

theorem continuous_triple (a b : Space) : Continuous fun y => triple a b y := by
  have : (fun y => triple a b y) = fun y => inner ℝ (cross a b) y := by funext y; tr
  rw [this]; fun_prop

theorem convex_tri (a b c : Space) : Convex ℝ (tri a b c) := by
  have : tri a b c = {y | 0 < triple b c y} ∩ ({y | 0 < triple c a y} ∩ {y | 0 < triple a b y}) :=
    rfl
  rw [this]
  exact (convex_triple_right b c).inter ((convex_triple_right c a).inter (convex_triple_right a b))

theorem chain_K (hfan : FAN 0 V E) {v : ℕ → Space} {K : ℕ} (hC : FaceChain V E v K) : 2 ≤ K := by
  by_contra h
  push Not at h
  have h0 := hC.per 0
  have hc := hC.conv 0
  have hd := hC.dart 0
  rw [zero_add] at h0
  obtain rfl | rfl : K = 0 ∨ K = 1 := by omega
  · exact (edge_facts hfan hd).2.2.2.2.1 h0.symm
  · have hc' : 0 < triple (v 1) (v (1 + 1)) (v 0) := hc
    rw [h0, show triple (v 1) (v 0) (v 0) = 0 by tr] at hc'
    exact lt_irrefl _ hc'

/-- The intersection of the open half spaces at the darts of `f`. -/
def faceCone (f : Set (Space × Space)) : Set Space := {y | ∀ p ∈ f, 0 < triple p.1 p.2 y}

theorem faceCone_eq (f : Set (Space × Space)) :
    faceCone f = ⋂ p ∈ f, {y | 0 < triple p.1 p.2 y} := by
  ext y; simp [faceCone]

/-! ### Convexity of a face -/

/-- A node of a face is strictly on the inner side of an edge of the face that it is not on. -/
theorem face_convex (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {p q : Space × Space}
    (hp : p ∈ dartsOfHyp E V) (hq : q ∈ orbitMap (ffOfHyp 0 V E) p) (h1 : q ≠ p)
    (h2 : q ≠ ffOfHyp 0 V E p) : 0 < triple p.1 p.2 q.1 := by
  obtain ⟨v, K, hC, hpair, hper, hinj⟩ := exists_chain hfan hfs hp
  obtain ⟨n, -, rfl⟩ := hq
  have hmod : (ffOfHyp 0 V E)^[n % (K + 1)] p = (ffOfHyp 0 V E)^[n] p :=
    (show IsPeriodicPt (ffOfHyp 0 V E) (K + 1) p from hper).iterate_mod_apply n
  have hj : n % (K + 1) ≤ K := Nat.lt_succ_iff.1 (Nat.mod_lt _ (Nat.succ_pos K))
  rw [← hmod] at h1 h2 ⊢
  generalize n % (K + 1) = j at h1 h2 hj ⊢
  have hj0 : j ≠ 0 := by rintro rfl; exact h1 rfl
  have hj1 : j ≠ 1 := by rintro rfl; exact h2 rfl
  have hp0 : p = (v 0, v 1) := hpair 0
  have h := ((chain_tri hfan hfs hC).2.1 j (by omega) hj).1
  rw [hpair j, hp0]
  exact h

theorem face_convex_le (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {r p : Space × Space}
    (hr : r ∈ dartsOfHyp E V) (hp : p ∈ orbitMap (ffOfHyp 0 V E) r) :
    0 ≤ triple r.1 r.2 p.1 := by
  by_cases h1 : p = r
  · rw [h1, show triple r.1 r.2 r.1 = 0 by tr]
  by_cases h2 : p = ffOfHyp 0 V E r
  · obtain ⟨c, hc, -⟩ := face_step hfan hfs (show (r.1, r.2) ∈ dartsOfHyp E V from hr)
    have h3 : ffOfHyp 0 V E r = (r.2, c) := hc
    rw [h2, h3]
    show 0 ≤ triple r.1 r.2 r.2
    rw [show triple r.1 r.2 r.2 = 0 by tr]
  · exact (face_convex hfan hfs hr hp h1 h2).le

/-- A point of the closed half spaces of a face that is in the plane of an edge of the face is
in the cone over that edge. -/
theorem face_boundary (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {p : Space × Space}
    (hp : p ∈ dartsOfHyp E V) {y : Space}
    (hall : ∀ q ∈ orbitMap (ffOfHyp 0 V E) p, 0 ≤ triple q.1 q.2 y)
    (h0 : triple p.1 p.2 y = 0) : y ∈ affGe {0} {p.1, p.2} := by
  obtain ⟨v, K, hC, hpair, hper, hinj⟩ := exists_chain hfan hfs hp
  obtain ⟨hu, -, hau⟩ := chain_base hC
  have hp0 : p = (v 0, v 1) := hpair 0
  have hnext := hall _ ⟨1, Nat.zero_le _, rfl⟩
  have hprev := hall _ ⟨K, Nat.zero_le _, rfl⟩
  rw [hpair 1] at hnext
  rw [hpair K] at hprev
  have hv1 : v (K + 1) = v 0 := by have := hC.per 0; rwa [zero_add] at this
  rw [hv1] at hprev
  subst hp0
  have hprev' : 0 ≤ triple (v K) (v 0) y := hprev
  have hnext' : 0 ≤ triple (v 1) (v (1 + 1)) y := hnext
  have h0' : triple (v 0) (v 1) y = 0 := h0
  have hc' : 0 < triple (v 1) (v (1 + 1)) (v 0) := hC.conv 0
  have hx := tri_expand' (a := v 0) (b := v 1) (c := v K) hu.ne' y
  rw [h0', zero_div, zero_smul, add_zero] at hx
  obtain ⟨s, hs⟩ : ∃ s, s = triple (v 1) (v K) y / triple (v 0) (v 1) (v K) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = triple (v K) (v 0) y / triple (v 0) (v 1) (v K) := ⟨_, rfl⟩
  rw [← hs, ← ht] at hx
  have ht0 : 0 ≤ t := by rw [ht]; exact div_nonneg hprev' hu.le
  have hs0 : 0 ≤ s := by
    have e : triple (v 1) (v (1 + 1)) y = s * triple (v 1) (v (1 + 1)) (v 0) := by rw [hx]; tr
    rw [e] at hnext'
    exact nonneg_of_mul_nonneg_left hnext' hc'
  obtain ⟨-, -, h0a, h0b, -, -⟩ := edge_facts hfan (hC.dart 0)
  exact (cone_pair_iff h0a h0b).2 ⟨s, t, hs0, ht0, hx⟩

/-! ### The component at a face -/

theorem pigeon {α : Type*} (x y a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a = x ∨ a = y) (hb : b = x ∨ b = y) (hc : c = x ∨ c = y) : False := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> simp_all

/-- The component that a dart leads into is the intersection of the half spaces at the darts
of its face. -/
theorem face_region (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {d0 : Space × Space}
    (hd0 : d0 ∈ dartsOfHyp E V) :
    dartLeadsInto1 0 V E d0 = faceCone (orbitMap (ffOfHyp 0 V E) d0) := by
  obtain ⟨v, K, hC, hpair, hper, hinj⟩ := exists_chain hfan hfs hd0
  have hK := chain_K hfan hC
  obtain ⟨Q1, Q2, Q3⟩ := chain_tri hfan hfs hC
  obtain ⟨hfinD, -, -, hperm, -⟩ := HYP_is_hypermap (x := 0) hfan
  have hU := leads_spec hfan hfs hd0
  have hd00 : d0 = (v 0, v 1) := hpair 0
  have hv1 : v (K + 1) = v 0 := by have := hC.per 0; rwa [zero_add] at this
  obtain ⟨U, hUdef⟩ : ∃ U, U = dartLeadsInto1 0 V E d0 := ⟨_, rfl⟩
  obtain ⟨f, hfdef⟩ : ∃ f, f = orbitMap (ffOfHyp 0 V E) d0 := ⟨_, rfl⟩
  rw [← hUdef] at hU ⊢
  rw [← hfdef]
  have hmemf : ∀ j, (v j, v (j + 1)) ∈ f := fun j => by
    rw [hfdef]; exact ⟨j, Nat.zero_le _, (hpair j).symm⟩
  have hf_darts : ∀ q ∈ f, q ∈ dartsOfHyp E V := by
    intro q hq
    rw [hfdef] at hq
    obtain ⟨n, -, rfl⟩ := hq
    rw [hpair n]; exact Or.inl (hC.dart n)
  have hf_orb : ∀ q ∈ f, orbitMap (ffOfHyp 0 V E) q = f := fun q hq => by
    rw [hfdef] at hq ⊢; exact orbitMap_eq_of_mem hfinD hperm hd0 hq
  have hfin : f.Finite := hfinD.subset hf_darts
  have hUY : U ⊆ yfan 0 E := comp_subset_yfan hU.1
  -- the first triangle is in the component
  obtain ⟨hD1, hT1⟩ := Q1 1 le_rfl (by omega)
  have hD1' : 0 < triple (v 0) (v 1) (v 2) := hD1
  have hT1' : ∀ e ∈ E, ∀ y ∈ affGe {0} e, y ∉ tri (v 0) (v 1) (v 2) := hT1
  have hT1U : tri (v 0) (v 1) (v 2) ⊆ U := by
    have hd : (v 0, v 1) ∈ dartsOfHyp E V := Or.inl (hC.dart 0)
    obtain ⟨δ, hδ, hSY, hSW, -⟩ := exists_slab hfan hfs hd
    have hSU := slab_subset_leads hfan hfs hd hδ hSY hSW
    rw [← hd00, ← hUdef] at hSU
    have hM : 0 < inner ℝ (cross (v 0) (v 1)) (cross (v 0) (v 1)) := by
      rcases (real_inner_self_nonneg (x := cross (v 0) (v 1))).lt_or_eq with h | h
      · exact h
      · have hm0 : cross (v 0) (v 1) = 0 := inner_self_eq_zero.1 h.symm
        rw [show triple (v 0) (v 1) (v 2) = inner ℝ (cross (v 0) (v 1)) (v 2) by tr, hm0,
          inner_zero_left] at hD1'
        exact absurd hD1' (lt_irrefl _)
    obtain ⟨τ, hτ, hτ1, hy⟩ := tri_push (a := v 0) (b := v 1) (c := v 2) (n := v 0 + v 1)
      (x := (δ / 2) • cross (v 0) (v 1))
      (by rw [show triple (v 1) (v 2) (v 0 + v 1) = triple (v 0) (v 1) (v 2) by tr]; exact hD1'.le)
      (by rw [show triple (v 2) (v 0) (v 0 + v 1) = triple (v 0) (v 1) (v 2) by tr]; exact hD1'.le)
      (by rw [show triple (v 0) (v 1) (v 0 + v 1) = 0 by tr])
      (fun h => by
        rw [show triple (v 1) (v 2) (v 0 + v 1) = triple (v 0) (v 1) (v 2) by tr] at h
        exact absurd h hD1'.ne')
      (fun h => by
        rw [show triple (v 2) (v 0) (v 0 + v 1) = triple (v 0) (v 1) (v 2) by tr] at h
        exact absurd h hD1'.ne')
      (fun _ => by
        rw [show triple (v 0) (v 1) ((δ / 2) • cross (v 0) (v 1)) =
          δ / 2 * inner ℝ (cross (v 0) (v 1)) (cross (v 0) (v 1)) by tr]
        exact mul_pos (half_pos hδ) hM)
    have hyS : v 0 + v 1 + τ • (δ / 2) • cross (v 0) (v 1) ∈ slab (v 0) (v 1) δ :=
      ⟨1, 1, τ * (δ / 2), one_pos, one_pos, mul_pos hτ (half_pos hδ), by nlinarith,
        by nlinarith, by module⟩
    refine subset_comp hU.1 (convex_tri _ _ _).isPreconnected ?_ hy (hSU hyS)
    exact fun y hy => ⟨mem_univ _, fun ⟨e, he, hye⟩ => hT1' e he y hye hy⟩
  -- a point of the triangle in the cone of the face
  have hm3T : v 0 + v 1 + v 2 ∈ tri (v 0) (v 1) (v 2) :=
    ⟨by rw [show triple (v 1) (v 2) (v 0 + v 1 + v 2) = triple (v 0) (v 1) (v 2) by tr]
        exact hD1',
      by rw [show triple (v 2) (v 0) (v 0 + v 1 + v 2) = triple (v 0) (v 1) (v 2) by tr]
         exact hD1',
      by rw [show triple (v 0) (v 1) (v 0 + v 1 + v 2) = triple (v 0) (v 1) (v 2) by tr]
         exact hD1'⟩
  have hm3K : v 0 + v 1 + v 2 ∈ faceCone f := by
    intro q hq
    have hqd := hf_darts q hq
    have hin : ∀ j, (v j, v (j + 1)) ∈ orbitMap (ffOfHyp 0 V E) q := fun j => by
      rw [hf_orb q hq]; exact hmemf j
    have n0 := face_convex_le hfan hfs hqd (hin 0)
    have n1 := face_convex_le hfan hfs hqd (hin 1)
    have n2 := face_convex_le hfan hfs hqd (hin 2)
    have ne : ∀ i j, i ≤ K → j ≤ K → i ≠ j → (v i, v (i + 1)) ≠ (v j, v (j + 1)) := by
      intro i j hi hj hij h
      rw [← hpair i, ← hpair j] at h
      exact hij (hinj i j hi hj h)
    rw [show triple q.1 q.2 (v 0 + v 1 + v 2) =
      triple q.1 q.2 (v 0) + triple q.1 q.2 (v 1) + triple q.1 q.2 (v 2) by tr]
    by_cases c0 : (v 0, v (0 + 1)) = q ∨ (v 0, v (0 + 1)) = ffOfHyp 0 V E q
    · by_cases c1 : (v 1, v (1 + 1)) = q ∨ (v 1, v (1 + 1)) = ffOfHyp 0 V E q
      · by_cases c2 : (v 2, v (2 + 1)) = q ∨ (v 2, v (2 + 1)) = ffOfHyp 0 V E q
        · exact absurd c2 fun c2 => pigeon _ _ _ _ _ (ne 0 1 (by omega) (by omega) (by omega))
            (ne 0 2 (by omega) (by omega) (by omega)) (ne 1 2 (by omega) (by omega) (by omega))
            c0 c1 c2
        · push Not at c2
          have := face_convex hfan hfs hqd (hin 2) c2.1 c2.2
          have n0' : 0 ≤ triple q.1 q.2 (v 0) := n0
          have n1' : 0 ≤ triple q.1 q.2 (v 1) := n1
          have t2 : 0 < triple q.1 q.2 (v 2) := this
          linarith
      · push Not at c1
        have := face_convex hfan hfs hqd (hin 1) c1.1 c1.2
        have n0' : 0 ≤ triple q.1 q.2 (v 0) := n0
        have t1 : 0 < triple q.1 q.2 (v 1) := this
        have n2' : 0 ≤ triple q.1 q.2 (v 2) := n2
        linarith
    · push Not at c0
      have := face_convex hfan hfs hqd (hin 0) c0.1 c0.2
      have t0 : 0 < triple q.1 q.2 (v 0) := this
      have n1' : 0 ≤ triple q.1 q.2 (v 1) := n1
      have n2' : 0 ≤ triple q.1 q.2 (v 2) := n2
      linarith
  have hm3U : v 0 + v 1 + v 2 ∈ U := hT1U hm3T
  -- the cone of the face is open and convex
  have hKo : IsOpen (faceCone f) := by
    rw [faceCone_eq]
    exact hfin.isOpen_biInter fun p _ => isOpen_lt continuous_const (continuous_triple _ _)
  have hKconv : Convex ℝ (faceCone f) := by
    rw [faceCone_eq]
    exact convex_iInter₂ fun p _ => convex_triple_right _ _
  apply Subset.antisymm
  · -- the component is in the cone
    have hpre : IsPreconnected U := by
      obtain ⟨y0, hy0, hUeq⟩ := hU.1
      rw [hUeq, connComp_eq hy0]
      exact isPreconnected_connectedComponentIn
    have hKco : IsOpen (⋃ p ∈ f, {y : Space | triple p.1 p.2 y < 0}) :=
      isOpen_biUnion fun p _ => isOpen_lt (continuous_triple _ _) continuous_const
    have hcov : U ⊆ faceCone f ∪ ⋃ p ∈ f, {y : Space | triple p.1 p.2 y < 0} := by
      intro y hy
      by_contra hn
      rw [mem_union, not_or] at hn
      obtain ⟨hn1, hn2⟩ := hn
      have hge : ∀ p ∈ f, 0 ≤ triple p.1 p.2 y := by
        intro p hp
        by_contra hlt
        push Not at hlt
        exact hn2 (mem_iUnion₂.2 ⟨p, hp, hlt⟩)
      have hex : ∃ p ∈ f, triple p.1 p.2 y = 0 := by
        by_contra hne
        push Not at hne
        exact hn1 fun p hp => lt_of_le_of_ne (hge p hp) (Ne.symm (hne p hp))
      obtain ⟨p, hp, hp0⟩ := hex
      have hpd := hf_darts p hp
      have hmem := face_boundary hfan hfs hpd (by rw [hf_orb p hp]; exact hge) hp0
      exact (hUY hy).2 ⟨_, (dart_edge hfan hfs (show (p.1, p.2) ∈ dartsOfHyp E V from hpd)).1,
        hmem⟩
    intro y hy
    rcases hcov hy with h | h
    · exact h
    · obtain ⟨z, -, hzK, hzKc⟩ := hpre _ _ hKo hKco hcov ⟨_, hm3U, hm3K⟩ ⟨y, hy, h⟩
      obtain ⟨p, hp, hlt⟩ := mem_iUnion₂.1 hzKc
      exact absurd (hzK p hp) (not_lt.2 (le_of_lt hlt))
  · -- the cone does not meet the fan
    refine subset_comp hU.1 hKconv.isPreconnected ?_ hm3K hm3U
    intro y hy
    refine ⟨mem_univ _, ?_⟩
    rintro ⟨e, he, hye⟩
    have hyj : ∀ j, 0 < triple (v j) (v (j + 1)) y := fun j => hy (v j, v (j + 1)) (hmemf j)
    have s1 : 0 < triple (v 0) (v 1) y := hyj 0
    have sK : triple (v 0) (v K) y < 0 := by
      have := hyj K
      rw [hv1] at this
      rw [show triple (v 0) (v K) y = -triple (v K) (v 0) y by tr]
      linarith
    have hex : ∃ j, 1 ≤ j ∧ j < K ∧ 0 < triple (v 0) (v j) y ∧
        triple (v 0) (v (j + 1)) y ≤ 0 := by
      by_contra hno
      push Not at hno
      have hall : ∀ j, 1 ≤ j → j ≤ K → 0 < triple (v 0) (v j) y := by
        intro j hj
        induction j, hj using Nat.le_induction with
        | base => intro _; exact s1
        | succ j hj ih => intro hle; exact hno j hj (by omega) (ih (by omega))
      exact absurd (hall K (by omega) le_rfl) (not_lt.2 sK.le)
    obtain ⟨j, hj1, hjK, sj, sj1⟩ := hex
    obtain ⟨hDj, hTj⟩ := Q1 j hj1 hjK
    rcases sj1.lt_or_eq with h | h
    · refine hTj e he y hye ⟨hyj j, ?_, sj⟩
      rw [show triple (v (j + 1)) (v 0) y = -triple (v 0) (v (j + 1)) y by tr]
      linarith
    · have hjK' : j + 1 ≠ K := by
        intro hjK'
        rw [hjK'] at h
        linarith
      obtain ⟨hnE, -, hside⟩ := Q3 (j + 1) (by omega) (by omega)
      have hx := tri_expand' hDj.ne' y
      rw [show triple (v (j + 1)) (v 0) y = -triple (v 0) (v (j + 1)) y by tr, h, neg_zero,
        zero_div, zero_smul, add_zero] at hx
      obtain ⟨h0V, -, -, -, -, -⟩ := edge_facts hfan (hC.dart 0)
      obtain ⟨-, hjV, -, -, -, -⟩ := edge_facts hfan (hC.dart j)
      exact diag_free hfan hDj h0V hjV hside hnE e he y hye _ _ (div_pos (hyj j) hDj)
        (div_pos sj hDj) hx

/-- The component at a face. -/
theorem face_leads_eq (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {f : Set (Space × Space)}
    (hf : f ∈ (hypermapOfFan V E).faceSet) : dartsetLeadsInto 0 V E f = faceCone f := by
  rw [faceSet_eq hfan] at hf
  obtain ⟨d, hd, rfl⟩ := hf
  rw [dartset_orbit hfan hfs hd, face_region hfan hfs hd]

/-! ### Faces and components -/

/-- Every component is the component that some dart leads into. -/
theorem comp_of_dart (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {s : Set Space}
    (hs : s ∈ topologicalComponentYfan 0 E) :
    ∃ d ∈ dartsOfHyp E V, s = dartLeadsInto1 0 V E d := by
  by_contra hno
  push Not at hno
  obtain ⟨-, hpe, hpn, hpf, -⟩ := HYP_is_hypermap (x := 0) hfan
  have hS : DartClosed V E (dartsOfHyp E V) :=
    ⟨Subset.rfl, fun d hd => iterate_orbit hpe 1 hd, fun d hd => iterate_orbit hpn 1 hd,
      fun d hd => iterate_orbit hpf 1 hd⟩
  obtain ⟨a, haV⟩ : V.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    exact hfan.2.2.1.2 (by rw [h])
  obtain ⟨b, hb⟩ := exists_nbr hfan hfs haV
  have hab : {a, b} ∈ E := hb
  obtain ⟨-, -, h0a, -, -, -⟩ := edge_facts hfan hab
  have hmemY : ∀ y ∈ yfan 0 E, y ∈ connComp (yfan 0 E) y := fun y hy =>
    ⟨{y}, isPreconnected_singleton, singleton_subset_iff.2 hy, rfl, rfl⟩
  have h0X : ∀ y ∈ yfan 0 E, y ≠ 0 := by
    rintro y hy rfl
    exact hy.2 ⟨_, hab, (edge_cone hfan hab).2.1⟩
  have hZo : IsOpen (⋃₀ {s' | s' ∈ topologicalComponentYfan 0 E ∧
      ∀ d ∈ dartsOfHyp E V, s' ≠ dartLeadsInto1 0 V E d}) :=
    isOpen_sUnion fun s' hs' => comp_isOpen hfan hs'.1
  have hrank : 1 < Module.rank ℝ Space := by
    rw [← Module.finrank_eq_rank, finrank_space]
    exact_mod_cast (by norm_num : (1 : ℕ) < 3)
  have hX : IsPreconnected ({0}ᶜ : Set Space) :=
    (isConnected_compl_singleton_of_one_lt_rank hrank 0).isPreconnected
  obtain ⟨y0, hy0, rfl⟩ := hs
  obtain ⟨p, -, hpR, hpZ⟩ := hX _ _ (region_open hfan hfs hS) hZo
    (by
      intro p hp
      by_cases hpX : p ∈ yfan 0 E
      · by_cases h : ∃ d ∈ dartsOfHyp E V, connComp (yfan 0 E) p = dartLeadsInto1 0 V E d
        · obtain ⟨d, hd, hd'⟩ := h
          exact Or.inl (Or.inl ⟨d, hd, hd' ▸ hmemY p hpX⟩)
        · push Not at h
          exact Or.inr ⟨_, ⟨⟨p, hpX, rfl⟩, h⟩, hmemY p hpX⟩
      · have hpx : p ∈ xfan 0 E := by
          by_contra h
          exact hpX ⟨mem_univ _, h⟩
        obtain ⟨e, he, hpe'⟩ := hpx
        obtain ⟨a', b', rfl, -⟩ := edge_pair hfan he
        exact Or.inl (Or.inr ⟨hp, (a', b'), Or.inl he, hpe'⟩))
    ⟨a, h0a.symm, Or.inr ⟨h0a.symm, (a, b), Or.inl hab, node_mem_cone hfan hab (by simp)⟩⟩
    ⟨y0, h0X y0 hy0, _, ⟨⟨y0, hy0, rfl⟩, hno⟩, hmemY y0 hy0⟩
  obtain ⟨s', ⟨hs'c, hs'n⟩, hps'⟩ := hpZ
  rcases hpR with ⟨d, hd, hpd⟩ | ⟨-, d, hd, hpd⟩
  · exact hs'n d hd (comp_eq_of_mem hs'c (leads_spec hfan hfs hd).1 hps' hpd)
  · have hde := (dart_edge hfan hfs (show (d.1, d.2) ∈ dartsOfHyp E V from hd)).1
    exact (comp_subset_yfan hs'c hps').2 ⟨_, hde, hpd⟩

/-- Darts that lead into the same component are in the same face. -/
theorem face_unique (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {d d' : Space × Space}
    (hd : d ∈ dartsOfHyp E V) (hd' : d' ∈ dartsOfHyp E V)
    (h : dartLeadsInto1 0 V E d = dartLeadsInto1 0 V E d') :
    d' ∈ orbitMap (ffOfHyp 0 V E) d := by
  obtain ⟨hfinD, -, -, hperm, -⟩ := HYP_is_hypermap (x := 0) hfan
  obtain ⟨a, b⟩ := d'
  obtain ⟨hab, -, -, h0a, h0b, -⟩ := dart_edge hfan hfs hd'
  obtain ⟨w, -, -, hTw, -, -⟩ := dart_geom hfan hfs hd'
  have hM : 0 < inner ℝ (cross a b) (cross a b) := by
    rcases (real_inner_self_nonneg (x := cross a b)).lt_or_eq with h | h
    · exact h
    · have hm0 : cross a b = 0 := inner_self_eq_zero.1 h.symm
      rw [show triple a b w = inner ℝ (cross a b) w by tr, hm0, inner_zero_left] at hTw
      exact absurd hTw (lt_irrefl _)
  obtain ⟨δ, hδ, hSY, hSW, -⟩ := exists_slab hfan hfs hd'
  have hSU := slab_subset_leads hfan hfs hd' hδ hSY hSW
  rw [← h, face_region hfan hfs hd] at hSU
  have hYU := comp_subset_yfan (leads_spec hfan hfs hd).1
  rw [face_region hfan hfs hd] at hYU
  obtain ⟨f, hfdef⟩ : ∃ f, f = orbitMap (ffOfHyp 0 V E) d := ⟨_, rfl⟩
  rw [← hfdef] at hSU hYU ⊢
  have hf_darts : ∀ q ∈ f, q ∈ dartsOfHyp E V := by
    intro q hq
    rw [hfdef] at hq
    obtain ⟨n, -, rfl⟩ := hq
    exact iterate_orbit hperm n hd
  have hf_orb : ∀ q ∈ f, orbitMap (ffOfHyp 0 V E) q = f := fun q hq => by
    rw [hfdef] at hq ⊢; exact orbitMap_eq_of_mem hfinD hperm hd hq
  have hslab : ∀ γ : ℝ, 0 < γ → γ < δ → a + b + γ • cross a b ∈ faceCone f := fun γ h1 h2 =>
    hSU ⟨1, 1, γ, one_pos, one_pos, h1, by linarith, by linarith, by module⟩
  have hge : ∀ r ∈ f, 0 ≤ triple r.1 r.2 (a + b) := by
    intro r hr
    by_contra hneg
    push Not at hneg
    obtain ⟨τ0, hτ0, H⟩ := pos_small (P := -triple r.1 r.2 (a + b))
      (A := -triple r.1 r.2 (cross a b)) (by linarith) (fun h => by linarith)
    have hτ : 0 < min τ0 (δ / 2) := lt_min hτ0 (half_pos hδ)
    have h1 := H _ hτ (min_le_left _ _)
    have h2 := hslab _ hτ (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)) r hr
    rw [show triple r.1 r.2 (a + b + min τ0 (δ / 2) • cross a b) =
      triple r.1 r.2 (a + b) + min τ0 (δ / 2) * triple r.1 r.2 (cross a b) by tr] at h2
    linarith
  have hmX : a + b ∉ faceCone f := by
    intro hm
    refine (hYU hm).2 ⟨_, hab, (cone_pair_iff h0a h0b).2 ⟨1, 1, zero_le_one, zero_le_one, ?_⟩⟩
    rw [one_smul, one_smul]
  have hex : ∃ r ∈ f, triple r.1 r.2 (a + b) = 0 := by
    by_contra hne
    push Not at hne
    exact hmX fun r hr => lt_of_le_of_ne (hge r hr) (Ne.symm (hne r hr))
  obtain ⟨r, hr, hr0⟩ := hex
  have hrd := hf_darts r hr
  have hmem := face_boundary hfan hfs hrd (by rw [hf_orb r hr]; exact hge) hr0
  have hre := (dart_edge hfan hfs (show (r.1, r.2) ∈ dartsOfHyp E V from hrd)).1
  have hmem' : (1 : ℝ) • a + (1 : ℝ) • b ∈ affGe {0} {r.1, r.2} := by
    rw [one_smul, one_smul]; exact hmem
  have hpair := cone_inter_edge hfan hab hre one_pos one_pos hmem'
  rcases pair_eq_pair_iff.1 hpair with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have : r = (a, b) := Prod.ext e1 e2
    rw [← this]; exact hr
  · exfalso
    have h2 := hslab (δ / 2) (half_pos hδ) (half_lt_self hδ) r hr
    rw [e1, e2, show triple b a (a + b + (δ / 2) • cross a b) =
      -(δ / 2 * inner ℝ (cross a b) (cross a b)) by tr] at h2
    linarith [mul_pos (half_pos hδ) hM]

/-! ### Three conditions of `conforming` -/

theorem fFanPair_dart (hfan : FAN 0 V E) {p : Space × Space} (hp : {p.1, p.2} ∈ E) :
    fFanPair V E p = ffOfHyp 0 V E p := by
  have := congrFun (res_fFanPair_eq (x := 0) hfan rfl) p
  unfold res at this
  rw [ite_eq_left (show p ∈ dart1OfFan E from hp)] at this
  exact this

theorem conformingBijection_of (hfan : FAN 0 V E) (hfs : fullySurrounded V E) :
    conformingBijection V E := by
  obtain ⟨hfinD, -, -, hperm, -⟩ := HYP_is_hypermap (x := 0) hfan
  intro s hs
  obtain ⟨d, hd, rfl⟩ := comp_of_dart hfan hfs hs
  refine ⟨orbitMap (ffOfHyp 0 V E) d, ⟨?_, (dartset_orbit hfan hfs hd).symm⟩, ?_⟩
  · rw [faceSet_eq hfan]; exact ⟨d, hd, rfl⟩
  · rintro g ⟨hg, hgs⟩
    rw [faceSet_eq hfan] at hg
    obtain ⟨d', hd', rfl⟩ := hg
    rw [dartset_orbit hfan hfs hd'] at hgs
    exact orbitMap_eq_of_mem hfinD hperm hd (face_unique hfan hfs hd hd' hgs)

/-- The node before a dart in its face is on the inner side of the dart. -/
theorem inverse_node (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {p : Space × Space}
    (hp : p ∈ dartsOfHyp E V) : 0 < triple p.1 p.2 (inverseFn (fFanPair V E) p).1 := by
  obtain ⟨a, b⟩ := p
  obtain ⟨w, hw, hb, hT, -, -⟩ := dart_geom hfan hfs hp
  obtain ⟨v, K, hC, hpair, hper, -⟩ := exists_chain hfan hfs hp
  have hex : ∃ x, fFanPair V E x = (a, b) := by
    refine ⟨(ffOfHyp 0 V E)^[K] (a, b), ?_⟩
    rw [fFanPair_dart hfan (by rw [hpair K]; exact hC.dart K),
      ← iterate_succ_apply' (ffOfHyp 0 V E) K (a, b), hper]
  have hx : fFanPair V E (inverseFn (fFanPair V E) (a, b)) = (a, b) := Classical.epsilon_spec hex
  generalize inverseFn (fFanPair V E) (a, b) = x' at hx ⊢
  obtain ⟨c, c2⟩ := x'
  have h1 : c2 = a := (Prod.ext_iff.1 hx).1
  have h2 : inverseSigmaFan 0 V E c2 c = b := (Prod.ext_iff.1 hx).2
  rw [h1] at h2
  have hext : ∀ y, y ∈ EE a E → extensionSigmaFan 0 V E a y = azimCycle (EE a E) 0 a y := by
    intro y hy
    unfold extensionSigmaFan
    rw [setOfEdge_eq hfan]
    simp only [hy, not_true_eq_false, ↓reduceIte]
    exact sigmaFan_eq hfan hy
  have hextn : ∀ y, y ∉ EE a E → extensionSigmaFan 0 V E a y = y := by
    intro y hy
    unfold extensionSigmaFan
    rw [setOfEdge_eq hfan]
    simp only [hy, not_false_eq_true, ↓reduceIte]
  have hex2 : ∃ z, extensionSigmaFan 0 V E a z = c := by
    by_cases hc : c ∈ EE a E
    · obtain ⟨z, hz, hzc⟩ := (BIJ_AZIM_CYCLE_EE hfan a).surjOn hc
      exact ⟨z, by rw [hext z hz, hzc]⟩
    · exact ⟨c, hextn c hc⟩
  have hx2 : extensionSigmaFan 0 V E a (inverseSigmaFan 0 V E a c) = c :=
    Classical.epsilon_spec hex2
  rw [h2, hext b hb, hw] at hx2
  show 0 < triple a b c
  rw [← hx2]; exact hT

/-- An open half space as `aff_gt`. -/
theorem affGt_plane {a b w : Space} (hw : 0 < triple a b w) :
    affGt {0, a, b} {w} = {y | 0 < triple a b y} := by
  classical
  have ha0 : (0 : Space) ≠ a := by
    rintro rfl; rw [show triple (0 : Space) b w = 0 by tr] at hw; exact lt_irrefl _ hw
  have hb0 : (0 : Space) ≠ b := by
    rintro rfl; rw [show triple a (0 : Space) w = 0 by tr] at hw; exact lt_irrefl _ hw
  have hab : a ≠ b := by
    rintro rfl; rw [show triple a a w = 0 by tr] at hw; exact lt_irrefl _ hw
  have hw0 : w ≠ 0 := by
    rintro rfl; rw [show triple a b (0 : Space) = 0 by tr] at hw; exact lt_irrefl _ hw
  have hwa : w ≠ a := by
    rintro rfl; rw [show triple w b w = 0 by tr] at hw; exact lt_irrefl _ hw
  have hwb : w ≠ b := by
    rintro rfl; rw [show triple a w w = 0 by tr] at hw; exact lt_irrefl _ hw
  have hset : ({0, a, b} : Set Space) ∪ {w} = {w, 0, a, b} := by
    ext z; simp only [mem_union, mem_insert_iff, mem_singleton_iff]; tauto
  have h1 : w ∉ ({0, a, b} : Set Space) := by simp [hw0, hwa, hwb]
  have h2 : (0 : Space) ∉ ({a, b} : Set Space) := by simp [ha0, hb0]
  have sum4 : ∀ {M : Type} [AddCommMonoid M] (g : Space → M),
      ∑ᶠ z ∈ ({w, 0, a, b} : Set Space), g z = g w + (g 0 + (g a + g b)) := by
    intro M _ g
    rw [finsum_mem_insert _ h1 (toFinite _), finsum_mem_insert _ h2 (toFinite _),
      finsum_mem_pair hab]
  ext y
  constructor
  · rintro ⟨f, rfl, hpos, -⟩
    rw [hset, sum4]
    show 0 < triple a b (f w • w + (f 0 • (0 : Space) + (f a • a + f b • b)))
    rw [show triple a b (f w • w + (f 0 • (0 : Space) + (f a • a + f b • b))) =
      f w * triple a b w by tr]
    exact mul_pos (hpos w rfl) hw
  · intro hy
    have hy' : 0 < triple a b y := hy
    have hx := tri_expand' hw.ne' y
    obtain ⟨ca, hca⟩ : ∃ c, c = triple b w y / triple a b w := ⟨_, rfl⟩
    obtain ⟨cb, hcb⟩ : ∃ c, c = triple w a y / triple a b w := ⟨_, rfl⟩
    obtain ⟨cw, hcw⟩ : ∃ c, c = triple a b y / triple a b w := ⟨_, rfl⟩
    rw [← hca, ← hcb, ← hcw] at hx
    have hcw0 : 0 < cw := by rw [hcw]; exact div_pos hy' hw
    obtain ⟨f, hf⟩ : ∃ f : Space → ℝ, f = fun z =>
        if z = w then cw else if z = a then ca else if z = b then cb else 1 - cw - ca - cb :=
      ⟨_, rfl⟩
    have fw : f w = cw := by rw [hf]; simp
    have fa : f a = ca := by rw [hf]; simp [hwa.symm]
    have fb : f b = cb := by rw [hf]; simp [hwb.symm, hab.symm]
    have f0 : f 0 = 1 - cw - ca - cb := by rw [hf]; simp [hw0.symm, ha0, hb0]
    refine ⟨f, ?_, ?_, ?_⟩
    · rw [hset, sum4, fw, fa, fb, smul_zero, zero_add, add_comm]
      exact hx
    · intro z hz
      rw [mem_singleton_iff.1 hz, fw]; exact hcw0
    · rw [hset, sum4, fw, fa, fb, f0]; ring

theorem conformingHalfSpace_of (hfan : FAN 0 V E) (hfs : fullySurrounded V E) :
    conformingHalfSpace V E := by
  intro f hf
  rw [face_leads_eq hfan hfs hf]
  rw [faceSet_eq hfan] at hf
  obtain ⟨d, hd, rfl⟩ := hf
  obtain ⟨-, -, -, hperm, -⟩ := HYP_is_hypermap (x := 0) hfan
  have hdarts : ∀ p ∈ orbitMap (ffOfHyp 0 V E) d, p ∈ dartsOfHyp E V := by
    rintro p ⟨n, -, rfl⟩
    exact iterate_orbit hperm n hd
  have key : ∀ p ∈ orbitMap (ffOfHyp 0 V E) d,
      affGt {0, p.1, (fFanPair V E p).1} {(inverseFn (fFanPair V E) p).1} =
        {y | 0 < triple p.1 p.2 y} := fun p hp =>
    affGt_plane (inverse_node hfan hfs (hdarts p hp))
  ext y
  simp only [mem_sInter, mem_ofPred_eq]
  constructor
  · rintro h s ⟨p, hp, rfl⟩
    rw [key p hp]; exact h p hp
  · intro h p hp
    have := h _ ⟨p, hp, rfl⟩
    rw [key p hp] at this
    exact this

theorem conformingDiagonal_of (hfan : FAN 0 V E) (hfs : fullySurrounded V E) :
    conformingDiagonal V E := by
  intro f hf p hp q hq hpq
  rw [face_leads_eq hfan hfs hf]
  rw [faceSet_eq hfan] at hf
  obtain ⟨d, hd, rfl⟩ := hf
  obtain ⟨hfinD, -, -, hperm, -⟩ := HYP_is_hypermap (x := 0) hfan
  have hdarts : ∀ p ∈ orbitMap (ffOfHyp 0 V E) d, p ∈ dartsOfHyp E V := by
    rintro p ⟨n, -, rfl⟩
    exact iterate_orbit hperm n hd
  have horb : ∀ p ∈ orbitMap (ffOfHyp 0 V E) d,
      orbitMap (ffOfHyp 0 V E) p = orbitMap (ffOfHyp 0 V E) d := fun p hp =>
    orbitMap_eq_of_mem hfinD hperm hd hp
  have hpd := hdarts p hp
  have hqd := hdarts q hq
  have hpe := (dart_edge hfan hfs (show (p.1, p.2) ∈ dartsOfHyp E V from hpd)).1
  have hqe := (dart_edge hfan hfs (show (q.1, q.2) ∈ dartsOfHyp E V from hqd)).1
  obtain ⟨-, -, h0p, -, -, hcolp⟩ := edge_facts hfan hpe
  obtain ⟨-, -, h0q, -, -, -⟩ := edge_facts hfan hqe
  rw [fFanPair_dart hfan hpe, fFanPair_dart hfan hqe]
  have hstep : ∀ r ∈ dartsOfHyp E V, (ffOfHyp 0 V E r).1 = r.2 := by
    intro r hr
    obtain ⟨c, hc, -⟩ := face_step hfan hfs (show (r.1, r.2) ∈ dartsOfHyp E V from hr)
    have h3 : ffOfHyp 0 V E r = (r.2, c) := hc
    rw [h3]
  by_cases h1 : q = ffOfHyp 0 V E p
  · refine ⟨?_, Or.inl h1⟩
    rw [h1, hstep p hpd]; exact hcolp
  have hT := face_convex hfan hfs hpd (by rw [horb p hp]; exact hq) (Ne.symm hpq) h1
  refine ⟨?_, ?_⟩
  · intro hcol
    obtain ⟨c, hc⟩ := collinear_zero hcol h0p.symm
    rw [hc, show triple p.1 p.2 (c • p.1) = 0 by tr] at hT
    exact lt_irrefl _ hT
  by_cases h2 : p = ffOfHyp 0 V E q
  · exact Or.inr (Or.inl h2)
  refine Or.inr (Or.inr ?_)
  intro y hy r hr
  obtain ⟨t1, t2, t3, ht2, ht3, -, rfl⟩ := mem_affGt_1_2 h0p h0q hy
  have hrd := hdarts r hr
  have A := face_convex_le hfan hfs hrd (show p ∈ orbitMap (ffOfHyp 0 V E) r by
    rw [horb r hr]; exact hp)
  have B := face_convex_le hfan hfs hrd (show q ∈ orbitMap (ffOfHyp 0 V E) r by
    rw [horb r hr]; exact hq)
  rw [show triple r.1 r.2 (t1 • (0 : Space) + t2 • p.1 + t3 • q.1) =
    t2 * triple r.1 r.2 p.1 + t3 * triple r.1 r.2 q.1 by tr]
  by_cases c1 : p = r ∨ p = ffOfHyp 0 V E r
  · have hq1 : q ≠ r := by
      rintro rfl
      rcases c1 with c1 | c1
      · exact hpq c1
      · exact h2 c1
    have hq2 : q ≠ ffOfHyp 0 V E r := by
      intro hq2
      rcases c1 with c1 | c1
      · exact h1 (by rw [c1]; exact hq2)
      · exact hpq (c1.trans hq2.symm)
    have B' := face_convex hfan hfs hrd (show q ∈ orbitMap (ffOfHyp 0 V E) r by
      rw [horb r hr]; exact hq) hq1 hq2
    nlinarith [mul_nonneg ht2.le A, mul_pos ht3 B']
  · push Not at c1
    have A' := face_convex hfan hfs hrd (show p ∈ orbitMap (ffOfHyp 0 V E) r by
      rw [horb r hr]; exact hp) c1.1 c1.2
    nlinarith [mul_pos ht2 A', mul_nonneg ht3.le B]

end Kepler.Sample
