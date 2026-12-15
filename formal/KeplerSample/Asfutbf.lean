/-
Sample port: `ASFUTBF` (`tame/ASFUTBF.hl`): the reflection `V ↦ -V` of a contravening packing.

* `azim_neg`: `azim 0 (-v) (-w) (-u) = azim 0 v u w`;
* `azimCycle_neg`: in the reflected fan the edge after `-w` at the node `-v` is the reflection of
  the edge before `w` at the node `v` (`sigma_fan_neg`);
* `surrounded_neg`: a surrounded node stays surrounded (`azim_dart_neg`);
* `contravening_neg`: `contravening_negative`;
* `Hypermap.iso_opposite`: `iso_opposite`;
* `hypermap_of_fan_neg`: the hypermap of the reflected packing is isomorphic to the opposite of
  the hypermap of the packing;
* `ASFUTBF`.

`negS V` is `IMAGE (--) V`.  Not Flyspeck's proof: the isomorphism takes the dart `d` of the
reflected fan to the reflection of `node_map d`, and is checked on the edge maps and the face
maps (`Hypermap.iso_opposite_of`).
-/
import KeplerSample.ListGood

namespace Kepler.Sample
open Set Function Real

/-- `IMAGE (--) V`. -/
def negS (V : Set Space) : Set Space := Neg.neg '' V

theorem mem_negS {V : Set Space} {x : Space} : x ∈ negS V ↔ -x ∈ V := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [neg_neg]
  · intro h
    exact ⟨-x, h, neg_neg x⟩

theorem negS_negS (V : Set Space) : negS (negS V) = V := by
  ext x
  rw [mem_negS, mem_negS, neg_neg]

/-! ### Azimuth angles -/

theorem collinear_neg_of {v w : Space} (h : Collinear ℝ {(0 : Space), v, w}) :
    Collinear ℝ {(0 : Space), -v, -w} := by
  obtain ⟨dir, hdir⟩ := (collinear_iff_of_mem (p₀ := (0 : Space)) (by simp)).1 h
  refine (collinear_iff_of_mem (p₀ := (0 : Space)) (by simp)).2 ⟨dir, ?_⟩
  intro p hp
  simp only [mem_insert_iff, mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · obtain ⟨r, hr⟩ := hdir v (by simp)
    exact ⟨-r, by rw [hr]; simp⟩
  · obtain ⟨r, hr⟩ := hdir w (by simp)
    exact ⟨-r, by rw [hr]; simp⟩

theorem collinear_neg {v w : Space} :
    Collinear ℝ {(0 : Space), -v, -w} ↔ Collinear ℝ {(0 : Space), v, w} := by
  refine ⟨fun h => ?_, collinear_neg_of⟩
  have := collinear_neg_of h
  rwa [neg_neg, neg_neg] at this

/-- The reflection in the origin reverses the azimuth angle. -/
theorem azim_neg (v w u : Space) : azim 0 (-v) (-w) (-u) = azim 0 v u w := by
  by_cases h : Collinear ℝ {(0 : Space), v, u} ∨ Collinear ℝ {(0 : Space), v, w}
  · have h' : Collinear ℝ {(0 : Space), -v, -w} ∨ Collinear ℝ {(0 : Space), -v, -u} :=
      h.symm.imp collinear_neg.2 collinear_neg.2
    unfold azim
    rw [if_pos h, if_pos h']
  rw [not_or] at h
  obtain ⟨h1, h2⟩ := h
  have h1' : ¬ Collinear ℝ {(0 : Space), -v, -u} := fun h => h1 (collinear_neg.1 h)
  have h2' : ¬ Collinear ℝ {(0 : Space), -v, -w} := fun h => h2 (collinear_neg.1 h)
  obtain ⟨a1, a2, a3, hA, hd⟩ := exists_axis_frame (ne_of_not_collinear h1)
  have hcr : inner ℝ (cross a1 (-a2)) (-a3) = inner ℝ (cross a1 a2) a3 := by
    rw [inner_coord, inner_coord]
    simp only [cross_0, cross_1, cross_2, PiLp.neg_apply]
    ring
  have hA' : Orthonormal3 a1 (-a2) (-a3) := by
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hA
    refine ⟨g1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [inner_neg_neg]; exact g2
    · rw [inner_neg_neg]; exact g3
    · rw [inner_neg_right, g4, neg_zero]
    · rw [inner_neg_right, g5, neg_zero]
    · rw [inner_neg_neg]; exact g6
    · rw [hcr]; exact g7
  have hd' : dist (-v) 0 • (-a3) = -v - 0 := by
    rw [dist_zero_right, norm_neg, ← dist_zero_right, smul_neg, hd]
    simp
  obtain ⟨ψ, r1, r2, hr1, hr2, p1, p2, p3, p4⟩ := azim_polar hA hd h1 h2
  obtain ⟨ψ', s1, s2, hs1, hs2, q1, q2, q3, q4⟩ := azim_polar hA' hd' h2' h1'
  simp only [sub_zero, inner_neg_left, inner_neg_right, neg_neg] at p1 p2 p3 p4 q1 q2 q3 q4
  have A1 : ((ψ + azim 0 v u w : ℝ) : Real.Angle) = ((π - ψ' : ℝ) : Real.Angle) :=
    polar_inj hr2 hs1 (by rw [cos_pi_sub]; linarith) (by rw [sin_pi_sub]; linarith)
  have A2 : ((ψ : ℝ) : Real.Angle) =
      ((π - (ψ' + azim 0 (-v) (-w) (-u)) : ℝ) : Real.Angle) :=
    polar_inj hr1 hs2 (by rw [cos_pi_sub]; linarith) (by rw [sin_pi_sub]; linarith)
  have e : ((azim 0 v u w : ℝ) : Real.Angle) = ((azim 0 (-v) (-w) (-u) : ℝ) : Real.Angle) := by
    have e1 : ((ψ + azim 0 v u w : ℝ) : Real.Angle) - ((ψ : ℝ) : Real.Angle) =
        ((π - ψ' : ℝ) : Real.Angle) -
          ((π - (ψ' + azim 0 (-v) (-w) (-u)) : ℝ) : Real.Angle) := by rw [A1, ← A2]
    rw [← Real.Angle.coe_sub, ← Real.Angle.coe_sub] at e1
    convert e1 using 2 <;> ring
  rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub] at e
  obtain ⟨k, hk⟩ := e
  have b1 := azim_nonneg 0 v u w
  have b2 := azim_lt 0 v u w
  have b3 := azim_nonneg 0 (-v) (-w) (-u)
  have b4 := azim_lt 0 (-v) (-w) (-u)
  have hk1 : (-1 : ℝ) < k := by nlinarith [pi_pos]
  have hk2 : (k : ℝ) < 1 := by nlinarith [pi_pos]
  have hk0 : k = 0 := by
    have i1 : -1 < k := by exact_mod_cast hk1
    have i2 : k < 1 := by exact_mod_cast hk2
    omega
  rw [hk0] at hk
  simp at hk
  linarith

/-! ### The reflected fan -/

theorem FAN.mono {x : Space} {V : Set Space} {E E2 : Set (Set Space)} (h : FAN x V E)
    (hsub : E2 ⊆ E) : FAN x V E2 :=
  ⟨(sUnion_subset_sUnion hsub).trans h.1, fun e he => h.2.1 e (hsub he), h.2.2.1, h.2.2.2.1,
    fun e he => h.2.2.2.2.1 e (hsub he), fun e1 e2 h1 h2 =>
      h.2.2.2.2.2 e1 e2 (h1.imp_left fun h => hsub h) (h2.imp_left fun h => hsub h)⟩

section fan
variable {V : Set Space} {E E' : Set (Set Space)}

theorem EE_neg (hE : ∀ a b : Space, {a, b} ∈ E' ↔ {-a, -b} ∈ E) {v w : Space} :
    w ∈ EE (-v) E' ↔ -w ∈ EE v E := by
  show {-v, w} ∈ E' ↔ {v, -w} ∈ E
  rw [hE, neg_neg]

theorem EE_neg_empty (hE : ∀ a b : Space, {a, b} ∈ E' ↔ {-a, -b} ∈ E) {v : Space} :
    EE (-v) E' = ∅ ↔ EE v E = ∅ := by
  constructor
  · intro h
    ext w
    simp only [mem_empty_iff_false, iff_false]
    intro hw
    have : -w ∈ EE (-v) E' := (EE_neg hE).2 (by rwa [neg_neg])
    rw [h] at this
    exact this
  · intro h
    ext w
    simp only [mem_empty_iff_false, iff_false]
    intro hw
    have := (EE_neg hE).1 hw
    rw [h] at this
    exact this

/-- `sigma_fan_neg`: in the reflected fan the edge after `-w` is the reflection of the edge
before `w`. -/
theorem azimCycle_neg (hfan : FAN 0 V E) (hfan' : FAN 0 (negS V) E')
    (hE : ∀ a b : Space, {a, b} ∈ E' ↔ {-a, -b} ∈ E) {v w : Space} (hw : w ∈ EE v E) :
    azimCycle (EE v E) 0 v (-(azimCycle (EE (-v) E') 0 (-v) (-w))) = w := by
  have hW := fan_cyclicAt hfan v
  have hW' := fan_cyclicAt hfan' (-v)
  have hw' : -w ∈ EE (-v) E' := (EE_neg hE).2 (by rwa [neg_neg])
  by_cases hs : EE v E ⊆ {w}
  · have hs' : EE (-v) E' ⊆ {-w} := by
      intro q hq
      have := hs ((EE_neg hE).1 hq)
      exact mem_singleton_iff.2 (by rw [← mem_singleton_iff.1 this, neg_neg])
    rw [azimCycle_of_subset hs', neg_neg, azimCycle_of_subset hs]
  have hs' : ¬ EE (-v) E' ⊆ {-w} := by
    intro h
    apply hs
    intro q hq
    have := h ((EE_neg hE).2 (by rwa [neg_neg]))
    exact mem_singleton_iff.2 (neg_inj.1 (mem_singleton_iff.1 this))
  obtain ⟨c1, c2, c3⟩ := azimCycle_spec hW' hw' hs'
  obtain ⟨c, hcdef⟩ : ∃ c, c = -(azimCycle (EE (-v) E') 0 (-v) (-w)) := ⟨_, rfl⟩
  have hc' : azimCycle (EE (-v) E') 0 (-v) (-w) = -c := by rw [hcdef, neg_neg]
  rw [hc'] at c1 c2 c3
  rw [← hcdef]
  have hc : c ∈ EE v E := by
    have := (EE_neg hE).1 c2
    rwa [neg_neg] at this
  have hcw : c ≠ w := fun e => c1 (by rw [e])
  have hmin : ∀ q ∈ EE v E, q ≠ w → azim 0 v c w ≤ azim 0 v q w := by
    intro q hq hqw
    have := c3 (-q) ((EE_neg hE).2 (by rwa [neg_neg])) (fun e => hqw (neg_inj.1 e))
    rwa [azim_neg, azim_neg] at this
  have hsc : ¬ EE v E ⊆ {c} := fun h => hcw (mem_singleton_iff.1 (h hw)).symm
  obtain ⟨s1, s2, s3⟩ := azimCycle_spec hW hc hsc
  by_contra hsw
  have cc := hW.2.1 c hc
  have cs := hW.2.1 _ s2
  have cw := hW.2.1 w hw
  have A := s3 w hw (Ne.symm hcw)
  have B := hmin _ s2 hsw
  have hpos : azim 0 v c (azimCycle (EE v E) 0 v c) ≠ 0 := fun h0 =>
    s1 (hW.2.2 c hc _ s2 h0).symm
  have n1 := azim_nonneg 0 v c (azimCycle (EE v E) 0 v c)
  have hlt := azim_lt 0 v (azimCycle (EE v E) 0 v c) w
  have hpos' : 0 < azim 0 v c (azimCycle (EE v E) 0 v c) := lt_of_le_of_ne n1 (Ne.symm hpos)
  rcases azim_add cc cs cw with h | h <;> linarith

theorem EE_neg_ncard (hE : ∀ a b : Space, {a, b} ∈ E' ↔ {-a, -b} ∈ E) (v : Space) :
    (EE (-v) E').ncard = (EE v E).ncard := by
  have : EE (-v) E' = Neg.neg '' EE v E := by
    ext w
    rw [EE_neg hE]
    constructor
    · intro h
      exact ⟨-w, h, neg_neg w⟩
    · rintro ⟨y, hy, rfl⟩
      rwa [neg_neg]
  rw [this, ncard_image_of_injective _ neg_injective]

/-- A surrounded node stays surrounded in the reflected fan. -/
theorem surrounded_neg (hfan : FAN 0 V E) (hfan' : FAN 0 (negS V) E')
    (hE : ∀ a b : Space, {a, b} ∈ E' ↔ {-a, -b} ∈ E) {v : Space} (h : surroundedNode V E v) :
    surroundedNode (negS V) E' (-v) := by
  rintro ⟨a, b⟩ hx hx1
  have hx1' : a = -v := hx1
  subst hx1'
  rw [dartOfFan_eq hfan'] at hx
  rcases hx with ho | ⟨h1, h2, h3⟩
  · have ho' : b ∈ EE (-v) E' := ho
    have hw : -b ∈ EE v E := (EE_neg hE).1 ho'
    obtain ⟨w, hwdef⟩ : ∃ w, w = -b := ⟨_, rfl⟩
    have hb : b = -w := by rw [hwdef, neg_neg]
    rw [← hwdef] at hw
    subst hb
    have hc : -(azimCycle (EE (-v) E') 0 (-v) (-w)) ∈ EE v E :=
      (EE_neg hE).1 ((BIJ_AZIM_CYCLE_EE hfan' (-v)).mapsTo ho')
    have hlt := h (v, -(azimCycle (EE (-v) E') 0 (-v) (-w)))
      (by rw [dartOfFan_eq hfan]; exact Or.inl hc) rfl
    have hvc := graph_pair_ne hfan.2.1 hc
    have hvw : -v ≠ -w := fun e => graph_pair_ne hfan.2.1 hw (neg_inj.1 e)
    unfold azimDart azimFan at hlt ⊢
    simp only [setOfEdge_eq hfan] at hlt
    simp only [setOfEdge_eq hfan']
    rw [if_neg hvc] at hlt
    rw [if_neg hvw, EE_neg_ncard hE]
    by_cases hcard : 1 < (EE v E).ncard
    · rw [if_pos hcard, sigmaFan_eq hfan hc, azimCycle_neg hfan hfan' hE hw] at hlt
      rw [if_pos hcard, sigmaFan_eq hfan' ho']
      have e := azim_neg v w (-(azimCycle (EE (-v) E') 0 (-v) (-w)))
      rw [neg_neg] at e
      rw [e]
      exact hlt
    · rw [if_neg hcard] at hlt
      linarith [pi_pos]
  · have h3' : EE v E = ∅ := (EE_neg_empty hE).1 h3
    have hlt := h (v, v) (by
      rw [dartOfFan_eq hfan]
      exact Or.inr ⟨rfl, by have := mem_negS.1 h2; simpa using this, h3'⟩) rfl
    unfold azimDart at hlt
    rw [if_pos rfl] at hlt
    linarith [pi_pos]

end fan

/-! ### The reflection of a contravening packing -/

theorem estd_neg_of {U : Set Space} {e : Set Space} (h : e ∈ ESTD U) :
    Neg.neg '' e ∈ ESTD (negS U) := by
  obtain ⟨v, w, hv, hw, hne, hd, rfl⟩ := h
  exact ⟨-v, -w, mem_negS.2 (by rwa [neg_neg]), mem_negS.2 (by rwa [neg_neg]),
    fun e => hne (neg_inj.1 e), by rwa [dist_neg_neg], by rw [image_pair]⟩

theorem ectc_neg_of {U : Set Space} {e : Set Space} (h : e ∈ ECTC U) :
    Neg.neg '' e ∈ ECTC (negS U) := by
  obtain ⟨v, w, hv, hw, hne, hd, rfl⟩ := h
  exact ⟨-v, -w, mem_negS.2 (by rwa [neg_neg]), mem_negS.2 (by rwa [neg_neg]),
    fun e => hne (neg_inj.1 e), by rwa [dist_neg_neg], by rw [image_pair]⟩

theorem image_neg_neg (e : Set Space) : Neg.neg '' (Neg.neg '' e) = e := by
  rw [image_image]
  simp

theorem estd_neg (V : Set Space) (a b : Space) : {a, b} ∈ ESTD (negS V) ↔ {-a, -b} ∈ ESTD V := by
  constructor
  · intro h
    have := estd_neg_of h
    rwa [negS_negS, image_pair] at this
  · intro h
    have := estd_neg_of h
    rwa [image_pair, neg_neg, neg_neg] at this

theorem ectc_neg (V : Set Space) (a b : Space) : {a, b} ∈ ECTC (negS V) ↔ {-a, -b} ∈ ECTC V := by
  constructor
  · intro h
    have := ectc_neg_of h
    rwa [negS_negS, image_pair] at this
  · intro h
    have := ectc_neg_of h
    rwa [image_pair, neg_neg, neg_neg] at this

theorem ectc_subset_estd (V : Set Space) : ECTC V ⊆ ESTD V := by
  rintro e ⟨v, w, hv, hw, hne, hd, rfl⟩
  exact ⟨v, w, hv, hw, hne, by rw [hd]; unfold h0; norm_num, rfl⟩

/-- `contravening_negative`. -/
theorem contravening_neg {V : Set Space} (h : contravening V) : contravening (negS V) := by
  have F1 := CONTRAVENING_FAN h
  obtain ⟨hP, hV, h12, hmax, hcard, hs1, hs2⟩ := h
  have hP' : Packing (negS V) := by
    intro u hu v hv hne
    have := hP (-u) (mem_negS.1 hu) (-v) (mem_negS.1 hv) (fun e => hne (neg_inj.1 e))
    rwa [dist_neg_neg] at this
  have hV' : negS V ⊆ ballAnnulus := by
    intro x hx
    have := hV (mem_negS.1 hx)
    simp only [ballAnnulus, mem_diff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right,
      norm_neg] at this ⊢
    exact this
  have hL : scriptL (negS V) = scriptL V := by
    unfold scriptL negS
    rw [finsum_mem_image neg_injective.injOn]
    simp only [norm_neg]
  have hc : (negS V).ncard = V.ncard := ncard_image_of_injective _ neg_injective
  have hne' : (negS V).Nonempty := by
    refine nonempty_of_ncard_ne_zero ?_
    rw [hc]
    rcases hcard with h | h | h <;> rw [h] <;> norm_num
  have F1' := CKQOWSA hV' hP' hne'
  have F2 := F1.mono (ectc_subset_estd V)
  have F2' := F1'.mono (ectc_subset_estd (negS V))
  refine ⟨hP', hV', by rw [hL]; exact h12, fun W hW => by rw [hL]; exact hmax W hW,
    by rw [hc]; exact hcard, ?_, ?_⟩
  · intro x hx
    have := surrounded_neg F1 F1' (estd_neg V) (hs1 (-x) (mem_negS.1 hx))
    rwa [neg_neg] at this
  · intro x hx
    rcases hs2 (-x) (mem_negS.1 hx) with h | h
    · left
      have := surrounded_neg F2 F2' (ectc_neg V) h
      rwa [neg_neg] at this
    · right
      rwa [norm_neg] at h

/-! ### Opposite hypermaps -/

namespace Hypermap
variable {α : Type*} {β : Type*}

theorem Permutes.bijOn' {p : α → α} {D : Set α} (hp : Permutes p D) : BijOn p D D := by
  refine ⟨fun x hx => hp.mem hx, hp.2.1.injOn, fun y hy => ?_⟩
  obtain ⟨x, rfl⟩ := hp.2.2 y
  have hx : x ∈ D := by
    by_contra hx
    rw [hp.1 x hx] at hy
    exact hx hy
  exact ⟨x, hx, rfl⟩

/-- `iso_opposite`. -/
theorem iso_opposite [Nonempty α] [Nonempty β] {H : Hypermap α} {K : Hypermap β}
    (h : H.Iso K) : H.opposite.Iso K.opposite := by
  obtain ⟨θ, hb, c⟩ := h
  obtain ⟨od1, oe1, -, of1⟩ := H.opposite_elms
  obtain ⟨od2, oe2, -, of2⟩ := K.opposite_elms
  refine Iso.of_edge_face (θ := θ) (by rw [od1, od2]; exact hb) ?_ ?_
  · intro x hx
    rw [od1] at hx
    rw [oe1, oe2, comp_apply, comp_apply, (c x hx).2.1, (c _ (H.node_permutes.mem hx)).2.2]
  · intro x hx
    rw [od1] at hx
    obtain ⟨y, hy, rfl⟩ := (Permutes.bijOn' H.face_permutes).surjOn hx
    rw [of1, of2, leftInverse_invFun H.face_permutes.2.1 y, ← (c y hy).2.2,
      leftInverse_invFun K.face_permutes.2.1 (θ y)]

/-- A hypermap `K` is isomorphic to the opposite of `H` if a bijection `ν` of the darts commutes
with the edge maps, which are involutions, and takes the node map of `K` to the inverse of the
node map of `H`.  The isomorphism is `ν ∘ node_map K`. -/
theorem iso_opposite_of [Nonempty α] {H : Hypermap α} {K : Hypermap β} (ν : β → α)
    (hν : BijOn ν K.dart H.dart) (he : ∀ d ∈ K.dart, H.edgeMap (ν d) = ν (K.edgeMap d))
    (hn : ∀ d ∈ K.dart, H.nodeMap (ν (K.nodeMap d)) = ν d)
    (hHe : ∀ d, H.edgeMap (H.edgeMap d) = d) (hKe : ∀ d, K.edgeMap (K.edgeMap d) = d) :
    K.Iso H.opposite := by
  obtain ⟨od, oe, -, of'⟩ := H.opposite_elms
  have nfH : ∀ w, H.nodeMap (H.faceMap w) = H.edgeMap w := by
    intro w
    have := congrArg H.edgeMap (congrFun H.comp_eq w)
    simp only [comp_apply, id] at this
    rw [hHe] at this
    exact this
  have nfK : ∀ w, K.nodeMap (K.faceMap w) = K.edgeMap w := by
    intro w
    have := congrArg K.edgeMap (congrFun K.comp_eq w)
    simp only [comp_apply, id] at this
    rw [hKe] at this
    exact this
  have hb : BijOn (fun d => ν (K.nodeMap d)) K.dart H.opposite.dart := by
    rw [od]
    exact hν.comp (Permutes.bijOn' K.node_permutes)
  refine Iso.of_edge_face hb ?_ ?_
  · intro d hd
    show H.opposite.edgeMap (ν (K.nodeMap d)) = ν (K.nodeMap (K.edgeMap d))
    rw [oe, comp_apply, hn d hd]
    apply H.node_permutes.2.1
    rw [nfH, he d hd, hn _ (K.edge_permutes.mem hd)]
  · intro d hd
    show H.opposite.faceMap (ν (K.nodeMap d)) = ν (K.nodeMap (K.faceMap d))
    have key : H.faceMap (H.edgeMap (ν d)) = ν (K.nodeMap d) := by
      apply H.node_permutes.2.1
      rw [nfH, hHe, hn d hd]
    rw [of', nfK, ← he d hd, ← key]
    exact leftInverse_invFun H.face_permutes.2.1 _

end Hypermap

/-! ### The hypermap of the reflected packing -/

theorem darts_neg {V : Set Space} {E E' : Set (Set Space)}
    (hE : ∀ a b : Space, {a, b} ∈ E' ↔ {-a, -b} ∈ E) (p : Space × Space) :
    p ∈ dartsOfHyp E' (negS V) ↔ (-p.1, -p.2) ∈ dartsOfHyp E V := by
  obtain ⟨a, b⟩ := p
  have h0 : EE a E' = ∅ ↔ EE (-a) E = ∅ := by
    have := EE_neg_empty hE (v := -a)
    rwa [neg_neg] at this
  constructor
  · rintro (ho | ⟨h1, h2, h3⟩)
    · exact Or.inl ((hE a b).1 ho)
    · exact Or.inr ⟨congrArg Neg.neg h1, mem_negS.1 h2, h0.1 h3⟩
  · rintro (ho | ⟨h1, h2, h3⟩)
    · exact Or.inl ((hE a b).2 ho)
    · exact Or.inr ⟨neg_inj.1 h1, mem_negS.2 h2, h0.2 h3⟩

/-- `hypermap_of_fan_neg`: the hypermap of the reflected packing is isomorphic to the opposite of
the hypermap of the packing. -/
theorem hypermap_of_fan_neg {V : Set Space} (h : contravening V) :
    (hypermapOfFan (negS V) (ESTD (negS V))).Iso (hypermapOfFan V (ESTD V)).opposite := by
  have F := CONTRAVENING_FAN h
  have F' := CONTRAVENING_FAN (contravening_neg h)
  have hE := estd_neg V
  obtain ⟨d1, e1, n1, -⟩ := fan_elms F
  obtain ⟨d2, e2, n2, -⟩ := fan_elms F'
  have dn := darts_neg (V := V) hE
  refine Hypermap.iso_opposite_of (fun p : Space × Space => (-p.1, -p.2)) ?_ ?_ ?_ ?_ ?_
  · rw [d1, d2]
    refine ⟨fun p hp => (dn p).1 hp, ?_, ?_⟩
    · intro p _ q _ hpq
      simp only [Prod.mk.injEq, neg_inj] at hpq
      exact Prod.ext hpq.1 hpq.2
    · intro p hp
      refine ⟨(-p.1, -p.2), (dn _).2 ?_, ?_⟩
      · simpa using hp
      · simp
  · intro d hd
    rw [d2] at hd
    rw [e1, e2]
    unfold eeOfHyp
    rw [if_pos hd, if_pos ((dn d).1 hd)]
  · intro d hd
    rw [d2] at hd
    rw [n1, n2]
    obtain ⟨a, b⟩ := d
    have hnd : nnOfHyp 0 (negS V) (ESTD (negS V)) (a, b) ∈ dartsOfHyp (ESTD (negS V)) (negS V) := by
      have := (hypermapOfFan (negS V) (ESTD (negS V))).node_permutes.mem
        (show (a, b) ∈ (hypermapOfFan (negS V) (ESTD (negS V))).dart by rw [d2]; exact hd)
      rwa [n2, d2] at this
    have hnd' := (dn _).1 hnd
    have e0 : nnOfHyp 0 (negS V) (ESTD (negS V)) (a, b) =
        (a, azimCycle (EE a (ESTD (negS V))) 0 a b) := by
      unfold nnOfHyp
      rw [if_pos hd]
    rw [e0] at hnd' ⊢
    unfold nnOfHyp
    rw [if_pos hnd']
    show (-a, azimCycle (EE (-a) (ESTD V)) 0 (-a)
      (-(azimCycle (EE a (ESTD (negS V))) 0 a b))) = (-a, -b)
    rcases hd with ho | ⟨h1, -, h3⟩
    · have hw : -b ∈ EE (-a) (ESTD V) := (hE a b).1 ho
      have := azimCycle_neg F F' hE hw
      rw [neg_neg, neg_neg] at this
      rw [this]
    · have h1' : a = b := h1
      subst h1'
      have h3' : EE a (ESTD (negS V)) = ∅ := h3
      have h4 : EE (-a) (ESTD V) = ∅ := by
        have := EE_neg_empty hE (v := -a)
        rw [neg_neg] at this
        exact this.1 h3'
      rw [azimCycle_of_subset (W := EE a (ESTD (negS V))) (by rw [h3']; exact empty_subset _),
        azimCycle_of_subset (W := EE (-a) (ESTD V)) (by rw [h4]; exact empty_subset _)]
  · intro d
    rw [e1]
    exact ee_ee d
  · intro d
    rw [e2]
    exact ee_ee d

/-- `ASFUTBF`. -/
theorem ASFUTBF {α : Type*} (H : Hypermap α)
    (h : ∃ V', contravening V' ∧ (hypermapOfFan V' (ESTD V')).opposite.Iso H) :
    ∃ V, contravening V ∧ (hypermapOfFan V (ESTD V)).Iso H := by
  obtain ⟨V', hc, hi⟩ := h
  exact ⟨negS V', contravening_neg hc, (hypermap_of_fan_neg hc).trans hi⟩

end Kepler.Sample
