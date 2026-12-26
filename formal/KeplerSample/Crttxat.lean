/-
Sample port: Flyspeck's `CRTTXAT` (`tame/CRTTXAT.hl`), which is `tame_9a` for the hypermap of the
standard fan of a contravening packing: every face has at least 3 and at most 6 darts.

* `mu_lune`: the part of the unit ball where `a · y > 0` and `b · y < 0` has volume
  `2/3 arcV 0 a b`;
* `perimeter_bound`: the arcs of the darts of a face of a fully surrounded fan add up to at most
  `2 π` (Flyspeck's `fully_surrounded_perimeter_bound`).  The proof is not Flyspeck's: the lunes
  of the darts of a face are pairwise disjoint, by the convexity of the face and Cramer's rule;
* `arc_lower`: a lower bound of the arc of a dart, linear in `lmfun` of its two nodes;
* `sum_lmfun_inj`: the sum of `lmfun` over the nodes of a face (`CRTTXAT_lemma1`);
* `CRTTXAT`, and `tame_of_gaps3`: `MQMSMAB` from the three parts that are proved in later files.
-/
import KeplerSample.Mqmsmab

namespace Kepler.Sample
open Set Function Real MeasureTheory Metric

variable {V : Set Space} {E : Set (Set Space)}

local macro "tr" : tactic =>
  `(tactic| (simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]; ring))

/-! ### The volume of a lune -/

theorem frame_of_two {a1 a2 : Space} (h11 : inner ℝ a1 a1 = 1) (h22 : inner ℝ a2 a2 = 1)
    (h12 : inner ℝ a1 a2 = 0) : Orthonormal3 a1 a2 (cross a1 a2) := by
  have h21 : inner ℝ a2 a1 = 0 := by rw [real_inner_comm]; exact h12
  have hcc : inner ℝ (cross a1 a2) (cross a1 a2) = 1 := by
    rw [inner_cross_cross, h11, h22, h12, h21]; norm_num
  refine ⟨h11, h22, hcc, h12, ?_, ?_, ?_⟩
  · simp only [inner_coord, cross_0, cross_1, cross_2]; ring
  · simp only [inner_coord, cross_0, cross_1, cross_2]; ring
  · rw [hcc]; norm_num

theorem mu_lune_unit {u w : Space} (hu : inner ℝ u u = 1) (hw : inner ℝ w w = 1) {A : ℝ}
    (hA0 : 0 < A) (hAπ : A < π) (hc : inner ℝ u w = cos A) :
    mu {y | 0 < inner ℝ y u ∧ inner ℝ y w < 0} = 2 / 3 * A := by
  have hs : 0 < sin A := sin_pos_of_pos_of_lt_pi hA0 hAπ
  have hcs := sin_sq_add_cos_sq A
  have hwu : inner ℝ w u = cos A := by rw [real_inner_comm]; exact hc
  have key : inner ℝ (cos A • u - w) (cos A • u - w) = sin A ^ 2 := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hu,
      hw, hc, hwu]
    linear_combination (-1 : ℝ) * hcs
  have key2 : inner ℝ (cos A • u - w) u = 0 := by
    simp only [inner_sub_left, real_inner_smul_left, hu, hwu]; ring
  obtain ⟨a1, ha1⟩ : ∃ a1 : Space, a1 = (sin A)⁻¹ • (cos A • u - w) := ⟨_, rfl⟩
  have h11 : inner ℝ a1 a1 = 1 := by
    rw [ha1, real_inner_smul_left, real_inner_smul_right, key]
    field_simp
  have h12 : inner ℝ a1 u = 0 := by
    rw [ha1, real_inner_smul_left, key2, mul_zero]
  obtain ⟨L, hL⟩ := frame_iso (frame_of_two h11 hu h12)
  have hset : {y | 0 < inner ℝ y u ∧ inner ℝ y w < 0} = L ⁻¹' stdLune A := by
    ext y
    obtain ⟨l0, l1, -⟩ := hL y
    have e : (L y) 0 * sin A - (L y) 1 * cos A = -inner ℝ y w := by
      rw [l0, l1, ha1, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
        mul_comm (sin A)⁻¹, mul_assoc, inv_mul_cancel₀ hs.ne']
      ring
    show (0 < inner ℝ y u ∧ inner ℝ y w < 0) ↔
      (0 < (L y) 1 ∧ 0 < (L y) 0 * sin A - (L y) 1 * cos A)
    rw [e, l1]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
  rw [hset, mu_iso L (measurableSet_stdLune _), mu_stdLune hA0 hAπ.le]

/-- The volume of a lune, as an arc. -/
theorem mu_lune {a b : Space} (h : cross a b ≠ 0) :
    mu {y | 0 < inner ℝ a y ∧ inner ℝ b y < 0} = 2 / 3 * arcV 0 a b := by
  have hLag : 0 < ‖a‖ ^ 2 * ‖b‖ ^ 2 - inner ℝ a b * inner ℝ b a := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← inner_cross_cross,
      real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.2 h) 2
  rw [real_inner_comm a b] at hLag
  have hna : 0 < ‖a‖ := by
    rcases (norm_nonneg a).eq_or_lt with h0 | h0
    · rw [← h0] at hLag; nlinarith [mul_self_nonneg (inner ℝ a b)]
    · exact h0
  have hnb : 0 < ‖b‖ := by
    rcases (norm_nonneg b).eq_or_lt with h0 | h0
    · rw [← h0] at hLag; nlinarith [mul_self_nonneg (inner ℝ a b)]
    · exact h0
  have hP : 0 < ‖a‖ * ‖b‖ := mul_pos hna hnb
  have habs : -(‖a‖ * ‖b‖) < inner ℝ a b ∧ inner ℝ a b < ‖a‖ * ‖b‖ :=
    abs_lt_of_sq_lt_sq' (by nlinarith) hP.le
  have hc1 : inner ℝ a b / (‖a‖ * ‖b‖) < 1 := (div_lt_one hP).2 habs.2
  have hc2 : -1 < inner ℝ a b / (‖a‖ * ‖b‖) := by
    rw [lt_div_iff₀ hP]; linarith [habs.1]
  have hA0 := arccos_pos.2 hc1
  have hAπ := arccos_lt_pi.2 hc2
  have hia := inv_pos.2 hna
  have hib := inv_pos.2 hnb
  have hu : inner ℝ (‖a‖⁻¹ • a) (‖a‖⁻¹ • a) = 1 := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have hw : inner ℝ (‖b‖⁻¹ • b) (‖b‖⁻¹ • b) = 1 := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have hc : inner ℝ (‖a‖⁻¹ • a) (‖b‖⁻¹ • b) = cos (arccos (inner ℝ a b / (‖a‖ * ‖b‖))) := by
    rw [cos_arccos hc2.le hc1.le, real_inner_smul_left, real_inner_smul_right]
    field_simp
  have hset : {y | 0 < inner ℝ a y ∧ inner ℝ b y < 0} =
      {y | 0 < inner ℝ y (‖a‖⁻¹ • a) ∧ inner ℝ y (‖b‖⁻¹ • b) < 0} := by
    ext y
    show (0 < inner ℝ a y ∧ inner ℝ b y < 0) ↔
      (0 < inner ℝ y (‖a‖⁻¹ • a) ∧ inner ℝ y (‖b‖⁻¹ • b) < 0)
    rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm a y, real_inner_comm b y]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨mul_pos hia h1, mul_neg_of_pos_of_neg hib h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(pos_iff_pos_of_mul_pos h1).1 hia, neg_of_mul_neg_right h2 hib.le⟩
  rw [hset, mu_lune_unit hu hw hA0 hAπ hc]
  unfold arcV
  simp only [sub_zero]

/-! ### The perimeter of a face -/

/-- Cramer's rule for four vectors, paired with a fifth. -/
theorem cramer4 (a b c d y : Space) :
    triple c d b * inner ℝ a y - triple c d a * inner ℝ b y + triple a b d * inner ℝ c y -
      triple a b c * inner ℝ d y = 0 := by tr

theorem cross_ne_of_triple {a b c : Space} (h : triple c a b ≠ 0) : cross a b ≠ 0 := by
  intro h0
  apply h
  unfold triple
  rw [h0, inner_zero_left]

/-- The lune of a dart, in the unit ball. -/
noncomputable def luneB (p : Space × Space) : Set Space :=
  {y | 0 < inner ℝ p.1 y ∧ inner ℝ p.2 y < 0} ∩ ball 0 1

theorem measurableSet_luneB (p : Space × Space) : MeasurableSet (luneB p) :=
  (((isOpen_lt continuous_const (by fun_prop)).and
    (isOpen_lt (by fun_prop) continuous_const)).measurableSet).inter measurableSet_ball

theorem orbit_mem_symm (hfan : FAN 0 V E) {d0 p q : Space × Space} (hd0 : d0 ∈ dartsOfHyp E V)
    (hp : p ∈ orbitMap (ffOfHyp 0 V E) d0) (hq : q ∈ orbitMap (ffOfHyp 0 V E) d0) :
    q ∈ orbitMap (ffOfHyp 0 V E) p := by
  obtain ⟨hfinD, -, -, hperm, -⟩ := HYP_is_hypermap (x := 0) hfan
  rw [orbitMap_eq_of_mem hfinD hperm hd0 hp]; exact hq

theorem orbit_ff (hfan : FAN 0 V E) {d0 p : Space × Space} (hd0 : d0 ∈ dartsOfHyp E V)
    (hp : p ∈ orbitMap (ffOfHyp 0 V E) d0) :
    ffOfHyp 0 V E p ∈ orbitMap (ffOfHyp 0 V E) d0 := by
  obtain ⟨hfinD, -, -, hperm, -⟩ := HYP_is_hypermap (x := 0) hfan
  rw [← orbitMap_eq_of_mem hfinD hperm hd0 hp]; exact ⟨1, Nat.zero_le _, rfl⟩

/-- The lunes of two darts of a face are disjoint. -/
theorem lune_disjoint (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {d0 p q : Space × Space}
    (hd0 : d0 ∈ dartsOfHyp E V) (hp : p ∈ orbitMap (ffOfHyp 0 V E) d0)
    (hq : q ∈ orbitMap (ffOfHyp 0 V E) d0) (hne : p ≠ q) : Disjoint (luneB p) (luneB q) := by
  obtain ⟨hfinD, -, -, hperm, -⟩ := HYP_is_hypermap (x := 0) hfan
  have hpD := orbit_subset hperm hd0 hp
  have hqD := orbit_subset hperm hd0 hq
  rw [Set.disjoint_left]
  rintro y ⟨⟨hpa, hpb⟩, -⟩ ⟨⟨hqc, hqd⟩, -⟩
  by_cases h2 : q = ffOfHyp 0 V E p
  · have h3 := ff_fst hpD
    rw [← h2] at h3
    rw [h3] at hqc
    linarith
  by_cases h3 : p = ffOfHyp 0 V E q
  · have h4 := ff_fst hqD
    rw [← h3] at h4
    rw [h4] at hpa
    linarith
  have T1 := face_convex hfan hfs (p := p) (q := q) hpD (orbit_mem_symm hfan hd0 hp hq)
    (Ne.symm hne) h2
  have T3 := face_convex hfan hfs (p := q) (q := p) hqD (orbit_mem_symm hfan hd0 hq hp) hne h3
  have T2 := face_convex_le hfan hfs (r := p) (p := ffOfHyp 0 V E q) hpD
    (orbit_mem_symm hfan hd0 hp (orbit_ff hfan hd0 hq))
  rw [ff_fst hqD] at T2
  have T4 := face_convex_le hfan hfs (r := q) (p := ffOfHyp 0 V E p) hqD
    (orbit_mem_symm hfan hd0 hq (orbit_ff hfan hd0 hp))
  rw [ff_fst hpD] at T4
  have hc := cramer4 p.1 p.2 q.1 q.2 y
  nlinarith [mul_nonneg T4 hpa.le, mul_pos T3 (neg_pos.2 hpb), mul_nonneg T2 hqc.le,
    mul_pos T1 (neg_pos.2 hqd)]

/-- `fully_surrounded_perimeter_bound`: the perimeter of a face is at most `2 π`. -/
theorem perimeter_bound (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {d0 : Space × Space}
    (hd0 : d0 ∈ dartsOfHyp E V) :
    ∑ᶠ p ∈ orbitMap (ffOfHyp 0 V E) d0, arcV 0 p.1 p.2 ≤ 2 * π := by
  obtain ⟨hfinD, -, -, hperm, -⟩ := HYP_is_hypermap (x := 0) hfan
  have hsub := orbit_subset hperm hd0
  have hfin : (orbitMap (ffOfHyp 0 V E) d0).Finite := hfinD.subset hsub
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  have hval : ∀ p ∈ hfin.toFinset, arcV 0 p.1 p.2 = 3 / 2 * (volume (luneB p)).toReal := by
    intro p hp
    have hp' := (Finite.mem_toFinset hfin).1 hp
    obtain ⟨c, -, -, hT, -⟩ := face_step hfan hfs (a := p.1) (b := p.2) (hsub hp')
    have hcr : cross p.1 p.2 ≠ 0 := cross_ne_of_triple (c := c) (by rw [← triple_rot]; exact hT.ne')
    have := mu_lune hcr
    unfold mu at this
    show _ = 3 / 2 * (volume ({y | 0 < inner ℝ p.1 y ∧ inner ℝ p.2 y < 0} ∩ ball 0 1)).toReal
    rw [this]; ring
  have hdisj : (↑hfin.toFinset : Set (Space × Space)).PairwiseDisjoint luneB := by
    intro p hp q hq hne
    exact lune_disjoint hfan hfs hd0 ((Finite.mem_toFinset hfin).1 hp)
      ((Finite.mem_toFinset hfin).1 hq) hne
  have hsum : ∑ p ∈ hfin.toFinset, (volume (luneB p)).toReal =
      (volume (⋃ p ∈ hfin.toFinset, luneB p)).toReal := by
    rw [measure_biUnion_finset hdisj (fun p _ => measurableSet_luneB p),
      ENNReal.toReal_sum (fun p _ => by unfold luneB; exact mu_ne_top _)]
  have hle : (volume (⋃ p ∈ hfin.toFinset, luneB p)).toReal ≤ mu univ := by
    unfold mu
    rw [univ_inter]
    apply ENNReal.toReal_mono measure_ball_lt_top.ne
    apply measure_mono
    intro y hy
    simp only [mem_iUnion] at hy
    obtain ⟨p, -, hy⟩ := hy
    exact hy.2
  rw [mu_univ] at hle
  rw [Finset.sum_congr rfl hval, ← Finset.mul_sum, hsum]
  linarith

/-! ### A lower bound of an arc -/

theorem cos_chord {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1) {cx cy : ℝ}
    (hcx : cx ≤ cos x) (hcy : cy ≤ cos y) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * cy + t * cx ≤ cos ((1 - t) * y + t * x) := by
  have h3 := pi_gt_three
  have h := strictConcaveOn_cos_Icc.concaveOn.2 (x := y) (y := x)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (sub_nonneg.2 ht1) ht0 (by ring)
  simp only [smul_eq_mul] at h
  nlinarith [mul_le_mul_of_nonneg_left hcy (sub_nonneg.2 ht1), mul_le_mul_of_nonneg_left hcx ht0]

theorem cos962 : (1 / 2 : ℝ) ≤ cos (962 / 1000) :=
  le_trans (by norm_num) (cos_lower6 (x := 962 / 1000) (by norm_num))

theorem cos889 : (63 / 100 : ℝ) ≤ cos (889 / 1000) :=
  le_trans (by norm_num) (cos_lower6 (x := 889 / 1000) (by norm_num))

theorem cos816 : (2719 / 3969 : ℝ) ≤ cos (816 / 1000) :=
  le_trans (by norm_num) (cos_lower6 (x := 816 / 1000) (by norm_num))

theorem x_le {α β x m c : ℝ} (hab : 0 < α * β) (hm : m ≤ α * β) (hc : 0 ≤ 1 + c)
    (h1 : (α + β) ^ 2 - 4 ≤ 2 * m * (1 + c)) (hx : 2 * (α * β) * x ≤ α ^ 2 + β ^ 2 - 4) :
    x ≤ c := by
  have h2 := mul_le_mul_of_nonneg_right hm hc
  have h3 : 2 * (α * β) * x ≤ 2 * (α * β) * c := by nlinarith
  exact le_of_mul_le_mul_left h3 (by positivity)

/-- The inequality behind `arc_lemma3`, `arc_lemma4` and `arc_lemma5` of Flyspeck. -/
theorem arc_core {α β x : ℝ} (hα : 2 ≤ α) (hα' : α ≤ 252 / 100) (hβ : 2 ≤ β)
    (hβ' : β ≤ 252 / 100) (hx : 2 * (α * β) * x ≤ α ^ 2 + β ^ 2 - 4) :
    x ≤ cos (816 / 1000 +
      73 / 1000 * ((252 / 100 - α) / (52 / 100) + (252 / 100 - β) / (52 / 100))) := by
  have hab : 0 < α * β := by positivity
  rcases le_total (α + β) (452 / 100) with hs | hs
  · have hch := cos_chord (x := 889 / 1000) (y := 962 / 1000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) cos889 cos962 (t := (α + β - 4) / (52 / 100))
      (div_nonneg (by linarith) (by norm_num)) ((div_le_one (by norm_num)).2 (by linarith))
    rw [show (1 - (α + β - 4) / (52 / 100)) * (962 / 1000) +
        (α + β - 4) / (52 / 100) * (889 / 1000) = 816 / 1000 +
        73 / 1000 * ((252 / 100 - α) / (52 / 100) + (252 / 100 - β) / (52 / 100)) by ring]
      at hch
    refine le_trans ?_ hch
    have m1 := mul_nonneg (sub_nonneg.2 hα) (sub_nonneg.2 hβ)
    refine x_le hab (m := 2 * (α + β) - 4) (by nlinarith) (by nlinarith) ?_ hx
    have m2 := mul_nonneg (sub_nonneg.2 hs) (show (0 : ℝ) ≤ α + β - 4 by linarith)
    nlinarith
  · have hch := cos_chord (x := 889 / 1000) (y := 816 / 1000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) cos889 cos816 (t := (504 / 100 - (α + β)) / (52 / 100))
      (div_nonneg (by linarith) (by norm_num)) ((div_le_one (by norm_num)).2 (by linarith))
    rw [show (1 - (504 / 100 - (α + β)) / (52 / 100)) * (816 / 1000) +
        (504 / 100 - (α + β)) / (52 / 100) * (889 / 1000) = 816 / 1000 +
        73 / 1000 * ((252 / 100 - α) / (52 / 100) + (252 / 100 - β) / (52 / 100)) by ring]
      at hch
    refine le_trans ?_ hch
    have m1 := mul_nonneg (sub_nonneg.2 hα') (sub_nonneg.2 hβ')
    refine x_le hab (m := 252 / 100 * (α + β) - 252 / 100 * (252 / 100)) (by nlinarith)
      (by nlinarith) ?_ hx
    have m2 := mul_nonneg (sub_nonneg.2 hs) (show (0 : ℝ) ≤ 504 / 100 - (α + β) by linarith)
    nlinarith

/-- A lower bound of the arc of two points of the annulus at distance at least 2. -/
theorem arc_lower {a b : Space} (ha : 2 ≤ ‖a‖) (ha' : ‖a‖ ≤ 252 / 100) (hb : 2 ≤ ‖b‖)
    (hb' : ‖b‖ ≤ 252 / 100) (hd : 2 ≤ dist a b) :
    816 / 1000 + 73 / 1000 * ((252 / 100 - ‖a‖) / (52 / 100) + (252 / 100 - ‖b‖) / (52 / 100)) ≤
      arcV 0 a b := by
  have hP : 0 < ‖a‖ * ‖b‖ := by positivity
  have e : ‖a‖ * ‖b‖ * (inner ℝ a b / (‖a‖ * ‖b‖)) = inner ℝ a b := by field_simp
  have hn := norm_sub_sq_real a b
  have hd2 : 4 ≤ ‖a - b‖ ^ 2 := by rw [dist_eq_norm] at hd; nlinarith
  have hx : 2 * (‖a‖ * ‖b‖) * (inner ℝ a b / (‖a‖ * ‖b‖)) ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 - 4 := by
    rw [mul_assoc, e]; linarith
  have h := arc_core ha ha' hb hb' hx
  have e2 : 816 / 1000 + 73 / 1000 * ((252 / 100 - ‖a‖) / (52 / 100) +
      (252 / 100 - ‖b‖) / (52 / 100)) = 816 / 1000 + 73 / 520 * (504 / 100 - ‖a‖ - ‖b‖) := by
    ring
  have h3 := pi_gt_three
  unfold arcV
  simp only [sub_zero]
  rw [← arccos_cos (x := 816 / 1000 + 73 / 1000 * ((252 / 100 - ‖a‖) / (52 / 100) +
    (252 / 100 - ‖b‖) / (52 / 100))) (by rw [e2]; linarith) (by rw [e2]; linarith)]
  exact arccos_le_arccos h

/-! ### The sum of `lmfun` over the nodes of a face -/

theorem annulus_norm {v : Space} (hv : v ∈ ballAnnulus) : 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 252 / 100 := by
  unfold ballAnnulus at hv
  obtain ⟨h1, h2⟩ := hv
  rw [mem_closedBall, dist_zero_right] at h1
  rw [mem_ball, dist_zero_right, not_lt] at h2
  exact ⟨h2, by norm_num at h1 ⊢; linarith⟩

theorem lmfun_annulus {r : ℝ} (h2 : r ≤ 252 / 100) :
    lmfun (r / 2) = (252 / 100 - r) / (52 / 100) := by
  unfold lmfun h0
  rw [if_pos (by norm_num; linarith)]
  rw [div_eq_div_iff (by norm_num) (by norm_num)]
  norm_num
  ring

theorem scriptL_part (hVfin : V.Finite) (hV : V ⊆ ballAnnulus) {S : Set Space} (hS : S ⊆ V) :
    scriptL V - ((V.ncard : ℝ) - S.ncard) ≤ ∑ᶠ v ∈ S, lmfun (‖v‖ / 2) := by
  have hSfin := hVfin.subset hS
  have hDfin : (V \ S).Finite := hVfin.diff
  have hsplit : scriptL V = ∑ᶠ v ∈ S, lmfun (‖v‖ / 2) + ∑ᶠ v ∈ V \ S, lmfun (‖v‖ / 2) := by
    unfold scriptL
    rw [← finsum_mem_union disjoint_sdiff_right hSfin hDfin, union_diff_cancel hS]
  have hrest : ∑ᶠ v ∈ V \ S, lmfun (‖v‖ / 2) ≤ ((V \ S).ncard : ℝ) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hDfin, ncard_eq_toFinset_card _ hDfin]
    have := Finset.sum_le_card_nsmul hDfin.toFinset (fun v => lmfun (‖v‖ / 2)) 1 (fun v hv => by
      obtain ⟨a1, a2⟩ := annulus_norm (hV ((Finite.mem_toFinset hDfin).1 hv).1)
      rw [lmfun_annulus a2, div_le_one (by norm_num)]
      linarith)
    simpa using this
  have hcard : ((V \ S).ncard : ℝ) + S.ncard = V.ncard := by
    exact_mod_cast ncard_diff_add_ncard_of_subset hS hVfin
  linarith

/-- `CRTTXAT_lemma1`. -/
theorem sum_lmfun_inj (h : contravening V) {f : Set (Space × Space)} (g : Space × Space → Space)
    (hg : InjOn g f) (hgV : ∀ p ∈ f, g p ∈ V) :
    12 + (f.ncard : ℝ) - V.ncard ≤ ∑ᶠ p ∈ f, lmfun (‖g p‖ / 2) := by
  have hVfin : V.Finite :=
    finite_of_ncard_ne_zero (by rcases h.2.2.2.2.1 with e | e | e <;> rw [e] <;> norm_num)
  have := scriptL_part hVfin h.2.1 (S := g '' f) (by rintro _ ⟨p, hp, rfl⟩; exact hgV p hp)
  rw [finsum_mem_image hg, hg.ncard_image] at this
  linarith [h.2.2.1]

/-! ### The darts of a face -/

theorem face_fst_injOn (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {d0 : Space × Space}
    (hd0 : d0 ∈ dartsOfHyp E V) : InjOn Prod.fst (orbitMap (ffOfHyp 0 V E) d0) := by
  obtain ⟨hfinD, -, -, hperm, -⟩ := HYP_is_hypermap (x := 0) hfan
  intro p hp q hq hpq
  have hpq' : p.1 = q.1 := hpq
  by_contra hne
  have hpD := orbit_subset hperm hd0 hp
  by_cases h2 : q = ffOfHyp 0 V E p
  · have h3 := ff_fst hpD
    rw [← h2, ← hpq'] at h3
    exact (dart_edge hfan hfs (v := p.1) (u := p.2) hpD).2.2.2.2.2 h3
  · have h3 := face_convex hfan hfs (p := p) (q := q) hpD (orbit_mem_symm hfan hd0 hp hq)
      (fun h => hne h.symm) h2
    rw [← hpq', show triple p.1 p.2 p.1 = 0 by tr] at h3
    exact lt_irrefl _ h3

theorem face_snd_injOn (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {d0 : Space × Space}
    (hd0 : d0 ∈ dartsOfHyp E V) : InjOn Prod.snd (orbitMap (ffOfHyp 0 V E) d0) := by
  obtain ⟨hfinD, -, -, hperm, -⟩ := HYP_is_hypermap (x := 0) hfan
  intro p hp q hq hpq
  have hpq' : p.2 = q.2 := hpq
  have e : (ffOfHyp 0 V E p).1 = (ffOfHyp 0 V E q).1 := by
    rw [ff_fst (orbit_subset hperm hd0 hp), ff_fst (orbit_subset hperm hd0 hq)]; exact hpq'
  exact hperm.2.1 (face_fst_injOn hfan hfs hd0 (orbit_ff hfan hd0 hp) (orbit_ff hfan hd0 hq) e)

/-- `CONTRAVENING_IMP_CARD_FACE_GE_3`, for a fully surrounded fan. -/
theorem face_card_ge (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {d0 : Space × Space}
    (hd0 : d0 ∈ dartsOfHyp E V) : 3 ≤ (orbitMap (ffOfHyp 0 V E) d0).ncard := by
  obtain ⟨hfinD, -, -, hperm, -⟩ := HYP_is_hypermap (x := 0) hfan
  have hfin : (orbitMap (ffOfHyp 0 V E) d0).Finite := hfinD.subset (orbit_subset hperm hd0)
  obtain ⟨v, K, hC, hpair, hper, hinj⟩ := exists_chain hfan hfs hd0
  have hK := chain_K hfan hC
  have hsub : (fun i => (ffOfHyp 0 V E)^[i] d0) '' (↑(Finset.range 3) : Set ℕ) ⊆
      orbitMap (ffOfHyp 0 V E) d0 := by
    rintro _ ⟨i, -, rfl⟩; exact ⟨i, Nat.zero_le _, rfl⟩
  have hinj' : InjOn (fun i => (ffOfHyp 0 V E)^[i] d0) (↑(Finset.range 3) : Set ℕ) := by
    intro i hi j hj hij
    rw [Finset.coe_range, mem_Iio] at hi hj
    exact hinj i j (by omega) (by omega) hij
  have := ncard_le_ncard hsub hfin
  rw [hinj'.ncard_image, ncard_coe_finset, Finset.card_range] at this
  exact this

theorem face_card_le (h : contravening V) {d0 : Space × Space}
    (hd0 : d0 ∈ dartsOfHyp (ESTD V) V) : (orbitMap (ffOfHyp 0 V (ESTD V)) d0).ncard ≤ 6 := by
  have hfan := CONTRAVENING_FAN h
  have hfs := CONTRAVENING_IMP_FULLY_SURROUNDED h
  obtain ⟨hfinD, -, -, hperm, -⟩ := HYP_is_hypermap (x := 0) hfan
  have hsub := orbit_subset hperm hd0
  have hfin : (orbitMap (ffOfHyp 0 V (ESTD V)) d0).Finite := hfinD.subset hsub
  have hper := perimeter_bound hfan hfs hd0
  have h1 := sum_lmfun_inj h Prod.fst (face_fst_injOn hfan hfs hd0)
    (fun p hp => (dart_edge hfan hfs (v := p.1) (u := p.2) (hsub hp)).2.1)
  have h2 := sum_lmfun_inj h Prod.snd (face_snd_injOn hfan hfs hd0)
    (fun p hp => (dart_edge hfan hfs (v := p.1) (u := p.2) (hsub hp)).2.2.1)
  have harc : ∀ p ∈ hfin.toFinset, 816 / 1000 + 73 / 1000 *
      (lmfun (‖p.1‖ / 2) + lmfun (‖p.2‖ / 2)) ≤ arcV 0 p.1 p.2 := by
    intro p hp
    obtain ⟨-, hv, hu, -, -, hne⟩ :=
      dart_edge hfan hfs (v := p.1) (u := p.2) (hsub ((Finite.mem_toFinset hfin).1 hp))
    obtain ⟨a1, a2⟩ := annulus_norm (h.2.1 hv)
    obtain ⟨b1, b2⟩ := annulus_norm (h.2.1 hu)
    rw [lmfun_annulus a2, lmfun_annulus b2]
    exact arc_lower a1 a2 b1 b2 (h.1 _ hv _ hu hne)
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hper h1 h2
  have hs := Finset.sum_le_sum harc
  have e0 : ∑ p ∈ hfin.toFinset, ((816 / 1000 : ℝ) + 73 / 1000 *
      (lmfun (‖p.1‖ / 2) + lmfun (‖p.2‖ / 2))) =
      (orbitMap (ffOfHyp 0 V (ESTD V)) d0).ncard * (816 / 1000) + 73 / 1000 *
        (∑ p ∈ hfin.toFinset, lmfun (‖p.1‖ / 2) + ∑ p ∈ hfin.toFinset, lmfun (‖p.2‖ / 2)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      Finset.sum_add_distrib, ncard_eq_toFinset_card _ hfin]
  rw [e0] at hs
  have hV : (V.ncard : ℝ) ≤ 15 := by
    rcases h.2.2.2.2.1 with e | e | e <;> rw [e] <;> norm_num
  by_contra hk
  push Not at hk
  have hk' : (7 : ℝ) ≤ ((orbitMap (ffOfHyp 0 V (ESTD V)) d0).ncard : ℝ) := by exact_mod_cast hk
  linarith [pi_lt_d4]

/-! ### `tame_9a` -/

/-- `CRTTXAT`: the faces have at least 3 and at most 6 darts. -/
theorem CRTTXAT (h : contravening V) : (hypermapOfFan V (ESTD V)).Tame9a := by
  obtain ⟨hd, -, -, hf⟩ := fan_elms (CONTRAVENING_FAN h)
  unfold Hypermap.Tame9a Hypermap.face
  rw [hd, hf]
  exact fun x hx =>
    ⟨face_card_ge (CONTRAVENING_FAN h) (CONTRAVENING_IMP_FULLY_SURROUNDED h) hx, face_card_le h hx⟩

/-- `MQMSMAB`, from what is proved in later files: `tame_11b`, `tame_12o`, and that `tauVEF` is an
admissible weight. -/
theorem tame_of_gaps3 (h : contravening V) (h11b : (hypermapOfFan V (ESTD V)).Tame11b)
    (h12 : (hypermapOfFan V (ESTD V)).Tame12o)
    (hadm : (hypermapOfFan V (ESTD V)).AdmissibleWeight (tauVEF V (ESTD V))) :
    (hypermapOfFan V (ESTD V)).TamePlanarHypermap :=
  tame_of_gaps h (CRTTXAT h) h11b h12 hadm

end Kepler.Sample
