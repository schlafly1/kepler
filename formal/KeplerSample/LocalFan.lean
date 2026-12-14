/-
Sample port: the definitions leading to Flyspeck's `convex_local_fan`
(`local/localization.hl` lines 20–135, with what they use from `fan/fan_defs.hl`,
`general/sphere.hl` and `hypermap/hypermap.hl`), and one lemma about it, `PGSQVBL`
(`local/local_lemmas.hl` line 3815).

The azimuth angle `azim` is in `Azim.lean`.  Triples such as `(x,V,E)` and `(V,E,FF)` are
curried here.  HOL Light's `CARD` is `Set.ncard`; the two agree on finite sets.

The proof of `PGSQVBL` is not Flyspeck's: it shows directly that a wedge of angle at most `π` is
closed under combinations with nonnegative coefficients (`azim_combo_le`), where Flyspeck goes
through properties of the hypermap of a local fan.
-/
import KeplerSample.Azim
import KeplerSample.Hypermap
import KeplerSample.Intersection

namespace Kepler.Sample
open Set Function Real

/-! ### Hypermaps from tuples (`hypermap/hypermap.hl`, `local/localization.hl`) -/

section
variable {α : Type*}

/-- The hypermap with no darts, HOL Light's witness that the type `hypermap` is not empty. -/
def Hypermap.trivial : Hypermap α where
  dart := ∅
  edgeMap := id
  nodeMap := id
  faceMap := id
  finite_dart := finite_empty
  edge_permutes := ⟨fun _ _ => rfl, bijective_id⟩
  node_permutes := ⟨fun _ _ => rfl, bijective_id⟩
  face_permutes := ⟨fun _ _ => rfl, bijective_id⟩
  comp_eq := rfl

instance : Nonempty (Hypermap α) := ⟨Hypermap.trivial⟩

open Classical in
/-- HOL Light's abstraction function `hypermap : (A->bool)#(A->A)#(A->A)#(A->A) -> (A)hypermap`.
On tuples that are not hypermaps its value is not specified. -/
noncomputable def hypermapOf (t : Set α × (α → α) × (α → α) × (α → α)) : Hypermap α :=
  if h : t.1.Finite ∧ Permutes t.2.1 t.1 ∧ Permutes t.2.2.1 t.1 ∧ Permutes t.2.2.2 t.1 ∧
      t.2.1 ∘ t.2.2.1 ∘ t.2.2.2 = id then
    ⟨t.1, t.2.1, t.2.2.1, t.2.2.2, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  else Classical.arbitrary _

/-- `f has_orders k`. -/
def HasOrders (f : α → α) (k : ℕ) : Prop := (∀ i, 0 < i → i < k → f^[i] ≠ id) ∧ f^[k] = id

/-- `f cyclic_on S`. -/
def CyclicOn (f : α → α) (S : Set α) : Prop := ∀ x ∈ S, S = {z | ∃ n : ℕ, z = f^[n] x}

/-- `dih2k H k`. -/
def dih2k (H : Hypermap α) (k : ℕ) : Prop :=
  H.dart.ncard = 2 * k ∧ (∀ x ∈ H.dart, H.dart = H.face x ∪ H.nodeMap '' H.face x) ∧
    HasOrders H.faceMap k ∧ HasOrders H.edgeMap 2 ∧ HasOrders H.nodeMap 2

end

/-! ### Fans (`general/sphere.hl`, `fan/fan_defs.hl`) -/

/-- `aff_ge = affsign sgn_ge`. -/
def affGe (s t : Set Space) : Set Space := affsign (fun r => 0 ≤ r) s t

/-- `graph E`. -/
def graph (E : Set (Set Space)) : Prop := ∀ e ∈ E, e.Finite ∧ e.ncard = 2

/-- `fan1 (x,V,E)`. -/
def fan1 (_x : Space) (V : Set Space) (_E : Set (Set Space)) : Prop := V.Finite ∧ ¬ V ⊆ ∅

/-- `fan2 (x,V,E)`: the origin is not a node. -/
def fan2 (x : Space) (V : Set Space) (_E : Set (Set Space)) : Prop := x ∉ V

/-- `fan6 (x,V,E)`: an edge is not collinear with the origin. -/
def fan6 (x : Space) (_V : Set Space) (E : Set (Set Space)) : Prop :=
  ∀ e ∈ E, ¬ Collinear ℝ ({x} ∪ e)

/-- `fan7 (x,V,E)`: the cones over edges and nodes meet in the cones over the intersections. -/
def fan7 (x : Space) (V : Set Space) (E : Set (Set Space)) : Prop :=
  ∀ e1 e2, e1 ∈ E ∪ {s | ∃ v ∈ V, s = {v}} → e2 ∈ E ∪ {s | ∃ v ∈ V, s = {v}} →
    affGe {x} e1 ∩ affGe {x} e2 = affGe {x} (e1 ∩ e2)

/-- `FAN (x,V,E)`. -/
def FAN (x : Space) (V : Set Space) (E : Set (Set Space)) : Prop :=
  ⋃₀ E ⊆ V ∧ graph E ∧ fan1 x V E ∧ fan2 x V E ∧ fan6 x V E ∧ fan7 x V E

/-- `projection e x`, the projection to the plane orthogonal to `e`. -/
noncomputable def projection (e x : Space) : Space := x - (inner ℝ x e / inner ℝ e e) • e

open Classical in
/-- `azim_cycle W v w p`: the point of `W` after `p` in the cyclic order around the axis `v w`. -/
noncomputable def azimCycle (W : Set Space) (v w p : Space) : Space :=
  if W ⊆ {p} then p
  else Classical.epsilon fun u => u ≠ p ∧ u ∈ W ∧ ∀ q, q ≠ p ∧ q ∈ W →
    azim v w p u < azim v w p q ∨
      (azim v w p u = azim v w p q ∧
        ‖projection (w - v) (u - v)‖ ≤ ‖projection (w - v) (q - v)‖)

/-! ### The hypermap of a fan (`local/localization.hl`) -/

/-- `EE v S`. -/
def EE (v : Space) (S : Set (Set Space)) : Set Space := {w | {v, w} ∈ S}

/-- `ord_pairs E`. -/
def ordPairs (E : Set (Set Space)) : Set (Space × Space) := {p | {p.1, p.2} ∈ E}

/-- `self_pairs E V`. -/
def selfPairs (E : Set (Set Space)) (V : Set Space) : Set (Space × Space) :=
  {p | p.1 = p.2 ∧ p.1 ∈ V ∧ EE p.1 E = ∅}

/-- `darts_of_hyp E V`. -/
def dartsOfHyp (E : Set (Set Space)) (V : Set Space) : Set (Space × Space) :=
  ordPairs E ∪ selfPairs E V

open Classical in
/-- `ee_of_hyp (x,V,E)`. -/
noncomputable def eeOfHyp (_x : Space) (V : Set Space) (E : Set (Set Space))
    (p : Space × Space) : Space × Space :=
  if p ∈ dartsOfHyp E V then (p.2, p.1) else p

open Classical in
/-- `nn_of_hyp (x,V,E)`. -/
noncomputable def nnOfHyp (x : Space) (V : Set Space) (E : Set (Set Space))
    (p : Space × Space) : Space × Space :=
  if p ∈ dartsOfHyp E V then (p.1, azimCycle (EE p.1 E) x p.1 p.2) else p

open Classical in
/-- `ivs_azim_cycle W v0 v w`. -/
noncomputable def ivsAzimCycle (W : Set Space) (v0 v w : Space) : Space :=
  if W = ∅ then w else Classical.epsilon fun x => x ∈ W ∧ azimCycle W v0 v x = w

open Classical in
/-- `ff_of_hyp (x,V,E)`. -/
noncomputable def ffOfHyp (x : Space) (V : Set Space) (E : Set (Set Space))
    (p : Space × Space) : Space × Space :=
  if p ∈ dartsOfHyp E V then (p.2, ivsAzimCycle (EE p.2 E) x p.2 p.1) else p

/-- `HYP (x,V,E)`. -/
noncomputable def HYP (x : Space) (V : Set Space) (E : Set (Set Space)) :
    Set (Space × Space) × (Space × Space → Space × Space) × (Space × Space → Space × Space) ×
      (Space × Space → Space × Space) :=
  (dartsOfHyp E V, eeOfHyp x V E, nnOfHyp x V E, ffOfHyp x V E)

/-! ### Local fans -/

/-- `local_fan (V,E,FF)`. -/
def localFan (V : Set Space) (E : Set (Set Space)) (FF : Set (Space × Space)) : Prop :=
  FAN 0 V E ∧ (∃ x ∈ (hypermapOf (HYP 0 V E)).dart, FF = (hypermapOf (HYP 0 V E)).face x) ∧
    dih2k (hypermapOf (HYP 0 V E)) FF.ncard

/-- `rho_node1 FF v`. -/
noncomputable def rhoNode1 (FF : Set (Space × Space)) (v : Space) : Space :=
  Classical.epsilon fun w => (v, w) ∈ FF

open Classical in
/-- `azim_in_fan (v,w) E`. -/
noncomputable def azimInFan (x : Space × Space) (E : Set (Set Space)) : ℝ :=
  if 1 < (EE x.1 E).ncard then azim 0 x.1 x.2 (azimCycle (EE x.1 E) 0 x.1 x.2) else 2 * π

/-- `wedge_ge v0 v1 w1 w2`. -/
def wedgeGe (v0 v1 w1 w2 : Space) : Set Space :=
  {z | 0 ≤ azim v0 v1 w1 z ∧ azim v0 v1 w1 z ≤ azim v0 v1 w1 w2}

open Classical in
/-- `wedge_in_fan_ge (v,w) E`. -/
noncomputable def wedgeInFanGe (x : Space × Space) (E : Set (Set Space)) : Set Space :=
  if 1 < (EE x.1 E).ncard then wedgeGe 0 x.1 x.2 (azimCycle (EE x.1 E) 0 x.1 x.2) else univ

/-- `convex_local_fan (V,E,FF)`. -/
def convexLocalFan (V : Set Space) (E : Set (Set Space)) (FF : Set (Space × Space)) : Prop :=
  localFan V E FF ∧ ∀ x ∈ FF, azimInFan x E ≤ π ∧ V ⊆ wedgeInFanGe x E

/-! ### Basic lemmas -/

/-- `CVX_LO_IMP_LO`. -/
theorem CVX_LO_IMP_LO {V : Set Space} {E : Set (Set Space)} {FF : Set (Space × Space)}
    (h : convexLocalFan V E FF) : localFan V E FF := h.1

/-- `LOFA_IMP_NOT_INCLUDE_VEC0`. -/
theorem LOFA_IMP_NOT_INCLUDE_VEC0 {V : Set Space} {E : Set (Set Space)}
    {FF : Set (Space × Space)} (h : localFan V E FF) : (0 : Space) ∉ V := h.1.2.2.2.1

/-- `Fan.AFF_GE_1_2`, one inclusion. -/
theorem mem_affGe_1_2 {x v w p : Space} (hxv : x ≠ v) (hxw : x ≠ w)
    (hp : p ∈ affGe {x} {v, w}) :
    ∃ t1 t2 t3 : ℝ, 0 ≤ t2 ∧ 0 ≤ t3 ∧ t1 + t2 + t3 = 1 ∧ p = t1 • x + t2 • v + t3 • w := by
  obtain ⟨f, rfl, hs, h1⟩ := hp
  have hu : ({x} ∪ {v, w} : Set Space) = {x, v, w} := singleton_union
  rw [hu] at h1 ⊢
  by_cases hvw : v = w
  · subst hvw
    have h2 : ({x, v, v} : Set Space) = {x, v} := by simp
    have hv := hs v (by simp)
    rw [h2, finsum_mem_pair hxv] at h1
    rw [h2, finsum_mem_pair hxv]
    refine ⟨f x, f v / 2, f v / 2, by linarith, by linarith, by linarith, ?_⟩
    rw [add_assoc, ← add_smul, add_halves]
  · have hx : x ∉ ({v, w} : Set Space) := by simp [hxv, hxw]
    rw [finsum_mem_insert _ hx (toFinite _), finsum_mem_pair hvw] at h1
    rw [finsum_mem_insert _ hx (toFinite _), finsum_mem_pair hvw]
    exact ⟨f x, f v, f w, hs v (by simp), hs w (by simp), by linarith, by rw [add_assoc]⟩

/-! ### The azimuth angle in coordinates -/

theorem azim_of_collinear_left {v w w1 : Space} (h : Collinear ℝ {v, w, w1}) (w2 : Space) :
    azim v w w1 w2 = 0 := by
  unfold azim; simp only [h, true_or, ↓reduceIte]

theorem azim_of_collinear_right {v w w2 : Space} (h : Collinear ℝ {v, w, w2}) (w1 : Space) :
    azim v w w1 w2 = 0 := by
  unfold azim; simp only [h, or_true, ↓reduceIte]

/-- A point on the axis has no component orthogonal to the axis. -/
theorem collinear_proj {v w p a1 a2 a3 : Space} (hA : Orthonormal3 a1 a2 a3)
    (hd : dist w v • a3 = w - v) (hvw : w ≠ v) (hp : Collinear ℝ {v, w, p}) :
    inner ℝ (p - v) a1 = 0 ∧ inner ℝ (p - v) a2 = 0 := by
  rw [collinear_iff_of_mem (p₀ := v) (by simp)] at hp
  obtain ⟨dir, h⟩ := hp
  obtain ⟨rw', hw⟩ := h w (by simp)
  obtain ⟨rp, hp⟩ := h p (by simp)
  rw [vadd_eq_add] at hw hp
  have hrw : rw' ≠ 0 := by
    rintro rfl
    apply hvw; rw [hw]; simp
  have e : p - v = (rp / rw' * dist w v) • a3 := by
    rw [mul_smul, hd, hw, hp, add_sub_cancel_right, add_sub_cancel_right, smul_smul,
      div_mul_cancel₀ _ hrw]
  obtain ⟨-, -, -, -, h13, h23, -⟩ := hA
  have h31 : inner ℝ a3 a1 = 0 := by rw [real_inner_comm]; exact h13
  have h32 : inner ℝ a3 a2 = 0 := by rw [real_inner_comm]; exact h23
  rw [e, real_inner_smul_left, real_inner_smul_left, h31, h32]
  simp

/-- The components orthogonal to the axis of a point off the axis do not both vanish. -/
theorem proj_normSq_pos {v w b a1 a2 a3 : Space} (hA : Orthonormal3 a1 a2 a3)
    (hd : dist w v • a3 = w - v) (hb : ¬ Collinear ℝ {v, w, b}) :
    0 < inner ℝ (b - v) a1 ^ 2 + inner ℝ (b - v) a2 ^ 2 := by
  obtain ⟨ψ, r1, r2, hr1, -, x1, x2, -, -⟩ := azim_polar hA hd hb hb
  have : inner ℝ (b - v) a1 ^ 2 + inner ℝ (b - v) a2 ^ 2 = r1 ^ 2 := by
    rw [x1, x2]; linear_combination r1 ^ 2 * sin_sq_add_cos_sq ψ
  rw [this]; positivity

/-- The components of `p` orthogonal to the axis are those of `b`, turned by `azim v w b p` and
multiplied by a factor `ρ ≥ 0`. -/
theorem azim_coords {v w b a1 a2 a3 : Space} (hA : Orthonormal3 a1 a2 a3)
    (hd : dist w v • a3 = w - v) (hb : ¬ Collinear ℝ {v, w, b}) (p : Space) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ (¬ Collinear ℝ {v, w, p} → 0 < ρ) ∧
      inner ℝ (p - v) a1 = ρ * (inner ℝ (b - v) a1 * cos (azim v w b p) -
        inner ℝ (b - v) a2 * sin (azim v w b p)) ∧
      inner ℝ (p - v) a2 = ρ * (inner ℝ (b - v) a1 * sin (azim v w b p) +
        inner ℝ (b - v) a2 * cos (azim v w b p)) := by
  by_cases hp : Collinear ℝ {v, w, p}
  · obtain ⟨z1, z2⟩ := collinear_proj hA hd (ne_of_not_collinear hb) hp
    exact ⟨0, le_rfl, fun h => absurd hp h, by rw [z1]; ring, by rw [z2]; ring⟩
  · obtain ⟨ψ, r1, r2, hr1, hr2, x1, x2, x3, x4⟩ := azim_polar hA hd hb hp
    have e : r2 / r1 * r1 = r2 := div_mul_cancel₀ _ hr1.ne'
    refine ⟨r2 / r1, (div_pos hr2 hr1).le, fun _ => div_pos hr2 hr1, ?_, ?_⟩
    · rw [x3, x1, x2, cos_add]; linear_combination (-(cos ψ * cos (azim v w b p) -
        sin ψ * sin (azim v w b p))) * e
    · rw [x4, x1, x2, sin_add]; linear_combination (-(sin ψ * cos (azim v w b p) +
        cos ψ * sin (azim v w b p))) * e

/-- A wedge of angle at most `π` at the origin is closed under combinations with nonnegative
coefficients. -/
theorem azim_combo_le {a b p q : Space} {θ s t : ℝ} (hθ : θ ≤ π) (hp : azim 0 a b p ≤ θ)
    (hq : azim 0 a b q ≤ θ) (hs : 0 ≤ s) (ht : 0 ≤ t) : azim 0 a b (s • p + t • q) ≤ θ := by
  have hθ0 : 0 ≤ θ := (azim_nonneg 0 a b p).trans hp
  by_cases hb : Collinear ℝ {0, a, b}
  · rw [azim_of_collinear_left hb]; exact hθ0
  by_cases hz : Collinear ℝ {0, a, s • p + t • q}
  · rw [azim_of_collinear_right hz]; exact hθ0
  obtain ⟨a1, a2, a3, hA, hd⟩ := exists_axis_frame (ne_of_not_collinear hb)
  have hN := proj_normSq_pos hA hd hb
  obtain ⟨ρp, hρp, -, p1, p2⟩ := azim_coords hA hd hb p
  obtain ⟨ρq, hρq, -, q1, q2⟩ := azim_coords hA hd hb q
  obtain ⟨ρz, -, hρz, z1, z2⟩ := azim_coords hA hd hb (s • p + t • q)
  replace hρz := hρz hz
  have hα0 := azim_nonneg 0 a b p
  have hβ0 := azim_nonneg 0 a b q
  have hγ0 := azim_nonneg 0 a b (s • p + t • q)
  have hγ2 := azim_lt 0 a b (s • p + t • q)
  simp only [sub_zero] at hN p1 p2 q1 q2 z1 z2
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, p1, q1] at z1
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, p2, q2] at z2
  set α := azim 0 a b p
  set β := azim 0 a b q
  set γ := azim 0 a b (s • p + t • q)
  set B1 := inner ℝ b a1
  set B2 := inner ℝ b a2
  have F1 : ρz * sin γ = s * ρp * sin α + t * ρq * sin β := by
    apply mul_left_cancel₀ hN.ne'
    linear_combination B2 * z1 - B1 * z2
  have F2 : ρz * cos γ = s * ρp * cos α + t * ρq * cos β := by
    apply mul_left_cancel₀ hN.ne'
    linear_combination (-B1) * z1 - B2 * z2
  have sα : 0 ≤ sin α := sin_nonneg_of_nonneg_of_le_pi hα0 (hp.trans hθ)
  have sβ : 0 ≤ sin β := sin_nonneg_of_nonneg_of_le_pi hβ0 (hq.trans hθ)
  have sα' : 0 ≤ sin (θ - α) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have sβ' : 0 ≤ sin (θ - β) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsγ : 0 ≤ ρz * sin γ := by
    rw [F1]
    exact add_nonneg (mul_nonneg (mul_nonneg hs hρp) sα) (mul_nonneg (mul_nonneg ht hρq) sβ)
  have hγπ : γ ≤ π := by
    by_contra hc
    push Not at hc
    have : sin (γ - 2 * π) < 0 := sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
    rw [sin_sub_two_pi] at this
    nlinarith
  have hsd : 0 ≤ ρz * sin (θ - γ) := by
    have : ρz * sin (θ - γ) = s * ρp * sin (θ - α) + t * ρq * sin (θ - β) := by
      rw [sin_sub, sin_sub, sin_sub]
      linear_combination sin θ * F2 - cos θ * F1
    rw [this]
    exact add_nonneg (mul_nonneg (mul_nonneg hs hρp) sα') (mul_nonneg (mul_nonneg ht hρq) sβ')
  by_contra hc
  push Not at hc
  by_cases hπ : -π < θ - γ
  · have : sin (θ - γ) < 0 := sin_neg_of_neg_of_neg_pi_lt (by linarith) hπ
    nlinarith
  · have hγe : γ = π := by linarith
    have hθe : θ = 0 := by linarith
    have hαe : α = 0 := by linarith
    have hβe : β = 0 := by linarith
    rw [hγe, hαe, hβe, cos_pi, cos_zero] at F2
    have := mul_nonneg hs hρp
    have := mul_nonneg ht hρq
    linarith

/-! ### The lemma -/

/-- `PGSQVBL`: in a convex local fan, the cone over two nodes is in each of the wedges. -/
theorem PGSQVBL {V : Set Space} {E : Set (Set Space)} {FF : Set (Space × Space)} {v w : Space}
    {x : Space × Space} (h : convexLocalFan V E FF) (hvw : {v, w} ⊆ V) (hx : x ∈ FF) :
    affGe {0} {v, w} ⊆ wedgeInFanGe x E := by
  have h0 := LOFA_IMP_NOT_INCLUDE_VEC0 (CVX_LO_IMP_LO h)
  have hv : v ∈ V := hvw (by simp)
  have hw : w ∈ V := hvw (by simp)
  obtain ⟨hθ, hsub⟩ := h.2 x hx
  intro y hy
  obtain ⟨t1, t2, t3, ht2, ht3, -, rfl⟩ := mem_affGe_1_2 (x := (0 : Space))
    (fun e => h0 (e ▸ hv)) (fun e => h0 (e ▸ hw)) hy
  have hv' := hsub hv
  have hw' := hsub hw
  unfold wedgeInFanGe at hv' hw' ⊢
  unfold azimInFan at hθ
  split_ifs at hv' hw' hθ ⊢ with hc
  · rw [smul_zero, zero_add]
    exact ⟨azim_nonneg _ _ _ _, azim_combo_le hθ hv'.2 hw'.2 ht2 ht3⟩
  · trivial

end Kepler.Sample
