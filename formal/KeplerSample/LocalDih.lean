/-
Sample port, towards `adm_1` for the faces with more than three darts: the hypermap of the fan of
a face is dihedral (`dih2k`), so that a face of a fully surrounded fan, with its own nodes and
edges, is a local fan.

* `FaceData`: a face `f` of a fully surrounded fan with its nodes `V'` and edges `E'`;
* `FaceData.darts_eq`: the darts of the small fan are the darts of the face and their reverses;
* `FaceData.nn_swap`: the node map of the small fan, on these darts;
* `FaceData.dih`: `dih2k`;
* `face_localFan`: `local_fan (V', E', f)`.
-/
import KeplerSample.LocalFace

namespace Kepler.Sample
open Set Function Real

local macro "tr" : tactic =>
  `(tactic| (simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]; ring))

/-- The orbit of a periodic point under a left inverse. -/
theorem orbit_inv {α : Type*} {f g : α → α} (hgf : LeftInverse g f) {x : α} {K : ℕ}
    (hk : f^[K + 1] x = x) : orbitMap g x = orbitMap f x := by
  have hper : ∀ m : ℕ, f^[m * (K + 1)] x = x := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.add_mul, one_mul, iterate_add_apply, hk, ih]
  ext z
  constructor
  · rintro ⟨m, -, rfl⟩
    refine ⟨m * K, Nat.zero_le _, ?_⟩
    have h1 := hper m
    rw [show m * (K + 1) = m + m * K by ring, iterate_add_apply] at h1
    conv_lhs => rw [← h1]
    exact (hgf.iterate m) _
  · rintro ⟨j, -, rfl⟩
    refine ⟨j * K, Nat.zero_le _, ?_⟩
    have h1 := hper j
    rw [show j * (K + 1) = j * K + j by ring, iterate_add_apply] at h1
    conv_rhs => rw [← h1]
    exact ((hgf.iterate (j * K)) _).symm

/-- A face `f` of a fully surrounded fan, with its nodes `V'` and its edges `E'`. -/
structure FaceData (V : Set Space) (E : Set (Set Space)) (d0 : Space × Space)
    (f : Set (Space × Space)) (V' : Set Space) (E' : Set (Set Space)) : Prop where
  fan : FAN 0 V E
  fs : fullySurrounded V E
  hd0 : d0 ∈ dartsOfHyp E V
  hf : f = orbitMap (ffOfHyp 0 V E) d0
  hV : V' = nodesOf f
  hE : E' = edgesOf f

variable {V V' : Set Space} {E E' : Set (Set Space)} {d0 : Space × Space}
  {f : Set (Space × Space)}

local notation "eH" => eeOfHyp 0 V' E'
local notation "nH" => nnOfHyp 0 V' E'
local notation "fH" => ffOfHyp 0 V' E'
local notation "fG" => ffOfHyp 0 V E

namespace FaceData

theorem fan' (h : FaceData V E d0 f V' E') : FAN 0 V' E' := by
  obtain ⟨a, b, c, rfl, rfl, rfl⟩ := h
  exact face_fan a b c

theorem mem0 (h : FaceData V E d0 f V' E') : d0 ∈ f := by
  rw [h.hf]; exact ⟨0, le_rfl, rfl⟩

theorem dart (h : FaceData V E d0 f V' E') {p : Space × Space} (hp : p ∈ f) :
    p ∈ dartsOfHyp E V := by
  obtain ⟨hfinD, -, -, hperm, -⟩ := HYP_is_hypermap (x := 0) h.fan
  rw [h.hf] at hp
  exact orbit_subset hperm h.hd0 hp

theorem ff_mem (h : FaceData V E d0 f V' E') {p : Space × Space} (hp : p ∈ f) : fG p ∈ f := by
  rw [h.hf] at hp ⊢
  exact orbit_ff h.fan h.hd0 hp

theorem ff_eq (h : FaceData V E d0 f V' E') {p : Space × Space} (hp : p ∈ f) :
    fH p = fG p := by
  obtain ⟨a, b, c, rfl, rfl, rfl⟩ := h
  exact face_ff_eq a b c hp

theorem prev (h : FaceData V E d0 f V' E') {q : Space × Space} (hq : q ∈ f) :
    ∃ r ∈ f, fG r = q := by
  rw [h.hf] at hq ⊢
  obtain ⟨r, hr, hrq, -⟩ := face_prev h.fan h.fs h.hd0 hq
  exact ⟨r, hr, hrq⟩

theorem swap_not_mem (h : FaceData V E d0 f V' E') {p : Space × Space} (hp : p ∈ f) :
    p.swap ∉ f := by
  intro hs
  obtain ⟨a, b⟩ := p
  obtain ⟨t, hF, -, hT, -⟩ := face_step h.fan h.fs (h.dart hp)
  have hFm := h.ff_mem hp
  rw [h.hf] at hs hFm
  have e := face_fst_injOn h.fan h.fs h.hd0 hs hFm
    (show (Prod.swap (a, b)).1 = (ffOfHyp 0 V E (a, b)).1 by rw [hF]; rfl)
  rw [hF] at e
  have e' : (b, a) = (b, t) := e
  have hat : a = t := (Prod.mk.inj e').2
  rw [← hat, show triple b a a = 0 by tr] at hT
  exact lt_irrefl _ hT

/-- The darts of the fan of a face. -/
theorem darts_eq (h : FaceData V E d0 f V' E') : dartsOfHyp E' V' = f ∪ Prod.swap '' f := by
  ext p
  constructor
  · rintro (ho | ⟨h1, h2, h3⟩)
    · have ho' : ({p.1, p.2} : Set Space) ∈ E' := ho
      rw [h.hE] at ho'
      obtain ⟨q, hq, he⟩ := ho'
      have he' : ({q.1, q.2} : Set Space) = {p.1, p.2} := he
      rcases pair_eq_pair_iff.1 he' with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · left
        have : p = q := Prod.ext e1.symm e2.symm
        rw [this]; exact hq
      · right
        exact ⟨q, hq, Prod.ext e2 e1⟩
    · exfalso
      have h2' : p.1 ∈ V' := h2
      rw [h.hV] at h2'
      obtain ⟨q, hq, hq1⟩ := h2'
      have hq1' : q.1 = p.1 := hq1
      have : q.2 ∈ EE p.1 E' := by
        show ({p.1, q.2} : Set Space) ∈ E'
        rw [h.hE, ← hq1']; exact ⟨q, hq, rfl⟩
      rw [h3] at this
      exact this
  · rintro (hp | ⟨q, hq, rfl⟩)
    · left
      show ({p.1, p.2} : Set Space) ∈ E'
      rw [h.hE]; exact ⟨p, hp, rfl⟩
    · left
      show ({q.2, q.1} : Set Space) ∈ E'
      rw [h.hE]; exact ⟨q, hq, pair_comm _ _⟩

/-- The node map of the fan of a face. -/
theorem nn_swap (h : FaceData V E d0 f V' E') {p : Space × Space} (hp : p ∈ f) :
    nH (fG p) = p.swap ∧ nH p.swap = fG p := by
  obtain ⟨a, b⟩ := p
  obtain ⟨t, hF, -, hT, -⟩ := face_step h.fan h.fs (h.dart hp)
  have hp' := hp
  rw [h.hf] at hp'
  have hEE : EE b E' = {a, t} := by
    rw [h.hE, h.hf]; exact face_EE h.fan h.fs h.hd0 hp' hF
  have hW : CyclicAt 0 b {a, t} := hEE ▸ fan_cyclicAt h.fan' b
  have hat : a ≠ t := by
    rintro rfl
    rw [show triple b a a = 0 by tr] at hT
    exact lt_irrefl _ hT
  have hFm := h.ff_mem hp
  rw [hF] at hFm
  have d1 : (b, t) ∈ dartsOfHyp E' V' := by rw [h.darts_eq]; exact Or.inl hFm
  have d2 : (b, a) ∈ dartsOfHyp E' V' := by rw [h.darts_eq]; exact Or.inr ⟨(a, b), hp, rfl⟩
  have c1 : azimCycle {a, t} 0 b t = a := by
    obtain ⟨n1, n2, -⟩ := azimCycle_spec hW (show t ∈ ({a, t} : Set Space) by simp)
      (fun hh => hat (mem_singleton_iff.1 (hh (show a ∈ ({a, t} : Set Space) by simp))))
    rcases n2 with e | e
    · exact e
    · exact absurd (mem_singleton_iff.1 e) n1
  have c2 : azimCycle {a, t} 0 b a = t := by
    obtain ⟨n1, n2, -⟩ := azimCycle_spec hW (show a ∈ ({a, t} : Set Space) by simp)
      (fun hh => hat (mem_singleton_iff.1 (hh (show t ∈ ({a, t} : Set Space) by simp))).symm)
    rcases n2 with e | e
    · exact absurd e n1
    · exact mem_singleton_iff.1 e
  rw [hF]
  constructor
  · unfold nnOfHyp
    rw [if_pos d1]
    show (b, azimCycle (EE b E') 0 b t) = (b, a)
    rw [hEE, c1]
  · show nnOfHyp 0 V' E' (b, a) = (b, t)
    unfold nnOfHyp
    rw [if_pos d2]
    show (b, azimCycle (EE b E') 0 b a) = (b, t)
    rw [hEE, c2]

/-- The number of darts of the face, and its period. -/
theorem period (h : FaceData V E d0 f V' E') :
    ∃ K : ℕ, f.ncard = K + 1 ∧ f.Finite ∧ (∀ p ∈ f, fG^[K + 1] p = p) ∧
      ∀ i, 0 < i → i < K + 1 → fG^[i] d0 ≠ d0 := by
  obtain ⟨hfinD, -, -, hperm, -⟩ := HYP_is_hypermap (x := 0) h.fan
  obtain ⟨v, K, hC, hpair, hper, hinj⟩ := exists_chain h.fan h.fs h.hd0
  have himg : orbitMap (ffOfHyp 0 V E) d0 =
      (fun i => (ffOfHyp 0 V E)^[i] d0) '' ↑(Finset.range (K + 1)) := by
    ext q
    constructor
    · rintro ⟨n, -, rfl⟩
      have hmod := (show IsPeriodicPt (ffOfHyp 0 V E) (K + 1) d0 from hper).iterate_mod_apply n
      exact ⟨n % (K + 1), by rw [Finset.coe_range, mem_Iio]; exact Nat.mod_lt _ (by omega), hmod⟩
    · rintro ⟨j, -, rfl⟩; exact ⟨j, Nat.zero_le _, rfl⟩
  have hinjOn : InjOn (fun i => (ffOfHyp 0 V E)^[i] d0) ↑(Finset.range (K + 1)) := by
    intro i hi j hj hij
    rw [Finset.coe_range, mem_Iio] at hi hj
    exact hinj i j (by omega) (by omega) hij
  refine ⟨K, ?_, ?_, ?_, ?_⟩
  · rw [h.hf, himg, hinjOn.ncard_image, ncard_coe_finset, Finset.card_range]
  · rw [h.hf]; exact hfinD.subset (orbit_subset hperm h.hd0)
  · intro p hp
    rw [h.hf] at hp
    obtain ⟨n, -, rfl⟩ := hp
    rw [← iterate_add_apply, add_comm, iterate_add_apply, hper]
  · intro i h1 h2 he
    have := hinj i 0 (by omega) (by omega) he
    omega

theorem iter_eq (h : FaceData V E d0 f V' E') {p : Space × Space} (hp : p ∈ f) (n : ℕ) :
    fH^[n] p = fG^[n] p ∧ fG^[n] p ∈ f := by
  induction n with
  | zero => exact ⟨rfl, hp⟩
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih.1]
    exact ⟨h.ff_eq ih.2, h.ff_mem ih.2⟩

/-- The hypermap of the fan of a face is dihedral. -/
theorem dih (h : FaceData V E d0 f V' E') : dih2k (hypermapOf (HYP 0 V' E')) f.ncard := by
  obtain ⟨hD, hEm, hNm, hFm⟩ := ELMS_OF_HYPERMAP_HYP h.fan'
  obtain ⟨K, hcard, hfin, hper, hne0⟩ := h.period
  have hDE := h.darts_eq
  have ee_sw : ∀ p ∈ f, eH p = p.swap := fun p hp => by
    unfold eeOfHyp
    rw [if_pos (by rw [hDE]; exact Or.inl hp)]
    rfl
  have ee2 : ∀ x, eH (eH x) = x := fun x => ee_ee x
  have nn2 : ∀ x, nH (nH x) = x := by
    intro x
    by_cases hx : x ∈ dartsOfHyp E' V'
    · rw [hDE] at hx
      rcases hx with hx | ⟨p, hp, rfl⟩
      · obtain ⟨r, hr, rfl⟩ := h.prev hx
        rw [(h.nn_swap hr).1, (h.nn_swap hr).2]
      · rw [(h.nn_swap hp).2, (h.nn_swap hp).1]
    · have : nH x = x := by unfold nnOfHyp; rw [if_neg hx]
      rw [this, this]
  have fne : ∀ x, fH x = nH (eH x) := by
    intro x
    have h1 := congrArg (nnOfHyp 0 V' E') (nn_ff h.fan' x)
    rw [nn2] at h1
    exact h1
  obtain ⟨g, hg⟩ : ∃ g : Space × Space → Space × Space, g = fun y => eH (nH y) := ⟨_, rfl⟩
  have hgy : ∀ y, g y = eH (nH y) := fun y => by rw [hg]
  have hgf : LeftInverse g fH := fun x => by rw [hgy, nn_ff h.fan', ee2]
  have conj : ∀ (m : ℕ) (y : Space × Space), fH^[m] (eH y) = eH (g^[m] y) := by
    intro m
    induction m with
    | zero => intro y; rfl
    | succ m ih =>
      intro y
      rw [iterate_succ_apply, iterate_succ_apply, ← ih, fne, ee2, hgy, ee2]
  have perH : ∀ p ∈ f, fH^[K + 1] p = p := fun p hp => by
    rw [(h.iter_eq hp _).1]; exact hper p hp
  have gper : ∀ p ∈ f, g^[K + 1] p = p := fun p hp => by
    have := (hgf.iterate (K + 1)) p
    rw [perH p hp] at this
    exact this
  have hdisj : Disjoint f (Prod.swap '' f) := by
    rw [Set.disjoint_left]
    rintro p hp ⟨q, hq, e⟩
    exact h.swap_not_mem hq (by rw [e]; exact hp)
  unfold dih2k Hypermap.face
  rw [hD, hEm, hNm, hFm, hcard]
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hDE, ncard_union_eq hdisj hfin (hfin.image _),
      ncard_image_of_injective _ Prod.swap_injective, hcard]
    ring
  · have O1 : ∀ p ∈ f, orbitMap fH p = f := by
      intro p hp
      ext z
      constructor
      · rintro ⟨n, -, rfl⟩
        rw [(h.iter_eq hp n).1]; exact (h.iter_eq hp n).2
      · intro hz
        have hp' := hp
        have hz' := hz
        rw [h.hf] at hp' hz'
        obtain ⟨n, -, e⟩ := orbit_mem_symm h.fan h.hd0 hp' hz'
        exact ⟨n, Nat.zero_le _, by rw [(h.iter_eq hp n).1]; exact e⟩
    have O2 : ∀ p ∈ f, orbitMap fH p.swap = Prod.swap '' f := by
      intro p hp
      have hgo : orbitMap g p = f := by rw [orbit_inv hgf (perH p hp)]; exact O1 p hp
      ext z
      constructor
      · rintro ⟨m, -, rfl⟩
        rw [← ee_sw p hp, conj]
        have hm : g^[m] p ∈ f := by rw [← hgo]; exact ⟨m, Nat.zero_le _, rfl⟩
        exact ⟨_, hm, (ee_sw _ hm).symm⟩
      · rintro ⟨q, hq, rfl⟩
        have hq' : q ∈ orbitMap g p := by rw [hgo]; exact hq
        obtain ⟨m, -, hqm⟩ := hq'
        refine ⟨m, Nat.zero_le _, ?_⟩
        rw [← ee_sw p hp, conj, ← hqm, ee_sw q hq]
    have N1 : nH '' f = Prod.swap '' f := by
      ext z
      constructor
      · rintro ⟨q, hq, rfl⟩
        obtain ⟨r, hr, rfl⟩ := h.prev hq
        exact ⟨r, hr, (h.nn_swap hr).1.symm⟩
      · rintro ⟨r, hr, rfl⟩
        exact ⟨_, h.ff_mem hr, (h.nn_swap hr).1⟩
    have N2 : nH '' (Prod.swap '' f) = f := by
      ext z
      constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        rw [(h.nn_swap hp).2]; exact h.ff_mem hp
      · intro hz
        obtain ⟨r, hr, rfl⟩ := h.prev hz
        exact ⟨r.swap, ⟨r, hr, rfl⟩, (h.nn_swap hr).2⟩
    intro x hx
    rw [hDE] at hx ⊢
    rcases hx with hx | ⟨p, hp, rfl⟩
    · rw [O1 x hx, N1]
    · rw [O2 p hp, N2, union_comm]
  · intro i h1 h2 he
    have := congrFun he d0
    rw [(h.iter_eq h.mem0 i).1] at this
    exact hne0 i h1 h2 this
  · funext x
    show fH^[K + 1] x = x
    by_cases hx : x ∈ dartsOfHyp E' V'
    · rw [hDE] at hx
      rcases hx with hx | ⟨p, hp, rfl⟩
      · exact perH x hx
      · rw [← ee_sw p hp, conj, gper p hp]
    · exact iterate_fixed (by unfold ffOfHyp; rw [if_neg hx]) _
  · intro i h1 h2 he
    obtain rfl : i = 1 := by omega
    have := congrFun he d0
    rw [iterate_one, ee_sw d0 h.mem0] at this
    exact h.swap_not_mem h.mem0 (by rw [this]; exact h.mem0)
  · funext x
    exact ee2 x
  · intro i h1 h2 he
    obtain rfl : i = 1 := by omega
    have := congrFun he (fG d0)
    rw [iterate_one, (h.nn_swap h.mem0).1] at this
    exact h.swap_not_mem h.mem0 (by rw [this]; exact h.ff_mem h.mem0)
  · funext x
    exact nn2 x

end FaceData

/-- A face of a fully surrounded fan, with its own nodes and edges, is a local fan. -/
theorem face_localFan (hfan : FAN 0 V E) (hfs : fullySurrounded V E) (hd0 : d0 ∈ dartsOfHyp E V) :
    localFan (nodesOf (orbitMap (ffOfHyp 0 V E) d0)) (edgesOf (orbitMap (ffOfHyp 0 V E) d0))
      (orbitMap (ffOfHyp 0 V E) d0) :=
  ⟨face_fan hfan hfs hd0, face_is_face hfan hfs hd0,
    (FaceData.mk hfan hfs hd0 rfl rfl rfl).dih⟩

end Kepler.Sample
