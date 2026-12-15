/-
Sample port, towards `adm_1` for the faces with more than three darts: a face of a fully
surrounded fan, with its own nodes and edges, is a fan, and the face is a face of the hypermap of
that fan.  These are the first two of the three conditions of `local_fan`.

* `nodesOf f`, `edgesOf f`: the nodes and the edges of a set of darts;
* `fan_subset`: a part of a fan is a fan;
* `face_fan`: the nodes and edges of a face form a fan;
* `face_EE`: in that fan, a node has two neighbours, the nodes before and after it in the face;
* `face_ff_eq`: the face maps of the two fans agree on the face;
* `face_is_face`: the face is a face of the hypermap of the small fan.
-/
import KeplerSample.FaceDiag

namespace Kepler.Sample
open Set Function Real

variable {V : Set Space} {E : Set (Set Space)}

local macro "tr" : tactic =>
  `(tactic| (simp only [triple_coord, inner_coord, cross_0, cross_1, cross_2, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]; ring))

/-- The nodes of a set of darts. -/
def nodesOf (f : Set (Space × Space)) : Set Space := Prod.fst '' f

/-- The edges of a set of darts. -/
def edgesOf (f : Set (Space × Space)) : Set (Set Space) :=
  (fun p => ({p.1, p.2} : Set Space)) '' f

/-- A part of a fan is a fan. -/
theorem fan_subset (hfan : FAN 0 V E) {V' : Set Space} {E' : Set (Set Space)} (hV : V' ⊆ V)
    (hE : E' ⊆ E) (hU : ⋃₀ E' ⊆ V') (hne : V'.Nonempty) : FAN 0 V' E' := by
  obtain ⟨-, hg, ⟨hfin, -⟩, h2, h6, h7⟩ := hfan
  refine ⟨hU, fun e he => hg e (hE he), ⟨hfin.subset hV, ?_⟩, fun h => h2 (hV h),
    fun e he => h6 e (hE he), fun e1 e2 h1 h2' => h7 e1 e2 ?_ ?_⟩
  · intro h
    obtain ⟨x, hx⟩ := hne
    exact h hx
  · rcases h1 with h | ⟨v, hv, rfl⟩
    · exact Or.inl (hE h)
    · exact Or.inr ⟨v, hV hv, rfl⟩
  · rcases h2' with h | ⟨v, hv, rfl⟩
    · exact Or.inl (hE h)
    · exact Or.inr ⟨v, hV hv, rfl⟩

/-- The nodes and edges of a face form a fan. -/
theorem face_fan (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {d0 : Space × Space}
    (hd0 : d0 ∈ dartsOfHyp E V) :
    FAN 0 (nodesOf (orbitMap (ffOfHyp 0 V E) d0)) (edgesOf (orbitMap (ffOfHyp 0 V E) d0)) := by
  obtain ⟨hfinD, -, -, hperm, -⟩ := HYP_is_hypermap (x := 0) hfan
  have hsub := orbit_subset hperm hd0
  refine fan_subset hfan ?_ ?_ ?_ ⟨d0.1, d0, ⟨0, le_rfl, rfl⟩, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (dart_edge hfan hfs (v := p.1) (u := p.2) (hsub hp)).2.1
  · rintro _ ⟨p, hp, rfl⟩
    exact (dart_edge hfan hfs (v := p.1) (u := p.2) (hsub hp)).1
  · rintro x ⟨_, ⟨p, hp, rfl⟩, hx⟩
    rcases hx with h | h
    · exact ⟨p, hp, h.symm⟩
    · refine ⟨ffOfHyp 0 V E p, orbit_ff hfan hd0 hp, ?_⟩
      rw [mem_singleton_iff.1 h]
      exact ff_fst (hsub hp)

/-- In the fan of a face, the neighbours of a node are the nodes before and after it. -/
theorem face_EE (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {d0 : Space × Space}
    (hd0 : d0 ∈ dartsOfHyp E V) {a b t : Space} (hp : (a, b) ∈ orbitMap (ffOfHyp 0 V E) d0)
    (hF : ffOfHyp 0 V E (a, b) = (b, t)) :
    EE b (edgesOf (orbitMap (ffOfHyp 0 V E) d0)) = {a, t} := by
  have hFo : ffOfHyp 0 V E (a, b) ∈ orbitMap (ffOfHyp 0 V E) d0 := orbit_ff hfan hd0 hp
  ext w
  constructor
  · rintro ⟨p, hp', he⟩
    have he' : ({p.1, p.2} : Set Space) = {b, w} := he
    rcases pair_eq_pair_iff.1 he' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hpe : p = ffOfHyp 0 V E (a, b) := face_fst_injOn hfan hfs hd0 hp' hFo
        (show p.1 = (ffOfHyp 0 V E (a, b)).1 by rw [hF]; exact h1)
      right
      show w = t
      rw [← h2, hpe, hF]
    · have hpe : p = (a, b) := face_snd_injOn hfan hfs hd0 hp' hp h2
      left
      rw [← h1, hpe]
  · rintro (h | h)
    · rw [h]
      exact ⟨(a, b), hp, pair_comm _ _⟩
    · rw [mem_singleton_iff.1 h]
      exact ⟨(b, t), by rw [← hF]; exact hFo, rfl⟩

/-- The face maps of the fan and of the fan of a face agree on the face. -/
theorem face_ff_eq (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {d0 p : Space × Space}
    (hd0 : d0 ∈ dartsOfHyp E V) (hp : p ∈ orbitMap (ffOfHyp 0 V E) d0) :
    ffOfHyp 0 (nodesOf (orbitMap (ffOfHyp 0 V E) d0)) (edgesOf (orbitMap (ffOfHyp 0 V E) d0)) p =
      ffOfHyp 0 V E p := by
  obtain ⟨hfinD, -, -, hperm, -⟩ := HYP_is_hypermap (x := 0) hfan
  obtain ⟨a, b⟩ := p
  obtain ⟨t, hF, -, hT, -⟩ := face_step hfan hfs (orbit_subset hperm hd0 hp)
  have hfan' := face_fan hfan hfs hd0
  have hE' : ({a, b} : Set Space) ∈ edgesOf (orbitMap (ffOfHyp 0 V E) d0) := ⟨(a, b), hp, rfl⟩
  obtain ⟨t', hF', ht', hcyc⟩ := ff_dart hfan' hE'
  rw [hF, hF']
  have hEE := face_EE hfan hfs hd0 hp hF
  have hW : CyclicAt 0 b {a, t} := hEE ▸ fan_cyclicAt hfan' b
  rw [hEE] at ht' hcyc
  have hat : a ≠ t := by
    rintro rfl
    rw [show triple b a a = 0 by tr] at hT
    exact lt_irrefl _ hT
  rcases ht' with h1 | h1
  · rw [h1] at hcyc
    exact absurd hcyc (azimCycle_spec hW (by simp)
      (fun h => hat (mem_singleton_iff.1 (h (show t ∈ ({a, t} : Set Space) by simp))).symm)).1
  · rw [mem_singleton_iff.1 h1]

theorem face_orbit_eq (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {d0 : Space × Space}
    (hd0 : d0 ∈ dartsOfHyp E V) :
    orbitMap (ffOfHyp 0 (nodesOf (orbitMap (ffOfHyp 0 V E) d0))
      (edgesOf (orbitMap (ffOfHyp 0 V E) d0))) d0 = orbitMap (ffOfHyp 0 V E) d0 := by
  have key : ∀ n : ℕ, (ffOfHyp 0 (nodesOf (orbitMap (ffOfHyp 0 V E) d0))
      (edgesOf (orbitMap (ffOfHyp 0 V E) d0)))^[n] d0 = (ffOfHyp 0 V E)^[n] d0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ih]
      exact face_ff_eq hfan hfs hd0 ⟨n, Nat.zero_le _, rfl⟩
  ext q
  constructor
  · rintro ⟨n, -, rfl⟩; exact ⟨n, Nat.zero_le _, key n⟩
  · rintro ⟨n, -, rfl⟩; exact ⟨n, Nat.zero_le _, (key n).symm⟩

/-- A face of a fully surrounded fan is a face of the hypermap of the fan of its own nodes and
edges: the second condition of `local_fan`. -/
theorem face_is_face (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {d0 : Space × Space}
    (hd0 : d0 ∈ dartsOfHyp E V) :
    ∃ x ∈ (hypermapOf (HYP 0 (nodesOf (orbitMap (ffOfHyp 0 V E) d0))
        (edgesOf (orbitMap (ffOfHyp 0 V E) d0)))).dart,
      orbitMap (ffOfHyp 0 V E) d0 = (hypermapOf (HYP 0 (nodesOf (orbitMap (ffOfHyp 0 V E) d0))
        (edgesOf (orbitMap (ffOfHyp 0 V E) d0)))).face x := by
  obtain ⟨hd, -, -, hf⟩ := ELMS_OF_HYPERMAP_HYP (face_fan hfan hfs hd0)
  refine ⟨d0, ?_, ?_⟩
  · rw [hd]
    exact Or.inl ⟨d0, ⟨0, le_rfl, rfl⟩, rfl⟩
  · unfold Hypermap.face
    rw [hf]
    exact (face_orbit_eq hfan hfs hd0).symm

end Kepler.Sample
