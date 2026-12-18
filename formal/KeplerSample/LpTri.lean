/-
Sample port, stage 6 of `linear_programming_results`: the darts of a face with three darts
(`formal_lp/hypermap/ineqs/lp_ineqs_proofs.vhl`, sections `Dart3` and `Dart3_more`).

A face with three darts of a fan with `lp_fan` is `(v, w)`, `(w, c)`, `(c, v)`.

* `Hypermap.inv_face_left`, `fInv_fFan`;
* `tri_struct`: the three darts of the face, with the face map and its inverse;
* `tri_vals`: the lengths at the three darts;
* `y4'_eq_y4`, `dart3_yf_eq`, `dart3_y_invf_eq`;
* `dart3_azim_fan_eq_dih_y`, `dart3_rhazim_fan_eq_rhazim`, `dart3_azim2_fan_eq_dih2_y`,
  `dart3_azim3_fan_eq_dih3_y`, `dart3_rhazim2_fan_eq_rhazim2`, `dart3_rhazim3_fan_eq_rhazim3`;
* `tri_face_eq`, `dart3_sol_fan_eq_sol`.
-/
import KeplerSample.LpNonlin
import KeplerSample.LocalDih
import KeplerSample.QuadA

namespace Kepler.Sample
open Set Function Real

/-- The inverse of the face map after the face map. -/
theorem Hypermap.inv_face_left {α : Type*} [Nonempty α] (H : Hypermap α) (d : α) :
    inverseFn H.faceMap (H.faceMap d) = d :=
  H.face_permutes.2.1 (H.face_inv (H.faceMap d))

variable {V : Set Space} {E : Set (Set Space)}

theorem fInv_fFan (d : Space × Space) : fInvFan V E (fFan V E d) = d :=
  Hypermap.inv_face_left _ d

/-- The three darts of a face with three darts. -/
theorem tri_struct (h : lpFan V E) {v w : Space} (hd : (v, w) ∈ dartsOfHyp E V)
    (h3 : ((hypermapOfFan V E).face (v, w)).ncard = 3) :
    ∃ c, (w, c) ∈ dartsOfHyp E V ∧ (c, v) ∈ dartsOfHyp E V ∧
      fFan V E (v, w) = (w, c) ∧ fFan V E (w, c) = (c, v) ∧ fFan V E (c, v) = (v, w) ∧
      fInvFan V E (v, w) = (c, v) ∧ fInvFan V E (c, v) = (w, c) ∧
      fInvFan V E (w, c) = (v, w) := by
  have hF : fFan V E = ffOfHyp 0 V E := (fan_elms h.1).2.2.2
  have h3' : (orbitMap (fFan V E) (v, w)).ncard = 3 := h3
  rw [hF] at h3'
  have hD : FaceData V E (v, w) (orbitMap (ffOfHyp 0 V E) (v, w))
      (nodesOf (orbitMap (ffOfHyp 0 V E) (v, w)))
      (edgesOf (orbitMap (ffOfHyp 0 V E) (v, w))) := ⟨h.1, h.2.1, hd, rfl, rfl, rfl⟩
  obtain ⟨K, hcard, -, hper, -⟩ := hD.period
  obtain rfl : K = 2 := by omega
  have hper3 : ffOfHyp 0 V E (ffOfHyp 0 V E (ffOfHyp 0 V E (v, w))) = (v, w) :=
    hper _ hD.mem0
  rw [← hF] at hper3
  have h1D := fFan_mem h.1 hd
  have h2D := fFan_mem h.1 h1D
  obtain ⟨c, hc⟩ : ∃ c, c = (fFan V E (v, w)).2 := ⟨_, rfl⟩
  have e1 : fFan V E (v, w) = (w, c) := by
    refine Prod.ext ?_ hc.symm
    rw [hF]
    exact ff_fst hd
  rw [e1] at h1D h2D hper3
  have e2a : (fFan V E (w, c)).1 = c := by
    rw [hF]
    exact ff_fst h1D
  have e2b : (fFan V E (w, c)).2 = v := by
    have := ff_fst h2D
    rw [← hF, hper3] at this
    exact this.symm
  have e2 : fFan V E (w, c) = (c, v) := Prod.ext e2a e2b
  rw [e2] at h2D hper3
  refine ⟨c, h1D, h2D, e1, e2, hper3, ?_, ?_, ?_⟩
  · rw [← hper3]
    exact fInv_fFan _
  · rw [← e2]
    exact fInv_fFan _
  · rw [← e1]
    exact fInv_fFan _

/-- The lengths at a dart, from the darts before and after it in the face. -/
theorem ys_of {a b p q : Space} (hinv : fInvFan V E (a, b) = (p, a))
    (hf : fFan V E (a, b) = (b, q)) :
    y3Fan V E (a, b) = ‖p‖ ∧ y4Fan V E (a, b) = dist b q ∧ y5Fan V E (a, b) = dist p a ∧
      y4'Fan V E (a, b) = dist b p := by
  unfold y3Fan y4Fan y5Fan y4'Fan yeFan
  rw [hinv, hf]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The lengths at the three darts of a face with three darts. -/
theorem tri_vals (h : lpFan V E) {v w : Space} (hd : (v, w) ∈ dartsOfHyp E V)
    (h3 : ((hypermapOfFan V E).face (v, w)).ncard = 3) :
    ∃ c, (w, c) ∈ dartsOfHyp E V ∧ (c, v) ∈ dartsOfHyp E V ∧
      fFan V E (v, w) = (w, c) ∧ fInvFan V E (v, w) = (c, v) ∧
      (y3Fan V E (v, w) = ‖c‖ ∧ y4Fan V E (v, w) = dist w c ∧ y5Fan V E (v, w) = dist c v ∧
        y4'Fan V E (v, w) = dist w c) ∧
      (y3Fan V E (w, c) = ‖v‖ ∧ y4Fan V E (w, c) = dist c v ∧ y5Fan V E (w, c) = dist v w ∧
        y4'Fan V E (w, c) = dist c v) ∧
      (y3Fan V E (c, v) = ‖w‖ ∧ y4Fan V E (c, v) = dist v w ∧ y5Fan V E (c, v) = dist w c ∧
        y4'Fan V E (c, v) = dist v w) := by
  obtain ⟨c, m1, m2, f1, f2, f3, i1, i2, i3⟩ := tri_struct h hd h3
  exact ⟨c, m1, m2, f1, i1, ys_of i1 f1, ys_of i3 f2, ys_of i2 f3⟩

section dart
variable {d : Space × Space}

/-- `y4'_eq_y4`. -/
theorem y4'_eq_y4 (h : lpFan V E) (hd : d ∈ dartsOfHyp E V)
    (h3 : ((hypermapOfFan V E).face d).ncard = 3) : y4'Fan V E d = y4Fan V E d := by
  obtain ⟨v, w⟩ := d
  obtain ⟨c, -, -, -, -, ⟨-, a4, -, a4'⟩, -, -⟩ := tri_vals h hd h3
  rw [a4, a4']

/-- `dart3_yf_eq`. -/
theorem dart3_yf_eq (h : lpFan V E) (hd : d ∈ dartsOfHyp E V)
    (h3 : ((hypermapOfFan V E).face d).ncard = 3) :
    y1Fan (fFan V E d) = y2Fan d ∧ y2Fan (fFan V E d) = y3Fan V E d ∧
      y3Fan V E (fFan V E d) = y1Fan d ∧ y4Fan V E (fFan V E d) = y5Fan V E d ∧
      y5Fan V E (fFan V E d) = y6Fan d ∧ y6Fan (fFan V E d) = y4Fan V E d := by
  obtain ⟨v, w⟩ := d
  obtain ⟨c, -, -, f1, -, ⟨a3, a4, a5, -⟩, ⟨b3, b4, b5, -⟩, -⟩ := tri_vals h hd h3
  rw [f1, a3, a4, a5, b3, b4, b5]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `dart3_y_invf_eq`. -/
theorem dart3_y_invf_eq (h : lpFan V E) (hd : d ∈ dartsOfHyp E V)
    (h3 : ((hypermapOfFan V E).face d).ncard = 3) :
    y1Fan (fInvFan V E d) = y3Fan V E d ∧ y2Fan (fInvFan V E d) = y1Fan d ∧
      y3Fan V E (fInvFan V E d) = y2Fan d ∧ y4Fan V E (fInvFan V E d) = y6Fan d ∧
      y5Fan V E (fInvFan V E d) = y4Fan V E d ∧ y6Fan (fInvFan V E d) = y5Fan V E d := by
  obtain ⟨v, w⟩ := d
  obtain ⟨c, -, -, -, i1, ⟨a3, a4, a5, -⟩, -, ⟨c3, c4, c5, -⟩⟩ := tri_vals h hd h3
  rw [i1, a3, a4, a5, c3, c4, c5]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `dart3_azim_fan_eq_dih_y`. -/
theorem dart3_azim_fan_eq_dih_y (h : lpFan V E) (hd : d ∈ dartsOfHyp E V)
    (h3 : ((hypermapOfFan V E).face d).ncard = 3) :
    azimDart V E d = Flyspeck.dih_y (y1Fan d) (y2Fan d) (y3Fan V E d) (y4Fan V E d)
      (y5Fan V E d) (y6Fan d) := by
  rw [azim_fan_eq_dih_y h hd, y4'_eq_y4 h hd h3]

/-- `dart3_rhazim_fan_eq_rhazim`. -/
theorem dart3_rhazim_fan_eq_rhazim (h : lpFan V E) (hd : d ∈ dartsOfHyp E V)
    (h3 : ((hypermapOfFan V E).face d).ncard = 3) :
    rhazimFan V E d = Flyspeck.rhazim (y1Fan d) (y2Fan d) (y3Fan V E d) (y4Fan V E d)
      (y5Fan V E d) (y6Fan d) := by
  rw [rhazim_fan_eq_rhazim h hd, y4'_eq_y4 h hd h3]

/-- `dart3_azim2_fan_eq_dih2_y`. -/
theorem dart3_azim2_fan_eq_dih2_y (h : lpFan V E) (hd : d ∈ dartsOfHyp E V)
    (h3 : ((hypermapOfFan V E).face d).ncard = 3) :
    azim2Fan V E d = Flyspeck.dih2_y (y1Fan d) (y2Fan d) (y3Fan V E d) (y4Fan V E d)
      (y5Fan V E d) (y6Fan d) := by
  obtain ⟨v, w⟩ := d
  obtain ⟨c, m1, -, f1, -, ⟨a3, a4, a5, -⟩, ⟨b3, -, b5, b4'⟩, -⟩ := tri_vals h hd h3
  unfold azim2Fan Flyspeck.dih2_y
  rw [f1, azim_fan_eq_dih_y h m1, a3, a4, a5, b3, b5, b4']
  exact dih_y_sym _ _ _ _ _ _

/-- `dart3_azim3_fan_eq_dih3_y`. -/
theorem dart3_azim3_fan_eq_dih3_y (h : lpFan V E) (hd : d ∈ dartsOfHyp E V)
    (h3 : ((hypermapOfFan V E).face d).ncard = 3) :
    azim3Fan V E d = Flyspeck.dih3_y (y1Fan d) (y2Fan d) (y3Fan V E d) (y4Fan V E d)
      (y5Fan V E d) (y6Fan d) := by
  obtain ⟨v, w⟩ := d
  obtain ⟨c, -, m2, -, i1, ⟨a3, a4, a5, -⟩, -, ⟨c3, -, c5, c4'⟩⟩ := tri_vals h hd h3
  unfold azim3Fan Flyspeck.dih3_y
  rw [i1, azim_fan_eq_dih_y h m2, a3, a4, a5, c3, c5, c4']
  rfl

/-- `dart3_rhazim2_fan_eq_rhazim2`. -/
theorem dart3_rhazim2_fan_eq_rhazim2 (h : lpFan V E) (hd : d ∈ dartsOfHyp E V)
    (h3 : ((hypermapOfFan V E).face d).ncard = 3) :
    rhazim2Fan V E d = Flyspeck.rhazim2 (y1Fan d) (y2Fan d) (y3Fan V E d) (y4Fan V E d)
      (y5Fan V E d) (y6Fan d) := by
  obtain ⟨v, w⟩ := d
  obtain ⟨c, m1, -, f1, -, ⟨a3, a4, a5, -⟩, ⟨b3, -, b5, b4'⟩, -⟩ := tri_vals h hd h3
  unfold rhazim2Fan Flyspeck.rhazim2 Flyspeck.node2_y
  rw [f1, rhazim_fan_eq_rhazim h m1, a3, a4, a5, b3, b5, b4']
  rfl

/-- `dart3_rhazim3_fan_eq_rhazim3`. -/
theorem dart3_rhazim3_fan_eq_rhazim3 (h : lpFan V E) (hd : d ∈ dartsOfHyp E V)
    (h3 : ((hypermapOfFan V E).face d).ncard = 3) :
    rhazim3Fan V E d = Flyspeck.rhazim3 (y1Fan d) (y2Fan d) (y3Fan V E d) (y4Fan V E d)
      (y5Fan V E d) (y6Fan d) := by
  obtain ⟨v, w⟩ := d
  obtain ⟨c, -, m2, -, i1, ⟨a3, a4, a5, -⟩, -, ⟨c3, -, c5, c4'⟩⟩ := tri_vals h hd h3
  unfold rhazim3Fan Flyspeck.rhazim3 Flyspeck.node3_y
  rw [i1, rhazim_fan_eq_rhazim h m2, a3, a4, a5, c3, c5, c4']
  rfl

end dart

/-- A face with three darts as a set. -/
theorem tri_face_eq {v w c : Space} (f1 : fFan V E (v, w) = (w, c))
    (f2 : fFan V E (w, c) = (c, v)) (f3 : fFan V E (c, v) = (v, w)) :
    (hypermapOfFan V E).face (v, w) = {(v, w), (w, c), (c, v)} := by
  have hall : ∀ n : ℕ, (fFan V E)^[n] (v, w) ∈
      ({(v, w), (w, c), (c, v)} : Set (Space × Space)) := by
    intro n
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [iterate_succ_apply']
      rcases ih with e | e | e
      · rw [e, f1]
        exact Or.inr (Or.inl rfl)
      · rw [e, f2]
        exact Or.inr (Or.inr rfl)
      · rw [e, f3]
        exact Or.inl rfl
  ext x
  constructor
  · intro hx
    obtain ⟨n, rfl⟩ := mem_orbitMap.1 hx
    exact hall n
  · rintro (rfl | rfl | rfl)
    · exact mem_orbitMap.2 ⟨0, rfl⟩
    · exact mem_orbitMap.2 ⟨1, f1⟩
    · exact mem_orbitMap.2 ⟨2, by
        show fFan V E (fFan V E (v, w)) = (c, v)
        rw [f1, f2]⟩

/-- `dart3_sol_fan_eq_sol`. -/
theorem dart3_sol_fan_eq_sol (h : lpFan V E) {d : Space × Space} (hd : d ∈ dartsOfHyp E V)
    (h3 : ((hypermapOfFan V E).face d).ncard = 3) :
    solFan V E ((hypermapOfFan V E).face d) = Flyspeck.sol_y (y1Fan d) (y2Fan d) (y3Fan V E d)
      (y4Fan V E d) (y5Fan V E d) (y6Fan d) := by
  obtain ⟨v, w⟩ := d
  obtain ⟨c, m1, m2, f1, f2, f3, i1, i2, i3⟩ := tri_struct h hd h3
  obtain ⟨a3, a4, a5, a4'⟩ := ys_of i1 f1
  obtain ⟨b3, b4, b5, b4'⟩ := ys_of i3 f2
  obtain ⟨c3, c4, c5, c4'⟩ := ys_of i2 f3
  have hf : (hypermapOfFan V E).face (v, w) ∈ (hypermapOfFan V E).faceSet :=
    ⟨(v, w), by rw [(fan_elms h.1).1]; exact hd, rfl⟩
  have hs := sol_sum h hf
  have hvw : v ≠ w := fan_dart_ne h hd
  have hwc : w ≠ c := fan_dart_ne h m1
  have hcv : c ≠ v := fan_dart_ne h m2
  have n1 : (v, w) ∉ ({(w, c), (c, v)} : Set (Space × Space)) := by
    rintro (e | e)
    · exact hvw (congrArg Prod.fst e)
    · exact hcv (congrArg Prod.fst e).symm
  have n2 : (w, c) ≠ (c, v) := fun e => hwc (congrArg Prod.fst e)
  rw [h3, tri_face_eq f1 f2 f3, finsum_mem_insert _ n1 (toFinite _), finsum_mem_pair n2,
    azim_fan_eq_dih_y h hd, azim_fan_eq_dih_y h m1, azim_fan_eq_dih_y h m2, a3, a4', a5, b3,
    b4', b5, c3, c4', c5] at hs
  unfold Flyspeck.sol_y
  rw [a3, a4, a5, tri_face_eq f1 f2 f3]
  have e1 : y1Fan (v, w) = ‖v‖ := rfl
  have e2 : y2Fan (v, w) = ‖w‖ := rfl
  have e6 : y6Fan (v, w) = dist v w := rfl
  have e1' : y1Fan (w, c) = ‖w‖ := rfl
  have e2' : y2Fan (w, c) = ‖c‖ := rfl
  have e6' : y6Fan (w, c) = dist w c := rfl
  have e1'' : y1Fan (c, v) = ‖c‖ := rfl
  have e2'' : y2Fan (c, v) = ‖v‖ := rfl
  have e6'' : y6Fan (c, v) = dist c v := rfl
  rw [e1, e2, e6, e1', e2', e6', e1'', e2'', e6''] at hs
  rw [e1, e2, e6]
  push_cast at hs
  linarith

end Kepler.Sample
