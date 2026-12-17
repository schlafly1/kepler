/-
Sample port, stage 22 of `restricted_hypermaps_are_planegraphs_v4`: the order of the darts
`ytrans i` and `ztrans i` along the face of `x` (four conclusions of `assumption_setK10`,
`tame/reduction4.hl`).

The darts are `ytrans i = f^[a i] x` and `ztrans i = f^[b i] x` with
`0 < a 0 < b 0 ≤ a 1 < b 1 ≤ ... ≤ n`, `n` the length of the face of `x`.

* `marked_step`: the marked list after one more step;
* `chain_exp`: the exponent of `ztrans i`;
* `chain_lM`: a loop that follows the face of `x` for `b` darts has `b ≤ l'm + 1`;
* `lM_mono`;
* `face_idx`: `indexf` in the face of `x`;
* `face_order`: the four inequalities.
-/
import KeplerSample.SplitStep

namespace Kepler.Sample
open Set Function

theorem marked_step {L : List (List ℕ)} (ta : TransformAssumption L) (hg : GoodList L)
    (hn : GoodListNodes L) {N : List (List (ℕ × ℕ))} {r : List (ℕ × ℕ)} {x : ℕ × ℕ}
    (hm : MarkedList L N r x) (i : ℕ) :
    MarkedList L (transformList L x (ntrans L N r x i, rtrans L N r x i)).1
        (transformList L x (ntrans L N r x i, rtrans L N r x i)).2 x ∧
      rtrans L N r x (i + 1) = (transformList L x (ntrans L N r x i, rtrans L N r x i)).2 := by
  have hmi' := AQIUNPP3 ta hg hn hm (i + 1)
  have e1 : ntrans L N r x (i + 1) =
      (transformList L x (ntrans L N r x i, rtrans L N r x i)).1 := by
    simp only [ntrans, rtrans, iterate_succ_apply', Prod.mk.eta]
  have e2 : rtrans L N r x (i + 1) =
      (transformList L x (ntrans L N r x i, rtrans L N r x i)).2 := by
    simp only [ntrans, rtrans, iterate_succ_apply', Prod.mk.eta]
  rw [e1, e2] at hmi'
  exact ⟨hmi', e2⟩

section
variable {L : List (List ℕ)} {N : List (List (ℕ × ℕ))} {r : List (ℕ × ℕ)} {x : ℕ × ℕ}

/-- The exponent of `ztrans i`: the loop after one more step follows the face of `x` up to
`ztrans i`. -/
theorem chain_exp (ta : TransformAssumption L) (hg : GoodList L) (hn : GoodListNodes L)
    (hm : MarkedList L N r x) {i : ℕ} (hi : i < transformCount L N r x) :
    ∃ b, ztrans L N r x i = (fList L)^[b] x ∧ lM L (rtrans L N r x i) x + 1 < b ∧
      b ≤ (findFace L x).length ∧ lM L (rtrans L N r x i) x + 1 < (findFace L x).length ∧
      ∀ k ≤ b, (nextEl (rtrans L N r x (i + 1)))^[k] x = (fList L)^[k] x := by
  have hmi := AQIUNPP3 ta hg hn hm i
  have hnfi : ¬ FinalList L (rtrans L N r x i) := by
    intro hfin
    have : transformCount L N r x ≤ i := Nat.sInf_le hfin
    omega
  obtain ⟨hmi', e2⟩ := marked_step ta hg hn hm i
  obtain ⟨-, -, q, key, hzq, hnew, -⟩ := trans_chain2 hg hmi hnfi hmi'
  obtain ⟨-, hnormi, hrNi, hxri, -, hnexti, -⟩ := hmi
  have hrn := (List.nodup_flatten.1 hnormi.1).1 _ hrNi
  obtain ⟨hch, -, hlen⟩ := lM_facts hrn hxri hnexti hnfi
  have hxd : x ∈ dartsOfList L := (hnormi.2.2.2.1 _ hrNi x hxri).1
  obtain ⟨hFn, hxF, -, hit⟩ := face_iter hg hxd
  have hpos : 0 < (findFace L x).length := List.length_pos_of_mem hxF
  have hxn : (fList L)^[(findFace L x).length] x = x := by
    rw [(hit _).1]
    exact nextEl_iter_len hFn hxF
  have han : lM L (rtrans L N r x i) x + 1 < (findFace L x).length := by
    by_contra hc
    have e := hch (findFace L x).length (by omega)
    rw [hxn] at e
    have := nextEl_iter_inj hrn hxri (k := (findFace L x).length) (k' := 0) (by omega)
      (by omega) e
    omega
  refine ⟨lM L (rtrans L N r x i) x + 2 + q, hzq, by omega, ?_, han, ?_⟩
  · by_contra hc
    have h := hnew ((findFace L x).length - (lM L (rtrans L N r x i) x + 2)) (by omega)
    rw [show lM L (rtrans L N r x i) x + 2 +
        ((findFace L x).length - (lM L (rtrans L N r x i) x + 2)) = (findFace L x).length
      by omega, hxn] at h
    exact h (List.mem_flatten.2 ⟨_, hrNi, hxri⟩)
  · rw [e2]
    exact key

/-- A loop that follows the face of `x` for `b` darts has `b ≤ l'm + 1`. -/
theorem chain_lM {R : List (ℕ × ℕ)} (hrn : R.Nodup) (hx : x ∈ R)
    (hnext : nextEl R x = fList L x) (hnf : ¬ FinalList L R) {b : ℕ}
    (h : ∀ k ≤ b, (nextEl R)^[k] x = (fList L)^[k] x) : b ≤ lM L R x + 1 := by
  obtain ⟨-, hdep, -⟩ := lM_facts hrn hx hnext hnf
  by_contra hc
  apply hdep
  rw [h _ (by omega), h _ (by omega)]
  exact iterate_succ_apply' _ _ _

theorem lM_mono (ta : TransformAssumption L) (hg : GoodList L) (hn : GoodListNodes L)
    (hm : MarkedList L N r x) : ∀ i, i < transformCount L N r x →
    lM L (rtrans L N r x 0) x ≤ lM L (rtrans L N r x i) x ∧
      ∀ b, (∀ k ≤ b, (nextEl (rtrans L N r x i))^[k] x = (fList L)^[k] x) →
        b ≤ lM L (rtrans L N r x i) x + 1 := by
  have hlm : ∀ i, i < transformCount L N r x → ∀ b,
      (∀ k ≤ b, (nextEl (rtrans L N r x i))^[k] x = (fList L)^[k] x) →
        b ≤ lM L (rtrans L N r x i) x + 1 := by
    intro i hi b hb
    obtain ⟨-, hnormi, hrNi, hxri, -, hnexti, -⟩ := AQIUNPP3 ta hg hn hm i
    have hnfi : ¬ FinalList L (rtrans L N r x i) := by
      intro hfin
      have : transformCount L N r x ≤ i := Nat.sInf_le hfin
      omega
    exact chain_lM ((List.nodup_flatten.1 hnormi.1).1 _ hrNi) hxri hnexti hnfi hb
  intro i
  induction i with
  | zero => exact fun hi => ⟨Nat.le_refl _, hlm 0 hi⟩
  | succ i ih =>
    intro hi
    refine ⟨?_, hlm _ hi⟩
    obtain ⟨b, -, hab, -, -, hchain⟩ := chain_exp ta hg hn hm (i := i) (by omega)
    have h1 := (ih (by omega)).1
    have h2 := hlm _ hi b hchain
    omega

/-- `indexf` in the face of `x`. -/
theorem face_idx (hg : GoodList L) (hxd : x ∈ dartsOfList L) {e e' : ℕ} (h : e ≤ e')
    (hlt : e' - e < (findFace L x).length) :
    indexf ((fList L)^[e] x) ((fList L)^[e'] x) (findFace L x) = e' - e := by
  obtain ⟨hFn, hxF, -, hit⟩ := face_iter hg hxd
  have h1 := indexf_iter hFn (hit e).2 hlt
  have e2 : (nextEl (findFace L x))^[e' - e] ((fList L)^[e] x) = (fList L)^[e'] x := by
    rw [(hit e).1, ← iterate_add_apply, Nat.sub_add_cancel h]
    exact ((hit e').1).symm
  rw [e2] at h1
  exact h1

/-- The order of the darts `ytrans i` and `ztrans i` along the face of `x`. -/
theorem face_order (ta : TransformAssumption L) (hg : GoodList L) (hn : GoodListNodes L)
    (hm : MarkedList L N r x) (hnf : ¬ FinalList L r) :
    (∀ i, i + 1 < transformCount L N r x →
      indexf (ytrans L N r x 0) (ztrans L N r x i) (findFace L x) ≤
        indexf (ytrans L N r x 0) (ytrans L N r x (i + 1)) (findFace L x)) ∧
    (∀ i, i + 1 < transformCount L N r x →
      indexf (ytrans L N r x 0) (ytrans L N r x (i + 1)) (findFace L x) ≤
        indexf (ytrans L N r x 0) (ztrans L N r x (i + 1)) (findFace L x)) ∧
    indexf (nextEl (findFace L x) x) (ztrans L N r x (transformCount L N r x - 1))
        (findFace L x) ≤ indexf (nextEl (findFace L x) x) x (findFace L x) ∧
    indexf (nextEl (findFace L x) x) (ytrans L N r x 0) (findFace L x) ≤
      indexf (nextEl (findFace L x) x) (ztrans L N r x (transformCount L N r x - 1))
        (findFace L x) := by
  have htc : 0 < transformCount L N r x := by
    rcases Nat.eq_zero_or_pos (transformCount L N r x) with h0 | h0
    · have hf := final_list_transform_count ta hg hn hm
      rw [h0] at hf
      exact absurd hf hnf
    · exact h0
  have hxd : x ∈ dartsOfList L := (hm.2.1.2.2.2.1 r hm.2.2.1 x hm.2.2.2.1).1
  obtain ⟨hFn, hxF, -, hit⟩ := face_iter hg hxd
  have hxn : (fList L)^[(findFace L x).length] x = x := by
    rw [(hit _).1]
    exact nextEl_iter_len hFn hxF
  have hy : ∀ j, ytrans L N r x j = (fList L)^[lM L (rtrans L N r x j) x + 1] x := fun _ => rfl
  have hfx : nextEl (findFace L x) x = (fList L)^[1] x := rfl
  refine ⟨fun i hi => ?_, fun i hi => ?_, ?_, ?_⟩
  · obtain ⟨b, hz, hab, hbn, han, hchain⟩ := chain_exp ta hg hn hm (i := i) (by omega)
    obtain ⟨b', -, -, -, han', -⟩ := chain_exp ta hg hn hm hi
    have h1 := (lM_mono ta hg hn hm i (by omega)).1
    have h2 := (lM_mono ta hg hn hm (i + 1) hi).2 b hchain
    rw [hy 0, hy (i + 1), hz, face_idx hg hxd (by omega) (by omega),
      face_idx hg hxd (by omega) (by omega)]
    omega
  · obtain ⟨b', hz, hab, hbn, han, -⟩ := chain_exp ta hg hn hm hi
    have h1 := (lM_mono ta hg hn hm (i + 1) hi).1
    rw [hy 0, hy (i + 1), hz, face_idx hg hxd (by omega) (by omega),
      face_idx hg hxd (by omega) (by omega)]
    omega
  · obtain ⟨b, hz, hab, hbn, han, -⟩ :=
      chain_exp ta hg hn hm (i := transformCount L N r x - 1) (by omega)
    have h2 := face_idx hg hxd (e := 1) (e' := (findFace L x).length) (by omega) (by omega)
    rw [hxn] at h2
    rw [hfx, hz, face_idx hg hxd (by omega) (by omega), h2]
    omega
  · obtain ⟨b, hz, hab, hbn, han, -⟩ :=
      chain_exp ta hg hn hm (i := transformCount L N r x - 1) (by omega)
    have h1 := (lM_mono ta hg hn hm (transformCount L N r x - 1) (by omega)).1
    rw [hfx, hy 0, hz, face_idx hg hxd (by omega) (by omega),
      face_idx hg hxd (by omega) (by omega)]
    omega

end

end Kepler.Sample
