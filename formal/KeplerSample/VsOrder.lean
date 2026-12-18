/-
Sample port, stage 26 of `restricted_hypermaps_are_planegraphs_v4`: the vertices of
`dest_triple_full` of the core triples come in increasing position along the core (a conclusion
of `assumption_setK10`, `tame/reduction5.hl`).

The way `v, y_0, z_0, y_1, z_1, ..., z_(k-1), x.1` along the vertices of the cut darts goes once
around the core of `r`.  The core after `i + 1` steps and the core of `r` have the same stretch
from the vertex of `ztrans i` to the vertex of `x`.

* `iter_rot`, `iter_prefix`, `order3`: lists;
* `to_x`: positions in the core from the vertex after `x`;
* `core_step_order`: one step: the vertex of `l'y` is before the vertex of `l'z`, and the old
  and the new core have the same stretch from the vertex of `l'z` to the vertex of `x`;
* `seq_step`, `seq_pos`, `seq_ct`, `seq_idx`, `seq_chain`, `seq_total`: the steps together;
* `cgap_tele`;
* `vs_sorted`.
-/
import KeplerSample.DestSorted

namespace Kepler.Sample
open Set Function

section lists
variable {γ : Type}

theorem iter_rot {s W : List γ} (hs : s.Nodup) (hrot : Tame.Rot s W) {a : γ} (ha : a ∈ s)
    (t : ℕ) : (nextEl W)^[t] a = (nextEl s)^[t] a := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih]
    exact nextEl_rot hs hrot (nextEl_iter_mem hs ha t)

/-- The first part of a rotation of `s`, by iterates of `nextEl s`. -/
theorem iter_prefix {s P Q : List γ} (hs : s.Nodup) (hrot : Tame.Rot s (P ++ Q)) {a : γ}
    {P' : List γ} (hP : P = a :: P') :
    ∀ t < P.length, P[t]? = some ((nextEl s)^[t] a) := by
  intro t ht
  subst hP
  have hWn := hrot.nodup hs
  have ha : a ∈ s := hrot.mem_iff.2 (by simp)
  have hlen : (a :: P' ++ Q).length = (a :: P').length + Q.length := List.length_append
  have h1 := nextEl_iter hWn (i := 0) (by simp) t
  rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega), List.getElem?_append_left ht] at h1
  rw [h1]
  exact congrArg some (iter_rot hs hrot ha t)

/-- In a rotation `a :: l ++ b :: m`, an element of `b :: m` is not before `b` from `a`. -/
theorem order3 [DecidableEq γ] {s : List γ} (hs : s.Nodup) {a b c0 : γ} {l m : List γ}
    (hrot : Tame.Rot s (a :: l ++ b :: m)) (hc0 : c0 ∈ b :: m) :
    indexf a b s ≤ indexf a c0 s := by
  have hn := hrot.nodup hs
  have ha : a ∈ s := hrot.mem_iff.2 (by simp)
  have hb : b ∈ s := hrot.mem_iff.2 (by simp)
  have hna : a ∉ l ++ b :: m := (List.nodup_cons.1 hn).1
  have hab : a ≠ b := by
    intro e
    exact hna (by simp [e])
  have h1 := between_length hs ha hb hab
  rw [Tame.between_of_rot hs hrot] at h1
  obtain ⟨P, S, e⟩ := List.append_of_mem hc0
  cases P with
  | nil =>
    have : b = c0 := (List.cons.inj e).1
    rw [this]
  | cons p P' =>
    obtain ⟨e1, e2⟩ := List.cons.inj e
    subst e1 e2
    have hrot2 : Tame.Rot s (a :: (l ++ b :: P') ++ c0 :: S) := by simpa using hrot
    have hc : c0 ∈ s := hrot.mem_iff.2 (by simp)
    have hac : a ≠ c0 := by
      intro e
      exact hna (by simp [e])
    have h2 := between_length hs ha hc hac
    rw [Tame.between_of_rot hs hrot2] at h2
    simp only [List.length_append, List.length_cons] at h2
    omega

end lists

/-- The telescoping sum of the way along the triples. -/
theorem cgap_tele (c : List ℕ) (U V Nn F : ℕ → ℕ) : ∀ (m a : ℕ),
    (∀ i, a < i → i ≤ a + m →
      indexf (V (i - 1)) (U i) c + indexf (U i) (V i) c + F i = F (i - 1)) →
    cgap c (V a) ((List.range' (a + 1) m).map fun i => (U i, V i, Nn i)) + F (a + m) = F a := by
  intro m
  induction m with
  | zero =>
    intro a _
    show 0 + F (a + 0) = F a
    rw [Nat.zero_add, Nat.add_zero]
  | succ m ih =>
    intro a h
    have e : List.range' (a + 1) (m + 1) = (a + 1) :: List.range' (a + 1 + 1) m := rfl
    have h1 := ih (a + 1) (fun i hi hi' => h i (by omega) (by omega))
    have h2 := h (a + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at h2
    rw [e, List.map_cons]
    simp only [cgap]
    rw [show a + (m + 1) = a + 1 + m by omega]
    omega

section
variable {L : List (List ℕ)} {N : List (List (ℕ × ℕ))} {r : List (ℕ × ℕ)} {x : ℕ × ℕ}

/-- Positions in the core from the vertex after `x`. -/
theorem to_x (hg : GoodList L) (hend : (hypermapOfList L).IsEdgeNondegenerate)
    (hm : MarkedList L N r x) :
    x.2 ∈ core L r ∧ x.1 ∈ core L r ∧ (core L r).Nodup ∧ 0 < (core L r).length ∧
      ∀ w ∈ core L r,
        indexf x.2 w (core L r) + indexf w x.1 (core L r) = (core L r).length - 1 := by
  have hm0 := hm
  obtain ⟨-, hnorm, hrN, hxr, hsimple, hnext, -⟩ := hm
  have hcn : (core L r).Nodup := hsimple.1 _ (List.mem_map_of_mem hrN)
  have hxd : x ∈ dartsOfList L := (hnorm.2.2.2.1 r hrN x hxr).1
  obtain ⟨h1, h2⟩ := core_step_next hg hend hm0 hxr hnext
  rw [fList_fst hg hxd] at h2
  have hv : x.2 ∈ core L r := by
    rw [← h2]
    exact nextEl_mem hcn h1
  have hp := indexf_prev hcn h1
  rw [h2] at hp
  refine ⟨hv, h1, hcn, List.length_pos_of_mem h1, fun w hw => ?_⟩
  have hlt := (indexf_spec hcn hv hw).1
  have := indexf_add hcn hv hw h1 (by omega)
  omega

/-- One step: the vertex of `l'y` is before the vertex of `l'z` from the vertex after `x`, and
the old and the new core have the same stretch from the vertex of `l'z` to the vertex of
`x`. -/
theorem core_step_order (hg : GoodList L) (hend : (hypermapOfList L).IsEdgeNondegenerate)
    (hm : MarkedList L N r x) (hnf : ¬ FinalList L r)
    (hm' : MarkedList L (transformList L x (N, r)).1 (transformList L x (N, r)).2 x) :
    indexf x.2 (lY L r x).1 (core L r) < indexf x.2 (lZ L N r x).1 (core L r) ∧
      (∀ t ≤ indexf (lZ L N r x).1 x.1 (core L (transformList L x (N, r)).2),
        (nextEl (core L r))^[t] (lZ L N r x).1 =
          (nextEl (core L (transformList L x (N, r)).2))^[t] (lZ L N r x).1) ∧
      indexf (lZ L N r x).1 x.1 (core L r) =
        indexf (lZ L N r x).1 x.1 (core L (transformList L x (N, r)).2) := by
  obtain ⟨A, B, l, s1, hT, hrot, -, -, hxzA, -, hlk, hlz, -⟩ := trans_form_full hg hm hnf hm'
  have hne := yz_fst_ne hg hm hnf hm'
  obtain ⟨hv, hx1, hcn, -, htox⟩ := to_x hg hend hm
  obtain ⟨-, hnorm, hrN, hxr, -, hnext, -⟩ := id hm
  have hrn : r.Nodup := (List.nodup_flatten.1 hnorm.1).1 r hrN
  obtain ⟨m', l', h1, hrotc, -⟩ := core_old hg hend hnorm hrN hrot hne hxzA hnext
  have hm2 := hm'
  rw [hT] at hm2
  have hnorm' : NormalList L
      (Tame.replace r [[lZ L N r x] ++ (A ++ [lY L r x]) ++ l] N ++ [s1]) := hm2.2.1
  have hRN' : [lZ L N r x] ++ (A ++ [lY L r x]) ++ l ∈
      Tame.replace r [[lZ L N r x] ++ (A ++ [lY L r x]) ++ l] N ++ [s1] :=
    List.mem_append_left _ (mem_replace_new (by simp) N hrN)
  have hcnew := core_new hg hend hnorm' hRN' hrn hrot hlk hlz
  rw [h1] at hcnew
  have e2 : (transformList L x (N, r)).2 = [lZ L N r x] ++ (A ++ [lY L r x]) ++ l := by
    rw [hT]
  rw [e2]
  have hcn' : (core L ([lZ L N r x] ++ (A ++ [lY L r x]) ++ l)).Nodup :=
    hm2.2.2.2.2.1.1 _ (List.mem_map_of_mem hRN')
  rw [hcnew] at hcn' ⊢
  have hx1P : x.1 ∈ (lZ L N r x).1 :: m' := by
    rw [← h1]
    exact List.mem_map_of_mem (List.mem_filter.2 ⟨hxzA, decide_eq_true hnext⟩)
  have hU : (lY L r x).1 ∈ core L r := hrotc.mem_iff.2 (by simp)
  have hV : (lZ L N r x).1 ∈ core L r := hrotc.mem_iff.2 (by simp)
  have rc : Tame.Rot (core L r) (((lZ L N r x).1 :: m') ++ ((lY L r x).1 :: l')) :=
    hrotc.trans (Tame.rot_append ((lY L r x).1 :: l') ((lZ L N r x).1 :: m'))
  have rc' : Tame.Rot ((lZ L N r x).1 :: m' ++ (lY L r x).1 :: l.map Prod.fst)
      (((lZ L N r x).1 :: m') ++ ((lY L r x).1 :: l.map Prod.fst)) := Tame.Rot.refl _
  have p1 := iter_prefix hcn rc rfl
  have p2 := iter_prefix hcn' rc' rfl
  obtain ⟨q, hq, eq⟩ := List.getElem_of_mem hx1P
  have hq1 := p1 q hq
  rw [List.getElem?_eq_getElem hq, eq] at hq1
  have hq2 := p2 q hq
  rw [List.getElem?_eq_getElem hq, eq] at hq2
  have hlc : (core L r).length =
      ((lZ L N r x).1 :: m').length + ((lY L r x).1 :: l').length := by
    rw [rc.length_eq, List.length_append]
  have hlc' : ((lZ L N r x).1 :: m' ++ (lY L r x).1 :: l.map Prod.fst).length =
      ((lZ L N r x).1 :: m').length + ((lY L r x).1 :: l.map Prod.fst).length :=
    List.length_append
  have hV' : (lZ L N r x).1 ∈ (lZ L N r x).1 :: m' ++ (lY L r x).1 :: l.map Prod.fst := by
    simp
  have i1 := indexf_iter hcn hV (k := q) (by omega)
  rw [← Option.some.inj hq1] at i1
  have i2 := indexf_iter hcn' hV' (k := q) (by omega)
  rw [← Option.some.inj hq2] at i2
  refine ⟨?_, fun t ht => ?_, i1.trans i2.symm⟩
  · have o := order3 hcn hrotc hx1P
    have a1 := indexf_add hcn hU hV hx1 o
    have tU := htox _ hU
    have tV := htox _ hV
    have h1' : 1 ≤ indexf (lY L r x).1 (lZ L N r x).1 (core L r) := by
      by_contra h0
      exact hne (indexf_eq_zero hcn hU hV (by omega))
    omega
  · rw [i2] at ht
    have a := p1 t (by omega)
    have b := p2 t (by omega)
    rw [a] at b
    exact Option.some.inj b

local notation "cR(" i ")" => core L (rtrans L N r x i)
local notation "U(" i ")" => Prod.fst (ytrans L N r x i)
local notation "V(" i ")" => Prod.fst (ztrans L N r x i)

theorem seq_step (ta : TransformAssumption L) (hg : GoodList L) (hn : GoodListNodes L)
    (hend : (hypermapOfList L).IsEdgeNondegenerate) (hm : MarkedList L N r x) {i : ℕ}
    (hi : i < transformCount L N r x) :
    indexf x.2 U(i) cR(i) < indexf x.2 V(i) cR(i) ∧
      (∀ t ≤ indexf V(i) x.1 cR(i + 1),
        (nextEl cR(i))^[t] V(i) = (nextEl cR(i + 1))^[t] V(i)) ∧
      indexf V(i) x.1 cR(i) = indexf V(i) x.1 cR(i + 1) := by
  obtain ⟨hmi', e2⟩ := marked_step ta hg hn hm i
  have := core_step_order hg hend (AQIUNPP3 ta hg hn hm i) (not_final_of_lt hi) hmi'
  rw [← e2] at this
  exact this

/-- The positions of the vertices of the cut darts in the core after `i` steps. -/
theorem seq_pos (ta : TransformAssumption L) (hg : GoodList L) (hn : GoodListNodes L)
    (hend : (hypermapOfList L).IsEdgeNondegenerate) (hm : MarkedList L N r x) {i : ℕ}
    (hi : i < transformCount L N r x) :
    indexf x.2 U(i) cR(i) = yE L N r x i - 1 ∧
      ∀ j, j < i → indexf x.2 V(j) cR(i) = zE L N r x j - 1 := by
  have hxd : x ∈ dartsOfList L := (hm.2.1.2.2.2.1 r hm.2.2.1 x hm.2.2.2.1).1
  obtain ⟨-, hyn, -⟩ := step_form ta hg hn hm hi
  have hyp := yE_pos (L := L) (N := N) (r := r) (x := x) i
  have e1 : ((fList L)^[1] x).1 = x.2 := fList_fst hg hxd
  have key : ∀ m, m + 1 ≤ yE L N r x i →
      indexf x.2 ((fList L)^[1 + m] x).1 cR(i) = m := by
    intro m hmle
    have hc := (core_idx hg hend (AQIUNPP3 ta hg hn hm i) (e := 1) (m := m) (Nat.le_refl _)
      (by omega)
      (fun k hk => (rt_seg ta hg hn hm hi (e := 1 + k) (by omega)).1)
      (fun k hk => (rt_seg ta hg hn hm hi (e := 1 + k) (by omega)).2 (by omega))).2.2.1
    rw [e1] at hc
    exact hc
  constructor
  · have := key (yE L N r x i - 1) (by omega)
    rw [show 1 + (yE L N r x i - 1) = yE L N r x i by omega] at this
    exact this
  · intro j hj
    obtain ⟨hz, -⟩ := step_form ta hg hn hm (i := j) (by omega)
    have h1 := zE_le_yE ta hg hn hm (i := j) (by omega)
    have h2 := (zE_mono ta hg hn hm (j := j + 1) i (by omega) hi).2
    have h3 := yE_lt_zE (L := L) (N := N) (r := r) (x := x) j
    have := key (zE L N r x j - 1) (by omega)
    rw [show 1 + (zE L N r x j - 1) = zE L N r x j by omega, ← hz] at this
    exact this

/-- The core of `r` and the core after `i + 1` steps have the same stretch from the vertex of
`ztrans i` to the vertex of `x`. -/
theorem seq_ct (ta : TransformAssumption L) (hg : GoodList L) (hn : GoodListNodes L)
    (hend : (hypermapOfList L).IsEdgeNondegenerate) (hm : MarkedList L N r x) :
    ∀ i, i < transformCount L N r x → ∀ t ≤ indexf V(i) x.1 cR(i + 1),
      (nextEl (core L r))^[t] V(i) = (nextEl cR(i + 1))^[t] V(i) := by
  intro i
  induction i with
  | zero =>
    intro h0
    exact (seq_step ta hg hn hend hm h0).2.1
  | succ i ih =>
    intro hi t ht
    obtain ⟨o1, s2, s3⟩ := seq_step ta hg hn hend hm hi
    obtain ⟨pU, pV⟩ := seq_pos ta hg hn hend hm hi
    have pVi := pV i (by omega)
    obtain ⟨-, hcn, hmem⟩ := core_len ta hg hn hm hi
    obtain ⟨hv, hx1, -, -, htox⟩ := to_x hg hend (AQIUNPP3 ta hg hn hm (i + 1))
    have hVi := (hmem i (by omega)).2
    have hVi1 := (hmem (i + 1) hi).2
    have h1 := zE_le_yE ta hg hn hm hi
    have add := indexf_add hcn hv hVi hVi1 (by omega)
    have t1 := htox _ hVi
    have t2 := htox _ hVi1
    have es := (indexf_spec hcn hVi hVi1).2
    have c1 := ih (by omega) (indexf V(i) V(i + 1) cR(i + 1)) (by omega)
    have c2 := ih (by omega) (t + indexf V(i) V(i + 1) cR(i + 1)) (by omega)
    rw [iterate_add_apply, iterate_add_apply, c1, es] at c2
    exact c2.trans (s2 t ht)

/-- Positions from the vertex of `ztrans i` up to the vertex of `x` are the same in the core
of `r` and in the core after `i + 1` steps. -/
theorem seq_idx (ta : TransformAssumption L) (hg : GoodList L) (hn : GoodListNodes L)
    (hend : (hypermapOfList L).IsEdgeNondegenerate) (hm : MarkedList L N r x) {i : ℕ}
    (hi : i < transformCount L N r x) {w : ℕ} (hw : w ∈ cR(i + 1))
    (hle : indexf V(i) w cR(i + 1) ≤ indexf V(i) x.1 cR(i + 1)) :
    indexf V(i) w (core L r) = indexf V(i) w cR(i + 1) := by
  have htc : 0 < transformCount L N r x := by omega
  obtain ⟨-, hc0, hmem0⟩ := core_len ta hg hn hm htc
  have hc0 : (core L r).Nodup := hc0
  have hV0 : V(i) ∈ core L r := (hmem0 i hi).2
  obtain ⟨hv, hx1, hcn, -, htox⟩ := to_x hg hend (AQIUNPP3 ta hg hn hm (i + 1))
  have hV1 : V(i) ∈ cR(i + 1) := by
    obtain ⟨hz, -, -, hzr, -⟩ := step_form ta hg hn hm hi
    obtain ⟨-, -, -, -, hchain, -⟩ := step_form ta hg hn hm hi
    have hmi := AQIUNPP3 ta hg hn hm (i + 1)
    have hrn := (List.nodup_flatten.1 hmi.2.1.1).1 _ hmi.2.2.1
    refine fst_mem_core hg hmi.2.1 hmi.2.2.1 ?_
    rw [hz, ← hchain _ (Nat.le_refl _)]
    exact nextEl_iter_mem hrn hmi.2.2.2.1 _
  obtain ⟨hlt, es⟩ := indexf_spec hcn hV1 hw
  have ct := seq_ct ta hg hn hend hm i hi
  have tx := (indexf_spec hcn hV1 hx1).1
  have hlen : indexf V(i) w cR(i + 1) < (core L r).length := by
    by_contra hc
    have h1 := ct (core L r).length (by omega)
    rw [nextEl_iter_len hc0 hV0] at h1
    have := nextEl_iter_inj hcn hV1 (k := 0) (k' := (core L r).length) (by omega) (by omega) h1
    have := List.length_pos_of_mem hV0
    omega
  have h2 := ct _ hle
  rw [es] at h2
  have := indexf_iter hc0 hV0 hlen
  rw [h2] at this
  exact this

/-- In the core of `r`, the way from the vertex of `ztrans i` to the vertex of `x` goes through
the vertices of `ytrans (i + 1)` and `ztrans (i + 1)`. -/
theorem seq_chain (ta : TransformAssumption L) (hg : GoodList L) (hn : GoodListNodes L)
    (hend : (hypermapOfList L).IsEdgeNondegenerate) (hm : MarkedList L N r x) {i : ℕ}
    (hi : i + 1 < transformCount L N r x) :
    indexf V(i) U(i + 1) (core L r) + indexf U(i + 1) V(i + 1) (core L r) +
        indexf V(i + 1) x.1 (core L r) = indexf V(i) x.1 (core L r) := by
  obtain ⟨o1, -, -⟩ := seq_step ta hg hn hend hm hi
  obtain ⟨pU, pV⟩ := seq_pos ta hg hn hend hm hi
  have pVi := pV i (by omega)
  obtain ⟨-, hcn, hmem⟩ := core_len ta hg hn hm hi
  obtain ⟨hv, hx1, -, -, htox⟩ := to_x hg hend (AQIUNPP3 ta hg hn hm (i + 1))
  have ha := (hmem i (by omega)).2
  have hU := (hmem (i + 1) hi).1
  have hV := (hmem (i + 1) hi).2
  have h1 := zE_le_yE ta hg hn hm hi
  have A1 := indexf_add hcn hv ha hU (by omega)
  have A2 := indexf_add hcn hv ha hV (by omega)
  have t1 := htox _ ha
  have t2 := htox _ hV
  have I1 := seq_idx ta hg hn hend hm (i := i) (by omega) hU (by omega)
  have I2 := seq_idx ta hg hn hend hm (i := i) (by omega) hV (by omega)
  have I3 := seq_idx ta hg hn hend hm (i := i) (by omega) hx1 (Nat.le_refl _)
  obtain ⟨-, hc0, hmem0⟩ := core_len ta hg hn hm (i := 0) (by omega)
  have hc0 : (core L r).Nodup := hc0
  have ha0 : V(i) ∈ core L r := (hmem0 i (by omega)).2
  have hU0 : U(i + 1) ∈ core L r := (hmem0 (i + 1) hi).1
  have hV0 : V(i + 1) ∈ core L r := (hmem0 (i + 1) hi).2
  have hx0 : x.1 ∈ core L r := (to_x hg hend hm).2.1
  have B1 := indexf_add hc0 ha0 hU0 hV0 (by omega)
  have B2 := indexf_add hc0 ha0 hV0 hx0 (by omega)
  omega

/-- The way from the vertex after `x` through the vertices of `ytrans 0` and `ztrans 0` to the
vertex of `x`. -/
theorem seq_total (ta : TransformAssumption L) (hg : GoodList L) (hn : GoodListNodes L)
    (hend : (hypermapOfList L).IsEdgeNondegenerate) (hm : MarkedList L N r x)
    (htc : 0 < transformCount L N r x) :
    indexf x.2 U(0) (core L r) + indexf U(0) V(0) (core L r) + indexf V(0) x.1 (core L r) =
      (core L r).length - 1 := by
  have o1 : indexf x.2 U(0) (core L r) < indexf x.2 V(0) (core L r) :=
    (seq_step ta hg hn hend hm htc).1
  obtain ⟨-, hc0, hmem0⟩ := core_len ta hg hn hm htc
  have hc0 : (core L r).Nodup := hc0
  have hU0 : U(0) ∈ core L r := (hmem0 0 htc).1
  have hV0 : V(0) ∈ core L r := (hmem0 0 htc).2
  obtain ⟨hv, hx1, -, -, htox⟩ := to_x hg hend hm
  have A1 := indexf_add hc0 hv hU0 hV0 (by omega)
  have t1 := htox _ hV0
  omega

/-- The vertices of `dest_triple_full` of the core triples come in increasing position along
the core. -/
theorem vs_sorted (ta : TransformAssumption L) (hg : GoodList L) (hn : GoodListNodes L)
    (hend : (hypermapOfList L).IsEdgeNondegenerate) (hm : MarkedList L N r x)
    (htc : 0 < transformCount L N r x) :
    ∀ (j : ℕ) (h : j + 1 < ((destTripleFull (core L r) x.2
        (coreTriple L N r x)).filterMap id).length),
      indexf x.2 ((destTripleFull (core L r) x.2 (coreTriple L N r x)).filterMap id)[j]
          (core L r) <
        indexf x.2 ((destTripleFull (core L r) x.2 (coreTriple L N r x)).filterMap id)[j + 1]
          (core L r) := by
  obtain ⟨k', hk'⟩ : ∃ k', transformCount L N r x = k' + 1 :=
    ⟨transformCount L N r x - 1, by omega⟩
  obtain ⟨-, hc0, hmem0⟩ := core_len ta hg hn hm htc
  have hc0 : (core L r).Nodup := hc0
  have hmem : ∀ i < transformCount L N r x, U(i) ∈ core L r ∧ V(i) ∈ core L r := hmem0
  obtain ⟨hv, hx1, -, hpos, -⟩ := to_x hg hend hm
  have hne : ∀ i < transformCount L N r x, U(i) ≠ V(i) := fun i hi =>
    yz_fst_ne hg (AQIUNPP3 ta hg hn hm i) (not_final_of_lt hi) (marked_step ta hg hn hm i).1
  have hprev : prevEl (core L r) x.2 = x.1 := congrArg Prod.fst (core_prev hg hend hm)
  have hU1 : ((List.range (k' + 1)).map fun i =>
      (U(i), V(i), (Tame.between (findFace L x) (ytrans L N r x i)
        (ztrans L N r x i)).length)) =
      (U(0), V(0), (Tame.between (findFace L x) (ytrans L N r x 0)
        (ztrans L N r x 0)).length) ::
        (List.range' (0 + 1) k').map fun i =>
          (U(i), V(i), (Tame.between (findFace L x) (ytrans L N r x i)
            (ztrans L N r x i)).length) := by
    rw [List.range_eq_range']
    rfl
  have hU2 : ((List.range (k' + 1)).map fun i =>
      (U(i), V(i), (Tame.between (findFace L x) (ytrans L N r x i)
        (ztrans L N r x i)).length)) =
      ((List.range k').map fun i =>
          (U(i), V(i), (Tame.between (findFace L x) (ytrans L N r x i)
            (ztrans L N r x i)).length)) ++
        [(U(k'), V(k'), (Tame.between (findFace L x) (ytrans L N r x k')
          (ztrans L N r x k')).length)] := by
    rw [List.range_succ, List.map_append]
    rfl
  have hlast : (((List.range' (0 + 1) k').map fun i =>
      (U(i), V(i), (Tame.between (findFace L x) (ytrans L N r x i)
        (ztrans L N r x i)).length)).getLastD
      (U(0), V(0), (Tame.between (findFace L x) (ytrans L N r x 0)
        (ztrans L N r x 0)).length)).2.1 = V(k') := by
    rw [← List.getLastD_cons (a := ((0 : ℕ), (0 : ℕ), (0 : ℕ))), ← hU1, hU2, List.getLastD_concat]
  have hrest : ∀ t ∈ (List.range' (0 + 1) k').map fun i =>
      (U(i), V(i), (Tame.between (findFace L x) (ytrans L N r x i)
        (ztrans L N r x i)).length), t.1 ∈ core L r ∧ t.2.1 ∈ core L r ∧ t.1 ≠ t.2.1 := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ht
    have := List.mem_range'_1.1 hi
    exact ⟨(hmem i (by omega)).1, (hmem i (by omega)).2, hne i (by omega)⟩
  have htele := cgap_tele (core L r) (fun i => U(i)) (fun i => V(i))
    (fun i => (Tame.between (findFace L x) (ytrans L N r x i) (ztrans L N r x i)).length)
    (fun i => indexf V(i) x.1 (core L r)) k' 0
    (by
      intro i hi hi'
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      exact seq_chain ta hg hn hend hm (i := j) (by omega))
  simp only [Nat.zero_add] at htele
  have htot := seq_total ta hg hn hend hm htc
  have hsorted := dtf_sorted hc0 hv (hmem 0 htc).1 (hmem 0 htc).2 (hne 0 htc) hrest
    (by
      rw [hlast, hprev]
      simp only [Nat.zero_add]
      omega)
  rw [← hU1, ← hk', ← coreTriple_eq] at hsorted
  intro j h
  have := (List.pairwise_iff_getElem.1 hsorted) j (j + 1) (by simpa using Nat.lt_of_succ_lt h)
    (by simpa using h) (Nat.lt_succ_self j)
  simpa [dIdx] using this

end

end Kepler.Sample
