/-
Sample port, stage 18 of `restricted_hypermaps_are_planegraphs_v4`: the core of the loop after
one more step of the transformation is the list of the vertices of the new face (`core_rtrans`
of `tame/reduction3.hl`).

The core of a loop of a normal list is the list of the first entries of the darts at which the
loop goes on along the face.  The loop `r` is a rotation of `z :: A ++ y :: B`, and the new loop
is `z :: A ++ y :: l`, with `l` the darts of the face between `y` and `z`.

* `run_fst`, `loop_chain`: the first dart of a part of the loop at which the loop goes on along
  the face is at the vertex of the first dart of the part;
* `core_filter`: the core as a filter;
* `core_old`: the core of `r` is a rotation of `y.1 :: l' ++ z.1 :: m'`, with `z.1 :: m'` the
  part of the core in `z :: A`;
* `core_new`: the core of the new loop is that part, then `y.1`, then the first entries of `l`;
* `flatten_fst_lt`, `between_fst`: the first entries of the new darts are the new vertices;
* `core_step`: the core of the loop after one more step;
* `MainStepQ`: the conclusion of the induction step that is left: the faces of the graph are
  the quotient list.  Not proved here;
* `qc_of_q`, `reduction_Q`.

Not Flyspeck's proof (`core_split_normal_list_assumption`, `betwn_core`).
-/
import KeplerSample.MainStepGV

namespace Kepler.Sample
open Set Function

theorem run_fst {γ : Type} (P : γ → Bool) (φ : γ → ℕ) : ∀ (Q : List γ) (d : γ),
    (∀ u a b v, d :: Q = u ++ a :: b :: v → P a = false → φ b = φ a) →
    (((d :: Q).filter P = [] → ∀ e ∈ d :: Q, φ e = φ d) ∧
      ∀ c cs, (d :: Q).filter P = c :: cs → φ c = φ d) := by
  intro Q
  induction Q with
  | nil =>
    intro d _
    refine ⟨fun _ e he => ?_, fun c cs h => ?_⟩
    · rw [List.mem_singleton.1 he]
    · have hc : c ∈ [d].filter P := by
        rw [h]
        exact List.mem_cons_self
      rw [List.mem_singleton.1 (List.mem_filter.1 hc).1]
  | cons b Q ih =>
    intro d hch
    have ih' := ih b fun u a b' v e => hch (d :: u) a b' v (by rw [e]; rfl)
    cases hP : P d with
    | true =>
      refine ⟨fun h => ?_, fun c cs h => ?_⟩
      · rw [List.filter_cons_of_pos hP] at h
        cases h
      · rw [List.filter_cons_of_pos hP] at h
        rw [(List.cons.inj h).1]
    | false =>
      have hb : φ b = φ d := hch [] d b Q rfl hP
      rw [List.filter_cons_of_neg (by simp [hP])]
      refine ⟨fun h e he => ?_, fun c cs h => ?_⟩
      · rcases List.mem_cons.1 he with he | he
        · rw [he]
        · exact (ih'.1 h e he).trans hb
      · exact (ih'.2 c cs h).trans hb

section
variable {L : List (List ℕ)} {N : List (List (ℕ × ℕ))}

theorem loop_chain (hg : GoodList L) (hnorm : NormalList L N) {r : List (ℕ × ℕ)} (hr : r ∈ N)
    {W T : List (ℕ × ℕ)} (hrot : Tame.Rot r (W ++ T)) :
    ∀ u a b v, W = u ++ a :: b :: v → decide (nextEl r a = fList L a) = false → b.1 = a.1 := by
  intro u a b v e hP
  have hrn : r.Nodup := (loop_facts hnorm hr).2.1
  have hrot' : Tame.Rot r (u ++ a :: b :: (v ++ T)) := by
    rw [e] at hrot
    simpa using hrot
  have hS := hrot'.nodup hrn
  have ha : a ∈ r := hrot'.mem_iff.2 (by simp)
  have hnext : nextEl r a = b := by
    rw [← nextEl_rot hrn hrot' ha]
    exact nextEl_mid hS
  have hd := hnorm.2.2.2.1 r hr a ha
  rcases hd.2 with h | h
  · exact absurd h (of_decide_eq_false hP)
  · rw [← hnext, h, fList_fst hg (eList_mem hg hd.1)]
    rfl

theorem core_filter (hg : GoodList L) (hend : (hypermapOfList L).IsEdgeNondegenerate)
    (hnorm : NormalList L N) {r : List (ℕ × ℕ)} (hr : r ∈ N) :
    core L r = (r.filter fun d => decide (nextEl r d = fList L d)).map Prod.fst := by
  rw [core_eq_lasts hg hnorm hr, lasts_eq_filter hg hend hnorm hr]

theorem core_old (hg : GoodList L) (hend : (hypermapOfList L).IsEdgeNondegenerate)
    (hnorm : NormalList L N) {r : List (ℕ × ℕ)} (hr : r ∈ N) {z y : ℕ × ℕ}
    {A B : List (ℕ × ℕ)} (hrot : Tame.Rot r (z :: (A ++ y :: B))) (hne : y.1 ≠ z.1)
    {x : ℕ × ℕ} (hx : x ∈ z :: A) (hnext : nextEl r x = fList L x) :
    ∃ m' l' : List ℕ,
      ((z :: A).filter fun d => decide (nextEl r d = fList L d)).map Prod.fst = z.1 :: m' ∧
      Tame.Rot (core L r) (y.1 :: l' ++ z.1 :: m') ∧
      ((y :: B).filter fun d => decide (nextEl r d = fList L d)).map Prod.fst = y.1 :: l' := by
  have hcf := core_filter hg hend hnorm hr
  obtain ⟨P, hP⟩ : ∃ P : ℕ × ℕ → Bool, P = fun d => decide (nextEl r d = fList L d) := ⟨_, rfl⟩
  rw [← hP] at hcf ⊢
  have hPf : ∀ a, P a = false → decide (nextEl r a = fList L a) = false := by
    intro a h
    rw [hP] at h
    exact h
  have hPx : P x = true := by
    rw [hP]
    exact decide_eq_true hnext
  have rot1 : Tame.Rot r ((z :: A) ++ y :: B) := hrot
  have rot2 : Tame.Rot r ((y :: (B ++ [z])) ++ A) := by
    have h := hrot.trans (Tame.rot_append (z :: A) (y :: B))
    simpa using h
  have h1 := run_fst P Prod.fst A z
    fun u a b v e h => loop_chain hg hnorm hr rot1 u a b v e (hPf a h)
  have h2 := run_fst P Prod.fst (B ++ [z]) y
    fun u a b v e h => loop_chain hg hnorm hr rot2 u a b v e (hPf a h)
  have hsplit : (y :: (B ++ [z])).filter P = (y :: B).filter P ++ [z].filter P :=
    List.filter_append (y :: B) [z]
  cases hfa : (z :: A).filter P with
  | nil =>
    have : x ∈ (z :: A).filter P := List.mem_filter.2 ⟨hx, hPx⟩
    rw [hfa] at this
    cases this
  | cons c cs =>
    have hc : c.1 = z.1 := h1.2 c cs hfa
    cases hfb : (y :: B).filter P with
    | nil =>
      rw [hfb, List.nil_append] at hsplit
      cases hfz : [z].filter P with
      | nil =>
        rw [hfz] at hsplit
        exact absurd (h2.1 hsplit z (by simp)).symm hne
      | cons c' cs' =>
        rw [hfz] at hsplit
        have hc' : c' ∈ [z].filter P := by
          rw [hfz]
          exact List.mem_cons_self
        have e := List.mem_singleton.1 (List.mem_filter.1 hc').1
        have := h2.2 c' cs' hsplit
        rw [e] at this
        exact absurd this.symm hne
    | cons c' cs' =>
      rw [hfb] at hsplit
      have hc' : c'.1 = y.1 := h2.2 c' (cs' ++ [z].filter P) hsplit
      refine ⟨cs.map Prod.fst, cs'.map Prod.fst, by rw [List.map_cons, hc], ?_,
        by rw [List.map_cons, hc']⟩
      obtain ⟨p, q, hpq, hS⟩ := hrot
      have e1 : core L r = (p.filter P).map Prod.fst ++ (q.filter P).map Prod.fst := by
        rw [hcf, hpq, List.filter_append, List.map_append]
      have e2 : (q.filter P).map Prod.fst ++ (p.filter P).map Prod.fst =
          (z.1 :: cs.map Prod.fst) ++ (y.1 :: cs'.map Prod.fst) := by
        rw [← List.map_append, ← List.filter_append, ← hS,
          show z :: (A ++ y :: B) = (z :: A) ++ (y :: B) from rfl, List.filter_append, hfa, hfb,
          List.map_append, List.map_cons, List.map_cons, hc, hc']
      rw [e1]
      refine (Tame.rot_append _ _).trans ?_
      rw [e2]
      exact Tame.rot_append _ _

theorem core_new (hg : GoodList L) (hend : (hypermapOfList L).IsEdgeNondegenerate)
    (hnorm : NormalList L N) {r : List (ℕ × ℕ)} {z y : ℕ × ℕ} {A B l : List (ℕ × ℕ)}
    (hr' : [z] ++ (A ++ [y]) ++ l ∈ N) (hrn : r.Nodup)
    (hrot : Tame.Rot r (z :: (A ++ y :: B)))
    (hlk : ∀ k < l.length, l[k]? = some ((fList L)^[k + 1] y))
    (hlz : (fList L)^[l.length + 1] y = z) :
    core L ([z] ++ (A ++ [y]) ++ l) =
      ((z :: A).filter fun d => decide (nextEl r d = fList L d)).map Prod.fst ++
        y.1 :: l.map Prod.fst := by
  generalize hR : [z] ++ (A ++ [y]) ++ l = R at hr' ⊢
  have hRe : R = (z :: A) ++ (y :: l) := by
    rw [← hR]
    simp
  have hrn' : R.Nodup := (loop_facts hnorm hr').2.1
  have hsame : ∀ d ∈ z :: A, nextEl R d = nextEl r d := by
    intro d hd
    obtain ⟨u, v, e⟩ := List.append_of_mem hd
    have hS : z :: (A ++ y :: B) = u ++ d :: (v ++ y :: B) := by
      show (z :: A) ++ y :: B = _
      rw [e]
      simp
    have hR2 : R = u ++ d :: (v ++ y :: l) := by
      rw [hRe, e]
      simp
    rw [hS] at hrot
    have hdr : d ∈ r := hrot.mem_iff.2 (by simp)
    have n1 := hrot.nodup hrn
    have n2 : (u ++ d :: (v ++ y :: l)).Nodup := hR2 ▸ hrn'
    rw [← nextEl_rot hrn hrot hdr, hR2]
    cases v with
    | nil =>
      simp only [List.nil_append] at n1 n2 ⊢
      exact (nextEl_mid n2).trans (nextEl_mid n1).symm
    | cons c v' =>
      simp only [List.cons_append] at n1 n2 ⊢
      exact (nextEl_mid n2).trans (nextEl_mid n1).symm
  have hall : ∀ d ∈ y :: l, nextEl R d = fList L d := by
    have hrotT : Tame.Rot R (y :: (l ++ z :: A)) := by
      rw [hRe]
      exact Tame.rot_append (z :: A) (y :: l)
    have hTn := hrotT.nodup hrn'
    have hTk : ∀ k ≤ l.length + 1, (y :: (l ++ z :: A))[k]? = some ((fList L)^[k] y) := by
      intro k hk
      cases k with
      | zero => rfl
      | succ j =>
        rw [List.getElem?_cons_succ]
        rcases Nat.lt_or_ge j l.length with hj | hj
        · rw [List.getElem?_append_left hj]
          exact hlk j hj
        · have ej : j = l.length := by omega
          subst ej
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, ← hlz]
          rfl
    have hstep : ∀ k ≤ l.length, nextEl R ((fList L)^[k] y) = fList L ((fList L)^[k] y) := by
      intro k hk
      have hmem : (fList L)^[k] y ∈ R :=
        hrotT.mem_iff.2 (List.mem_of_getElem? (hTk k (by omega)))
      have hlen : k + 1 < (y :: (l ++ z :: A)).length := by
        simp only [List.length_cons, List.length_append]
        omega
      rw [← nextEl_rot hrn' hrotT hmem]
      exact (nextEl_of hTn (i := k) (by omega) (hTk k (by omega))
        (by rw [Nat.mod_eq_of_lt hlen]; exact hTk (k + 1) (by omega))).trans
        (iterate_succ_apply' _ _ _)
    intro d hd
    rcases List.mem_cons.1 hd with e | e
    · rw [e]
      exact hstep 0 (Nat.zero_le _)
    · obtain ⟨j, hj, ej⟩ := List.getElem_of_mem e
      have h := hlk j hj
      rw [List.getElem?_eq_getElem hj, ej] at h
      rw [Option.some.inj h]
      exact hstep (j + 1) (by omega)
  rw [core_filter hg hend hnorm hr']
  have e1 := congrArg (List.filter fun d => decide (nextEl R d = fList L d)) hRe
  rw [List.filter_append] at e1
  have e2 : ((z :: A).filter fun d => decide (nextEl R d = fList L d)) =
      (z :: A).filter fun d => decide (nextEl r d = fList L d) :=
    List.filter_congr fun d hd => by rw [hsame d hd]
  have e3 : ((y :: l).filter fun d => decide (nextEl R d = fList L d)) = y :: l :=
    List.filter_eq_self.2 fun d hd => decide_eq_true (hall d hd)
  rw [e1, e2, e3, List.map_append]
  rfl

/-- The first entries of the darts of the loops are the vertices of the graph. -/
theorem flatten_fst_lt (hg : GoodList L) (hend : (hypermapOfList L).IsEdgeNondegenerate)
    (hnorm : NormalList L N) {g : Tame.Graph} (c1 : Tame.fgraph g = quotientList L N)
    (c3 : {v | v ∈ g.vertices} = elementsOfList (Tame.fgraph g)) (w : ℕ) :
    w ∈ N.flatten.map Prod.fst ↔ w < g.countVertices := by
  have hw : w < g.countVertices ↔ w ∈ elementsOfList (quotientList L N) := by
    rw [← c1, ← c3]
    exact List.mem_range.symm
  rw [hw, mem_elements]
  constructor
  · intro hm
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hm
    obtain ⟨s, hs, hds⟩ := List.mem_flatten.1 hd
    exact ⟨core L s, List.mem_map_of_mem hs, fst_mem_core hg hnorm hs hds⟩
  · rintro ⟨l0, hl0, hwl⟩
    have hl0' : l0 ∈ N.map (core L) := hl0
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hl0'
    rw [core_filter hg hend hnorm hs] at hwl
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hwl
    exact List.mem_map_of_mem (List.mem_flatten.2 ⟨s, hs, (List.mem_filter.1 hd).1⟩)

end

/-- The first entries of the new darts are the new vertices. -/
theorem between_fst (k10 : AssumptionSetK10)
    (ta : ∀ L : List (List ℕ), GoodList L → GoodListNodes L → TransformAssumption L)
    {i : ℕ} {L : List (List ℕ)} {N : List (List (ℕ × ℕ))} {g : Tame.Graph} {p : ℕ}
    {fs : List Tame.Face} {f : Tame.Face} {v : ℕ} {r : List (ℕ × ℕ)} {x : ℕ × ℕ}
    (h : MainHyp L N g p fs f v r x) (hle : i + 1 ≤ transformCount L N r x)
    (hi : MainConcl L N g f r x i (nfgtrans g f g.countVertices L N r x i).1
      (nfgtrans g f g.countVertices L N r x i).2) :
    (Tame.between (findFace L x) (ytrans L N r x i) (ztrans L N r x i)).map Prod.fst =
      Tame.upt (nfgtrans g f g.countVertices L N r x i).2.countVertices
        ((nfgtrans g f g.countVertices L N r x i).2.countVertices +
          (Tame.between (findFace L x) (ytrans L N r x i) (ztrans L N r x i)).length) := by
  obtain ⟨-, hxv, hE⟩ := mainHyp_facts h
  obtain ⟨hg, hn, hr, hprep, hmark, hnf, -⟩ := id h
  obtain ⟨-, -, -, -, k5, -⟩ :=
    k10 L N r x (transformCount L N r x) (coreTriple L N r x)
      (destTripleFull (core L r) v (coreTriple L N r x))
      ((destTripleFull (core L r) v (coreTriple L N r x)).filterMap id) (findFace L x) v
      ⟨hg, hn, hr, hE, hprep, hmark, hnf, rfl, rfl, rfl, rfl, rfl, hxv⟩
  have hend : (hypermapOfList L).IsEdgeNondegenerate := hr.2.2.2.2.2.2.1
  have hnormi := (AQIUNPP3 (ta L hg hn) hg hn hmark i).2.1
  have hD := dedup_length_of_mem_iff (flatten_fst_lt hg hend hnormi hi.1 hi.2.2.1)
  rw [Tame.upt_eq, ← hD]
  exact (k5 i (by omega)).symm

/-- `core_rtrans`: the core of the loop after one more step is the list of the vertices of the
new face. -/
theorem core_step (k10 : AssumptionSetK10)
    (ta : ∀ L : List (List ℕ), GoodList L → GoodListNodes L → TransformAssumption L)
    {i : ℕ} {L : List (List ℕ)} {N : List (List (ℕ × ℕ))} {g : Tame.Graph} {p : ℕ}
    {fs : List Tame.Face} {f : Tame.Face} {v : ℕ} {r : List (ℕ × ℕ)} {x : ℕ × ℕ}
    (h : MainHyp L N g p fs f v r x) (hle : i + 1 ≤ transformCount L N r x)
    (hi : MainConcl L N g f r x i (nfgtrans g f g.countVertices L N r x i).1
      (nfgtrans g f g.countVertices L N r x i).2)
    (hW : Tame.WInv (nfgtrans g f g.countVertices L N r x i).2)
    (hfi : (nfgtrans g f g.countVertices L N r x i).1 ∈
      (nfgtrans g f g.countVertices L N r x i).2.faces) :
    core L (rtrans L N r x (i + 1)) =
      (nfgtrans g f g.countVertices L N r x (i + 1)).1.vertices := by
  obtain ⟨hg, hn, hr, -, hmark, -⟩ := id h
  have hend : (hypermapOfList L).IsEdgeNondegenerate := hr.2.2.2.2.2.2.1
  have hmi := AQIUNPP3 (ta L hg hn) hg hn hmark i
  have hmi' := AQIUNPP3 (ta L hg hn) hg hn hmark (i + 1)
  have e1 : ntrans L N r x (i + 1) =
      (transformList L x (ntrans L N r x i, rtrans L N r x i)).1 := by
    simp only [ntrans, rtrans, iterate_succ_apply', Prod.mk.eta]
  have e2 : rtrans L N r x (i + 1) =
      (transformList L x (ntrans L N r x i, rtrans L N r x i)).2 := by
    simp only [ntrans, rtrans, iterate_succ_apply', Prod.mk.eta]
  rw [e1, e2] at hmi'
  have hnfi : ¬ FinalList L (rtrans L N r x i) := by
    intro hfin
    have : transformCount L N r x ≤ i := Nat.sInf_le hfin
    omega
  have hne := yz_fst_ne hg hmi hnfi hmi'
  obtain ⟨A, B, l, s1, hT, hrotR, -, -, hxzA, -, hlk, hlz, hbet⟩ :=
    trans_form_full hg hmi hnfi hmi'
  have hnorm' := hmi'.2.1
  have hrN' := hmi'.2.2.1
  have hT2 : (transformList L x (ntrans L N r x i, rtrans L N r x i)).2 =
      [ztrans L N r x i] ++ (A ++ [ytrans L N r x i]) ++ l := by
    rw [hT]
    rfl
  rw [hT2] at hrN'
  obtain ⟨-, hnormi, hrNi, -, -, hnexti, -⟩ := hmi
  have hrn := (List.nodup_flatten.1 hnormi.1).1 _ hrNi
  have c6 := hi.2.2.2.2.2
  have hcn := core_new hg hend hnorm' hrN' hrn hrotR hlk hlz
  obtain ⟨m', l', hfilt, hro, -⟩ := core_old hg hend hnormi hrNi hrotR hne hxzA hnexti
  have hrot : Tame.Rot (nfgtrans g f g.countVertices L N r x i).1.vertices
      ((ytrans L N r x i).1 :: l' ++ (ztrans L N r x i).1 :: m') := by
    rw [← c6]
    exact hro
  obtain ⟨f₁, f₂, g', hsp, -, hv2, -, -, -⟩ := Tame.splitFace_weak hW hfi hrot
    (Tame.between (findFace L x) (ytrans L N r x i) (ztrans L N r x i)).length
  have hnf' : nfgtrans g f g.countVertices L N r x (i + 1) = (f₂, g') := by
    rw [nfgtrans_succ g f (by omega), hsp]
  have hl : l.map Prod.fst =
      Tame.upt (nfgtrans g f g.countVertices L N r x i).2.countVertices
        ((nfgtrans g f g.countVertices L N r x i).2.countVertices +
          (Tame.between (findFace L x) (ytrans L N r x i) (ztrans L N r x i)).length) := by
    rw [← hbet]
    exact between_fst k10 ta h hle hi
  rw [hnf', e2, hT2, hv2, ← hl]
  exact hcn.trans (congrArg (· ++ (ytrans L N r x i).1 :: l.map Prod.fst) hfilt)

/-- The conclusion of the induction step of `main_induction` that is left.  Not proved here. -/
def MainStepQ : Prop :=
  ∀ (i : ℕ) (L : List (List ℕ)) (N : List (List (ℕ × ℕ))) (g : Tame.Graph) (p : ℕ)
    (fs : List Tame.Face) (f : Tame.Face) (v : ℕ) (r : List (ℕ × ℕ)) (x : ℕ × ℕ),
    MainHyp L N g p fs f v r x → i + 1 ≤ transformCount L N r x →
    MainConcl L N g f r x i (nfgtrans g f g.countVertices L N r x i).1
      (nfgtrans g f g.countVertices L N r x i).2 →
    Tame.WInv (nfgtrans g f g.countVertices L N r x i).2 →
    (nfgtrans g f g.countVertices L N r x i).1 ∈
      (nfgtrans g f g.countVertices L N r x i).2.faces →
    Tame.fgraph (nfgtrans g f g.countVertices L N r x (i + 1)).2 =
      quotientList L (ntrans L N r x (i + 1))

theorem qc_of_q (k10 : AssumptionSetK10) (q : MainStepQ)
    (ta : ∀ L : List (List ℕ), GoodList L → GoodListNodes L → TransformAssumption L) :
    MainStepQC := fun i L N g p fs f v r x h hle hi hW hfi =>
  ⟨q i L N g p fs f v r x h hle hi hW hfi, core_step k10 ta h hle hi hW hfi⟩

/-- `restricted_hypermaps_are_planegraphs_v4` from `AssumptionSetK10`, `MainStepQ` and
`TransformAssumption` for good lists. -/
theorem reduction_Q (k10 : AssumptionSetK10) (q : MainStepQ)
    (ta : ∀ L : List (List ℕ), GoodList L → GoodListNodes L → TransformAssumption L) :
    RestrictedHypermapsArePlanegraphs :=
  reduction_QC k10 (qc_of_q k10 q ta) ta

end Kepler.Sample
