/-
Sample port, stage 3 of `restricted_hypermaps_are_planegraphs_v4`: `MEEIXJO`
(`tame/MEEIXJO.hl`): a marked list is carried to a marked list by an isomorphism of lists.

The map `θ = Prod.map φ φ` of the darts commutes with `fList`, `eList`, `nextEl`, and so with
`parts`, `core`, `lastsA`, `findList`, `finalDartList`, `lM`, `sList`; each condition of
`MarkedList` is carried over.

Not Flyspeck's proof.
-/
import KeplerSample.MatchFinal

namespace Kepler.Sample
open Set Function

/-! ### Lists and maps -/

section general
variable {β γ : Type}

theorem getLastD_map {p : List β} (hp : p ≠ []) (f : β → γ) (d : β) (d' : γ) :
    (p.map f).getLastD d' = f (p.getLastD d) := by
  rw [List.getLastD_eq_getLast?, List.getLastD_eq_getLast?, List.getLast?_map]
  cases h : p.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.1 h) hp
  | some a => rfl

theorem headD_map {p : List β} (hp : p ≠ []) (f : β → γ) (d : β) (d' : γ) :
    (p.map f).headD d' = f (p.headD d) := by
  cases p with
  | nil => exact absurd rfl hp
  | cons a t => rfl

variable [DecidableEq β] [DecidableEq γ]

theorem pia_ne (n : β → β) : ∀ r : List β, ∀ p ∈ partitionIntoAtom n r, p ≠ [] := by
  refine list_ind2 ?_ ?_ ?_
  · simp [partitionIntoAtom_nil]
  · intro a
    simp [partitionIntoAtom_cons, partitionIntoAtom_nil, atomStep]
  · intro a b t ih
    obtain ⟨q, as, e1, e2⟩ := pia_cons_cons n a b t
    rw [e1] at ih
    rw [e2]
    intro p hp
    split at hp
    · rcases List.mem_cons.1 hp with rfl | hp
      · simp
      · exact ih p (List.mem_cons_of_mem _ hp)
    · rcases List.mem_cons.1 hp with rfl | hp
      · simp
      · exact ih p hp

/-- `partition_into_atom` and a map that respects the relation. -/
theorem pia_map (n : β → β) (n' : γ → γ) (θ : β → γ) : ∀ r : List β,
    (∀ a ∈ r, ∀ b ∈ r, (n' (θ a) = θ b ↔ n a = b)) →
    partitionIntoAtom n' (r.map θ) = (partitionIntoAtom n r).map (List.map θ) := by
  refine list_ind2 ?_ ?_ ?_
  · intro _
    simp [partitionIntoAtom_nil]
  · intro a _
    simp [partitionIntoAtom_cons, partitionIntoAtom_nil, atomStep]
  · intro a b t ih h
    obtain ⟨q, as, e1, e2⟩ := pia_cons_cons n a b t
    have ih' := ih fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    rw [e1] at ih'
    have hab := h a List.mem_cons_self b (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [List.map_cons, partitionIntoAtom_cons, ih', e2]
    by_cases hc : n a = b
    · simp [atomStep, hc, hab.2 hc]
    · simp [atomStep, hc, mt hab.1 hc]

end general

/-! ### The map of the darts -/

section iso
variable {L : List (List ℕ)} {φ : ℕ → ℕ}

local notation "θ" => Prod.map φ φ

theorem goodList_map (hφ : InjOn φ (elementsOfList L)) (hg : GoodList L) :
    GoodList (L.map (List.map φ)) :=
  isoList_goodList (N := []) (N' := []) ⟨φ, hφ, rfl, rfl⟩ hg

theorem pm_inj (hφ : InjOn φ (elementsOfList L)) (hg : GoodList L) {a b : ℕ × ℕ}
    (ha : a ∈ dartsOfList L) (hb : b ∈ dartsOfList L) (h : θ a = θ b) : a = b :=
  phi_injOn hg (injOnList_of_injOn hφ) ha hb h

theorem pm_mem {d : ℕ × ℕ} (hd : d ∈ dartsOfList L) :
    θ d ∈ dartsOfList (L.map (List.map φ)) := by
  rw [dartsOfList_map]
  exact mem_image_of_mem _ hd

theorem fList_pm (hφ : InjOn φ (elementsOfList L)) (hg : GoodList L) {d : ℕ × ℕ}
    (hd : d ∈ dartsOfList L) : fList (L.map (List.map φ)) (θ d) = θ (fList L d) := by
  have hg' := goodList_map hφ hg
  obtain ⟨-, hc⟩ := isoList_maps hφ hg hg'
  have := (hc d (by rw [(good_elms hg).1]; exact hd)).2.2
  rwa [(good_elms hg).2.2.2, (good_elms hg').2.2.2, res_mem hd, res_mem (pm_mem hd)] at this

theorem nextEl_pm (hφ : InjOn φ (elementsOfList L)) (hg : GoodList L) {s : List (ℕ × ℕ)}
    (hsd : ∀ d ∈ s, d ∈ dartsOfList L) (hsn : s.Nodup) {x : ℕ × ℕ} (hx : x ∈ s) :
    nextEl (s.map θ) (θ x) = θ (nextEl s x) :=
  nextEl_map hsn (fun a ha b hb h => pm_inj hφ hg (hsd a ha) (hsd b hb) h) hx

theorem finalList_pm (hφ : InjOn φ (elementsOfList L)) (hg : GoodList L) {s : List (ℕ × ℕ)}
    (hsd : ∀ d ∈ s, d ∈ dartsOfList L) (hsn : s.Nodup) :
    FinalList (L.map (List.map φ)) (s.map θ) ↔ FinalList L s := by
  have key : ∀ d ∈ s, (fList (L.map (List.map φ)) (θ d) = nextEl (s.map θ) (θ d) ↔
      fList L d = nextEl s d) := by
    intro d hd
    rw [fList_pm hφ hg (hsd d hd), nextEl_pm hφ hg hsd hsn hd]
    exact ⟨fun h => pm_inj hφ hg (fList_mem hg (hsd d hd)) (hsd _ (nextEl_mem hsn hd)) h,
      fun h => by rw [h]⟩
  constructor
  · intro hf d hd
    exact (key d hd).1 (hf _ (List.mem_map_of_mem hd))
  · intro hf d' hd'
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
    exact (key d hd).2 (hf d hd)

theorem parts_pm (hφ : InjOn φ (elementsOfList L)) (hg : GoodList L) {r : List (ℕ × ℕ)}
    (hrd : ∀ d ∈ r, d ∈ dartsOfList L) :
    parts (L.map (List.map φ)) (r.map θ) = (parts L r).map (List.map θ) := by
  refine pia_map _ _ _ r fun a ha b hb => ?_
  have hea := eList_mem hg (hrd a ha)
  show fList (L.map (List.map φ)) (θ (eList a)) = θ b ↔ fList L (eList a) = b
  rw [fList_pm hφ hg hea]
  exact ⟨fun h => pm_inj hφ hg (fList_mem hg hea) (hrd b hb) h, fun h => by rw [h]⟩

theorem core_pm (hφ : InjOn φ (elementsOfList L)) (hg : GoodList L) {r : List (ℕ × ℕ)}
    (hrd : ∀ d ∈ r, d ∈ dartsOfList L) :
    core (L.map (List.map φ)) (r.map θ) = (core L r).map φ := by
  unfold core
  rw [parts_pm hφ hg hrd, List.map_map, List.map_map]
  refine List.map_congr_left fun p hp => ?_
  simp only [comp_apply]
  rw [headD_map (pia_ne _ r p hp) θ default default]
  rfl

theorem oneStep_pm (hφ : InjOn φ (elementsOfList L)) (hg : GoodList L) {a b : ℕ × ℕ}
    (ha : a ∈ dartsOfList L) (h : OneStepList L a b) :
    OneStepList (L.map (List.map φ)) (θ a) (θ b) := by
  rcases h with h | h
  · left
    rw [h, fList_pm hφ hg ha]
  · right
    rw [h]
    exact (fList_pm hφ hg (eList_mem hg ha)).symm

theorem contour_pm (hφ : InjOn φ (elementsOfList L)) (hg : GoodList L) {s : List (ℕ × ℕ)}
    (hs : ContourList L s) : ContourList (L.map (List.map φ)) (s.map θ) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨x0, hx0, rfl⟩ := List.mem_map.1 hx
    exact pm_mem (hs.1 x0 hx0)
  · intro i h
    have h' : i + 1 < s.length := by simpa using h
    simp only [List.getElem_map]
    exact oneStep_pm hφ hg (hs.1 _ (List.getElem_mem _)) (hs.2 i h')

theorem findList_pm (hφ : InjOn φ (elementsOfList L)) (hg : GoodList L) {y : ℕ × ℕ}
    (hy : y ∈ dartsOfList L) : ∀ N : List (List (ℕ × ℕ)),
    (∀ s ∈ N, ∀ d ∈ s, d ∈ dartsOfList L) →
    findList (N.map (List.map θ)) (θ y) = (findList N y).map θ := by
  intro N
  induction N with
  | nil => intro _; rfl
  | cons h t ih =>
    intro hN
    have hiff : θ y ∈ h.map θ ↔ y ∈ h := by
      constructor
      · intro hm
        obtain ⟨d, hd, e⟩ := List.mem_map.1 hm
        rw [← pm_inj hφ hg (hN h List.mem_cons_self d hd) hy e]
        exact hd
      · exact List.mem_map_of_mem
    by_cases hyh : y ∈ h
    · simp only [List.map_cons, findList, ite_eq_left hyh, ite_eq_left (hiff.2 hyh)]
    · simp only [List.map_cons, findList, ite_eq_right hyh, ite_eq_right (mt hiff.1 hyh)]
      exact ih fun s hs => hN s (List.mem_cons_of_mem _ hs)

theorem finalDartList_pm (hφ : InjOn φ (elementsOfList L)) (hg : GoodList L)
    {N : List (List (ℕ × ℕ))} (hNd : ∀ s ∈ N, ∀ d ∈ s, d ∈ dartsOfList L)
    (hNn : ∀ s ∈ N, s.Nodup) :
    finalDartList (L.map (List.map φ)) (N.map (List.map θ)) = (finalDartList L N).map θ := by
  unfold finalDartList
  rw [List.map_flatten, List.filter_map]
  congr 2
  refine List.filter_congr fun s hs => ?_
  simp only [comp_apply]
  exact decide_eq_decide.2 (finalList_pm hφ hg (hNd s hs) (hNn s hs))

theorem iter_nextEl_pm (hφ : InjOn φ (elementsOfList L)) (hg : GoodList L)
    {r : List (ℕ × ℕ)} (hrd : ∀ d ∈ r, d ∈ dartsOfList L) (hrn : r.Nodup) {x : ℕ × ℕ}
    (hx : x ∈ r) (j : ℕ) :
    (nextEl (r.map θ))^[j] (θ x) = θ ((nextEl r)^[j] x) ∧ (nextEl r)^[j] x ∈ r := by
  induction j with
  | zero => exact ⟨rfl, hx⟩
  | succ j ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih.1, nextEl_pm hφ hg hrd hrn ih.2]
    exact ⟨rfl, nextEl_mem hrn ih.2⟩

theorem iter_fList_pm (hφ : InjOn φ (elementsOfList L)) (hg : GoodList L) {x : ℕ × ℕ}
    (hx : x ∈ dartsOfList L) (j : ℕ) :
    (fList (L.map (List.map φ)))^[j] (θ x) = θ ((fList L)^[j] x) ∧
      (fList L)^[j] x ∈ dartsOfList L := by
  induction j with
  | zero => exact ⟨rfl, hx⟩
  | succ j ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih.1, fList_pm hφ hg ih.2]
    exact ⟨rfl, fList_mem hg ih.2⟩

theorem lM_pm (hφ : InjOn φ (elementsOfList L)) (hg : GoodList L) {r : List (ℕ × ℕ)}
    (hrd : ∀ d ∈ r, d ∈ dartsOfList L) (hrn : r.Nodup) {x : ℕ × ℕ} (hx : x ∈ r) :
    lM (L.map (List.map φ)) (r.map θ) (θ x) = lM L r x := by
  unfold lM
  congr 1
  refine Set.ext fun m => ?_
  have h2 := iter_nextEl_pm hφ hg hrd hrn hx (m + 2)
  have h1 := iter_nextEl_pm hφ hg hrd hrn hx (m + 1)
  show (nextEl (r.map θ))^[m + 2] (θ x) ≠ fList _ ((nextEl (r.map θ))^[m + 1] (θ x)) ↔
    (nextEl r)^[m + 2] x ≠ fList L ((nextEl r)^[m + 1] x)
  rw [h2.1, h1.1, fList_pm hφ hg (hrd _ h1.2)]
  exact not_congr ⟨fun h => pm_inj hφ hg (hrd _ h2.2) (fList_mem hg (hrd _ h1.2)) h,
    fun h => by rw [h]⟩

theorem sList_pm (hφ : InjOn φ (elementsOfList L)) (hg : GoodList L) {r : List (ℕ × ℕ)}
    (hrd : ∀ d ∈ r, d ∈ dartsOfList L) (hrn : r.Nodup) {x : ℕ × ℕ} (hx : x ∈ r) :
    sList (L.map (List.map φ)) (r.map θ) (θ x) = (sList L r x).map θ := by
  unfold sList
  rw [lM_pm hφ hg hrd hrn hx, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  exact (iter_fList_pm hφ hg (hrd x hx) i).1

theorem normalList_pm (hφ : InjOn φ (elementsOfList L)) (hg : GoodList L)
    {N : List (List (ℕ × ℕ))} (hnorm : NormalList L N) :
    NormalList (L.map (List.map φ)) (N.map (List.map θ)) := by
  have hg' := goodList_map hφ hg
  have hNd : ∀ s ∈ N, ∀ d ∈ s, d ∈ dartsOfList L := fun s hs => (loop_facts hnorm hs).1
  have hNn : ∀ s ∈ N, s.Nodup := fun s hs => (loop_facts hnorm hs).2.1
  have hfd : ∀ d ∈ N.flatten, d ∈ dartsOfList L := by
    intro d hd
    obtain ⟨s, hs, hds⟩ := List.mem_flatten.1 hd
    exact hNd s hs d hds
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← List.map_flatten]
    exact hnorm.1.map_on fun a ha b hb h => pm_inj hφ hg (hfd a ha) (hfd b hb) h
  · intro s' hs'
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hs'
    simpa using hnorm.2.1 s hs
  · intro s' hs'
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hs'
    have hne := hnorm.2.1 s hs
    have hl : s.getLastD default ∈ s :=
      (lasts_sublist id s).subset (lasts_last id s hne)
    have := hnorm.2.2.1 s hs
    unfold FLast at this ⊢
    rw [getLastD_map hne θ default default, nextEl_pm hφ hg (hNd s hs) (hNn s hs) hl,
      fList_pm hφ hg (hNd s hs _ hl), this]
  · intro s' hs' x' hx'
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hs'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hx'
    refine ⟨pm_mem (hNd s hs x hx), ?_⟩
    rw [nextEl_pm hφ hg (hNd s hs) (hNn s hs) hx]
    exact oneStep_pm hφ hg (hNd s hs x hx) (hnorm.2.2.2.1 s hs x hx).2
  · intro d' hd'
    rw [← List.map_flatten] at hd' ⊢
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
    obtain ⟨hb, hc⟩ := isoList_maps hφ hg hg'
    have hdd : d ∈ (hypermapOfList L).dart := by rw [(good_elms hg).1]; exact hfd d hd
    have := orbit_image (hypermapOfList L).node_permutes (fun x hx => (hc x hx).2.1) hdd
    intro y' hy'
    have hy2 : y' ∈ θ '' orbitMap (hypermapOfList L).nodeMap d := by
      rw [← this]
      exact hy'
    obtain ⟨y, hy, rfl⟩ := hy2
    exact List.mem_map_of_mem (hnorm.2.2.2.2 d hd hy)

/-- The entries of the faces of the quotient are entries of the list. -/
theorem core_sub (hg : GoodList L) {N : List (List (ℕ × ℕ))} (hnorm : NormalList L N)
    {r : List (ℕ × ℕ)} (hr : r ∈ N) {v : ℕ} (hv : v ∈ core L r) : v ∈ elementsOfList L := by
  obtain ⟨hrd, -, -, -, -⟩ := loop_facts hnorm hr
  have e1 : (lastsA (fList L ∘ eList) r).map Prod.fst = core L r := by
    rw [core_eq]
    exact lasts_fst _ r fun a ha => nfun_fst hg (hrd a ha)
  rw [← e1] at hv
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hv
  obtain ⟨l, hl, j, rfl⟩ := (mem_darts hg).1 (hrd d ((lasts_sublist _ r).subset hd))
  exact mem_elements.2 ⟨l, hl, cyc_mem (hg.2.1 l hl) j⟩

theorem quotientList_pm (hφ : InjOn φ (elementsOfList L)) (hg : GoodList L)
    {N : List (List (ℕ × ℕ))} (hnorm : NormalList L N) :
    quotientList (L.map (List.map φ)) (N.map (List.map θ)) =
      (quotientList L N).map (List.map φ) := by
  unfold quotientList
  rw [List.map_map, List.map_map]
  exact List.map_congr_left fun s hs => core_pm hφ hg (loop_facts hnorm hs).1

theorem simpleList_pm (hφ : InjOn φ (elementsOfList L)) {Q : List (List ℕ)}
    (hQ : ∀ l ∈ Q, ∀ v ∈ l, v ∈ elementsOfList L) (h : SimpleList Q) :
    SimpleList (Q.map (List.map φ)) := by
  refine ⟨?_, ?_⟩
  · intro l' hl'
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl'
    exact (h.1 l hl).map_on fun a ha b hb e => hφ (hQ l hl a ha) (hQ l hl b hb) e
  · intro v' hv'
    obtain ⟨l', hl', hvl'⟩ := List.mem_flatten.1 hv'
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl'
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hvl'
    have := h.2 v (List.mem_flatten.2 ⟨l, hl, hv⟩)
    rw [List.filter_map, List.length_map]
    have e : Q.filter ((fun l => decide (φ v ∈ l)) ∘ List.map φ) =
        Q.filter fun l => decide (v ∈ l) := by
      refine List.filter_congr fun m hm => ?_
      simp only [comp_apply]
      refine decide_eq_decide.2 ⟨fun hmem => ?_, List.mem_map_of_mem⟩
      obtain ⟨w, hw, e⟩ := List.mem_map.1 hmem
      rw [← hφ (hQ m hm w hw) (hQ l hl v hv) e]
      exact hw
    rw [e]
    exact this

end iso

/-! ### `MEEIXJO` -/

/-- `MEEIXJO`. -/
theorem MEEIXJO {L L' : List (List ℕ)} {N N' : List (List (ℕ × ℕ))} {r r' : List (ℕ × ℕ)}
    {x x' : ℕ × ℕ} (hg : GoodList L) (hiso : IsoList L ([x] :: r :: N) L' ([x'] :: r' :: N'))
    (hm : MarkedList L N r x) : MarkedList L' N' r' x' := by
  have hres' : (hypermapOfList L').IsRestricted :=
    isoList_restricted (isoList_goodList hiso hg) (isoList_symm_nil hiso) hm.1
  obtain ⟨φ, hφ, rfl, e⟩ := hiso
  change [x'] :: r' :: N' = ([x] :: r :: N).map (List.map (Prod.map φ φ)) at e
  simp only [List.map_cons, List.cons.injEq, List.map_nil, and_true] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  obtain ⟨-, hnorm, hrN, hxr, hsimp, hnext, hfin, hflag, hsflag⟩ := hm
  have hNd : ∀ s ∈ N, ∀ d ∈ s, d ∈ dartsOfList L := fun s hs => (loop_facts hnorm hs).1
  have hNn : ∀ s ∈ N, s.Nodup := fun s hs => (loop_facts hnorm hs).2.1
  have hrd := hNd r hrN
  have hrn := hNn r hrN
  have hxd := hrd x hxr
  have hfdl := finalDartList_pm hφ hg hNd hNn
  have hfr := finalList_pm hφ hg hrd hrn
  -- the two conditions of `flag_list` and `s_flag_list`
  have hconn : FinalConnected L N →
      FinalConnected (L.map (List.map φ)) (N.map (List.map (Prod.map φ φ))) := by
    intro hfc u' hu' v' hv'
    rw [hfdl] at hu' hv'
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hu'
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hv'
    obtain ⟨s, hs1, hs2, hs3, hs4, hs5⟩ := hfc u hu v hv
    refine ⟨s.map (Prod.map φ φ), contour_pm hφ hg hs1, by simpa using hs2,
      by rw [List.head?_map, hs3]; rfl, by rw [List.getLast?_map, hs4]; rfl, ?_⟩
    intro d hd
    obtain ⟨d0, hd0, rfl⟩ := List.mem_map.1 hd
    rw [hfdl]
    exact List.mem_map_of_mem (hs5 d0 hd0)
  have hpart : ∀ (r'' p' : List (ℕ × ℕ)) (y' : ℕ × ℕ), p'.getLast? = some y' →
      p' ∈ parts (L.map (List.map φ)) r'' → r'' ∈ N.map (List.map (Prod.map φ φ)) →
      ¬ FinalList (L.map (List.map φ)) r'' →
      ∃ r0 ∈ N, ∃ p ∈ parts L r0, ∃ y, p.getLast? = some y ∧ ¬ FinalList L r0 ∧
        y' = Prod.map φ φ y := by
    intro r'' p' y' hy' hp' hr'' hnf
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr''
    rw [parts_pm hφ hg (hNd r0 hr0)] at hp'
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hp'
    rw [List.getLast?_map] at hy'
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hy'
    exact ⟨r0, hr0, p, hp, y, hy,
      fun h => hnf ((finalList_pm hφ hg (hNd r0 hr0) (hNn r0 hr0)).2 h), rfl⟩
  refine ⟨hres', normalList_pm hφ hg hnorm, List.mem_map_of_mem hrN, List.mem_map_of_mem hxr,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [quotientList_pm hφ hg hnorm]
    refine simpleList_pm hφ (fun l hl v hv => ?_) hsimp
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hl
    exact core_sub hg hnorm hs hv
  · rw [nextEl_pm hφ hg hrd hrn hxr, hnext, fList_pm hφ hg hxd]
  · have hex : eList (Prod.map φ φ x) = Prod.map φ φ (eList x) := rfl
    rw [hex, findList_pm hφ hg (eList_mem hg hxd) N hNd]
    by_cases hmem : ∃ s ∈ N, eList x ∈ s
    · obtain ⟨s, hs, hes⟩ := hmem
      have hfl : findList N (eList x) = s := findList_eq hnorm.1 hs hes
      rw [hfl] at hfin ⊢
      exact (finalList_pm hφ hg (hNd s hs) (hNn s hs)).2 hfin
    · have hnil : ∀ M : List (List (ℕ × ℕ)), (¬ ∃ s ∈ M, eList x ∈ s) →
          findList M (eList x) = [] := by
        intro M
        induction M with
        | nil => intro _; rfl
        | cons h t ih =>
          intro hno
          have h1 : eList x ∉ h := fun hh => hno ⟨h, List.mem_cons_self, hh⟩
          simp only [findList, ite_eq_right h1]
          exact ih fun ⟨s, hs, hes⟩ => hno ⟨s, List.mem_cons_of_mem _ hs, hes⟩
      rw [hnil N hmem]
      intro d hd
      cases hd
  · intro hf'
    obtain ⟨hc, hl⟩ := hflag (hfr.1 hf')
    refine ⟨hconn hc, ?_⟩
    intro r'' p' y' hy' hp' hr'' hnf
    obtain ⟨r0, hr0, p, hp, y, hy, hnf0, rfl⟩ := hpart r'' p' y' hy' hp' hr'' hnf
    rw [hfdl]
    exact List.mem_map_of_mem (hl r0 p y hy hp hr0 hnf0)
  · intro hnf'
    obtain ⟨hc, hl⟩ := hsflag (fun h => hnf' (hfr.2 h))
    refine ⟨hconn hc, ?_⟩
    intro r'' p' y' hy' hp' hr'' hnf hns
    obtain ⟨r0, hr0, p, hp, y, hy, hnf0, rfl⟩ := hpart r'' p' y' hy' hp' hr'' hnf
    rw [sList_pm hφ hg hrd hrn hxr] at hns ⊢
    rw [hfdl, ← List.map_append]
    exact List.mem_map_of_mem
      (hl r0 p y hy hp hr0 hnf0 fun h => hns (List.mem_map_of_mem h))

end Kepler.Sample
