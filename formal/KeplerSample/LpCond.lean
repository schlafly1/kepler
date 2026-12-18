/-
Sample port, stage 2 of `linear_programming_results`: `lp_cond_lemma`
(`formal_lp/hypermap/ineqs/lp_ineqs_proofs.vhl`, with `fan_list_iso` and `fan_list_nodes_iso`
of `formal_lp/hypermap/ssreflect/list_hypermap_iso.vhl`).

An isomorphism `f` from the hypermap of a fully surrounded fan to the hypermap of a good list
with good nodes comes from a bijection of the nodes: the first entry of `f (v, u)` depends only
on `v`, as the darts at `v` are one orbit of the node map and the node map of the list keeps the
first entry.  The inverse bijection `h` and `g d = (h d.1, h d.2)` satisfy `lp_cond`.

* `Hypermap.HypIso.node_iter`, `Hypermap.HypIso.symm_of_leftInv`;
* `fan_node_iter`, `fan_dart_mem`, `fan_dart_exists`: the darts of a fully surrounded fan;
* `dart_fst_elem`, `elem_dart`: the darts and the elements of a good list;
* `lp_cond_lemma`, `contravening_lp_cond`.
-/
import KeplerSample.LpDefs
import KeplerSample.ListTame
import KeplerSample.TameComb
import KeplerSample.ConformingCount
import KeplerSample.Connected
import KeplerSample.OrbitCount

namespace Kepler.Sample
open Set Function Real

section iso
variable {α β : Type*} {f : α → β} {H : Hypermap α} {K : Hypermap β}

theorem Hypermap.HypIso.node_iter (hf : Hypermap.HypIso f H K) {x : α} (hx : x ∈ H.dart)
    (n : ℕ) : f (H.nodeMap^[n] x) = K.nodeMap^[n] (f x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ← ih]
    exact ((hf.2 _ (iterate_orbit H.node_permutes n hx)).2.1).symm

/-- A left inverse on the darts of an isomorphism is an isomorphism. -/
theorem Hypermap.HypIso.symm_of_leftInv (hf : Hypermap.HypIso f H K) {g : β → α}
    (hg : ∀ x ∈ H.dart, g (f x) = x) : Hypermap.HypIso g K H := by
  have hbij : BijOn g K.dart H.dart := by
    refine BijOn.symm ⟨?_, fun x hx => hg x hx⟩ hf.1
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hf.1.surjOn hy
    rw [hg x hx]
  refine ⟨hbij, ?_⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := hf.1.surjOn hy
  obtain ⟨h1, h2, h3⟩ := hf.2 x hx
  rw [hg x hx, h1, h2, h3, hg _ (H.edge_permutes.mem hx), hg _ (H.node_permutes.mem hx),
    hg _ (H.face_permutes.mem hx)]
  exact ⟨rfl, rfl, rfl⟩

end iso

section fan
variable {V : Set Space} {E : Set (Set Space)}

/-- The node map of a fully surrounded fan turns the second entry of a dart around the first. -/
theorem fan_node_iter (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {v u : Space}
    (hd : (v, u) ∈ dartsOfHyp E V) (n : ℕ) :
    (hypermapOfFan V E).nodeMap^[n] (v, u) = (v, (azimCycle (EE v E) 0 v)^[n] u) ∧
      (v, (azimCycle (EE v E) 0 v)^[n] u) ∈ dartsOfHyp E V := by
  obtain ⟨hdart, -, hnode, -⟩ := fan_elms hfan
  induction n with
  | zero => exact ⟨rfl, hd⟩
  | succ n ih =>
    have h1 := (hypermapOfFan V E).node_permutes.mem
      (x := (v, (azimCycle (EE v E) 0 v)^[n] u)) (by rw [hdart]; exact ih.2)
    rw [hdart, hnode, (dart_facts hfan hfs ih.2).2.2.2] at h1
    rw [iterate_succ_apply', iterate_succ_apply', ih.1, hnode,
      (dart_facts hfan hfs ih.2).2.2.2]
    exact ⟨rfl, h1⟩

theorem fan_dart_mem (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {v u : Space}
    (hd : (v, u) ∈ dartsOfHyp E V) : v ∈ V ∧ u ∈ V := by
  have ho : ({v, u} : Set Space) ∈ E := (dart_facts hfan hfs hd).1
  exact ⟨hfan.1 ⟨{v, u}, ho, by simp⟩, hfan.1 ⟨{v, u}, ho, by simp⟩⟩

theorem fan_dart_exists (hfan : FAN 0 V E) (hfs : fullySurrounded V E) {v : Space}
    (hv : v ∈ V) : ∃ u, (v, u) ∈ dartsOfHyp E V := by
  by_cases he : EE v E = ∅
  · have hd : (v, v) ∈ dartsOfHyp E V := Or.inr ⟨rfl, hv, he⟩
    have := (dart_facts hfan hfs hd).1
    rw [he] at this
    exact absurd this (notMem_empty v)
  · obtain ⟨u, hu⟩ := nonempty_iff_ne_empty.2 he
    exact ⟨u, Or.inl hu⟩

end fan

section list
variable {L : List (List ℕ)}

theorem dart_fst_elem (hg : GoodList L) {d : ℕ × ℕ} (hd : d ∈ dartsOfList L) :
    d.1 ∈ elementsOfList L := by
  obtain ⟨l, hl, j, rfl⟩ := (mem_darts hg).1 hd
  exact mem_elements.2 ⟨l, hl, cyc_mem (hg.2.1 l hl) j⟩

theorem elem_dart (hg : GoodList L) {x : ℕ} (hx : x ∈ elementsOfList L) :
    ∃ d ∈ dartsOfList L, d.1 = x := by
  obtain ⟨l, hl, hxl⟩ := mem_elements.1 hx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hxl
  refine ⟨pr l k, pr_mem hg hl _, ?_⟩
  show cyc l (k : ℤ) = l[k]
  rw [cyc_idx hk (q := 0) (by simp), getD_lt hk]

end list

variable {V : Set Space} {E : Set (Set Space)} {L : List (List ℕ)}

/-- `lp_cond_lemma`. -/
theorem lp_cond_lemma {f : Space × Space → ℕ × ℕ} (hlp : lpFan V E) (hg : GoodList L)
    (hn : GoodListNodes L)
    (hf : Hypermap.HypIso f (hypermapOfFan V E) (hypermapOfList L)) :
    ∃ g h, lpCond L g h V E := by
  classical
  obtain ⟨hfan, hfs, hdiag, hsub, hpack⟩ := hlp
  obtain ⟨hdart, hedge, -, -⟩ := fan_elms hfan
  obtain ⟨ldart, ledge, -, -⟩ := good_elms hg
  have hD : ∀ d, d ∈ dartsOfHyp E V → f d ∈ dartsOfList L := fun d hd => by
    have := hf.1.mapsTo (show d ∈ (hypermapOfFan V E).dart by rw [hdart]; exact hd)
    rwa [ldart] at this
  have key1 : ∀ v u b, (v, u) ∈ dartsOfHyp E V → (v, b) ∈ dartsOfHyp E V →
      (f (v, b)).1 = (f (v, u)).1 := by
    intro v u b hu hb
    obtain ⟨n, hn'⟩ := azimCycle_orbit (fan_cyclicAt hfan v) (dart_facts hfan hfs hu).1
      (dart_facts hfan hfs hb).1
    have h1 := hf.node_iter (x := (v, u)) (by rw [hdart]; exact hu) n
    rw [(fan_node_iter hfan hfs hu n).1, hn'] at h1
    have h2 : f (v, b) ∈ (hypermapOfList L).node (f (v, u)) := by
      rw [h1]
      exact mem_orbitMap.2 ⟨n, rfl⟩
    rw [list_node_eq hg hn (hD _ hu)] at h2
    exact h2.2
  let w : Space → Space := fun v =>
    if hv : v ∈ V then Classical.choose (fan_dart_exists hfan hfs hv) else v
  have hw : ∀ v ∈ V, (v, w v) ∈ dartsOfHyp E V := fun v hv => by
    simp only [w, hv, ↓reduceDIte]
    exact Classical.choose_spec (fan_dart_exists hfan hfs hv)
  let hN : Space → ℕ := fun v => (f (v, w v)).1
  have hfst : ∀ v u, (v, u) ∈ dartsOfHyp E V → f (v, u) = (hN v, hN u) := by
    intro v u hd
    obtain ⟨hvV, huV⟩ := fan_dart_mem hfan hfs hd
    have hdH : (v, u) ∈ (hypermapOfFan V E).dart := by rw [hdart]; exact hd
    have hd' : (u, v) ∈ dartsOfHyp E V := by
      have := (hypermapOfFan V E).edge_permutes.mem hdH
      rwa [hdart, hedge, ee_dart hd] at this
    have e1 : (f (v, u)).1 = hN v := key1 v (w v) u (hw v hvV) hd
    have e2 : (f (u, v)).1 = hN u := key1 u (w u) v (hw u huV) hd'
    have e3 := (hf.2 (v, u) hdH).1
    rw [hedge, ee_dart hd, ledge, res_mem (hD _ hd)] at e3
    refine Prod.ext e1 ?_
    show (f (v, u)).2 = hN u
    rw [← e2, ← e3]
    rfl
  have hbij : BijOn hN V (elementsOfList L) := by
    refine ⟨fun v hv => dart_fst_elem hg (hD _ (hw v hv)), ?_, ?_⟩
    · intro v hv v' hv' heq
      have h2 : f (v', w v') ∈ (hypermapOfList L).node (f (v, w v)) := by
        rw [list_node_eq hg hn (hD _ (hw v hv))]
        exact ⟨hD _ (hw v' hv'), heq.symm⟩
      obtain ⟨m, hm⟩ := mem_orbitMap.1 h2
      have hvD : (v, w v) ∈ (hypermapOfFan V E).dart := by rw [hdart]; exact hw v hv
      have h3 := hf.node_iter hvD m
      rw [hm] at h3
      have h4 := hf.1.injOn (iterate_orbit (hypermapOfFan V E).node_permutes m hvD)
        (show (v', w v') ∈ (hypermapOfFan V E).dart by rw [hdart]; exact hw v' hv') h3
      rw [(fan_node_iter hfan hfs (hw v hv) m).1] at h4
      exact congrArg Prod.fst h4
    · intro x hx
      obtain ⟨d, hd, rfl⟩ := elem_dart hg hx
      obtain ⟨⟨v, u⟩, hvu, e⟩ := hf.1.surjOn
        (show d ∈ (hypermapOfList L).dart by rw [ldart]; exact hd)
      rw [hdart] at hvu
      have := hfst v u hvu
      rw [e] at this
      exact ⟨v, (fan_dart_mem hfan hfs hvu).1, (congrArg Prod.fst this).symm⟩
  let h : ℕ → Space := fun x => if x ∈ elementsOfList L then invFunOn hN V x else 0
  have hleft : ∀ v ∈ V, h (hN v) = v := fun v hv => by
    have hm : hN v ∈ elementsOfList L := hbij.mapsTo hv
    simp only [h, hm, ↓reduceIte]
    exact hbij.injOn.leftInvOn_invFunOn hv
  have hbh : BijOn h (elementsOfList L) V :=
    (BijOn.symm hbij.invOn_invFunOn.symm hbij).congr fun x hx => by simp only [h, hx, ↓reduceIte]
  have hgf : ∀ d ∈ (hypermapOfFan V E).dart, (fun d : ℕ × ℕ => (h d.1, h d.2)) (f d) = d := by
    rintro ⟨v, u⟩ hd
    rw [hdart] at hd
    obtain ⟨hvV, huV⟩ := fan_dart_mem hfan hfs hd
    rw [hfst v u hd]
    show (h (hN v), h (hN u)) = (v, u)
    rw [hleft v hvV, hleft u huV]
  refine ⟨fun d => (h d.1, h d.2), h, ⟨hfan, hfs, hdiag, hsub, hpack⟩, hg, hn,
    hf.symm_of_leftInv hgf, hbh, fun d => rfl, fun x => ⟨fun hx => hbh.mapsTo hx, ?_⟩⟩
  intro hV
  by_contra hx
  have e0 : h x = 0 := by simp only [h, hx, ↓reduceIte]
  rw [e0] at hV
  have := (annulus_bounds hsub hV).1
  rw [dist_self] at this
  linarith

/-- `contravening_lp_cond`. -/
theorem contravening_lp_cond {f : Space × Space → ℕ × ℕ} (cV : contravening V)
    (hg : GoodList L) (hn : GoodListNodes L)
    (hf : Hypermap.HypIso f (hypermapOfFan V (ESTD V)) (hypermapOfList L)) :
    ∃ g h, lpCond L g h V (ESTD V) :=
  lp_cond_lemma (contravening_lp_fan cV) hg hn hf

end Kepler.Sample
