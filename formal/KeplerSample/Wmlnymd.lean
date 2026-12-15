/-
Sample port: `WMLNYMD` (`tame/WMLNYMD.hl`): a good graph whose hypermap is tame is tame.

* `tame_correspondence1`: if `g` is a good graph and the hypermap of its list of faces satisfies
  `tame_9a`, `tame_10`, `tame_11a`, `tame_11b`, `tame_12o` and `tame_13a`, then `g` is tame, in
  the sense of the classification (`Tame.tame`);
* `tame_correspondence_iso`: the statement `TameCorrespondenceIso` of `Chain.lean`;
* `no_contravening''`: `no_contravening'` without that hypothesis.

Not Flyspeck's proof.  The weight of a face of the graph is the integer part of `10000` times the
weight of the face of the hypermap.  The constants of the classification (`Tame.squanderFace`,
`Tame.squanderVertex`, `Tame.excessTCount`) are smaller than `10000` times the constants
`d_tame`, `b_tame`, `a_tame` by at least the number of faces at the node
(`squanderVertex_table`), which pays for the rounding.
-/
import KeplerSample.ListTame
import KeplerSample.GoodArchive

namespace Kepler.Sample
open Set Function

/-! ### The constants -/

theorem squanderFace_le (n : ℕ) : (Tame.squanderFace n : ℝ) ≤ 10000 * dTame n := by
  unfold Tame.squanderFace dTame tgt Tame.squanderTarget
  split_ifs <;> norm_num

theorem squanderVertex_table (p q : ℕ) :
    bTame p q = tgt ∨ (Tame.squanderVertex p q : ℝ) + (p + q) ≤ 10000 * bTame p q := by
  by_cases h1 : p = 0 ∧ q = 3
  · obtain ⟨rfl, rfl⟩ := h1
    right
    rw [show bTame 0 3 = 0.618 by simp [bTame], show Tame.squanderVertex 0 3 = 6177 by decide]
    norm_num
  by_cases h2 : p = 0 ∧ q = 4
  · obtain ⟨rfl, rfl⟩ := h2
    right
    rw [show bTame 0 4 = 0.97 by simp [bTame], show Tame.squanderVertex 0 4 = 9696 by decide]
    norm_num
  by_cases h3 : p = 1 ∧ q = 2
  · obtain ⟨rfl, rfl⟩ := h3
    right
    rw [show bTame 1 2 = 0.656 by simp [bTame], show Tame.squanderVertex 1 2 = 6557 by decide]
    norm_num
  by_cases h4 : p = 1 ∧ q = 3
  · obtain ⟨rfl, rfl⟩ := h4
    right
    rw [show bTame 1 3 = 0.618 by simp [bTame], show Tame.squanderVertex 1 3 = 6176 by decide]
    norm_num
  by_cases h5 : p = 2 ∧ q = 1
  · obtain ⟨rfl, rfl⟩ := h5
    right
    rw [show bTame 2 1 = 0.797 by simp [bTame], show Tame.squanderVertex 2 1 = 7967 by decide]
    norm_num
  by_cases h6 : p = 2 ∧ q = 2
  · obtain ⟨rfl, rfl⟩ := h6
    right
    rw [show bTame 2 2 = 0.412 by simp [bTame], show Tame.squanderVertex 2 2 = 4116 by decide]
    norm_num
  by_cases h7 : p = 2 ∧ q = 3
  · obtain ⟨rfl, rfl⟩ := h7
    right
    rw [show bTame 2 3 = 1.2851 by simp [bTame], show Tame.squanderVertex 2 3 = 12846 by decide]
    norm_num
  by_cases h8 : p = 3 ∧ q = 1
  · obtain ⟨rfl, rfl⟩ := h8
    right
    rw [show bTame 3 1 = 0.311 by simp [bTame], show Tame.squanderVertex 3 1 = 3106 by decide]
    norm_num
  by_cases h9 : p = 3 ∧ q = 2
  · obtain ⟨rfl, rfl⟩ := h9
    right
    rw [show bTame 3 2 = 0.817 by simp [bTame], show Tame.squanderVertex 3 2 = 8165 by decide]
    norm_num
  by_cases h10 : p = 4 ∧ q = 0
  · obtain ⟨rfl, rfl⟩ := h10
    right
    rw [show bTame 4 0 = 0.347 by simp [bTame], show Tame.squanderVertex 4 0 = 3466 by decide]
    norm_num
  by_cases h11 : p = 4 ∧ q = 1
  · obtain ⟨rfl, rfl⟩ := h11
    right
    rw [show bTame 4 1 = 0.366 by simp [bTame], show Tame.squanderVertex 4 1 = 3655 by decide]
    norm_num
  by_cases h12 : p = 5 ∧ q = 0
  · obtain ⟨rfl, rfl⟩ := h12
    right
    rw [show bTame 5 0 = 0.04 by simp [bTame], show Tame.squanderVertex 5 0 = 395 by decide]
    norm_num
  by_cases h13 : p = 5 ∧ q = 1
  · obtain ⟨rfl, rfl⟩ := h13
    right
    rw [show bTame 5 1 = 1.136 by simp [bTame], show Tame.squanderVertex 5 1 = 11354 by decide]
    norm_num
  by_cases h14 : p = 6 ∧ q = 0
  · obtain ⟨rfl, rfl⟩ := h14
    right
    rw [show bTame 6 0 = 0.686 by simp [bTame], show Tame.squanderVertex 6 0 = 6854 by decide]
    norm_num
  by_cases h15 : p = 7 ∧ q = 0
  · obtain ⟨rfl, rfl⟩ := h15
    right
    rw [show bTame 7 0 = 1.450 by simp [bTame], show Tame.squanderVertex 7 0 = 14493 by decide]
    norm_num
  left
  unfold bTame
  simp only [Prod.mk.injEq]
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_neg h11, if_neg h12, if_neg h13, if_neg h14, if_neg h15]

/-! ### Lists -/

theorem floor_sums {γ : Type*} (u : γ → ℝ) (M : List γ) (h : ∀ l ∈ M, 0 ≤ u l) :
    (((M.map fun l => ⌊u l⌋₊).sum : ℕ) : ℝ) ≤ (M.map u).sum ∧
      (M.map u).sum ≤ (((M.map fun l => ⌊u l⌋₊).sum : ℕ) : ℝ) + M.length := by
  induction M with
  | nil => simp
  | cons a t ih =>
    obtain ⟨i1, i2⟩ := ih fun l hl => h l (List.mem_cons_of_mem _ hl)
    have f1 := Nat.floor_le (h a List.mem_cons_self)
    have f2 := Nat.lt_floor_add_one (u a)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast at i1 i2 ⊢
    constructor <;> linarith

theorem countP_split {γ : Type*} (p p1 p2 p3 : γ → Bool) (M : List γ)
    (h : ∀ a ∈ M, (p a).toNat = (p1 a).toNat + (p2 a).toNat + (p3 a).toNat) :
    M.countP p = M.countP p1 + M.countP p2 + M.countP p3 := by
  induction M with
  | nil => simp
  | cons a t ih =>
    have ih' := ih fun l hl => h l (List.mem_cons_of_mem _ hl)
    have ha := h a List.mem_cons_self
    revert ha
    simp only [List.countP_cons]
    cases p a <;> cases p1 a <;> cases p2 a <;> cases p3 a <;> simp <;> omega

/-- The faces of the list that contain `v` and whose length satisfies `c`. -/
def facesWith (L : List (List ℕ)) (c : ℕ → Bool) (v : ℕ) : List (List ℕ) :=
  L.filter fun l => decide (v ∈ l) && c l.length

theorem facesWith_sub {L : List (List ℕ)} {c : ℕ → Bool} {v : ℕ} :
    ∀ l ∈ facesWith L c v, l ∈ L := fun _ hl => (List.mem_filter.1 hl).1

theorem facesWith_split (L : List (List ℕ)) (v : ℕ) (h : ∀ l ∈ L, 3 ≤ l.length) :
    (facesWith L (fun _ => true) v).length =
      (facesWith L (fun n => n == 3) v).length + (facesWith L (fun n => n == 4) v).length +
        (facesWith L (fun n => decide (5 ≤ n)) v).length := by
  unfold facesWith
  simp only [← List.countP_eq_length_filter]
  apply countP_split
  intro l hl
  have h3 := h l hl
  by_cases hv : v ∈ l
  · rcases (show l.length = 3 ∨ l.length = 4 ∨ 5 ≤ l.length by omega) with e | e | e
    · simp [hv, e]
    · simp [hv, e]
    · have e3 : l.length ≠ 3 := by omega
      have e4 : l.length ≠ 4 := by omega
      simp [hv, e, e3, e4]
  · simp [hv]

section list
variable {L : List (List ℕ)}

theorem facesWith_nodup (hg : GoodList L) (c : ℕ → Bool) (v : ℕ) : (facesWith L c v).Nodup :=
  (list_nodup hg).filter _

theorem list_meet (hg : GoodList L) (hn : GoodListNodes L) {P : ℕ → Prop} {c : ℕ → Bool}
    (hc : ∀ n, P n ↔ c n = true) {x : ℕ × ℕ} (hx : x ∈ dartsOfList L) :
    (hypermapOfList L).meet P x = faceDarts '' {l | l ∈ facesWith L c x.1} := by
  rw [meet_eq hg hn P hx]
  congr 1
  ext l
  simp [facesWith, hc]

theorem list_meet_card (hg : GoodList L) (hn : GoodListNodes L) {P : ℕ → Prop} {c : ℕ → Bool}
    (hc : ∀ n, P n ↔ c n = true) {x : ℕ × ℕ} (hx : x ∈ dartsOfList L) :
    ((hypermapOfList L).meet P x).ncard = (facesWith L c x.1).length := by
  rw [list_meet hg hn hc hx, image_ncard hg (facesWith_nodup hg c x.1) facesWith_sub]

theorem list_meet_sum (hg : GoodList L) (hn : GoodListNodes L) {P : ℕ → Prop} {c : ℕ → Bool}
    (hc : ∀ n, P n ↔ c n = true) {x : ℕ × ℕ} (hx : x ∈ dartsOfList L)
    (w : Set (ℕ × ℕ) → ℝ) :
    ∑ᶠ F ∈ (hypermapOfList L).meet P x, w F =
      ((facesWith L c x.1).map fun l => w (faceDarts l)).sum := by
  rw [list_meet hg hn hc hx, image_sum hg (facesWith_nodup hg c x.1) facesWith_sub]

theorem dart_at (hg : GoodList L) {l : List ℕ} {v : ℕ} (hl : l ∈ L) (hv : v ∈ l) :
    ∃ x ∈ dartsOfList L, x.1 = v ∧ (hypermapOfList L).face x = faceDarts l := by
  obtain ⟨j, hj⟩ := exists_cyc hv
  exact ⟨pr l j, pr_mem hg hl j, hj, face_orbit hg hl j⟩

end list

/-! ### Graphs -/

section graph
variable {g : Tame.Graph}

theorem all_final (h : g.final = true) {f : Tame.Face} (hf : f ∈ g.faces) : f.final = true := by
  unfold Tame.Graph.final Tame.Graph.nonFinals at h
  rw [List.isEmpty_iff] at h
  have := List.filter_eq_nil_iff.1 h f hf
  simpa using this

theorem mem_fgraph {f : Tame.Face} (hf : f ∈ g.faces) : f.vertices ∈ Tame.fgraph g :=
  List.mem_map.2 ⟨f, hf, rfl⟩

theorem facesWith_eq (g : Tame.Graph) (c : ℕ → Bool) (v : ℕ) :
    facesWith (Tame.fgraph g) c v =
      (g.faces.filter fun f => decide (v ∈ f.vertices) && c f.vertices.length).map
        fun f => f.vertices := by
  unfold facesWith Tame.fgraph
  rw [List.filter_map]
  rfl

theorem count_at (hG : goodGraph g) {v : ℕ} (hv : v ∈ g.vertices) (c : ℕ → Bool) :
    ((g.facesAt v).filter fun f => f.final && c f.vertices.length).length =
      (facesWith (Tame.fgraph g) c v).length := by
  rw [facesWith_eq, List.length_map, ← ((hG.2.2.2.2.1 v hv).filter _).length_eq]
  unfold facesAtV2
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro f hf
  rw [all_final hG.2.2.1 hf]
  simp [Bool.and_comm]

theorem degree_at (hG : goodGraph g) {v : ℕ} (hv : v ∈ g.vertices) :
    g.degree v = (facesWith (Tame.fgraph g) (fun _ => true) v).length := by
  unfold Tame.Graph.degree
  rw [facesWith_eq, List.length_map, ← (hG.2.2.2.2.1 v hv).length_eq]
  unfold facesAtV2
  simp

theorem sum_at (hG : goodGraph g) {v : ℕ} (hv : v ∈ g.vertices) (W : List ℕ → ℕ)
    (c : ℕ → Bool) :
    Tame.listSum ((g.facesAt v).filter fun f => c f.vertices.length) (fun f => W f.vertices) =
      ((facesWith (Tame.fgraph g) c v).map W).sum := by
  unfold Tame.listSum
  rw [facesWith_eq, List.map_map, ← (((hG.2.2.2.2.1 v hv).filter _).map _).sum_eq]
  unfold facesAtV2
  have e : (g.faces.filter fun f => decide (v ∈ f.vertices)).filter
      (fun f => c f.vertices.length) =
      g.faces.filter fun f => decide (v ∈ f.vertices) && c f.vertices.length := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro f _
    simp [Bool.and_comm]
  rw [e]
  rfl

theorem sum_at_all (hG : goodGraph g) {v : ℕ} (hv : v ∈ g.vertices) (W : List ℕ → ℕ) :
    Tame.listSum (g.facesAt v) (fun f => W f.vertices) =
      ((facesWith (Tame.fgraph g) (fun _ => true) v).map W).sum := by
  unfold Tame.listSum
  rw [facesWith_eq, List.map_map, ← ((hG.2.2.2.2.1 v hv).map _).sum_eq]
  unfold facesAtV2
  simp only [Bool.and_true]
  rfl

/-- The numbers of triangles, quadrilaterals, exceptional faces and darts at a node. -/
theorem node_stats (hG : goodGraph g) {x : ℕ × ℕ} (hx : x ∈ dartsOfList (Tame.fgraph g))
    (hv : x.1 ∈ g.vertices) :
    ((hypermapOfList (Tame.fgraph g)).setOfTrianglesMeetingNode x).ncard = g.tri x.1 ∧
      ((hypermapOfList (Tame.fgraph g)).setOfQuadrilateralsMeetingNode x).ncard = g.quad x.1 ∧
      ((hypermapOfList (Tame.fgraph g)).setOfExceptionalMeetingNode x).ncard = g.except x.1 ∧
      ((hypermapOfList (Tame.fgraph g)).node x).ncard = g.degree x.1 := by
  have hg := hG.1
  have hn := hG.2.1
  have hu := hG.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Hypermap.tri_eq_meet, list_meet_card hg hn (c := fun n => n == 3) (by simp) hx]
    exact (count_at hG hv _).symm
  · rw [Hypermap.quad_eq_meet, list_meet_card hg hn (c := fun n => n == 4) (by simp) hx]
    exact (count_at hG hv _).symm
  · rw [Hypermap.exc_eq_meet, list_meet_card hg hn (c := fun n => decide (5 ≤ n)) (by simp) hx]
    exact (count_at hG hv _).symm
  · rw [node_ncard hg hn hu hx, list_meet_card hg hn (c := fun _ => true) (by simp) hx]
    exact (degree_at hG hv).symm

theorem node_type (hG : goodGraph g) {x : ℕ × ℕ} (hx : x ∈ dartsOfList (Tame.fgraph g))
    (hv : x.1 ∈ g.vertices) :
    (hypermapOfList (Tame.fgraph g)).typeOfNode x = g.vertextype x.1 := by
  obtain ⟨s1, s2, s3, -⟩ := node_stats hG hx hv
  unfold Hypermap.typeOfNode Tame.Graph.vertextype
  rw [s1, s2, s3]

theorem vertex_face (hG : goodGraph g) {v : ℕ} (hv : v ∈ g.vertices) :
    ∃ l ∈ Tame.fgraph g, v ∈ l := by
  have : v ∈ {v | v ∈ g.vertices} := hv
  rw [hG.2.2.2.2.2] at this
  exact mem_elements.1 this

/-- A dart at a vertex with an exceptional face, in that face. -/
theorem exc_dart (hG : goodGraph g) {v : ℕ} (hv : v ∈ g.vertices) (he : g.except v ≠ 0) :
    ∃ x ∈ dartsOfList (Tame.fgraph g), x.1 = v ∧
      (hypermapOfList (Tame.fgraph g)).exceptionalFace x := by
  have hc : (facesWith (Tame.fgraph g) (fun n => decide (5 ≤ n)) v).length ≠ 0 := by
    rw [← count_at hG hv]
    exact he
  obtain ⟨l, hl⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero hc)
  obtain ⟨hlL, hl2⟩ := List.mem_filter.1 hl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hl2
  obtain ⟨x, hx, hxv, hface⟩ := dart_at hG.1 hlL hl2.1
  refine ⟨x, hx, hxv, ?_⟩
  unfold Hypermap.exceptionalFace
  rw [hface, faceDarts_ncard hG.1 hlL]
  exact hl2.2

end graph

/-! ### The correspondence -/

/-- `tame_correspondence1`. -/
theorem tame_correspondence1 {g : Tame.Graph} (hG : goodGraph g)
    (t9 : (hypermapOfList (Tame.fgraph g)).Tame9a)
    (t10 : (hypermapOfList (Tame.fgraph g)).Tame10)
    (t11a : (hypermapOfList (Tame.fgraph g)).Tame11a)
    (t11b : (hypermapOfList (Tame.fgraph g)).Tame11b)
    (t12 : (hypermapOfList (Tame.fgraph g)).Tame12o)
    (t13 : (hypermapOfList (Tame.fgraph g)).Tame13a) : Tame.tame g := by
  have hg := hG.1
  have hn := hG.2.1
  have hD := (good_elms hg).1
  have hlen : ∀ l ∈ Tame.fgraph g, 3 ≤ l.length ∧ l.length ≤ 6 := by
    intro l hl
    have := t9 (pr l 0) (by rw [hD]; exact pr_mem hg hl 0)
    rw [face_orbit hg hl, faceDarts_ncard hg hl] at this
    exact ⟨this.1, this.2⟩
  have hdart : ∀ v ∈ g.vertices, ∃ x ∈ dartsOfList (Tame.fgraph g), x.1 = v := by
    intro v hv
    obtain ⟨l, hl, hvl⟩ := vertex_face hG hv
    obtain ⟨x, hx, hxv, -⟩ := dart_at hg hl hvl
    exact ⟨x, hx, hxv⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    exact hlen _ (mem_fgraph hf)
  · have h1 := numberOfNodes_eq hg hn
    rw [← hG.2.2.2.2.2] at h1
    have h2 : {v | v ∈ g.vertices}.ncard = g.countVertices := by
      show {v | v ∈ List.range g.countVertices}.ncard = _
      rw [ncard_list List.nodup_range, List.length_range]
    unfold Hypermap.Tame10 at t10
    rw [h1, h2] at t10
    simp only [mem_insert_iff, mem_singleton_iff] at t10
    unfold Tame.tame10
    omega
  · intro v hv
    obtain ⟨x, hx, rfl⟩ := hdart v hv
    rw [← (node_stats hG hx hv).2.2.2]
    exact t11a x (by rw [hD]; exact hx)
  · intro v hv
    by_cases he : g.except v = 0
    · obtain ⟨x, hx, rfl⟩ := hdart v hv
      rw [if_pos he, ← (node_stats hG hx hv).2.2.2]
      exact t11b x (by rw [hD]; exact hx)
    · obtain ⟨x, hx, rfl, hexc⟩ := exc_dart hG hv he
      rw [if_neg he, ← (node_stats hG hx hv).2.2.2]
      exact (t12 x).2 hexc
  · rintro v hv ⟨he, hd⟩
    obtain ⟨x, hx, rfl, hexc⟩ := exc_dart hG hv he
    rw [← node_type hG hx hv]
    exact (t12 x).1 ⟨hexc, by rw [(node_stats hG hx hv).2.2.2]; exact hd⟩
  · obtain ⟨w, ⟨a1, a2, a3⟩, htot⟩ := t13
    obtain ⟨u, hu⟩ : ∃ u : List ℕ → ℝ, ∀ l, u l = 10000 * w (faceDarts l) := ⟨_, fun _ => rfl⟩
    have hw : ∀ l ∈ Tame.fgraph g, dTame l.length ≤ w (faceDarts l) := by
      intro l hl
      have := a1 (pr l 0) (by rw [hD]; exact pr_mem hg hl 0)
      rw [face_orbit hg hl, faceDarts_ncard hg hl] at this
      exact this
    have hw0 : ∀ l ∈ Tame.fgraph g, 0 ≤ w (faceDarts l) := fun l hl =>
      (dTame_nonneg _).trans (hw l hl)
    have hu0 : ∀ l ∈ Tame.fgraph g, 0 ≤ u l := fun l hl => by
      rw [hu]
      exact mul_nonneg (by norm_num) (hw0 l hl)
    have usum : ∀ M : List (List ℕ),
        (M.map u).sum = 10000 * (M.map fun l => w (faceDarts l)).sum := by
      intro M
      rw [← List.sum_map_mul_left]
      congr 1
      exact List.map_congr_left fun l _ => hu l
    have htot' : ((Tame.fgraph g).map fun l => w (faceDarts l)).sum < tgt := by
      unfold Hypermap.totalWeight at htot
      rwa [list_faceSet_eq hg, image_sum hg (list_nodup hg) (fun _ h => h)] at htot
    refine ⟨fun f => ⌊u f.vertices⌋₊, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro f hf
      apply Nat.le_floor
      have h1 := hw _ (mem_fgraph hf)
      have h2 := squanderFace_le f.vertices.length
      rw [hu]
      linarith
    · intro v hv he
      obtain ⟨x, hx, rfl⟩ := hdart v hv
      obtain ⟨s1, s2, s3, -⟩ := node_stats hG hx hv
      have hsum := a2 x ⟨by rw [hD]; exact hx, by rw [s3]; exact he⟩
      rw [s1, s2, Hypermap.face_eq_meet,
        list_meet_sum hg hn (c := fun _ => true) (by simp) hx] at hsum
      rw [sum_at_all hG hv fun l => ⌊u l⌋₊]
      have hsplit := facesWith_split (Tame.fgraph g) x.1 fun l hl => (hlen l hl).1
      rw [← count_at hG hv (fun n => n == 3), ← count_at hG hv (fun n => n == 4),
        ← count_at hG hv (fun n => decide (5 ≤ n))] at hsplit
      have hsplit' : (facesWith (Tame.fgraph g) (fun _ => true) x.1).length =
          g.tri x.1 + g.quad x.1 := by
        have e0 : ((g.facesAt x.1).filter fun f =>
            f.final && decide (5 ≤ f.vertices.length)).length = 0 := he
        rw [e0] at hsplit
        exact hsplit
      have hfl := (floor_sums u (facesWith (Tame.fgraph g) (fun _ => true) x.1)
        fun l hl => hu0 l (facesWith_sub l hl)).2
      rw [usum, hsplit'] at hfl
      rcases squanderVertex_table (g.tri x.1) (g.quad x.1) with hb | hb
      · exfalso
        have hle : ((facesWith (Tame.fgraph g) (fun _ => true) x.1).map
            fun l => w (faceDarts l)).sum ≤
            ((Tame.fgraph g).map fun l => w (faceDarts l)).sum := by
          apply List.Sublist.sum_le_sum (List.filter_sublist.map _)
          intro a ha
          obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha
          exact hw0 l hl
        rw [hb] at hsum
        linarith
      · have : (Tame.squanderVertex (g.tri x.1) (g.quad x.1) : ℝ) ≤
            (((facesWith (Tame.fgraph g) (fun _ => true) x.1).map fun l => ⌊u l⌋₊).sum : ℕ) := by
          push_cast at hfl ⊢
          linarith
        exact_mod_cast this
    · intro v hv ht
      obtain ⟨x, hx, rfl⟩ := hdart v hv
      obtain ⟨s1, -, -, -⟩ := node_stats hG hx hv
      have hsum := a3 x ⟨by rw [hD]; exact hx, by rw [node_type hG hx hv]; exact ht⟩
      rw [Hypermap.tri_eq_meet, list_meet_sum hg hn (c := fun n => n == 3) (by simp) hx] at hsum
      have h5 : (facesWith (Tame.fgraph g) (fun n => n == 3) x.1).length = 5 := by
        rw [← count_at hG hv]
        exact (Prod.mk.inj ht).1
      rw [sum_at hG hv (fun l => ⌊u l⌋₊) (fun n => n == 3)]
      have hfl := (floor_sums u (facesWith (Tame.fgraph g) (fun n => n == 3) x.1)
        fun l hl => hu0 l (facesWith_sub l hl)).2
      rw [usum, h5] at hfl
      have : (Tame.excessTCount : ℝ) ≤
          (((facesWith (Tame.fgraph g) (fun n => n == 3) x.1).map fun l => ⌊u l⌋₊).sum : ℕ) := by
        unfold Tame.excessTCount
        unfold aTame at hsum
        push_cast at hfl ⊢
        linarith
      exact_mod_cast this
    · have e : Tame.listSum g.faces (fun f => ⌊u f.vertices⌋₊) =
          ((Tame.fgraph g).map fun l => ⌊u l⌋₊).sum := by
        unfold Tame.listSum Tame.fgraph
        rw [List.map_map]
        rfl
      rw [e]
      have hfl := (floor_sums u (Tame.fgraph g) hu0).1
      rw [usum] at hfl
      have : ((((Tame.fgraph g).map fun l => ⌊u l⌋₊).sum : ℕ) : ℝ) <
          (Tame.squanderTarget : ℕ) := by
        unfold Tame.squanderTarget
        unfold tgt at htot'
        push_cast at hfl ⊢
        linarith
      exact_mod_cast this

/-- `tame_correspondence_iso`. -/
theorem tame_correspondence_iso : TameCorrespondenceIso := by
  intro g H hG hH hiso
  obtain ⟨-, -, -, -, -, -, t9, t10, t11a, t11b, t12, t13⟩ := hH
  exact tame_correspondence1 hG (Hypermap.tame9a_iso t9 hiso) (Hypermap.tame10_iso t10 hiso)
    (Hypermap.tame11a_iso t11a hiso) (Hypermap.tame11b_iso t11b hiso)
    (Hypermap.tame12o_iso t12 hiso) (Hypermap.tame13a_iso t13 hiso)

/-- `no_contravening'`, with `tame_correspondence_iso`. -/
theorem no_contravening'' (ineqs : Flyspeck.P_kcblrqc_ineq_def) (lp : Flyspeck.P_lp_ineqs)
    (hmain : lpMainEstimate) (hclass : Tame.TameClassification)
    (hplane : RestrictedHypermapsArePlanegraphs)
    (hlp : LinearProgrammingResults Tame.Archive) (V : Set Space) : ¬ contravening V :=
  no_contravening' ineqs lp hmain hclass hplane tame_correspondence_iso hlp V

end Kepler.Sample
