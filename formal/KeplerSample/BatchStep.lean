/-
Sample port, stage 16 of `restricted_hypermaps_are_planegraphs_v4`: one more triple in
`nfgtrans'` and in `b_nfgtrans0` (`nfgtrans_suc`, `nfgtrans_fst`, `b_nfgtrans1`,
`b_nfgtrans_induction` of `tame/reduction3.hl`).

* `Tame.altN`, `Tame.alt2_append`, `Tame.alt2_count`: `subdivFace0_alt2` on a list with more
  triples at the end, and its counter;
* `Tame.beta_nones`, `Tame.beta_split`, `Tame.beta_next`: steps of `subdivFace0_beta`;
* `dt_append`, `dt_single`, `dt_single_nil`: `dest_triple0` with one more triple;
* `coreTriple_take_succ`, `batch_last`;
* `nfgtrans_succ` (`nfgtrans_suc` with `nfgtrans_fst`);
* `beta_tail`, `beta_seg`, `bNfgtrans0_one` (`b_nfgtrans1`), `bNfgtrans0_succ`
  (`b_nfgtrans_induction`).

Not Flyspeck's proofs.
-/
import KeplerSample.ReductionE

namespace Tame

theorem splitFace_count (g : Graph) (u v : Nat) (f : Face) (ws : List Nat) :
    (splitFace g u v f ws).2.2.countVertices = g.countVertices + ws.length := rfl

/-- The counter of `subdivFace0_alt2` after the triples of a list. -/
def altN : Nat → List (Nat × Nat × Nat) → Nat
  | n0, [] => n0
  | n0, (_, _, n) :: rest => altN (n + n0) rest

theorem alt2_append : ∀ (A : List (Nat × Nat × Nat)) (g : Graph) (f : Face) (n0 : Nat)
    (B : List (Nat × Nat × Nat)),
    subdivFace0Alt2 g f n0 (A ++ B) =
      subdivFace0Alt2 (subdivFace0Alt2 g f n0 A).2 (subdivFace0Alt2 g f n0 A).1 (altN n0 A) B := by
  intro A
  induction A with
  | nil => intro g f n0 B; rfl
  | cons t A ih =>
    intro g f n0 B
    obtain ⟨u, v, n⟩ := t
    exact ih _ _ _ B

/-- `nfgtrans_fst`. -/
theorem alt2_count : ∀ (A : List (Nat × Nat × Nat)) (g : Graph) (f : Face) (n0 : Nat),
    n0 = g.countVertices → altN n0 A = (subdivFace0Alt2 g f n0 A).2.countVertices := by
  intro A
  induction A with
  | nil => intro g f n0 h; exact h
  | cons t A ih =>
    intro g f n0 h
    obtain ⟨u, v, n⟩ := t
    refine ih _ _ _ ?_
    rw [splitFace_count, length_upt, h, Nat.add_comm]

theorem beta_nones (g : Graph) (f : Face) (u : Nat) (l : List (Option Nat)) : ∀ (n k : Nat),
    subdivFace0Beta g f (some u) k (List.replicate n none ++ l) =
      subdivFace0Beta g f (some u) (n + k) l := by
  intro n
  induction n with
  | zero => intro k; rw [Nat.zero_add]; rfl
  | succ n ih =>
    intro k
    have e : subdivFace0Beta g f (some u) k (List.replicate (n + 1) none ++ l) =
        subdivFace0Beta g f (some u) (k + 1) (List.replicate n none ++ l) := by
      simp only [List.replicate_succ, List.cons_append, subdivFace0Beta]
    rw [e, ih, show n + (k + 1) = n + 1 + k by omega]

theorem beta_split (g : Graph) (f : Face) {u v n : Nat} (l : List (Option Nat))
    (h : ¬ (nextVertex f u = v ∧ n = 0)) :
    subdivFace0Beta g f (some u) n (some v :: l) =
      subdivFace0Beta (splitFace g u v f (upt g.countVertices (g.countVertices + n))).2.2
        (splitFace g u v f (upt g.countVertices (g.countVertices + n))).2.1 (some v) 0 l := by
  simp only [subdivFace0Beta, h, ↓reduceIte]

theorem beta_next (g : Graph) (f : Face) {u v : Nat} (l : List (Option Nat))
    (h : nextVertex f u = v) :
    subdivFace0Beta g f (some u) 0 (some v :: l) = subdivFace0Beta g f (some v) 0 l := by
  simp only [subdivFace0Beta, h, and_self, ↓reduceIte]

end Tame

namespace Kepler.Sample
open Set Function

/-! ### `dest_triple0` with more triples -/

theorem dt_append (f : List ℕ) : ∀ (A : List (ℕ × ℕ × ℕ)) (S : List (Option ℕ))
    (B : List (ℕ × ℕ × ℕ)),
    destTriple0 f S (A ++ B) = destTriple0 f (destTriple0 f S A) B := by
  intro A
  induction A with
  | nil =>
    intro S B
    have e : destTriple0 f S [] = S := by simp [destTriple0]
    rw [e]
    rfl
  | cons t A ih =>
    intro S B
    obtain ⟨u, v, n⟩ := t
    by_cases h1 : S = []
    · simp only [List.cons_append, destTriple0, h1, ↓reduceIte]
      exact ih _ _
    by_cases h2 : (S.getLastD none).getD 0 = u
    · simp only [List.cons_append, destTriple0, h1, h2, ↓reduceIte]
      exact ih _ _
    by_cases h3 : nextEl f ((S.getLastD none).getD 0) = u
    · simp only [List.cons_append, destTriple0, h1, h2, h3, ↓reduceIte]
      exact ih _ _
    · simp only [List.cons_append, destTriple0, h1, h2, h3, ↓reduceIte]
      exact ih _ _

theorem dt_single_nil (f : List ℕ) (u v n : ℕ) :
    destTriple0 f [] [(u, v, n)] = [some u] ++ (List.replicate n none ++ [some v]) := by
  simp [destTriple0]

theorem dt_single (f : List ℕ) {S : List (Option ℕ)} {w : ℕ} (hl : S.getLast? = some (some w))
    (u v n : ℕ) :
    destTriple0 f S [(u, v, n)] =
      S ++ ((if w = u then [] else if nextEl f w = u then [some u]
        else (Tame.between f w u).map some ++ [some u]) ++
          (List.replicate n none ++ [some v])) := by
  have hne : ¬ S = [] := by
    intro e
    rw [e] at hl
    cases hl
  have hu0 : (S.getLastD none).getD 0 = w := by
    rw [List.getLastD_eq_getLast?, hl]
    rfl
  by_cases h2 : w = u
  · simp only [destTriple0, hne, hu0, h2, ↓reduceIte, List.append_assoc, List.nil_append]
  by_cases h3 : nextEl f w = u
  · simp only [destTriple0, hne, hu0, h2, h3, ↓reduceIte, List.append_assoc]
  · simp only [destTriple0, hne, hu0, h2, h3, ↓reduceIte, List.append_assoc]

section
variable {L : List (List ℕ)} {N : List (List (ℕ × ℕ))} {r : List (ℕ × ℕ)} {x : ℕ × ℕ}

theorem coreTriple_take_succ {i : ℕ} (h : i < transformCount L N r x) :
    (coreTriple L N r x).take (i + 1) = (coreTriple L N r x).take i ++
      [((ytrans L N r x i).1, (ztrans L N r x i).1,
        (Tame.between (findFace L x) (ytrans L N r x i) (ztrans L N r x i)).length)] := by
  have e : (coreTriple L N r x)[i]? = some ((ytrans L N r x i).1, (ztrans L N r x i).1,
      (Tame.between (findFace L x) (ytrans L N r x i) (ztrans L N r x i)).length) := by
    rw [coreTriple_eq, List.getElem?_map, List.getElem?_range h]
    rfl
  rw [List.take_add_one, e]
  rfl

/-- The last entry of `batch0`. -/
theorem batch_last (f : List ℕ) {i : ℕ} (h : i < transformCount L N r x) :
    (batch0 f L N r x (i + 1)).getLast? = some (some (ztrans L N r x i).1) := by
  unfold batch0
  rw [dt_last f _ [] (by rw [coreTriple_take_succ h]; simp), coreTriple_take_succ h,
    List.getLastD_concat]

/-- `nfgtrans_suc`, with `nfgtrans_fst`. -/
theorem nfgtrans_succ (g : Tame.Graph) (f : Tame.Face) {i : ℕ}
    (h : i < transformCount L N r x) :
    nfgtrans g f g.countVertices L N r x (i + 1) =
      (Tame.splitFace (nfgtrans g f g.countVertices L N r x i).2 (ytrans L N r x i).1
        (ztrans L N r x i).1 (nfgtrans g f g.countVertices L N r x i).1
        (Tame.upt (nfgtrans g f g.countVertices L N r x i).2.countVertices
          ((nfgtrans g f g.countVertices L N r x i).2.countVertices +
            (Tame.between (findFace L x) (ytrans L N r x i) (ztrans L N r x i)).length))).2 := by
  unfold nfgtrans
  rw [coreTriple_take_succ h, Tame.alt2_append, Tame.alt2_count _ g f _ rfl]
  rfl

end

/-! ### `subdivFace0_beta` on the part of the list that comes from one triple -/

theorem beta_tail {f : Tame.Face} (hn : f.vertices.Nodup) (g : Tame.Graph) {u v n : ℕ}
    (hu : u ∈ f.vertices) (hsplit : ¬ (nextEl f.vertices u = v ∧ n = 0)) :
    Tame.subdivFace0Beta g f (some u) 0 (List.replicate n none ++ [some v]) =
      ((some v, 0),
        (Tame.splitFace g u v f (Tame.upt g.countVertices (g.countVertices + n))).2) := by
  rw [Tame.beta_nones, Tame.beta_split g f [] (by rw [nextVertex_eq_nextEl hn hu]; exact hsplit)]
  simp only [Tame.subdivFace0Beta]
  rfl

theorem beta_seg {f : Tame.Face} (c : List ℕ) (hn : f.vertices.Nodup) (g : Tame.Graph)
    {w u v n : ℕ} (hw : w ∈ f.vertices) (hu : u ∈ f.vertices)
    (hsplit : ¬ (nextEl f.vertices u = v ∧ n = 0))
    (hbet : w ≠ u → Tame.between c w u = Tame.between f.vertices w u)
    (hnext : nextEl f.vertices w = u ↔ nextEl c w = u) :
    Tame.subdivFace0Beta g f (some w) 0
        ((if w = u then [] else if nextEl c w = u then [some u]
          else (Tame.between c w u).map some ++ [some u]) ++
            (List.replicate n none ++ [some v])) =
      ((some v, 0),
        (Tame.splitFace g u v f (Tame.upt g.countVertices (g.countVertices + n))).2) := by
  have key : Tame.subdivFace0Beta g f (some w) 0
        ((if w = u then [] else if nextEl c w = u then [some u]
          else (Tame.between c w u).map some ++ [some u]) ++
            (List.replicate n none ++ [some v])) =
      Tame.subdivFace0Beta g f (some u) 0 (List.replicate n none ++ [some v]) := by
    by_cases h2 : w = u
    · simp only [h2, ↓reduceIte, List.nil_append]
    by_cases h3 : nextEl c w = u
    · simp only [h2, h3, ↓reduceIte]
      exact Tame.beta_next g f _ (by rw [nextVertex_eq_nextEl hn hw]; exact hnext.2 h3)
    · simp only [h2, h3, ↓reduceIte]
      rw [hbet h2, List.append_assoc, Tame.beta_append, beta_between hn g hw hu h2]
      exact Tame.beta_next g f _
        (by rw [nextVertex_eq_nextEl hn (prevEl_mem hn hu)]; exact nextEl_prevEl hn hu)
  rw [key]
  exact beta_tail hn g hu hsplit

section
variable {L : List (List ℕ)} {N : List (List (ℕ × ℕ))} {r : List (ℕ × ℕ)} {x : ℕ × ℕ}

/-- `b_nfgtrans1`. -/
theorem bNfgtrans0_one {f : Tame.Face} (hn : f.vertices.Nodup) (g : Tame.Graph)
    (h : 0 < transformCount L N r x) (hy : (ytrans L N r x 0).1 ∈ f.vertices)
    (hsplit : ¬ (nextEl f.vertices (ytrans L N r x 0).1 = (ztrans L N r x 0).1 ∧
      (Tame.between (findFace L x) (ytrans L N r x 0) (ztrans L N r x 0)).length = 0)) :
    bNfgtrans0 f g L N r x 1 = ((some (ztrans L N r x 0).1, 0),
      (Tame.splitFace g (ytrans L N r x 0).1 (ztrans L N r x 0).1 f
        (Tame.upt g.countVertices (g.countVertices +
          (Tame.between (findFace L x) (ytrans L N r x 0) (ztrans L N r x 0)).length))).2) := by
  unfold bNfgtrans0 batch0
  rw [coreTriple_take_succ h, List.take_zero, List.nil_append, dt_single_nil]
  have key : ∀ uo : Option ℕ, (uo = none ∨ uo = some (prevEl f.vertices (ytrans L N r x 0).1)) →
      ∀ R : List (Option ℕ), Tame.subdivFace0Beta g f uo 0 ([some (ytrans L N r x 0).1] ++ R) =
        Tame.subdivFace0Beta g f (some (ytrans L N r x 0).1) 0 R := by
    rintro uo (rfl | rfl) R
    · simp only [List.cons_append, List.nil_append, Tame.subdivFace0Beta]
    · exact Tame.beta_next g f _
        (by rw [nextVertex_eq_nextEl hn (prevEl_mem hn hy)]; exact nextEl_prevEl hn hy)
  rw [key _ (by split <;> simp)]
  exact beta_tail hn g hy hsplit

/-- `b_nfgtrans_induction`. -/
theorem bNfgtrans0_succ {f f' : Tame.Face} {g g' : Tame.Graph} {i : ℕ} (hi : 0 < i)
    (hlt : i < transformCount L N r x) (hn' : f'.vertices.Nodup)
    (hsplit : ¬ (nextEl f'.vertices (ytrans L N r x i).1 = (ztrans L N r x i).1 ∧
      (Tame.between (findFace L x) (ytrans L N r x i) (ztrans L N r x i)).length = 0))
    (hbet : (ztrans L N r x (i - 1)).1 ≠ (ytrans L N r x i).1 →
      Tame.between f.vertices (ztrans L N r x (i - 1)).1 (ytrans L N r x i).1 =
        Tame.between f'.vertices (ztrans L N r x (i - 1)).1 (ytrans L N r x i).1)
    (hnext : nextEl f'.vertices (ztrans L N r x (i - 1)).1 = (ytrans L N r x i).1 ↔
      nextEl f.vertices (ztrans L N r x (i - 1)).1 = (ytrans L N r x i).1)
    (hz' : (ztrans L N r x (i - 1)).1 ∈ f'.vertices) (hy' : (ytrans L N r x i).1 ∈ f'.vertices)
    (hB : bNfgtrans0 f g L N r x i = ((some (ztrans L N r x (i - 1)).1, 0), f', g')) :
    bNfgtrans0 f g L N r x (i + 1) = ((some (ztrans L N r x i).1, 0),
      (Tame.splitFace g' (ytrans L N r x i).1 (ztrans L N r x i).1 f'
        (Tame.upt g'.countVertices (g'.countVertices +
          (Tame.between (findFace L x) (ytrans L N r x i) (ztrans L N r x i)).length))).2) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hbet hnext hz' hB
  have hlast := batch_last (L := L) (N := N) (r := r) (x := x) f.vertices
    (i := j) (by omega)
  unfold bNfgtrans0 at hB ⊢
  have e : batch0 f.vertices L N r x (j + 1 + 1) =
      destTriple0 f.vertices (batch0 f.vertices L N r x (j + 1))
        [((ytrans L N r x (j + 1)).1, (ztrans L N r x (j + 1)).1,
          (Tame.between (findFace L x) (ytrans L N r x (j + 1))
            (ztrans L N r x (j + 1))).length)] := by
    unfold batch0
    rw [coreTriple_take_succ hlt, dt_append]
  rw [e, dt_single f.vertices hlast, Tame.beta_append, hB]
  exact beta_seg f.vertices hn' g' hz' hy' hsplit hbet hnext

end

end Kepler.Sample
