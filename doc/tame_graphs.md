# The classification of tame graphs in Lean 4

Roger Schlafly

Draft of 12 December 2026

## Abstract

The proof of the Kepler conjecture by Hales rests on a classification: every tame plane graph is isomorphic to one of a finite list, the archive, which today has 19,715 graphs. In the formal proof (Flyspeck) this is the one part that was done in Isabelle/HOL, by Bauer and Nipkow, and it enters the HOL Light proof as an assumption, `import_tame_classification`. We ported the definitions to Lean 4 and proved the classification there. The proof has two parts. A computation enumerates 2,122,001,239 graphs, finds 361,969 final ones, and checks that each is isomorphic to a graph of the archive; it runs as compiled code, in about five hours for the longest of four runs, or in 65 pieces side by side. A proof of 2,200 lines shows that the enumeration, which prunes heavily, loses no tame graph. For this second part the Isabelle development has about 11,000 lines; ours is shorter because it uses a much weaker invariant, which does not mention planarity. The Lean theorem depends on the three standard axioms and on four uses of `native_decide`, and on no `sorry`. The definitions were translated by hand, and their agreement with the Isabelle and HOL Light definitions is not checked by a machine. We state exactly what is checked and what is trusted.

## 1. Background

Flyspeck [1] is the formal verification of Hales's proof of the Kepler conjecture [2]. Its final theorem, proved in HOL Light, is

    |- the_nonlinear_inequalities /\ import_tame_classification ==> the_kepler_conjecture

The first hypothesis is a list of nonlinear inequalities, proved in separate HOL Light sessions. The second is the classification of tame graphs. Companion manuscripts treat the nonlinear inequalities and the linear programs. This one treats the classification.

A counterexample to the Kepler conjecture would give rise to a plane graph with certain properties; a graph with these properties is called tame. The classification says that every tame plane graph is isomorphic to a graph of an explicit list, the archive. Each graph of the archive is then eliminated by linear programming.

The classification was first done by a Java program of Hales. Nipkow, Bauer and Schultz [3] formalized it in Isabelle/HOL: they defined an enumeration of plane graphs in the logic, proved that a pruned version of it generates every tame graph, ran it, and compared the result with the archive. When the definition of tameness changed with the revised proof of Hales, the number of graphs grew a hundredfold, and Nipkow [4] reorganized the computation. He reports 1,870,507,512 graphs generated, 348,231 final graphs, 18,762 of them distinct up to isomorphism, and a running time of 11 hours. The development is in the Archive of Formal Proofs [5]. The archive of the present Flyspeck has 19,715 graphs.

HOL Light cannot run the Isabelle computation, so Flyspeck states the classification in HOL Light as a definition,

    |- import_tame_classification <=>
         (!g. g IN PlaneGraphs /\ tame g ==> fgraph g IN_simeq archive)

and uses it as a hypothesis. The definitions on the right were translated from Isabelle to HOL Light by hand [1, section 8].

Our aim is a proof of the Kepler conjecture in one system, Lean 4. This manuscript reports the first part that is complete in the sense of Flyspeck: the classification is a Lean theorem, with no hypothesis left open.

## 2. Definitions

The definitions are those of the Isabelle theories, ported function by function. They use lists and natural numbers only.

### 2.1 Plane graphs

A face is a list of vertices with a flag that says whether it is final. A graph is a list of faces, the number of its vertices, for each vertex the list of the faces at it, and for each vertex a number called its height.

    structure Face where
      vertices : List Nat
      final : Bool

    structure Graph where
      faces : List Face
      countVertices : Nat
      faceListAt : List (List Face)
      heights : List Nat

The seed `Seed p` is a polygon with `p + 3` vertices: one final face and one nonfinal face, the outside. A step of the enumeration, `nextPlane p g`, takes a nonfinal face `f` of `g` with the fewest vertices and a vertex `v` of `f` of least height. It returns all graphs obtained by placing a new final face with 3 to `p + 3` vertices inside `f` along the edge at `v`. The new face may use vertices of `f` and new vertices; `f` is cut into the new face and some nonfinal faces. A graph is final when all its faces are. The plane graphs are the final graphs that can be reached:

    def PlaneGraphsP (p : Nat) (g : Graph) : Prop :=
      RTranCl (nextPlane p) (Seed p) g ∧ g.final = true

    def PlaneGraphs (g : Graph) : Prop := ∃ p, PlaneGraphsP p g

`RTranCl f a b` says that `b` is reached from `a` by repeatedly choosing an element of the list `f` of successors. There is no topology in this definition. A plane graph is, by definition, what the enumeration generates. That every graph of a counterexample is of this form is a part of the Flyspeck proof that we have not ported.

### 2.2 Tame graphs

Tameness is a list of six conditions. Faces have 3 to 6 vertices. There are 13 to 15 vertices. A vertex has degree at least 3, and at most 7, or at most 6 if a face with five or more vertices meets it; in that case, if the degree is 6, the other five faces are triangles. The last condition concerns weights. An assignment `w` of natural numbers to faces is admissible if

- `w f ≥ d |f|` for each face, with `d 3 = 0`, `d 4 = 2058`, `d 5 = 4819`, `d 6 = 7120`;
- at a vertex with `t` triangles, `q` quadrilaterals and no other face, the weights of the faces sum to at least `b t q`, a table of 15 values;
- at a vertex with five triangles and one face with five or more vertices, the weights of the triangles sum to at least 6295.

A graph is tame if in addition some admissible assignment has total weight less than 15410. All numbers are natural numbers, as in the Isabelle theory.

### 2.3 Isomorphism and the archive

`fgraph g` is the list of the vertex lists of the faces of `g`. Two such lists are isomorphic if a map of vertices, injective on the vertices of the first, takes the faces of the first to the faces of the second up to rotation, each face of the second being obtained, or does so after all faces of the second are reversed. For a given map this is decidable (`IsIso φ Fs₁ Fs₂`), and `Iso Fs₁ Fs₂` says that some map exists.

The archive is read from four text files, written by a script from Flyspeck's files `Tri.ML`, `Quad.ML`, `Pent.ML` and `Hex.ML`. They hold 9, 1,253, 16,080 and 2,373 graphs: those whose largest face has 3, 4, 5 and 6 vertices.

### 2.4 The theorem

    def TameClassification : Prop :=
      ∀ g : Graph, PlaneGraphs g → tame g → ∃ a ∈ Archive, Iso (fgraph g) a

    theorem tame_classification : Tame.TameClassification

## 3. The structure of the proof

The pruned enumeration `nextTame p` is `nextPlane p` with three changes. A face size `n` is not tried if a lower bound for the weight of the present graph, plus `d n`, reaches the target 15410. A successor is dropped if it has more than 15 vertices or a vertex of too high a degree. A final successor is dropped if it fails a test `is_tame` that follows from tameness.

The classification follows from three statements (`tameClassification_of`).

1. `TameMaxGon`. A tame plane graph comes from a seed with `p ≤ 3`. The final face of the seed is never changed, so it is a face of every generated graph, and a tame graph has no face with more than 6 vertices. The proof has 110 lines.
2. `TameEnumComplete`. A final tame graph reached by `nextPlane p` from `Seed p` is reached by `nextTame p`. This is the Isabelle lemma `TameEnum_comp` and the main work of the proof (section 5).
3. `TameEnumArchive`. For `p ≤ 3`, every final graph reached by `nextTame p` from `Seed p` is isomorphic to a graph of the archive. This is the computation (section 4).

## 4. The computation

### 4.1 The check

The function `checkFrom p ix fuel ws` is a depth-first traversal. It takes the first graph of the work list `ws`. If the graph is final, it is tested against the archive; otherwise it is replaced in the list by its successors under `nextTame p`. The answer is `true` if the list becomes empty and every test succeeded. The parameter `fuel` bounds the number of steps and makes the function total; it is set to 10¹¹, and running out of it gives `false`.

The test against the archive has an untrusted and a trusted part. The untrusted part looks up the graph in a hash table of the archive, by the number of vertices, the number of faces and the sorted list of vertex degrees, and searches for an isomorphism to each candidate by matching faces, as the Isabelle test does. It returns a position in the archive and a vertex map. The trusted part evaluates the decidable definition `IsIso` on that map and that archive graph. The soundness theorem

    theorem checkFrom_sound (p : Nat) (ix : ArchIndex) :
        ∀ (fuel : Nat) (ws : List Graph), checkFrom p ix fuel ws = true →
          ∀ g ∈ ws, ∀ h, RTranCl (nextTame p) g h → h.final = true →
            ∃ a ∈ ix.arr.toList, Iso (fgraph h) a

is proved by induction on the fuel in 30 lines and does not mention the search.

The four runs can be stated as four theorems, each in its own module:

    theorem check_tri : checkFrom 0 ixTri fuel [Seed 0] = true := by native_decide

and likewise for the other seeds. `native_decide` compiles `checkFrom` and everything it calls to C, runs it, and accepts the answer. The times of section 4.3 are those of these four runs.

*In pieces (added 21 December 2026).* One run on one core sets the time of the whole proof, so the project now runs the enumeration in pieces. `frontier p k` is the list of graphs after `k` rounds from the seed, a round replacing every graph that is not final by its successors. `slice n i 0 ws` takes every `n`-th graph of the list `ws`, starting with the `i`-th. Each slice is a theorem in a module of its own:

    theorem check_pent_7 : checkFrom 2 ixPent fuel (slice 41 7 0 (frontier 2 5)) = true := by native_decide

Every final graph of the enumeration is reached from a graph of the frontier, and every graph of the frontier is in one of the `n` slices; so the `n` theorems give the same conclusion as the single run (`checkSlices_sound`, proved from `checkFrom_sound` in 60 lines). There are 41 slices of the 214,190 graphs after five rounds for the pentagon seed, 16 slices of 151,616 graphs for the hexagon seed, 7 slices of 54,998 graphs after six rounds for the quadrilateral seed, and the triangle run in one piece: 65 modules. The numbers only divide the work. They were chosen from a count of the graphs generated from each graph of the frontier. The work is far from even: one graph of the pentagon frontier carries 5.4 % of that run, and the largest slice has 7.0 %. In a build with 20 processes at once the 65 modules took 12.4 CPU-hours, and the slowest 66 minutes.

### 4.2 Difference from the Isabelle computation

The Isabelle computation collects the final graphs in a set modulo isomorphism, implemented by tries, and compares that set with the archive in both directions [4]. We need one direction only, that each final graph is in the archive, and test each final graph as it appears. Nothing is stored but the work list of the depth-first search, which stays short. The verified data structures of [4] (sets over a quasi-order, tries, a worklist combinator for partial functions) have no counterpart here; the fuel replaces the treatment of termination.

The other direction, that every archive graph is generated, is not needed for the classification. We checked it outside the proof (section 4.3).

### 4.3 Results

The machine is a workstation with a 20-core Arm CPU (Cortex-X925 and Cortex-A725 cores), running Ubuntu 26.04 under WSL 2. Software: Lean 4.36.0; Mathlib v4.36.0 is used for the statement of the Kepler conjecture only, and the classification needs the Lean core and standard library.

| Seed | Graphs generated | Final graphs | Not in archive | Archive graphs | Archive graphs met | Time of the check |
|---|---|---|---|---|---|---|
| triangle (`p = 0`) | 312,763 | 501 | 0 | 9 | 9 | 7 s |
| quadrilateral (`p = 1`) | 134,699,467 | 29,318 | 0 | 1,253 | 1,253 | 34 min |
| pentagon (`p = 2`) | 1,401,467,106 | 302,410 | 0 | 16,080 | 16,080 | 4 h 58 min |
| hexagon (`p = 3`) | 585,521,903 | 29,740 | 0 | 2,373 | 2,373 | 1 h 56 min |
| total | 2,122,001,239 | 361,969 | 0 | 19,715 | 19,715 | |

The counts are from a program `tame_stats`, which runs the same enumeration outside the proof and also records which archive graphs are met. The times are those of the four `native_decide` theorems, each on one core, run at the same time as each other and as `tame_stats`. The whole build took 4 h 58 min elapsed and 7 h 27 min of CPU time, with a peak of 7 GB of memory. The pentagon run does about 78,000 graphs per second.

Every archive graph is met, so the archive has no superfluous graph for these definitions, and the pruned enumeration of the port reproduces the archive exactly.

The counts are larger than those of [4] (1.87 × 10⁹ graphs, 348,231 final, 18,762 distinct). The archive and the definition of tameness have changed since then, so the numbers are not comparable in detail. Flyspeck [1] says that the Isabelle enumeration "runs in a few hours".

## 5. The pruning is complete

### 5.1 Outline

The statement is

    def TameEnumComplete : Prop :=
      ∀ (p : Nat) (g : Graph), RTranCl (nextPlane p) (Seed p) g → g.final = true → tame g →
        RTranCl (nextTame p) (Seed p) g

The top of the proof follows Isabelle. Let `notame7 g` say that `g` has more than 15 vertices, or a vertex of too high a degree, or a lower bound `squanderLowerBound g` that reaches the target. Four facts are needed, for an invariant `Inv` of the enumeration.

- (A) `Inv` holds for the seed and is preserved by `nextPlane`.
- (B) If `notame7 g`, then `notame7 g'` for every successor `g'` of `g`.
- (C) A successor under `nextPlane` that `nextTame` omits satisfies `notame7`, or is final and not tame.
- (D) A final graph with `Inv` and `notame7` is not tame.

Given these, take a path of `nextPlane` from the seed to a final tame graph. If some step were omitted by the pruning, the graph after it would satisfy `notame7`, by (B) so would the end of the path, and by (D) the end would not be tame. So no step is omitted.

(D) is where the weights enter: for a final tame graph with `Inv` and an admissible `w` of total weight below the target,

    squanderLowerBound g ≤ Σ over the faces f of w f.

This is `total_weight_lowerbound`.

### 5.2 The invariant

The Isabelle invariant `inv` has eleven parts. Five correspond to those below. The others say that the faces are distinct up to rotation, in the graph and at each vertex; that distinct faces have no edge in common; that no face is the reverse of another; that each edge of a nonfinal face has its opposite in a final face; and that there are at least two faces. The proofs that splitting a face preserves all of this take most of the 11,000 lines.

We asked what the lower bound needs, and found that five properties are enough.

    structure Inv (g : Graph) : Prop where
      faces_ok : ∀ f ∈ g.faces, 3 ≤ f.vertices.length ∧ f.vertices.Nodup
      len : g.faceListAt.length = g.countVertices
      facesAt : ∀ v, v < g.countVertices →
        (g.facesAt v).Perm (g.faces.filter (fun f => decide (v ∈ f.vertices)))
      subset : ∀ f ∈ g.faces, ∀ v ∈ f.vertices, v < g.countVertices
      sym : ∀ a b, g.Edge a b → g.Edge b a

In words: a face has at least three vertices, all distinct; there is a face list for each vertex; the faces at a vertex are the faces that contain it, as a multiset; the vertices of faces are vertices of the graph; and if `b` follows `a` in some face, then `a` follows `b` in some face. Nothing says that the faces are distinct, that an edge lies in one face only, or that the graph is planar. A multiset is used because we do not prove that the faces are distinct.

`Inv` is internal to the proof. It does not occur in the statement of the classification, so a weak invariant costs nothing in what is proved.

### 5.3 The lower bound

`squanderLowerBound g` is the sum of `d |f|` over the final faces, plus `ExcessNotAt g`. For a vertex `v` all of whose faces are final, `ExcessAt g v` is the amount by which the vertex condition exceeds the face conditions: `b t q − t·d 3 − q·d 4` at a vertex with triangles and quadrilaterals only, and 6295 at a vertex of type (5, 0, 1). `ExcessNotAt g` is the maximum, found by a recursive search, of the sum of `ExcessAt g v` over a set of vertices no two of which are close. A vertex is close to `v` if it follows `v` in a face at `v`, or is opposite to `v` in a quadrilateral at `v`.

The Isabelle proof partitions the vertices and faces of the graph and sums over the parts. Ours has four steps.

1. *A witness.* The search returns its maximum on some list `V` of vertices, a sublist of the list of all vertices, such that for `u` before `v` in `V`, `v` is not close to `u` (`ExcessNotAt_witness`).
2. *Separation.* A triangle or quadrilateral contains at most one vertex of `V` (`separated_small`). If it contained `u` and `v`, one of them would follow the other in the face, or they would be opposite in a quadrilateral. If `v` follows `u`, or they are opposite, `v` is close to `u`. If `u` follows `v`, then by the symmetry of edges `v` follows `u` in another face at `u`, and again `v` is close to `u`. This is the only use of `sym`.
3. *One vertex.* For a vertex `v` of a final tame graph, `ExcessAt g v` is at most the sum of `w f − d |f|` over the triangles and quadrilaterals `f` at `v` (`excessAt_le`). This is the second or third condition of admissibility, rearranged; the condition on vertices of degree 6 gives the type (5, 0, 1).
4. *Counting.* Sum step 3 over `V`. By step 2 each triangle or quadrilateral occurs at most once, and `w f − d |f| ≥ 0` for every face by the first condition of admissibility. So the sum is at most the sum of `w f − d |f|` over all faces (`double_count`).

Together: the sum of `d |f|` plus `ExcessNotAt g` is at most the sum of `w f`.

### 5.4 Monotonicity

For (B), say that `g'` extends `g` if it has at least as many vertices, the final faces of `g` are final faces of `g'` (as a sublist), and at each vertex the face list of `g'` is that of `g` with nonfinal faces replaced by one or more faces. Making a face final and splitting a face both give extensions, hence so does a step of `nextPlane`. This needs only the definitions, and from `Inv` only that there is a face list for each vertex.

In an extension the number of vertices does not decrease, and the degree of a vertex and its number of faces with five or more vertices do not decrease. At a vertex all of whose faces are final, nothing changes, so the table of positive excesses of `g` is a sublist of that of `g'`, with the same close vertices. The recursive search is monotone under this (`ExcessNotAtRec_mono`). Hence `squanderLowerBound g ≤ squanderLowerBound g'`.

(C) follows from the definitions, with one more fact about a step: it adds exactly one final face, with `n` vertices, so that the sum of `d |f|` over final faces grows by `d n`.

### 5.5 A step preserves the invariant

This is the longest part (about 1,300 lines). It has to follow the functions that the Isabelle authors wrote for execution: `between`, `splitFace`, `subdivFace'`, the enumerator of index lists, and `indexToVertexList`.

*Cyclic lists.* We write `Rot xs ys` if `xs = p ++ q` and `ys = q ++ p` for some `p`, `q`. All facts about faces are stated for a rotation of the vertex list that starts where it is convenient. In a list without repetition that is a rotation of `a :: b :: t`, the successor of `a` is `b`; in a rotation of `a :: l ++ b :: m`, the vertices between `a` and `b` are `l`. The edges of a face that is a rotation of `x :: K` are the consecutive pairs of `x :: K ++ [x]` (`face_edge_iff`).

*Splitting.* `splitFace g u w f ws` cuts the face `f` from `u` to `w` through new vertices `ws`. If `f` is a rotation of `u :: l ++ w :: m`, the new faces are `ws.reverse ++ u :: l ++ [w]` and `w :: m ++ u :: ws`. With the previous lemma the edges of `f` and of the two new faces can be compared: the new faces have the edges of `f`, and a path from `u` to `w` through `ws` in both directions. So symmetry is preserved. The face lists at the vertices are updated by four replacements, and the multiset condition is checked for vertices in `l`, in `m`, for `u`, `w` and the new vertices (`splitFace_spec`).

*Subdividing.* `subdivFace' g f u n vos` walks along a list `vos` of optional vertices and splits whenever the next vertex is not the successor of the present one, or new vertices are pending. We describe the list by a predicate `Targets R vos`: the targets are vertices of `R`, in the order of `R`, and the last target is the last element of `R`. The invariant of the walk is that `f` is a rotation of `u :: R ++ C`, where `R` is the part still ahead and `C` the part of the new face already built (`subdivFace'_spec`). The proof is by induction on `vos` and gives, with `Inv`, the size of the face that becomes final.

*The enumerator.* An index list of the enumerator is `0 :: mid ++ [|f| − 1]` with `mid` weakly increasing (`enumerator_spec`). Its image under `indexToVertexList` satisfies `Targets` (`targets_hideDups`).

The test `containsDuplicateEdge`, which removes some index lists, plays no part in this proof: the invariant holds for the graphs it would remove as well. In Isabelle it is needed to keep the faces distinct.

### 5.6 Size

| Part | Lean | Isabelle theories |
|---|---|---|
| Definitions, isomorphism, check, archive, reduction | 900 lines | `Graph`, `Plane`, `Tame`, `Generator`, `PlaneGraphIso`, `Worklist`, `ArchCompAux` and others |
| `TameMaxGon` | 110 lines | in `Completeness` |
| `TameEnumComplete` | 2,200 lines | about 11,000 lines: `FaceDivisionProps` (4,958), `Invariants` (2,827), `ScoreProps`, `PlaneProps`, `GeneratorProps`, `GraphProps`, `EnumeratorProps`, `LowerBound`, `TameProps`, `TameEnumProps` |

The Lean proofs use no library beyond the Lean core. Most list reasoning is done by `simp`, `omega` and `grind`.

## 6. What is trusted

### 6.1 Checked by Lean

Lean reports

    'Tame.tameEnumComplete' depends on axioms: [propext, Classical.choice, Quot.sound]
    'Tame.tameMaxGon' depends on axioms: [propext, Classical.choice, Quot.sound]
    'Kepler.tame_classification' depends on axioms: [propext, Classical.choice, Quot.sound,
      Tame.check_tri_0._native.native_decide.ax_1_1, Tame.check_quad_0._native.native_decide.ax_1_1,
      ... (65 in all: one for each slice of the enumeration)]

The completeness of the pruning and the reduction are checked by the Lean kernel. The four enumerations are run as compiled code, and Lean accepts their answers; this trusts the Lean compiler and the C compiler. It is the same kind of trust as in the Isabelle proof, which evaluates generated ML code, and as in our proofs of the nonlinear inequalities and the linear programs.

The search for isomorphisms and the hash table need no trust. A wrong candidate is rejected by `IsIso`, and a missing one makes the check fail.

### 6.2 Not checked

**The translation.** The definitions were ported by hand from the Isabelle theories. The theorem is about the Lean definitions. That `PlaneGraphs`, `tame`, `Iso` and the archive agree with those of Isabelle, and with those of HOL Light behind `import_tame_classification`, is not checked by a machine. Flyspeck has the same gap between Isabelle and HOL Light, and for the same reason: the translation was done by hand.

The exact reproduction of the archive is evidence for the port of the enumeration and of isomorphism: an error in `nextPlane`, in the pruning or in `IsIso` would very probably change the set of final graphs. It is weaker evidence for `tame`, which is not executed. The computation runs only the pruning tests, and `tame` enters through the proofs of section 5. An error that made the Lean `tame` stronger than Flyspeck's would leave our theorem true and make it too weak to use.

We compared `tame` by hand with both sources: `Tame.thy` of Isabelle, and `import_tame_classification.hl` of Flyspeck, which holds the HOL Light definition used in the final theorem (with supporting definitions in `tame_defs.hl`). The constants, the three admissibility conditions and the six tameness conditions agree term by term. One difference is immaterial. The faces at a vertex `v` are the entry `v` of the face lists, which Isabelle and HOL Light leave unspecified when `v` is out of range, and which is the empty list in Lean. Tameness refers to vertices below the number of vertices only, and for a graph of the enumeration the face lists have that length (the part `len` of `Inv`).

We compared `PlaneGraphs` and `Iso` in the same way with the HOL Light definitions (`tame_defs.hl`, `tame_defs2.hl` and `import_tame_classification.hl`), following every definition they depend on, about 45 in all. The enumeration agrees definition by definition. The differences are of one kind: where HOL Light applies a partial function outside its domain (`HD`, `LAST`, `EL`, `the`, the minimum of an empty list), its value is unspecified, and Lean returns a default. No such application occurs on a graph of the enumeration. For most of them this is immediate or follows from `Inv`: a face has at least three vertices, and there is a face list for each vertex. For the list of heights it needs that there is a height for each vertex. That is proved in Lean as well (`heights_length`, in `TameProofs/Heights.lean`); it is not used in the classification. Isomorphism is stated differently: HOL Light uses sets of faces and their quotient by rotation, where Lean uses lists and bounded quantifiers. The two say the same, because rotation is an equivalence relation and a rotation by `n` is a rotation by `n` modulo the length. This is proved in Lean: `TameProofs/IsoEquiv.lean` restates the HOL Light definitions, with a set as a predicate, and proves that `iso_fgraph` holds exactly when `Iso` does (`isoFgraph_iff`). The theorem `tame_classification_hol` states the classification with that form of isomorphism. What remains by hand is that the restated definitions are those of HOL Light, eleven short lines. The HOL Light archive is the list of the graphs of `archive_all.ml` in their order.

These reviews are not machine checks.

**The archive.** The archive files were converted by a script from Flyspeck's `formal_graph/archive/*.ML`. Flyspeck's HOL Light proof uses its own copy, `archive_all.ml`. A script (`scripts/cmp_archive.py`) compares the two: they hold the same 19,715 graphs, with the same faces and vertices in the same order. The comparison is done outside Lean, and it does not cover the HOL Light term that Flyspeck builds from `archive_all.ml`.

**The geometry.** That a counterexample to the Kepler conjecture yields a tame plane graph in the sense of these definitions is the body of the Flyspeck proof. It was not in Lean when this was written; it is now (section 7).

## 7. Where this stands in the whole proof

The repository has a Lean skeleton with the shape of Flyspeck's final theorem:

    theorem kepler_conjecture : KeplerConjecture :=
      kepler_of_tame_and_nonlinear tame_classification nonlinear_inequalities

`KeplerConjecture` is stated with Mathlib, as Flyspeck states it: for every packing `V` there is a constant `c` such that the number of points of `V` in the ball of radius `r` is at most `π r³/√18 + c r²` for all `r ≥ 1`. `tame_classification` is the theorem of this manuscript. The other two items are marked `sorry`: the proof of the nonlinear inequalities as one Lean proposition (the proposition itself is stated, by a translation of the HOL Light sources), and the reduction, which is the text part of Flyspeck and its use of the linear programs. The inequalities themselves and the linear programs are proved in Lean in the form described in the companion manuscripts, and are not yet connected to the skeleton.

So one of the two hypotheses of Flyspeck's final theorem is now a Lean theorem, subject to the translation of section 6.2.

*Added 21 December 2026.* The other two items are now proved as well: `nonlinear_inequalities` from 813 statements checked with certificates, and `kepler_of_tame_and_nonlinear` by a port of the text part of Flyspeck with its linear programs. `Kepler.kepler_conjecture` has no hypothesis and no `sorry`. The manuscript `summary` describes the whole proof.

## 8. Further work

The translation can be tested further. The Isabelle theories can export code, and the Lean and Isabelle versions of `nextPlane` could be compared on many graphs.

The `native_decide` runs could be replaced by kernel computation only at great cost: 2 × 10⁹ graphs are far beyond what the kernel evaluates in reasonable time.

The larger task is the reduction: Flyspeck's theory of hypermaps and its proof that a counterexample gives a tame plane graph whose linear program is feasible.

## 9. Reproduction

The repository https://github.com/schlafly1/kepler contains the Lean project in the folder `formal`:

    cd formal
    lake exe cache get
    lake build KeplerTame TameProofs Kepler
    lake build tame_stats
    .lake/build/bin/tame_stats 0

The enumeration is 65 modules, which Lean builds side by side; `formal/VERIFY.md` has the times. `formal/README.md` lists the files and their Isabelle counterparts.

## References

[1] T. Hales, M. Adams, G. Bauer, T. D. Dang, J. Harrison, L. T. Hoang, C. Kaliszyk, V. Magron, S. McLaughlin, T. T. Nguyen, Q. T. Nguyen, T. Nipkow, S. Obua, J. Pleso, J. Rute, A. Solovyev, T. H. A. Ta, N. T. Tran, T. D. Trieu, J. Urban, K. Vu, R. Zumkeller, *A formal proof of the Kepler conjecture*, Forum of Mathematics, Pi 5 (2017), e2.

[2] T. C. Hales, *A proof of the Kepler conjecture*, Annals of Mathematics 162 (2005), 1065–1185.

[3] T. Nipkow, G. Bauer and P. Schultz, *Flyspeck I: Tame graphs*, in: Automated Reasoning (IJCAR 2006), Lecture Notes in Computer Science 4130, Springer, 2006, 21–35.

[4] T. Nipkow, *Verified efficient enumeration of plane graphs modulo isomorphism*, in: Interactive Theorem Proving (ITP 2011), Lecture Notes in Computer Science 6898, Springer, 2011, 281–296.

[5] G. Bauer and T. Nipkow, *Flyspeck I: Tame graphs*, Archive of Formal Proofs, 2006. https://isa-afp.org/entries/Flyspeck-Tame.html
