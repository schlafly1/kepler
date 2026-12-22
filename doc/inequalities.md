# The Flyspeck nonlinear inequalities in Lean 4 with realfp: a 13-hour verification on one workstation

Roger Schlafly

Draft of 11 December 2026.

## Abstract

The formal proof of the Kepler conjecture (Flyspeck) rests on a list of nonlinear real inequalities in at most six variables. Their verification in HOL Light took about 5,000 processor-hours. We re-verified the complete list, the 812 records of `nonlinear/prep.hl`, in Lean 4 with the `realfp` library, on a single 20-core ARM workstation with one GPU. All 812 records are proved, with no `sorry`. The run took 133 CPU-hours and 13.1 hours of elapsed time, with a peak of 22.3 GB of memory for the largest record. That is about 38 times less processor time and about 12 times less elapsed time than the original.

A second pass re-checked every certificate on the CPU alone in 76 CPU-hours (4.5 hours elapsed), so the result does not depend on the GPU.

The comparison is not like for like. The original proofs are checked by the HOL Light kernel. Ours rely on compiled code (`native_decide`), and the statements are a mechanical translation that has not been proved equivalent to the HOL Light originals. Section 8 states exactly what is trusted.

## 1. Background

Flyspeck reduces the Kepler conjecture to three computations: the classification of tame planar graphs, about 43,000 linear programs, and a list of nonlinear inequalities. The inequalities bound functions built from square roots, arctangents and rational functions of the squared edge lengths x1…x6 of a simplex. A typical one says that on a box, at least one of several expressions is negative.

In HOL Light the inequalities were proved by Solovyev's formal interval arithmetic with Taylor bounds. The file `nonlinear/prep.hl` holds the 812 preprocessed records that suffice for the theorem `the_nonlinear_inequalities`. During verification they are partitioned further into more than 23,000 cases. The published cost is about 5,000 processor-hours, run on 32 cores in about 156 hours (Hales et al., arXiv 1501.02155).

`realfp` is a Lean 4 library for real-number inequalities. Its tactic `interval_grid` searches for a subdivision of the box on which interval arithmetic proves the goal, writes that subdivision to a certificate, and then checks the certificate. The search runs outside Lean in a C program (`realfp-grid`), on the CPU or on a GPU, in 64-bit floating point with directed rounding. Only the check is part of the proof.

## 2. Result

| | Records | Summed wall time | CPU time | Peak memory |
|---|---|---|---|---|
| Pass A (4 at a time, 600 s limit) | 753 | 17.17 h | 75.64 h | 5.2 GB |
| Pass B (1 at a time, 3600 s limit) | 53 | 6.51 h | 56.76 h | 22.3 GB |
| Zero-term fix (section 6.6) | 1 | 9 s | — | — |
| Sharp records (section 7) | 5 | 0.88 h | 0.87 h | 18.1 GB |
| **Total** | **812** | **24.55 h** | **133.3 h** | **22.3 GB** |

Elapsed time was 6.58 h for pass A (12:38 to 19:13 on 10 December) and 6.51 h for pass B (19:14 to 01:45), 13.1 h in all. The sharp records ran alongside pass B.

Of the 812 records, 771 are distinct statements. The other 41 are exact copies (35 groups, mostly in the OXLZLEZ 6346351218 family). Copies were run like any other record, and 36 of them found their certificate in the cache and only re-checked it.

Per-record wall time: median 29 s, 90th percentile 327 s, 99th percentile 886 s, maximum 1,975 s. 515 records finished in under a minute. Per-record peak memory: median 3.8 GB (mostly Mathlib and the Lean process itself), 90th percentile 4.9 GB, 13 records above 8 GB.

The search evaluated 9.2 × 10⁹ boxes and kept 2.56 × 10⁹ leaves. The certificates total 1.84 GB. Search took 18.2 h of the summed wall time, certificate checking 3.4 h, and the rest is Lean start-up, import of Mathlib and elaboration.

### Where the time went

| Family | Records | Wall | CPU | Boxes | Peak memory |
|---|---|---|---|---|---|
| OXLZLEZ | 230 | 10.32 h | 67.49 h | 1.23 × 10⁹ | 5.2 GB |
| numeric identifiers | 230 | 3.48 h | 19.66 h | 3.97 × 10⁹ | 5.4 GB |
| QITNPEA | 26 | 3.19 h | 17.19 h | 1.45 × 10⁹ | 11.0 GB |
| GLFVCVK4 | 82 | 1.85 h | 10.66 h | 2.51 × 10⁸ | 5.5 GB |
| ZTGIJCF4 | 162 | 1.24 h | 4.65 h | 7.65 × 10⁷ | 5.1 GB |
| TEWNSCJ | 2 | 0.62 h | 3.83 h | 3.39 × 10⁸ | 11.3 GB |
| FHBVYXZ | 6 | 0.76 h | 2.48 h | 5.87 × 10⁸ | 12.6 GB |
| IXPOTPA | 2 | 0.72 h | 1.18 h | 6.35 × 10⁸ | 22.3 GB |

OXLZLEZ takes half of all processor time. Its expressions are long, so each box is expensive, although the box count is modest.

### The slowest records

| Record | Wall | Peak memory | Boxes | Certificate | Check |
|---|---|---|---|---|---|
| QZECFIC wt0 corner (sharp) | 1,975 s | 18.1 GB | 28 | — | — |
| IXPOTPA split 0/2 | 1,617 s | 22.3 GB | 3.55 × 10⁸ | 133 MB | 201 s (GPU) |
| TEWNSCJ split 0/2 | 1,339 s | 11.3 GB | 1.92 × 10⁸ | 53 MB | 80 s (GPU) |
| QITNPEA 5400790175 b split 3/4 | 1,140 s | 10.7 GB | 2.84 × 10⁸ | 88 MB | 114 s (GPU) |
| IXPOTPA split 1/2 | 978 s | 13.6 GB | 2.80 × 10⁸ | 101 MB | 144 s (GPU) |
| FHBVYXZ b split 1/2 | 964 s | 12.6 GB | 2.45 × 10⁸ | 73 MB | 96 s (GPU) |

The slowest record of all needs almost no search. Its time is Lean elaboration of a symbolic derivative (section 7).

### Engines

| Search engine | Records | Wall | CPU | Boxes |
|---|---|---|---|---|
| CPU, fp64 (includes the sharp records) | 706 | 17.73 h | 104.51 h | 2.68 × 10⁹ |
| GPU, fp64 | 68 | 6.49 h | 28.26 h | 6.52 × 10⁹ |
| certificate cache (duplicates) | 36 | 0.33 h | 0.48 h | — |
| none (closed statements) | 2 | — | — | — |

The GPU handled 9% of the records and 71% of the boxes. The certificate check ran on the CPU for 591 records and on the GPU for 219.

## 3. Comparison with the original

| | Flyspeck (HOL Light, 2014) | This work |
|---|---|---|
| Processor time | about 5,000 h | 133 h |
| Elapsed time | about 156 h on 32 cores | 13.1 h on 20 cores and one GPU |
| Proof checker | HOL Light kernel | Lean kernel plus compiled checker |

The ratio is 38 in processor time and 12 in elapsed time. An earlier estimate of 100 was too high.

Three things qualify the ratio. The hardware is twelve years newer. The trust base is weaker (section 8). The elapsed time could be lower, because pass B ran one record at a time although most of its records need under 12 GB.

The gain in method comes from three sources. The search is untrusted and runs in native floating point, so only the final subdivision is checked. The check itself is compiled code, not kernel inference. The certificate format prunes with centred forms and monotonicity, so fewer boxes are needed than a plain bisection would use.

## 4. Setup

**Hardware.** One workstation: NVIDIA RTX Spark N1X, a 20-core Arm CPU (Cortex-X925 and Cortex-A725 cores) with a 24 GB GPU, and 102 GB RAM, under Windows 11. All computation ran in WSL 2 (Ubuntu 26.04, kernel 6.18.58.1), which was given 80 GB RAM and 16 GB swap.

**Software.** Lean 4.36.0; Mathlib at fc4f59e (v4.36.0); realfp at 95ae5a2 (10 December 2026); Flyspeck at 3294871; CUDA driver 621.47. Building realfp's Mathlib layer takes 79 s and 4.8 GB once Mathlib itself is built.

**Layout.** Everything is in the `inequalities` folder of the repository https://github.com/schlafly1/kepler: `translator/` (the translator and the preamble), `sharp/` (the generator and hand proofs of section 7), `scripts/` (the passes), `lean/` (the 812 final Lean files) and `results/` (the pass logs and `results.csv`, one row per record). The certificates (1.84 GB) are not in the repository; the search regenerates them.

## 5. Translation

Each record becomes one Lean file holding one theorem. A Python translator (`translate.py`, `prep_translate.py`, about 300 lines) parses the HOL Light term and emits the Lean statement. A preamble (`PrepPreamble.lean`, 239 lines) defines the Flyspeck functions in Lean.

A record looks like this, abridged:

```lean
theorem p_7550003505_0_1_1 : ∀ x1 ∈ Set.Icc (4:ℝ) (3969/625), … ,
    (… + flat_term2_234_x 0 4 4 x1 x2 x3 x4 x5 x6 * (-1)) < 0 ∨
    eulerA_x x1 x2 x3 x4 x5 x6 < 0 ∨
    delta_234_x 4 4 4 x1 x2 x3 x4 x5 x6 < 0 ∨ … := by
  intro x1 hx1 x2 hx2 x3 hx3 x4 hx4 x5 hx5 x6 hx6
  simp only [unit6, proj_x1, …, edge2_flatD_x1_eq]
  interval_grid (split := widest)
```

Details of the translation that matter:

- **Fixed variables.** A variable whose lower and upper bounds coincide is substituted by its value. Two records fix all six variables. They become closed statements and are proved by the `realfp` tactic.
- **Irrational bounds.** Bounds such as `sqrt8`, `2*hminus` or `const1` are rounded outward to 10⁻⁹, so the Lean box contains the Flyspeck box. The Lean statement is then slightly stronger.
- **hminus.** The constant `hminus` is defined in Flyspeck as a root of an equation. It is translated to an extra variable `hm` ranging over [1.2317544220903, 1.2317544220904], and the tactic is told `(param := hm)` so that it never splits on it. This accounts for the 64 seven-variable records.
- **dih_x.** The dihedral angle is written in arctangent form, which is what the interval engine handles.
- **matan.** Flyspeck's `matan` is expanded to arctan(√x)/√x where the argument is positive.
- **Long polynomials.** `cayleyR6u` and `cayleytr6u` are generated from the HOL Light text of `nonlin_def.hl`, not typed by hand.

## 6. Shortcuts and tricks

### 6.1 A closed form for edge2_flatD_x1

This was the largest single gain. Fifteen records (family 7550003505) failed in every earlier attempt, even with 2 × 10¹⁰ boxes and 77 GB.

The cause was one definition. `edge2_flatD_x1` is the root of a quadratic whose coefficients were written through `delta_x` evaluated at x1 = 0, 1 and −1. The leading coefficient equals x4 exactly, but its interval enclosure contained zero on all but tiny boxes, so the quotient could not be bounded.

Three lemmas proved by `ring` give the closed form

    edge2_flatD_x1 d x2…x6 = (x4(x2+x3−x4+x5+x6) + (x2−x3)(x5−x6) + √(ups_x x2 x3 x4 · ups_x x4 x5 x6 − 4·x4·d)) / (2·x4)

and the simp set uses this lemma in place of the definition. The 15 records then prove in 48 to 80 s each with about 5 GB (previously 1,190 to 1,800 s, or a timeout).

The general lesson: when a record needs absurdly many boxes, look at the interval width of each sub-expression before adding memory or time. A cost map over sub-boxes and a table of the interval width of each piece located the culprit.

### 6.2 Splitting the widest variable

`interval_grid (split := widest)` bisects the variable with the widest interval, not the variables in rotation. On QITNPEA 5400790175 b split 0/4 the certificate fell from about 200 million leaves to 11 million. All records use it.

### 6.3 CPU probe before the GPU

Compiling the GPU kernel for a long expression takes about 180 s per record, for a few seconds of GPU work. With `RFG_FAST_PROBE=50000000` the tool first tries 5 × 10⁷ boxes on the CPU and only then moves to the GPU. Mid-sized records finish in the probe. Kernels are cached per expression, but sibling records have different expressions and do not share them.

### 6.4 Two passes

Pass A runs four records at a time with a 600 s limit. Pass B reruns the timeouts one at a time with a 3600 s limit. Heavy records can take 10 to 22 GB, and the GPU serves one search at a time, so they should not run in parallel. Pass A proved 753 records, 53 timed out and 6 failed. Pass B proved all 53.

### 6.5 Certificate cache

`REALFP_GRID_CACHE` stores each certificate under a hash of the problem. Duplicate records and reruns reuse it. It also allows the proofs to be replayed later without the search (section 9).

### 6.6 A term with weight zero

QZECFIC wt0 sqrt8 failed after 9.6 × 10⁸ boxes. Its statement contains a term `lfun … * 0 * dih_x_div_sqrtdelta_posbranch …`. The last factor is singular at a corner of the box, so its enclosure is unbounded there, and unbounded times zero is not zero in interval arithmetic. Adding `mul_zero, zero_mul` to the simp set removes the term. The record then proves in 9 s with 494 boxes.

### 6.7 Small items

- Bounds containing `const1` are rounded like the other irrational bounds (three records were untranslatable before).
- `interval_grid` cannot prove `0 < √E` directly. Prove `0 < E` and apply `Real.sqrt_pos.mpr`.
- Once, a parallel `lake lean` failed at start-up right after a rebuild. The runner skips records that already have a status file, so a rerun only repeats failures.

## 7. Sharp inequalities

Five records are equalities at one point of the box: GRKIBMP B V2, OMKYNLT 3336871894, TSKAJXY-RIBCYXU sharp, TSKAJXY-IYOUOBF sharp v2 and QZECFIC wt0 corner. No subdivision can prove them, because the margin goes to zero.

Flyspeck handles them in `sharp.hl` by monotonicity, and we follow the same plan in Lean:

1. **Corner.** Prove the exact identity at the sharp point by hand. This needs exact values such as dih_x(4,4,4,4,4,4) = arccos(1/3) and arctan(√2/4) = π/2 − arccos(1/3). They are in `sharp_common.lean`, and the five corner identities are in `corner_*.lean`.
2. **Corner box.** On a small box next to the sharp point, show that the function is monotone in each relevant variable. Each partial derivative is given with a `HasDerivAt` proof term, and its sign is proved by `interval_grid`. Mathlib's `antitoneOn_of_deriv_nonpos` and `monotoneOn_of_deriv_nonneg` then carry the inequality from the corner to the box.
3. **Rest.** On the remainder of the domain the inequality has a margin and `interval_grid` proves it as usual.

A Python generator (`sharp_gen.py`) writes the Lean file. It parses the record and the preamble definitions, differentiates symbolically, and emits both the derivative and its Mathlib proof term. It also evaluates the derivative numerically to choose the bounds.

Two problems had to be solved to make this feasible.

- **Elaboration time.** `interval_grid` normalizes its goal with `ring_nf`, and that is superlinear in the size of the expression. A whole derivative of a Flyspeck function is very large. The generator therefore bounds the derivative of each summand separately and adds the bounds with `linarith`. This cut RIBCYXU from 1,523 s to 561 s and IYOUOBF from 1,134 s to 553 s.
- **Powers.** Proving the derivative of a square through `congr_deriv (by norm_num)` at every occurrence was slow. A single lemma for the power rule replaced it. QZECFIC wt0 corner then went from a timeout at 3,000 s to a proof in 1,975 s.

| Sharp record | Wall | Peak memory |
|---|---|---|
| GRKIBMP B V2 | 13 s | 4.0 GB |
| OMKYNLT 3336871894 | 56 s | 4.8 GB |
| TSKAJXY-RIBCYXU sharp | 561 s | 9.7 GB |
| TSKAJXY-IYOUOBF sharp v2 | 553 s | 10.5 GB |
| QZECFIC wt0 corner | 1,975 s | 18.1 GB |

These five took most of the human effort of the final run. Almost all their machine time is Lean elaboration, not search.

## 8. What is trusted

- **Lean's kernel and Mathlib's axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- **`native_decide`.** The certificate checker is a Lean function over 64-bit interval arithmetic, executed as compiled code. This trusts the Lean compiler, the C compiler and the floating-point rounding behaviour of the machine. realfp's proof that the checker is sound is ordinary Lean and is checked by the kernel.
- **GPU check.** In passes A and B, certificates of 2 × 10⁶ hex digits or more were checked on the GPU, which adds the axiom `RealFP.Grid.gpu_check_trusted` for 219 records. Section 9 removes this by re-checking everything on the CPU.
- **The translation.** The Lean definitions in `PrepPreamble.lean` are transcriptions of the HOL Light definitions. They have not been proved equal to them, and no tool connects the two systems. An error in a definition would make a Lean theorem say something other than the Flyspeck record. Most definitions are exercised by many records, which gives some protection against errors that make statements false, but none against errors that make them weaker.
- **Sufficiency.** That these 812 records imply `the_nonlinear_inequalities` is proved in HOL Light, not in Lean.

The search program, the GPU kernels and the cache are not trusted. A wrong certificate fails the check.

## 9. CPU-only replay

To remove the GPU from the trust base, all 812 final files were checked again with `REALFP_GRID_CHECK=cpu`, using the certificates saved by the earlier passes. No search ran. Each file ends with `#print axioms`.

| | |
|---|---|
| Records proved | 812 of 812 |
| `sorry` or errors in the logs | none |
| Records using `gpu_check_trusted` | none |
| Summed wall time | 14.9 h |
| CPU time | 76.3 h |
| Elapsed (4 at a time) | about 4.5 h |
| Certificate checking | 11.2 h of the wall time |
| Peak memory | 18.1 GB |

Per-record wall time: median 16 s, 90th percentile 105 s, 99th percentile 1,087 s. The slowest is IXPOTPA split 0/2 at 3,935 s, of which 3,717 s is the check of its 133 MB certificate (201 s on the GPU).

The axioms reported are `propext`, `Classical.choice`, `Quot.sound` and the `native_decide` axioms of the record itself, for 810 records. The two closed records (6096597438 a and ZTGIJCF0) use only the three standard axioms.

One record, QZECFIC wt0 corner, hung at start-up in the parallel run: it used 2 s of processor time in its 7,200 s limit. Rerun alone it proved in 1,401 s. The cause was not investigated.

So the full result holds without the GPU. Counting both the original passes and this replay, the cost is at most 133 + 76 = 209 CPU-hours, which is still 24 times less than the original.

## 10. History

- **Run 1** (6 to 8 December, realfp 5183dcd): 768 of 812 proved in 26.8 h of machine time. WSL had 50 GB and the GPU 8 GB.
- **Run 2** (9 December, realfp a35f655): samples and diagnosis. It found the widest-split gain, the kernel-compilation cost and the CPU probe, added the matan definitions, and solved the 7550003505 family with the closed form of section 6.1.
- **Run 3** (10 and 11 December, realfp 95ae5a2): full run with all of the above, reported here. 812 of 812.

Of the 44 records open after run 1, 15 needed the closed form, 12 the matan definitions (two of these also needed sections 6.6 and 7), 8 were translator fixes, 4 were the sharp records held out from the start, and 5 closed with the widest split and a longer limit.

## 11. Reproducing

Step-by-step instructions are in `inequalities/REPRODUCE.md`. In outline, with realfp built and a Flyspeck checkout at hand:

| Script | Purpose |
|---|---|
| `translate.sh` | translate `prep.hl` into 812 Lean files |
| `passA.sh`, `passB.sh` | the two passes |
| `fix.sh` | zero-term fix (section 6.6) |
| `sharp.sh` | generate and check the five sharp records |
| `final.sh`, `passC.sh` | assemble the final files and replay them on the CPU |
| `collect.sh` | statistics (`results.csv`) |
| `sysinfo.sh` | versions |

The translation is deterministic: run again, it reproduces the committed Lean files byte for byte.

## 12. Open points

- Connect the Lean definitions to the HOL Light ones, by a mechanical translation of the definitions or by importing them.
- Prove in Lean that the 812 records imply the main nonlinear statement.
- The remaining Flyspeck computations: the linear programs and the tame graph classification.

*Added 21 December 2026.* The second and third points are done. Flyspeck's main nonlinear statement, 541 records, is derived in Lean from the 812 statements and one enclosure of a constant. The 813 proofs are now the modules of one library (`formal/KeplerIneq/PrepLib`), which Lean checks from the stored certificates in one hour with a GPU, or in about five hours on the CPU without the axiom about the GPU. The linear programs and the classification of tame graphs are proved in Lean too, and with them the Kepler conjecture: `Kepler.kepler_conjecture` has no hypothesis and no `sorry`. The manuscript `summary` describes the whole proof. The first point stands.

## References

1. T. C. Hales, *A proof of the Kepler conjecture*, Annals of Mathematics 162 (2005), 1065–1185.
2. T. Hales, M. Adams, G. Bauer, T. D. Dang, J. Harrison, L. T. Hoang, C. Kaliszyk, V. Magron, S. McLaughlin, T. T. Nguyen, Q. T. Nguyen, T. Nipkow, S. Obua, J. Pleso, J. Rute, A. Solovyev, T. H. A. Ta, N. T. Tran, T. D. Trieu, J. Urban, K. Vu, R. Zumkeller, *A formal proof of the Kepler conjecture*, Forum of Mathematics, Pi 5 (2017), e2. arXiv:1501.02155.
3. A. Solovyev and T. C. Hales, *Formal verification of nonlinear inequalities with Taylor interval approximations*, NASA Formal Methods 2013, LNCS 7871, 383–397.
4. The Flyspeck project, https://github.com/flyspeck/flyspeck. Files used: `text_formalization/nonlinear/prep.hl`, `sharp.hl`, `nonlin_def.hl`.
5. L. de Moura and S. Ullrich, *The Lean 4 theorem prover and programming language*, CADE 28 (2021), LNCS 12699, 625–635.
6. The mathlib Community, *The Lean mathematical library*, CPP 2020, 367–381.
7. R. Schlafly, realfp, https://github.com/schlafly1/realfp.
