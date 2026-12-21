# Finishing the nonlinear inequalities

**Carried out on 20 December 2026; kept as a record.** The current procedure is in `VERIFY.md`.
What was done differs from this note in three points. The options (`set_option`) are in every
generated module, because Lean does not pass them from an imported module. `Shared.lean` imports
`KeplerIneq.PrepDefs` and has no copy of the definitions, which would clash with it. And the
certificates used were those of the run of 10 and 11 December on the workstation (1,113 files),
not the archive described in section 1.

This note lists what is left to make `Kepler.kepler_conjecture` a theorem without `sorry`, and how
to do it. Nothing here has been carried out yet. Publishing the certificate archive as a release
needs Roger's approval.

## Where things stand (`main`, `94f80ce` and later)

* `formal/Kepler/Skeleton.lean` has one `sorry`: `theorem nonlinear_inequalities : NonlinearInequalities := sorry`.
  It is the only `sorry` in `formal/`.
* The same file proves `nonlinear_inequalities_of_prepared (P : Flyspeck.PreparedNonlinear)
  (C : Flyspeck.PreparedConstants) : NonlinearInequalities`, which is
  `Flyspeck.theNonlinearInequalities_of_prepared` from `KeplerIneq/Derive/All.lean`.
* `Flyspeck.PreparedNonlinear` (`KeplerIneq/Prep.lean`) is a structure with 812 fields
  `p_<id> : Prep.p_<id>`. `Flyspeck.PreparedConstants` has one field,
  `c_const1_le : Prep.c_const1_le`.
* `inequalities/lean/` has 812 files, one theorem `p_<id>` each. `inequalities/constants/c_const1_le.lean`
  proves the constant bound. The 812 statements agree, text for text, with the propositions in
  `KeplerIneq/Prep.lean` (checked by script), and so does `c_const1_le`.
* `formal/lakefile.toml` pins `realfp_mathlib` to realfp `51b1a9b`. That commit does not have the
  `iv-tape` and `iv-gpu` checkers. They are on realfp `main`, `cea1a2f`.

So the missing step is to build the 813 proofs as modules of `formal/` and fill the two structures
with them.

## 1. The certificate archive on aegis

The full run on aegis (Dec 17–18, finished with `passC_proved=812`) left its certificates in
`/home/roger/kepler-verify/fullrun/work/cache/all/`. That directory is `cache/main` (764 certificates
from passes A, B and `fix`) plus `cache/sharp` (218 certificates of the five sharp records).
`c_const1_le` uses the `realfp` tactic, not `interval_grid`, so it has no grid certificate.

| | |
|---|---|
| Archive | `/home/roger/kepler-verify/kepler-ineq-certs-812.tar.gz` (gzip; `zstd` is not installed on aegis) |
| Checksum file | `/home/roger/kepler-verify/kepler-ineq-certs-812.tar.gz.sha256` |
| SHA-256 | `74899b9d01522d7e98ffe8e8dbbfd777325a0954e88e5de7124b5a067036ace7` |
| Contents | `all/`: 982 `<key>.cert` files (format 4c) and their 982 `<key>.cert.sha256` sidecars, 1964 files |
| Size | 3,526,328,938 bytes unpacked (3.3 GiB on disk); 286,241,659 bytes compressed (about 273 MiB) |
| Checked | `gzip -t` passes; the unpacked archive is identical to `cache/all` (`diff -r`); all 982 sidecars verify |

The 1.84 GB quoted in `inequalities/README.md` is the certificate size reported by the search
(`cert bytes 1.84e+09` in the run log). The files store the certificates as hexadecimal text, so
they take about 3.5 GB. The compressed archive is far below the 2 GiB limit for one GitHub release asset.

`fullrun/` was only read. The archive and its checksum file are outside it.

Upload, once approved (run where `gh` is logged in as `schlafly1`; if that is not aegis, copy the
two files over first with `scp aegis:/home/roger/kepler-verify/kepler-ineq-certs-812.tar.gz*`.)

    gh release create ineq-certs-812 \
      kepler-ineq-certs-812.tar.gz kepler-ineq-certs-812.tar.gz.sha256 \
      -R schlafly1/kepler --target main \
      --title "Certificates of the 812 nonlinear inequalities" \
      --notes "realfp grid certificate cache (982 certificates, format 4c) of the 812 records in inequalities/lean, from the full run on aegis. Unpacked: all/, 1964 files, 3,526,328,938 bytes. SHA-256 74899b9d01522d7e98ffe8e8dbbfd777325a0954e88e5de7124b5a067036ace7"

`schlafly1/kepler` has no releases yet. Without a release, the archive can be copied from aegis
directly, or rebuilt with `inequalities/REPRODUCE.md` steps 6–11 (about 13–14 h on a GPU workstation).

Download and unpack:

    gh release download ineq-certs-812 -R schlafly1/kepler
    sha256sum -c kepler-ineq-certs-812.tar.gz.sha256
    mkdir -p ~/kepler-certs && tar -xzf kepler-ineq-certs-812.tar.gz -C ~/kepler-certs
    ls ~/kepler-certs/all | wc -l        # 1964

## 2. Library wiring

### 2.1 Why the 813 files cannot be imported as they are

* Each file starts with its own copy of the preamble (`translator/PrepPreamble.lean`): `namespace FS`
  with about 120 definitions. Importing two of them into one module redeclares `FS.*`.
* The five sharp files declare the same helper lemmas at the top level (`mono_lo`, `sh_pow2`,
  `sh_sqrt_eq`, ..., 23 names in all).
* The preamble imports `RealFPGrid`, which brings realfp's `RealFP.matan`.
  `KeplerIneq/PrepDefs.lean` is the same preamble without realfp, with the definition of
  `RealFP.matan` copied in. Importing both fails:

      import RealFPMathlib.Matan failed, environment already contains 'RealFP.matan' from KeplerIneq.PrepDefs

  (checked with a one-file import of `KeplerIneq.Prep` and `RealFPGrid`). The copy and realfp's
  definition have the same body.

The `FS` block of `PrepDefs.lean` is identical to the `FS` block of `PrepPreamble.lean` and of all
812 files and the constants file (checked by script). So the fix is to share one preamble and put
each proof in its own namespace.

### 2.2 Changes

1. **Pin realfp `main`.** In `formal/lakefile.toml`, set the `realfp_mathlib` revision to
   `cea1a2f6ae796ee9141a806b3c6acb2c78961ce5`, then run `lake update realfp_mathlib`. realfp
   `cea1a2f` uses Lean 4.36.0 and Mathlib v4.36.0, as `formal/` does. Build `KeplerSample`
   afterwards to confirm that the linear-program proofs still build with the new pin.

2. **Let `PrepDefs.lean` use realfp's `RealFP.matan`.** Change `formal/scripts/mk_prep.py` so that
   `PrepDefs.lean` starts with `import RealFPMathlib.Matan` instead of the copied
   `namespace RealFP ... end RealFP` block, and regenerate. The definition is the same, so
   `Prep.lean` and `Derive/` keep their meaning. Do not edit `PrepDefs.lean` by hand; it is generated.

3. **Generate the library modules** with a new script, `formal/scripts/mk_prep_lib.py`, which writes
   `formal/KeplerIneq/PrepLib/`:

   * `Shared.lean`: `inequalities/translator/PrepPreamble.lean` unchanged (it imports `RealFPGrid`,
     defines `FS`, and ends with `open FS`, `set_option realfp.grid.fast true`,
     `set_option trace.interval true`).
   * One module per record, for example `P_1008824382.lean` from `inequalities/lean/p_1008824382.lean`
     (the leading `P_` keeps the module name from starting with a digit), and `CConst1Le.lean` from
     `inequalities/constants/c_const1_le.lean`. Each module keeps the imports of its source except
     `import RealFPGrid` (the sharp files also import `RealFPMathlib.Front` and three Mathlib
     analysis modules; two other files import `RealFPMathlib.Front`), adds
     `import KeplerIneq.PrepLib.Shared`, drops the copied preamble through the line `end FS` and the
     two option lines and `open FS` that follow it, drops the final `#print axioms` line, and wraps
     the rest in `namespace Flyspeck.Prep.Lib_<name> ... end`. The per-record namespace keeps the
     sharp helper lemmas apart. Nothing between the preamble and the end of the file is otherwise
     changed.
   * `All.lean`: imports the 813 modules and builds the structures:

         import KeplerIneq.Prep
         import KeplerIneq.PrepLib.P_1008824382
         -- ... the other 811 modules and CConst1Le

         namespace Flyspeck

         theorem preparedNonlinear : PreparedNonlinear where
           p_1008824382 := Prep.Lib_p_1008824382.p_1008824382
           -- ... one line per record

         theorem preparedConstants : PreparedConstants where
           c_const1_le := Prep.Lib_c_const1_le.c_const1_le

         end Flyspeck

     Each field must have the type `Prep.p_<id>`. This holds when the generated theorem has the
     same statement over the same `FS` definitions, which the shared preamble gives. If Lean
     reports a type mismatch, the cause is a difference in the preamble, not in the proofs.

   A trial of this transformation on the box compiled `Shared.lean`, the stripped
   `p_6096597438_a` (a `realfp` proof with no variables) and the stripped `c_const1_le` against
   realfp `cea1a2f`. Both theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.
   No `interval_grid` record was tried this way, and the modules were not built together with
   `KeplerIneq.Prep`.

4. **Register the library and close the `sorry`.** In `formal/lakefile.toml` add

       [[lean_lib]]
       name = "KeplerIneq.PrepLib"

   (or rely on `KeplerIneq`'s default globs, which include submodules). In
   `formal/Kepler/Skeleton.lean` add `import KeplerIneq.PrepLib.All` and replace the `sorry`:

       theorem nonlinear_inequalities : NonlinearInequalities :=
         nonlinear_inequalities_of_prepared Flyspeck.preparedNonlinear Flyspeck.preparedConstants

   Then update the status tables in `Skeleton.lean`, `formal/README.md`, `README.md` and
   `doc/summary.md`.

### 2.3 Cache and checker settings

`interval_grid` finds a cached certificate by a key computed from the goal. The key does not depend
on the file name or the namespace, so the certificates in `all/` apply to the generated modules.

* `REALFP_GRID_CACHE=<absolute path>/all`: the unpacked cache. Use an absolute path, because
  relative paths are resolved against the package root under `lake build`.
* `REALFP_GRID_CHECK=iv-gpu` or `REALFP_GRID_CHECK=iv-tape`: the checker. Environment variables
  override `set_option` and `(check := ...)`, but Lake does not rebuild a module because an
  environment variable changed. For `lake build`, put the choice in the shared preamble instead:
  `set_option realfp.grid.check "iv-tape"` (or `"iv-gpu"`), which Lake does track. Do not set the
  environment variable as well, since it would override that line.
* `REALFP_GRID=<realfp>/grid/build/realfp-grid`: only needed if a certificate is missing and the
  search runs again. With the full cache no search should run. A log line "searching again" means a
  key did not match.
* `iv-gpu` needs a CUDA GPU and `RealFP.Grid.VPure.gpu_tape_batch_trusted` in the axioms.
  `iv-gpu` stops with an error if no GPU is usable. `iv-tape` runs on the CPU and adds no GPU axiom.

Build the grid tool of realfp `cea1a2f` with `grid/build.sh` in the realfp checkout (with CUDA for
`iv-gpu`).

## 3. Verification on aegis

The times below are projections from the 5-record `iv-gpu` benchmark on aegis, not measured full
runs. The only full 812-record run so far used the `c` checker (pass C, 17.3 h of the 29 h 50 min
run).

    # sources
    git clone https://github.com/schlafly1/kepler && cd kepler && git checkout <branch with the library wiring>
    git clone https://github.com/schlafly1/realfp && (cd realfp && git checkout cea1a2f && grid/build.sh)
    export REALFP_GRID=$PWD/../realfp/grid/build/realfp-grid
    export REALFP_GRID_CACHE=$HOME/kepler-certs/all

    # certificates
    gh release download ineq-certs-812 -R schlafly1/kepler     # or copy from aegis
    sha256sum -c kepler-ineq-certs-812.tar.gz.sha256
    mkdir -p ~/kepler-certs && tar -xzf kepler-ineq-certs-812.tar.gz -C ~/kepler-certs

    # build, as in doc/summary.md
    cd formal
    lake exe cache get
    tar -xJf data/lp_trees.tar.xz -C data        # python3 -m tarfile -e if xz is missing

1. **Replay the generated modules one by one** (optional, before the library build), as
   `inequalities/scripts/run.sh` does with `lake lean`, 4 at a time:

       ls KeplerIneq/PrepLib/P_*.lean | xargs -n1 basename | sed 's/\.lean$//' > /tmp/prep_lib.list
       CHECK=iv-tape SRC=$PWD/KeplerIneq/PrepLib CACHE=$REALFP_GRID_CACHE bash ../inequalities/scripts/run.sh libtape 7200 4 /tmp/prep_lib.list

   `run.sh` needs `REALFP` set to the realfp checkout (`scripts/env.sh`). Projected time: `iv-gpu` about 3–6 h, `iv-tape` about 4–6 h with 4 jobs.

2. **Build the library and `Kepler`** with the checker chosen in `Shared.lean` (section 2.3):

       lake build KeplerIneq.PrepLib.All
       lake build Kepler

   Then `#print axioms` as below. The classification library `KeplerTameCheck` (about five
   hours) is not needed for this check unless `Kepler` is built together with it.

3. **Check the axioms.** In a file that imports `Kepler`:

       #print axioms Kepler.kepler_conjecture
       #print axioms Flyspeck.preparedNonlinear
       #print axioms Flyspeck.preparedConstants

   Expected: no `sorryAx`. With `iv-tape`: `propext`, `Classical.choice`, `Quot.sound` and the
   `native_decide` axioms of the records and of the other computations. With `iv-gpu`, also
   `RealFP.Grid.VPure.gpu_tape_batch_trusted`. Also check that no source uses `sorry`:

       grep -rn '\bsorry\b' --include=*.lean . | grep -v '^./.lake'

   `#print axioms` cannot tell `iv-tape` from `c` or `iv`; record the checker that was set.
