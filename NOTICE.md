# Sources and their licences

This repository is under the MIT licence (`LICENSE`). Parts of it are translated or derived
from other work:

- **Flyspeck** (Thomas Hales and collaborators, <https://github.com/flyspeck/flyspeck>, MIT
  licence). The definitions, the statements of the nonlinear inequalities, the model of the
  linear programs and the structure of the proof are translated from its HOL Light sources.
  The archive of tame graphs in `formal/KeplerTame/Archive` is made from Flyspeck's archive
  by `formal/scripts/mk_archive.py`.
- **Flyspeck I: Tame Graphs** (Gertrud Bauer and Tobias Nipkow, Archive of Formal Proofs,
  entry *Flyspeck-Tame*; see the entry for its licence). The executable definitions of the
  enumeration of tame graphs in `formal/KeplerTame` are a port of that Isabelle development.

The build depends on, and does not include, Lean 4 and Mathlib (Apache 2.0) and
[realfp](https://github.com/schlafly1/realfp) (see that repository for its licence).
