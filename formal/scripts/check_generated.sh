#!/usr/bin/env bash
# check_generated.sh
#
# Writes the generated Lean files again from the files of this repository and reports whether
# any of them changed: KeplerIneq/PrepDefs.lean, Prep.lean, PrepLib, the generated part of
# Derive, Derive/All.lean, and the modules of KeplerTameCheck.  Needs python3 and git, not Lean.  It does not run
# mk_nonlinear.py (Functions.lean, Records.lean), which needs the Flyspeck sources.
set -e
cd "$(dirname "$0")/.."
python3 scripts/mk_prep.py ../inequalities KeplerIneq
python3 scripts/mk_prep_lib.py ../inequalities KeplerIneq/PrepLib
python3 scripts/mk_derive.py KeplerIneq
python3 scripts/mk_all.py .
python3 scripts/mk_check.py .
# compared with the staged files (the committed ones, if nothing is staged)
changed="$(git diff --name-only -- KeplerIneq KeplerIneq.lean KeplerTameCheck; git ls-files --others --exclude-standard -- KeplerIneq KeplerIneq.lean KeplerTameCheck)"
if [ -n "$changed" ]; then
  echo "$changed"
  echo "check_generated: the files above differ from the generated ones"; exit 1
fi
echo "check_generated: the generated files are up to date"
