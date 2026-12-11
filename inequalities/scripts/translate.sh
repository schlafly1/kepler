#!/usr/bin/env bash
# translate.sh: Flyspeck nonlinear/prep.hl -> $KEPLER_WORK/prep/NAME.lean (812 files), index.json, and all.list
. "$(dirname "${BASH_SOURCE[0]}")/env.sh"
[ -f "$FLYSPECK/text_formalization/nonlinear/prep.hl" ] || { echo "prep.hl not found under $FLYSPECK (set FLYSPECK)"; exit 1; }
rm -rf "$W/prep"
python3 "$INEQ/translator/prep_translate.py" "$W/prep" | cut -c1-300 || exit 1
python3 - "$W" <<'PY'
import json, sys
w = sys.argv[1]
d = json.load(open(w + '/prep/index.json'))
assert all(r['status'] == 'translated' for r in d)
open(w + '/all.list', 'w').write(''.join(r['name'] + chr(10) for r in d))
PY
echo "$(wc -l < "$W/all.list") records in $W/prep"
