#!/usr/bin/env bash
# final.sh: assemble $KEPLER_WORK/final/NAME.lean, the file that proves each of the 812 records, with
# "#print axioms" appended, and $KEPLER_WORK/cache/all (all certificates).
# Source per record: sharp/ if it was proved there, else fix/, else prep/.  Then compare with ../lean.
. "$(dirname "${BASH_SOURCE[0]}")/env.sh"
mkdir -p "$W/final" "$W/cache/all"
cp -n "$W"/cache/main/* "$W/cache/all/" 2>/dev/null; cp -n "$W"/cache/sharp/* "$W/cache/all/" 2>/dev/null
ns=0; nf=0; np=0
while read n; do
  if [ -f "$W/sharp/$n.lean" ] && grep -q ' rc=0 ' "$W/out/sharp/$n.status" 2>/dev/null; then src=$W/sharp/$n.lean; ns=$((ns+1))
  elif [ -f "$W/fix/$n.lean" ]; then src=$W/fix/$n.lean; nf=$((nf+1))
  else src=$W/prep/$n.lean; np=$((np+1)); fi
  { cat "$src"; echo; echo "#print axioms $n"; } > "$W/final/$n.lean"
done < "$W/all.list"
echo "final: sharp=$ns fix=$nf prep=$np certificates=$(ls "$W/cache/all" | wc -l)"
if diff -rq "$W/final" "$INEQ/lean" > "$W/final.diff"; then echo "final/ is identical to the committed lean/ directory"
else echo "final/ differs from lean/: see $W/final.diff"; head -5 "$W/final.diff"; fi
