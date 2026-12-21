#!/usr/bin/env python3
"""Read the output of `#print axioms Kepler.kepler_conjecture` on stdin and print a summary."""
import sys, collections
s = sys.stdin.read()
key = "'Kepler.kepler_conjecture' depends on axioms: ["
if key not in s:
    sys.stdout.write(s); sys.exit('no axiom list found')
i = s.index(key) + len(key)
ax = [a.strip() for a in s[i:s.index(']', i)].replace('\n', ' ').split(',') if a.strip()]
c = collections.Counter()
other = []
for a in ax:
    if 'native_decide' not in a: other.append(a)
    elif a.startswith('Flyspeck.Prep.Lib_'): c['nonlinear inequalities'] += 1
    elif 'lpTrees' in a: c['linear programs'] += 1
    elif a.startswith('Tame.check_'): c['classification of tame graphs'] += 1
    elif a.startswith('Tame.archive_'): c['archive of tame graphs'] += 1
    else: c[a] += 1
print("Kepler.kepler_conjecture depends on %d axioms:" % len(ax))
for a in other: print('  ', a)
print('   native_decide (computations run as compiled code): %d' % sum(c.values()))
for k, v in c.items(): print('      %5d  %s' % (v, k))
if 'sorryAx' in other:
    sys.exit('FAILED: the theorem depends on sorryAx')
print('No sorryAx: the proof is complete.')
