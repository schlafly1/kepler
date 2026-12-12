#!/usr/bin/env python3
"""lpconst.py OUTFILE: write a Lean file proving that the intervals used by lpexact.py contain the constants.

For each parameter with generator interval [lo, hi] the file proves  lo' <= c  and  c <= hi'  with
lo' >= lo and hi' <= hi (30 decimals, rounded inward), which implies lo <= c <= hi."""
import sys
from fractions import Fraction as F
import lpexact
D = 30
def dec(x):                                   # exact decimal string of a rational with denominator 10^D
    n = x.numerator * 10 ** D // x.denominator; assert F(n, 10 ** D) == x
    s = '%0*d' % (D + 1, abs(n)); return ('-' if n < 0 else '') + s[:-D] + '.' + s[-D:]
def ceil_(x): return -F((-x.numerator * 10 ** D) // x.denominator, 10 ** D)
def floor_(x): return F((x.numerator * 10 ** D) // x.denominator, 10 ** D)
defs = {'pi': 'Real.pi', 'sqrt8': 'Real.sqrt 8', 'sol0': 'sol0', 'rho218': 'rho218'}
L = ['/-', 'Enclosures of the irrational constants of the Flyspeck linear programs (written by lpconst.py).',
     'The intervals of lpexact.py contain the intervals proved here.', '-/', 'import RealFPMathlib.Front', '',
     'namespace FlyspeckLP', '',
     'noncomputable def sol0 : ℝ := 3 * Real.arccos (1 / 3) - Real.pi',
     'noncomputable def rho218 : ℝ := 1 + sol0 / Real.pi * (1 - (2.52 - 2.18) / 0.52)', '']
for k, e in defs.items():
    iv = lpexact.PARAMS[k]; lo, hi = ceil_(iv.lo), floor_(iv.hi)
    assert iv.lo <= lo < hi <= iv.hi
    L += ['theorem %s_encl : (%s : ℝ) ≤ %s ∧ %s ≤ %s := by' % (k, dec(lo), e, e, dec(hi))]
    if k in ('sol0', 'rho218'): L += ['  unfold %s' % ' '.join(['rho218', 'sol0'] if k == 'rho218' else ['sol0'])]
    L += ['  constructor <;> realfp', '']
L += ['#print axioms pi_encl', '#print axioms sqrt8_encl', '#print axioms sol0_encl', '#print axioms rho218_encl', '',
      'end FlyspeckLP', '']
open(sys.argv[1], 'w').write('\n'.join(L))
