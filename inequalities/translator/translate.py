#!/usr/bin/env python3
"""Translate a subset of Flyspeck nonlinear inequalities (HOL Light) into Lean files for realfp's
interval_grid.  Usage: translate.py OUTDIR [margin]   (margin: e.g. 1/1000, subtracted from strict gaps: unused if absent)"""
import re, sys, os, json, math
from fractions import Fraction

# FLYSPECK: a checkout of https://github.com/flyspeck/flyspeck
BASE = os.path.join(os.environ.get('FLYSPECK') or os.path.expanduser('~/flyspeck'), 'text_formalization', 'nonlinear', '')
FILES = ['ineq.hl', 'main_estimate_ineq.hl']

TOK = re.compile(r'\s*(#\d+(?:\.\d+)?(?:[eE][-+]?\d+)?|&\d+(?:\.\d+)?|\d+(?:\.\d+)?|[A-Za-z_][A-Za-z_0-9\']*|--|\\/|/\\|<=|>=|[-+*/()<>=,;\[\]])')

def tokenize(s):
    out, i = [], 0
    s = s.strip()
    while i < len(s):
        m = TOK.match(s, i)
        if not m: raise ValueError('lex ' + s[i:i+20])
        out.append(m.group(1)); i = m.end()
    return out

class P:
    def __init__(s, toks): s.t = toks; s.i = 0
    def pk(s): return s.t[s.i] if s.i < len(s.t) else None
    def nx(s): s.i += 1; return s.t[s.i-1]
    def ex(s, x):
        if s.nx() != x: raise ValueError('expected %s at %d: %s' % (x, s.i, s.t[max(0, s.i-4):s.i+3]))
    def disj(s):
        a = [s.conj()]
        while s.pk() == '\\/': s.nx(); a.append(s.conj())
        return a[0] if len(a) == 1 else ('or', a)
    def conj(s):
        a = s.cmp()
        if s.pk() == '/\\': raise ValueError('conjunction')
        return a
    def cmp(s):
        a = s.add()
        if s.pk() in ('<', '>', '<=', '>=', '='):
            op = s.nx(); b = s.add(); return ('cmp', op, a, b)
        return a
    def add(s):
        a = s.mul()
        while s.pk() in ('+', '-'):
            op = s.nx(); a = (op, a, s.mul())
        return a
    def mul(s):
        a = s.pw()
        while s.pk() in ('*', '/'):
            op = s.nx(); a = (op, a, s.pw())
        return a
    def pw(s):
        a = s.un()
        if s.pk() == 'pow': s.nx(); a = ('pow', a, s.un())
        return a
    def un(s):
        if s.pk() in ('--', '-'): s.nx(); return ('neg', s.un())
        return s.app()
    def atom_start(s):
        t = s.pk()
        return t is not None and (t == '(' or t[0] in '#&' or t[0].isdigit() or (re.match(r'[A-Za-z_]', t) and t not in ('pow', 'in', 'let')))
    def atom(s):
        t = s.nx()
        if t == '(':
            a = s.disj(); s.ex(')'); return a
        if t[0] in '#&': return ('num', Fraction(t[1:]))
        if t[0].isdigit(): return ('num', Fraction(t))
        if t in ('let', 'in'): raise ValueError('let')
        return ('id', t)
    def app(s):
        f = s.atom(); args = []
        while s.atom_start(): args.append(s.atom())
        return ('app', f, args) if args else f

CONST = {'h0': Fraction(126, 100), 'hplus': Fraction(13254, 10000)}
IRR = {'hminus': (1.2317544220903216, None), 'sqrt8': (math.sqrt(8), 'Real.sqrt 8'), 'sqrt2': (math.sqrt(2), 'Real.sqrt 2'), 'pi': (math.pi, 'π'),
       'sol0': (3*math.acos(1/3) - math.pi, '(3 * Real.arccos (1/3) - π)'),
       'const1': ((3*math.acos(1/3) - math.pi)/math.pi, None)}
FN = {'taum': 'taum', 'dih_y': 'dihY', 'dih2_y': 'dih2Y', 'dih3_y': 'dih3Y', 'delta_y': 'deltaY', 'delta4_y': 'd4Y',
      'delta_x': 'dX', 'delta_x4': 'd4X', 'x1_delta_y': 'x1DeltaY', 'delta4_squared_y': 'd4SqY', 'y_of_x': 'yOfX',
      'sol_y': 'solY', 'eta_y': 'etaY', 'rad2_x': 'rad2X', 'sqrt': 'Real.sqrt', 'x1_delta_x': 'x1DeltaX',
      'delta4_squared_x': 'd4SqX', 'rhazim': 'rhazim', 'lnazim': 'lnazim'}

def ev(a):
    """value of a bound: (Fraction or float, exact?)"""
    k = a[0]
    if k == 'num': return a[1], True
    if k == 'id':
        if a[1] in CONST: return CONST[a[1]], True
        if a[1] in IRR: return IRR[a[1]][0], False
        raise ValueError('bound id ' + a[1])
    if k == 'neg': v, e = ev(a[1]); return -v, e
    if k == 'pow':
        v, e = ev(a[1]); n, _ = ev(a[2]); return v ** int(n), e
    if k in '+-*/':
        x, e1 = ev(a[1]); y, e2 = ev(a[2])
        if not (e1 and e2): x, y = float(x), float(y)
        return {'+': x + y, '-': x - y, '*': x * y, '/': x / y}[k], e1 and e2
    raise ValueError('bound ' + k)

def frac(q): return '%d' % q.numerator if q.denominator == 1 else '(%d/%d)' % (q.numerator, q.denominator)

def rnd(v, exact, up):
    if exact: return v
    q = Fraction(math.ceil(v * 10**6) if up else math.floor(v * 10**6), 10**6)
    return q

def lean(a, env):
    k = a[0]
    if k == 'num': return frac(a[1]) if a[1] >= 0 else '(%s)' % frac(a[1])
    if k == 'id':
        n = a[1]
        if n in env: return env[n]
        if n in CONST: return frac(CONST[n])
        if n in IRR and IRR[n][1] is None: raise ValueError('irrational const in body ' + n)
        if n in IRR: return IRR[n][1] if IRR[n][1] == 'π' else '(%s)' % IRR[n][1]
        if n in FN: return FN[n]
        raise ValueError('unsupported id ' + n)
    if k == 'neg': return '(-%s)' % lean(a[1], env)
    if k == 'pow': return '(%s ^ %d)' % (lean(a[1], env), int(a[2][1]))
    if k in '+-*/': return '(%s %s %s)' % (lean(a[1], env), k, lean(a[2], env))
    if k == 'app': return '(%s %s)' % (lean(a[1], env), ' '.join(lean(x, env) for x in a[2]))
    if k == 'cmp':
        op = {'<=': '≤', '>=': '≥', '<': '<', '>': '>'}[a[1]]
        return '%s %s %s' % (lean(a[2], env), op, lean(a[3], env))
    if k == 'or': return ' ∨\n    '.join(lean(x, env) for x in a[1])
    raise ValueError(k)

PRE = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'Preamble.lean')).read()
SIMP = ('taum, lnazim, rhazim, rho, solY, dih2Y, dih3Y, dihY, ly, const1, dihX, deltaY, d4Y, x1DeltaY, d4SqY, '
        'x1DeltaX, d4SqX, yOfX, etaY, upsX, rad2X, rhoX, dX, d4X')

def records():
    for f in FILES:
        s = open(BASE + f, encoding='latin-1').read()
        for p in re.split(r'idv\s*=\s*"', s)[1:]:
            idv = p.split('"')[0]
            m = re.search(r'ineq\s*=\s*\(?\s*(?:Sphere\.)?all_forall\s*`(.*?)`', p, re.S)
            if m: yield f, idv, re.sub(r'//.*', '', m.group(1))

def translate(body, opts=''):
    ps = P(tokenize(body)); ps.ex('ineq'); ps.ex('[')
    bounds = []
    while True:
        ps.ex('('); lo = ps.add(); ps.ex(','); v = ps.nx(); ps.ex(','); hi = ps.add(); ps.ex(')')
        bounds.append((v, lo, hi))
        if ps.pk() == ';': ps.nx()
        if ps.pk() == ']': ps.nx(); break
    goal = ps.disj()
    if ps.pk() is not None: raise ValueError('trailing ' + str(ps.t[ps.i:ps.i+5]))
    env, binders, intro, note = {}, [], [], []
    for v, lo, hi in bounds:
        l, le = ev(lo); h, he = ev(hi)
        l = rnd(l, le, False); h = rnd(h, he, True)
        if lo == hi and not le:   # fixed irrational variable: substitute it exactly
            env[v] = lean(lo, {}); continue
        if not (le and he): note.append('%s: irrational bound rounded outward' % v)
        if l == h: env[v] = frac(l)
        else:
            env[v] = v
            binders.append('∀ %s ∈ Set.Icc (%s:ℝ) %s' % (v, frac(l), frac(h))); intro.append('%s h%s' % (v, v))
    g = lean(goal, env)
    return binders, intro, g, note

def main():
    out = sys.argv[1]; os.makedirs(out, exist_ok=True)
    opts = sys.argv[2] if len(sys.argv) > 2 else ''
    idx, seen = [], set()
    for f, idv, body in records():
        name = 'fs_' + re.sub(r'[^A-Za-z0-9]+', '_', idv).strip('_')
        if name in seen: continue
        try:
            binders, intro, g, note = translate(body)
        except Exception as e:
            idx.append({'id': idv, 'file': f, 'status': 'untranslated', 'why': str(e)[:80]}); continue
        seen.add(name)
        src = (PRE + '\n-- Flyspeck %s (%s)%s\ntheorem %s : %s,\n    %s := by\n  intro %s\n  simp only [%s]\n  interval_grid %s\n'
               % (idv, f, ''.join('\n-- ' + n for n in note), name, ', '.join(binders), g, ' '.join(intro), SIMP, opts))
        open(os.path.join(out, name + '.lean'), 'w').write(src)
        idx.append({'id': idv, 'file': f, 'status': 'translated', 'name': name, 'nvars': len(binders),
                    'ndisj': len(g.split('∨')), 'notes': note})
    json.dump(idx, open(os.path.join(out, 'index.json'), 'w'), indent=1)
    import collections
    print(len(idx), 'records;', sum(1 for r in idx if r['status'] == 'translated'), 'translated')
    print(collections.Counter(r.get('why', '')[:40] for r in idx if r['status'] != 'translated').most_common(40))

if __name__ == '__main__': main()
