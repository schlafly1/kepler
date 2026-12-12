#!/usr/bin/env python3
"""lpexact.py: exact evaluation of the rows of the Flyspeck MathProg model (head.mod + body.mod).

GLPK instantiates the model (which rows and columns exist: integer work, exact).  This module
re-evaluates the body of every row and every variable bound in rational arithmetic, with rational
interval enclosures for the irrational parameters pi, sol0 = 3 arccos(1/3) - pi, sqrt8 = sqrt 8 and
rho218 = 1 + (sol0/pi) * (1 - (2.52 - 2.18)/0.52).  Decimal literals of the model are exact rationals.
Every result is compared with GLPK's double (they must agree to 1e-9), so a parsing mistake cannot
go unnoticed.
"""
import re
from fractions import Fraction as F

# ---------------------------------------------------------------- intervals with rational endpoints
class IV:
    __slots__ = ('lo', 'hi')
    def __init__(s, lo, hi=None):
        s.lo = F(lo); s.hi = s.lo if hi is None else F(hi)
        assert s.lo <= s.hi
    def exact(s): return s.lo == s.hi
    def __add__(s, o): return IV(s.lo + o.lo, s.hi + o.hi)
    def __sub__(s, o): return IV(s.lo - o.hi, s.hi - o.lo)
    def __neg__(s): return IV(-s.hi, -s.lo)
    def __mul__(s, o):
        p = (s.lo * o.lo, s.lo * o.hi, s.hi * o.lo, s.hi * o.hi); return IV(min(p), max(p))
    def __truediv__(s, o):
        assert o.lo > 0 or o.hi < 0
        return s * IV(1 / o.hi, 1 / o.lo)
    def mid(s): return float((s.lo + s.hi) / 2)
    def iszero(s): return s.lo == 0 and s.hi == 0
    def __repr__(s): return 'IV(%s,%s)' % (s.lo, s.hi)

ZERO = IV(0)

# Enclosures of the irrational constants (half-width EPS around the decimal expansions).  They are
# proved in Lean in the file written by lpconst.py; the generator itself is not trusted.
EPS = F(1, 10 ** 13)
def around(dec): return IV(F(dec) - EPS, F(dec) + EPS)
PI = around('3.14159265358979323846264338327950288')
SQRT8 = around('2.82842712474619009760337744841939616')
SOL0 = around('0.55128559843253080794214415140')           # 3 arccos(1/3) - pi
assert SQRT8.lo ** 2 < 8 < SQRT8.hi ** 2
RHO218 = IV(1) + (SOL0 / PI) * (IV(1) - (IV(F('2.52')) - IV(F('2.18'))) / IV(F('0.52')))
PARAMS = {'pi': PI, 'sol0': SOL0, 'sqrt8': SQRT8, 'rho218': RHO218, 'tgt': IV(F('1.541'))}
MODEL_DECIMALS = {'pi': 3.1415926535897932, 'sol0': 0.5512855984325308, 'sqrt8': 2.8284271247461900,
                  'rho218': 1.0607429578779386, 'tgt': 1.541}
for k, v in MODEL_DECIMALS.items(): assert abs(PARAMS[k].mid() - v) < 1e-12, k

# ---------------------------------------------------------------- linear forms: ({var: IV}, const IV)
def ladd(a, b, sign=1):
    co = dict(a[0])
    for k, v in b[0].items():
        w = v if sign == 1 else -v
        co[k] = co[k] + w if k in co else w
    return co, (a[1] + b[1] if sign == 1 else a[1] - b[1])
def lscale(a, c): return {k: v * c for k, v in a[0].items()}, a[1] * c
def lmul(a, b):
    if not a[0]: return lscale(b, a[1])
    assert not b[0], 'product of two non-constant expressions'
    return lscale(a, b[1])
def ldiv(a, b):
    assert not b[0], 'division by a non-constant expression'
    return {k: v / b[1] for k, v in a[0].items()}, a[1] / b[1]

# ---------------------------------------------------------------- model text -> statements
TOK = re.compile(r'\s*(?:(\d+\.?\d*(?:[eE][-+]?\d+)?|\.\d+)|([A-Za-z_]\w*)|(>=|<=|[-+*/()\[\]{},:=]))')
def tokenize(s):
    out = []; i = 0; s = s.rstrip()
    while i < len(s):
        m = TOK.match(s, i)
        if not m: raise SyntaxError('cannot tokenize: %r' % s[i:i + 40])
        if m.group(1) is not None: out.append(('num', m.group(1)))
        elif m.group(2) is not None: out.append(('id', m.group(2)))
        else: out.append(('op', m.group(3)))
        i = m.end()
    return out

class Model:
    """rows[name] = (dummies, lhs tokens, rel, rhs tokens);  vars[name] = (lo tokens, hi tokens)."""
    def __init__(s, text):
        text = re.sub(r'/\*.*?\*/', ' ', text, flags=re.S)
        text = '\n'.join(l.split('#')[0] for l in text.split('\n'))
        s.rows, s.vars = {}, {}
        for st in text.split(';'):
            st = st.strip()
            if not st: continue
            head = st.split()[0]
            if head in ('param', 'set', 'maximize', 'minimize', 'end', 'solve', 'display', 'data'): continue
            if head == 'var':
                m = re.match(r'var\s+(\w+)\s*(?:\{[^}]*\})?\s*(.*)$', st, flags=re.S)
                lo = hi = None
                for part in filter(None, (p.strip() for p in m.group(2).split(','))):
                    if part.startswith('>='): lo = tokenize(part[2:])
                    elif part.startswith('<='): hi = tokenize(part[2:])
                    else: raise SyntaxError(st)
                s.vars[m.group(1)] = (lo, hi); continue
            m = re.match(r"(\w+)\s*(?:'[^']*')?\s*(.*)$", st, flags=re.S)
            name, rest = m.group(1), m.group(2)
            dummies = []
            if rest.startswith('{'):
                d = 0
                for k, ch in enumerate(rest):
                    d += ch == '{'; d -= ch == '}'
                    if d == 0: break
                dom, rest = rest[1:k], rest[k + 1:].lstrip()
                first = dom.split(' in ')[0].strip()
                dummies = [x.strip() for x in first.strip('()').split(',')]
            assert rest.startswith(':'), st[:80]
            toks = tokenize(rest[1:]); d = 0; cut = None
            for k, (ty, v) in enumerate(toks):
                if v in ('(', '{', '['): d += 1
                elif v in (')', '}', ']'): d -= 1
                elif d == 0 and ty == 'op' and v in ('>=', '<=', '='):
                    assert cut is None, name; cut = k
            assert cut is not None, name
            assert name not in s.rows, name
            s.rows[name] = (dummies, toks[:cut], toks[cut][1], toks[cut + 1:])

# ---------------------------------------------------------------- expression evaluation
class Ev:
    def __init__(s, toks, env, sets, varnames):
        s.t, s.p, s.env, s.sets, s.vn = toks, 0, env, sets, varnames
    def peek(s): return s.t[s.p][1] if s.p < len(s.t) else None
    def take(s, v=None):
        ty, x = s.t[s.p]; s.p += 1
        if v is not None: assert x == v, (x, v)
        return ty, x
    def expr(s):
        a = s.term()
        while s.peek() in ('+', '-'):
            op = s.take()[1]; a = ladd(a, s.term(), 1 if op == '+' else -1)
        return a
    def term(s):
        a = s.unary()
        while s.peek() in ('*', '/'):
            op = s.take()[1]; b = s.unary(); a = lmul(a, b) if op == '*' else ldiv(a, b)
        return a
    def unary(s):
        if s.peek() == '-': s.take(); return lscale(s.unary(), IV(-1))
        if s.peek() == '+': s.take(); return s.unary()
        return s.primary()
    def primary(s):
        ty, x = s.take()
        if ty == 'num': return {}, IV(F(x))
        if x == '(':
            a = s.expr(); s.take(')'); return a
        assert ty == 'id', x
        if x == 'sum': return s.sum()
        if x in PARAMS: return {}, PARAMS[x]
        if x in s.env and s.peek() != '[': return {}, IV(s.env[x])
        assert x in s.vn, 'unknown name %s' % x
        idx = []
        if s.peek() == '[':
            s.take('[')
            while True:
                ty2, d = s.take(); assert ty2 == 'id' and d in s.env, d
                idx.append(s.env[d])
                if s.take()[1] == ']': break
        return {x + ('[%s]' % ','.join(map(str, idx)) if idx else ''): IV(1)}, ZERO
    def sum(s):
        s.take('{'); names = []
        if s.peek() == '(':
            s.take('(')
            while True:
                names.append(s.take()[1])
                if s.take()[1] == ')': break
        else: names.append(s.take()[1])
        s.take('in'); setname = s.take()[1]; s.take('}')
        start = s.p; tot = ({}, ZERO); saved = dict(s.env); end = None
        for el in s.sets[setname]:
            el = el if isinstance(el, tuple) else (el,)
            if any(n in saved and saved[n] != v for n, v in zip(names, el)): continue    # bound dummy = filter
            s.env = dict(saved); s.env.update(zip(names, el)); s.p = start
            tot = ladd(tot, s.term()); end = s.p
        s.env = saved
        if end is None:                                   # empty sum: still skip the operand
            s.env = dict(saved); s.env.update(zip(names, [0] * len(names))); s.p = start; s.term(); s.env = saved
        else: s.p = end
        return tot
    def all(s):
        a = s.expr(); assert s.p == len(s.t), s.t[s.p:]; return a

def clean(co): return {k: v for k, v in co.items() if not v.iszero()}

class Exact:
    def __init__(s, model_text): s.m = Model(model_text)
    def instantiate(s, cols, rows):
        """cols, rows as returned by lpgen.build (GLPK doubles).  Returns (xcols, xrows) with the same
        order and shape: xcols = [(name, lo IV, hi IV)], xrows = [(name, kind, rhs IV, {col: IV})]."""
        idx = {name: j for j, (name, _, _) in enumerate(cols)}
        pick = lambda v: [tuple(int(t) for t in n[len(v) + 1:-1].split(',')) for n in idx if n.startswith(v + '[')]
        sets = {'node': [t[0] for t in pick('ln')], 'dart': pick('azim'), 'face': [t[0] for t in pick('sol')]}
        vn = set(s.m.vars)
        xcols = []
        for name, lo, hi in cols:
            lt, ht = s.m.vars[name.split('[')[0]]
            l = Ev(lt, {}, sets, vn).all(); h = Ev(ht, {}, sets, vn).all()
            assert not l[0] and not h[0]
            assert abs(l[1].mid() - lo) < 1e-9 and abs(h[1].mid() - hi) < 1e-9, name
            xcols.append((name, l[1], h[1]))
        xrows = []
        for name, kind, rhs, co in rows:
            lower = name.endswith('~lo'); base = name[:-3] if lower else name
            fam = base.split('[')[0]
            dummies, lt, rel, rt = s.m.rows[fam]
            vals = [int(t) for t in base[len(fam) + 1:-1].split(',')] if '[' in base else []
            assert len(vals) == len(dummies), name
            env = dict(zip(dummies, vals))
            d = ladd(Ev(lt, env, sets, vn).all(), Ev(rt, env, sets, vn).all(), -1)       # lhs - rhs = lin + c
            lin, c = clean(d[0]), d[1]
            if rel == '=': k2, xr, xc = 'eq', -c, lin
            elif rel == '<=': k2, xr, xc = 'le', -c, lin
            else: k2, xr, xc = 'le', c, {k: -v for k, v in lin.items()}
            assert k2 == kind and (rel == '>=') == lower, name
            xco = {idx[k]: v for k, v in xc.items()}
            assert set(xco) == set(co), (name, sorted(set(xco) ^ set(co)))
            assert abs(xr.mid() - rhs) < 1e-9, (name, xr, rhs)
            for j, v in xco.items(): assert abs(v.mid() - co[j]) < 1e-9, (name, cols[j][0], v, co[j])
            xrows.append((name, kind, xr, xco))
        return xcols, xrows

# ---------------------------------------------------------------- output (realfp-lp-data 1 with intervals)
DIG = 16                                                   # decimals kept for interval endpoints
def down(x): return F((x.numerator * 10 ** DIG) // x.denominator, 10 ** DIG)
def up(x): return -down(-x)
def num(v):
    if v.exact(): return str(v.lo)                          # integer or reduced p/q: exact
    return '[%s,%s]' % (down(v.lo), up(v.hi))
def text(xcols, xrows):
    L = ['realfp-lp-data 1', 'vars %d' % len(xcols)]
    for j, (_, lo, hi) in enumerate(xcols):                 # box: outer bounds, plain numbers
        L.append('box %d %s %s' % (j, lo.lo if lo.exact() else down(lo.lo), hi.hi if hi.exact() else up(hi.hi)))
    for _, kind, rhs, co in xrows:
        L.append('row %s %s %s' % (kind, num(rhs), ' '.join('%d:%s' % (j, num(v)) for j, v in sorted(co.items()))))
    return '\n'.join(L) + '\n'

if __name__ == '__main__':
    import os, sys, time, lpgen
    out = sys.argv[1]; os.makedirs(out, exist_ok=True)
    model = os.path.join(out, 'graph_all.mod'); lpgen.make_model(model)
    ex = Exact(open(model).read())
    print('row families', len(ex.m.rows), 'variable families', len(ex.m.vars))
    arch = lpgen.read_archive()
    for a in sys.argv[2:]:
        h, faces = arch[int(a)]
        bb = lpgen.BB(h, faces); dat = os.path.join(out, h + '.dat'); open(dat, 'w').write(lpgen.ampl_of_bb(bb))
        cols, rows = lpgen.build(model, dat)
        t = time.time(); xc, xr = ex.instantiate(cols, rows); t1 = time.time() - t
        s = text(xc, xr); open(os.path.join(out, h + '.lp'), 'w').write(s)
        ni = sum(1 for r in xr for v in r[3].values() if not v.exact()) + sum(1 for r in xr if not r[2].exact())
        print(h, 'vars', len(xc), 'rows', len(xr), 'interval entries', ni, 'exact eval %.2fs' % t1, 'bytes', len(s))
