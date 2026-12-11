#!/usr/bin/env python3
"""sharp_gen.py NAME   ->  $KEPLER_WORK/sharp/NAME.lean   (reads $KEPLER_WORK/prep/NAME.lean)

Sharp records of prep.hl (equality attained at a corner p of the domain).  Same plan as Flyspeck's
azure/flyspeck-nat/sharp_ineqs.hl:
  * a small corner box B: f(x) <= f(p) by monotonicity, one coordinate at a time
    (HasDerivAt terms built here from Mathlib's rules; the sign of each partial derivative and the
    side conditions 0 < (sqrt argument / denominator) by interval_grid),
  * f(p) <= 0: an exact identity proved by hand (corner_NAME.lean),
  * the rest of the domain: interval_grid, one box per split variable.
The function is read from the record's Lean file and the preamble (not retyped)."""
import re, sys, os
R3 = os.environ.get('KEPLER_WORK') or os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'work')   # working directory
HERE = os.path.dirname(os.path.abspath(__file__))

# record -> ordered list (var, corner side, split point or None)
CFG = {
 'p_GRKIBMP_B_V2': [('x1', 'hi', '(799/100:ℝ)')],
 'p_OMKYNLT_3336871894': [('x1', 'lo', '(40401/10000:ℝ)'), ('x2', 'lo', '(40401/10000:ℝ)'), ('x3', 'lo', '(40401/10000:ℝ)')],
 'p_TSKAJXY_RIBCYXU_sharp': [('x%d' % i, 'lo', None) for i in range(1, 7)],
 'p_TSKAJXY_IYOUOBF_sharp_v2': [('x1', 'hi', '(799/100:ℝ)'), ('x2', 'lo', None), ('x3', 'lo', None),
                                ('x4', 'lo', '(4004001/1000000:ℝ)'), ('x5', 'lo', None), ('x6', 'lo', None)],
 'p_QZECFIC_wt0_corner': [('x4', 'lo', None), ('x5', 'lo', None), ('x6', 'lo', None)],
}
BUILTIN = {'Real.sqrt': 'Real.sqrt', 'sqrt': 'Real.sqrt', 'Real.arctan': 'Real.arctan', 'arctan': 'Real.arctan',
           'Real.arccos': 'Real.arccos', 'arccos': 'Real.arccos', 'RealFP.matan': 'RealFP.matan'}

# ---------------------------------------------------------------- parser (Lean arithmetic)
TOK = re.compile(r'\s*(?:(\d+(?:\.\d+)?)|([A-Za-z_][A-Za-z_0-9.\']*)|(π)|(\S))')
def tokenize(s):
    out, pos, s = [], 0, s.strip()
    while pos < len(s):
        m = TOK.match(s, pos); pos = m.end()
        if m.group(1): out.append(('num', m.group(1)))
        elif m.group(2): out.append(('id', m.group(2)))
        elif m.group(3): out.append(('id', 'π'))
        else: out.append(('op', m.group(4)))
    return out
class P:
    def __init__(s, toks): s.t = toks; s.i = 0
    def pk(s): return s.t[s.i] if s.i < len(s.t) else None
    def nx(s): t = s.t[s.i]; s.i += 1; return t
    def expr(s):
        a = s.term()
        while s.pk() in (('op', '+'), ('op', '-')):
            o = s.nx()[1]; b = s.term(); a = (o, a, b)
        return a
    def term(s):
        a = s.unary()
        while s.pk() in (('op', '*'), ('op', '/')):
            o = s.nx()[1]; b = s.unary(); a = (o, a, b)
        return a
    def unary(s):      # Lean: -a^n = -(a^n), -a*b = (-a)*b
        if s.pk() == ('op', '-'): s.nx(); return ('neg', s.unary())
        return s.power()
    def power(s):
        a = s.app()
        if s.pk() == ('op', '^'):
            s.nx(); n = s.nx(); assert n[0] == 'num', n; return ('^', a, int(n[1]))
        return a
    def atom_start(s):
        t = s.pk(); return t is not None and (t[0] in ('num', 'id') or t == ('op', '('))
    def atom(s):
        t = s.nx()
        if t[0] in ('num', 'id'): return t
        assert t == ('op', '('), t
        e = s.expr(); c = s.nx(); assert c == ('op', ')'), c; return e
    def app(s):
        t = s.pk()
        if t[0] == 'id':
            s.nx(); args = []
            while s.atom_start(): args.append(s.atom())
            return ('app', t[1], args) if args else t
        return s.atom()
def parse(text):
    p = P(tokenize(text)); e = p.expr(); assert p.pk() is None, (p.pk(), text[:80]); return e

def load_defs(src):
    defs = {}
    for m in re.finditer(r'noncomputable def (\w+)((?:\s*\([^)]*\))*)\s*:\s*ℝ\s*:=(.*?)(?=\n\s*\n|\nnoncomputable def|\ntheorem|\n/-|\nend FS)', src, re.S):
        ps = []
        for g in re.findall(r'\(([^:)]*):', m.group(2)): ps += g.split()
        defs[m.group(1)] = (ps, m.group(3))
    return defs

class Gen:
    def __init__(s, name):
        s.name = name
        s.src = open('%s/prep/%s.lean' % (R3, name), encoding='utf-8').read()
        s.defs = load_defs(s.src); s.parsed = {}; s.matan = []; s.used = []
        i = s.src.index('\n-- Flyspeck'); s.pre = s.src[:i]; rest = s.src[i:]
        m = re.search(r'theorem %s :(.*?)≤ 0 := by\n(.*)' % name, rest, re.S)
        head, s.tactic = m.group(1), m.group(2)
        j = head.rindex(',\n'); s.binders = s.parse_binders(head[:j]); s.stext = head[j+2:].strip()
        s.stmt = parse(s.stext)
        s.note = rest[:m.start()]
    def parse_binders(s, txt):
        out = []
        for part in re.split(r',\s*(?=∀)', txt.strip()):
            m = re.match(r'∀ (\w+) ∈ Set\.Icc (.*)$', part.strip()); v, r = m.group(1), m.group(2).strip()
            # two atoms
            def atom(r):
                if r[0] == '(':
                    d = 0
                    for k, ch in enumerate(r):
                        d += ch == '('; d -= ch == ')'
                        if d == 0: return r[:k+1], r[k+1:].strip()
                k = r.find(' '); k = len(r) if k < 0 else k
                return r[:k], r[k:].strip()
            lo, r = atom(r); hi, r = atom(r); assert r == '', r
            out.append([v, lo, hi])
        return out
    def body(s, f):
        if f not in s.parsed: s.parsed[f] = parse(s.defs[f][1])
        return s.parsed[f]
    def expand(s, e, env):
        k = e[0]
        if k == 'num': return e
        if k == 'id':
            n = e[1]
            if n in env: return env[n]
            if n == 'π' or (n in s.defs and not s.defs[n][0]): return ('const', n)
            raise ValueError(n)
        if k == 'app':
            f = e[1]; args = [s.expand(a, env) for a in e[2]]
            if f in BUILTIN:
                assert len(args) == 1
                if BUILTIN[f] == 'RealFP.matan':
                    if args[0] not in s.matan: s.matan.append(args[0])
                    q = ('Real.sqrt', args[0]); return ('/', ('Real.arctan', q), q)
                return (BUILTIN[f], args[0])
            ps = s.defs[f][0]; assert len(ps) == len(args), f
            if f not in s.used: s.used.append(f)
            return s.expand(s.body(f), dict(zip(ps, args)))
        if k == 'neg': return ('neg', s.expand(e[1], env))
        if k == '^': return ('^', s.expand(e[1], env), e[2])
        return (k, s.expand(e[1], env), s.expand(e[2], env))

def pr(e):
    k = e[0]
    if k in ('num', 'var', 'const'): return e[1]
    if k in BUILTIN.values(): return '(%s %s)' % (k, pr(e[1]))
    if k == 'neg': return '(-%s)' % pr(e[1])
    if k == '^': return '(%s ^ %d)' % (pr(e[1]), e[2])
    return '(%s %s %s)' % (pr(e[1]), k, pr(e[2]))
def pr0(e, env):     # unexpanded statement with values for some variables
    k = e[0]
    if k == 'num': return e[1]
    if k == 'id': return env.get(e[1], e[1])
    if k == 'app': return '(%s %s)' % (e[1], ' '.join(pr0(a, env) for a in e[2]))
    if k == 'neg': return '(-%s)' % pr0(e[1], env)
    if k == '^': return '(%s ^ %d)' % (pr0(e[1], env), e[2])
    return '(%s %s %s)' % (pr0(e[1], env), k, pr0(e[2], env))
def dep(e, v):
    if e[0] == 'var': return e[1] == v
    if e[0] in ('num', 'const'): return False
    return any(dep(a, v) for a in e[1:] if isinstance(a, tuple))

class Diff:
    """derivative in v at the point v: (text of the derivative, proof term of HasDerivAt (fun v => e) D v)"""
    def __init__(s, v, leaves=()): s.v = v; s.side = []; s.leaf = {id(l[0]): l[0] for l in leaves}; s.leafD = {}
    def d(s, e):
        D, p = s.d0(e)
        if id(e) in s.leaf: s.leafD[id(e)] = D
        return D, p
    def pos(s, a):
        sq = a[0] == 'Real.sqrt'          # 0 < sqrt e from 0 < e
        t = pr(a[1] if sq else a)
        if t not in s.side: s.side.append(t)
        h = '(hp%d %s h%s)' % (s.side.index(t), s.v, s.v)
        return ("(Real.sqrt_pos.mpr %s).ne'" % h) if sq else (h + ".ne'")
    def d0(s, e):
        v = s.v; k = e[0]
        if not dep(e, v): return '0', '(hasDerivAt_const %s %s)' % (v, pr(e))
        if k == 'var': return '1', "(hasDerivAt_id' %s)" % v
        if k == 'neg':
            D, p = s.d(e[1]); return '(-%s)' % D, '%s.fun_neg' % p
        if k == 'Real.sqrt':
            D, p = s.d(e[1]); return '(%s / (2 * %s))' % (D, pr(e)), '(%s.sqrt %s)' % (p, s.pos(e[1]))
        if k == 'Real.arctan':
            D, p = s.d(e[1]); return '(1 / (1 + %s ^ 2) * %s)' % (pr(e[1]), D), '%s.arctan' % p
        if k == '^':
            D, p = s.d(e[1]); n = e[2]; A = pr(e[1])
            assert n == 2
            Dt = '(2 * %s * %s)' % (A, D)
            return Dt, '(sh_pow2 %s)' % p
        a, b = e[1], e[2]; da, db = dep(a, v), dep(b, v); A, B = pr(a), pr(b)
        if k in '+-':
            if da and db:
                Da, pa = s.d(a); Db, pb = s.d(b)
                return '(%s %s %s)' % (Da, k, Db), '(%s.%s %s)' % (pa, 'fun_add' if k == '+' else 'fun_sub', pb)
            if da:
                Da, pa = s.d(a); return Da, '(%s.%s %s)' % (pa, 'add_const' if k == '+' else 'sub_const', B)
            Db, pb = s.d(b)
            if k == '+': return Db, '(%s.const_add %s)' % (pb, A)
            return '(-%s)' % Db, '(%s.const_sub %s)' % (pb, A)
        if k == '*':
            if da and db:
                Da, pa = s.d(a); Db, pb = s.d(b)
                return '(%s * %s + %s * %s)' % (Da, B, A, Db), '(%s.fun_mul %s)' % (pa, pb)
            if da:
                Da, pa = s.d(a); return '(%s * %s)' % (Da, B), '(%s.mul_const %s)' % (pa, B)
            Db, pb = s.d(b); return '(%s * %s)' % (A, Db), '(%s.const_mul %s)' % (pb, A)
        if k == '/':
            if not db:
                Da, pa = s.d(a); return '(%s / %s)' % (Da, B), '(%s.div_const %s)' % (pa, B)
            Da, pa = s.d(a); Db, pb = s.d(b)
            return '((%s * %s - %s * %s) / %s ^ 2)' % (Da, B, A, Db, B), '(%s.fun_div %s %s)' % (pa, pb, s.pos(b))
        raise ValueError(k)

# ---------------------------------------------------------------- numeric side (untrusted: only chooses the constants)
import math, random
from fractions import Fraction
def numval(t):
    t = t.replace('ℝ', '').replace(':', '').replace('(', '').replace(')', '').strip()
    return float(Fraction(t))
def numlit(e):
    if e[0] == 'num': return numval(e[1])
    if e[0] == 'neg' and e[1][0] == 'num': return -numval(e[1][1])
    return None
def hasvar(e):
    if e[0] == 'var': return True
    if e[0] in ('num', 'const'): return False
    return any(hasvar(a) for a in e[1:] if isinstance(a, tuple))
def leaves_of(e, v, m, out, ct=None, cv=1.0):
    """V = sum of m_k * leaf_k [* c_k] + (terms without v), through + - neg, multiplication/division by numerals,
    and at most one multiplication `X * c` by a constant expression c (text ct, value cv)"""
    if not dep(e, v): return
    k = e[0]
    if k == '+': leaves_of(e[1], v, m, out, ct, cv); leaves_of(e[2], v, m, out, ct, cv)
    elif k == '-': leaves_of(e[1], v, m, out, ct, cv); leaves_of(e[2], v, -m, out, ct, cv)
    elif k == 'neg': leaves_of(e[1], v, -m, out, ct, cv)
    elif k == '*' and numlit(e[2]) is not None: leaves_of(e[1], v, m * numlit(e[2]), out, ct, cv)
    elif k == '*' and numlit(e[1]) is not None: leaves_of(e[2], v, m * numlit(e[1]), out, ct, cv)
    elif k == '/' and numlit(e[2]) is not None: leaves_of(e[1], v, m / numlit(e[2]), out, ct, cv)
    elif k == '*' and ct is None and not hasvar(e[2]) and e[1][0] in '+-':
        leaves_of(e[1], v, m, out, pr(e[2]), ev(e[2], {}, v, CONSTV)[0])
    else: out.append((e, m, ct, cv))
def ev(e, env, v, C):
    """(value, derivative in v) in floating point"""
    k = e[0]
    if k == 'num': return numval(e[1]), 0.0
    if k == 'var': return env[e[1]], (1.0 if e[1] == v else 0.0)
    if k == 'const': return C[e[1]], 0.0
    if k == 'neg': a, da = ev(e[1], env, v, C); return -a, -da
    if k == 'Real.sqrt': a, da = ev(e[1], env, v, C); r = math.sqrt(a); return r, da / (2 * r)
    if k == 'Real.arctan': a, da = ev(e[1], env, v, C); return math.atan(a), da / (1 + a * a)
    if k == 'Real.arccos': a, da = ev(e[1], env, v, C); return math.acos(a), 0.0
    if k == '^': a, da = ev(e[1], env, v, C); n = e[2]; return a ** n, n * a ** (n - 1) * da
    a, da = ev(e[1], env, v, C); b, db = ev(e[2], env, v, C)
    if k == '+': return a + b, da + db
    if k == '-': return a - b, da - db
    if k == '*': return a * b, da * b + a * db
    if k == '/': return a / b, (da * b - a * db) / (b * b)
    raise ValueError(k)
def frac_text(x, digits=12):
    f = Fraction(x).limit_denominator(10 ** digits)
    return '(%d/%d)' % (f.numerator, f.denominator) if f >= 0 else '(-(%d/%d))' % (-f.numerator, f.denominator)

MONO = '''
theorem mono_lo {f D : ℝ → ℝ} {a b : ℝ} (h : ∀ t ∈ Set.Icc a b, HasDerivAt f (D t) t)
    (hD : ∀ t ∈ Set.Icc a b, D t ≤ 0) : ∀ x ∈ Set.Icc a b, f x ≤ f a := by
  intro x hx
  have hanti : AntitoneOn f (Set.Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · exact fun t ht => (h t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (h t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht; rw [(h t (interior_subset ht)).deriv]; exact hD t (interior_subset ht)
  exact hanti (Set.left_mem_Icc.mpr (hx.1.trans hx.2)) hx hx.1
theorem sh_pow2 {f : ℝ → ℝ} {f' x : ℝ} (h : HasDerivAt f f' x) : HasDerivAt (fun y => f y ^ 2) (2 * f x * f') x := by
  have := h.fun_pow 2
  simpa using this
theorem mono_hi {f D : ℝ → ℝ} {a b : ℝ} (h : ∀ t ∈ Set.Icc a b, HasDerivAt f (D t) t)
    (hD : ∀ t ∈ Set.Icc a b, 0 ≤ D t) : ∀ x ∈ Set.Icc a b, f x ≤ f b := by
  intro x hx
  have hmono : MonotoneOn f (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact fun t ht => (h t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (h t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht; rw [(h t (interior_subset ht)).deriv]; exact hD t (interior_subset ht)
  exact hmono hx (Set.right_mem_Icc.mpr (hx.1.trans hx.2)) hx.2
'''

def main(name):
    g = Gen(name); cfg = CFG[name]
    bd = {v: (lo, hi) for v, lo, hi in g.binders}
    assert [c[0] for c in cfg] == [b[0] for b in g.binders], (cfg, g.binders)
    cb, corner = {}, {}
    for v, side, sp in cfg:      # corner box
        lo, hi = bd[v]
        cb[v] = (lo, hi) if sp is None else ((lo, sp) if side == 'lo' else (sp, hi))
        corner[v] = lo if side == 'lo' else hi
    consts = [n for n, (ps, _) in g.defs.items() if not ps]
    global CONSTV
    CONSTV = {'π': math.pi}
    def cval(n):
        if n not in CONSTV: CONSTV[n] = cev(g.expand(g.body(n), {}))
        return CONSTV[n]
    def cev(e):
        if e[0] == 'const': return cval(e[1])
        if e[0] == 'num': return numval(e[1])
        if e[0] == 'neg': return -cev(e[1])
        if e[0] == 'Real.sqrt': return math.sqrt(cev(e[1]))
        if e[0] == 'Real.arccos': return math.acos(cev(e[1]))
        if e[0] == 'Real.arctan': return math.atan(cev(e[1]))
        if e[0] == '^': return cev(e[1]) ** e[2]
        a, b = cev(e[1]), cev(e[2])
        return a + b if e[0] == '+' else a - b if e[0] == '-' else a * b if e[0] == '*' else a / b
    for n in consts:
        try: cval(n)
        except Exception as ex: pass
    grid ='interval_grid (split := widest)'
    N = name[2:]
    out = [g.pre.replace('import RealFPGrid\n', 'import RealFPGrid\nimport RealFPMathlib.Front\nimport Mathlib.Analysis.Calculus.Deriv.MeanValue\n'
                         'import Mathlib.Analysis.SpecialFunctions.Sqrt\nimport Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv\n', 1)]
    out.append(MONO + open(os.path.join(HERE, 'sharp_common.lean'), encoding='utf-8').read())
    if CORNERS_ONLY:
        cst = pr0(g.stmt, corner); cpath = os.path.join(HERE, 'corner_%s.lean' % N)
        cproof = open(cpath, encoding='utf-8').read().rstrip() if os.path.exists(cpath) else '  sorry'
        return out[0] + out[1], 'theorem corner_%s : %s ≤ 0 := by\n%s\n' % (N, cst, cproof)
    out.append('/-! ## %s: generated by run3/sharp_gen.py -/\n' % name)
    vs = [c[0] for c in cfg]
    def icc(v, box): return '%s ∈ Set.Icc %s %s' % (v, box[v][0], box[v][1])
    # --- monotonicity steps
    for i, (v, side, sp) in enumerate(cfg):
        env_n = {u: corner[u] for u in vs[:i]}                       # named form
        env_x = {u: (('num', corner[u]) if u in vs[:i] else ('var', u)) for u in vs}
        g.matan = []; g.used = []
        V = g.expand(g.stmt, env_x)
        if not dep(V, v):
            out.append('-- %s does not occur after fixing %s\n' % (v, ', '.join(vs[:i]))); cfg[i] = (v, side, sp, False); continue
        cfg[i] = (v, side, sp, True)
        lv = []; leaves_of(V, v, 1.0, lv)
        df = Diff(v, lv); D, prf = df.d(V)
        later = vs[i+1:]
        # numeric range of each leaf derivative over the corner box (vertices and random points)
        free = [v] + later; rng = random.Random(1)
        pts = [[numval(cb[u][(j >> q) & 1]) for q, u in enumerate(free)] for j in range(2 ** len(free))]
        pts += [[rng.uniform(numval(cb[u][0]), numval(cb[u][1])) for u in free] for _ in range(300)]
        rngs = []
        for e, m, ct, cv in lv:
            ds = [cv * ev(e, dict(zip(free, p)), v, CONSTV)[1] for p in pts]
            rngs.append((min(ds), max(ds)))
        want_neg = side == 'lo'
        # bound m*D above (want_neg) or below
        ext = [(m * (hi if (m > 0) == want_neg else lo)) for (e, m, ct, cv), (lo, hi) in zip(lv, rngs)]
        S = sum(ext); assert (S < 0) if want_neg else (S > 0), ('derivative sign', name, v, S, ext)
        slack = abs(S) / (2 * len(lv))
        st = ''.join('∀ %s, ' % icc(u, cb) for u in later) + '∀ %s,\n    ' % icc(v, cb)
        env_c = dict(env_n); env_c[v] = corner[v]
        st += '%s ≤ %s' % (pr0(g.stmt, env_n), pr0(g.stmt, env_c))
        L = ['theorem s%d_%s : %s := by' % (i + 1, N, st)]
        if later: L.append('  intro ' + ' '.join('%s h%s' % (u, u) for u in later))
        for k, t in enumerate(df.side):
            L.append('  have hp%d : ∀ %s, 0 < %s := by\n    intro %s h%s\n    have h : (-%s) < 0 := by\n      try simp only [%s]\n      %s\n    exact neg_lt_zero.mp h' % (k, icc(v, cb), t, v, v, t, ', '.join(consts), grid))
        # one bound per leaf derivative; the total is a linear combination of them
        seen = {}; tot = Fraction(0)
        cts = []
        for (e, m, ct, cv), (lo, hi) in zip(lv, rngs):
            Dk = df.leafD[id(e)]
            if ct is not None:
                Dk = '(%s * %s)' % (Dk, ct)
                if ct not in cts: cts.append(ct)
            upper = (m > 0) == want_neg
            c = Fraction((hi if upper else lo) + (1 if upper else -1) * slack / abs(m)).limit_denominator(10 ** 12)
            tot += Fraction(m).limit_denominator(10 ** 12) * c
            if Dk in seen: continue
            k = len(seen); seen[Dk] = k; ct = frac_text(c)
            if not re.search(r'[a-zA-Zπ]', Dk): continue          # a numeral: nothing to bound
            if upper:
                L.append('  have hd%d : ∀ %s, %s < %s := by\n    intro %s h%s\n    have h : (%s - %s) < 0 := by\n      try simp only [%s]\n      %s\n    exact sub_neg.mp h' % (k, icc(v, cb), Dk, ct, v, v, Dk, ct, ', '.join(consts), grid))
            else:
                L.append('  have hd%d : ∀ %s, %s < %s := by\n    intro %s h%s\n    have h : (%s - %s) < 0 := by\n      try simp only [%s]\n      %s\n    exact sub_neg.mp h' % (k, icc(v, cb), ct, Dk, v, v, ct, Dk, ', '.join(consts), grid))
        assert (tot < 0) if want_neg else (tot > 0), tot
        hl = ['  have hD : ∀ %s, %s := by\n    intro %s h%s' % (icc(v, cb), ('%s < 0' % D) if want_neg else ('0 < %s' % D), v, v)]
        gen = sorted([(Dk, k) for Dk, k in seen.items() if re.search(r'[a-zA-Zπ]', Dk)], key=lambda t: -len(t[0]))
        for Dk, k in gen: hl.append('    have h%d := hd%d %s h%s' % (k, k, v, v))
        for Dk, k in gen:
            inner = Dk
            for ct in cts:
                if Dk.endswith(' * %s)' % ct): inner = Dk[1:-len(' * %s)' % ct)]
            if len(inner) > 12: hl.append('    generalize %s = d%d at h%d ⊢' % (inner, k, k))
        for q, ct in enumerate(cts):
            hl.append('    generalize %s = k%d at %s ⊢' % (ct, q, ' '.join('h%d' % k for Dk, k in gen if Dk.endswith(' * %s)' % ct))))
        hl.append('    linarith [h%s.1, h%s.2]' % (v, v))
        L.append('\n'.join(hl))
        L.append('  have hder : ∀ %s, HasDerivAt (fun %s => %s) %s %s := by\n    intro %s h%s\n    exact %s' % (icc(v, cb), v, pr(V), D, v, v, v, prf))
        mono = '%s hder (fun t ht => (hD t ht).le) %s h%s' % ('mono_lo' if side == 'lo' else 'mono_hi', v, v)
        if g.matan:      # the named function equals the arctan form where the matan arguments are positive
            for k, X in enumerate(g.matan):
                L.append('  have hm%d : ∀ %s, 0 < %s := by\n    intro %s h%s\n    have h : (-%s) < 0 := by\n      try simp only [%s]\n      %s\n    exact neg_lt_zero.mp h' % (k, icc(v, cb), pr(X), v, v, pr(X), ', '.join(consts), grid))
            lem = g.used + ['RealFP.matan_of_pos (hm%d %s h%s)' % (k, v, v) for k in range(len(g.matan))]
            L.append('  have key : ∀ %s, %s = %s := by\n    intro %s h%s\n    simp only [%s]' % (icc(v, cb), pr0(g.stmt, env_n), pr(V), v, v, ', '.join(lem)))
            L.append('  intro %s h%s' % (v, v))
            L.append('  have hc : %s ∈ Set.Icc %s %s := Set.%s_mem_Icc.mpr (h%s.1.trans h%s.2)' % (corner[v], cb[v][0], cb[v][1], 'left' if side == 'lo' else 'right', v, v))
            L.append('  rw [key %s h%s, key %s hc]' % (v, v, corner[v]))
            L.append('  exact ' + mono)
        else:
            L.append('  intro %s h%s' % (v, v))
            L.append('  exact ' + mono)
        out.append('\n'.join(L) + '\n')
    # --- corner value
    cpath = os.path.join(HERE, 'corner_%s.lean' % N)
    cst = pr0(g.stmt, corner)
    cproof = open(cpath, encoding='utf-8').read().rstrip() if os.path.exists(cpath) else '  sorry'
    out.append('theorem corner_%s : %s ≤ 0 := by\n%s\n' % (N, cst, cproof))
    # --- corner box
    L = ['theorem cbox_%s : %s\n    %s ≤ 0 := by' % (N, ''.join('∀ %s, ' % icc(u, cb) for u in vs), g.stext)]
    L.append('  intro ' + ' '.join('%s h%s' % (u, u) for u in vs))
    hs = []
    for i, (v, side, sp, used) in enumerate(cfg):
        if not used: continue
        L.append('  have s%d := s%d_%s %s' % (i + 1, i + 1, N, ' '.join('%s h%s' % (u, u) for u in vs[i+1:] + [v]))); hs.append('s%d' % (i + 1))
    L.append('  have c := corner_%s' % N)
    L.append('  linarith [%s]' % ', '.join(hs + ['c']))
    out.append('\n'.join(L) + '\n')
    # --- the rest of the domain
    splits = [(v, side, sp) for v, side, sp, _ in cfg if sp is not None]
    for v, side, sp in splits:
        box = dict(bd); box[v] = (sp, bd[v][1]) if side == 'lo' else (bd[v][0], sp)
        out.append('theorem out_%s_%s : %s\n    %s ≤ 0 := by\n%s' % (v, N, ''.join('∀ %s, ' % icc(u, box) for u in vs), g.stext, g.tactic.rstrip() + '\n'))
    # --- assembly
    L = [g.note.strip(), 'theorem %s : %s\n    %s ≤ 0 := by' % (name, ''.join('∀ %s, ' % icc(u, bd) for u in vs), g.stext)]
    L.append('  intro ' + ' '.join('%s h%s' % (u, u) for u in vs))
    def asm(k, ind, mem):
        if k == len(splits):
            L.append('%sexact cbox_%s %s' % (ind, N, ' '.join('%s %s' % (u, mem.get(u, 'h' + u)) for u in vs))); return
        v, side, sp = splits[k]
        if side == 'lo':
            L.append('%srcases le_total %s %s with h | h' % (ind, v, sp)); inn, outm = '⟨h%s.1, h⟩' % v, '⟨h, h%s.2⟩' % v
        else:
            L.append('%srcases le_total %s %s with h | h' % (ind, sp, v)); inn, outm = '⟨h, h%s.2⟩' % v, '⟨h%s.1, h⟩' % v
        L.append('%s· have hc%s : %s := %s' % (ind, v, icc(v, cb), inn))
        m2 = dict(mem); m2[v] = 'hc' + v
        asm(k + 1, ind + '  ', m2)
        L.append('%s· exact out_%s_%s %s' % (ind, v, N, ' '.join('%s %s' % (u, outm if u == v else 'h' + u) for u in vs)))
    asm(0, '  ', {})
    out.append('\n'.join(L) + '\n')
    os.makedirs('%s/sharp' % R3, exist_ok=True)
    open('%s/sharp/%s.lean' % (R3, name), 'w', encoding='utf-8').write('\n'.join(out))
    print(name, 'steps', len(cfg), 'bytes', sum(len(x) for x in out))

CORNERS_ONLY = False
if __name__ == '__main__':
    if sys.argv[1] == 'corners':
        CORNERS_ONLY = True; parts = [main(n) for n in sys.argv[2:]]
        open('%s/sharp/corners.lean' % R3, 'w', encoding='utf-8').write(parts[0][0] + '\n' + '\n'.join(p[1] for p in parts))
    else:
        main(sys.argv[1])
