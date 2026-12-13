#!/usr/bin/env python3
"""mk_nonlinear.py FLYSPECK OUTDIR

Translate Flyspeck's nonlinear inequalities to Lean.

Reads, in FLYSPECK/text_formalization: nonlinear/ineq.hl, nonlinear/main_estimate_ineq.hl,
nonlinear/ineqdata3q1h.hl (the records), general/sphere.hl, nonlinear/nonlin_def.hl,
leg/cayleyR_def.hl, leg/collect_geom.hl (the definitions), nonlinear/prep.hl (for a cross-check).

Writes OUTDIR/Functions.lean (the definitions that the records use, translated term by term),
OUTDIR/Records.lean (one proposition per record, and the statement of
`the_nonlinear_inequalities`) and OUTDIR/records.json (index).

There is no HOL Light here: the OCaml code of ineq.hl that builds records from templates and tables
is reimplemented below (`generated_records`).  The HOL Light source of every definition and record
is copied into the Lean files as a comment, for comparison.
"""
import json, os, re, sys
from fractions import Fraction

# ---------------------------------------------------------------------------------------------
# HOL Light terms: lexer and parser for the subset used by the definitions and records
# ---------------------------------------------------------------------------------------------

TOK = re.compile(r"""\s*(
    \#\d+(?:\.\d+)? | &\d+(?:\.\d+)? | \d+(?:\.\d+)? |
    [A-Za-z_][A-Za-z_0-9']* |
    ==> | <=> | \\/ | /\\ | <= | >= | -- | -> |
    [-+*/()<>=,;\[\]~!?.\\:&\#] )""", re.X)

def tokenize(s):
    s = re.sub(r'//[^\n]*', '', s)          # HOL Light drops `//` comments in quotations
    out, i = [], 0
    s = s.strip()
    while i < len(s):
        m = TOK.match(s, i)
        if not m:
            raise ValueError('lex error at: ' + s[i:i + 30])
        out.append(m.group(1)); i = m.end()
    return out

KEYWORDS = {'let', 'in', 'if', 'then', 'else', 'pow'}
BINDERS = {'!', '?', '\\', 'let', 'if'}

class Parser:
    def __init__(self, toks): self.t = toks; self.i = 0
    def pk(self, k=0): return self.t[self.i + k] if self.i + k < len(self.t) else None
    def nx(self): self.i += 1; return self.t[self.i - 1]
    def ex(self, x):
        if self.pk() != x:
            raise ValueError('expected %r, got %r near %s' % (x, self.pk(), ' '.join(self.t[max(0, self.i - 6):self.i + 4])))
        self.i += 1
    def done(self): return self.i >= len(self.t)

    def skip_type(self):
        """after ':' inside parentheses: skip the type up to the closing parenthesis"""
        depth = 0
        while True:
            t = self.pk()
            if t is None: raise ValueError('type')
            if t == '(': depth += 1
            elif t == ')':
                if depth == 0: return
                depth -= 1
            self.i += 1

    def bvar(self):
        if self.pk() == '(':
            self.nx(); v = self.nx()
            if self.pk() == ':': self.nx(); self.skip_type()
            self.ex(')'); return v
        return self.nx()

    def term(self):
        t = self.pk()
        if t in ('!', '?'):
            self.nx(); vs = []
            while self.pk() != '.': vs.append(self.bvar())
            self.ex('.')
            return ('forall' if t == '!' else 'exists', vs, self.term())
        if t == '\\':
            self.nx(); vs = []
            while self.pk() != '.': vs.append(self.bvar())
            self.ex('.')
            return ('lam', vs, self.term())
        if t == 'let':
            self.nx()
            if self.pk() == '(':
                self.nx(); pat = [self.nx()]
                while self.pk() == ',': self.nx(); pat.append(self.nx())
                self.ex(')')
            else:
                pat = [self.nx()]
                while self.pk() == ',': self.nx(); pat.append(self.nx())
            self.ex('='); e = self.term(); self.ex('in')
            return ('let', pat, e, self.term())
        if t == 'if':
            self.nx(); c = self.term(); self.ex('then'); a = self.term(); self.ex('else')
            return ('if', c, a, self.term())
        return self.imp()

    def operand(self, f):
        return self.term() if self.pk() in BINDERS else f()

    def imp(self):
        a = self.disj()
        if self.pk() == '==>': self.nx(); return ('bin', '==>', a, self.operand(self.imp))
        return a
    def disj(self):
        a = self.conj()
        if self.pk() == '\\/': self.nx(); return ('bin', '\\/', a, self.operand(self.disj))
        return a
    def conj(self):
        a = self.neg()
        if self.pk() == '/\\': self.nx(); return ('bin', '/\\', a, self.operand(self.conj))
        return a
    def neg(self):
        if self.pk() == '~': self.nx(); return ('not', self.neg())
        return self.cmp()
    def cmp(self):
        a = self.sum()
        if self.pk() in ('<', '<=', '>', '>=', '='):
            op = self.nx(); return ('bin', op, a, self.operand(self.sum))
        return a
    def sum(self):
        a = self.prod()
        while self.pk() in ('+', '-'):
            op = self.nx(); a = ('bin', op, a, self.operand(self.prod))
        return a
    def prod(self):
        a = self.pw()
        while self.pk() in ('*', '/'):
            op = self.nx(); a = ('bin', op, a, self.operand(self.pw))
        return a
    def pw(self):
        a = self.unary()
        if self.pk() == 'pow': self.nx(); return ('pow', a, self.pw())
        return a
    def unary(self):
        # a prefix operator binds tighter than every infix operator
        if self.pk() in ('--', '-'): self.nx(); return ('neg', self.unary())
        return self.app()
    def atom_start(self):
        t = self.pk()
        if t is None or t in KEYWORDS: return False
        return t in ('(', '[', '&') or t[0] in '#&' or t[0].isdigit() or re.match(r'[A-Za-z_]', t) is not None
    def app(self):
        f = self.atom(); args = []
        while self.atom_start(): args.append(self.atom())
        return ('app', f, args) if args else f
    def atom(self):
        t = self.nx()
        if t == '(':
            a = self.term()
            if self.pk() == ':': self.nx(); self.skip_type()
            if self.pk() == ',':
                xs = [a]
                while self.pk() == ',': self.nx(); xs.append(self.term())
                a = ('tuple', xs)
            self.ex(')'); return a
        if t == '[':
            xs = []
            while self.pk() != ']':
                e = [self.term()]
                while self.pk() == ',': self.nx(); e.append(self.term())
                xs.append(e[0] if len(e) == 1 else ('tuple', e))
                if self.pk() == ';': self.nx()
            self.ex(']'); return ('list', xs)
        if t == '&': return ('cast', self.atom())
        if t[0] == '#': return ('num', Fraction(t[1:]), 'real')
        if t[0] == '&': return ('num', Fraction(t[1:]), 'real')
        if t[0].isdigit(): return ('num', Fraction(t), 'nat')
        if not re.match(r'[A-Za-z_]', t): raise ValueError('unexpected token %r near %s' % (t, ' '.join(self.t[max(0, self.i - 6):self.i + 4])))
        return ('var', t)

def parse(s):
    p = Parser(tokenize(s)); a = p.term()
    if not p.done(): raise ValueError('trailing tokens: ' + ' '.join(p.t[p.i:p.i + 8]))
    return a

def subst(a, env):
    """capture is not an issue here: the substituted terms are closed or use the record variables"""
    k = a[0]
    if k == 'var': return env.get(a[1], a)
    if k == 'num': return a
    if k == 'app': return mkapp(subst(a[1], env), [subst(x, env) for x in a[2]])
    if k == 'bin': return ('bin', a[1], subst(a[2], env), subst(a[3], env))
    if k in ('neg', 'not', 'cast'): return (k, subst(a[1], env))
    if k == 'pow': return ('pow', subst(a[1], env), subst(a[2], env))
    if k in ('tuple', 'list'): return (k, [subst(x, env) for x in a[1]])
    if k == 'if': return ('if', subst(a[1], env), subst(a[2], env), subst(a[3], env))
    if k in ('lam', 'forall', 'exists'):
        e2 = {v: t for v, t in env.items() if v not in a[1]}
        return (k, a[1], subst(a[2], e2))
    if k == 'let':
        e2 = {v: t for v, t in env.items() if v not in a[1]}
        return ('let', a[1], subst(a[2], env), subst(a[3], e2))
    raise ValueError(k)

def mkapp(f, args):
    if not args: return f
    if f[0] == 'app': return ('app', f[1], f[2] + args)
    if f[0] == 'lam':                      # beta reduction
        n = min(len(f[1]), len(args))
        body = subst(f[2], dict(zip(f[1][:n], args[:n])))
        if n < len(f[1]): return ('lam', f[1][n:], body)
        return mkapp(body, args[n:])
    return ('app', f, args)

def elim_let(a):
    """`let v = e in b` is b with e for v; `let (v1,..) = (e1,..) in b` likewise"""
    k = a[0]
    if k in ('var', 'num'): return a
    if k == 'app': return mkapp(elim_let(a[1]), [elim_let(x) for x in a[2]])
    if k == 'bin': return ('bin', a[1], elim_let(a[2]), elim_let(a[3]))
    if k in ('neg', 'not', 'cast'): return (k, elim_let(a[1]))
    if k == 'pow': return ('pow', elim_let(a[1]), elim_let(a[2]))
    if k in ('tuple', 'list'): return (k, [elim_let(x) for x in a[1]])
    if k == 'if': return ('if', elim_let(a[1]), elim_let(a[2]), elim_let(a[3]))
    if k in ('lam', 'forall', 'exists'): return (k, a[1], elim_let(a[2]))
    if k == 'let':
        e = elim_let(a[2]); b = elim_let(a[3])
        if len(a[1]) == 1: return subst(b, {a[1][0]: e})
        if e[0] == 'tuple' and len(e[1]) == len(a[1]): return subst(b, dict(zip(a[1], e[1])))
        raise ValueError('let with a tuple pattern and a non-tuple value')
    raise ValueError(k)

def idents(a, bound=frozenset()):
    """free identifiers"""
    k = a[0]
    if k == 'var': return set() if a[1] in bound else {a[1]}
    if k == 'num': return set()
    if k == 'app': return idents(a[1], bound).union(*[idents(x, bound) for x in a[2]])
    if k == 'bin': return idents(a[2], bound) | idents(a[3], bound)
    if k in ('neg', 'not', 'cast'): return idents(a[1], bound)
    if k == 'pow': return idents(a[1], bound) | idents(a[2], bound)
    if k in ('tuple', 'list'): return set().union(*[idents(x, bound) for x in a[1]]) if a[1] else set()
    if k == 'if': return idents(a[1], bound) | idents(a[2], bound) | idents(a[3], bound)
    if k in ('lam', 'forall', 'exists'): return idents(a[2], bound | set(a[1]))
    if k == 'let': return idents(a[2], bound) | idents(a[3], bound | set(a[1]))
    raise ValueError(k)

# ---------------------------------------------------------------------------------------------
# Lean output
# ---------------------------------------------------------------------------------------------

BUILTIN = {'pi': 'Real.pi', 'sqrt': 'hsqrt', 'atn': 'Real.arctan', 'acs': 'Real.arccos', 'asn': 'Real.arcsin',
           'cos': 'Real.cos', 'sin': 'Real.sin', 'log': 'Real.log', 'FST': 'Prod.fst', 'SND': 'Prod.snd',
           'F': 'False', 'T': 'True', 'abs': 'abs'}
OPS = {'+': '+', '-': '-', '*': '*', '/': '/', '<': '<', '<=': '≤', '>': '>', '>=': '≥', '=': '=',
       '/\\': '∧', '\\/': '∨', '==>': '→'}

def frac(q):
    return '%d' % q.numerator if q.denominator == 1 else '%d/%d' % (q.numerator, q.denominator)

def lean(a):
    k = a[0]
    if k == 'num':
        return '(%s : ℝ)' % frac(a[1]) if a[2] == 'real' else frac(a[1])
    if k == 'var': return BUILTIN.get(a[1], a[1])
    if k == 'cast':
        if a[1][0] == 'num': return '(%s : ℝ)' % frac(a[1][1])
        return '((%s : ℕ) : ℝ)' % lean(a[1])
    if k == 'neg': return '(-%s)' % lean(a[1])
    if k == 'not': return '(¬ %s)' % lean(a[1])
    if k == 'pow': return '(%s ^ %s)' % (lean(a[1]), lean(a[2]))
    if k == 'bin': return '(%s %s %s)' % (lean(a[2]), OPS[a[1]], lean(a[3]))
    if k == 'app': return '(%s %s)' % (lean(a[1]), ' '.join(lean(x) for x in a[2]))
    if k == 'tuple': return '(%s)' % ', '.join(lean(x) for x in a[1])
    if k == 'list': return '[%s]' % ', '.join(lean(x) for x in a[1])
    if k == 'if': return '(if %s then %s else %s)' % (lean(a[1]), lean(a[2]), lean(a[3]))
    if k == 'lam': return '(fun %s : ℝ => %s)' % (' '.join(a[1]), lean(a[2]))
    if k == 'forall': return '(∀ %s : ℝ, %s)' % (' '.join(a[1]), lean(a[2]))
    raise ValueError(k)

def wrap(s, width=100, indent='    '):
    out, line = [], ''
    for w in s.split(' '):
        if line and len(line) + 1 + len(w) > width:
            out.append(line); line = indent + w
        else:
            line = w if not line else line + ' ' + w
    out.append(line)
    return '\n'.join(out)

def comment(src):
    src = re.sub(r'[ \t]+', ' ', src.strip())
    src = re.sub(r'\n\s*', '\n   ', src)
    return '/- HOL Light:\n   ' + src.replace('-/', '- /') + ' -/\n'

# ---------------------------------------------------------------------------------------------
# Definitions
# ---------------------------------------------------------------------------------------------

F6 = 'F6'
R1 = 'ℝ → ℝ'
# types of the parameters that are not real numbers
PARAM = {
    'y_of_x': {'fx': F6}, 'rotate2': {'f': F6}, 'rotate3': {'f': F6}, 'rotate4': {'f': F6},
    'rotate5': {'f': F6}, 'rotate6': {'f': F6}, 'node2_y': {'f': F6}, 'node3_y': {'f': F6},
    'vol4f': {'f': R1}, 'gamma4f': {'f': R1}, 'gamma4fgcy': {'f': R1}, 'vol3f': {'f': R1},
    'gamma3f': {'f': R1}, 'vol2f': {'f': R1}, 'gamma23f': {'f': R1, 'w1': 'ℕ', 'w2': 'ℕ'},
    'compose6': {'f': F6, 'p1': F6, 'p2': F6, 'p3': F6, 'p4': F6, 'p5': F6, 'p6': F6},
    'scale6': {'f': F6}, 'scalar6': {'f': F6}, 'add6': {'f': F6, 'g': F6}, 'sub6': {'f': F6, 'g': F6},
    'mul6': {'f': F6, 'g': F6}, 'div6': {'f': F6, 'g': F6},
    'promote3_to_6': {'f': 'ℝ → ℝ → ℝ → ℝ'}, 'promote1_to_6': {'f': R1},
    'mk_126': {'f': F6}, 'mk_456': {'f': F6}, 'mk_135': {'f': F6},
    'rotate234': {'f': F6}, 'rotate126': {'f': F6}, 'rotate345': {'f': F6},
    'tame_table_d': {'r': 'ℕ', 's': 'ℕ'},
}
# return types that Lean cannot infer
RET = {'critical_edge_y': 'Prop'}
# written by hand in Basic.lean (not translated), with the names they depend on
MANUAL = {'ineq': [], 'atn2': [], 'uni': [], 'quadratic_root_plus': [], 'abc_of_quadratic': [],
          'pathL': [], 'pathR': []}
# written by hand here, because the HOL definition uses the choice operator
HMINUS = ('''/- HOL Light:
   hminus = @x. #1.2 <= x /\\ x < #1.3 /\\ marchal_quartic x = lmfun x -/
noncomputable def hminus : ℝ :=
  Classical.epsilon (fun x : ℝ => (12/10 : ℝ) ≤ x ∧ x < (13/10 : ℝ) ∧ marchal_quartic x = lmfun x)
''', ['marchal_quartic', 'lmfun'])

def read(path):
    s = open(path, encoding='latin-1').read()
    return re.sub(r'\(\*.*?\*\)', '', s, flags=re.S)

def split_def(toks):
    """tokens of `[!vars.] name params = body` -> (name, params, body tokens)"""
    i = 0
    if toks[0] == '!':
        i = toks.index('.') + 1
    while toks[i] == '(' and toks[i + 1] != ')' and re.match(r'[A-Za-z_]', toks[i + 1]) and toks[i + 2] == ':':
        break
    p = Parser(toks); p.i = i
    name = p.bvar(); params = []
    while p.pk() != '=':
        if p.pk() == '(' and p.pk(2) == ',': raise ValueError('tuple pattern')
        params.append(p.bvar())
    p.ex('=')
    return name, params, toks[p.i:]

def collect_defs(files):
    defs = {}
    for f in files:
        s = read(f)
        for m in re.finditer(r"(?:new_definition'?|define_dart|define)\s*\(?\s*`([^`]*)`", s):
            src = m.group(1)
            try:
                toks = tokenize(src)
                name, params, body = split_def(toks)
            except Exception as e:
                continue
            if name in defs or name in MANUAL or name == 'hminus': continue
            defs[name] = (src, params, body, os.path.basename(f))
    return defs

def lean_def(name, src, params, body_toks):
    p = Parser(body_toks); body = p.term()
    if not p.done(): raise ValueError('trailing tokens in ' + name)
    body = elim_let(body)
    ty = PARAM.get(name, {})
    binders = ' '.join('(%s : %s)' % (v, ty.get(v, 'ℝ')) for v in params)
    ret = ' : ' + RET[name] if name in RET else ''
    head = 'noncomputable def %s%s%s :=' % (name, ' ' + binders if binders else '', ret)
    return comment(src) + head + '\n  ' + wrap(lean(body)) + '\n', idents(body, frozenset(params))

# ---------------------------------------------------------------------------------------------
# Records
# ---------------------------------------------------------------------------------------------

def parse_tags(t):
    tags = set()
    for m in re.finditer(r'Flypaper\s*\[([^\]]*)\]', t):
        for s in re.findall(r'"([^"]*)"', m.group(1)): tags.add('Flypaper:' + s)
    t2 = re.sub(r'"[^"]*"', '', t).strip()
    if t2.startswith('['): t2 = t2[1:]
    t2 = re.sub(r'\[[^\]]*\]', '', t2)                     # arguments of Flypaper, Derived, Split
    for w in re.findall(r'[A-Z][A-Za-z_0-9]*', t2): tags.add(w)
    return tags

def literal_records(path):
    """records written out in the file: (added?, idv, term source, tags, position)"""
    s = read(path); out = []
    s = re.sub(r'doc\s*=\s*"(?:[^"\\]|\\.)*"\s*;?', '', s)      # doc strings may contain braces
    named = {}
    for m in re.finditer(r'\{[^{}]*\}', s, re.S):
        body = m.group(0)
        mi = re.search(r'idv\s*=\s*"([^"]*)"', body)
        mt = re.search(r'ineq\s*=\s*\(?\s*(?:Sphere\.)?(?:all_forall)?\s*`([^`]*)`', body, re.S)
        mg = re.search(r'tags\s*=\s*(.*?)(?:;\s*(?:ineq|idv|doc)\s*=|\}\s*$)', body, re.S)
        if not (mi and mt): continue
        before = s[max(0, m.start() - 60):m.start()]
        tags = parse_tags(mg.group(1)) if mg else set()
        if re.search(r'\badd\s*\(?\s*$', before): added = True
        elif re.search(r'\bskip\s*\(?\s*$', before): added = False
        else:
            ml = re.search(r'let\s+(\w+)\s*=\s*$', before)
            if ml: named[ml.group(1)] = len(out)
            added = False
        out.append([added, mi.group(1), mt.group(1), tags, m.start()])
    for name, k in named.items():
        if re.search(r'\badd\s+%s\s*;;' % re.escape(name), s): out[k][0] = True
    return [tuple(r) for r in out], s

def tpl(src, args):
    """mk_tplate: apply a lambda term to arguments and beta reduce"""
    t = parse(src)
    return mkapp(t, [parse(a) if isinstance(a, str) else a for a in args])

def get_backquote(s, name):
    m = re.search(r'let\s+%s\s*=\s*`([^`]*)`' % re.escape(name), s)
    return m.group(1)

def simp_false(a):
    """REWRITE_CONV[] on the hex template: `a \\/ F` is `a`"""
    if a[0] == 'forall': return ('forall', a[1], simp_false(a[2]))
    if a[0] == 'app': return ('app', a[1], [simp_false(x) for x in a[2]])
    if a[0] == 'bin' and a[1] == '\\/':
        l, r = simp_false(a[2]), simp_false(a[3])
        if l == ('var', 'F'): return r
        if r == ('var', 'F'): return l
        return ('bin', '\\/', l, r)
    return a

def generated_records(ineq_src, main_src, data_src):
    """the records that the OCaml code builds; each (idv, term, tags, HOL description)"""
    recs = []
    OX = {'Flypaper:OXLZLEZ', 'Marchal'}
    # --- ZTGIJCF4 (make_F4)
    tF4 = get_backquote(ineq_src, 'template_F4')
    xs = ['&2', '&2 * hminus', 'sqrt8']
    for i3 in range(2):
        for i4 in range(2):
            for i5 in range(2):
                for i6 in range(2):
                    w = 1 + sum(1 for i in (i3, i4, i5, i6) if i == 1)
                    m = '1' if (w == 2 and i4 == 1) else '0'
                    args = [xs[i3], xs[i3 + 1], xs[i4], xs[i4 + 1], xs[i5], xs[i5 + 1], xs[i6], xs[i6 + 1], str(w), m]
                    recs.append(('ZTGIJCF4 %d %d %d %d 1821661595' % (i3, i4, i5, i6), tpl(tF4, args), OX,
                                 'mk_tplate template_F4 [%s]' % '; '.join(args)))
    # --- QITNPEA1 (mk_QITNPEA1)
    m = re.search(r'let\s+mk_QITNPEA1\s+i3\s+i4\s*=\s*let\s+template\s*=\s*`([^`]*)`', ineq_src)
    tQ = m.group(1)
    xs = ['&2', '&2 * hminus', '&2 * hplus', 'sqrt8']
    for i3 in (1, 2):
        for i4 in (0, 1, 2):
            w = 1 + (1 if i3 == 1 else 0) + (1 if i4 == 1 else 0)
            args = [xs[i3], xs[i3 + 1], xs[i4], xs[i4 + 1], str(w)]
            recs.append(('QITNPEA1 %d %d 9063653052 A' % (i3, i4), tpl(tQ, args), OX,
                         'mk_tplate template [%s]' % '; '.join(args)))
    # --- OXLZLEZ 6346351218 (add3q1h, Ineqdata3q1h)
    tA = get_backquote(data_src, 'template'); tB = get_backquote(data_src, 'templateB')
    m = re.search(r'let raw_nonlindatah\s*=\s*(\[.*?\])\s*;;', data_src, re.S)
    raw = m.group(1)
    raw = re.sub(r'`([^`]*)`', lambda mm: '"%s"' % mm.group(1).strip(), raw).replace(';', ',')
    raw = re.sub(r',\s*\]', ']', raw)
    data = json.loads(raw)
    def dec(t): return Fraction(t.replace('--', '-').replace('#', '').replace(' ', ''))
    y1dom = ['&2 * h0,&2 * hplus', '&2 * h0,&2 * hplus', '&2 * hminus,&2 * h0', '&2 * hminus,&2 * h0']
    y4dom = ['&2 * hminus,&2 * h0', '&2 * h0,&2 * hplus', '&2 * hminus,&2 * h0', '&2 * h0,&2 * hplus']
    def mkpath(r, path):
        for x in path: r = '%s (%s)' % ('pathL' if x == 0 else 'pathR', r)
        return r
    for r, d in enumerate(data):
        assert len(d) == 11
        caseno = int(dec(d[0][0])); lin = d[1]; assert len(lin) == 14
        a = lin[1]
        coef = [(a, lin[2], lin[3], lin[4]), (a, lin[5], lin[6], lin[7]), (a, lin[8], lin[9], lin[10]), (a, lin[11], lin[12], lin[13])]
        br = [[int(dec(x)) for x in d[k]] for k in range(2, 7)]
        y1d = '(%s)' % y1dom[caseno - 1]; yd = '(&2, &2 * hminus)'
        for case in range(5):
            idv = 'OXLZLEZ 6346351218 %d %d' % (case, r)
            if case == 0:
                args = [a] + [c[1] for c in coef] + [c[2] for c in coef] + [c[3] for c in coef] + [mkpath(y1d, br[0])]
                t = tpl(tB, args); desc = 'mk_tplate templateB [%s]' % '; '.join(args)
            else:
                half = (case == 1)
                y4d = '(%s)' % y4dom[caseno - 1] if half else yd
                w = 2 if half else 1
                ys = [mkpath(y1d, br[0]), yd, yd, mkpath(y4d, br[case]), yd, yd]
                args = ys + list(coef[case - 1]) + [str(w), str(w - 1)]
                t = tpl(tA, args); desc = 'mk_tplate template [%s]' % '; '.join(args)
            recs.append((idv, t, OX, desc))
    # --- 181212899 (mk_iqd)
    t18 = get_backquote(ineq_src, 'template_181212899')
    for d, rev, dart, y4e in [(0, False, 'apexffA', 'y4'), (1, True, 'apexfA', 'y4'), (2, False, 'apexf4', 'sqrt8'),
                              (3, True, 'apexff4', 'sqrt8'), (4, False, 'apexf5', '#2.52'), (5, True, 'apexff5', '#2.52')]:
        yy = ['y3', 'y2', 'y6', 'y5'] if rev else ['y2', 'y3', 'y5', 'y6']
        args = [dart, y4e] + yy
        recs.append(('181212899 %d' % d, tpl(t18, args), {'Lp'}, 'mk_tplate template_181212899 [%s]' % '; '.join(args)))
    # --- templateC (iqd)
    tC = get_backquote(ineq_src, 'templateC')
    yymin = ['#2.18', '&2', '&2', '&2', '&2', '&2']; yyplus = ['#2.36', '&2', '&2', '#2.25', '&2', '&2']
    for m in re.finditer(r'add\(iqd\s+"(\d+)"\s+"(\w+)"\s+(true|false)\s*\(\[`([^`]*)`;`([^`]*)`;`([^`]*)`\]\s*@\s*dest_list\s*`\[([^`]*)\]`\s*@\s*(yymin_plus|yymin)\)\)', ineq_src):
        idv, dart, sym, f, fc, f0, cs, ym = m.groups()
        cs = [c.strip() for c in cs.split(';')]; assert len(cs) == 6
        args = [dart, f, fc, f0] + cs + (yymin if ym == 'yymin' else yyplus)
        recs.append((idv, tpl(tC, args), {'Lp'}, 'mk_tplate templateC [%s]' % '; '.join(args)))
    # --- 7550003505 (make_hex_ear)
    tH = get_backquote(main_src, 'template_hex')
    def lst(name):
        m = re.search(r'let %s = nth \[(.*?)\] i\d+ in' % name, main_src, re.S)
        return [x.strip() for x in re.findall(r'`([^`]*)`', m.group(1))]
    D = {n: lst(n) for n in ('d234', 'd126', 'd135', 'c234', 'c126', 'c135')}
    for i1 in range(5):
        for i2 in range(i1, 5):
            for i3 in range(i2, 5):
                # make_hex_ear i234 i126 i135 with (i234, i126, i135) = (i1, i2, i3)
                args = [D['d234'][i1], D['d126'][i2], D['d135'][i3], D['c234'][i1], D['c126'][i2], D['c135'][i3],
                        'y6 < y4' if i1 == i2 else 'F', 'y5 < y6' if i2 == i3 else 'F']
                t = simp_false(tpl(tH, args))
                recs.append(('7550003505 %d %d %d' % (i1, i2, i3), t, {'Main_estimate', 'Flypaper:LIAULBV'},
                             'REWRITE_CONV[] (mk_tplate template_hex [%s])' % '; '.join(args)))
    return recs

def dart_defs(ineq_src):
    """the dart classes defined through mk_dart"""
    out = {}
    for m in re.finditer(r'newdef\s+(true|false)\s+\(`(\w+)`,`([^`]*)`,`([^`]*)`\)', ineq_src):
        rev, name, lo, hi = m.groups()
        six = ('(%s, y4, %s); (#2.52, y5, sqrt8); (#2.0, y6, #2.52)' if rev == 'true'
               else '(%s, y4, %s); (#2.0, y5, #2.52); (#2.52, y6, sqrt8)') % (lo, hi)
        out[name] = '%s y1 y2 y3 y4 y5 y6 = [(#2.0, y1, #2.52); (#2.0, y2, #2.52); (#2.0, y3, #2.52); %s]' % (name, six)
    return out

def sanitize(idv):
    return 'r_' + re.sub(r'[^A-Za-z0-9]+', '_', idv).strip('_')

# ---------------------------------------------------------------------------------------------

def main():
    fly, out = sys.argv[1], sys.argv[2]
    T = os.path.join(fly, 'text_formalization')
    ineq_path = os.path.join(T, 'nonlinear', 'ineq.hl'); main_path = os.path.join(T, 'nonlinear', 'main_estimate_ineq.hl')
    lit1, ineq_src = literal_records(ineq_path)
    lit2, main_src = literal_records(main_path)
    data_src = read(os.path.join(T, 'nonlinear', 'ineqdata3q1h.hl'))

    records = []       # (idv, ast, tags, HOL source)
    for added, idv, src, tags, pos in lit1 + lit2:
        if added: records.append((idv, parse(src), tags, src))
    records += generated_records(ineq_src, main_src, data_src)
    ids = [r[0] for r in records]
    dup = sorted({i for i in ids if ids.count(i) > 1})
    assert not dup, 'duplicate ids: %s' % dup

    defs = collect_defs([os.path.join(T, 'general', 'sphere.hl'), os.path.join(T, 'nonlinear', 'nonlin_def.hl'),
                         os.path.join(T, 'leg', 'cayleyR_def.hl'), os.path.join(T, 'leg', 'collect_geom.hl'), ineq_path])
    for name, src in dart_defs(ineq_src).items():
        toks = tokenize(src); n, params, body = split_def(toks)
        defs[name] = (src + '   (from mk_dart)', params, body, 'ineq.hl')

    known = set(defs) | set(MANUAL) | set(BUILTIN) | {'hminus'}

    # records: close over the free variables, as `all_forall` does
    rec_out = []
    used = set()
    odd = {}           # records with variables that are not named x1, y1, ...: listed for review
    quad = []          # Flyspeck's `quad_enclosed`: deprecated, not part of `nonlinear`; left out
    for idv, ast, tags, src in records:
        ast = elim_let(ast)
        if idents(ast) & {'enclosed', 'tauq'}:
            quad.append(idv); continue
        vs = []
        while ast[0] == 'forall': vs += ast[1]; ast = ast[2]
        free = sorted(v for v in idents(ast) if v not in known)
        bad = [v for v in free if not re.fullmatch(r"[xy]\d+'?|dummy|h", v)]
        if bad: odd[idv] = bad
        used |= {v for v in idents(ast) if v in known}
        rec_out.append((idv, sanitize(idv), ('forall', free, ast) if free else ast, tags, src))
    names = [r[1] for r in rec_out]
    assert len(set(names)) == len(names), 'name clash'

    # definitions: dependency closure, in dependency order
    texts, deps = {}, {}
    def need(n):
        if n in texts or n in MANUAL or n in BUILTIN: return
        if n == 'hminus':
            texts[n] = None
            for d in HMINUS[1]: need(d)
            texts[n] = HMINUS[0]; order.append(n); return
        src, params, body, fname = defs[n]
        texts[n] = None
        t, ds = lean_def(n, src, params, body)
        unknown = sorted(d for d in ds if d not in known)
        assert not unknown, 'definition %s: unknown identifiers %s' % (n, unknown)
        for d in sorted(ds): need(d)
        texts[n] = t; order.append(n)
    order = []
    for n in sorted(used): need(n)


    os.makedirs(out, exist_ok=True)
    with open(os.path.join(out, 'Functions.lean'), 'w', encoding='utf-8', newline='\n') as f:
        f.write('/-\nThe functions of the nonlinear inequalities of Flyspeck.\n\n'
                'Generated by `scripts/mk_nonlinear.py` from the HOL Light definitions in\n'
                '`general/sphere.hl`, `nonlinear/nonlin_def.hl`, `leg/cayleyR_def.hl`, `leg/collect_geom.hl` and\n'
                '`nonlinear/ineq.hl` of Flyspeck.  Do not edit.  Each definition is preceded by its HOL Light\nsource.  '
                'See `Basic.lean` for the conventions.\n-/\nimport KeplerIneq.Basic\n\n'
                'set_option linter.unusedVariables false\n\nopen Classical\n\nnamespace Flyspeck\n\n')
        for n in order: f.write(texts[n] + '\n')
        f.write('end Flyspeck\n')

    # the six parts of the_nonlinear_inequalities
    def fly_ids(tags): return {t[9:] for t in tags if t.startswith('Flypaper:')}
    def is_ox(idv): return idv.startswith('OXLZLEZ 6346351218')
    deprecated_quads = {'3862621143 revised', '4240815464 a', '4680581274 a', '4680581274 delta issue', '6944699408 a', '7043724150 a'}
    quad_idv = ['6184614449', '6078657299', '8384429938', '9893763499', '5429228381', '3508342905', '2327525027', '1611600345x',
                '2608321088x', 'JNTEFVP 1', '8425800388', '3253650737', '6723997360', '1968758929', '6404645741', '2513405547', '8293089898']
    kc_extra = {'3287695934', '6988401556', '3862621143 side'} | set(quad_idv)
    groups = {
        'pack_nonlinear_non_ox3q1h': [r for r in rec_out if fly_ids(r[3]) & {'UKBRPFE', 'BIEFJHU', 'OXLZLEZ', 'TSKAJXY'} and not is_ox(r[0])],
        'ox3q1h': [r for r in rec_out if is_ox(r[0])],
        'main_nonlinear_terminal_v11': [r for r in rec_out if 'Main_estimate' in r[3]],
        'lp_ineqs': [r for r in rec_out if r[0] not in deprecated_quads and (r[3] & {'Lp', 'Tablelp', 'Lp_aux'} or r[0] == '6170936724')],
        'pack_ineq_def_a': [r for r in rec_out if fly_ids(r[3]) & {'UKBRPFE', 'WAZLDCD', 'BIEFJHU'}],
        'kcblrqc_ineq_def': [r for r in rec_out if r[0] not in deprecated_quads and ('KCBLRQC' in fly_ids(r[3]) or r[0] in kc_extra)],
    }
    missing = sorted((kc_extra | deprecated_quads) - set(ids))
    nonquad = rec_out

    with open(os.path.join(out, 'Records.lean'), 'w', encoding='utf-8', newline='\n') as f:
        f.write('/-\nThe nonlinear inequalities of Flyspeck.\n\n'
                'Generated by `scripts/mk_nonlinear.py` from `nonlinear/ineq.hl`, `nonlinear/main_estimate_ineq.hl` and\n'
                '`nonlinear/ineqdata3q1h.hl` of Flyspeck.  Do not edit.  There is one proposition for each record of\n'
                '`!Ineq.ineqs`, preceded by its HOL Light source (for a record that Flyspeck builds from a template,\n'
                'the template call).  At the end: `Nonlinear`, the conjunction of all records that Flyspeck proves,\n'
                'and `TheNonlinearInequalities`, Flyspeck\'s `the_nonlinear_inequalities`.\n-/\nimport KeplerIneq.Functions\n\n'
                'set_option linter.unusedVariables false\n\nnamespace Flyspeck\n\n')
        for idv, nm, ast, tags, src in rec_out:
            f.write('/-- Flyspeck record `%s`. -/\n' % idv)
            f.write(comment(src))
            f.write('def %s : Prop :=\n  %s\n\n' % (nm, wrap(lean(ast))))
        def structure(name, doc, rs):
            f.write('/-- %s -/\nstructure %s : Prop where\n' % (doc, name))
            for r in rs: f.write('  %s : %s\n' % (r[1][2:] if not r[1][2].isdigit() else 'i' + r[1][2:], r[1]))
            f.write('\n')
        def field(r): return r[1][2:] if not r[1][2].isdigit() else 'i' + r[1][2:]
        structure('Nonlinear', 'Flyspeck: `nonlinear`, the conjunction of all records except the deprecated quadrilateral ones.', nonquad)
        for g, rs in groups.items():
            seen, uniq = set(), []
            for r in rs:
                if r[0] not in seen: seen.add(r[0]); uniq.append(r)
            groups[g] = uniq
            structure('P_' + g, 'Flyspeck: `%s`.' % g, uniq)
        f.write('/-- Flyspeck: `the_nonlinear_inequalities`. -/\nstructure TheNonlinearInequalities : Prop where\n')
        for g in groups: f.write('  %s : P_%s\n' % (g, g))
        f.write('\n/-- Flyspeck: `nonlinear_imp_the_nonlinear_inequalities`. -/\n'
                'theorem theNonlinearInequalities_of_nonlinear (h : Nonlinear) : TheNonlinearInequalities where\n')
        for g, rs in groups.items():
            f.write('  %s := {\n' % g)
            for r in rs: f.write('    %s := h.%s\n' % (field(r), field(r)))
            f.write('  }\n')
        f.write('\nend Flyspeck\n')

    # cross-check with prep.hl
    prep = re.findall(r'idv\s*=\s*"([^"]*)"', read(os.path.join(T, 'nonlinear', 'prep.hl')))
    base = {}
    for p in prep:
        b = re.sub(r'^prep-', '', p); b = re.sub(r' split\(.*$', '', b)
        base.setdefault(b, []).append(p)
    no_prep = [r[0] for r in nonquad if r[0] not in base]
    extra_prep = sorted(b for b in base if b not in set(ids))
    def box(ast):
        """the variables of the list of bounds of a record, in order, and the dart class if any"""
        while ast[0] == 'forall': ast = ast[2]
        assert ast[0] == 'app' and ast[1] == ('var', 'ineq'), ast[1]
        b = ast[2][0]; dart = None
        if b[0] != 'list':
            head, args = (b[1][1], b[2]) if b[0] == 'app' else (b[1], [])
            dart = head
            while defs[head][1] == [] :          # dart_std3_big = dart_std3
                head = Parser(defs[head][2]).term()[1]
            src, params, body, _ = defs[head]
            b = subst(Parser(body).term(), dict(zip(params, args)))
        return [t[1][1][1] for t in b[1]], dart, [[t[1][1][1], bval(t[1][0]), bval(t[1][2])] for t in b[1]]
    def bval(a):
        """a bound as [value, square of the value] (fractions as strings), if it is rational or sqrt8"""
        def ev(a):
            k = a[0]
            if k == 'num': return a[1]
            if k == 'var':
                if a[1] == 'h0': return Fraction(63, 50)
                if a[1] == 'hplus': return Fraction(13254, 10000)
                raise ValueError(a[1])
            if k == 'neg': return -ev(a[1])
            if k == 'pow': return ev(a[1]) ** int(ev(a[2]))
            if k == 'bin' and a[1] in '+-*/':
                x, y = ev(a[2]), ev(a[3])
                return {'+': x + y, '-': x - y, '*': x * y, '/': x / y}[a[1]]
            raise ValueError(k)
        if a == ('var', 'sqrt8'): return ['sqrt8', '8']
        try:
            v = ev(a); return [frac(v), frac(v * v)]
        except Exception:
            return None
    json.dump({'records': [{'id': r[0], 'name': r[1], 'tags': sorted(r[3]), 'box': box(r[2])[0], 'dart': box(r[2])[1], 'bounds': box(r[2])[2],
                            'vars': r[2][1] if r[2][0] == 'forall' else [],
                            'funs': sorted(v for v in idents(r[2]) if v in known), 'prep': base.get(r[0], [])} for r in rec_out],
               'deprecated_quad': quad, 'groups': {g: [r[0] for r in rs] for g, rs in groups.items()},
               'definitions': order}, open(os.path.join(out, 'records.json'), 'w'), indent=1)
    print('records in Nonlinear:', len(rec_out), ' deprecated quad records left out:', quad)
    print('definitions translated:', len(order))
    print('records with other variable names:', odd)
    for g, rs in groups.items(): print('  %-30s %d' % (g, len(rs)))
    print('ids named by Flyspeck but not among the records:', missing)
    print('prep.hl ids:', len(prep), ' distinct base ids:', len(base))
    print('records of Nonlinear without a prep record:', no_prep)
    print('prep base ids without a record:', extra_prep)

if __name__ == '__main__':
    main()
