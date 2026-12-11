#!/usr/bin/env python3
"""Translate Flyspeck nonlinear/prep.hl (812 preprocessed inequalities) into Lean files for realfp.
Usage: prep_translate.py OUTDIR"""
import re, sys, os, json, math, collections
from fractions import Fraction
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import translate as T

SRC = T.BASE + 'prep.hl'
PRE = open(os.path.join(HERE, 'PrepPreamble.lean'), encoding='utf-8').read()
DEFS = re.findall(r'noncomputable def (\w+)', PRE)
ARITY = {m.group(1): len(m.group(2).split()) for m in re.finditer(r'noncomputable def (\w+) \(([^:)]*):', PRE)}
SIMP = ', '.join([d for d in DEFS if d not in ('e2c', 'e2a', 'e2b', 'edge2_flatD_x1')] + ['edge2_flatD_x1_eq'])
HM = ('12317544220903/10000000000000', '12317544220904/10000000000000')
CONSTID = {'pi': 'π', 'sqrt8': '(Real.sqrt 8)', 'sqrt2': '(Real.sqrt 2)', 'sqrt3': '(Real.sqrt 3)',
           'h0': '(126/100)', 'hplus': '(13254/10000)'}

class Ctx:
    def __init__(s): s.hm = False; s.env = {}

def lean(a, c):
    k = a[0]
    if k == 'num': return T.frac(a[1]) if a[1] >= 0 else '(%s)' % T.frac(a[1])
    if k == 'id':
        n = a[1]
        if n in c.env: return c.env[n]
        if n == 'hminus': c.hm = True; return 'hm'
        if n in CONSTID: return CONSTID[n]
        if n in ARITY or n in DEFS: return n
        raise ValueError('unsupported id ' + n)
    if k == 'neg': return '(-%s)' % lean(a[1], c)
    if k == 'pow': return '(%s ^ %d)' % (lean(a[1], c), int(a[2][1]))
    if k in '+-*/': return '(%s %s %s)' % (lean(a[1], c), k, lean(a[2], c))
    if k == 'app':
        f = a[1]
        if f[0] != 'id': raise ValueError('application of non-identifier')
        args = [lean(x, c) for x in a[2]]
        if f[1] == 'norm2hh_x': c.hm = True; args = ['hm'] + args
        if f[1] == 'sqrt': return '(Real.sqrt %s)' % args[0]
        if f[1] not in ARITY: raise ValueError('unsupported id ' + f[1])
        if ARITY[f[1]] != len(args): raise ValueError('arity %s: %d args' % (f[1], len(args)))
        return '(%s %s)' % (f[1], ' '.join(args))
    if k == 'cmp':
        op = {'<=': '≤', '>=': '≥', '<': '<', '>': '>'}[a[1]]
        return '%s %s %s' % (lean(a[2], c), op, lean(a[3], c))
    if k == 'or': return ' ∨\n    '.join(lean(x, c) for x in flat(a))
    raise ValueError(k)

def flat(a):
    if a[0] != 'or': return [a]
    return [y for x in a[1] for y in flat(x)]

def rnd(v, up):
    return Fraction(math.ceil(v * 10**9) if up else math.floor(v * 10**9), 10**9)

def records():
    s = open(SRC, encoding='latin-1').read()
    return re.findall(r'idv\s*=\s*"([^"]*)"\s*;\s*doc\s*=\s*"[^"]*"\s*;\s*tags\s*=\s*\[(.*?)\]\s*;\s*ineq\s*=\s*`(.*?)`', s, re.S)

def translate(body):
    body = re.sub(r'^\s*![\w\s]+\.', '', body)
    ps = T.P(T.tokenize(body)); ps.ex('ineq'); ps.ex('[')
    bounds = []
    while True:
        lo = ps.add(); ps.ex(','); v = ps.nx(); ps.ex(','); hi = ps.add()
        bounds.append((v, lo, hi))
        if ps.pk() == ';': ps.nx()
        if ps.pk() == ']': ps.nx(); break
    goal = ps.disj()
    if ps.pk() is not None: raise ValueError('trailing ' + str(ps.t[ps.i:ps.i+5]))
    c = Ctx(); binders, intro, note = [], [], []
    for v, lo, hi in bounds:
        l, le = T.ev(lo); h, he = T.ev(hi)
        if lo == hi or (le and he and l == h):
            c.env[v] = T.frac(l) if le else lean(lo, c); continue      # fixed variable: substitute exactly
        if float(l) > float(h): raise ValueError('empty domain')
        l = l if le else rnd(l, False); h = h if he else rnd(h, True)
        if not (le and he): note.append('%s: irrational bound rounded outward' % v)
        c.env[v] = v
        binders.append('∀ %s ∈ Set.Icc (%s:ℝ) %s' % (v, T.frac(l), T.frac(h))); intro.append('%s h%s' % (v, v))
    g = lean(goal, c)
    if c.hm:
        binders.insert(0, '∀ hm ∈ Set.Icc ((%s):ℝ) (%s)' % HM); intro.insert(0, 'hm hhm')
        note.append('hminus enters as the variable hm')
    return binders, intro, g, note, len(flat(goal))

def main():
    out = sys.argv[1]; os.makedirs(out, exist_ok=True)
    idx, seen = [], collections.Counter()
    for idv, tags, body in records():
        name = 'p_' + re.sub(r'[^A-Za-z0-9]+', '_', idv.replace('prep-', '')).strip('_')
        seen[name] += 1
        if seen[name] > 1: name += '_dup%d' % seen[name]
        tags = ' '.join(tags.split())
        try:
            binders, intro, g, note, nd = translate(body)
        except Exception as e:
            idx.append({'id': idv, 'tags': tags, 'status': 'untranslated', 'why': str(e)[:80]}); continue
        head = PRE + '\n-- Flyspeck %s (prep.hl) tags=[%s]%s\n' % (idv, tags, ''.join('\n-- ' + n for n in note))
        if binders:
            tac = 'interval_grid' + (' (param := hm)' if 'hm hhm' in intro else '') + ' (split := widest)'
            src = head + 'theorem %s : %s,\n    %s := by\n  intro %s\n  simp only [%s]\n  %s\n' % (name, ', '.join(binders), g, ' '.join(intro), SIMP, tac)
        else:
            src = head.replace('import RealFPGrid\n', 'import RealFPGrid\nimport RealFPMathlib.Front\n', 1) + 'theorem %s :\n    %s := by\n  simp only [%s]\n  realfp\n' % (name, g, SIMP)
        open(os.path.join(out, name + '.lean'), 'w', encoding='utf-8').write(src)
        idx.append({'id': idv, 'tags': tags, 'status': 'translated', 'name': name, 'nvars': len(binders), 'ndisj': nd, 'notes': note})
    json.dump(idx, open(os.path.join(out, 'index.json'), 'w'), indent=1)
    print(len(idx), 'records;', sum(1 for r in idx if r['status'] == 'translated'), 'translated;',
          sum(1 for r in idx if r['status'] == 'translated' and 'Sharp' in r['tags']), 'of them Sharp')
    print(collections.Counter(r.get('why', '')[:50] for r in idx if r['status'] != 'translated').most_common(40))
    print(collections.Counter(r['nvars'] for r in idx if r['status'] == 'translated'))

if __name__ == '__main__': main()
