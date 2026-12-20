#!/usr/bin/env python3
"""lpbranch.py: the branch and bound of the Flyspeck linear programs (library used by lprun.py).

Port of formal_lp/glpk/lpproc.ml (face branching, all graphs) and hard_lp.ml (triangle / node / edge
splits chosen from the LP solution, and two deductions), and the floating-point LP solve (HiGHS)
that drives the search and supplies the dual vector of a leaf.
The floating-point solve goes through realfp.lp_solve (realfp's in-process LP solve, which calls
HiGHS through scipy), which is functionally equivalent to the previous direct call of
scipy.optimize.linprog.
A node is branched further when max sum ln > 11.9999 (lpproc.is_feas); otherwise it is a leaf:
an LP that is infeasible together with `main` (sum ln >= 12).
"""
import math, copy, os, sys
import numpy as np
# realfp from the checkout named by $REALFP (as lprun.py finds realfp_lp there), unless installed
sys.path.append(os.path.join(os.environ.get('REALFP') or os.path.expanduser('~/realfp'), 'python', 'src'))
from scipy.sparse import csr_matrix
from realfp import lp_solve
import lpgen
from lpgen import BB, rotations

FEAS = 11.9999          # lpproc.is_feas: a node is kept (branched further) when max lnsum > 11.9999
HARDID = ["161847242261", "223336279535", "86506100695", "179189825656", "154005963125", "65974205892",
          "50803004532", "39599353438", "242652038506", "88089363170", "75641658977", "34970074286",
          "164470574315", "100126458338", "215863975889"]

# ---------------------------------------------------------------- lpproc.ml: modify_bb and face switches
def nub(xs):
    out = []
    for x in xs:
        if x not in out: out.append(x)
    return out

KEY = {'bt': 'std3_big', 'st': 'std3_small', 'flat_free': 'std56_flat_free', 'diag3': 'std4_diag3',
       'ff': 'apex_flat', 'sf': 'apex_sup_flat', 'af': 'apex_A', 'apex4': 'apex4', 'apex5': 'apex5',
       'e_225_252': 'd_edge_225_252', 'e_200_225': 'd_edge_200_225'}
VKEY = {'218_252': 'node_218_252', '236_252': 'node_236_252', '218_236': 'node_218_236', '200_218': 'node_200_218'}

def modify_bb(bb, drop1std, fields, vfields, how):
    nb = copy.deepcopy(bb)
    if drop1std: nb.std_faces_not_super = nb.std_faces_not_super[1:]
    for key, attr in KEY.items():
        setattr(nb, attr, nub([v for k, v in fields if k == key] + getattr(bb, attr)))
    for key, attr in VKEY.items():
        setattr(nb, attr, nub([v for k, v in vfields if k == key] + getattr(bb, attr)))
    nb.how = how; nb.hint = None
    return nb

def rotL(i, xs): i %= len(xs); return xs[i:] + xs[:i]
def split_flatq(xs, i):
    y = rotL(i, xs); return [y[1], y[2], y[0]], rotL(-1, [y[0], y[2]] + y[3:])
def asplit_pent(xs, i):
    y1, y2, y3, y4, y5 = rotL(i, xs); return [y2, y3, y1], [y3, y5, y1], [y4, y5, y3]

def rot_all(fs): return [r for f in fs for r in rotations(f)]
def std_tri_prebranch(bb):
    r = rot_all(bb.std3_big + bb.std3_small)
    return [t for t in bb.std_faces_not_super if len(t) == 3 and t not in r]

def switch_face(bb):
    fc = bb.std_faces_not_super[0]; n = len(fc)
    if n == 4:
        out = []
        for s in ('ff', 'sf'):
            for i in (0, 1):
                a, b = split_flatq(fc, i); out.append(modify_bb(bb, True, [(s, a), (s, b)], [], '%s%d' % (s, i)))
        return out[:2] + out[2:] + [modify_bb(bb, True, [('diag3', fc)], [], 'diag3')]
    if n == 5:
        out = [modify_bb(bb, True, [('flat_free', fc)], [], 'flat_free')]
        for i in range(5):
            a, b = split_flatq(fc, i); out.append(modify_bb(bb, True, [('ff', a), ('apex4', b)], [], 'ff+apex4 %d' % i))
        for i in range(5):
            a, b, c = asplit_pent(fc, i); out.append(modify_bb(bb, True, [('ff', a), ('af', b), ('ff', c)], [], 'ff+af+ff %d' % i))
        return out
    if n == 6:
        out = [modify_bb(bb, True, [('flat_free', fc)], [], 'flat_free')]
        for i in range(6):
            a, b = split_flatq(fc, i); out.append(modify_bb(bb, True, [('ff', a), ('apex5', b)], [], 'ff+apex5 %d' % i))
        return out
    raise ValueError(n)

# ---------------------------------------------------------------- hard_lp.ml: splits chosen from the LP solution
def triples(w): return [[w[i % len(w)], w[(i + 1) % len(w)], w[(i + 2) % len(w)]] for i in range(len(w))]
def face_of_dart(d, bb):
    for f in bb.faces():
        if d in triples(f): return triples(f)[0]
    raise ValueError(d)
def highish(bb): return [v for v in bb.node_218_252 if v not in bb.node_218_236 + bb.node_236_252]
def node_list(bb): return list(range(1 + max(v for f in bb.faces() for v in f)))

def dih_y(y1, y2, y3, y4, y5, y6):
    x1, x2, x3, x4, x5, x6 = [y * y for y in (y1, y2, y3, y4, y5, y6)]
    d4 = -x2 * x3 - x1 * x4 + x2 * x5 + x3 * x6 - x5 * x6 + x1 * (-x1 + x2 + x3 - x4 + x5 + x6)
    delta = (x1 * x4 * (-x1 + x2 + x3 - x4 + x5 + x6) + x2 * x5 * (x1 - x2 + x3 + x4 - x5 + x6)
             + x3 * x6 * (x1 + x2 - x3 + x4 + x5 - x6) - x2 * x3 * x4 - x1 * x3 * x5 - x1 * x2 * x6 - x4 * x5 * x6)
    return math.pi / 2 + math.atan2(-d4, math.sqrt(max(4 * x1 * delta, 0.0)))

def azim_diff(xs, bb, sol):
    fs = bb.faces()
    j = next(i for i, f in enumerate(fs) if xs in rotations(f))
    y1, y2, y3 = [sol['yn[%d]' % i] for i in xs]
    y6, y4, y5 = [sol['ye[%d,%d]' % (i, j)] for i in xs]
    return abs(sol['azim[%d,%d]' % (xs[0], j)] - dih_y(y1, y2, y3, y4, y5, y6))

def subset(a, b): return all(x in b for x in a)
def heuristic_weight(d, bb):
    if d not in rot_all(bb.std3_small + bb.std3_big): return 1.0
    if not subset(d, bb.node_200_218 + bb.node_218_252): return 0.7
    if not subset(d, bb.node_200_218 + bb.node_218_236 + bb.node_236_252): return 0.49
    if not subset(rotations(d), bb.d_edge_200_225 + bb.d_edge_225_252 + [rotL(1, t) for t in bb.apex_flat]): return 0.3
    return 0.0

def best_dart(ds, bb, sol):
    best, bv = None, -1.0
    for t in ds:
        v = heuristic_weight(t, bb) * azim_diff(t, bb, sol)
        if v > bv: best, bv = t, v
    return best

def hint_force(bb, sol):
    ds = rot_all([t for t in bb.std_faces_not_super if len(t) == 3])
    if not ds: return None
    dart = best_dart(ds, bb, sol); f = face_of_dart(dart, bb)
    if f not in bb.std3_big + bb.std3_small: return ('tri', f)
    f1 = [v for v in f if v not in bb.node_200_218 + bb.node_218_252]
    if f1: return ('node', f1[0])
    f2 = [v for v in highish(bb) if v in f]
    if f2: return ('node', f2[0])
    d1 = [r for r in rotations(dart) if r not in bb.d_edge_200_225 + bb.d_edge_225_252]
    if d1: return ('edge', d1[0])
    return None

def hint_include_flat(bb, sol):
    ds = rot_all([t for t in bb.std_faces_not_super + bb.apex_flat if len(t) == 3])
    if not ds: return None
    dart = best_dart(ds, bb, sol); f = face_of_dart(dart, bb)
    if f in rot_all(bb.std_faces_not_super): return hint_force(bb, sol)
    f1 = [v for v in f if v not in bb.node_200_218 + bb.node_218_252]
    if f1: return ('node', f1[0])
    f2 = [v for v in highish(bb) if v in f]
    if f2: return ('node', f2[0])
    return hint_force(bb, sol)

def follow_hint(bb, hint):
    kind, d = hint
    if kind == 'tri':
        return [modify_bb(bb, False, [('bt', d)], [], 'big %s' % d), modify_bb(bb, False, [('st', d)], [], 'small %s' % d)]
    if kind == 'edge':
        return [modify_bb(bb, False, [('e_225_252', d)], [], 'edge>=2.25 %s' % d), modify_bb(bb, False, [('e_200_225', d)], [], 'edge<=2.25 %s' % d)]
    if d in highish(bb):
        return [modify_bb(bb, False, [], [('218_236', d)], 'node<=2.36 %d' % d), modify_bb(bb, False, [], [('236_252', d)], 'node>=2.36 %d' % d)]
    assert d not in bb.node_200_218 + bb.node_218_236 + bb.node_236_252
    return [modify_bb(bb, False, [], [('218_252', d)], 'node>=2.18 %d' % d), modify_bb(bb, False, [], [('200_218', d)], 'node<=2.18 %d' % d)]

# Deductions of hard_lp.ml (consequences of the case hypotheses and of main; NOT checked by a certificate here).
def opposite_edge(e, bb):
    i, j, k = e
    f = next(t for t in rot_all(bb.faces()) if t[0] == j and t[1] == i)
    return [j, i, f[2]]
def set_face_numerics(bb):
    opp = lambda xs: nub(xs + [opposite_edge(x, bb) for x in xs])
    edge_of_small = opp(rot_all(bb.std3_small)); short_edge = opp(bb.d_edge_200_225); long_edge = opp(bb.d_edge_225_252)
    if any(e in long_edge for e in edge_of_small): return None          # contradictory case
    shortadds = [e for e in edge_of_small + short_edge if e not in bb.d_edge_200_225]
    longadds = [e for e in long_edge if e not in bb.d_edge_225_252]
    r = [t for t in nub([face_of_dart(e, bb) for e in long_edge]) if t in bb.std_faces() and len(t) == 3]
    if any(t in rot_all(bb.std3_small) for t in r): return None
    fields = [('e_200_225', t) for t in shortadds] + [('e_225_252', t) for t in longadds] + [('bt', t) for t in r if t not in bb.std3_big]
    if not fields: return bb
    nb = modify_bb(bb, False, fields, [], bb.how); nb.deduced = getattr(bb, 'deduced', 0) + len(fields); return nb
def set_node_numerics(bb):
    if len(node_list(bb)) != 13: return bb
    n_high, n_mid, n_hi = len(bb.node_236_252), len(bb.node_218_236), len(highish(bb))
    if n_high == 0 and n_mid + n_hi < 2: return bb
    if n_mid * 18 + n_hi * 18 + n_high * 36 > 52: return None            # contradicts main
    low = [v for v in node_list(bb) if v not in bb.node_200_218 + bb.node_218_236 + bb.node_236_252 + bb.node_218_252]
    vf = [('200_218', t) for t in low] + [('218_236', t) for t in highish(bb)]
    if not vf: return bb
    nb = modify_bb(bb, False, [], vf, bb.how); nb.deduced = getattr(bb, 'deduced', 0) + len(vf); return nb

# ---------------------------------------------------------------- LP solve and certificates
def solve(cols, rows):
    """max sum ln over the rows other than main.  Returns (status, value, sol dict, y per row or None)."""
    n = len(cols); main = [k for k, r in enumerate(rows) if r[0] == 'main~lo']
    assert len(main) == 1
    c = np.zeros(n)
    for j, v in rows[main[0]][3].items(): c[j] = v            # main~lo is  -sum ln <= -12 : minimize -sum ln
    def mat(kind):
        idx = [k for k, r in enumerate(rows) if r[1] == kind and k != main[0]]
        ri, ci, vv = [], [], []
        for t, k in enumerate(idx):
            for j, v in rows[k][3].items(): ri.append(t); ci.append(j); vv.append(v)
        return idx, csr_matrix((vv, (ri, ci)), shape=(len(idx), n)), np.array([rows[k][2] for k in idx])
    iu, Au, bu = mat('le'); ie, Ae, be = mat('eq')
    res = lp_solve(c, A_ub=Au, b_ub=bu, A_eq=Ae, b_eq=be, bounds=[(lo, hi) for _, lo, hi in cols], sense='min')
    if res.status == 'infeasible': return 'infeasible', None, None, None
    if res.status != 'optimal': return 'error %s' % res.status, None, None, None
    y = [0.0] * len(rows)
    for t, k in enumerate(iu): y[k] = max(0.0, float(res.y_ub[t]))
    for t, k in enumerate(ie): y[k] = float(res.y_eq[t])
    y[main[0]] = 1.0
    sol = {cols[j][0]: float(res.x[j]) for j in range(n)}
    return 'optimal', -res.value, sol, y
