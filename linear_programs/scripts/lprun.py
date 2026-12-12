#!/usr/bin/env python3
"""lprun.py OUT [--jobs N] [--only ID,...] [--limit K] [--skip-hard] [--only-hard] [--nodeduce] [--chunk C]

The Flyspeck linear programs: branch and bound over the archive of tame graphs (lpbranch.py; the
search uses GLPK doubles and HiGHS).  Every leaf LP is written in exact rational arithmetic with interval
enclosures of the irrational constants (lpexact.py), and the leaves of a graph are stored as batches:
  OUT/graphs/ID.cNNN.lps    concatenated realfp-lp-data blocks (at most C leaves per chunk)
  OUT/graphs/ID.cNNN.certs  the Farkas vectors, same order
  OUT/tree/ID.json          the case tree: parent, case description (the sets of the data file),
                            LP value, leaf number and checked bound
Certificates are checked here by realfp's Python checker (interval data) before they are written.
"""
import os, sys, json, time, argparse
import lpgen, lpexact
from lpbranch import (FEAS, HARDID, set_face_numerics, set_node_numerics, solve, switch_face, std_tri_prebranch,
                   modify_bb, hint_include_flat, follow_hint)
from lpgen import BB

REALFP = os.environ.get('REALFP') or os.path.expanduser('~/realfp')
sys.path.insert(0, os.path.join(REALFP, 'lp'))
import realfp_lp as rl

EX = None
def case_of(bb): return {f: getattr(bb, f) for f in BB.FACE_FIELDS + BB.NODE_FIELDS if getattr(bb, f)}

def run_graph(args):
    global EX
    h, faces, out, deduce, chunk = args
    t0 = time.time()
    model = os.path.join(out, 'graph_all.mod')
    if EX is None: EX = lpexact.Exact(open(model).read())
    gdir = os.path.join(out, 'graphs'); tmp = os.path.join(gdir, h + '.tmp.dat')
    root = BB(h, faces); root.how = 'root'; root.hint = None
    stack = [(root, 0, -1)]; tree = []
    st_ = dict(leaves=0, solves=0, stuck=0, tool=0, ded=0, worst=-1e9, t_exact=0.0, t_cert=0.0, bytes=0, ivl=0)
    flps = fcerts = None
    while stack:
        bb, depth, parent = stack.pop()
        if deduce and depth > 0:
            bb = set_face_numerics(bb)
            if bb is not None: bb = set_node_numerics(bb)
            if bb is None:
                tree.append({'parent': parent, 'depth': depth, 'how': 'contradiction', 'leaf': 'deduction'}); st_['ded'] += 1; continue
        open(tmp, 'w').write(lpgen.ampl_of_bb(bb))
        cols, rows = lpgen.build(model, tmp); st_['solves'] += 1
        st, val, sol, y = solve(cols, rows)
        me = len(tree)
        node = {'parent': parent, 'depth': depth, 'how': bb.how, 'status': st, 'value': val,
                'deduced': getattr(bb, 'deduced', 0), 'case': case_of(bb)}
        tree.append(node)
        if st == 'optimal' and val > FEAS:
            kids = None
            if bb.std_faces_not_super and len(bb.std_faces_not_super[0]) > 3: kids = switch_face(bb)
            elif h not in HARDID and std_tri_prebranch(bb):
                fc = std_tri_prebranch(bb)[0]
                kids = [modify_bb(bb, False, [('bt', fc)], [], 'big %s' % fc), modify_bb(bb, False, [('st', fc)], [], 'small %s' % fc)]
            else:
                hint = hint_include_flat(bb, sol)
                if hint: kids = follow_hint(bb, hint)
            if kids is None:
                node['leaf'] = 'STUCK'; st_['stuck'] += 1; continue
            for k in reversed(kids): stack.append((k, depth + 1, me))
            continue
        # leaf: infeasible with main.  Exact data, then a certificate checked on the exact (interval) data.
        t = time.time(); xc, xr = EX.instantiate(cols, rows); s = lpexact.text(xc, xr); st_['t_exact'] += time.time() - t
        t = time.time(); d = rl.read_data(s); yy = b = None
        if y is not None:
            yc = rl.clean_dual(d, y); b0 = rl.check_inf(d, yc)
            if b0 < 0: yy, b = yc, b0
        if yy is None:
            st_['tool'] += 1
            try:
                yy = rl.farkas(d); b = rl.check_inf(d, yy)
                if not b < 0: yy = None
            except rl.NoCertificate: yy = None
        st_['t_cert'] += time.time() - t
        node['rows'] = len(xr); node['vars'] = len(xc)
        if yy is None:
            node['leaf'] = 'NOCERT'; st_['stuck'] += 1; continue
        k = st_['leaves']
        if k % chunk == 0:
            if flps: flps.close(); fcerts.close()
            base = os.path.join(gdir, '%s.c%03d' % (h, k // chunk))
            flps = open(base + '.lps', 'w'); fcerts = open(base + '.certs', 'w')
        flps.write(s); fcerts.write(rl.cert_text_inf(yy, b))
        node['leaf'] = k; node['bound'] = b; st_['leaves'] += 1; st_['worst'] = max(st_['worst'], b)
        st_['bytes'] += len(s); st_['ivl'] += s.count('[')
    if flps: flps.close(); fcerts.close()
    os.remove(tmp)
    json.dump(tree, open(os.path.join(out, 'tree', h + '.json'), 'w'))
    r = {'id': h, 'faces': len(faces), 'time': round(time.time() - t0, 2)}; r.update(st_)
    r['t_exact'] = round(r['t_exact'], 2); r['t_cert'] = round(r['t_cert'], 2)
    return r

if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('out'); ap.add_argument('--jobs', type=int, default=16); ap.add_argument('--only', default='')
    ap.add_argument('--limit', type=int, default=0); ap.add_argument('--skip-hard', action='store_true')
    ap.add_argument('--only-hard', action='store_true')
    ap.add_argument('--nodeduce', action='store_true'); ap.add_argument('--chunk', type=int, default=200)
    a = ap.parse_args()
    for sub in ('graphs', 'tree'): os.makedirs(os.path.join(a.out, sub), exist_ok=True)
    lpgen.make_model(os.path.join(a.out, 'graph_all.mod'))
    arch = lpgen.read_archive()
    if a.only: arch = [g for g in arch if g[0] in a.only.split(',')]
    if a.skip_hard: arch = [g for g in arch if g[0] not in HARDID]
    if a.only_hard: arch = [g for g in arch if g[0] in HARDID]
    if a.limit: arch = arch[:a.limit]
    jobs = [(h, f, a.out, not a.nodeduce, a.chunk) for h, f in arch]
    from multiprocessing import Pool
    t0 = time.time(); res = []
    with Pool(a.jobs) as p, open(os.path.join(a.out, 'summary.jsonl'), 'a') as log:
        for r in p.imap_unordered(run_graph, jobs, chunksize=1):
            res.append(r); log.write(json.dumps(r) + '\n'); log.flush()
            if r['stuck'] or len(res) % 2000 == 0: print(len(res), r, flush=True)
    S = lambda k: sum(r[k] for r in res)
    print('graphs %d  solves %d  leaves %d  stuck %d  own-solve %d  deduction leaves %d  worst bound %.3g' % (
        len(res), S('solves'), S('leaves'), S('stuck'), S('tool'), S('ded'), max(r['worst'] for r in res)))
    print('elapsed %.0f s  cpu-sum %.0f s  (exact eval %.0f s, certificate check %.0f s)  data %.2f GB  interval tokens %d' % (
        time.time() - t0, S('time'), S('t_exact'), S('t_cert'), S('bytes') / 1e9, S('ivl')))
