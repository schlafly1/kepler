#!/usr/bin/env python3
"""lpgen.py: Flyspeck tame-graph linear programs -> GLPK instantiation of the model.

Port of the data-file part of formal_lp/glpk/lpproc.ml (mk_order_bb, ampl_of_bb); the model itself
(head.mod + body.mod + tail.mod) is instantiated by GLPK's MathProg translator (swiglpk).
"""
import os, re, sys, time
import swiglpk as G

FLY = os.environ.get('FLYSPECK') or os.path.expanduser('~/flyspeck')
GLPK_DIR = os.path.join(FLY, 'formal_lp', 'glpk')
ARCHIVE = os.path.join(FLY, 'formal_graph', 'archive', 'string_archive.txt')

def read_archive():
    """[(id, faces)] : faces = list of node lists, in archive order."""
    out = []
    for line in open(ARCHIVE):
        m = re.match(r'\s*"([0-9_ ]+)"', line)
        if not m: continue
        t = m.group(1).replace('_', '').split()          # "ID NFACES k v1..vk k v1..vk ..."
        h = t[0]
        ns = [int(x) for x in t[2:]]
        faces = []; i = 0
        while i < len(ns):
            k = ns[i]; faces.append(ns[i + 1:i + 1 + k]); i += k + 1
        assert len(faces) == int(t[1]), line
        out.append((h, faces))
    return out

def order_list(faces):
    fl = [v for f in faces for v in f]
    mc = lambda f: max(fl.count(v) for v in f)
    res = []
    for k in (6, 4, 5, 3):
        res += sorted([f for f in faces if len(f) == k], key=lambda f: -mc(f))   # stable, as List.sort
    return res

class BB:
    FACE_FIELDS = ['std_faces_not_super', 'std56_flat_free', 'std4_diag3', 'std3_big', 'std3_small',
                   'apex_sup_flat', 'apex_flat', 'apex_A', 'apex5', 'apex4', 'd_edge_225_252', 'd_edge_200_225']
    NODE_FIELDS = ['node_218_252', 'node_236_252', 'node_218_236', 'node_200_218']
    def __init__(s, h, faces):
        s.hypermap_id = h
        for f in s.FACE_FIELDS + s.NODE_FIELDS: setattr(s, f, [])
        s.std_faces_not_super = order_list(faces)
    def std_faces(s): return s.std_faces_not_super + s.std56_flat_free + s.std4_diag3
    def faces(s): return s.std_faces() + s.apex_sup_flat + s.apex_flat + s.apex_A + s.apex5 + s.apex4

def rotations(f): return [f[i:] + f[:i] for i in range(len(f))]

def ampl_of_bb(bb):
    fs = bb.faces()
    def where3(x):                      # index of the face that is a rotation of x
        for i, f in enumerate(fs):
            if len(f) == len(x) and x in rotations(f): return i
        raise ValueError(x)
    def wheretriple(x):                 # face whose cyclic triples contain the first three entries of x
        t = x[:3]
        for i, f in enumerate(fs):
            if any(r[:3] == t for r in rotations(f)): return i
        raise ValueError(x)
    lst = lambda xs: ' '.join(map(str, xs))
    mk_faces = lambda xs: lst([where3(x) for x in xs])
    mk_darts = lambda xs: ', '.join('%d %d' % (x[0], wheretriple(x)) for x in xs)
    std = bb.std_faces()
    size = lambda r: lst([i for i, f in enumerate(std) if len(f) == r])
    triples = lambda w: [[w[i % len(w)], w[(i + 1) % len(w)], w[(i + 2) % len(w)]] for i in range(len(w))]
    e_dart = '\n'.join('(*,*,*,%d) ' % i + ', '.join(lst(t) for t in triples(f)) for i, f in enumerate(fs))
    L = ['data;',
         'param card_node := %d;' % (1 + max(v for f in fs for v in f)),
         'param hypermap_id := %s;' % bb.hypermap_id,
         'param card_face := %d;' % len(fs),
         'set std3 := %s;' % size(3), 'set std4 := %s;' % size(4), 'set std5 := %s;' % size(5), 'set std6 := %s;' % size(6),
         'set e_dart := \n%s;' % e_dart,
         'set std56_flat_free := %s;' % mk_faces(bb.std56_flat_free),
         'set std4_diag3 := %s;' % mk_faces(bb.std4_diag3)]
    for f in ['apex_sup_flat', 'apex_flat', 'apex_A', 'apex5', 'apex4', 'd_edge_225_252', 'd_edge_200_225']:
        L.append('set %s := %s;' % (f, mk_darts(getattr(bb, f))))
    L += ['set std3_big := %s;' % mk_faces(bb.std3_big), 'set std3_small := %s;' % mk_faces(bb.std3_small)]
    for f in BB.NODE_FIELDS: L.append('set %s := %s;' % (f, lst(getattr(bb, f))))
    return '\n'.join(L) + '\nend;\n'

def make_model(path):
    s = ''.join(open(os.path.join(GLPK_DIR, f)).read() for f in ('head.mod', 'body.mod'))
    open(path, 'w').write(s + '\nend;\n')          # tail.mod (solve; display ...) is not needed

REPORT = ('lnsum', 'ynsum', 'sqdeficit')

def build(model, datafile):
    """Instantiate the model.  Returns (cols, rows): cols = [(name, lo, hi)], rows = [(name, 'le'|'eq', rhs, {col: coef})].
    The free report variables and their defining rows are dropped; 'main' (sum ln >= 12) stays."""
    G.glp_term_out(G.GLP_OFF)
    tran = G.glp_mpl_alloc_wksp()
    try:
        if G.glp_mpl_read_model(tran, model, 1): raise RuntimeError('model')
        if G.glp_mpl_read_data(tran, datafile): raise RuntimeError('data')
        if G.glp_mpl_generate(tran, None): raise RuntimeError('generate')
        lp = G.glp_create_prob(); G.glp_mpl_build_prob(tran, lp)
    finally:
        G.glp_mpl_free_wksp(tran)
    n, m = G.glp_get_num_cols(lp), G.glp_get_num_rows(lp)
    keep, cols = {}, []
    for j in range(1, n + 1):
        name = G.glp_get_col_name(lp, j)
        if name in REPORT: continue
        assert G.glp_get_col_type(lp, j) == G.GLP_DB, name
        keep[j] = len(cols); cols.append((name, G.glp_get_col_lb(lp, j), G.glp_get_col_ub(lp, j)))
    ind, val = G.intArray(n + 1), G.doubleArray(n + 1)
    rows = []
    for i in range(1, m + 1):
        name = G.glp_get_row_name(lp, i); ty = G.glp_get_row_type(lp, i)
        k = G.glp_get_mat_row(lp, i, ind, val)
        ent = [(ind[t], val[t]) for t in range(1, k + 1)]
        if ty == G.GLP_FR: continue                                   # the objective
        if any(j not in keep for j, _ in ent):
            assert name.split('[')[0].endswith('_def') and ty == G.GLP_FX, name; continue
        co = {keep[j]: v for j, v in ent}
        lb, ub = G.glp_get_row_lb(lp, i), G.glp_get_row_ub(lp, i)
        if ty == G.GLP_FX: rows.append((name, 'eq', lb, co))
        if ty in (G.GLP_UP, G.GLP_DB): rows.append((name, 'le', ub, co))
        if ty in (G.GLP_LO, G.GLP_DB): rows.append((name + '~lo', 'le', -lb, {j: -v for j, v in co.items()}))
    G.glp_delete_prob(lp)
    return cols, rows

def write_realfp(path, cols, rows):
    r = repr                                         # shortest decimal that round-trips the double
    with open(path, 'w') as f:
        f.write('realfp-lp-data 1\nvars %d\n' % len(cols))
        for j, (_, lo, hi) in enumerate(cols): f.write('box %d %s %s\n' % (j, r(lo), r(hi)))
        for _, kind, rhs, co in rows:
            f.write('row %s %s %s\n' % (kind, r(rhs), ' '.join('%d:%s' % (j, r(v)) for j, v in sorted(co.items()))))

if __name__ == '__main__':
    out = sys.argv[1]; sel = sys.argv[2:]
    os.makedirs(out, exist_ok=True)
    model = os.path.join(out, 'graph_all.mod'); make_model(model)
    arch = read_archive()
    print(len(arch), 'graphs in the archive')
    for a in sel:
        h, faces = arch[int(a)]
        bb = BB(h, faces); dat = os.path.join(out, h + '.dat'); open(dat, 'w').write(ampl_of_bb(bb))
        t = time.time(); cols, rows = build(model, dat)
        write_realfp(os.path.join(out, h + '.lp'), cols, rows)
        print(h, 'faces', len(faces), 'vars', len(cols), 'rows', len(rows), 'nonzeros', sum(len(r[3]) for r in rows), 'gen %.2fs' % (time.time() - t))
