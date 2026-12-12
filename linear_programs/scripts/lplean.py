#!/usr/bin/env python3
"""lplean.py OUT [PERFILE]: Lean files for the batches written by lprun.py.

For every chunk OUT/graphs/ID.cNNN.{lps,certs} one definition and one theorem:
   def  L_ID_N : Array IntLP := IntLP.parseMany (include_str ".../graphs/ID.cNNN.lps")
   theorem T_ID_N : ∀ D ∈ L_ID_N, ∀ a b, D.Encl a b → ¬ ∃ x, D.inBox x ∧ D.feasibleWith a b x := by
     realfp_lp (cert := ".../graphs/ID.cNNN.certs")
Graphs with one chunk are packed into files OUT/lean/bNNNN.lean of about PERFILE leaves (default 200);
for them T_ID_0 is the theorem of the graph.  A graph with several chunks gets one module per chunk,
OUT/lean/FlyspeckLP/C_ID_N.lean (compiled to .olean), and OUT/lean/FlyspeckLP/G_ID.lean, which imports
them and proves the theorem of the graph about G_ID = L_ID_0 ++ L_ID_1 ++ ... (forall_mem_append).
Writes OUT/lean.list (stage 1), OUT/lean.list2 (stage 2: the G files) and OUT/lean.index
(file, graph, chunk, leaves)."""
import os, sys, json
out = sys.argv[1]; perfile = int(sys.argv[2]) if len(sys.argv) > 2 else 200
nleaf = {}
for line in open(os.path.join(out, 'summary.jsonl')):
    r = json.loads(line); nleaf[r['id']] = r['leaves']; assert r['stuck'] == 0, r
chunks = {}
for f in sorted(os.listdir(os.path.join(out, 'graphs'))):
    if f.endswith('.lps'):
        h, c = f[:-4].split('.c'); chunks.setdefault(h, []).append(int(c))
assert set(chunks) == set(nleaf)
def blocks(h, c):                                   # number of LPs in a chunk
    n = 0
    with open(os.path.join(out, 'graphs', '%s.c%03d.lps' % (h, c))) as f:
        for line in f: n += line.startswith('realfp-lp-data')
    return n
STMT = '∀ D ∈ %s, ∀ a b, D.Encl a b → ¬ ∃ x, D.inBox x ∧ D.feasibleWith a b x'
def chunk_lines(h, c, rel):
    return ['def L_%s_%d : Array IntLP := IntLP.parseMany (include_str "%s/graphs/%s.c%03d.lps")' % (h, c, rel, h, c),
            ('theorem T_%s_%d : ' + STMT + ' := by') % (h, c, 'L_%s_%d' % (h, c)),
            '  realfp_lp (cert := "%s/graphs/%s.c%03d.certs") (quiet := true)' % (rel, h, c)]
HEAD = ['import RealFPMathlib.LP.BatchTactic', 'open RealFP.LP.F', 'namespace FlyspeckLP', '']
TAIL = ['', 'end FlyspeckLP', '']
os.makedirs(os.path.join(out, 'lean', 'FlyspeckLP'), exist_ok=True)
stage1, stage2, index = [], [], []
cur = []; tot = 0; nb = 0
def flush():
    global cur, tot, nb
    if not cur: return
    name = 'b%04d' % nb; nb += 1; stage1.append(name)
    L = list(HEAD)
    for h, n in cur:
        L += chunk_lines(h, 0, '..'); index.append('%s %s 0 %d' % (name, h, n))
    open(os.path.join(out, 'lean', name + '.lean'), 'w').write('\n'.join(L + TAIL))
    cur = []; tot = 0
total = 0
for h in sorted(chunks):
    cs = sorted(chunks[h]); assert cs == list(range(len(cs)))
    if len(cs) == 1:
        n = blocks(h, 0); assert n == nleaf[h]; total += n
        if tot and tot + n > perfile: flush()
        cur.append((h, n)); tot += n
        continue
    k = 0
    for c in cs:
        n = blocks(h, c); k += n; name = 'FlyspeckLP/C_%s_%d' % (h, c); stage1.append(name)
        open(os.path.join(out, 'lean', name + '.lean'), 'w').write('\n'.join(HEAD + chunk_lines(h, c, '../..') + TAIL))
        index.append('%s %s %d %d' % (name, h, c, n))
    assert k == nleaf[h]; total += k
    L = ['import RealFPMathlib.LP.BatchTactic'] + ['import FlyspeckLP.C_%s_%d' % (h, c) for c in cs]
    L += ['open RealFP.LP.F', 'namespace FlyspeckLP', '']
    L.append('def G_%s : Array IntLP := %s' % (h, ' ++ '.join('L_%s_%d' % (h, c) for c in cs)))
    pf = 'T_%s_0' % h
    for c in cs[1:]: pf = 'forall_mem_append (%s) T_%s_%d' % (pf, h, c)
    L += [('theorem TG_%s : ' + STMT + ' :=') % (h, 'G_%s' % h), '  ' + pf, '#print axioms TG_%s' % h]
    name = 'FlyspeckLP/G_%s' % h; stage2.append(name)
    open(os.path.join(out, 'lean', name + '.lean'), 'w').write('\n'.join(L + TAIL))
flush()
assert total == sum(nleaf.values()), 'leaf count mismatch'
open(os.path.join(out, 'lean.list'), 'w').write(''.join(n + '\n' for n in stage1))
open(os.path.join(out, 'lean.list2'), 'w').write(''.join(n + '\n' for n in stage2))
open(os.path.join(out, 'lean.index'), 'w').write('\n'.join(index) + '\n')
print('%d leaves, %d graphs (%d with several chunks), %d batch theorems, %d Lean files + %d combining files' % (
    total, len(nleaf), len(stage2), len(index), len(stage1), len(stage2)))
