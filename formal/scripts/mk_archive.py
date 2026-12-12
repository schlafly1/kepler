#!/usr/bin/env python3
"""mk_archive.py FLYSPECK OUTDIR: convert the archive of tame graphs (Tri.ML, Quad.ML, Pent.ML, Hex.ML in
FLYSPECK/formal_graph/archive, copies of the archive of the Isabelle classification) to text files:
one graph per line, faces separated by a blank, vertices by commas."""
import json, os, re, sys
fly, out = sys.argv[1], sys.argv[2]
os.makedirs(out, exist_ok=True)
for name in ('Tri', 'Quad', 'Pent', 'Hex'):
    s = open(os.path.join(fly, 'formal_graph', 'archive', name + '.ML')).read()
    s = s[s.index('=') + 1:].strip().rstrip(';').strip()
    gs = json.loads(s)
    assert all(isinstance(v, int) and v >= 0 for g in gs for f in g for v in f)
    with open(os.path.join(out, name + '.txt'), 'w', newline='\n') as f:
        for g in gs: f.write(' '.join(','.join(map(str, face)) for face in g) + '\n')
    print(name, len(gs), 'graphs')
