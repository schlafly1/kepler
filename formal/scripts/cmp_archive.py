#!/usr/bin/env python3
"""cmp_archive.py FLYSPECK ARCHIVEDIR: compare the archive text files (Tri.txt, Quad.txt, Pent.txt,
Hex.txt in ARCHIVEDIR) with FLYSPECK/formal_graph/archive/archive_all.ml, the list of tame graphs
used by the HOL Light proof.  Exits with status 1 if they differ."""
import itertools, re, sys
fly, arch = sys.argv[1], sys.argv[2]
s = open(fly + '/formal_graph/archive/archive_all.ml').read()
ents = re.findall(r'\("(\d+)","([^"]*)",\s*(\[\[.*?\]\])\)', s, re.S)
assert len(ents) == s.count('("'), 'unparsed entries in archive_all.ml'
A = []
for hid, st, fl in ents:
    faces = tuple(tuple(int(x) for x in f.split(';')) for f in re.findall(r'\[([\d;\s]+)\]', fl))
    # the second component repeats the graph: id, number of faces, then length and vertices of each face
    t = st.split()
    n, k, fs = int(t[1]), 2, []
    for _ in range(n):
        m = int(t[k]); fs.append(tuple(int(x) for x in t[k + 1:k + 1 + m])); k += 1 + m
    assert t[0] == hid and k == len(t) and tuple(fs) == faces, 'inconsistent entry ' + hid
    A.append(faces)
T = []
for name, size in (('Tri', 3), ('Quad', 4), ('Pent', 5), ('Hex', 6)):
    gs = [tuple(tuple(int(x) for x in f.split(',')) for f in l.split())
          for l in open(f'{arch}/{name}.txt') if l.strip()]
    assert all(max(len(f) for f in g) == size for g in gs), name
    print(name, len(gs), 'graphs')
    T += gs
print('archive_all.ml:', len(A), 'graphs,', len(set(A)), 'distinct')
print('text files:    ', len(T), 'graphs,', len(set(T)), 'distinct')
print('largest face sizes in archive_all.ml, in order:',
      [(k, len(list(v))) for k, v in itertools.groupby(max(len(f) for f in g) for g in A)])
print('identical, in the same order:', A == T)
sys.exit(0 if A == T else 1)
