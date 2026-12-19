"""Shrink the certificates of the case trees of the linear programs.

  python scripts/lp_shrink.py SERVE IN OUT JOBS

`SERVE` is the program `lp_serve`; `IN` and `OUT` are directories of files `G.tree`.  The
server keeps fewer digits of each multiplier and leaves the small ones out, as far as the
certificate still passes the check (the request `shrink` of `LpServe.lean`).
"""
import multiprocessing as mp
import os
import subprocess
import sys

serve, src, dst, jobs = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
def work(gs):
    p = subprocess.Popen([serve], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
    res = []
    for g in gs:
        o = os.path.join(dst, f'{g}.tree')
        if os.path.exists(o): continue
        t = open(os.path.join(src, f'{g}.tree')).read()
        if not t.endswith('\n'): t += '\n'
        p.stdin.write(f'shrink {g}\n{t}end\n'); p.stdin.flush()
        ls = []
        while True:
            l = p.stdout.readline()
            if not l: res.append((g, 'dead')); return res
            if l.strip() == 'end': break
            ls.append(l)
        if not ls or ls[0].strip() in ('fail', 'error'): res.append((g, 'fail')); continue
        open(o + '.tmp', 'w').write(''.join(ls)); os.rename(o + '.tmp', o)
    p.stdin.write('quit\n'); p.stdin.close()
    return res
if __name__ == '__main__':
    os.makedirs(dst, exist_ok=True)
    gs = sorted((int(f[:-5]) for f in os.listdir(src) if f.endswith('.tree')),
                key=lambda g: -os.path.getsize(os.path.join(src, f'{g}.tree')))
    chunks = [gs[i::jobs * 8] for i in range(jobs * 8)]
    bad = []
    with mp.Pool(jobs) as pool:
        for r in pool.imap_unordered(work, chunks): bad += r
    print('bad', bad)
