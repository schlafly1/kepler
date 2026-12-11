#!/usr/bin/env python3
"""collect.py [TAG...] -> $KEPLER_WORK/results.csv : one row per record, from the first pass (in the order given) where it has rc=0,
else the last pass where it appears.  Default order: A B fix sharp."""
import re, os, sys, csv, json, glob
R3 = os.environ.get('KEPLER_WORK') or os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'work')
tags = sys.argv[1:] or ['A', 'B', 'fix', 'sharp']
names = [l.strip() for l in open(R3 + '/all.list') if l.strip()]
idx = {r['name']: r for r in json.load(open(R3 + '/prep/index.json'))}
def parse(tag, n):
    st = '%s/out/%s/%s.status' % (R3, tag, n); lg = '%s/out/%s/%s.log' % (R3, tag, n); tm = '%s/out/%s/%s.time' % (R3, tag, n)
    if not os.path.exists(lg): return None
    d = {'name': n, 'pass': tag}
    src = open(st).read() if os.path.exists(st) else ''
    if os.path.exists(tm): src += ' ' + open(tm).read()
    for k in ('rc', 'wall', 'user', 'sys', 'maxrss_kb'):
        m = re.search(k + r'=([\d.]+)', src); d[k] = float(m.group(1)) if m else None
    if d['rc'] is None: d['rc'] = 0.0 if 'error' not in open(lg, errors='replace').read() else 1.0
    log = open(lg, errors='replace').read()
    calls = re.findall(r'\[interval\] interval_grid: (\d+) variable\(s\)(?: \(\d+ parameter\(s\)\))?, (\d+) disjunct\(s\), format-\S+ certificate (\d+) bits \((.*?)\), check (\d+) ms \((\w+)\)', log)
    d['grid_calls'] = len(calls); d['vars'] = max([int(c[0]) for c in calls], default=0); d['disj'] = max([int(c[1]) for c in calls], default=0)
    d['cert_bits'] = sum(int(c[2]) for c in calls); d['check_ms'] = sum(int(c[4]) for c in calls)
    d['checker'] = '+'.join(sorted(set(c[5] for c in calls)))
    boxes = leaves = 0; eng = set(); search = 0.0; cached = 0
    for c in calls:
        b = c[3]
        m = re.search(r'engine (\S+)', b); eng.add(m.group(1) if m else ('cache' if b.startswith('cache') else '?'))
        cached += b.startswith('cache')
        m = re.search(r'(\d+) boxes evaluated', b); boxes += int(m.group(1)) if m else 0
        m = re.search(r'/ (\d+) leaves', b); leaves += int(m.group(1)) if m else 0
        m = re.search(r'([\d.]+) s(?:,| ->)', b); search += float(m.group(1)) if m else 0
    d.update(boxes=boxes, leaves=leaves, engine='+'.join(sorted(eng)), search_s=round(search, 3), cached=cached)
    d['closed'] = int('[interval] 0 variable(s)' in log and not calls)
    d['sorry'] = int('sorry' in log)
    return d
rows = []
for n in names:
    best = None
    for t in tags:
        d = parse(t, n)
        if d is None: continue
        best = d
        if d['rc'] == 0 and not d['sorry']: break
    if best is None: best = {'name': n, 'pass': '-', 'rc': None}
    best['id'] = idx[n].get('id', idx[n].get('idv', ''))
    rows.append(best)
keys = ['name', 'id', 'pass', 'rc', 'wall', 'user', 'sys', 'maxrss_kb', 'vars', 'disj', 'grid_calls', 'engine', 'boxes', 'leaves', 'cert_bits', 'search_s', 'check_ms', 'checker', 'cached', 'closed', 'sorry']
with open(R3 + '/results.csv', 'w', newline='') as f:
    w = csv.DictWriter(f, keys, extrasaction='ignore'); w.writeheader(); w.writerows(rows)
ok = [r for r in rows if r['rc'] == 0 and not r.get('sorry')]
for r in ok:
    for k in ('wall', 'user', 'sys', 'maxrss_kb'):
        if r.get(k) is None: print('no timing for', r['name'], k); r[k] = 0.0
print('records', len(rows), 'proved', len(ok), 'not proved', [r['name'] for r in rows if r not in ok][:70])
if not ok: sys.exit('no proved records found in $KEPLER_WORK/out for passes ' + ' '.join(tags))
def H(x): return '%.2f h' % (x / 3600)
print('sum wall', H(sum(r['wall'] for r in ok)), 'sum cpu', H(sum(r['user'] + r['sys'] for r in ok)), 'max rss %.1f GB' % (max(r['maxrss_kb'] for r in ok) / 1048576))
for t in tags:
    s = [r for r in ok if r['pass'] == t]
    if s: print(' pass', t, len(s), 'wall', H(sum(r['wall'] for r in s)), 'cpu', H(sum(r['user'] + r['sys'] for r in s)))
from collections import Counter
print('engine', Counter(r['engine'] for r in ok).most_common())
print('checker', Counter(r['checker'] for r in ok).most_common())
print('boxes total %.3g leaves %.3g cert bytes %.3g' % (sum(r['boxes'] for r in ok), sum(r['leaves'] for r in ok), sum(r['cert_bits'] for r in ok) / 8))
for e in sorted(set(r['engine'] for r in ok)):
    s = [r for r in ok if r['engine'] == e]
    print('  %-28s n=%3d wall %s cpu %s boxes %.3g' % (e, len(s), H(sum(r['wall'] for r in s)), H(sum(r['user'] + r['sys'] for r in s)), sum(r['boxes'] for r in s)))
import statistics
w = sorted(r['wall'] for r in ok)
print('wall median %.1f p90 %.1f p99 %.1f max %.1f; under 10 s: %d, under 60 s: %d' % (statistics.median(w), w[int(.9*len(w))], w[int(.99*len(w))], w[-1], sum(x < 10 for x in w), sum(x < 60 for x in w)))
