import csv, os, re, collections
"""stats.py [results.csv]: breakdown by family, slowest records, memory (default: the committed results/results.csv)."""
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
rows = list(csv.DictReader(open(sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, '..', 'results', 'results.csv'))))
def f(r, k): return float(r[k] or 0)
print('closed', sum(int(r['closed'] or 0) for r in rows), 'cached', sum(1 for r in rows if int(r['cached'] or 0)))
print('vars', sorted(collections.Counter(r['vars'] for r in rows).items()))
print('disj', sorted(collections.Counter(int(r['disj'] or 0) for r in rows).items()))
fam = collections.defaultdict(list)
for r in rows:
    n = r['name'][2:]
    m = re.match(r'([A-Z]{5,}\d?)', n)
    fam[m.group(1) if m else ('numeric-id')].append(r)
print('families by cpu:')
for k, v in sorted(fam.items(), key=lambda kv: -sum(f(r, 'user') + f(r, 'sys') for r in kv[1]))[:14]:
    print('  %-12s n=%3d wall %6.2f h cpu %6.2f h boxes %.3g maxrss %.1f GB' % (k, len(v), sum(f(r, 'wall') for r in v) / 3600, sum(f(r, 'user') + f(r, 'sys') for r in v) / 3600, sum(f(r, 'boxes') for r in v), max(f(r, 'maxrss_kb') for r in v) / 1048576))
print('slowest:')
for r in sorted(rows, key=lambda r: -f(r, 'wall'))[:12]:
    print('  %-34s %s wall %6.0f cpu %6.0f rss %.1f GB %s boxes %.3g leaves %.3g cert %.0f MB check %.1f s %s' % (r['name'], r['pass'], f(r, 'wall'), f(r, 'user') + f(r, 'sys'), f(r, 'maxrss_kb') / 1048576, r['engine'], f(r, 'boxes'), f(r, 'leaves'), f(r, 'cert_bits') / 8e6, f(r, 'check_ms') / 1000, r['checker']))
big = sorted(rows, key=lambda r: -f(r, 'cert_bits'))[:5]
print('largest certs:', [(r['name'], round(f(r, 'cert_bits') / 8e6, 1)) for r in big])
rss = sorted(f(r, 'maxrss_kb') / 1048576 for r in rows)
print('rss median %.1f p90 %.1f p99 %.1f; >8GB: %d' % (rss[len(rss) // 2], rss[int(.9 * len(rss))], rss[int(.99 * len(rss))], sum(x > 8 for x in rss)))
print('search total %.2f h check total %.2f h' % (sum(f(r, 'search_s') for r in rows) / 3600, sum(f(r, 'check_ms') for r in rows) / 3.6e6))
for p in 'AB':
    s = [r for r in rows if r['pass'] == p]
    print(p, 'engines', collections.Counter(r['engine'] for r in s).most_common(), 'checker', collections.Counter(r['checker'] for r in s).most_common())
