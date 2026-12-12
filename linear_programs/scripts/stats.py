import json, os, sys
out = sys.argv[1]; b = []; ded = 0; nodes = 0
for f in os.listdir(out + '/tree'):
    for n in json.load(open(out + '/tree/' + f)):
        nodes += 1; ded += 1 if n.get('deduced') else 0
        if isinstance(n.get('leaf'), int): b.append(n['bound'])
b.sort()
print('leaves', len(b), 'nodes', nodes, 'nodes with deductions', ded)
print('margin: weakest %.3g  median %.3g' % (b[-1], b[len(b) // 2]), ' count > -1e-3:', sum(x > -1e-3 for x in b), ' > -1e-2:', sum(x > -1e-2 for x in b))
S = [json.loads(l) for l in open(out + '/summary.jsonl')]
S.sort(key=lambda r: -r['leaves'])
print('largest:', [(r['id'], r['leaves'], round(r['time'])) for r in S[:6]])
print('graphs with one leaf', sum(r['leaves'] == 1 for r in S))
