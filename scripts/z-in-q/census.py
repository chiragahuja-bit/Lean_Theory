import json, sys, collections, re
d = json.load(open(sys.argv[1])); C = d['coordinates']; R = d['residuals']
first = {}
for k, r in enumerate(R):
    for t in r['terms']:
        for v in t['monomial']: first.setdefault(v, r['name'].split('.')[0])
by = collections.defaultdict(list)
for v in range(1, len(C)+1): by[first[v]].append(C[v-1])
rows = collections.Counter(r['name'].split('.')[0] for r in R)
tot = 0
for b, vs in by.items():
    tot += len(vs); print('%-16s vars=%2d rows=%2d  %s' % (b, len(vs), rows[b], ' '.join(vs)))
print('total', tot)
# inverse-type registers: rows of form a*b = const or a*b - 1
for r in R:
    ts = r['terms']
    if len(ts) == 2 and any(t['monomial']==[] for t in ts) and any(len(t['monomial'])==2 for t in ts):
        print('reciprocal row:', r['name'], [C[i-1] for t in ts for i in t['monomial']])
