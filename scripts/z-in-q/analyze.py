import json, sys, collections, re
d = json.load(open(sys.argv[1]))
coords = d['coordinates']; R = d['residuals']
print('vars', len(coords), 'rows', len(R), 'first coords', coords[:3])
# index convention: monomial lists indices; check range
mx = max((i for r in R for t in r['terms'] for i in t['monomial']), default=-1)
mn = min((i for r in R for t in r['terms'] for i in t['monomial']), default=-1)
print('index range', mn, mx)
# block prefixes
blk = collections.Counter(re.split(r'[.]', r['name'])[0] for r in R)
print('row blocks:', dict(blk))
occ = collections.defaultdict(list)  # var -> list of (row, kind)
for k, r in enumerate(R):
    per = collections.defaultdict(set)
    for t in r['terms']:
        m = t['monomial']; c = collections.Counter(m)
        for v, e in c.items():
            per[v].add('sq' if e == 2 else ('lin' if len(m) == 1 else 'bil'))
    for v, s in per.items(): occ[v].append((k, s))
pp = collections.Counter(t['parameterPower'] for r in R for t in r['terms'])
print('parameterPower usage', dict(pp))
cnt = collections.Counter(len(o) for o in occ.values())
print('rows-per-variable histogram', sorted(cnt.items()))
unused = [i for i in range(mn, mx+1) if i not in occ]
print('indices never used', unused)
# variables in exactly one row
one = [(v, occ[v][0]) for v in occ if len(occ[v]) == 1]
print('vars in exactly one row:', len(one))
for v, (k, s) in one: print('  v%d row %d %s kinds=%s' % (v, k, R[k]['name'], sorted(s)))
